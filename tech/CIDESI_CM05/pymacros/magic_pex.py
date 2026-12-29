# magic_pex.py — Macro de KLayout para extracción de parásitos con MAGIC VLSI
# VERSION v14
#
# Genera, para la celda activa del layout abierto en KLayout:
#   <celda>_lvs.spice   netlist de dispositivos y conexiones (para LVS)
#   <celda>_pex.spice   netlist con la red RC parásita (para simulación)
#
# Cambios de la v14 respecto de la v12/v13:
#   - Funciona en Linux nativo y en Windows con WSL con el mismo archivo.
#   - Comprueba la versión de MAGIC antes de la extracción PEX.
#   - Regenera <nombre>_local.magicrc desde el original en cada ejecución.
#   - Deja un registro de la ejecución en <celda>_magic_work/pex_run.json.
#   - Compara el número de transistores de LVS y de PEX.
#   - Reúne en un solo componente todo lo que depende del sistema operativo.
#
# El código está organizado en siete componentes:
#   1. Contexto de KLayout       5. Ejecución de MAGIC
#   2. Localización del PDK      6. Validación de resultados
#   3. Plataforma                7. Reporte y registro
#   4. Generación de scripts Tcl
#
# Solo usa pya y la biblioteca estándar de Python.

import pya
import subprocess
import os
import time
import re
import shlex
import json
import hashlib
import platform
import datetime

MACRO_VERSION = "14"

# ============================================================
# PARÁMETROS
# ============================================================

# Parámetros de extracción PEX.
# threshold=0 + mindelay=0 hace que todas las redes entren al análisis
# resistivo, evitando el filtro por defecto de 10 ohmios. Con Magic 8.3.683
# el umbral debe ser 0: con cualquier otro valor, una red que solo tiene
# puertos (sin dispositivos) no se escribe en el .res.ext.
PEX_THRESHOLD_MOHM = 0
PEX_MINRES_MOHM = 1000
PEX_MINDELAY_PS = 0
PEX_SIMPLIFY = True

# Capacitancia mínima escrita a SPICE. 0 = conservar todas.
CTHRESH_FF = 0

# Tiempo máximo por ejecución de Magic, en segundos.
MAGIC_TIMEOUT = 300

# Primera versión de Magic con extracción resistiva integrada
# (extract do resistance). El flujo PEX no funciona con versiones anteriores.
MAGIC_MIN_VERSION = (8, 3, 597)

# Nombre con el que se invoca a Magic (debe estar en el PATH de Linux/WSL).
MAGIC_CMD = "magic"

# Conservar Tcl temporal cuando Magic falla.
KEEP_FAILED_TCL = True

# Mostrar opciones detalladas de extresist.
EXTRESIST_VERBOSE = True

# Nombre del registro de la ejecución.
RUN_LOG_NAME = "pex_run.json"

# Códigos de retorno con significado propio.
RC_TIMEOUT = 124
RC_NOT_FOUND = 127
RC_SIGSEGV = 139


def log(text=""):
    """Escribe en la consola de KLayout, aunque esta no acepte acentos."""
    try:
        print(text)
    except UnicodeEncodeError:
        print(str(text).encode("ascii", "replace").decode("ascii"))


class MacroStop(Exception):
    """Condición conocida que detiene la ejecución con un aviso al usuario."""

    def __init__(self, cause, action=""):
        Exception.__init__(self, cause)
        self.cause = cause
        self.action = action


# ============================================================
# COMPONENTE 1 — CONTEXTO DE KLAYOUT
# ============================================================

def read_context():
    """Obtiene de KLayout la celda, el GDS, la tecnología y la carpeta Salt."""
    app = pya.Application.instance()
    mw = app.main_window()
    cv = mw.current_view() if mw is not None else None

    if cv is None:
        raise MacroStop(
            "No hay ningún layout abierto.",
            "Abra el archivo GDS en KLayout y vuelva a ejecutar el macro."
        )

    active_cellview = cv.active_cellview()
    layout = active_cellview.layout()
    cell = layout.cell(active_cellview.cell_index)
    gds_path = active_cellview.filename()

    if cell is None:
        raise MacroStop(
            "El layout no tiene una celda activa.",
            "Seleccione la celda que desea extraer."
        )

    if not gds_path or not os.path.isfile(gds_path):
        raise MacroStop(
            "El layout no está guardado en disco (GDS no válido).",
            "Guarde el layout como archivo GDS y vuelva a ejecutar el macro."
        )

    return {
        "cell_name": cell.name,
        "gds_path": os.path.abspath(gds_path),
        "tech_name": layout.technology().name,
        "salt_dir": os.path.join(app.application_data_path(), "salt"),
        "klayout_version": app.version(),
    }


# ============================================================
# COMPONENTE 2 — LOCALIZACIÓN DEL PDK
# ============================================================

def find_magicrc(pdk_dir):
    """
    Devuelve el .magicrc ORIGINAL del PDK, en cualquier nivel de su árbol.
    Las copias adaptadas (*_local.magicrc) se ignoran: se regeneran en cada
    ejecución a partir del original.
    """
    originals = []

    for root, _, files in os.walk(pdk_dir):
        for name in files:
            if name.endswith(".magicrc") and "_local" not in name:
                originals.append(os.path.join(root, name))

    if originals:
        return sorted(originals)[0]

    return None


def find_pdk(salt_dir, tech_name):
    """
    Localiza el PDK en Salt: primero el paquete con el nombre de la
    tecnología asignada; si no sirve, el único paquete que tenga .magicrc.
    """
    if not os.path.isdir(salt_dir):
        raise MacroStop(
            f"No existe la carpeta de paquetes de KLayout: {salt_dir}",
            "Instale el PDK desde el gestor de paquetes de KLayout."
        )

    if tech_name and tech_name != "(Default)":
        tech_path = os.path.join(salt_dir, tech_name)

        if os.path.isdir(tech_path):
            magicrc = find_magicrc(tech_path)
            if magicrc:
                return tech_path, magicrc

    candidates = []

    for folder in sorted(os.listdir(salt_dir)):
        folder_path = os.path.join(salt_dir, folder)

        if os.path.isdir(folder_path):
            magicrc = find_magicrc(folder_path)
            if magicrc:
                candidates.append((folder_path, magicrc))

    if len(candidates) == 1:
        return candidates[0]

    shown = tech_name if tech_name else "(ninguna)"

    if not candidates:
        raise MacroStop(
            "No se encontró ningún PDK con archivo .magicrc.\n"
            f"Tecnología del layout: {shown}\n"
            f"Carpeta examinada: {salt_dir}",
            "Instale el PDK del proceso o agregue su .magicrc y su .tech."
        )

    names = ", ".join(os.path.basename(c[0]) for c in candidates)

    raise MacroStop(
        "No se pudo determinar un PDK único con .magicrc.\n"
        f"Tecnología del layout: {shown}\n"
        f"PDK instalados con .magicrc: {names}",
        "Asigne al layout la tecnología del proceso que desea extraer."
    )


def magic_sys_dir(magicrc_path):
    """
    Carpeta donde Magic debe buscar el .tech: la del propio .magicrc.

    'path sys' no busca en subcarpetas. En el paquete instalado el .tech
    vive en tech/<tecnologia>/magic/, no en la raíz del paquete, así que
    apuntar a la raíz deja a Magic sin tecnología ("Could not find file").
    """
    return os.path.dirname(magicrc_path)


def find_tech_file(magicrc_path):
    """Archivo .tech que carga el .magicrc (línea 'tech load'), si existe."""
    try:
        with open(magicrc_path, "r", encoding="utf-8", errors="replace") as f:
            for line in f:
                parts = line.split()
                if len(parts) >= 3 and parts[0] == "tech" and parts[1] == "load":
                    name = parts[2]
                    if not name.endswith(".tech"):
                        name += ".tech"
                    path = os.path.join(os.path.dirname(magicrc_path), name)
                    return path if os.path.isfile(path) else None
    except OSError:
        pass

    return None


# ============================================================
# COMPONENTE 3 — PLATAFORMA
# Todo lo que depende del sistema operativo está aquí. En Windows, Magic
# se ejecuta dentro de WSL; en Linux se ejecuta directamente.
# ============================================================

IS_WINDOWS = os.name == "nt"


def to_wsl_path(win_path):
    if not win_path:
        return win_path

    p = win_path.replace("\\", "/")

    if len(p) >= 2 and p[1] == ":":
        drive = p[0].lower()
        rest = p[2:].lstrip("/")
        return f"/mnt/{drive}/{rest}"

    return p


def platform_path(path):
    """Ruta tal como la ve Magic: formato WSL en Windows, igual en Linux."""
    return to_wsl_path(path) if IS_WINDOWS else path


def platform_command(args):
    """Antepone wsl.exe en Windows; en Linux el comando va directo."""
    return (["wsl.exe"] + list(args)) if IS_WINDOWS else list(args)


def platform_run(args, cwd=None, timeout=30):
    """Ejecuta un comando de Linux y devuelve (stdout, stderr, rc)."""
    try:
        result = subprocess.run(
            platform_command(args),
            capture_output=True,
            text=True,
            errors="replace",
            timeout=timeout,
            cwd=cwd,
            stdin=subprocess.DEVNULL
        )
        rc = result.returncode

        # En Linux, un proceso terminado por una señal se informa como
        # número negativo; se lleva a la convención del shell (128 + señal),
        # que es la que entrega WSL: 139 = SIGSEGV.
        if rc < 0:
            rc = 128 - rc

        return result.stdout or "", result.stderr or "", rc

    except subprocess.TimeoutExpired as e:
        stdout = e.stdout or ""
        stderr = e.stderr or ""
        if isinstance(stdout, bytes):
            stdout = stdout.decode("utf-8", "replace")
        if isinstance(stderr, bytes):
            stderr = stderr.decode("utf-8", "replace")
        return stdout, stderr, RC_TIMEOUT

    except FileNotFoundError:
        if IS_WINDOWS:
            raise MacroStop(
                "No se encontró wsl.exe: WSL no está instalado o no está "
                "disponible en este equipo.",
                "Instale WSL con Ubuntu y, dentro de él, Magic VLSI."
            )
        raise MacroStop(
            f"No se pudo ejecutar el comando: {args[0]}",
            "Verifique la instalación del sistema."
        )


def platform_description():
    """Sistema operativo del equipo y, en Windows, el Linux de WSL."""
    info = {
        "sistema": platform.platform(),
        "ejecucion_magic": "WSL" if IS_WINDOWS else "nativa",
    }

    # Comandos sin comillas ni variables: pasan igual por wsl.exe.
    stdout, _, rc = platform_run(["cat", "/etc/os-release"])
    name = ""

    if rc == 0:
        m = re.search(r'^PRETTY_NAME="?([^"\n]*)"?', stdout, re.MULTILINE)
        name = m.group(1).strip() if m else ""

    stdout, _, rc = platform_run(["uname", "-r"])
    kernel = stdout.strip() if rc == 0 else ""

    if name or kernel:
        info["linux"] = " / ".join(x for x in (name, kernel) if x)

    return info


def safe_name_from_path(path):
    filename = os.path.basename(path.rstrip("/")) or "path"
    stem, ext = os.path.splitext(filename)
    stem = re.sub(r"[^A-Za-z0-9_-]", "_", stem).lower()
    h = hashlib.md5(path.encode("utf-8")).hexdigest()[:8]

    return f"{stem}_{h}{ext}"


def safe_path(path):
    """
    Ruta que se le entrega a Magic. Convierte al formato de la plataforma
    y, si contiene espacios, la sustituye por un enlace simbólico sin
    espacios en /tmp, de nombre único y determinista.
    """
    target = platform_path(path)

    if not target or " " not in target:
        return target

    link_path = "/tmp/" + safe_name_from_path(target)
    _, stderr, rc = platform_run(["ln", "-sfn", target, link_path])

    if rc != 0:
        log(
            "[Magic PEX] ADVERTENCIA: no se pudo crear el enlace simbólico "
            f"{link_path}: {stderr.strip()}"
        )
        log(
            "[Magic PEX] Se continúa con la ruta original. Si Magic falla, "
            "guarde el diseño en una carpeta sin espacios."
        )
        return target

    log(f"[Magic PEX] Enlace creado: {link_path} -> {target}")
    return link_path


def fix_magicrc(original_path, magic_dir_safe):
    """
    Genera <nombre>_local.magicrc a partir del .magicrc ORIGINAL, cambiando
    solo las líneas 'path sys' y 'addpath' para que apunten a la carpeta
    de Magic del PDK en este equipo. Se regenera en cada ejecución.
    """
    stem = os.path.basename(original_path)[:-len(".magicrc")]
    local_path = os.path.join(
        os.path.dirname(original_path),
        f"{stem}_local.magicrc"
    )

    with open(original_path, "r", encoding="utf-8", errors="replace") as f:
        lines = f.readlines()

    new_lines = []

    for line in lines:
        stripped = line.strip()

        if stripped.startswith("path sys"):
            new_lines.append(f"path sys +{magic_dir_safe}\n")
            continue

        if stripped.startswith("addpath"):
            new_lines.append(f"addpath {magic_dir_safe}\n")
            continue

        new_lines.append(line)

    try:
        with open(local_path, "w", encoding="utf-8", newline="\n") as f:
            f.writelines(new_lines)
    except OSError as e:
        raise MacroStop(
            f"No se pudo escribir la copia adaptada del .magicrc:\n{e}",
            "Verifique que tiene permiso de escritura en la carpeta del PDK."
        )

    return local_path


def magic_shell_command(magicrc_safe, tcl_safe):
    """
    Línea de comando de Linux que ejecuta Magic en modo batch.
    'timeout' termina a Magic dentro de Linux si excede el tiempo máximo
    (código 124) y conserva el código de salida cuando Magic termina por
    una señal (139 = SIGSEGV).
    """
    return (
        "ulimit -s unlimited 2>/dev/null || ulimit -s 65536; "
        f"timeout -k 5 {int(MAGIC_TIMEOUT)} "
        f"{MAGIC_CMD} -dnull -noconsole "
        f"-rcfile {shlex.quote(magicrc_safe)} "
        f"{shlex.quote(tcl_safe)}"
    )


def magic_version():
    """Versión de Magic como (tupla, texto); (None, mensaje) si no hay."""
    stdout, stderr, rc = platform_run(
        ["bash", "-c", f"{MAGIC_CMD} --version"]
    )
    text = (stdout + " " + stderr).strip()
    m = re.search(r"(\d+)\.(\d+)\.(\d+)", stdout)

    if rc == 0 and m:
        return tuple(int(x) for x in m.groups()), m.group(0)

    return None, text


# ============================================================
# COMPONENTE 4 — GENERACIÓN DE SCRIPTS TCL
# Los comandos de Magic que dependen de su versión están solo aquí.
# ============================================================

def tcl_brace(value):
    """Protege paths/nombres para Tcl."""
    return "{" + str(value).replace("}", "\\}") + "}"


def build_lvs_tcl(gds_path, cell_name, out_spice):
    return f"""
drc off
locking disable
crashbackups stop
box 0 0 0 0

puts "LVS STEP 1: leyendo GDS"
gds read {tcl_brace(gds_path)}

puts "LVS STEP 2: cargando {cell_name}"
load {tcl_brace(cell_name)}
select top cell
expand
port makeall

# Para LVS no necesitamos parasitos.
extract no capacitance
extract no coupling
extract no resistance
extract no lumped
extract path .
extract all

ext2spice lvs
ext2spice -p . -o {tcl_brace(out_spice)}

puts "LVS completado: {cell_name}"
quit -noprompt
"""


def build_pex_tcl(gds_path, cell_name, out_spice):
    flat_cell = f"{cell_name}-pex"
    simplify = "on" if PEX_SIMPLIFY else "off"
    silent = "off" if EXTRESIST_VERBOSE else "on"

    return f"""
drc off
locking disable
crashbackups stop
box 0 0 0 0

puts "PEX STEP 1: leyendo GDS"
gds read {tcl_brace(gds_path)}

puts "PEX STEP 2: cargando {cell_name}"
load {tcl_brace(cell_name)}
select top cell

puts "PEX STEP 3: flatten -> {flat_cell}"
flatten {tcl_brace(flat_cell)}
load {tcl_brace(flat_cell)}

# El flujo RCX oficial recomienda que la celda plana tenga el nombre
# de la celda original durante la extracción.
cellname delete {tcl_brace(cell_name)}
cellname rename {tcl_brace(flat_cell)} {tcl_brace(cell_name)}
load {tcl_brace(cell_name)}
select top cell
port makeall

extract path .
extract do unique

# Configuración del full-RC .
extresist threshold {PEX_THRESHOLD_MOHM}
extresist minres {PEX_MINRES_MOHM}
extresist mindelay {PEX_MINDELAY_PS}
extresist simplify {simplify}
extresist extout on
extresist silent {silent}

puts "PEX threshold=[extresist threshold] mOhm"
puts "PEX minres=[extresist minres] mOhm"
puts "PEX mindelay=[extresist mindelay] ps"

# Desde Magic 8.3.597: full-RC integrado al extractor.
extract do resistance

puts "PEX STEP 4: extract all + full resistance"
extract all

puts "PEX STEP 5: extracción RC terminada"

ext2spice lvs
ext2spice format spice3
ext2spice cthresh {CTHRESH_FF}
ext2spice extresist on
ext2spice merge none

puts "PEX STEP 6: escribiendo SPICE"
ext2spice -p . -o {tcl_brace(out_spice)}

puts "PEX completado"
quit -noprompt
"""


# ============================================================
# COMPONENTE 5 — EJECUCIÓN DE MAGIC
# ============================================================

def remove_file_if_exists(path):
    try:
        if os.path.isfile(path) or os.path.islink(path):
            os.remove(path)
            log(f"[Magic PEX] Eliminado archivo anterior: {path}")
    except OSError as e:
        log(
            f"[Magic PEX] ADVERTENCIA: no se pudo eliminar {path}: {e}"
        )


def clean_previous_results(work_dir, cell_name, out_spice):
    """Elimina lo que dejó una ejecución anterior de la misma celda."""
    os.makedirs(work_dir, exist_ok=True)

    for name in os.listdir(work_dir):
        is_intermediate = name in (cell_name + ".ext", cell_name + ".res.ext")
        is_old_script = name.startswith("magic_") and name.endswith(".tcl")

        if is_intermediate or is_old_script:
            remove_file_if_exists(os.path.join(work_dir, name))

    remove_file_if_exists(out_spice)


def run_magic(tcl_script, magicrc, work_dir, tag):
    """
    Escribe el script Tcl, ejecuta Magic en modo batch y devuelve la salida
    estándar, la salida de error, el código de retorno, la duración y la
    línea de comando usada.
    """
    os.makedirs(work_dir, exist_ok=True)

    tcl_path = os.path.join(
        work_dir,
        f"magic_{tag}_{int(time.time())}.tcl"
    )

    with open(tcl_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(tcl_script)

    command = magic_shell_command(safe_path(magicrc), safe_path(tcl_path))

    start = time.time()
    stdout, stderr, rc = platform_run(
        ["bash", "-c", command],
        cwd=work_dir,
        timeout=MAGIC_TIMEOUT + 30
    )
    duration = round(time.time() - start, 2)

    if rc == RC_TIMEOUT:
        stderr += (
            f"\n[Magic PEX] ERROR: Magic excedió el tiempo máximo de "
            f"{MAGIC_TIMEOUT} s y fue terminado."
        )

    if rc == 0 or not KEEP_FAILED_TCL:
        try:
            os.unlink(tcl_path)
        except OSError:
            pass
        tcl_kept = None
    else:
        tcl_kept = tcl_path
        log(f"[Magic PEX] Tcl conservado para depuración: {tcl_path}")

    return {
        "stdout": stdout,
        "stderr": stderr,
        "rc": rc,
        "duration": duration,
        "command": command,
        "tcl": tcl_kept,
    }


# ============================================================
# COMPONENTE 6 — VALIDACIÓN DE RESULTADOS
# ============================================================

def file_ok(path):
    if not path:
        return False

    try:
        return os.path.isfile(path) and os.path.getsize(path) > 0
    except OSError:
        return False


def count_mos_hierarchical(spice_path, top_cell):
    """
    Número de transistores de la celda superior contando los de las celdas
    que instancia. El netlist LVS conserva la jerarquía (una definición
    .subckt por celda y una línea X por instancia), mientras que el netlist
    PEX es plano; contar solo las líneas M no permite compararlos.
    Devuelve None si el netlist no define la celda superior.
    """
    subckts = {}
    current = None

    try:
        with open(spice_path, "r", encoding="utf-8", errors="replace") as f:
            joined = []
            for raw_line in f:
                line = raw_line.strip()
                if line.startswith("+") and joined:
                    joined[-1] += " " + line[1:].strip()
                elif line:
                    joined.append(line)
    except OSError:
        return None

    for line in joined:
        parts = line.split()
        low = parts[0].lower()

        if low == ".subckt" and len(parts) >= 2:
            current = parts[1]
            subckts[current] = {"mos": 0, "instances": []}
        elif low == ".ends":
            current = None
        elif current is not None and low[0] == "m":
            subckts[current]["mos"] += 1
        elif current is not None and low[0] == "x":
            names = [p for p in parts[1:] if "=" not in p]
            if names:
                subckts[current]["instances"].append(names[-1])

    if top_cell not in subckts:
        return None

    def total(name, path):
        if name not in subckts or name in path:
            return 0
        cell = subckts[name]
        return cell["mos"] + sum(
            total(child, path + [name]) for child in cell["instances"]
        )

    return total(top_cell, [])


def inspect_spice(spice_path, top_cell=None):
    """
    Cuenta dispositivos y detecta resistencias negativas.
    Retorna un dict aun si el archivo no existe.
    """
    result = {
        "exists": False,
        "mos": 0,
        "mos_total": 0,
        "resistors": 0,
        "capacitors": 0,
        "negative_resistors": 0,
        "negative_examples": [],
    }

    if not file_ok(spice_path):
        return result

    result["exists"] = True

    try:
        with open(spice_path, "r", encoding="utf-8", errors="replace") as f:
            for raw_line in f:
                line = raw_line.strip()

                if not line or line.startswith("*") or line.startswith("."):
                    continue

                first = line[0].upper()

                if first == "M":
                    result["mos"] += 1

                elif first == "C":
                    result["capacitors"] += 1

                elif first == "R":
                    result["resistors"] += 1

                    parts = line.split()
                    if len(parts) >= 4:
                        value = parts[3].strip()
                        if value.startswith("-"):
                            result["negative_resistors"] += 1
                            if len(result["negative_examples"]) < 8:
                                result["negative_examples"].append(line)

    except OSError as e:
        log(f"[Magic PEX] No se pudo analizar SPICE: {e}")

    result["mos_total"] = result["mos"]

    if top_cell:
        expanded = count_mos_hierarchical(spice_path, top_cell)
        if expanded is not None:
            result["mos_total"] = expanded

    return result


def evaluate_lvs(rc, out_spice):
    """LVS exitoso: Magic terminó con 0 y el netlist tiene contenido."""
    reasons = []

    if rc != 0:
        reasons.append(f"Magic terminó con código {rc}")
    if not file_ok(out_spice):
        reasons.append("el netlist LVS no existe o está vacío")

    return len(reasons) == 0, reasons


def evaluate_pex(rc, ext_file, res_ext, out_spice, info):
    """PEX exitoso solo si se cumplen las cinco condiciones a la vez."""
    reasons = []

    if rc != 0:
        reasons.append(f"Magic terminó con código {rc}")
    if not file_ok(ext_file):
        reasons.append("falta el archivo intermedio .ext")
    if not file_ok(res_ext):
        reasons.append("falta el archivo intermedio .res.ext")
    if not file_ok(out_spice):
        reasons.append("el netlist PEX no existe o está vacío")
    elif info["resistors"] == 0:
        reasons.append("el netlist PEX no contiene resistencias")
    if info["negative_resistors"] > 0:
        reasons.append(
            f"el netlist PEX contiene {info['negative_resistors']} "
            "resistencias negativas"
        )

    return len(reasons) == 0, reasons


def diagnose(rc, out_spice, info, output_text):
    """Causa probable de un fallo conocido y acción sugerida."""
    if rc == RC_SIGSEGV:
        return (
            "Magic terminó por un error de memoria (código 139, SIGSEGV) "
            "dentro del extractor. Causa probable: el archivo .tech no "
            "declara el sustrato de algún dispositivo. Revise las líneas "
            "'substrate' y 'device' del .tech del PDK."
        )

    if rc == RC_TIMEOUT:
        return (
            f"Magic no terminó en {MAGIC_TIMEOUT} s. Causa probable: el "
            "diseño es demasiado grande para el tiempo máximo. Pruebe con "
            "una celda más pequeña o aumente MAGIC_TIMEOUT."
        )

    if rc == RC_NOT_FOUND:
        return (
            "No se encontró el programa Magic. Instálelo en Linux (en "
            "Windows, dentro de WSL) y verifique que el comando "
            f"'{MAGIC_CMD}' esté en el PATH."
        )

    if "Could not find file" in output_text and ".tech" in output_text:
        return (
            "Magic no encontró el archivo .tech. Verifique que el .tech "
            "esté en la misma carpeta que el .magicrc del PDK."
        )

    if rc != 0:
        return (
            f"Magic terminó con el código {rc}. Revise la salida de Magic "
            "mostrada arriba y el script Tcl conservado."
        )

    if file_ok(out_spice) and info["resistors"] == 0:
        return (
            "Se generó el netlist, pero sin resistencias. Causa probable: "
            "la celda no tiene al menos dos etiquetas de texto sobre la "
            "misma red, o el .tech no declara 'resist' para sus capas."
        )

    if info["negative_resistors"] > 0:
        return (
            "El netlist contiene resistencias negativas. La extracción "
            "terminó, pero la red resistiva no es físicamente válida; "
            "revise el .tech o pruebe con PEX_SIMPLIFY = False."
        )

    return None


# ============================================================
# COMPONENTE 7 — REPORTE Y REGISTRO
# ============================================================

def notify_stop(stop):
    """Aviso de una condición que detiene la ejecución antes de extraer."""
    text = stop.cause
    if stop.action:
        text += "\n\n" + stop.action

    log("[Magic PEX] DETENIDO: " + stop.cause.replace("\n", " | "))
    if stop.action:
        log("[Magic PEX] Qué hacer: " + stop.action)

    pya.MessageBox.warning("Magic PEX", text, pya.MessageBox.Ok)


def print_magic_output(label, run):
    log(f"[Magic PEX] Comando {label}: {run['command']}")

    if run["stdout"]:
        log(run["stdout"])

    if run["stderr"]:
        log(f"[STDERR {label}] {run['stderr']}")

    log(f"[Magic PEX] {label} return code: {run['rc']}")
    log(f"[Magic PEX] {label} duración: {run['duration']} s")


def print_spice_summary(label, spice_path, info):
    log(f"[Magic PEX] ===== RESUMEN {label} =====")
    log(f"[Magic PEX] Archivo: {spice_path}")
    log(f"[Magic PEX] Existe: {info['exists']}")
    log(f"[Magic PEX] MOS: {info['mos_total']}")
    log(f"[Magic PEX] Resistencias: {info['resistors']}")
    log(f"[Magic PEX] Capacitores: {info['capacitors']}")
    log(
        "[Magic PEX] Resistencias negativas: "
        f"{info['negative_resistors']}"
    )

    if info["negative_examples"]:
        log("[Magic PEX] ADVERTENCIA: ejemplos de R negativas:")
        for line in info["negative_examples"]:
            log("    " + line)


def sha256_file(path):
    """Huella SHA-256 de un archivo; None si no se puede leer."""
    if not path:
        return None

    try:
        h = hashlib.sha256()
        with open(path, "rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                h.update(block)
        return h.hexdigest()
    except OSError:
        return None


def file_record(path):
    return {"ruta": path, "sha256": sha256_file(path)}


def macro_file():
    try:
        return os.path.abspath(__file__)
    except NameError:
        return None


def write_run_log(work_root, record):
    """Escribe el registro de la ejecución en <celda>_magic_work."""
    log_path = os.path.join(work_root, RUN_LOG_NAME)

    try:
        with open(log_path, "w", encoding="utf-8", newline="\n") as f:
            json.dump(record, f, ensure_ascii=False, indent=2)
        log(f"[Magic PEX] Registro de la ejecución: {log_path}")
    except OSError as e:
        log(
            "[Magic PEX] ADVERTENCIA: no se pudo escribir el registro "
            f"de la ejecución: {e}"
        )

    return log_path


def flow_record(run, success, reasons, out_spice, info, diagnosis):
    return {
        "ejecutado": True,
        "exito": success,
        "codigo_retorno": run["rc"],
        "duracion_s": run["duration"],
        "comando": run["command"],
        "netlist": file_record(out_spice),
        "conteos": {
            "mos": info["mos"],
            "mos_con_jerarquia": info["mos_total"],
            "resistencias": info["resistors"],
            "capacitancias": info["capacitors"],
            "resistencias_negativas": info["negative_resistors"],
        },
        "motivos_fallo": reasons,
        "diagnostico": diagnosis,
        "tcl_conservado": run["tcl"],
    }


# ============================================================
# FLUJOS
# ============================================================

def run_lvs(ctx, paths, magicrc):
    cell_name = ctx["cell_name"]
    out_lvs = paths["out_lvs"]

    clean_previous_results(paths["lvs_dir"], cell_name, out_lvs)

    log("\n[Magic PEX] ===== INICIO LVS =====")

    script = build_lvs_tcl(
        safe_path(ctx["gds_path"]),
        cell_name,
        safe_path(out_lvs)
    )
    run = run_magic(script, magicrc, paths["lvs_dir"], "lvs")
    print_magic_output("LVS", run)

    info = inspect_spice(out_lvs, cell_name)
    success, reasons = evaluate_lvs(run["rc"], out_lvs)
    diagnosis = None

    if not success:
        diagnosis = diagnose(
            run["rc"], None, info, run["stdout"] + run["stderr"]
        )

    log(
        f"[Magic PEX] LVS: {'OK' if success else 'FALLO'} -> {out_lvs}"
    )
    log(
        f"[Magic PEX] MOS en LVS (con jerarquía): {info['mos_total']}"
    )

    return flow_record(run, success, reasons, out_lvs, info, diagnosis)


def run_pex(ctx, paths, magicrc):
    cell_name = ctx["cell_name"]
    out_pex = paths["out_pex"]
    pex_dir = paths["pex_dir"]

    clean_previous_results(pex_dir, cell_name, out_pex)

    log("\n[Magic PEX] ===== INICIO PEX =====")

    script = build_pex_tcl(
        safe_path(ctx["gds_path"]),
        cell_name,
        safe_path(out_pex)
    )
    run = run_magic(script, magicrc, pex_dir, "pex")
    print_magic_output("PEX", run)

    ext_file = os.path.join(pex_dir, f"{cell_name}.ext")
    res_ext = os.path.join(pex_dir, f"{cell_name}.res.ext")

    log(
        "[Magic PEX] .ext: "
        f"{'EXISTE' if file_ok(ext_file) else 'FALTA'} -> {ext_file}"
    )
    log(
        "[Magic PEX] .res.ext: "
        f"{'EXISTE' if file_ok(res_ext) else 'FALTA'} -> {res_ext}"
    )

    info = inspect_spice(out_pex, cell_name)
    print_spice_summary("PEX", out_pex, info)

    success, reasons = evaluate_pex(
        run["rc"], ext_file, res_ext, out_pex, info
    )
    diagnosis = None

    if not success:
        diagnosis = diagnose(
            run["rc"], out_pex, info, run["stdout"] + run["stderr"]
        )

    record = flow_record(run, success, reasons, out_pex, info, diagnosis)
    record["ext"] = ext_file
    record["res_ext"] = res_ext

    return record


def print_final_summary(lvs, pex, out_pex, warnings):
    log("\n[Magic PEX] ===== RESULTADO FINAL =====")
    log(f"[Magic PEX] LVS: {'OK' if lvs['exito'] else 'FALLO'}")

    if lvs.get("diagnostico"):
        log(f"[Magic PEX] DIAGNOSTICO LVS: {lvs['diagnostico']}")

    if not pex["ejecutado"]:
        log("[Magic PEX] PEX: NO EJECUTADO")
        log(f"[Magic PEX] Motivo: {'; '.join(pex['motivos_fallo'])}")
    else:
        log(f"[Magic PEX] PEX: {'OK' if pex['exito'] else 'FALLO'}")
        log(f"[Magic PEX] Return code: {pex['codigo_retorno']}")
        log(
            "[Magic PEX] Resistencias SPICE: "
            f"{pex['conteos']['resistencias']}"
        )
        log(
            "[Magic PEX] Resistencias negativas: "
            f"{pex['conteos']['resistencias_negativas']}"
        )
        log(f"[Magic PEX] Archivo PEX: {out_pex}")

        if pex["motivos_fallo"]:
            log(
                "[Magic PEX] Motivos: " + "; ".join(pex["motivos_fallo"])
            )
        if pex.get("diagnostico"):
            log(f"[Magic PEX] DIAGNOSTICO: {pex['diagnostico']}")

    for text in warnings:
        log(f"[Magic PEX] ADVERTENCIA: {text}")


# ============================================================
# MAIN
# ============================================================

def run_extraction():
    started = datetime.datetime.now()
    t0 = time.time()

    # 1. Contexto de KLayout
    ctx = read_context()
    cell_name = ctx["cell_name"]

    # 2. PDK
    pdk_dir, magicrc_original = find_pdk(ctx["salt_dir"], ctx["tech_name"])
    magic_dir = magic_sys_dir(magicrc_original)
    tech_file = find_tech_file(magicrc_original)

    # 3. Plataforma
    version, version_text = magic_version()

    if version is None:
        raise MacroStop(
            "No se pudo ejecutar Magic VLSI para consultar su versión.\n"
            f"Respuesta: {version_text or '(sin respuesta)'}",
            "Instale Magic en Linux (en Windows, dentro de WSL) y "
            f"verifique que el comando '{MAGIC_CMD}' esté en el PATH."
        )

    magic_dir_safe = safe_path(magic_dir)
    magicrc = fix_magicrc(magicrc_original, magic_dir_safe)

    gds_dir = os.path.dirname(ctx["gds_path"])
    work_root = os.path.join(gds_dir, f"{cell_name}_magic_work")

    paths = {
        "work_root": work_root,
        "lvs_dir": os.path.join(work_root, "lvs"),
        "pex_dir": os.path.join(work_root, "pex"),
        "out_lvs": os.path.join(gds_dir, f"{cell_name}_lvs.spice"),
        "out_pex": os.path.join(gds_dir, f"{cell_name}_pex.spice"),
    }

    os.makedirs(paths["lvs_dir"], exist_ok=True)
    os.makedirs(paths["pex_dir"], exist_ok=True)

    min_text = ".".join(str(x) for x in MAGIC_MIN_VERSION)

    log(f"[Magic PEX] Macro versión {MACRO_VERSION}")
    log(f"[Magic PEX] Celda: {cell_name}")
    log(f"[Magic PEX] Tecnología: {ctx['tech_name']}")
    log(f"[Magic PEX] PDK detectado: {pdk_dir}")
    log(f"[Magic PEX] Carpeta de Magic (.tech): {magic_dir}")
    log(f"[Magic PEX] Carpeta de Magic entregada a Magic: {magic_dir_safe}")
    log(f"[Magic PEX] magicrc original: {magicrc_original}")
    log(f"[Magic PEX] magicrc usado: {magicrc}")
    log(f"[Magic PEX] Versión de Magic: {version_text} (mínima {min_text})")

    try:
        with open(magicrc, "r", encoding="utf-8", errors="replace") as f:
            log("[Magic PEX] Contenido magicrc:")
            log(f.read())
    except OSError as e:
        log(f"[Magic PEX] No se pudo leer magicrc: {e}")

    warnings = []

    # 4 a 6. LVS
    lvs = run_lvs(ctx, paths, magicrc)

    # 4 a 6. PEX (solo con una versión de Magic compatible)
    if version < MAGIC_MIN_VERSION:
        reason = (
            f"Magic {version_text} es anterior a la versión mínima "
            f"{min_text} que requiere la extracción PEX"
        )
        log(f"\n[Magic PEX] PEX NO EJECUTADO: {reason}.")
        log(
            "[Magic PEX] Qué hacer: actualice Magic a la versión "
            f"{min_text} o posterior."
        )
        remove_file_if_exists(paths["out_pex"])
        pex = {
            "ejecutado": False,
            "exito": False,
            "motivos_fallo": [reason],
            "diagnostico": f"Actualice Magic a la versión {min_text} "
                           "o posterior.",
        }
    else:
        pex = run_pex(ctx, paths, magicrc)

        both_ok = lvs["exito"] and pex["exito"]

        n_lvs = lvs["conteos"]["mos_con_jerarquia"]
        n_pex = pex["conteos"]["mos_con_jerarquia"]

        if both_ok and n_pex != n_lvs:
            warnings.append(
                "el número de transistores difiere entre LVS "
                f"({n_lvs}) y PEX ({n_pex})"
            )

    # 7. Reporte y registro
    print_final_summary(lvs, pex, paths["out_pex"], warnings)

    record = {
        "macro": {
            "version": MACRO_VERSION,
            "archivo": file_record(macro_file()),
        },
        "fecha_inicio": started.isoformat(timespec="seconds"),
        "duracion_total_s": round(time.time() - t0, 2),
        "entorno": dict(
            platform_description(),
            klayout=ctx["klayout_version"],
            python=platform.python_version(),
            magic_version=version_text,
            magic_version_minima=min_text,
        ),
        "insumos": {
            "celda": cell_name,
            "tecnologia": ctx["tech_name"],
            "pdk": pdk_dir,
            "gds": file_record(ctx["gds_path"]),
            "magicrc_original": file_record(magicrc_original),
            "magicrc_usado": file_record(magicrc),
            "tech": file_record(tech_file),
        },
        "parametros": {
            "PEX_THRESHOLD_MOHM": PEX_THRESHOLD_MOHM,
            "PEX_MINRES_MOHM": PEX_MINRES_MOHM,
            "PEX_MINDELAY_PS": PEX_MINDELAY_PS,
            "PEX_SIMPLIFY": PEX_SIMPLIFY,
            "CTHRESH_FF": CTHRESH_FF,
            "MAGIC_TIMEOUT": MAGIC_TIMEOUT,
        },
        "lvs": lvs,
        "pex": pex,
        "advertencias": warnings,
    }

    write_run_log(work_root, record)
    log("[Magic PEX] FIN")


def main():
    try:
        run_extraction()
    except MacroStop as stop:
        notify_stop(stop)
    except Exception as e:
        log(
            "[Magic PEX] ERROR inesperado: "
            f"{type(e).__name__}: {e}"
        )
        log(
            "[Magic PEX] La ejecución se detuvo. Reporte este mensaje "
            "junto con el archivo GDS y la tecnología usada."
        )


main()
