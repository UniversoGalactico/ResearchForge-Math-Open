# ResearchForge Math — empezá aquí / start here

**Versión candidata 3.75.0rc3 / Release candidate 3.75.0rc3.**

[Curso en español / English course](docs/learning/INDEX.md) — eight lessons, exercises and reproducible examples.

## Español

ResearchForge estudia afirmaciones matemáticas exactas. No requiere cuenta, API, acceso a IA ni conexión después de obtener Python y este paquete.

### 1. Abrí la herramienta

- Si no tenés Python 3.11 o posterior, obtenelo de [python.org](https://www.python.org/downloads/). Para la ventana gráfica, necesitás Tcl/Tk. En Windows elegí un instalador de Python con Tcl/Tk y el lanzador `py`. En macOS usá una distribución de Python con Tk; en Linux Tk puede ser un paquete del sistema, por ejemplo `python3-tk` en algunas distribuciones. El asistente de terminal no necesita Tk.
- Extraé **todo** el ZIP. No ejecutes archivos desde el visor del ZIP. Abrí la carpeta que contiene `researchforge_math/` y, si tu sistema tiene la asociación adecuada, abrí `START_RESEARCHFORGE.py` con Python.
- Si no funciona el doble clic, abrí una terminal en la carpeta que contiene `researchforge_math/`. En Windows podés abrir esa carpeta en el Explorador, escribir `cmd` en la barra de dirección y presionar Enter. En macOS/Linux abrí una terminal en la carpeta extraída (o usá `cd` con su ruta entre comillas).

Windows:

```text
py -3 -B -m researchforge_math studio
```

macOS/Linux:

```text
python3 -B -m researchforge_math studio
```

Si no aparece una ventana, sustituí `studio` por `checkup --self-test` para diagnosticar el entorno, o por `guide` para utilizar el menú en terminal. No se descarga nada automáticamente. El flujo de terminal desde código fuente pasó CI nativa en Windows y macOS; la experiencia gráfica y las instrucciones de instalación para principiantes todavía necesitan comprobación externa.

### 2. Tu primer resultado, sin programar

En Studio, elegí «Divisibilidad de un producto» y presioná **Analizar**. El resultado esperado es **REFUTADA**, con m=4, x=2, y=2. El producto 4 es divisible por 4, pero ninguno de los dos factores lo es. El programa comprueba cada resto y reproduce el certificado.

Después elegí «Una implicación verdadera» y «Premisa imposible». La primera se demuestra en el lenguaje soportado. La segunda es vacuamente verdadera: no existe un caso que cumpla su premisa. No deben interpretarse como el mismo tipo de hallazgo.

Guardá una sesión con **Guardar** y un nombre nuevo; **Abrir** vuelve a comprobar la afirmación, su solicitud y el certificado. Nunca se sobrescribe un archivo existente. El programa no firma digitalmente los informes. Compartir una sesión implica compartir sus datos; revisalos antes de hacerlo.

**Construir** permite combinar hasta dos predicados en la premisa y dos en la conclusión usando listas desplegables. Si preferís escribir, por ejemplo:

```text
m | x*y => (m | x or m | y)
(m | x and m | y) => m^2 | x*y
(m | x and m | y) => m | x+y
```

El dominio es m entero ≥ 2 y variables enteras x, y, z. Se admiten potencias de 1 a 6, monomios de coeficiente ±1 o formas afines (sumas, diferencias, coeficientes enteros de valor absoluto ≤64), `!|`, `not`, `and`, `or`, paréntesis e implicación `=>`. También `∣`, `∤`, `⇒`, `∧`, `∨`, `¬`, `·`, `²`, `³` y los operadores `y`, `o`, `no` en contexto lógico. Hasta seis predicados distintos y 512 caracteres. No se acepta una mezcla no lineal de monomios y sumas, código ni texto libre. Revisá la afirmación interpretada.

El ejemplo de refutación profunda reproduce m=480, x=144, y=1000. Si un presupuesto impide completar el certificado, se informa que no hay resultado verificado. Las cifras de patrones realizables no son un recuento de enteros probados: la cobertura proviene del motor aritmético exacto.

Atajos: Ctrl+Enter analiza; Ctrl+S guarda; Ctrl+O abre; Ctrl+Shift+V verifica; F1 muestra ayuda. Tab y Shift+Tab recorren los controles principales. En Ayuda podés aumentar/reducir el tamaño del texto de entrada y resultados. No se ha evaluado con lectores de pantalla.

### 3. Investigá tus propios datos

Abrí **Explorar datos CSV**. El ejemplo incluido representa si un producto es divisible por 6. Exportá la plantilla para conocer su estructura:

```csv
x,y,target
1,2,0
2,3,1
```

Es solo un fragmento ilustrativo, no una entrada suficiente para generar hipótesis. El CSV real puede contener hasta 2.000 registros, entre 2 y 9 columnas con nombres únicos (letras, números y `_`), enteros de hasta 18 dígitos, y la columna objetivo con valores 0/1. Codificación UTF-8, separador coma, punto y coma o tabulación. Indicá el nombre del objetivo.

| Análisis | Qué hace |
|---|---|
| `campaign` | Genera y contrasta hasta 10.000 hipótesis dentro de un conjunto de registros. Requiere al menos ocho vectores distintos y ambas clases. |
| `observe` | Busca registros con observables iguales y etiquetas distintas. Puede refutar toda una familia de funciones dependientes de esos observables. Requiere ambas clases; permite dos registros contradictorios con los mismos observables. |
| `audit` | Congela hipótesis usando un CSV y las contrasta con un segundo CSV. Los observables no pueden solaparse y las columnas deben coincidir en nombre y orden. No garantiza independencia en la procedencia de los datos. |

**En los tres casos el resultado se limita a los datos declarados. No certifica la corrección de sus etiquetas ni la verdad universal de una hipótesis.** El modo `campaign` rechaza etiquetas incompatibles para un mismo vector; usá `observe` si querés investigar esa contradicción.

### 4. Laboratorio matemático avanzado

Abrí **Laboratorio**. Elegí cualquiera de las 40 operaciones originales y ejecutá su ejemplo. Los requisitos previos (bancos, campañas, certificados) se preparan y verifican automáticamente. El estado del motor y su ámbito aparecen junto al resultado. Usá «Ver sesión» para inspeccionar los datos y «Guardar» para conservarlos completos.

En 13 operaciones está habilitado **Configurar**: permite editar números, vectores y matrices sin JSON. Las demás admiten solicitudes JSON explícitas y, si corresponde, bancos certificados. También podés cargar una sesión de banco previamente guardada en el laboratorio. Las formas usan comas y una fila por línea, con ejemplos ya rellenados y límites conservadores. Sin Tk, `lab --configure` ofrece las mismas 13 configuraciones en la terminal. No todas las configuraciones acabarán dentro del presupuesto. Los modos que producen registros también permiten exportarlos mediante **Datos CSV**; por ejemplo, `gtc-dataset` genera un CSV que puede reabrirse en el explorador usando el objetivo `root_zero`. Ese objetivo no es la propiedad graciosa general.

Las operaciones de exportación Lean solo generan y reproducen fuente Lean. No la comprueban en su núcleo. Los árboles estudiados son dobles estrellas subdivididas con requisito de raíz cero; no prueban ni refutan GTC general. Ver `docs/ACCESSIBILITY.md` y `docs/OPERATIONS.md` para los detalles.

### 5. Alternativa por terminal

En las siguientes instrucciones, sustituí `python` por `py -3` o `python3` si tu sistema lo requiere:

```text
python -B -m researchforge_math guide --preset product --save mi_sesion.json
python -B -m researchforge_math guide --replay mi_sesion.json
python -B -m researchforge_math guide --claim "m | x^2 => m | x"
python -B -m researchforge_math table --demo --analysis campaign
python -B -m researchforge_math table --demo --analysis observe
python -B -m researchforge_math table --demo --analysis audit
python -B -m researchforge_math table --csv entrenamiento.csv --challenge contraste.csv --analysis audit --target clase
python -B -m researchforge_math lab --list
python -B -m researchforge_math lab --recipe smallest-counterexample
python -B -m researchforge_math lab --configure prime --field prime=101
python -B -m researchforge_math lab --recipe gtc-dataset --export-csv arboles.csv
python -B -m researchforge_math table --csv arboles.csv --target root_zero --analysis observe
python -B -m researchforge_math checkup --self-test
```

Usá nombres de salida nuevos. El comando `--help` explica opciones, y `--lang en` cambia el idioma de los asistentes. El código de salida 0 indica reproducción aceptada cuando se ejecuta un análisis; no significa que la afirmación sea verdadera. 2 indica entrada/operación inválida; 3, resultado no verificado o incompleto en el asistente. No todos los modos avanzados tienen la misma semántica de estados.

---

## English

ResearchForge explores explicit mathematical claims without an AI subscription, account, API key, or internet connection after obtaining Python and this package.

### 1. Open the tool

Install Python 3.11+ from [python.org](https://www.python.org/downloads/) if necessary. A Python installation with Tcl/Tk is needed for the graphical workspace, not for the terminal guide. On some Linux distributions Tk is a separate system package, such as `python3-tk`. Extract the **entire** ZIP. Open the directory containing `researchforge_math/`. Try opening `START_RESEARCHFORGE.py` with Python; if the file association does not work, open a terminal in that folder and run:

- Windows: `py -3 -B -m researchforge_math studio --lang en`
- macOS/Linux: `python3 -B -m researchforge_math studio --lang en`

If no graphical window appears, replace `studio` with `checkup --self-test` or `guide`. Source command-line operation passed Windows and macOS CI; native GUI and novice installation experience still need independent checks.

### 2. First result

Select Product divisibility and click Analyze. Expected: **REFUTED**, m=4, x=y=2. The product is divisible by 4, neither factor is. The result shows division remainders and the certified truth-pattern counts. Try A true implication and Impossible premise; the latter is vacuously true. Save a session with a new filename, then Open it to replay. Certificates are not digital signatures; session files contain your data.

Use **Build** to assemble an implication with dropdowns. Or type a formula: `m | x*y => (m | x or m | y)`. Try `(m | x and m | y) => m | x+y`. Domain: integer m ≥ 2, integer x, y, z. Supports powers 1–6, coefficient ±1 monomials or affine forms (integer coefficients of magnitude ≤64), `!|`, `not`, `and`, `or`, parentheses and `=>`. Also Unicode math equivalents and Spanish operators in logical context. Up to six predicates and 512 characters. No arbitrary nonlinear mixes, free-form prose or executable code. Review the interpreted formula before interpreting its result. Budget exhaustion is not a proof or refutation.

Ctrl+Enter analyzes, Ctrl+S saves, Ctrl+O opens, Ctrl+Shift+V verifies, F1 displays help. Tab and Shift+Tab navigate the main controls. Help includes larger/smaller input and result text. Screen-reader behavior is not yet independently evaluated.

### 3. Own data

Open **Explore CSV data**. Try the built-in product-divisibility dataset, then export a template. Import UTF-8 CSV with 2–9 uniquely named columns, integer values up to 18 digits and a 0/1 target column; at most 2,000 records. Comma, semicolon or tab delimiter. `campaign` generates up to 10,000 hypotheses; at least eight distinct vectors and both labels required. `observe` finds opposite-label collisions, even two rows with identical features. `audit` freezes hypotheses on the training file before evaluating a second file with matching columns and disjoint feature vectors. It does not establish independent data provenance.

**All three modes concern the declared data, not universal theorems or independently validated labels.**

### 4. Advanced laboratory

Open Laboratory to browse all 40 original operations. Each example prepares prerequisites and replays its certificate. Thirteen operations additionally offer numerical forms under Configure or the terminal command `lab --configure`. Other custom inputs use explicit JSON, plus a compatible certified bank when needed. Modes with records can export them as CSV for the data workspace; for instance the restricted `gtc-dataset` target is `root_zero`, not general gracefulness. A saved lab bank session can also be loaded. Exported Lean source is not a Lean kernel proof check. Tree results concern restricted root-zero subdivided double stars, not general GTC. Inspect the full report before drawing conclusions.

### 5. Terminal alternative

The Spanish commands above work with `--lang en`; use your platform's Python launcher. For example `python -B -m researchforge_math guide --preset product --lang en`, `python -B -m researchforge_math table --demo --analysis audit --lang en`, `python -B -m researchforge_math lab --list --lang en`. Exit status 0 means accepted replay when running an analysis, not that the claim is true. Existing outputs are never overwritten.

## Tested environments / Entornos probados

Linux x86-64 with Python 3.13.5 and Tk 8.6 under a virtual X display. The release candidate is `3.75.0rc3`; use a fresh environment. Older rc1 wrapper certificates and sessions must be replayed with rc1 (see docs/COMPATIBILITY.md). Source command-line CI passed 12 combinations of Linux, Windows and macOS with Python 3.11–3.14. Native GUI coverage outside Linux, assistive technologies and actual independent novice users still require testing. The original 68 engine files are unchanged. Nothing in this guide authorizes publication.
