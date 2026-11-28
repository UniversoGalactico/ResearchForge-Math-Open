# Aprendé matemáticas con ResearchForge

**Curso de la versión candidata.** Curso local para estudiantes, docentes e investigadores. Nivel inicial: saber multiplicar y dividir enteros. No hace falta programar hasta la última lección.

## Ruta de aprendizaje

| Lección | Qué vas a aprender | Requisito |
|---|---|---|
| 1 | Refutar y demostrar una implicación | División entera |
| 2 | Encontrar el límite de una afirmación | Potencias |
| 3 | Formular tu propio problema | Lógica básica |
| 4 | Descubrir conjeturas con datos | Tablas |
| 5 | Refutar familias de explicaciones | Funciones |
| 6 | Auditar un certificado y exportar a Lean | Archivos JSON |
| 7 | Entender un banco matemático y una cota óptima | Exponentes |
| 8 | Investigar de forma reproducible | Python básico (opcional) |

Trabajá desde la carpeta extraída que contiene `researchforge_math/`. Los comandos usan `python`; si tu sistema usa `python3` o `py -3`, reemplazá solo ese nombre. Requiere Python 3.11+; se probó en Linux con Python 3.13.5. La ventana requiere Tk; la terminal no. En [Inicio](../../START_HERE.md) hay instrucciones de instalación y resolución de problemas. Usá nombres nuevos para resultados: el programa nunca sobrescribe archivos.

## 1. Tu primera refutación

**Objetivo:** distinguir un ejemplo de una prueba. En matemática, `m | x` significa que existe un entero k con x = mk. Una implicación A ⇒ B solo es falsa cuando A es verdadera y B es falsa.

Abrí Studio con `python -B -m researchforge_math studio`, elegí «Divisibilidad de un producto» y analizá. Si no hay pantalla, ejecutá:

```sh
python -B -m researchforge_math checkup --self-test --lang es
python -B -m researchforge_math guide --preset product --lang es --save l1_producto.json
python -B -m researchforge_math guide --replay l1_producto.json --lang es
python -B -m researchforge_math guide --preset true --lang es
python -B -m researchforge_math guide --preset vacuous --lang es
```

Resultado esperado: m=4, x=y=2 refuta «si m divide xy, entonces divide x o y». Los restos son 0, 2 y 2. El motor certifica además que 4 es el módulo mínimo dentro del dominio m entero ≥2. La afirmación «m divide x ⇒ m divide xy» es verdadera: si x=mk, entonces xy=m(ky). Una premisa contradictoria produce verdad vacua, no una observación de una situación realizable.

**Ejercicio 1.** ¿Por qué m=6, x=2, y=3 también refuta la primera afirmación, pero no refuta la segunda? ¿Por qué cien ejemplos positivos no demuestran una ley universal?

## 2. Una refutación que tarda en aparecer

**Objetivo:** entender por qué buscar solo módulos pequeños puede engañar. El ejemplo profundo del banco monomial M281 plantea:

- m no divide x²; m no divide y².
- m² divide xy²; m³ no divide x²y².
- ¿Se sigue que m³ no divide x³y?

```sh
python -B -m researchforge_math guide --preset deep --lang es --save l2_profundo.json
python -B -m researchforge_math guide --replay l2_profundo.json --lang es
```

El contraejemplo certificado es m=480, x=144, y=1000. Los restos en el orden anterior son 96, 160, 0, 55.296.000 y 0. El último cero contradice la conclusión. La minimalidad del módulo no se deduce de este testigo solo: procede de un banco exacto de patrones de divisibilidad. La clasificación histórica de M281 también muestra que hacen falta al menos tres primos distintos para refutar esta afirmación. No confundir esto con la novedad bibliográfica del resultado, que no fue evaluada.

**Ejercicio 2.** Factorizá 480. ¿Qué podés afirmar si tu programa solo prueba módulos hasta 100 y no encuentra un contraejemplo?

## 3. Escribí tu propia afirmación

**Objetivo:** interpretar una solicitud antes de confiar en la respuesta. En Studio podés usar Construir o escribir un enunciado. En el lenguaje textual, `|` significa divide, `!|` no divide, `and` conjunción, `or` disyunción y `=>` implicación. Los paréntesis controlan el alcance. El símbolo `m` es el módulo variable, no una constante asignable.

```sh
python -B -m researchforge_math guide --claim '(m | x and m | y) => m^2 | x*y' --lang es
python -B -m researchforge_math guide --claim '(m | x and m | y) => m | x+y' --lang es
python -B -m researchforge_math guide --claim 'm | x+y => m | x' --lang es
```

Las dos primeras son verdaderas: escribir x=ma e y=mb demuestra las conclusiones. La tercera es falsa: con m=2 y x=y=1, la suma es divisible y x no. La interfaz admite monomios con coeficiente ±1 o formas afines enteras, hasta seis predicados y tres variables; no combina monomios no lineales y sumas arbitrarias. Un error de sintaxis o presupuesto no es una refutación. Leé siempre el enunciado interpretado.

**Ejercicio 3.** Escribí una condición suficiente para que m² divida xy. Luego proponé una condición demasiado fuerte que sea innecesaria y buscá un contraejemplo a su necesidad.

## 4. Conjeturas a partir de datos

**Objetivo:** separar descubrimiento de validación. En la pestaña de datos de Studio podés explorar un CSV con columnas enteras y objetivo 0/1. Este curso usa registros sintéticos de la propiedad «6 divide xy». Los datos de entrenamiento y contraste son distintos en x,y. Eso no garantiza independencia de procedencia: comparten la misma regla generadora.

```sh
python -B -m researchforge_math table --csv docs/learning/training.csv --limit 100 --lang es --save l4_datos.json
python -B -m researchforge_math table --csv docs/learning/training.csv --challenge docs/learning/challenge.csv --analysis audit --limit 100 --lang es --save l4_contraste.json
python -B -m researchforge_math table --replay l4_contraste.json --lang es
```

El primer informe clasifica hipótesis según los registros. El segundo congela las hipótesis usando solo entrenamiento y las examina sobre el contraste. Una hipótesis superviviente no es un teorema. El número de demostraciones universales es cero. Una refutación en datos solo tiene valor matemático si la fila y la etiqueta son correctas. No incluyas información personal ni archivos confidenciales: guardar sesiones incluye los datos.

**Ejercicio 4.** Considerá la hipótesis «si x ≥ 0, entonces 6 divide xy». Buscá una fila contraria en los datos. ¿Por qué no conviene modificar el conjunto de contraste cada vez que una hipótesis falla?

## 5. Refutar una familia entera de fórmulas

**Objetivo:** detectar observables insuficientes. Los registros de `collisions.json` son (x,y,P): (1,1,0), (1,2,1), (2,1,1). Si solo se conoce x, las primeras dos filas tienen igual x y distinta P. Si solo se conoce y, la primera y la tercera tienen igual y y distinta P. Ninguna función de x solo, y solo, ni sin variables, puede decidir P en esos registros.

```sh
python -B -m researchforge_math run observe docs/learning/collisions.json --output l5_observables.json
python -B -m researchforge_math verify docs/learning/collisions.json l5_observables.json
python -B -m researchforge_math science docs/learning/collisions.json l5_observables.json --output l5_auditoria.json
python -B -m researchforge_math lab --recipe concept --lang es
```

Esperá 3 de 4 subconjuntos refutados en el ejemplo de observables. La colisión es un certificado contra toda función de ese vocabulario sobre los registros declarados. Que el conjunto {x,y} separe estos tres registros no garantiza suficiencia universal. El laboratorio `concept` usa, en cambio, un banco literal de patrones certificados.

**Ejercicio 5.** Agregá mentalmente (1,1,1). ¿Qué sucede ahora con la posibilidad de una función de x e y? ¿Qué deberías investigar antes de hacer una afirmación sobre la propiedad real?

## 6. Reproducí y auditá un resultado

**Objetivo:** distinguir certificado, contraste independiente y prueba formal. Un secuente de congruencias es una implicación entre condiciones de restos. El ejemplo literal `crt-false` tiene un contraejemplo entero. El auditor científico usa una enumeración independiente del período común cuando cabe en el presupuesto.

```sh
python -B -m researchforge_math example crt-false --output l6_pregunta.json
python -B -m researchforge_math run crt l6_pregunta.json --output l6_resultado.json
python -B -m researchforge_math verify l6_pregunta.json l6_resultado.json
python -B -m researchforge_math science l6_pregunta.json l6_resultado.json --output l6_auditoria.json
python -B -m researchforge_math science-lean l6_pregunta.json l6_resultado.json --output l6_prueba.lean
```

Abrí los JSON en un editor de texto. Esperá `verified: true` y `REFERENCE_AGREES` en `reference.status`. Leé también `claim_scope` y `coverage`. `AUDIT_AVAILABLE` solo no es suficiente. `science-lean` exporta texto; si obtenés un Lean confiable compatible, podés ejecutar `lean l6_prueba.lean` y examinar los axiomas. El curso no instala Lean ni promete que cualquier versión acepte la fuente. La fase 4 comprobó 562 declaraciones literales en Lean 4.36.0; no todas las leyes del motor.

**Ejercicio 6.** Hacé una copia del informe y cambiá un carácter del testigo sin actualizar su hash. Intentá verificar la copia. ¿Un hash válido prueba autoría? ¿Un desacuerdo entre verificadores prueba que la conjetura es falsa?

## 7. De ejemplos a leyes exactas

**Objetivo:** leer un banco certificado de predicados. Para dos variables, `[1,0,1]` representa m | x, `[0,1,1]` representa m | y y `[1,1,1]` representa m | xy. El último entero es la potencia del módulo. Los índices de los predicados empiezan en cero. El banco clasifica patrones realizables para todos los módulos enteros m ≥2, no solo ejemplos pequeños.

```sh
python -B -m researchforge_math example divisibility-small --output l7_banco_entrada.json
python -B -m researchforge_math run divisibility l7_banco_entrada.json --output l7_banco.json
python -B -m researchforge_math example decide --output l7_pregunta.json
python -B -m researchforge_math run decide l7_pregunta.json --bank l7_banco.json --output l7_resultado.json
python -B -m researchforge_math verify l7_pregunta.json l7_resultado.json --bank l7_banco.json
python -B -m researchforge_math lab --recipe sharp --lang es
python -B -m researchforge_math lab --recipe rooted-factor --lang es
```

La consulta `decide` refuta la ley del producto. En `sharp`, de m⁵ | x³ y m⁷ | y⁴ se obtiene la cota racional 2·5/3+3·7/4=103/12 sobre la valuación normalizada de x²y³. El exponente entero garantizado máximo es 8: la cota racional se redondea hacia abajo para una garantía uniforme sobre m; el motor construye la evidencia de que 9 no se garantiza. Para verlo a mano, con m=p¹², x=p²⁰, y=p²¹, x²y³=p¹⁰³ y 9·12=108>103. La receta de árboles, en cambio, trata una clasificación restringida de dobles estrellas con raíz cero. No demuestra ni refuta la conjetura general de los árboles graciosos (GTC).

**Ejercicio 7.** ¿Por qué el ejemplo con m=p¹² es suficiente para descartar el exponente 9? ¿Por qué un árbol sin etiquetado de raíz cero podría seguir siendo gracioso?

## 8. Tu primera investigación reproducible

**Objetivo:** poder entregar un resultado a otra persona. Guardá pregunta literal, supuestos, datos y su procedencia, versión, comandos, presupuestos, resultado, auditoría y limitaciones. Comprobá que un contraejemplo cumple la premisa y contradice la conclusión. No publiques datos privados ni informes no autorizados.

Si sabés Python, esta API utiliza las mismas rutas que la terminal. Ejecutá desde la carpeta del código fuente (si guardás el archivo en otra carpeta, instalá primero el wheel de la versión o configurá el entorno de importación):

```python
from researchforge_math.api import run, verify
q = {"variables": 2, "atoms": [[1, 0, 1], [0, 1, 1], [1, 1, 1]]}
bank = run("divisibility", q)
claim = {"request": q, "formula": ["implies", 2, ["or", 0, 1]]}
report = run("decide", claim, bank=bank)
assert verify(claim, report, bank=bank)["verified"] is True
print(report["status"])
```

El resultado esperado es una refutación, no una prueba de la fórmula original. Para continuar, consultá el [manual de investigación](RESEARCH_ES.md), el [índice de operaciones](../OPERATIONS.md) y la [validación científica](../SCIENTIFIC_VALIDATION.md).

**Ejercicio 8.** Elegí una de tus afirmaciones. Antes de ejecutarla, anotá el dominio, qué cuenta como contraejemplo y qué resultado aceptarías como evidencia de verdad. Después de ejecutar, intentá que otra persona reproduzca el informe sin explicaciones adicionales.

## Soluciones orientativas

1. Con 6, el producto 2·3 es divisible y los factores no. La segunda implicación no puede refutarse con ese caso porque su premisa m | x es falsa. Una colección finita positiva no cubre todos los enteros.
2. 480 = 2⁵·3·5. Solo podés decir que no apareció un contraejemplo dentro del dominio efectivamente examinado. No deducís universalidad.
3. Basta m | x y m | y. No es necesaria: m=4, x=16, y=1 da 16 divisible por m² aunque m no divide y.
4. Por ejemplo x=1, y=1. Cambiar el contraste tras ver sus errores introduce selección y puede ocultar refutaciones; reservá datos nuevos para la siguiente ronda.
5. Se refutan también todas las funciones de (x,y) en esos registros. Revisá etiquetas contradictorias, variables omitidas y procedencia antes de concluir algo del problema real.
6. Una modificación rompe la consistencia del informe. Los hashes no identifican al autor ni certifican la matemática. Un desacuerdo indica que hay que investigar ambos métodos.
7. Con esos exponentes, las premisas se satisfacen con igualdad y el producto no es divisible por p¹⁰⁸. La restricción de raíz cero es más fuerte que la existencia de algún etiquetado gracioso.
8. No existe respuesta única. Usá la plantilla del manual y conservá también los resultados inconclusos.

**Siguiente paso:** reproducir un resultado que no hayas generado vos y documentar una duda concreta. La investigación abierta empieza con resultados comprobables, no con promesas de resolver problemas abiertos.
