# Manual para investigación reproducible

**Manual de la versión candidata.** Complementa el [curso](ES.md). No reemplaza la revisión matemática de un problema ni una licencia de publicación.

## Elegí el motor por el problema, no por el número de hipótesis

| Pregunta | Operaciones | Alcance |
|---|---|---|
| ¿Qué regularidades tienen mis datos? | `campaign`, `freeze`, `audit`, `refine` | Registros finitos; no prueba universal |
| ¿Son suficientes mis variables observables? | `observe`, `concept`, `threshold`, `alternation` | Obstrucción relativa a los registros o vocabulario certificado |
| ¿Una congruencia fija implica otra? | `crt`, `modular`, `periodic` | Enunciado literal; certificado o inconclusión |
| ¿Qué divisibilidades se cumplen para m arbitrario? | `divisibility`, `linear`, `affine`, `weighted`, `valuation`, `sharp` | Gramáticas soportadas, enteros y m≥2 |
| ¿Qué hipótesis son redundantes? | `basis`, `discover`, `ranked`, `gaps`, `minimum-modulus` | Banco completo y vocabulario especificado |
| ¿Existe una identidad polinómica de prueba? | `ideal`, `prove`, `prove-batch` | Identidades o cortes acotados; ausencia de prueba no equivale a falsedad |
| ¿Qué pasa con dobles estrellas de raíz cero? | `rooted-*`, `hybrid`, `hybrid-padic`, `gtc-dataset` | Caso restringido; T6 previo cuando corresponde, no GTC |

El [índice de 40 operaciones](../OPERATIONS.md) y el laboratorio dan ejemplos de cada modo. No hace falta dominar todos. Ejecutá `python -B -m researchforge_math describe NOMBRE` para inspeccionar un modo y `python -B -m researchforge_math lab --list` para listar las recetas. Para una receta avanzada, empezá con el ejemplo y modificá una sola variable cada vez. Consultá [compatibilidad](../COMPATIBILITY.md) para componer solicitudes grandes.

## Protocolo de una investigación

1. **Formalizá.** Escribí cuantificadores, dominio, hipótesis y conclusión. Identificá cómo se traduce cada símbolo al formato aceptado. Si no hay traducción exacta, no afirmes que el resultado resuelve el problema original.
2. **Diseñá.** Registrá semillas, generación de ejemplos, fuentes de etiquetas, presupuestos y criterios de exclusión. Reservá datos nuevos antes de mirar resultados, cuando corresponda.
3. **Descubrí.** Ejecutá el motor apropiado. Guardá el JSON original, sin modificarlo, incluidos desconocidos y vacuidad.
4. **Atacá.** Buscá testigos negativos, casos degenerados (cero, negativos, primos pequeños, módulos compuestos) y suposiciones eliminables. Para minimalidad, exigí certificado completo, no solo el primer testigo observado.
5. **Reproducí.** Guardá entradas, banco si corresponde, salida, versión y huellas. Usá `verify`; después `science` donde se soporte. No confíes en todos los campos descriptivos por el mero hecho de que el verificador nativo acepte el certificado.
6. **Interpretá.** Leé el alcance, la cobertura, el estado del auditor y los límites. Separá matemáticas demostradas, observaciones, hipótesis, inferencias y resultados no resueltos.
7. **Comunicá.** Escribí una prueba humana o formal cuando corresponda; citá trabajos anteriores y reconocé la asistencia de IA. Solicitá reproducción externa antes de declarar novedad o solidez general.

## Niveles de evidencia (no son un ranking de dificultad)

- **Muestra finita:** el resultado vale para los registros o la caja indicada. No acredita etiquetas ni universalidad.
- **Testigo explícito:** comprobar premisa verdadera y conclusión falsa basta para refutar un enunciado universal bien traducido.
- **Certificado exacto:** se aplica al lenguaje y supuestos declarados. Puede estar condicionado a un teorema anterior.
- **Contraste independiente:** comprobar si el método alternativo es completo o acotado. `REFERENCE_PARTIAL`, `UNKNOWN_*` y discrepancias nunca equivalen a aprobación universal.
- **Prueba Lean literal:** exportar no es verificar; identificar versión, archivo, axiomas y resultado del núcleo. Una prueba formal no valida por sí sola una traducción informal distinta.
- **Revisión externa:** alguien ajeno al desarrollo examina el razonamiento, la traducción y la evidencia. Todavía no se realizó en este candidato.

El verificador científico usa `reference.status`, `claim_scope` y `coverage`. Consultá [Validación científica](../SCIENTIFIC_VALIDATION.md) para estados y códigos de salida. Los límites de trabajo no son medidas comparables de velocidad entre operaciones. El proceso principal también consume recursos. El sistema no es un sandbox de seguridad.

## Plantilla para registrar un hallazgo

Copiá [EXPERIMENT_TEMPLATE.md](EXPERIMENT_TEMPLATE.md) y completala antes y después de ejecutar. No reemplaces incertidumbre por una cifra subjetiva de confianza. No afirmes «nuevo teorema» sin buscar antecedentes. Si se conoce un resultado, distinguí redescubrimiento, implementación, generalización y teorema original.

**Ejemplo de conclusión correcta:** «En el banco literal de tres predicados de divisibilidad, la implicación m | xy ⇒ (m | x o m | y) es falsa. El certificado encuentra módulo mínimo 4. Reproduje el testigo y el certificado; no afirmo originalidad de esta observación elemental».

**Ejemplo de conclusión incorrecta:** «ResearchForge demostró que todos los productos se comportan así porque probó un millón de hipótesis».

## Cómo comparar herramientas y colaborar

ResearchForge usa métodos especializados; no debe venderse como sustituto de un sistema general de álgebra computacional o de un asistente de pruebas. Para comparar, fijá un dominio común, las mismas entradas, límites de recursos, versiones y criterio de éxito; informá casos no soportados. Lean comprueba enunciados formales y SymPy sirve como comparador para ciertas operaciones algebraicas, pero no se realizó una comparación global de rendimiento. Consultá `reproducibility/science/README.md` y la guía de validación científica para su alcance exacto. No publiques un benchmark de superioridad sin datos reproducibles.

Para contribuir, seguí [CONTRIBUTING.md](../../CONTRIBUTING.md). Una contribución pequeña puede ser un contraejemplo, una corrección de traducción o una prueba que detecte un fallo. Un informe de discrepancia es tan valioso como una demostración. No compartas credenciales, datos sensibles ni contenido ajeno sin permiso.
