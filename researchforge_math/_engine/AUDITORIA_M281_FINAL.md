# Auditoría RF-M281

- 41 pruebas nuevas, 13 M279 y 9 M280; 63 pruebas de regresión enfocada. No se ejecutó toda la suite histórica.
- Reproducción conjunta de 16 grupos de certificados por `verify_m281_evidence.py`.
- Lean 4.36.0 aprobado por el auditor de identidad de M272; 167 declaraciones con auditoría de axiomas, incluyendo 120 implicaciones modulares rescatadas. No hay afirmación de certificación Lean de los 1.57 millones de candidatos.
- Los cuatro bancos son completos dentro de sus lenguajes acotados y los certificados se verifican por separado. Los resultados de observación de GTRE distinguen refutación estructural de insuficiencia de datos.
- T6 es un resultado previo de GTRE. Las obstrucciones nuevas son relativas al requisito de raíz cero y al vocabulario fijo descrito; no refutan GTC.
- Los candidatos no son independientes y su novedad bibliográfica no fue evaluada. No hay garantía de resolver problemas arbitrarios.
- Los archivos históricos del manifiesto 3.74 se conservan byte por byte. Los nuevos modos son locales por CLI; no modifican MCP. La distribución compacta no incluye el ejecutable de Lean.
