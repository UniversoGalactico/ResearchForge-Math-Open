# ResearchForge Math 3.75 — RF-M281 Deep Discovery

Extensión aditiva de 3.74. El núcleo histórico, M279, M280 y MCP permanecen intactos; el directorio interno conserva su nombre por compatibilidad. Python 3.11+; los módulos nuevos usan biblioteca estándar y componentes históricos incluidos. Lean 4.36.0 es opcional para reproducir los archivos `.lean` (no se incluye binario en esta distribución compacta). No es un demostrador general ni una solución de GTC.

## Ejecución

Desde el directorio interno extraído:

```bash
python rf_m281.py --help
python rf_m281.py pipeline examples/m281/pipeline.json --output result.json
python rf_m281.py pipeline examples/m281/pipeline.json --verify result.json
python rf_m281.py weighted examples/m281/weighted_bank.json --output bank.json
python rf_m281.py weighted examples/m281/weighted_bank.json --verify bank.json
python rf_m281.py discover examples/m281/weighted_bank.json --kind weighted --bank bank.json --output laws.json
python -m unittest discover -s tests/m281 -v
python verify_m281_evidence.py /path/to/extracted/evidence
```

`pipeline` toma un banco con `kind`, `request`, consultas booleanas, solicitudes de conceptos y opciones (ver ejemplo). Produce un certificado del banco, clasificación de todas las implicaciones conjuntivas con conclusión literal, base irredundante opcional, mínimo módulo de refutación cuando corresponde, y síntesis de conceptos. `--verify` verifica los certificados completos; una salida `UNKNOWN`, `INCOMPLETE_BANK` o ranking incompleto no certifica universalidad. Los límites de tamaño, tiempo y memoria son explícitos, no garantías de compleción para problemas arbitrarios. Los certificados describen el problema codificado, no validan automáticamente su traducción desde otro problema matemático.

### Motores

- `crt`: mejora el verificador periódico M280 separando factores primos coprimos y componentes de variables, con búsqueda podada. Un testigo CRT reconstruido refuta exactamente; si se agota presupuesto devuelve desconocido. `lean-crt` exporta pruebas literales. Los 125 casos antes desconocidos se resolvieron (120 demostraciones comprobadas en Lean, 5 refutaciones).
- `valuation` / `sharp`: optimización exacta de exponentes de divisibilidad de monomios positivos vía desigualdades de valuaciones y certificados racionales primal-dual; permite refutar el siguiente exponente candidato con un primo y exponentes enteros.
- `divisibility`, `gaps`, `minimum-modulus`: banco booleano de divisibilidad de monomios por potencias de un módulo arbitrario m>=2; cierre por intersección de patrones locales y búsqueda exacta del módulo mínimo. Incluye negación, disyunción y conjunción; descubre fallos local-global.
- `modular`: banco de congruencias polinómicas con módulos constantes; descomposición CRT, valuaciones cuando son aplicables, enumeración acotada en otros casos.
- `linear`, `affine`, `weighted`: formas lineales y afines con potencias del módulo arbitrario. Certificados de Smith, conteos exactos, inversión de Möbius; búsqueda de excepciones en primos y exponentes. `ranked` ordena refutaciones por módulo mínimo y elimina premisas que no aumentan la dificultad de refutación.
- `ideal`: identidades polinómicas ponderadas (búsqueda de grado acotado), saturación entera y cobertura de primos; si no encuentra demostración, busca contraejemplos con levantamiento p-ádico. No pertenecer a un espacio truncado solo refuta esa clase de certificados. `lean-ideal` exporta identidades y pruebas de divisibilidad con multiplicador uno.
- `observe`: colisiones de observables que refutan funciones enteras; `threshold` / `alternation`: obstrucciones para separadores lineales o polinómicos sobre una recta; `concept`, `basis`: síntesis de fórmulas y base lógica irredundante relativa al banco completo.
- `rooted-hunt`, `rooted-bank`, `rooted-factor`, `hybrid`, `hybrid-padic`: oráculos restringidos de GTRE T6, colisiones, certificados de factorización y etiquetados comprimidos. `asymptotic`: estabilidad de signos en rayos afines. `prime`: primalidad con certificado Lucas recursivo; propuestas probabilísticas no se aceptan como pruebas.

## Fundamentos de exactitud

**Colisiones:** si dos objetos tienen el mismo vector observable y diferente verdad, ninguna función de ese vector decide la propiedad. Una máscara de igualdad certifica todos sus subconjuntos. Ausencia de colisión finita no demuestra suficiencia universal. En 5050 configuraciones, 205248 de 262144 subconjuntos son refutados por cuatro pares; la búsqueda completa fue reproducida. Se presupone la interpretación correcta de los registros.

**Monomios:** para cada primo p|m, t=v_p(m)>0 y u_i=v_p(x_i), cada predicado monomial se traduce a una desigualdad racional homogénea normalizada por t. Las variables cero se representan por valuaciones suficientemente grandes para satisfacer todos los límites relevantes. Estrictas negaciones se comprueban con márgenes racionales positivos. La factibilidad/inviabilidad tiene certificado racional; escalando denominadores se construyen exponentes enteros y un módulo potencia de primo. Para m compuesto, la verdad global es la intersección de verdades locales. Todo conjunto finito de patrones locales puede realizarse simultáneamente con primos distintos y CRT o productos. El cierre por intersección es completo; las fórmulas booleanas se evalúan sobre él. Para un módulo mínimo, un producto con k predicados no necesita más de k factores primos indispensables (cada factor indispensable debe eliminar un predicado diferente); se conservan estados AND y costos enteros, y se consideran los menores primos para cada patrón realizable. Los límites de búsqueda incompleta no certifican minimalidad.

**Ley determinantal ponderada:** para m>=2, E=max(e_i), restricciones m^e_i | (A_i x+c_i). Multiplicar fila i por m^(E-e_i) y trabajar módulo m^E. Para cada subconjunto R de filas independientes, D_R es el MCD positivo de sus menores de orden |R|; w_R=sum(e_i). El tamaño de imagen de la matriz escalada es

```
I(A) = lcm_R( m^w_R / gcd(m^w_R,D_R) )
```

Se incluye R vacío (término 1). Prueba: fijar p|m, t=v_p(m). Los invariantes de Smith tienen valuaciones alpha_1<=...<=alpha_r. El logaritmo p-ádico del tamaño de imagen es sum_i max(0,Et-alpha_i) = max_j(jEt-v_p(delta_j)), donde delta_j es el MCD de menores de orden j. Cada menor escalado tiene valuación t*sum_R(E-e_i)+v_p(det), de modo que el máximo equivale a max_R(t*w_R-v_p(D_R)). Esto prueba la fórmula primo por primo. El sistema afín es consistente exactamente cuando I(A)=I([A|c]); si lo es, tiene m^(E*d)/I(A) soluciones módulo m^E. La inclusión-exclusión (inversión de Möbius) transforma conteos de intersecciones en conteos exactos de patrones.

Fuera de los primos divisores de los D_R, todas las valuaciones son cero. En primos excepcionales las envolventes max de rectas de pendiente entera se estabilizan cuando t supera la máxima valuación. Los conteos de cola son polinomios en p^t. Se calcula una cota de raíces y se analiza el prefijo finito; un polinomio no nulo que cuenta soluciones es positivo más allá de la cota. Primos genéricos suficientemente grandes son sustituibles por los primeros k primos genéricos más allá de la cota, a exponente uno. Esto permite determinar el menor módulo de cada patrón, cuando los presupuestos se completan. Se prueban los casos límite contra enumeración directa; no se afirma formalización Lean de toda esta ley ni novedad bibliográfica.

**Identidades ponderadas:** una identidad c*g=sum h_i*prod f_j^k_ij prueba divisibilidad por m^e si para cada p|m la valuación garantizada de cada término es >= e*v_p(m)+v_p(c). Para p que no divide c, basta el peso de los productos; para los demás se usan las valuaciones de coeficientes y peso extra, o identidades alternativas que cubren ese primo. Smith comprueba la pertenencia al espacio entero generado por monomios de grado acotado. Que una identidad no exista dentro de ese límite no refuta la afirmación matemática. Los testigos p-ádicos de falsedad se reevalúan directamente en enteros.

## GTRE: obstrucciones estructurales, no refutación de GTC

Fuente matemática anterior: GTRE V3.2, `M27_Y_CONTINUACIONES/DOCUMENTOS/GTRE_M27_AG07_MASSIVE_REFUTATION_ENGINE/THEOREMS.md`, T6. La doble estrella subdividida de parámetros a,b tiene m+1 vértices con m=a+b+2. La clasificación T6 de raíz cero en el centro permite una orientación con segunda rama de k hojas si existe divisor d de m, 1<=d<=m/2, tal que j=k-(m/d-2) cumple 0<=j<=d-1 y (d par o j par). La comprobación evalúa ambas orientaciones. Un certificado positivo usa el ciclo d,2d,...,m-d, j/2 pares de reflexión en el intervalo superior y el punto fijo si j impar. La factorización completa certificada enumera todos los divisores, por lo que la ausencia de orientación válida da una refutación restringida. El oráculo depende de T6, que no se demuestra aquí desde cero; árboles sin raíz cero pueden ser graciosos sin esa condición.

**Obstrucción de grado:** para m=2p, p primo impar, y 1<=a<=b, T6 da raíz cero si a es par o a pertenece a {p-2,p-1}. En el tramo a=1,...,p-3 la verdad alterna. Un único polinomio real cuyo signo clasifique la propiedad necesita grado >=p-4 (cada cambio de signo necesita raíz; convenciones con ceros solo reducen la cota para combinaciones de signos, no para separación estricta). Para una combinación booleana de signos, cada raíz puede afectar como máximo dos intervalos adyacentes; suma de grados >=ceil((p-4)/2). No hay vocabulario fijo de signos polinómicos que clasifique todos los tamaños.

**Obstrucción híbrida:** para cualquier banco finito fijo de signos polinómicos y congruencias con módulos constantes, junto con los invariantes seleccionados (m, primalidad de m, MCD de a,b con m y entre sí, MCD de la diferencia con m, paridades y valuaciones 2-ádicas), es posible construir una colisión. Elegir primo q>=7 de modo que las formas homogéneas líderes no se anulen en (1,q-1), excepto polinomios cero. Para m=q*p con p primo grande, T6 da orientaciones admisibles precisamente para k impar entre q-2 y p+q-3 (los divisores p y q proporcionan dos intervalos solapados). Tomar a=p+q-5, b=(q-1)p-q+3 y a'=a+L,b'=b-L con L=mcm(4,q,q-2,módulos). C=q(q-5)+2, N=mcm(4,q,C,C+qL,módulos). Elegir p=1 mod N arbitrariamente grande (Dirichlet). La primera orientación a es impar y admisible, a' excede el intervalo, b,b' pares. Los MCD con m son 1: módulo q las tres cantidades a,b,b-a son -4,2,6 y módulo p son constantes no cero para p grande. MCD(a,b)=MCD(a,C)=1 pues a=q-4 mod C y C=-2 mod (q-4); el caso trasladado usa C+qL-q(q-4+L)=2-q, y L múltiplo de q-2. Las paridades y v2 coinciden por p=1 mod4. Los signos de cada polinomio se estabilizan porque el término líder no cambia al trasladar por L; una cota explícita es 1+sum(|coeficientes inferiores|)/|coeficiente líder|. No se aplica a módulos variables ni a factorización completa.

**Extensión p-ádica:** incluir finitísimas valuaciones v_r(f(a,b)) de polinomios enteros, r primo fijo. En el rayo bueno, expandir f en p=1; si c_s es el primer coeficiente no cero, elegir E>v_r(c_s) y E>=v_r(N_base). Forzar p=1+r^E mod r^(E+1). Entonces v_r(f)=sE+v_r(c_s). Hacer L múltiplo de r^K con K>sE+v_r(c_s), K>v_r(C), K>E. Esto mantiene dicha valuación al trasladar. Un polinomio no cero no es idénticamente cero en el rayo elegido (criterio homogéneo); los polinomios cero tienen valuación infinita en ambos. Las progresiones de cada r son compatibles con N y forman una clase coprima a su módulo; Dirichlet da primos arbitrariamente grandes. El certificado de un ejemplo concreto verifica sus observables y primalidad, sin depender de un test probabilístico. El teorema de infinitud usa Dirichlet, no está formalizado completamente aquí.

## Resultados reproducibles

Cuatro bancos de 10 predicados, 393660 candidatos cada uno:

| Banco | No vacuas demostradas | Refutadas | Premisas imposibles | No vacuas mínimas por eliminación |
|---|---:|---:|---:|---:|
| Monomios | 38912 | 96256 | 258492 | 71 |
| Lineal | 51020 | 106600 | 236040 | 774 |
| Afín | 46251 | 94143 | 253266 | 430 |
| Afín ponderado | 41600 | 81040 | 271020 | 260 |

Total 1574640 candidatos sintácticos, no teoremas originales independientes. La base del banco monomial tiene 29 cláusulas primas, 20 forman una base irredundante. 7616 leyes localmente no vacuas en potencias de primo fallan al mezclar primos. 480 refutaciones requieren >=3 primos distintos. Ejemplo mínimo m=480, x=144, y=1000: m no divide x² ni y², m² divide xy², m³ no divide x²y²; pero m³ sí divide x³y. Cada eliminación de una premisa baja el menor módulo de refutación.

Lean 4.36.0: cuatro archivos en `formal/m281`, 120 demostraciones modulares literales, más principios de cobertura, identidades y lemas auxiliares. Los logs se incluyen en evidencias. No se afirma que las 177783 leyes no vacuas se hayan demostrado individualmente en Lean: se clasifican mediante bancos exactos y verificadores aritméticos. Los puentes de valuación, Smith, Dirichlet y T6 son argumentos matemáticos documentados, no toda una biblioteca formalizada. No se realizó revisión bibliográfica de novedad ni toda la suite histórica. Los nuevos modos son CLI y no cambian el protocolo MCP.
