# AGENTS.md

Guía para agentes que trabajan en este repositorio (Lean 4, sin Mathlib).

## Alcance

- Solo la Constitución de 2008 (`LeyesEcuador/Constitucion/`). No ampliar Código del Trabajo,
  COIP, COGEP ni COOTAD.
- Cada artículo del 1 al 444 tiene una fila en `data/cobertura-constitucion.csv` con estado
  `formalizado`, `sin_regla` o `pendiente`. Es la fuente de verdad del avance.

## Antes de escribir código

Leer `README.md`, `docs/interpretaciones.md`, `docs/fuentes.md`, `docs/chequeos.md` y dos módulos
existentes (`Asamblea.lean`, `FuncionJudicial.lean`). Copiar su patrón.

## Flujo por lote

1. Leer el texto vigente de Lexis (`data/raw/comparacion/constitucion-lexis-2024.pdf`, con
   `pdftotext -enc UTF-8`) y quitar el pie de página. Las notas de Lexis ("Nota:",
   "CONCORDANCIAS:", "JURISPRUDENCIA:") no son ley. El texto original está en
   `data/texto/constitucion-2008.txt`.
2. Si Lexis marca una reforma, agregar la edición a `data/ediciones.csv`, correr
   `python scripts/descargar_registro_oficial.py` y confirmar la cita en esa edición.
3. Escribir o extender un módulo en `LeyesEcuador/Constitucion/` y registrarlo en `LeyesEcuador.lean`.
4. Verificar:
   - `lake build` (debe pasar)
   - `python scripts/comparar_citas.py` (todas las citas en el texto vigente, 0 fuera de su artículo)
   - `python scripts/cobertura_constitucion.py`
   - `ruff format scripts && ruff check scripts`
5. Actualizar el ledger, el árbol y la cobertura del README, y el conteo de citas en `docs/chequeos.md`.
6. Commit en español, un lote por commit, `git push origin main`, y confirmar CI con `gh run watch`.

## Reglas de Lean

- Probar con `decide`, `omega`, `simp`, `rfl`. Nunca `sorry`, `axiom` ni `native_decide`.
- `omega` no ve a través de abreviaturas como `Centavos`: usar campos `Nat` simples.
- Con `Bool` y `decide`, añadir `decide_eq_true_eq` al `simp only` antes de `omega`.
- Si `decide` alcanza el límite de recursión, `set_option maxRecDepth 4000` antes del docstring.
- Reutilizar los helpers compartidos (`alMenos`, `mayoriaAbsoluta` en `Asamblea.lean`;
  `respaldoMinimo` en `Participacion.lean`) en vez de redefinirlos.

## Reglas de citas

- Cada comentario que cita un artículo debe nombrarlo ("Art. 147, numeral 7: ...").
  Si no lo nombra, el script usa el encabezado del archivo.
- Las citas van palabra por palabra del texto vigente. No usar "..." dentro de una cita: partirla
  en citas separadas. Los corchetes tampoco pasan la comparación.
- No commitear ni citar en extenso `data/raw/` (licenciado sin redistribución).

## Interpretaciones

- Cualquier lectura que el texto no fija va en `docs/interpretaciones.md` como el siguiente `I-xx`,
  con estado `Abierta`. No marcar ninguna como decidida sin que el titular lo pida. El 10 de
  diciembre de 2026 pidió decidir las I-03 a I-60: cada decisión lleva su fundamento.
- Mantener las filas ordenadas por número.

## Scripts de Python

- Seguir el encabezado y las secciones de `scripts/comparar_citas.py` (0. Setup a 4. Write outputs).
- Usar `logging`, no `print`. No agregar `assert` sin pedirlo.

## Documentación

- Prosa corta y factual en `docs/`. El titular reescribe el tono.
