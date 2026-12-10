import LeyesEcuador.Constitucion.Jerarquia
import LeyesEcuador.Constitucion.Trabajo

/-!
# Principios del Código del Trabajo (Arts. 4 y 7)

Autor: Daniel Sánchez

El Código repite dos principios que la Constitución ya consagra en el
Art. 326. La formalización escribe la regla del Código por separado y prueba
que coincide con la constitucional. Ese es el patrón de todo el proyecto: cada
norma inferior se escribe como está y su conformidad con la Constitución se
prueba, no se supone.

Fuente: Código del Trabajo, Codificación 2005-017, R.O.-S. 167, 16-XII-2005,
texto consolidado con última reforma del 9-IV-2026 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- El Código del Trabajo, con rango de ley ordinaria (I-07). -/
def codigoTrabajo : Norma :=
  { nombre := "Código del Trabajo (Codificación 2005-017)"
    rango := .leyOrdinaria }

/-- Si el Código choca con la Constitución, se aplica la Constitución. -/
theorem constitucion_prevalece_codigo :
    prevaleciente constitucion codigoTrabajo = some constitucion :=
  constitucion_prevalece codigoTrabajo (by decide) rfl

/-- Art. 4: "Irrenunciabilidad de derechos.- Los derechos del trabajador son
irrenunciables. Será nula toda estipulación en contrario."

Rige lo pactado o el mínimo legal, lo que sea mayor. -/
def irrenunciable (pactado minimo : Centavos) : Centavos := max pactado minimo

/-- El Art. 4 del Código es la misma regla que el Art. 326.2 de la
Constitución. -/
theorem art4_conforme_art326 (pactado minimo : Centavos) :
    irrenunciable pactado minimo = valorEfectivo pactado minimo := by
  simp only [irrenunciable, valorEfectivo, Nat.max_def, Centavos]
  split <;> split <;> omega

/-- Art. 7: "Aplicación favorable al trabajador.- En caso de duda sobre el
alcance de las disposiciones legales, reglamentarias o contractuales en
materia laboral, los funcionarios judiciales y administrativos las aplicarán
en el sentido más favorable a los trabajadores."

El texto coincide con el Art. 326.3 de la Constitución, así que se define
como la misma función. -/
abbrev aplicacionFavorable : List Centavos → Centavos := masFavorable

end LeyesEcuador.CodigoTrabajo
