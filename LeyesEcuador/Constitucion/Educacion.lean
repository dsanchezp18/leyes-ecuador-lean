import LeyesEcuador.Basico

/-!
# Educación superior pública (Constitución, Art. 356)

Autor: Daniel Sánchez

Hasta qué nivel es gratuita la educación superior pública.
-/

namespace LeyesEcuador.Constitucion

/-- Niveles de educación superior. El tercer nivel son las carreras de grado (I-46). -/
inductive NivelEducativo where
  | tercero
  | cuarto
  deriving Repr, DecidableEq

/-- Art. 356: "La educación superior pública será gratuita hasta el tercer nivel." -/
def gratuitaEnPublica : NivelEducativo → Bool
  | .tercero => true
  | .cuarto => false

theorem cuarto_nivel_no_es_gratuito : gratuitaEnPublica .cuarto = false := rfl

example : gratuitaEnPublica .tercero = true := by decide

end LeyesEcuador.Constitucion
