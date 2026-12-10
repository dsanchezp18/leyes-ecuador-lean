import LeyesEcuador.Basico

/-!
# Personas adultas mayores (Constitución, Art. 36)

Autor: Daniel Sánchez

Desde qué edad una persona es adulta mayor para la atención prioritaria.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 36: "Se considerarán personas adultas mayores aquellas personas que hayan cumplido
los sesenta y cinco años de edad". -/
def edadAdultoMayor : Nat := 65

def esAdultoMayor (edad : Nat) : Bool := edadAdultoMayor ≤ edad

/-- Quien cumple 65 años entra en la categoría. -/
theorem cumple_65_es_adulto : esAdultoMayor 65 = true := by decide

/-- A los 64 años todavía no. -/
example : esAdultoMayor 64 = false := by decide

/-- Nadie deja de ser adulto mayor al envejecer. -/
theorem la_condicion_no_se_pierde (e f : Nat) (h : e ≤ f) (hm : esAdultoMayor e = true) :
    esAdultoMayor f = true := by
  unfold esAdultoMayor at hm ⊢
  simp only [decide_eq_true_eq] at hm ⊢
  omega

end LeyesEcuador.Constitucion
