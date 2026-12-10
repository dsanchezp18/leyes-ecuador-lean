import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.Jornada

/-!
# Trabajo de niños, niñas y adolescentes (Código del Trabajo, Arts. 134 y 136)

Autor: Daniel Sánchez

Aquí se prueba que el Código no es menos protector que el Art. 46.2 de la
Constitución.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- Art. 134: "Prohíbese toda clase de trabajo, por cuenta ajena, a los
niños, niñas y adolescentes menores de quince años. El empleador que viole
esta prohibición pagará al menor de quince años el doble de la remuneración
[...]" -/
def trabajoProhibido (edad : Nat) : Bool := edad < 15

/-- El Art. 134 prohíbe al menos lo que prohíbe el Art. 46.2 de la
Constitución. -/
theorem art134_conforme_art46 (edad : Nat)
    (h : trabajoInfantilProhibido edad = true) : trabajoProhibido edad = true :=
  h

/-- Art. 134: lo que debe pagar quien hace trabajar a un menor de quince
años. -/
def remuneracionDebida (edad : Nat) (remuneracion : Centavos) : Centavos :=
  if trabajoProhibido edad then 2 * remuneracion else remuneracion

/-- Contratar a un menor de quince años nunca abarata el trabajo. -/
theorem prohibicion_no_abarata (edad : Nat) (remuneracion : Centavos) :
    remuneracion ≤ remuneracionDebida edad remuneracion := by
  simp only [remuneracionDebida, Centavos]
  split <;> omega

/-- Art. 136: "El trabajo de los adolescentes que han cumplido quince años,
no podrá exceder de seis horas diarias y de treinta horas semanales [...]" -/
def jornadaAdolescenteValida (semana : List Nat) : Bool :=
  semana.all (· ≤ 6) && semana.sum ≤ 30

/-- Toda jornada válida para un adolescente es válida en general: el
Art. 136 es más estricto que el Art. 47. -/
theorem adolescente_mas_estricta (semana : List Nat)
    (h : jornadaAdolescenteValida semana = true) :
    jornadaOrdinariaValida semana = true := by
  simp only [jornadaAdolescenteValida, jornadaOrdinariaValida, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨fun x hx => Nat.le_trans (h.1 x hx) (by decide), by omega⟩

end LeyesEcuador.CodigoTrabajo
