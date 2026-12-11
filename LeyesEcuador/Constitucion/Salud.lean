import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Educacion

/-!
# Salud (Constitución, Arts. 362 y 366)

Autor: Daniel Sánchez

La gratuidad de los servicios estatales de salud y las condiciones para que el Estado apoye a
instituciones autónomas y privadas.
-/

namespace LeyesEcuador.Constitucion

/-- Quién presta el servicio de salud. -/
inductive PrestadorDeSalud where
  | estatal
  | autonomo
  | privado
  | comunitario
  deriving Repr, DecidableEq

/-- Art. 362: "Los servicios públicos estatales de salud serán universales y gratuitos en todos
los niveles de atención y comprenderán los procedimientos de diagnóstico, tratamiento,
medicamentos y rehabilitación necesarios." El texto garantiza la gratuidad solo en los
servicios estatales. -/
def costoParaElPaciente (p : PrestadorDeSalud) (precio : Nat) : Nat :=
  match p with
  | .estatal => 0
  | _ => precio

theorem servicio_estatal_gratuito (precio : Nat) : costoParaElPaciente .estatal precio = 0 := rfl

/-- Nunca se paga más que el precio. -/
theorem costo_no_excede_el_precio (p : PrestadorDeSalud) (precio : Nat) :
    costoParaElPaciente p precio ≤ precio := by
  cases p <;> simp [costoParaElPaciente]

/-- Art. 366: el Estado "podrá apoyar financieramente a las autónomas y privadas siempre que no
tengan fines de lucro, que garanticen gratuidad en las prestaciones, cumplan las políticas
públicas y aseguren calidad, seguridad y respeto a los derechos". -/
def puedeRecibirApoyoEnSalud (sinFinesDeLucro gratuidad cumplePoliticas aseguraCalidad : Bool) :
    Bool :=
  sinFinesDeLucro && gratuidad && cumplePoliticas && aseguraCalidad

/-- En salud como en educación (Art. 348), una institución con fines de lucro no recibe fondos
públicos. -/
theorem con_lucro_sin_fondos_publicos (g c q : Bool) :
    puedeRecibirApoyoEnSalud false g c q = false ∧ lucroPermitido false true = false := by
  simp [puedeRecibirApoyoEnSalud, lucroPermitido]

end LeyesEcuador.Constitucion
