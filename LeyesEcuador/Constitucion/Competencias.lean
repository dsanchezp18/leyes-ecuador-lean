import LeyesEcuador.Basico

/-!
# Competencias exclusivas por nivel de gobierno (Constitución, Arts. 261 a 264 y 267)

Autor: Daniel Sánchez

Qué competencias son exclusivas de cada nivel, y las reglas que cruzan dos niveles: el tránsito
regional cede ante el municipal, la vialidad urbana es municipal y no provincial, y la
cooperación internacional aparece en todos los gobiernos descentralizados. Se codifican solo
las competencias que el modelo usa; el resto de cada lista queda citado.
-/

namespace LeyesEcuador.Constitucion

inductive NivelGobierno where
  | central
  | regional
  | provincial
  | municipal
  | parroquial
  deriving Repr, DecidableEq

/-- Art. 261, numeral 1: el Estado central tiene competencias exclusivas sobre "La defensa
nacional, protección interna y orden público". -/
def tieneDefensaNacional : NivelGobierno → Bool
  | .central => true
  | _ => false

/-- Ningún nivel distinto del Estado central tiene la defensa nacional. -/
theorem solo_central_defiende (n : NivelGobierno) (h : tieneDefensaNacional n = true) :
    n = .central := by
  cases n <;> simp_all [tieneDefensaNacional]

/-- Art. 261, numeral 5: las "políticas económica, tributaria, aduanera, arancelaria; fiscal y
monetaria" son del Estado central. -/
def tienePoliticaTributaria : NivelGobierno → Bool
  | .central => true
  | _ => false

/-- Art. 262, numeral 9; 263, numeral 8; 264, numeral 14; 267, numeral 7: "Gestionar la
cooperación internacional para el cumplimiento de sus competencias" aparece en cada gobierno
descentralizado. El Estado central tiene relaciones internacionales, no esa competencia. -/
def gestionaCooperacion : NivelGobierno → Bool
  | .central => false
  | _ => true

theorem cooperacion_en_todos_los_descentralizados :
    gestionaCooperacion .regional = true ∧ gestionaCooperacion .provincial = true ∧
      gestionaCooperacion .municipal = true ∧ gestionaCooperacion .parroquial = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 262, numeral 3: el gobierno regional planifica el tránsito "en tanto no lo asuman las
municipalidades". -/
def transitoRegionalVigente (municipalidadLoAsume : Bool) : Bool := !municipalidadLoAsume

theorem transito_regional_cede_al_municipal :
    transitoRegionalVigente true = false := rfl

/-- Art. 263, numeral 2: la vialidad provincial es la que "no incluya las zonas urbanas".
Art. 264, numeral 3: "Planificar, construir y mantener la vialidad urbana" es municipal. -/
def vialProvincial (zonaUrbana : Bool) : Bool := !zonaUrbana

def vialMunicipalUrbana (zonaUrbana : Bool) : Bool := zonaUrbana

/-- Ninguna vía es a la vez provincial y municipal urbana. -/
theorem sin_doble_competencia_vial (u : Bool) :
    (vialProvincial u && vialMunicipalUrbana u) = false := by
  cases u <;> rfl

example : vialProvincial false = true := by decide
example : vialMunicipalUrbana true = true := by decide

end LeyesEcuador.Constitucion
