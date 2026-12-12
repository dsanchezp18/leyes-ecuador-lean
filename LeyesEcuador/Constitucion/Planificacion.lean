import LeyesEcuador.Basico

/-!
# Consejos de planificación (Constitución, Art. 279)

Autor: Daniel Sánchez

Quién preside el Consejo Nacional de Planificación y los consejos de planificación de los
gobiernos autónomos descentralizados.
-/

namespace LeyesEcuador.Constitucion

inductive ConsejoDePlanificacion where
  | nacional
  | gobiernoAutonomo
  deriving Repr, DecidableEq

inductive Presidencia where
  | presidenteDeLaRepublica
  | maximoRepresentanteDelGobierno
  deriving Repr, DecidableEq

/-- Art. 279: el Consejo Nacional de Planificación "será presidido por la Presidenta o Presidente
de la República".
Art. 279: "Los consejos de planificación en los gobiernos autónomos descentralizados estarán
presididos por sus máximos representantes". -/
def quienPreside : ConsejoDePlanificacion → Presidencia
  | .nacional => .presidenteDeLaRepublica
  | .gobiernoAutonomo => .maximoRepresentanteDelGobierno

theorem nacional_lo_preside_el_presidente :
    quienPreside .nacional = .presidenteDeLaRepublica := rfl

theorem gad_lo_preside_su_maximo_representante :
    quienPreside .gobiernoAutonomo = .maximoRepresentanteDelGobierno := rfl

/-- Solo el Consejo Nacional de Planificación lo preside la Presidencia de la República: los
consejos de los gobiernos autónomos, no. -/
theorem solo_el_nacional_lo_preside_el_presidente (c : ConsejoDePlanificacion) :
    quienPreside c = .presidenteDeLaRepublica ↔ c = .nacional := by
  cases c <;> simp [quienPreside]

end LeyesEcuador.Constitucion
