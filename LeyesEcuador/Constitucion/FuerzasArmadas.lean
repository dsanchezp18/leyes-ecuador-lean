import LeyesEcuador.Basico

/-!
# Fuerzas Armadas y Policía Nacional (Constitución, Arts. 160, 162 y 188)

Autor: Daniel Sánchez

Quién juzga a los miembros de las Fuerzas Armadas y de la Policía Nacional, y
en qué actividades económicas pueden participar las Fuerzas Armadas. Los
Arts. 160 y 188 dicen quién juzga; el modelo los lee juntos (I-39).
-/

namespace LeyesEcuador.Constitucion

/-- Quién juzga una falta de un miembro de las Fuerzas Armadas o la Policía. -/
inductive Jurisdiccion where
  | ordinaria
  | militarPolicial
  | disciplinaria
  deriving Repr, DecidableEq

/-- Art. 160: "Los miembros de las Fuerzas Armadas y de la Policía Nacional serán
juzgados por los órganos de la Función Judicial; en el caso de delitos cometidos
dentro de su misión específica, serán juzgados por salas especializadas en
materia militar y policial". Las infracciones disciplinarias las juzgan "los
órganos competentes establecidos en la ley". -/
def jurisdiccionPenal (delitoEnMision : Bool) : Jurisdiccion :=
  if delitoEnMision then .militarPolicial else .ordinaria

/-- Un mismo hecho puede ser a la vez infracción disciplinaria y delito: cada
vía sigue ante su órgano y ninguna desplaza a la otra (I-36). -/
def jurisdiccionesPara (infraccionDisciplinaria delito delitoEnMision : Bool) :
    List Jurisdiccion :=
  (if infraccionDisciplinaria then [.disciplinaria] else [])
    ++ (if delito then [jurisdiccionPenal delitoEnMision] else [])

/-- Un delito cometido en la misión específica no va a la justicia ordinaria. -/
theorem delito_en_mision_no_es_ordinario : jurisdiccionPenal true = .militarPolicial := rfl

/-- La falta disciplinaria no le quita el delito a la justicia penal. -/
theorem disciplina_no_desplaza_al_juez (d m : Bool) :
    jurisdiccionPenal m ∈ jurisdiccionesPara d true m := by
  cases d <;> simp [jurisdiccionesPara]

example : jurisdiccionesPara true true true = [.disciplinaria, .militarPolicial] := by decide
example : jurisdiccionesPara false true false = [.ordinaria] := by decide

/-- Art. 162: "Las Fuerzas Armadas sólo podrán participar en actividades
económicas relacionadas con la defensa nacional". -/
def puedeActividadEconomica (esFuerzaArmada relacionadaConDefensa : Bool) : Bool :=
  !esFuerzaArmada || relacionadaConDefensa

/-- Art. 162: "podrán aportar su contingente para apoyar el desarrollo nacional,
de acuerdo con la ley". Este aporte no es una actividad económica. -/
def puedeApoyarDesarrollo (previstoEnLaLey : Bool) : Bool := previstoEnLaLey

/-- Art. 188: "los miembros de las Fuerzas Armadas y de la Policía Nacional serán
juzgados por la justicia ordinaria". Las faltas disciplinarias o administrativas
"serán sometidas a sus propias normas de procedimiento" (I-39). -/
def vaAJusticiaOrdinaria (faltaDisciplinaria : Bool) : Bool := !faltaDisciplinaria

theorem faltas_disciplinarias_fuera_de_la_ordinaria :
    vaAJusticiaOrdinaria true = false := rfl

example : vaAJusticiaOrdinaria false = true := by decide

/-- La actividad económica no relacionada con la defensa queda excluida, sin
excepción por ley: el Art. 162 solo agrega la ley al aporte de contingente. -/
theorem economia_fuera_de_defensa_no_permitida :
    puedeActividadEconomica true false = false := rfl

/-- La restricción es de las Fuerzas Armadas: no alcanza a quien no lo es. -/
theorem otros_no_estan_restringidos (relacionada : Bool) :
    puedeActividadEconomica false relacionada = true := rfl

example : puedeApoyarDesarrollo true = true := by decide

end LeyesEcuador.Constitucion
