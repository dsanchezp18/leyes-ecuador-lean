import LeyesEcuador.Basico

/-!
# Fuerzas Armadas y Policía Nacional (Constitución, Arts. 160 y 162)

Autor: Daniel Sánchez

Quién juzga a los miembros de las Fuerzas Armadas y de la Policía Nacional, y
en qué actividades económicas pueden participar las Fuerzas Armadas.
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
órganos competentes establecidos en la ley". Si un hecho es a la vez
infracción disciplinaria y delito, el modelo da prioridad a la disciplinaria
(I-36). -/
def jurisdiccionPara (infraccionDisciplinaria delitoEnMision : Bool) : Jurisdiccion :=
  if infraccionDisciplinaria then .disciplinaria
  else if delitoEnMision then .militarPolicial
  else .ordinaria

/-- Un delito cometido en la misión específica no va a la justicia ordinaria. -/
theorem delito_en_mision_no_es_ordinario (disciplinaria : Bool) (h : disciplinaria = false) :
    jurisdiccionPara disciplinaria true = .militarPolicial := by
  simp [jurisdiccionPara, h]

example : jurisdiccionPara false false = .ordinaria := by decide

/-- Art. 162: "Las Fuerzas Armadas sólo podrán participar en actividades
económicas relacionadas con la defensa nacional". -/
def puedeActividadEconomica (relacionadaConDefensa : Bool) : Bool := relacionadaConDefensa

/-- Art. 162: "podrán aportar su contingente para apoyar el desarrollo nacional,
de acuerdo con la ley". Este aporte no es una actividad económica. -/
def puedeApoyarDesarrollo (previstoEnLaLey : Bool) : Bool := previstoEnLaLey

/-- La actividad económica no relacionada con la defensa queda excluida, sin
excepción por ley: el Art. 162 solo agrega la ley al aporte de contingente. -/
theorem economia_fuera_de_defensa_no_permitida : puedeActividadEconomica false = false := rfl

example : puedeApoyarDesarrollo true = true := by decide

end LeyesEcuador.Constitucion
