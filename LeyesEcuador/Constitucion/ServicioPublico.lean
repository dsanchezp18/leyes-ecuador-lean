import LeyesEcuador.Basico

/-!
# Servicio público (Constitución, Arts. 230 a 232)

Autor: Daniel Sánchez

Cuándo se puede tener más de un cargo público, qué declaración patrimonial es
obligatoria y cuándo se presume enriquecimiento ilícito, y quién no puede ser
funcionario de un organismo de control.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 230, numeral 1: se prohíbe "desempeñar más de un cargo público
simultáneamente a excepción de la docencia universitaria siempre que su horario lo
permita". -/
def puedeTenerDosCargos (docenciaUniversitaria horarioPermite : Bool) : Bool :=
  docenciaUniversitaria && horarioPermite

/-- Fuera de la docencia universitaria, dos cargos públicos a la vez están
prohibidos, aunque el horario lo permita. -/
theorem otro_cargo_no_docente_prohibido (horarioPermite : Bool) :
    puedeTenerDosCargos false horarioPermite = false := rfl

example : puedeTenerDosCargos true true = true := by decide
example : puedeTenerDosCargos true false = false := by decide

/-- Art. 231: "quienes incumplan este deber no podrán posesionarse en sus cargos". -/
def puedePosesionarse (presentoDeclaracion : Bool) : Bool := presentoDeclaracion

theorem sin_declaracion_no_hay_posesion : puedePosesionarse false = false := rfl

/-- Art. 231: "La falta de presentación de la declaración al término de las
funciones o la inconsistencia no justificada entre las declaraciones hará presumir
enriquecimiento ilícito." La inconsistencia se recibe como dato (I-42). -/
def presumeEnriquecimientoIlicito (noPresentoAlTerminar inconsistenciaNoJustificada : Bool) : Bool :=
  noPresentoAlTerminar || inconsistenciaNoJustificada

/-- Basta una de las dos causas para que haya presunción. -/
theorem una_causa_basta (inconsistencia : Bool) :
    presumeEnriquecimientoIlicito true inconsistencia = true := by
  simp [presumeEnriquecimientoIlicito]

/-- Art. 232: "No podrán ser funcionarias ni funcionarios ni miembros de
organismos directivos de entidades que ejerzan la potestad estatal de control y
regulación, quienes tengan intereses en las áreas que vayan a ser controladas o
reguladas o representen a terceros que los tengan". -/
def puedeSerFuncionarioDeControl (tieneIntereses representaTerceros : Bool) : Bool :=
  !(tieneIntereses || representaTerceros)

/-- Quien llega a un organismo de control no tiene intereses propios ni representa
a quien los tenga. -/
theorem control_sin_intereses (t r : Bool) (h : puedeSerFuncionarioDeControl t r = true) :
    t = false ∧ r = false := by
  cases t <;> cases r <;> simp_all [puedeSerFuncionarioDeControl]

end LeyesEcuador.Constitucion
