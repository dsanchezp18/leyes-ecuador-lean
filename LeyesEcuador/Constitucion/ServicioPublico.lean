import LeyesEcuador.Basico

/-!
# Servicio público (Constitución, Arts. 225, 226, 228 y 230 a 232)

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

/-! ## Art. 225: sector público -/

/-- Art. 225: "El sector público comprende: 1. Los organismos y dependencias de las
funciones Ejecutiva, Legislativa, Judicial, Electoral y de Transparencia y Control
Social." Y también "Las entidades que integran el régimen autónomo descentralizado",
"Los organismos y entidades creados por la Constitución o la ley" y "Las personas
jurídicas creadas por acto normativo de los gobiernos autónomos descentralizados".
Basta una de las cuatro categorías. -/
def esSectorPublico (funcionDelEstado regimenAutonomo creadaPorLey personaDeGAD : Bool) : Bool :=
  funcionDelEstado || regimenAutonomo || creadaPorLey || personaDeGAD

/-- Una persona jurídica creada por un gobierno autónomo descentralizado es sector público
aunque no sea de ninguna función ni de un régimen autónomo. -/
theorem persona_de_gad_es_sector_publico :
    esSectorPublico false false false true = true := rfl

example : esSectorPublico false false false false = false := by decide

/-! ## Art. 233: responsabilidad y sanciones de servidores públicos -/

/-- Art. 233: quienes tienen sentencia condenatoria ejecutoriada por los delitos listados
"estarán impedidos para ser candidatos a cargos de elección popular, para contratar con el Estado,
para desempeñar empleos o cargos públicos". -/
inductive ActividadVedada where
  | candidatoAEleccionPopular
  | contratarConElEstado
  | empleoOCargoPublico
  deriving Repr, DecidableEq
def inhabilitadoPorCorrupcion (condenaEjecutoriadaPorDelitoListado : Bool) (_actividad : ActividadVedada) :
    Bool :=
  condenaEjecutoriadaPorDelitoListado
theorem sin_condena_ejecutoriada_no_inhabilita (a : ActividadVedada) :
    inhabilitadoPorCorrupcion false a = false := rfl

/-- La condena ejecutoriada impide las tres actividades a la vez. -/
theorem condena_inhabilita_en_las_tres (a : ActividadVedada) :
    inhabilitadoPorCorrupcion true a = true := rfl

/-- Art. 233: "La acción para perseguirlos y las penas correspondientes serán imprescriptibles". -/
def accionPersiguible (delitoDeCorrupcion : Bool) (aniosTranscurridos plazoOrdinario : Nat) : Bool :=
  delitoDeCorrupcion || aniosTranscurridos ≤ plazoOrdinario
theorem corrupcion_imprescriptible (anios plazo : Nat) : accionPersiguible true anios plazo = true := by
  simp [accionPersiguible]

/-! ## Art. 226: principio de legalidad -/

/-- Art. 226: las instituciones y servidores públicos "ejercerán solamente las competencias y
facultades que les sean atribuidas en la Constitución y la ley". -/
def puedeEjercerLaFacultad (atribuidaPorLaConstitucionOLaLey : Bool) : Bool :=
  atribuidaPorLaConstitucionOLaLey

theorem sin_atribucion_no_hay_facultad : puedeEjercerLaFacultad false = false := rfl

/-! ## Art. 228: ingreso por concurso -/

/-- Cómo llega una persona a su cargo público. -/
inductive TipoDeCargo where
  | carrera
  | eleccionPopular
  | libreNombramientoYRemocion
  deriving Repr, DecidableEq

/-- Art. 228: "El ingreso al servicio público, el ascenso y la promoción en la carrera
administrativa se realizarán mediante concurso de méritos y oposición", "con excepción de las
servidoras y servidores públicos de elección popular o de libre nombramiento y remoción". -/
def requiereConcurso : TipoDeCargo → Bool
  | .carrera => true
  | _ => false

/-- Art. 228: "Su inobservancia provocará la destitución de la autoridad nominadora." -/
def destituirALaNominadora (cargo : TipoDeCargo) (huboConcurso : Bool) : Bool :=
  requiereConcurso cargo && !huboConcurso

theorem nombramiento_sin_concurso : destituirALaNominadora .carrera false = true := rfl

/-- Nombrar sin concurso a alguien de libre nombramiento no acarrea sanción. -/
theorem libre_nombramiento_sin_sancion (c : Bool) :
    destituirALaNominadora .libreNombramientoYRemocion c = false := rfl

end LeyesEcuador.Constitucion
