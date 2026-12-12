import LeyesEcuador.Basico

/-!
# Consejo de Participación Ciudadana y Control Social (Constitución, Arts. 207 a 210)

Autor: Daniel Sánchez

Cuántos consejeros tiene el Consejo, cuánto dura su presidencia, quién puede ser
consejero, cómo decide una comisión ciudadana de selección y quién queda
designado tras un concurso.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 207: "El Consejo se integrará por siete consejeras o consejeros
principales y siete suplentes". -/
def consejerosPrincipales : Nat := 7

def consejerosSuplentes : Nat := 7

/-- Art. 207: los consejeros son elegidos "cada cuatro años coincidiendo con las
elecciones a las autoridades de los gobiernos autónomos descentralizados". -/
def aniosConsejoParticipacion : Nat := 4

/-- Art. 207: la Presidencia "por un tiempo que se extenderá a la mitad de su
período". -/
def aniosPresidenciaParticipacion : Nat := aniosConsejoParticipacion / 2

theorem presidencia_dos_anios : aniosPresidenciaParticipacion = 2 := rfl

/-- Art. 207: los consejeros "no podrán ser afiliados, adherentes o dirigentes de
partidos o movimientos políticos, durante los últimos cinco años". La trayectoria
y el prestigio que pide el mismo artículo no se modelan (I-40). -/
def aniosSinAfiliacionPartidista : Nat := 5

def puedeSerConsejero (aniosSinAfiliacion : Nat) : Bool :=
  aniosSinAfiliacionPartidista ≤ aniosSinAfiliacion

example : puedeSerConsejero 4 = false := by decide
example : puedeSerConsejero 5 = true := by decide

/-- Art. 209: las comisiones ciudadanas de selección se integran "por una delegada
o delegado por cada Función del Estado e igual número de representantes por las
organizaciones sociales y la ciudadanía". Las funciones son cinco (Art. 225). -/
def funcionesDelEstado : Nat := 5

def integrantesComisionSeleccion : Nat := 2 * funcionesDelEstado

/-- Con una delegada o delegado por cada una de las cinco Funciones y otros tantos de la
ciudadanía, la comisión tiene diez integrantes: un número par, en el que cabe el empate que
resuelve el voto dirimente. -/
theorem comision_paritaria :
    integrantesComisionSeleccion = 10 ∧ integrantesComisionSeleccion % 2 = 0 := by decide

/-- Art. 209: "Las comisiones serán dirigidas por uno de los representantes de la
ciudadanía, que tendrá voto dirimente". Se aplica solo a los empates (I-41). -/
def aprobacionComision (votosSi votosNo : Nat) (votoDeQuienDirige : Bool) : Bool :=
  if votosSi = votosNo then votoDeQuienDirige else decide (votosNo < votosSi)

/-- En un empate decide la persona que dirige, que es de la ciudadanía. -/
theorem empate_decide_quien_dirige (votos : Nat) (voto : Bool) :
    aprobacionComision votos votos voto = voto := by
  simp [aprobacionComision]

example : aprobacionComision 5 5 true = true := by decide
example : aprobacionComision 4 5 true = false := by decide
example : aprobacionComision 6 4 false = true := by decide

/-- Art. 210: en los concursos para designar sus reemplazos, quienes se encuentran
"en ejercicio de sus funciones no podrán presentarse". -/
def puedePostularAReemplazo (enEjercicio : Bool) : Bool := !enEjercicio

theorem quien_ejerce_no_se_presenta_a_su_reemplazo :
    puedePostularAReemplazo true = false := rfl

/-! ## Art. 205: Función de Transparencia y Control Social -/

/-- Art. 205: los representantes "ejercerán sus funciones durante un periodo de cinco años,
a excepción de los miembros del Consejo de Participación Ciudadana y Control Social cuyo
mandato será de cuatro años". -/
def aniosTransparencia : Nat := 5

def aniosMandatoCPCCS : Nat := 4

def mandatoRepresentante (esDelConsejo : Bool) : Nat :=
  if esDelConsejo then aniosMandatoCPCCS else aniosTransparencia

theorem mandato_del_consejo_mas_corto : mandatoRepresentante true < mandatoRepresentante false := by
  decide

/-- Art. 205: si se destituye a un enjuiciado, "se deberá realizar un nuevo proceso de
designación". Para los miembros del Consejo de Participación, "en cuyo caso se
principalizará el correspondiente suplente hasta la finalización de ese período". -/
inductive Reemplazo where
  | suplenteHastaElFinal
  | nuevaDesignacion
  deriving Repr, DecidableEq

def reemplazoTrasDestitucion (esDelConsejo : Bool) : Reemplazo :=
  if esDelConsejo then .suplenteHastaElFinal else .nuevaDesignacion

theorem consejero_destituido_lo_releva_su_suplente :
    reemplazoTrasDestitucion true = .suplenteHastaElFinal := rfl

/-- Art. 213: "Las superintendentas o los superintendentes serán nombrados por el Consejo de
Participación Ciudadana y Control Social de una terna que enviará la Presidenta o Presidente de la
República". -/
def puedeSerSuperintendente (ternaDeLaPresidencia nombradoPorElConsejo : Bool) : Bool :=
  ternaDeLaPresidencia && nombradoPorElConsejo

theorem superintendente_sin_terna_no_es_valido (nombrado : Bool) :
    puedeSerSuperintendente false nombrado = false := rfl

/-! ## Art. 206: instancia de coordinación de la Función de Transparencia -/

/-- Art. 206: "elegirán de entre ellos, cada año, a la Presidenta o Presidente de la Función". -/
def aniosPresidenciaFuncion : Nat := 1

/-- Art. 206, numeral 5: "Informar anualmente a la Asamblea Nacional de las actividades relativas al
cumplimiento de sus funciones". -/
def informaAnualmente : Bool := true

/-- La presidencia elegida en un año deja de estar vigente al año siguiente. -/
def presidenciaVigente (anioDeEleccion anioActual : Nat) : Bool :=
  decide (anioActual < anioDeEleccion + aniosPresidenciaFuncion)

theorem presidencia_expira_al_anio (e : Nat) : presidenciaVigente e (e + 1) = false := by
  unfold presidenciaVigente aniosPresidenciaFuncion
  simp

/-! ## Art. 212: funciones de la Contraloría General del Estado -/

/-- Art. 212, numeral 2: "Determinar responsabilidades administrativas y civiles culposas e indicios de
responsabilidad penal, relacionadas con los aspectos y gestiones sujetas a su control". -/
def determinaResponsabilidad (administrativaOCivilCulposa indicioPenal sujetaAControl : Bool) : Bool :=
  (administrativaOCivilCulposa || indicioPenal) && sujetaAControl

theorem fuera_del_control_no_determina (a p : Bool) : determinaResponsabilidad a p false = false := by
  cases a <;> cases p <;> rfl

example : determinaResponsabilidad true false true = true := by decide

/-- Cargos que el Consejo designa (Art. 208, numerales 10 a 12). -/
inductive CargoDesignado where
  /-- Primera autoridad de la Procuraduría General del Estado o de una superintendencia. -/
  | procuradorOSuperintendente
  /-- Primera autoridad de la Defensoría del Pueblo, la Defensoría Pública, la Fiscalía
  General del Estado o la Contraloría General del Estado. -/
  | primeraAutoridadDeControl
  /-- Miembros del Consejo Nacional Electoral, del Tribunal Contencioso Electoral o del
  Consejo de la Judicatura. -/
  | electoralOJudicatura
  deriving Repr, DecidableEq

/-- Art. 208, numeral 10: la primera autoridad de la Procuraduría y de las
superintendencias se designa "de entre las ternas propuestas por la Presidenta o
Presidente de la República". Los demás cargos no pasan por terna. -/
def requiereTernaPresidencial : CargoDesignado → Bool
  | .procuradorOSuperintendente => true
  | _ => false

/-- Solo la Procuraduría y las superintendencias llegan por terna de la Presidencia. -/
theorem solo_procuraduria_y_superintendencias_por_terna (c : CargoDesignado)
    (h : requiereTernaPresidencial c = true) : c = .procuradorOSuperintendente := by
  cases c <;> simp_all [requiereTernaPresidencial]

end LeyesEcuador.Constitucion
