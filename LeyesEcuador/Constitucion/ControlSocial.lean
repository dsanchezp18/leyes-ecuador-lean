import LeyesEcuador.Basico

/-!
# Consejo de Participación Ciudadana y Control Social (Constitución, Arts. 207, 209 y 210)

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

theorem comision_paritaria : integrantesComisionSeleccion = 2 * funcionesDelEstado := rfl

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

end LeyesEcuador.Constitucion
