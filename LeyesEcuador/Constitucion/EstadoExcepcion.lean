import LeyesEcuador.Basico

/-!
# Estado de excepción (Constitución, Arts. 164, 165 y 166)

Autor: Daniel Sánchez

Causales, notificación y duración máxima de un decreto de estado de
excepción. Se modela un solo decreto y su renovación. Un decreto nuevo por
otra causal queda fuera del modelo (I-20).
-/

namespace LeyesEcuador.Constitucion

/-- Art. 164: el estado de excepción procede "en caso de agresión, conflicto
armado internacional o interno, grave conmoción interna, calamidad pública o
desastre natural". -/
inductive CausalExcepcion where
  | agresion
  | conflictoArmadoInternacional
  | conflictoArmadoInterno
  | graveConmocionInterna
  | calamidadPublica
  | desastreNatural
  deriving Repr, DecidableEq

/-- Lo que el Art. 166 necesita saber de un decreto. -/
structure DecretoExcepcion where
  causal : CausalExcepcion
  /-- Días de vigencia que fija el decreto. -/
  dias : Nat
  /-- Horas desde la firma hasta la notificación. -/
  horasHastaNotificar : Nat
  /-- Días de la renovación; 0 si no se renovó. -/
  renovacion : Nat := 0
  renovacionNotificada : Bool := false
  deriving Repr

/-- Art. 166: el Presidente notificará la declaración "dentro de las cuarenta
y ocho horas siguientes a la firma del decreto correspondiente". -/
def notificadoATiempo (d : DecretoExcepcion) : Bool := d.horasHastaNotificar ≤ 48

/-- Art. 166: "El decreto de estado de excepción tendrá vigencia hasta un
plazo máximo de sesenta días. Si las causas que lo motivaron persisten podrá
renovarse hasta por treinta días más, lo cual deberá notificarse." -/
def plazoMaximoExcepcion : Nat := 60

def renovacionMaxima : Nat := 30

/-- Un decreto cuyos plazos caben en el Art. 166. -/
def plazosValidos (d : DecretoExcepcion) : Bool :=
  d.dias ≤ plazoMaximoExcepcion && d.renovacion ≤ renovacionMaxima

/-- Días que el decreto rige de hecho. Los días por encima del máximo no
rigen, y una renovación que no se notifica no cuenta: "Si el Presidente no
renueva el decreto de estado de excepción o no lo notifica, éste se entenderá
caducado." -/
def diasVigencia (d : DecretoExcepcion) : Nat :=
  min d.dias plazoMaximoExcepcion
    + (if d.renovacionNotificada then min d.renovacion renovacionMaxima else 0)

/-- Ningún estado de excepción rige más de noventa días. -/
theorem a_lo_sumo_noventa (d : DecretoExcepcion) : diasVigencia d ≤ 90 := by
  unfold diasVigencia plazoMaximoExcepcion renovacionMaxima
  split <;> omega

/-- Sin renovación notificada, a lo sumo sesenta. -/
theorem sin_renovacion_sesenta (d : DecretoExcepcion) (h : d.renovacionNotificada = false) :
    diasVigencia d ≤ 60 := by
  simp [diasVigencia, plazoMaximoExcepcion, h]
  omega

/-- Si los plazos del decreto son válidos y la renovación se notificó, rige
exactamente lo que dice. -/
theorem rige_lo_decretado (d : DecretoExcepcion) (h : plazosValidos d = true)
    (hn : d.renovacionNotificada = true) : diasVigencia d = d.dias + d.renovacion := by
  simp [plazosValidos, plazoMaximoExcepcion, renovacionMaxima] at h
  simp [diasVigencia, hn, plazoMaximoExcepcion, renovacionMaxima]
  have h1 := of_decide_eq_true h.1
  have h2 := of_decide_eq_true h.2
  omega

example : diasVigencia ⟨.graveConmocionInterna, 60, 24, 30, true⟩ = 90 := by decide
example : diasVigencia ⟨.graveConmocionInterna, 60, 24, 30, false⟩ = 60 := by decide

/-! ## Art. 165: derechos suspendibles y medidas durante el estado de excepción -/

/-- Derechos y medidas que menciona el Art. 165. -/
inductive DerechoExcepcion where
  | domicilio
  | correspondencia
  | transito
  | asociacionReunion
  | informacion
  | vida
  | debidoProceso
  deriving Repr, DecidableEq

/-- Art. 165: "únicamente podrá suspender o limitar el ejercicio del derecho a la
inviolabilidad de domicilio, inviolabilidad de correspondencia, libertad de
tránsito, libertad de asociación y reunión, y libertad de información". Todo lo
demás queda fuera. -/
def suspendible : DerechoExcepcion → Bool
  | .domicilio | .correspondencia | .transito | .asociacionReunion | .informacion => true
  | _ => false

/-- Destino de un fondo público. -/
inductive DestinoFondos where
  | salud
  | educacion
  | otro
  deriving Repr, DecidableEq

/-- Art. 165, numeral 2: "Utilizar los fondos públicos destinados a otros fines,
excepto los correspondientes a salud y educación." -/
def puedeReasignarFondos : DestinoFondos → Bool
  | .otro => true
  | _ => false

/-- La vida y el debido proceso no pueden suspenderse en un estado de excepción
(Art. 165). -/
theorem vida_no_suspendible : suspendible .vida = false ∧ suspendible .debidoProceso = false :=
  ⟨rfl, rfl⟩

/-- Los fondos de salud y educación no pueden reasignarse (Art. 165, numeral 2). -/
theorem salud_y_educacion_protegidos :
    puedeReasignarFondos .salud = false ∧ puedeReasignarFondos .educacion = false :=
  ⟨rfl, rfl⟩

example : suspendible .transito = true := by decide
example : puedeReasignarFondos .otro = true := by decide

end LeyesEcuador.Constitucion
