import LeyesEcuador.Basico

/-!
# Personas adultas mayores (Constitución, Arts. 36 a 38)

Autor: Daniel Sánchez

Desde qué edad una persona es adulta mayor para la atención prioritaria, qué servicios
tienen rebaja, y dónde cumple una medida privativa de libertad.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 36: "Se considerarán personas adultas mayores aquellas personas que hayan cumplido
los sesenta y cinco años de edad". -/
def edadAdultoMayor : Nat := 65

def esAdultoMayor (edad : Nat) : Bool := edadAdultoMayor ≤ edad

/-- Quien cumple 65 años entra en la categoría. -/
theorem cumple_65_es_adulto : esAdultoMayor 65 = true := by decide

/-- A los 64 años todavía no. -/
example : esAdultoMayor 64 = false := by decide

/-- Nadie deja de ser adulto mayor al envejecer. -/
theorem la_condicion_no_se_pierde (e f : Nat) (h : e ≤ f) (hm : esAdultoMayor e = true) :
    esAdultoMayor f = true := by
  unfold esAdultoMayor at hm ⊢
  simp only [decide_eq_true_eq] at hm ⊢
  omega

/-! ## Art. 37: derechos de las personas adultas mayores -/

/-- Art. 37, numeral 1: "La atención gratuita y especializada de salud, así como el acceso
gratuito a medicinas." Lo que paga una persona adulta mayor por la salud y las medicinas que
garantiza el Estado. -/
def costoDeSaludParaAdultoMayor (edad precio : Nat) : Nat :=
  if esAdultoMayor edad then 0 else precio

/-- Desde los 65 años, sea cual sea la edad y el precio, la salud no cuesta nada. -/
theorem salud_gratuita_desde_65 (edad precio : Nat) (h : 65 ≤ edad) :
    costoDeSaludParaAdultoMayor edad precio = 0 := by
  unfold costoDeSaludParaAdultoMayor esAdultoMayor edadAdultoMayor
  simp [h]

/-- Qué clase de servicio se paga. -/
inductive Servicio where
  | publico
  | transportePrivado
  | espectaculoPrivado
  | otroPrivado
  deriving Repr, DecidableEq

/-- Art. 37, numeral 4: "Rebajas en los servicios públicos y en servicios privados de
transporte y espectáculos." El texto no fija el porcentaje: lo fija la ley. -/
def tieneRebaja : Servicio → Bool
  | .otroPrivado => false
  | _ => true

theorem otro_servicio_privado_sin_rebaja : tieneRebaja .otroPrivado = false := rfl

/-! ## Art. 38, numeral 7: medidas privativas de libertad -/

/-- La medida que ordena un juez. -/
inductive MedidaPrivativa where
  | prisionPreventiva
  | condena
  deriving Repr, DecidableEq

/-- Dónde se cumple la medida. -/
inductive LugarDeCumplimiento where
  | carcelOrdinaria
  | centroAdecuado
  | arrestoDomiciliario
  | medidaAlternativa
  deriving Repr, DecidableEq

/-- Art. 38, numeral 7: "En caso de condena a pena privativa de libertad, siempre que no se
apliquen otras medidas alternativas, cumplirán su sentencia en centros adecuados para el efecto,
y en caso de prisión preventiva se someterán a arresto domiciliario." -/
def lugarDeCumplimiento (edad : Nat) (otrasMedidasAlternativas : Bool) :
    MedidaPrivativa → LugarDeCumplimiento
  | .prisionPreventiva => if esAdultoMayor edad then .arrestoDomiciliario else .carcelOrdinaria
  | .condena =>
    if otrasMedidasAlternativas then .medidaAlternativa
    else if esAdultoMayor edad then .centroAdecuado else .carcelOrdinaria

/-- Ninguna persona adulta mayor cumple una medida en una cárcel ordinaria. -/
theorem adulto_mayor_fuera_de_la_carcel (edad : Nat) (m : MedidaPrivativa) (otras : Bool)
    (h : esAdultoMayor edad = true) : lugarDeCumplimiento edad otras m ≠ .carcelOrdinaria := by
  cases m <;> cases otras <;> simp [lugarDeCumplimiento, h]

example : lugarDeCumplimiento 65 false .prisionPreventiva = .arrestoDomiciliario := by decide
example : lugarDeCumplimiento 64 false .prisionPreventiva = .carcelOrdinaria := by decide
example : lugarDeCumplimiento 65 true .condena = .medidaAlternativa := by decide

end LeyesEcuador.Constitucion
