import LeyesEcuador.Basico

/-!
# Tierras comunitarias, expropiación y suelo (Constitución, Arts. 57, 323 y 376)

Autor: Daniel Sánchez

Qué no se puede hacer con las tierras comunitarias, cuándo es válida una expropiación y qué
beneficio por cambio de uso del suelo queda prohibido.
-/

namespace LeyesEcuador.Constitucion

inductive ActoSobreTierra where
  | enajenar
  | embargar
  | dividir
  | prescribir
  | cobrarTasaOImpuesto
  deriving Repr, DecidableEq

/-- Art. 57, numeral 4: los pueblos tienen derecho a "Conservar la propiedad imprescriptible de
sus tierras comunitarias, que serán inalienables, inembargables e indivisibles."
Art. 57, numeral 4: "Estas tierras estarán exentas del pago de tasas e impuestos."
Para una tierra que no es comunitaria el acto se rige por la regla general, que se recibe como
dato. -/
def actoPermitidoSobreTierra (esComunitaria : Bool) (reglaGeneral : ActoSobreTierra → Bool)
    (a : ActoSobreTierra) : Bool :=
  if esComunitaria then false else reglaGeneral a

theorem tierra_comunitaria_no_admite_acto (g : ActoSobreTierra → Bool) (a : ActoSobreTierra) :
    actoPermitidoSobreTierra true g a = false := rfl

theorem tierra_comunitaria_no_se_embarga (g : ActoSobreTierra → Bool) :
    actoPermitidoSobreTierra true g .embargar = false := rfl

/-- Art. 323: las instituciones del Estado "por razones de utilidad pública o interés social y
nacional, podrán declarar la expropiación de bienes, previa justa valoración, indemnización y
pago de conformidad con la ley." La valoración, la indemnización y el pago deben preceder a la
toma del bien (I-255). -/
def expropiacionValida (porUtilidadPublicaOInteresSocial valoracionJustaPrevia indemnizacionPrevia
    pagoPrevio : Bool) : Bool :=
  porUtilidadPublicaOInteresSocial && valoracionJustaPrevia && indemnizacionPrevia && pagoPrevio

/-- Art. 323: "Se prohíbe toda forma de confiscación." Tomar el bien sin pago previo es
confiscación. -/
def esConfiscacion (pagoPrevio : Bool) : Bool := !pagoPrevio

theorem expropiacion_valida_no_confisca (u v i p : Bool) (h : expropiacionValida u v i p = true) :
    esConfiscacion p = false := by
  unfold expropiacionValida at h
  simp only [Bool.and_eq_true] at h
  simp [esConfiscacion, h.2]

example : expropiacionValida true true true true = true := by decide
example : expropiacionValida true true true false = false := by decide

inductive UsoDelSuelo where
  | rustico
  | urbano
  | publico
  | privado
  deriving Repr, DecidableEq

/-- Art. 376: "Se prohíbe la obtención de beneficios a partir de prácticas especulativas sobre el
uso del suelo, en particular por el cambio de uso, de rústico a urbano o de público a privado."
El modelo cubre solo los dos cambios que el texto nombra (I-256). -/
def beneficioPorCambioDeUsoProhibido (de a : UsoDelSuelo) (obtieneBeneficio : Bool) : Bool :=
  obtieneBeneficio &&
    ((decide (de = .rustico) && decide (a = .urbano)) ||
      (decide (de = .publico) && decide (a = .privado)))

example : beneficioPorCambioDeUsoProhibido .rustico .urbano true = true := by decide
example : beneficioPorCambioDeUsoProhibido .publico .privado true = true := by decide
example : beneficioPorCambioDeUsoProhibido .urbano .rustico true = false := by decide
example : beneficioPorCambioDeUsoProhibido .rustico .urbano false = false := by decide

end LeyesEcuador.Constitucion
