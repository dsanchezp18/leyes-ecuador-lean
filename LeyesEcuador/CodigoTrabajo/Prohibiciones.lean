import LeyesEcuador.Basico

/-!
# Prohibiciones y violencia laboral (Código del Trabajo, Arts. 44, 45, 46 y 46.1)

Autor: Daniel Sánchez

Del Art. 44 se formaliza el tope de las multas (literal b), la excepción a la
prohibición de límites de edad (literales n y o) y la duplicación por
reincidencia. Los Arts. 45 y 46 (obligaciones y prohibiciones del trabajador)
enumeran conductas sin cifra: no tienen regla calculable. Del Art. 46.1 se
formaliza el cambio de ocupación sin autorización escrita y la lista de
personas protegidas.

Las lecturas que el texto no fija son I-82 y I-83 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 44: prohibiciones al empleador -/

/-- Art. 44, literal b): "Retener más del diez por ciento (10%) de la
remuneración por concepto de multas;". La retención válida no pasa del 10 %. -/
def retencionPorMultasValida (remuneracion retenido : Centavos) : Bool :=
  retenido * 100 ≤ 10 * remuneracion

/-- Lo máximo que se puede retener por multas. -/
def retencionMaximaPorMultas (remuneracion : Centavos) : Centavos := porcentaje 10 remuneracion

/-- La retención válida es exactamente la que no pasa del tope redondeado hacia
abajo. -/
theorem retencion_valida_iff (r x : Centavos) :
    retencionPorMultasValida r x = true ↔ x ≤ retencionMaximaPorMultas r := by
  simp only [retencionPorMultasValida, retencionMaximaPorMultas, porcentaje, decide_eq_true_eq]
  unfold Centavos at *
  omega

/-- Retener un centavo más del tope es retener más del diez por ciento. -/
theorem sobre_el_tope_no_vale (r : Centavos) :
    retencionPorMultasValida r (retencionMaximaPorMultas r + 1) = false := by
  have : ¬ (retencionMaximaPorMultas r + 1 ≤ retencionMaximaPorMultas r) := Nat.not_succ_le_self _
  have h := retencion_valida_iff r (retencionMaximaPorMultas r + 1)
  cases e : retencionPorMultasValida r (retencionMaximaPorMultas r + 1)
  · rfl
  · exact absurd (h.mp e) this

/-- Art. 44, cierre: "En caso de reincidencia, se duplicarán dichas multas."
El texto no dice a cuáles multas se refiere; el modelo duplica cualquier
multa del Art. 44 (I-82). -/
def multaConReincidencia (multa : Centavos) (reincidente : Bool) : Centavos :=
  if reincidente then 2 * multa else multa

/-- La reincidencia nunca baja la multa. -/
theorem reincidencia_no_baja (m : Centavos) (r : Bool) : m ≤ multaConReincidencia m r := by
  cases r <;> simp [multaConReincidencia, Centavos] <;> omega

/-- Art. 44, literal n): "Prohíbase establecer restricciones de edad en los
anuncios de empleo o para el desempeño de cargos de cualquier tipo, a
excepción de la necesidad del empleador, debido a la naturaleza del empleo, de
conocer en casos excepcionales las cualidades físicas de la persona
trabajadora." -/
def restriccionDeEdadEnAnuncioPermitida (excepcionPorNaturalezaDelEmpleo : Bool) : Bool :=
  excepcionPorNaturalezaDelEmpleo

/-- Art. 44, literal o): "Prohíbase establecer límites de edad para programas
de capacitación, ascensos o cualquier mejoramiento a la situación laboral de
la persona trabajadora, se exceptúan las capacitaciones por la naturaleza de
sus funciones o necesidad excepcional del empleador." -/
def limiteDeEdadEnCapacitacionPermitido (excepcionPorFunciones : Bool) : Bool :=
  excepcionPorFunciones

example : retencionPorMultasValida (usd 1000) (usd 100) = true := by decide
example : retencionPorMultasValida (usd 1000) (usd 100 + 1) = false := by decide
example : multaConReincidencia (usd 10) true = usd 20 := by decide
example : restriccionDeEdadEnAnuncioPermitida false = false := by decide

/-! ## Art. 46.1: violencia y acoso -/

/-- Art. 46.1: "El cambio de ocupación sin autorización expresa y escrita del
trabajador, constituye violencia psicológica y patrimonial en el caso de
reducción de la remuneración." Se lee en dos tramos: el cambio sin
autorización escrita es violencia psicológica; si además reduce la
remuneración, es también patrimonial (I-83). -/
def violenciaPsicologicaPorCambio (cambioDeOcupacion autorizadoPorEscrito : Bool) : Bool :=
  cambioDeOcupacion && !autorizadoPorEscrito

/-- La violencia patrimonial exige reducción de la remuneración. -/
def violenciaPatrimonialPorCambio (cambioDeOcupacion autorizadoPorEscrito reduceLaRemuneracion : Bool) :
    Bool :=
  violenciaPsicologicaPorCambio cambioDeOcupacion autorizadoPorEscrito && reduceLaRemuneracion

/-- Con autorización escrita no hay violencia por el cambio. -/
theorem autorizado_no_es_violencia (c r : Bool) :
    violenciaPsicologicaPorCambio c true = false ∧
      violenciaPatrimonialPorCambio c true r = false := by
  simp [violenciaPsicologicaPorCambio, violenciaPatrimonialPorCambio]

/-- Toda violencia patrimonial por cambio es también psicológica. -/
theorem patrimonial_implica_psicologica (c a r : Bool)
    (h : violenciaPatrimonialPorCambio c a r = true) :
    violenciaPsicologicaPorCambio c a = true := by
  simp only [violenciaPatrimonialPorCambio, Bool.and_eq_true] at h
  exact h.1

/-- Quiénes gozan de protección contra la violencia y el acoso. Art. 46.1:
"Las personas trabajadoras y otras personas en el mundo del trabajo gozarán de
protección contra la violencia y el acoso, con independencia de su situación
contractual". La lista es ejemplificativa y no taxativa. -/
inductive PersonaEnElMundoDelTrabajo where
  | trabajador
  | enFormacion
  | pasante
  | aprendiz
  | despedido
  | voluntario
  | enBusquedaDeEmpleo
  | postulante
  | tercerizado
  deriving Repr, DecidableEq

/-- Todas están protegidas, sea cual sea su situación contractual. -/
def protegidaContraViolencia (_p : PersonaEnElMundoDelTrabajo) : Bool := true

theorem todas_protegidas (p : PersonaEnElMundoDelTrabajo) : protegidaContraViolencia p = true := rfl

example : violenciaPsicologicaPorCambio true false = true := by decide
example : violenciaPatrimonialPorCambio true false false = false := by decide
example : violenciaPatrimonialPorCambio true false true = true := by decide

end LeyesEcuador.CodigoTrabajo
