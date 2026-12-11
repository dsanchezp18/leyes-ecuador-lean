import LeyesEcuador.Basico

/-!
# Trabajo en la Constitución (Arts. 33, 46.2, 326, 327, 328 y 332)

Autor: Daniel Sánchez

Estos artículos fijan los pisos que el Código del Trabajo debe respetar. El
Art. 33 es una declaración de principio ("El trabajo es un derecho y un deber
social [...]") y no tiene una regla que se pueda calcular; queda citado aquí
como fundamento. Los demás se formalizan como funciones y teoremas.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 46, numeral 2: trabajo infantil -/

/-- Art. 46.2: "Se prohíbe el trabajo de menores de quince años, y se
implementarán políticas de erradicación progresiva del trabajo infantil."
`edad` son los años cumplidos. -/
def trabajoInfantilProhibido (edad : Nat) : Bool := edad < 15

/-! ## Art. 326, numeral 2: irrenunciabilidad -/

/-- Art. 326.2: "Los derechos laborales son irrenunciables e intangibles.
Será nula toda estipulación en contrario."

Si un contrato pacta `pactado` por un derecho que la ley garantiza en
`minimo`, la cláusula inferior es nula y rige el mínimo legal. Una cláusula
que mejora el mínimo sí vale. -/
def valorEfectivo (pactado minimo : Centavos) : Centavos :=
  if pactado < minimo then minimo else pactado

/-- Nada que se pacte deja al trabajador bajo el mínimo legal. -/
theorem minimo_le_valorEfectivo (pactado minimo : Centavos) :
    minimo ≤ valorEfectivo pactado minimo := by
  simp only [valorEfectivo, Centavos] at *; split <;> omega

/-- Las mejoras pactadas se respetan. -/
theorem valorEfectivo_de_mejora {pactado minimo : Centavos}
    (h : minimo ≤ pactado) : valorEfectivo pactado minimo = pactado := by
  simp only [valorEfectivo, Centavos] at *; split <;> omega

/-! ## Art. 326, numeral 3: in dubio pro operario -/

/-- Art. 326.3: "En caso de duda sobre el alcance de las disposiciones
legales, reglamentarias o contractuales en materia laboral, estas se
aplicarán en el sentido más favorable a las personas trabajadoras."

Cada lectura posible de una norma se representa por lo que pagaría al
trabajador; se aplica la que paga más. -/
def masFavorable (lecturas : List Centavos) : Centavos :=
  lecturas.foldr max 0

/-- La lectura aplicada da al menos lo que da cualquier otra. -/
theorem le_masFavorable {x : Centavos} {lecturas : List Centavos}
    (h : x ∈ lecturas) : x ≤ masFavorable lecturas := by
  induction lecturas with
  | nil => simp at h
  | cons y ys ih =>
    simp only [masFavorable, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- La lectura aplicada es una de las lecturas posibles: el principio elige
entre ellas, no inventa una nueva. -/
theorem masFavorable_mem {lecturas : List Centavos} (h : lecturas ≠ []) :
    masFavorable lecturas ∈ lecturas := by
  induction lecturas with
  | nil => contradiction
  | cons y ys ih =>
    simp only [masFavorable, List.foldr_cons] at ih ⊢
    cases ys with
    | nil => simp
    | cons z zs =>
      have hm := ih (by simp)
      rcases Nat.le_total y (List.foldr max 0 (z :: zs)) with hle | hle
      · rw [Nat.max_eq_right hle]; exact List.mem_cons_of_mem _ hm
      · rw [Nat.max_eq_left hle]; exact List.mem_cons_self

/-! ## Art. 328: remuneración y utilidades -/

/-- Quién pretende embargar una remuneración. -/
inductive Acreedor where
  | pensionAlimenticia
  | otro
  deriving Repr, DecidableEq

/-- Art. 328, inciso primero: la remuneración "será inembargable, salvo para
el pago de pensiones por alimentos." -/
def remuneracionEmbargable : Acreedor → Bool
  | .pensionAlimenticia => true
  | .otro => false

/-- Art. 328, último inciso: "Las personas trabajadoras del sector privado
tienen derecho a participar de las utilidades líquidas de las empresas, de
acuerdo con la ley. [...] En las empresas en las cuales el Estado tenga
participación mayoritaria, no habrá pago de utilidades." -/
def derechoUtilidades (sectorPrivado estadoMayoritario : Bool) : Bool :=
  sectorPrivado && !estadoMayoritario

/-! ## Art. 332: despido por gestación o maternidad -/

/-- Art. 332, inciso segundo: "Se prohíbe el despido de la mujer trabajadora
asociado a su condición de gestación y maternidad, así como la discriminación
vinculada con los roles reproductivos." El modelo lee "gestación y
maternidad" como cualquiera de las dos: el despido asociado a la gestación o
a la maternidad queda prohibido (I-115). -/
def despidoPorGestacionOMaternidadProhibido (asociadoALaGestacionOMaternidad : Bool) : Bool :=
  asociadoALaGestacionOMaternidad

/-! ## Art. 327: relación laboral directa -/

/-- Cómo se contrata a una persona trabajadora. -/
inductive FormaDeContratacion where
  | directa
  | intermediacionLaboral
  | tercerizacionEnActividadPropiaYHabitual
  | tercerizacionEnActividadComplementaria
  | porHoras
  deriving Repr, DecidableEq

/-- Art. 327: "La relación laboral entre personas trabajadoras y empleadoras será bilateral y
directa." Y: "Se prohíbe toda forma de precarización, como la intermediación laboral y la
tercerización en las actividades propias y habituales de la empresa o persona empleadora, la
contratación laboral por horas, o cualquiera otra que afecte los derechos de las personas
trabajadoras". El texto prohíbe la tercerización solo en las actividades propias y habituales;
el modelo deja permitida la de actividades complementarias (I-57). -/
def contratacionPermitida : FormaDeContratacion → Bool
  | .directa => true
  | .tercerizacionEnActividadComplementaria => true
  | _ => false

theorem por_horas_prohibido : contratacionPermitida .porHoras = false := rfl

theorem intermediacion_prohibida : contratacionPermitida .intermediacionLaboral = false := rfl

end LeyesEcuador.Constitucion
