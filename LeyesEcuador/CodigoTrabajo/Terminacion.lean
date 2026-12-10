import LeyesEcuador.CodigoTrabajo.Principios

/-!
# Desahucio y despido intempestivo (Código del Trabajo, Arts. 185 y 188)

Autor: Daniel Sánchez

El tiempo de servicio se cuenta en días; un año tiene 365 días (I-02).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 188: indemnización por despido intempestivo -/

/-- Años de servicio para el Art. 188: "La fracción de un año se considerará
como año completo." -/
def aniosArt188 (diasServicio : Nat) : Nat := (diasServicio + 364) / 365

/-- Meses de remuneración que se pagan, según la escala del Art. 188:

> Hasta tres años de servicio, con el valor correspondiente a tres meses de
> remuneración; y,
> De más de tres años, con el valor equivalente a un mes de remuneración por
> cada año de servicio, sin que en ningún caso ese valor exceda de veinte y
> cinco meses de remuneración. -/
def mesesIndemnizacion (diasServicio : Nat) : Nat :=
  if aniosArt188 diasServicio ≤ 3 then 3 else min (aniosArt188 diasServicio) 25

/-- Art. 188: "El cálculo de estas indemnizaciones se hará en base de la
remuneración que hubiere estado percibiendo el trabajador al momento del
despido". -/
def indemnizacionDespido (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  mesesIndemnizacion diasServicio * remuneracion

/-- La escala va de tres a veinticinco meses. -/
theorem meses_entre_3_y_25 (dias : Nat) :
    3 ≤ mesesIndemnizacion dias ∧ mesesIndemnizacion dias ≤ 25 := by
  simp only [mesesIndemnizacion]
  split <;> omega

/-- Más tiempo de servicio nunca da una indemnización menor. -/
theorem meses_monotonos {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    mesesIndemnizacion d₁ ≤ mesesIndemnizacion d₂ := by
  simp only [mesesIndemnizacion, aniosArt188]
  by_cases h₁ : (d₁ + 364) / 365 ≤ 3 <;> by_cases h₂ : (d₂ + 364) / 365 ≤ 3 <;>
    simp only [h₁, h₂, ↓reduceIte] <;> omega

theorem indemnizacion_minima (r : Centavos) (dias : Nat) :
    3 * r ≤ indemnizacionDespido r dias :=
  Nat.mul_le_mul_right r (meses_entre_3_y_25 dias).1

theorem indemnizacion_maxima (r : Centavos) (dias : Nat) :
    indemnizacionDespido r dias ≤ 25 * r :=
  Nat.mul_le_mul_right r (meses_entre_3_y_25 dias).2

theorem indemnizacion_monotona (r : Centavos) {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    indemnizacionDespido r d₁ ≤ indemnizacionDespido r d₂ :=
  Nat.mul_le_mul_right r (meses_monotonos h)

/-! ## Art. 185: bonificación por desahucio -/

/-- Art. 185: "el empleador bonificará al trabajador con el veinticinco por
ciento del equivalente a la última remuneración mensual por cada uno de los
años de servicio prestados a la misma empresa o empleador."

Primera lectura: solo cuentan los años completos. -/
def desahucioAniosCompletos (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  porcentaje 25 remuneracion * (diasServicio / 365)

/-- Segunda lectura: la fracción de año se paga en proporción. -/
def desahucioProporcional (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  remuneracion * 25 * diasServicio / (100 * 365)

/-- El texto no dice qué pasa con la fracción de año (I-15). Ante la duda se
aplica la lectura más favorable, como mandan el Art. 7 del Código y el
Art. 326.3 de la Constitución. -/
def bonificacionDesahucio (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  aplicacionFavorable
    [desahucioAniosCompletos remuneracion diasServicio,
     desahucioProporcional remuneracion diasServicio]

/-- La bonificación aplicada es al menos la de cualquiera de las dos
lecturas. -/
theorem bonificacion_ge_lecturas (r : Centavos) (dias : Nat) :
    desahucioAniosCompletos r dias ≤ bonificacionDesahucio r dias ∧
      desahucioProporcional r dias ≤ bonificacionDesahucio r dias :=
  ⟨le_masFavorable (by simp), le_masFavorable (by simp)⟩

/-- Art. 188: la indemnización se paga "sin perjuicio de pagar las
bonificaciones a las que se alude en el caso del artículo 185". -/
def liquidacionDespido (remuneracion : Centavos) (diasServicio : Nat) :
    Centavos :=
  indemnizacionDespido remuneracion diasServicio +
    bonificacionDesahucio remuneracion diasServicio

/-- Un trabajador con salario básico de 2026 (US$ 482) despedido tras cuatro
años y veinte días: cinco meses de indemnización (US$ 2.410) más la
bonificación proporcional (US$ 488,60). -/
example : liquidacionDespido (usd 482) (4 * 365 + 20) = 289860 := by decide

end LeyesEcuador.CodigoTrabajo
