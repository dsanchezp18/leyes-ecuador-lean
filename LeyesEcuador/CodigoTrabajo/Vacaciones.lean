import LeyesEcuador.Basico

/-!
# Vacaciones anuales (Código del Trabajo, Art. 69)

Autor: Daniel Sánchez

> Todo trabajador tendrá derecho a gozar anualmente de un período
> ininterrumpido de quince días de descanso, incluidos los días no laborables.
> Los trabajadores que hubieren prestado servicios por más de cinco años en la
> misma empresa o al mismo empleador, tendrán derecho a gozar adicionalmente
> de un día de vacaciones por cada uno de los años excedentes [...]
> Los trabajadores menores de dieciséis años tendrán derecho a veinte días de
> vacaciones y los mayores de dieciséis y menores de dieciocho, lo tendrán a
> dieciocho días de vacaciones anuales.
> Los días de vacaciones adicionales por antigüedad no excederán de quince,
> salvo que las partes, mediante contrato individual o colectivo, convinieren
> en ampliar tal beneficio.
-/

namespace LeyesEcuador.CodigoTrabajo

/-- Días de vacaciones base según la edad. -/
def vacacionesBase (edad : Nat) : Nat :=
  if edad < 16 then 20 else if edad < 18 then 18 else 15

/-- Días adicionales por antigüedad: uno por cada año completo de servicio
después del quinto, hasta quince (I-10). -/
def vacacionesAntiguedad (aniosServicio : Nat) : Nat :=
  min (aniosServicio - 5) 15

/-- Días de vacaciones que corresponden en el año. -/
def diasVacaciones (edad aniosServicio : Nat) : Nat :=
  vacacionesBase edad + vacacionesAntiguedad aniosServicio

/-- Nadie tiene menos de quince días. -/
theorem vacaciones_minimas (edad anios : Nat) : 15 ≤ diasVacaciones edad anios := by
  simp only [diasVacaciones, vacacionesBase]
  split <;> (try split) <;> omega

/-- Por ley, un adulto no pasa de treinta días; más solo por contrato. -/
theorem vacaciones_maximas (edad anios : Nat) (h : 18 ≤ edad) :
    diasVacaciones edad anios ≤ 30 := by
  simp only [diasVacaciones, vacacionesBase, vacacionesAntiguedad]
  split <;> (try split) <;> omega

/-- Más antigüedad nunca da menos vacaciones. -/
theorem vacaciones_monotonas (edad : Nat) {a b : Nat} (h : a ≤ b) :
    diasVacaciones edad a ≤ diasVacaciones edad b := by
  simp only [diasVacaciones, vacacionesAntiguedad]
  omega

example : diasVacaciones 30 3 = 15 := by decide
example : diasVacaciones 30 6 = 16 := by decide
example : diasVacaciones 60 40 = 30 := by decide
example : diasVacaciones 15 0 = 20 := by decide

end LeyesEcuador.CodigoTrabajo
