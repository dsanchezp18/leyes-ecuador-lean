import LeyesEcuador.Basico

/-!
# Jornada y horas suplementarias (Código del Trabajo, Arts. 47 y 55)

Autor: Daniel Sánchez

Una semana se representa como la lista de horas trabajadas cada día.
-/

namespace LeyesEcuador.CodigoTrabajo

/-- Art. 47: "La jornada máxima de trabajo será de ocho horas diarias, de
manera que no exceda de cuarenta horas semanales, salvo disposición de la ley
en contrario." El segundo inciso (seis horas en el subsuelo) no está
formalizado todavía. -/
def jornadaOrdinariaValida (semana : List Nat) : Bool :=
  semana.all (· ≤ 8) && semana.sum ≤ 40

/-- Art. 55, numeral 1: "Las horas suplementarias no podrán exceder de
cuatro en un día, ni de doce en la semana". -/
def suplementariasValidas (semana : List Nat) : Bool :=
  semana.all (· ≤ 4) && semana.sum ≤ 12

/-- Con jornada ordinaria y horas suplementarias dentro de la ley, nadie
trabaja más de 52 horas a la semana en días ordinarios. -/
theorem semana_maxima (ordinarias suplementarias : List Nat)
    (ho : jornadaOrdinariaValida ordinarias = true)
    (hs : suplementariasValidas suplementarias = true) :
    ordinarias.sum + suplementarias.sum ≤ 52 := by
  simp only [jornadaOrdinariaValida, suplementariasValidas, Bool.and_eq_true,
    decide_eq_true_eq] at ho hs
  omega

/-- Cuándo se trabajó una hora suplementaria, para el recargo del Art. 55. -/
inductive Franja where
  /-- "durante el día o hasta las 24H00" -/
  | hasta24
  /-- "entre las 24H00 y las 06H00" -/
  | madrugada
  deriving Repr, DecidableEq

/-- Art. 55, numeral 2: recargo de 50 % hasta las 24H00 y de 100 % entre las
24H00 y las 06H00. -/
def recargoSuplementaria : Franja → Nat
  | .hasta24 => 50
  | .madrugada => 100

/-- Art. 55, numeral 4: "El trabajo que se ejecutare el sábado o el domingo
deberá ser pagado con el ciento por ciento de recargo." -/
def recargoFinDeSemana : Nat := 100

/-- Valor hora de trabajo diurno a partir de la remuneración mensual: 30 días
de 8 horas (I-09). La ley solo dice que la base es "la remuneración que
corresponda a la hora de trabajo diurno". -/
def valorHoraDiurna (remuneracionMensual : Centavos) : Centavos :=
  remuneracionMensual / 240

/-- Pago de una hora suplementaria. -/
def pagoHoraSuplementaria (valorHora : Centavos) (f : Franja) : Centavos :=
  valorHora + porcentaje (recargoSuplementaria f) valorHora

/-- Una hora de madrugada vale exactamente el doble. -/
theorem madrugada_doble (valorHora : Centavos) :
    pagoHoraSuplementaria valorHora .madrugada = 2 * valorHora := by
  simp only [pagoHoraSuplementaria, recargoSuplementaria, porcentaje, Centavos]
  omega

/-- Una hora suplementaria nunca vale menos que una hora ordinaria. -/
theorem suplementaria_ge (valorHora : Centavos) (f : Franja) :
    valorHora ≤ pagoHoraSuplementaria valorHora f := by
  simp only [pagoHoraSuplementaria, Centavos]
  omega

example : jornadaOrdinariaValida [8, 8, 8, 8, 8] = true := by decide
example : jornadaOrdinariaValida [9, 8, 8, 8, 7] = false := by decide
example : suplementariasValidas [4, 4, 4, 0, 0] = true := by decide
example : suplementariasValidas [4, 4, 4, 1, 0] = false := by decide
/-- Un salario de US$ 482 da una hora de US$ 2,00 y una suplementaria hasta
las 24H00 de US$ 3,00. -/
example : pagoHoraSuplementaria (valorHoraDiurna (usd 482)) .hasta24 = 300 := by
  decide

end LeyesEcuador.CodigoTrabajo
