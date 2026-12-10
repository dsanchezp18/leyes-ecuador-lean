/-!
# Vocabulario básico

Autor: Daniel Sánchez

Tipos y cuentas que comparten todas las normas formalizadas.

* El dinero se cuenta en centavos de dólar, como número natural. Así toda
  cuenta es exacta y Lean puede comprobarla con `decide`.
* Los porcentajes y los repartos se redondean hacia abajo al centavo. La ley
  no dice cómo redondear; ver I-01 en `docs/interpretaciones.md`.
* El tiempo de servicio se cuenta en días y un año tiene 365 días (I-02).
-/

namespace LeyesEcuador

/-- Montos en centavos de dólar de los Estados Unidos. -/
abbrev Centavos := Nat

/-- `n` dólares, expresados en centavos. -/
def usd (n : Nat) : Centavos := n * 100

/-- El `p` por ciento de `monto`, redondeado hacia abajo al centavo. -/
def porcentaje (p : Nat) (monto : Centavos) : Centavos := monto * p / 100

/-- Dos cocientes redondeados hacia abajo no suman más que el cociente de la
suma. -/
theorem div_add_div_le (a b c : Nat) : a / c + b / c ≤ (a + b) / c := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  · rw [Nat.le_div_iff_mul_le hc, Nat.add_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self a c) (Nat.div_mul_le_self b c)

/-- Lo mismo para una lista: redondear cada parte y sumar nunca da más que
redondear el total. Por esto ningún reparto con redondeo entrega más que el
fondo que reparte. -/
theorem sum_div_le (c : Nat) (l : List Nat) :
    (l.map (· / c)).sum ≤ l.sum / c := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.le_trans (Nat.add_le_add_left ih _) (div_add_div_le a as.sum c)

/-- Reparte `fondo` entre varias personas en proporción a sus `pesos`
(días trabajados, cargas familiares, ...). Cada parte se redondea hacia abajo
al centavo. -/
def repartir (fondo : Centavos) (pesos : List Nat) : List Centavos :=
  pesos.map (fun w => fondo * w / pesos.sum)

theorem sum_map_mul (k : Nat) (l : List Nat) :
    (l.map (k * ·)).sum = k * l.sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp [ih, Nat.mul_add]

/-- Un reparto nunca entrega más que el fondo. -/
theorem repartir_sum_le (fondo : Centavos) (pesos : List Nat) :
    (repartir fondo pesos).sum ≤ fondo := by
  have h := sum_div_le pesos.sum (pesos.map (fondo * ·))
  rw [List.map_map, sum_map_mul] at h
  have htotal : fondo * pesos.sum / pesos.sum ≤ fondo :=
    Nat.div_le_of_le_mul (Nat.le_of_eq (Nat.mul_comm _ _))
  exact Nat.le_trans h htotal

end LeyesEcuador
