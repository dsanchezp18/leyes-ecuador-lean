import LeyesEcuador.Constitucion.Trabajo

/-!
# Utilidades y remuneraciones adicionales (Código del Trabajo, Arts. 97, 111 y 113)

Autor: Daniel Sánchez

El Art. 97.1 (tope de utilidades en 24 salarios básicos) no se formaliza: la
Corte Constitucional lo declaró inconstitucional en la sentencia
002-18-SIN-CC (R.O. Edición Constitucional 40, 6-IV-2018).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 97: participación en utilidades -/

/-- Art. 97: "El empleador o empresa reconocerá en beneficio de sus
trabajadores el quince por ciento (15%) de las utilidades líquidas." -/
def participacionTotal (utilidadLiquida : Centavos) : Centavos :=
  porcentaje 15 utilidadLiquida

/-- La parte del 10 %, que "se dividirá para los trabajadores de la empresa,
sin consideración a las remuneraciones recibidas por cada uno de ellos". -/
def fondoDiez (utilidadLiquida : Centavos) : Centavos :=
  porcentaje 10 utilidadLiquida

/-- La parte del 5 %, que se entrega "en proporción a sus cargas
familiares". -/
def fondoCinco (utilidadLiquida : Centavos) : Centavos :=
  porcentaje 5 utilidadLiquida

/-- Al redondear al centavo, el 10 % y el 5 % pueden sumar un centavo menos
que el 15 %, nunca más. -/
theorem fondos_redondeo (u : Centavos) :
    fondoDiez u + fondoCinco u ≤ participacionTotal u ∧
      participacionTotal u ≤ fondoDiez u + fondoCinco u + 1 := by
  simp only [fondoDiez, fondoCinco, participacionTotal, porcentaje, Centavos]
  omega

/-- Lo que el Art. 97 necesita saber de cada trabajador. -/
structure Beneficiario where
  /-- Días trabajados en el ejercicio. "Quienes no hubieren trabajado durante
  el año completo, recibirán por tales participaciones la parte proporcional
  al tiempo de servicios." -/
  diasTrabajados : Nat
  /-- "cónyuge o conviviente en unión de hecho, los hijos menores de
  dieciocho años y los hijos minusválidos de cualquier edad" -/
  cargas : Nat
  deriving Repr

/-- Reparto del 10 %, en proporción a los días trabajados (I-11). -/
def repartoDiez (u : Centavos) (ts : List Beneficiario) : List Centavos :=
  repartir (fondoDiez u) (ts.map (·.diasTrabajados))

/-- Reparto del 5 %, en proporción a días trabajados por cargas. Si nadie
tiene cargas, se reparte como el 10 % (I-12). -/
def repartoCinco (u : Centavos) (ts : List Beneficiario) : List Centavos :=
  if (ts.map (fun t => t.diasTrabajados * t.cargas)).sum = 0 then
    repartir (fondoCinco u) (ts.map (·.diasTrabajados))
  else repartir (fondoCinco u) (ts.map (fun t => t.diasTrabajados * t.cargas))

/-- Los dos repartos juntos nunca entregan más que el 15 %. -/
theorem reparto_no_excede (u : Centavos) (ts : List Beneficiario) :
    (repartoDiez u ts).sum + (repartoCinco u ts).sum ≤ participacionTotal u := by
  have h10 := repartir_sum_le (fondoDiez u) (ts.map (·.diasTrabajados))
  have h5 : (repartoCinco u ts).sum ≤ fondoCinco u := by
    unfold repartoCinco
    split
    · exact repartir_sum_le _ _
    · exact repartir_sum_le _ _
  have hr := (fondos_redondeo u).1
  simp only [repartoDiez, Centavos] at *
  omega

/-- Participación que debe repartir una empresa, con el límite del Art. 328
de la Constitución. -/
def participacionEmpresa (sectorPrivado estadoMayoritario : Bool)
    (utilidadLiquida : Centavos) : Centavos :=
  if derechoUtilidades sectorPrivado estadoMayoritario then
    participacionTotal utilidadLiquida
  else 0

/-- Art. 328: "En las empresas en las cuales el Estado tenga participación
mayoritaria, no habrá pago de utilidades." -/
theorem sin_utilidades_estado_mayoritario (sectorPrivado : Bool)
    (u : Centavos) : participacionEmpresa sectorPrivado true u = 0 := by
  simp [participacionEmpresa, derechoUtilidades]

/-! ## Art. 111: décima tercera remuneración -/

/-- Art. 111: "Los trabajadores tienen derecho a que sus empleadores les
paguen mensualmente, la parte proporcional a la doceava parte de las
remuneraciones que perciban durante el año calendario." -/
def decimoTerceroMensual (remuneracionMes : Centavos) : Centavos :=
  remuneracionMes / 12

/-- Art. 111: "A pedido escrito de la trabajadora o el trabajador, este
valor podrá recibirse de forma acumulada, hasta el veinte y cuatro de
diciembre de cada año." `remuneraciones` son las del período de cálculo
(I-13). -/
def decimoTerceroAcumulado (remuneraciones : List Centavos) : Centavos :=
  remuneraciones.sum / 12

/-- Por redondeo, cobrar mes a mes nunca da más que cobrar acumulado. -/
theorem mensual_le_acumulado (remuneraciones : List Centavos) :
    (remuneraciones.map decimoTerceroMensual).sum ≤
      decimoTerceroAcumulado remuneraciones :=
  sum_div_le 12 remuneraciones

/-! ## Art. 113: décima cuarta remuneración -/

/-- Art. 113: "una bonificación mensual equivalente a la doceava parte de la
remuneración básica mínima unificada para los trabajadores en general",
acumulada por los días trabajados en un año de 360 días (I-14). -/
def decimoCuarto (salarioBasico : Centavos) (diasTrabajados : Nat) : Centavos :=
  salarioBasico * diasTrabajados / 360

/-- Un año completo de trabajo da exactamente un salario básico. -/
theorem decimoCuarto_anio_completo (sbu : Centavos) :
    decimoCuarto sbu 360 = sbu := by
  simp only [decimoCuarto, Centavos]
  omega

/-- Nunca se paga más de un salario básico por año. -/
theorem decimoCuarto_le (sbu : Centavos) {dias : Nat} (h : dias ≤ 360) :
    decimoCuarto sbu dias ≤ sbu :=
  Nat.div_le_of_le_mul (by
    rw [Nat.mul_comm 360]
    exact Nat.mul_le_mul_left sbu h)

end LeyesEcuador.CodigoTrabajo
