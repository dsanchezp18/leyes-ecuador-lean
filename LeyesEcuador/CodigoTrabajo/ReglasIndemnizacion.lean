import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.Indemnizaciones
import LeyesEcuador.CodigoTrabajo.IndemnizacionAccidente

/-!
# Reglas comunes de las indemnizaciones por riesgos del trabajo (Código del Trabajo, Arts. 389, 390, 392, 394, 396, 397, 398, 399 y 400)

Autor: Daniel Sánchez

La denuncia tardía, la remuneración anual que sirve de base, el trabajador de
dos empleadores, la remuneración no pactada, las indemnizaciones mejoradas por
contrato, los primeros auxilios, el aumento del cincuenta por ciento por no
prevenir el riesgo, la inembargabilidad y el descuento por anticipos.

Quedan sin regla que se pueda calcular:

* Art. 391: remite al Art. 390 para el trabajo a destajo.
* Art. 393: la remuneración que no se percibe en dinero se fija "por acuerdo
  de los interesados" o por el juez.
* Art. 395: remite a lo que paga el IESS a sus afiliados.

Defectos del texto vigente:

* Art. 389: el título es "Cuadros estadísticos de accidentes de trabajo", pero
  el texto trata de la multa por no denunciar el accidente y de la sanción al
  funcionario del Seguro Social. No dice cuál es el monto de la multa: remite a
  lo "previsto en este Código".
* Art. 399 y Art. 400: el Art. 399 prohíbe compensar la indemnización y el Art.
  400 permite descontar anticipos "sin perjuicio" del anterior. Si el Art. 399
  se aplica al pie de la letra, el descuento del Art. 400 queda sin efecto
  (`descuento_choca_con_el_art_399`). El modelo da prioridad al Art. 400, que es
  el específico (I-177).
* Art. 397: la multa de "ocho a cuarenta dólares" está fijada en dólares y no en
  remuneraciones básicas, y no se ha actualizado.

Las lecturas que el texto no fija son I-173 a I-177 e I-183 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 389: denuncia del accidente -/

/-- Art. 389: "El inspector del trabajo impondrá una multa de conformidad con
lo previsto en este Código al empleador que no hubiere denunciado el accidente
dentro de los treinta días de ocurrido". `none` es que nunca denunció. El plazo
se cuenta hasta el día 30 inclusive (I-173). -/
def correspondeMultaPorNoDenunciar (diasHastaLaDenuncia : Option Nat) : Bool :=
  match diasHastaLaDenuncia with
  | none => true
  | some d => decide (30 < d)

example : correspondeMultaPorNoDenunciar (some 30) = false := by decide
example : correspondeMultaPorNoDenunciar (some 31) = true := by decide
example : correspondeMultaPorNoDenunciar none = true := by decide

/-- Art. 389: "En caso de juicio, el juez, de oficio, impondrá al demandado el
máximo de la sanción antes prevista, de no aparecer de autos la copia
certificada de la denuncia hecha ante el inspector del trabajo." -/
def juezImponeLaMultaMaxima (constaLaCopiaDeLaDenuncia : Bool) : Bool :=
  !constaLaCopiaDeLaDenuncia

/-! ## Arts. 390 y 392: remuneración anual -/

/-- Art. 390: "entiéndese por remuneración anual la recibida por el trabajador
durante el año anterior al accidente o enfermedad, de acuerdo con el artículo 95
de este Código." Y: "Para el trabajador que no ha laborado un año completo se
obtendrá el promedio correspondiente en base a la remuneración diaria o mensual
percibida durante el tiempo de labor." `percibidoPorMes` es lo percibido cada
mes, del más antiguo al más reciente, ya con el criterio del Art. 95. Con menos
de un año se promedia y se lleva a doce meses (I-174). -/
def remuneracionAnualParaIndemnizar (percibidoPorMes : List Centavos) : Centavos :=
  let ultimoAnio := percibidoPorMes.reverse.take 12
  if ultimoAnio.length = 12 then ultimoAnio.sum else ultimoAnio.sum / ultimoAnio.length * 12

/-- Quien cobró lo mismo cada mes, por un mes o por un año, tiene una
remuneración anual de doce veces ese monto. -/
theorem anual_constante (x : Centavos) {n : Nat} (hn : 0 < n) (h : n ≤ 12) :
    remuneracionAnualParaIndemnizar (List.replicate n x) = 12 * x := by
  simp only [remuneracionAnualParaIndemnizar, List.reverse_replicate, List.take_replicate,
    List.sum_replicate_nat, List.length_replicate]
  have hm : min 12 n = n := by omega
  rw [hm]
  by_cases hn12 : n = 12
  · subst hn12
    simp [Nat.mul_comm]
  · have hne : ¬ n = 12 := hn12
    simp only [hne, ite_false]
    rw [Nat.mul_div_cancel_left x hn, Nat.mul_comm]

example : remuneracionAnualParaIndemnizar [usd 500, usd 700] = usd 7200 := by decide

/-- Art. 392: "Cuando se trate de un trabajador que sirva o haya servido a dos o
más empleadores, en distintas horas del día, se computará la remuneración como
si todas las ganancias hubiesen sido obtenidas en servicio del empleador para
quien trabajaba en el momento del accidente." -/
def remuneracionConVariosEmpleadores (gananciasPorEmpleador : List Centavos) : Centavos :=
  gananciasPorEmpleador.sum

example : remuneracionConVariosEmpleadores [usd 400, usd 250] = usd 650 := by decide

/-! ## Art. 394: remuneración no pactada -/

/-- Art. 394: "Si el trabajador no hubiere pactado el monto de su sueldo o jornal,
éste se considerará equivalente a la remuneración pagada por el mismo empleador
por servicios iguales, sin que en ningún caso sea inferior al mínimo legal." Si
no hay trabajadores en caso similar, la fija el juez, y se mantiene el mínimo
(I-175). -/
def remuneracionNoPactada (pagadaPorServiciosIguales : Option Centavos)
    (fijadaPorElJuez minimoLegal : Centavos) : Centavos :=
  valorEfectivo (pagadaPorServiciosIguales.getD fijadaPorElJuez) minimoLegal

theorem remuneracion_no_pactada_ge_minimo (p : Option Centavos) (j m : Centavos) :
    m ≤ remuneracionNoPactada p j m :=
  minimo_le_valorEfectivo _ _

example : remuneracionNoPactada (some (usd 300)) 0 (usd 482) = usd 482 := by decide

/-! ## Art. 396: indemnizaciones mayores por contrato -/

/-- Art. 396: "Los trabajadores podrán estipular con sus empleadores,
indemnizaciones mayores que las establecidas por este Código para el caso de
accidente o enfermedad." Rige lo pactado si mejora la ley y nunca menos. -/
def indemnizacionPactada (legal pactada : Centavos) : Centavos :=
  valorEfectivo pactada legal

theorem pactada_ge_legal (l p : Centavos) : l ≤ indemnizacionPactada l p :=
  minimo_le_valorEfectivo p l

/-- Es la regla del Art. 188 sobre el despido, sin tribunal de conciliación y
con el piso del Art. 326, numeral 2, de la Constitución. -/
theorem pactada_como_en_el_despido (l p : Centavos) :
    indemnizacionPactada l p = indemnizacionFinal l p false := by
  simp [indemnizacionPactada, indemnizacionFinal]

/-! ## Art. 397: primeros auxilios -/

/-- Art. 397: "Aun cuando el accidente provenga de fuerza mayor extraña al
trabajo, si acaece en el lugar en que éste se ejecuta, el empleador debe
prestar los primeros auxilios." -/
def debePrestarPrimerosAuxilios (ocurreEnElLugarDeTrabajo : Bool) : Bool :=
  ocurreEnElLugarDeTrabajo

/-- Art. 397: "Si no lo hace, se le impondrá una multa de ocho a cuarenta
dólares de los Estados Unidos de América en beneficio del trabajador." Los
extremos entran (I-183). -/
def multaDePrimerosAuxiliosValida (monto : Centavos) : Bool :=
  decide (usd 8 ≤ monto) && decide (monto ≤ usd 40)

example : multaDePrimerosAuxiliosValida (usd 8) = true := by decide
example : multaDePrimerosAuxiliosValida (usd 40) = true := by decide
example : multaDePrimerosAuxiliosValida (usd 41) = false := by decide

/-! ## Art. 398: aumento por no prevenir el riesgo -/

/-- Art. 398: "Las indemnizaciones determinadas por este título se aumentarán en
el cincuenta por ciento cuando el riesgo se produzca por no haber observado el
empleador las precauciones que, según los casos, prescriba el Capítulo de
"Prevención de los Riesgos del Trabajo", o se especificaren en los
reglamentos." -/
def indemnizacionConAumento (indemnizacion : Centavos) (noObservoPrecauciones : Bool) :
    Centavos :=
  if noObservoPrecauciones then indemnizacion + porcentaje 50 indemnizacion else indemnizacion

/-- El aumento nunca baja la indemnización. -/
theorem aumento_no_baja (i : Centavos) (b : Bool) : i ≤ indemnizacionConAumento i b := by
  simp only [indemnizacionConAumento, Centavos]
  split <;> omega

example : indemnizacionConAumento (usd 10000) true = usd 15000 := by decide

/-- La indemnización que se paga: primero el aumento del Art. 398 y después la
rebaja del juez de los Arts. 374 y 385, que se calcula sobre la suma ya
aumentada (I-176). -/
def indemnizacionDeAccidente (base : Centavos) (noObservoPrecauciones : Bool)
    (rebajaPedida : Nat) (trabajoOcasional condicionEconomicaProbada : Bool) : Centavos :=
  indemnizacionRebajada (indemnizacionConAumento base noObservoPrecauciones) rebajaPedida
    (topeDeRebaja trabajoOcasional condicionEconomicaProbada)

example : indemnizacionDeAccidente (usd 10000) true 30 false true = usd 10500 := by decide

/-! ## Arts. 399 y 400: inembargabilidad y descuento -/

/-- Art. 399: "Los derechos que las disposiciones de este título conceden a los
trabajadores o a sus derechohabientes no pueden cederse, compensarse,
retenerse, ni embargarse." -/
def puedeCompensarseSegunElArt399 : Bool := false

/-- Art. 400: "de la cantidad que el empleador debiere por concepto de
indemnización, se descontará lo que el trabajador adeudare al empleador por
anticipos de salario, siempre que tal descuento no exceda del diez por ciento
del monto total de la indemnización." -/
def descuentoPorAnticipos (indemnizacion adeudado : Centavos) : Centavos :=
  min adeudado (porcentaje 10 indemnizacion)

/-- El descuento nunca pasa del diez por ciento de la indemnización. -/
theorem descuento_le_diez_por_ciento (i a : Centavos) :
    descuentoPorAnticipos i a ≤ porcentaje 10 i := by
  exact Nat.min_le_right _ _

/-- Lo que recibe la víctima tras el descuento. -/
def indemnizacionNetaDeAnticipos (indemnizacion adeudado : Centavos) : Centavos :=
  indemnizacion - descuentoPorAnticipos indemnizacion adeudado

example : indemnizacionNetaDeAnticipos (usd 10000) (usd 3000) = usd 9000 := by decide

/-- Defecto: el Art. 399 prohíbe compensar y el Art. 400 manda descontar una
parte. Existe un caso donde el descuento es positivo aunque el Art. 399
prohíba toda compensación. -/
theorem descuento_choca_con_el_art_399 :
    puedeCompensarseSegunElArt399 = false ∧ 0 < descuentoPorAnticipos (usd 10000) (usd 3000) := by
  decide

end LeyesEcuador.CodigoTrabajo
