import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Contrato de trabajo juvenil (Código del Trabajo, Arts. 34.1, 34.2, 34.3 y 34.4)

Autor: Daniel Sánchez

Quién puede ser contratado bajo esta modalidad, cuántos contratos juveniles
puede tener un empleador con el aporte patronal a cargo del Estado y cuánto
paga el Estado y cuánto el empleador. El Código no fija la tasa del aporte
patronal; la remite al IESS, así que el modelo la recibe como dato.

Las lecturas que el texto no fija son I-74 y I-75 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 34.1: quién es persona joven -/

/-- Art. 34.1: "El contrato de trabajo juvenil es el convenio por el cual se
vincula laboralmente a una persona joven comprendida entre los dieciocho (18) y
veintinueve (29) años de edad". Los dos extremos están incluidos (I-74). -/
def esPersonaJoven (edad : Nat) : Bool := 18 ≤ edad && edad ≤ 29

/-- Art. 34.4: "Los contratos de trabajo de empleo juvenil deberán celebrarse
por escrito". -/
def contratoJuvenilValido (edad : Nat) (porEscrito : Bool) : Bool :=
  esPersonaJoven edad && porEscrito

example : esPersonaJoven 17 = false := by decide
example : esPersonaJoven 18 = true := by decide
example : esPersonaJoven 29 = true := by decide
example : esPersonaJoven 30 = false := by decide

/-! ## Art. 34.2: condiciones del trabajo juvenil -/

/-- Art. 34.2: "la utilización de esta modalidad contractual siempre implicará
aumento del número total de trabajadores estables del empleador." Los
estables después de contratar a los jóvenes deben superar los de antes. -/
def aumentaLaNominaEstable (establesAntes establesDespues : Nat) : Bool :=
  establesAntes < establesDespues

/-! ## Art. 34.3: aporte a la seguridad social -/

/-- El tope del 20 % de la nómina estable, redondeado hacia abajo (I-75). -/
def cupoJuvenil (nominaEstable : Nat) : Nat := nominaEstable * 20 / 100

/-- Art. 34.3: el Estado paga "siempre que el número de contratos juveniles no
supere el 20% del total de la nómina estable de trabajadores de cada
empresa." -/
def dentroDelTope (juveniles nominaEstable : Nat) : Bool :=
  juveniles * 100 ≤ 20 * nominaEstable

/-- Dentro del tope es lo mismo que no pasar del cupo redondeado hacia abajo. -/
theorem dentro_del_tope_iff (j n : Nat) :
    dentroDelTope j n = true ↔ j ≤ cupoJuvenil n := by
  simp only [dentroDelTope, cupoJuvenil, decide_eq_true_eq]
  omega

/-- Art. 34.3: "si el número de trabajadores es superior al 20% de la nómina de
trabajadores estables, la totalidad de la aportación patronal de aquellos
trabajadores que superen dicho porcentaje la pagará el empleador." Los
contratos con aporte a cargo del Estado son los que caben en el cupo. -/
def juvenilesConAporteDelEstado (juveniles nominaEstable : Nat) : Nat :=
  min juveniles (cupoJuvenil nominaEstable)

/-- Cuántos contratos juveniles pagan todo el aporte. -/
def juvenilesConAporteDelEmpleador (juveniles nominaEstable : Nat) : Nat :=
  juveniles - juvenilesConAporteDelEstado juveniles nominaEstable

theorem juveniles_se_reparten (j n : Nat) :
    juvenilesConAporteDelEstado j n + juvenilesConAporteDelEmpleador j n = j := by
  simp only [juvenilesConAporteDelEstado, juvenilesConAporteDelEmpleador]
  omega

/-- Dentro del tope, el empleador no paga todo el aporte de ninguno. -/
theorem dentro_del_tope_ninguno_paga_todo (j n : Nat) (h : dentroDelTope j n = true) :
    juvenilesConAporteDelEmpleador j n = 0 := by
  have := (dentro_del_tope_iff j n).mp h
  simp only [juvenilesConAporteDelEmpleador, juvenilesConAporteDelEstado]
  omega

/-- Art. 34.3: el aporte "será cubierto por el Estado Central hasta dos
salarios básicos unificados del trabajador en general por un año". Art. 34.4:
"la obligación del Estado Central para el pago del aporte del empleador será
cubierta siempre y cuando el trabajador tenga estabilidad al menos doce
meses." Base del salario que cubre el Estado, en el mes `mes` del contrato. -/
def baseCubiertaPorElEstado (salario salarioBasico : Centavos) (dentroDelCupo : Bool)
    (mes mesesDeEstabilidad : Nat) : Centavos :=
  if dentroDelCupo && mes ≤ 12 && 12 ≤ mesesDeEstabilidad then min salario (2 * salarioBasico)
  else 0

/-- Aporte patronal total sobre el salario, con la tasa `tasa` por ciento que
fija el IESS. -/
def aporteTotal (tasa : Nat) (salario : Centavos) : Centavos := porcentaje tasa salario

/-- Lo que paga el Estado. -/
def aporteDelEstado (tasa : Nat) (base : Centavos) : Centavos := porcentaje tasa base

/-- Art. 34.3: "Si el salario es superior a dos salarios básicos unificados del
trabajador en general, la diferencia de la aportación la pagará el empleador".
El empleador paga lo que el Estado no cubre. -/
def aporteDelEmpleador (tasa : Nat) (salario base : Centavos) : Centavos :=
  porcentaje tasa salario - porcentaje tasa base

theorem porcentaje_mono (tasa : Nat) {a b : Centavos} (h : a ≤ b) :
    porcentaje tasa a ≤ porcentaje tasa b :=
  Nat.div_le_div_right (Nat.mul_le_mul_right tasa h)

/-- Entre el Estado y el empleador se paga exactamente el aporte total. -/
theorem estado_mas_empleador (tasa : Nat) (salario base : Centavos) (h : base ≤ salario) :
    aporteDelEstado tasa base + aporteDelEmpleador tasa salario base
      = aporteTotal tasa salario := by
  have := porcentaje_mono tasa h
  simp only [aporteDelEstado, aporteDelEmpleador, aporteTotal]
  exact Nat.add_sub_cancel' this

/-- Con salario de hasta dos salarios básicos, dentro del cupo, en el primer
año y con estabilidad de doce meses, el empleador no paga aporte. -/
theorem estado_paga_todo (tasa : Nat) (salario sbu : Centavos) (mes meses : Nat)
    (hs : salario ≤ 2 * sbu) (hm : mes ≤ 12) (he : 12 ≤ meses) :
    aporteDelEmpleador tasa salario
      (baseCubiertaPorElEstado salario sbu true mes meses) = 0 := by
  have h1 : mes ≤ 12 := hm
  simp only [baseCubiertaPorElEstado, aporteDelEmpleador]
  simp [hm, he, Nat.min_eq_left hs]

/-- Fuera del cupo, el empleador paga la totalidad. -/
theorem fuera_del_cupo_paga_todo (tasa : Nat) (salario sbu : Centavos) (mes meses : Nat) :
    aporteDelEmpleador tasa salario
      (baseCubiertaPorElEstado salario sbu false mes meses) = aporteTotal tasa salario := by
  simp [baseCubiertaPorElEstado, aporteDelEmpleador, aporteTotal, porcentaje]

/-- Art. 34.3: "Solo el valor pagado al trabajador por concepto de
remuneración se considerará gasto deducible para efectos del Impuesto a la
Renta del empleador, cuando el aporte patronal lo cubra en su totalidad el
Estado Central". Si el empleador cubrió parte del aporte, esa parte también
es deducible. -/
def gastoDeducible (remuneracion aportePagadoPorElEmpleador : Centavos) : Centavos :=
  remuneracion + aportePagadoPorElEmpleador

/-- Con el aporte entero a cargo del Estado, el gasto deducible es solo la
remuneración. -/
theorem deducible_sin_aporte_del_empleador (r : Centavos) : gastoDeducible r 0 = r := by
  simp [gastoDeducible]

example : cupoJuvenil 100 = 20 := by decide
example : dentroDelTope 20 100 = true := by decide
example : dentroDelTope 21 100 = false := by decide
example : juvenilesConAporteDelEmpleador 25 100 = 5 := by decide
example : baseCubiertaPorElEstado (usd 1000) (usd 482) true 1 12 = usd 964 := by decide
example : aporteDelEmpleador 11 (usd 1000) (usd 964) = 396 := by decide

end LeyesEcuador.CodigoTrabajo
