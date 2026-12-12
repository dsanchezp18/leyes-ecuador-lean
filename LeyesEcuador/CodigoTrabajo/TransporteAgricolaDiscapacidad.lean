import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.CodigoTrabajo.Jornada
import LeyesEcuador.CodigoTrabajo.ObligacionesEmpleador

/-!
# Transporte, trabajo agrícola y riesgo con discapacidad (Código del Trabajo, Arts. 318, 319, 320, 325, 326, 327, 329, 337 y los artículos innumerados posteriores al Art. 346)

Autor: Daniel Sánchez

Del capítulo de las empresas de transporte: el cupo de ecuatorianos, la libreta,
los turnos que suman la jornada ordinaria, los recargos, las horas que no son
extraordinarias y las faltas graves especiales. Del capítulo del trabajo
agrícola: la deducción por alimentación. Del título de las personas con
discapacidad: la multa por no prevenir el riesgo.

Quedan sin regla que se pueda calcular:

* Arts. 316 y 317: a quiénes comprende el capítulo de transporte.
* Arts. 321, 322, 323, 324, 328 y 330: multa "según el reglamento", traslado,
  remisión al Art. 82, duración del viaje, escalafón y huelga.
* Arts. 331 a 336, 338 a 346: definiciones agrícolas, fijación de salarios por
  comisiones, remisión a las normas generales, deberes y prohibiciones sin
  cifra, y procedimiento ante el inspector del trabajo.
* El artículo innumerado de la inclusión al trabajo de las personas con
  discapacidad y el que remite a las normas generales para las
  reclamaciones.

Defectos del texto vigente:

* Art. 323: dice que no se aplica a los trabajadores de transporte "la
  prohibición que contempla el artículo 82". El Art. 82 vigente trata de la
  remuneración por horas, días, semanas y mensualidades y de la jornada
  parcial, y no contiene ninguna prohibición.
* Art. 337: la deducción por alimentación puede llegar al veinticinco por ciento
  del salario mínimo y a la vez el trabajador no puede recibir en dinero menos
  que el mínimo. Con un salario igual al mínimo, las dos reglas se contradicen
  (`deduccion_literal_rompe_el_minimo`). El modelo da prioridad al mínimo en
  dinero (I-163).

Las lecturas que el texto no fija son I-162, I-163, I-181, I-182 e I-184 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-! ## Art. 318: ochenta por ciento de ecuatorianos -/

/-- Art. 318: "En esta clase de empresas el personal de trabajadores estará
integrado, por lo menos con un ochenta por ciento de ecuatorianos." Se cuentan
personas (I-181). -/
def transporteCumpleCupoNacional (ecuatorianos totalDeTrabajadores : Nat) : Bool :=
  alMenos 80 100 ecuatorianos totalDeTrabajadores

example : transporteCumpleCupoNacional 8 10 = true := by decide
example : transporteCumpleCupoNacional 7 10 = false := by decide

/-- Si se cumple el cupo, los extranjeros no pasan de la quinta parte. -/
theorem extranjeros_a_lo_sumo_un_quinto {e t : Nat} (hle : e ≤ t)
    (h : transporteCumpleCupoNacional e t = true) : 5 * (t - e) ≤ t := by
  simp only [transporteCumpleCupoNacional, alMenos, decide_eq_true_eq] at h
  omega

/-! ## Arts. 319 y 320: libreta del trabajador de transporte -/

/-- Art. 319: lo que consta en la libreta. Cada campo dice si consta. -/
structure Libreta where
  /-- "El nombre y la edad del trabajador" -/
  nombreYEdad : Bool
  /-- "Su nacionalidad y domicilio" -/
  nacionalidadYDomicilio : Bool
  /-- "Las fechas de ingreso y cese" -/
  fechasDeIngresoYCese : Bool
  /-- "El salario o sueldo" -/
  salarioOSueldo : Bool
  /-- "El cargo que desempeña y la clase y número del vehículo" -/
  cargoYVehiculo : Bool
  /-- "El número y fecha del brevet o autorización del manejo" -/
  brevet : Bool

/-- Art. 319: la libreta es completa si consta todo lo de los seis numerales. -/
def libretaCompleta (l : Libreta) : Bool :=
  l.nombreYEdad && l.nacionalidadYDomicilio && l.fechasDeIngresoYCese && l.salarioOSueldo
    && l.cargoYVehiculo && l.brevet

/-- Art. 320: "El empleador no podrá ocupar trabajadores que carezcan de esta
libreta." -/
def empleadorPuedeOcupar (libreta : Option Libreta) : Bool :=
  libreta.isSome

theorem sin_libreta_no_se_ocupa : empleadorPuedeOcupar none = false := rfl

/-! ## Art. 325: turnos y jornada ordinaria -/

/-- Art. 325: "su duración podrá exceder de las ocho horas diarias, siempre que
se establezcan turnos". Y: "La empresa o el propietario de vehículos hará la
distribución de los turnos de modo que sumadas las horas de servicio de cada
trabajador resulte las ocho horas diarias, como jornada ordinaria." `horas` son
las horas de cada día del período, sábados, domingos y descansos incluidos. El
período no lo fija el texto (I-162). -/
def turnosCumplenJornadaOrdinaria (horas : List Nat) : Bool :=
  horas.sum == 8 * horas.length

/-- Dos días de diez y seis horas suman dieciséis: cumplen. -/
example : turnosCumplenJornadaOrdinaria [10, 6] = true := by decide

example : turnosCumplenJornadaOrdinaria [10, 8] = false := by decide

/-- Ocho horas todos los días siempre cumplen. -/
theorem ocho_horas_cumplen (n : Nat) :
    turnosCumplenJornadaOrdinaria (List.replicate n 8) = true := by
  simp [turnosCumplenJornadaOrdinaria, List.sum_replicate_nat, Nat.mul_comm]

/-! ## Art. 326: trabajos suplementarios -/

/-- Art. 326: "De haber trabajos suplementarios, el trabajador tendrá derecho a
percibir los aumentos que, en cada caso, prescribe este Código." Son los
recargos del Art. 55. -/
def pagoHoraSuplementariaDeTransporte (valorHora : Centavos) (f : Franja) : Centavos :=
  pagoHoraSuplementaria valorHora f

theorem transporte_paga_como_el_art_55 (v : Centavos) (f : Franja) :
    pagoHoraSuplementariaDeTransporte v f = pagoHoraSuplementaria v f := rfl

/-! ## Art. 327: lo que no son horas extraordinarias -/

/-- Art. 327: "No se considerarán horas extraordinarias las que el trabajador
ocupe, fuera de sus turnos, a causa de errores en la ruta, o en casos de
accidente de que fuera culpable." -/
def esHoraExtraordinariaDeTransporte (fueraDeSusTurnos porErrorEnLaRuta accidenteConSuCulpa :
    Bool) : Bool :=
  fueraDeSusTurnos && !(porErrorEnLaRuta || accidenteConSuCulpa)

theorem error_de_ruta_no_paga : esHoraExtraordinariaDeTransporte true true false = false := rfl

theorem fuera_de_turno_sin_culpa_paga :
    esHoraExtraordinariaDeTransporte true false false = true := rfl

/-! ## Art. 329: causas especiales de despido -/

/-- Art. 329: "Además de las causas puntualizadas en el artículo 172 de este
Código son faltas graves que autorizan el despido de los conductores,
maquinistas, fogoneros, guardavías, guardabarreras, guardagujas y, en general,
del personal que tenga a su cargo funciones análogas a las de éstos, las
siguientes". Numeral 1: "Desempeñar el servicio bajo la influencia de bebidas
alcohólicas o de alucinógenos o de substancias estupefacientes o
psicotrópicas". Numeral 2: "Faltar a su trabajo sin previo aviso y sin causa
justificada, por más de veinticuatro horas". Numeral 3: "El retraso sin causa
justa al servicio, cuando se repita por más de tres veces en el mes". Numeral
4: "La inobservancia de los reglamentos de tránsito y de los especiales de la
empresa, legalmente aprobados, en lo que se refiere a evitar accidentes."
Cada cifra se cuenta como "más de" (I-182). -/
def faltaGraveDeTransporte (personalDeTransporte bajoInfluencia : Bool)
    (horasDeFaltaSinAvisoNiCausa retrasosSinCausaEnElMes : Nat)
    (inobservanciaDeReglamentos : Bool) : Bool :=
  personalDeTransporte && (bajoInfluencia || decide (24 < horasDeFaltaSinAvisoNiCausa)
    || decide (3 < retrasosSinCausaEnElMes) || inobservanciaDeReglamentos)

example : faltaGraveDeTransporte true false 24 3 false = false := by decide
example : faltaGraveDeTransporte true false 25 0 false = true := by decide
example : faltaGraveDeTransporte true false 0 4 false = true := by decide

/-- Quien no es del personal de transporte no cae en estas causas especiales. -/
theorem otro_personal_no_cae (b : Bool) (h r : Nat) (i : Bool) :
    faltaGraveDeTransporte false b h r i = false := by
  simp [faltaGraveDeTransporte]

/-! ## Art. 337: deducción por alimentación del jornalero -/

/-- Art. 337: "La deducción no podrá ser superior al veinticinco por ciento del
salario mínimo." -/
def deduccionMaximaPorAlimentacion (salarioMinimo : Centavos) : Centavos :=
  porcentaje 25 salarioMinimo

/-- Art. 337: "En ningún caso, el trabajador recibirá en dinero un salario
inferior al mínimo legal." La deducción que se aplica es la pactada, sin pasar
del tope del veinticinco por ciento y sin bajar el pago en dinero del mínimo
(I-163). -/
def deduccionAplicable (salario salarioMinimo pactada : Centavos) : Centavos :=
  min pactada (min (deduccionMaximaPorAlimentacion salarioMinimo) (salario - salarioMinimo))

/-- Lo que el jornalero recibe en dinero. -/
def pagoEnDineroDelJornalero (salario salarioMinimo pactada : Centavos) : Centavos :=
  salario - deduccionAplicable salario salarioMinimo pactada

/-- Con salario no menor que el mínimo, el pago en dinero nunca baja del
mínimo. -/
theorem pago_en_dinero_ge_minimo {s m p : Centavos} (h : m ≤ s) :
    m ≤ pagoEnDineroDelJornalero s m p := by
  have h1 : deduccionAplicable s m p ≤ s - m :=
    Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
  simp only [pagoEnDineroDelJornalero, Centavos] at *
  omega

/-- La deducción aplicada nunca pasa del veinticinco por ciento del mínimo. -/
theorem deduccion_aplicable_le_tope (s m p : Centavos) :
    deduccionAplicable s m p ≤ deduccionMaximaPorAlimentacion m := by
  exact Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_left _ _)

/-- Leídos al pie de la letra, el tope del veinticinco por ciento y el mínimo
en dinero chocan: con salario igual al mínimo (US$ 482) y la deducción máxima,
el pago en dinero queda bajo el mínimo. -/
theorem deduccion_literal_rompe_el_minimo :
    usd 482 - deduccionMaximaPorAlimentacion (usd 482) < usd 482 := by
  decide

/-- Con salario igual al mínimo, el modelo no deduce nada. -/
example : deduccionAplicable (usd 482) (usd 482) (usd 100) = 0 := by decide

/-- Con salario de US$ 602,50 (el mínimo más el veinticinco por ciento), se
deduce el tope de US$ 120,50. -/
example : deduccionAplicable 60250 (usd 482) (usd 200) = 12050 := by decide

/-! ## Segundo artículo innumerado posterior al Art. 346: riesgo que causa discapacidad -/

/-- `innumerado-tras-346-2` Segundo artículo innumerado posterior al Art. 346, de prevención, agregado
por la Ley 28 (R.O. 198, 2006):
"serán sancionados con una multa de diez remuneraciones básicas mínimas
unificadas del trabajador en general". La multa se impone cuando el empleador
no observó las normas de prevención, seguridad e higiene y por eso el
trabajador sufrió una enfermedad profesional o un accidente que motivó una
discapacidad, lesión corporal o perturbación funcional. Se impone una vez por
hecho (I-184). -/
def multaPorRiesgoQueDiscapacita (noObservoPrevencion causoDiscapacidad : Bool)
    (salarioBasico : Centavos) : Centavos :=
  if noObservoPrevencion && causoDiscapacidad then 10 * salarioBasico else 0

/-- Es el mismo monto de diez remuneraciones básicas que el Art. 42,
numeral 33, impone por mes al empleador que no contrata personas con
discapacidad. -/
theorem multa_igual_a_la_del_cupo (s : Centavos) :
    multaPorRiesgoQueDiscapacita true true s = multaMensualPorDiscapacidad s := rfl

example : multaPorRiesgoQueDiscapacita true true (usd 482) = usd 4820 := by decide
example : multaPorRiesgoQueDiscapacita false true (usd 482) = 0 := by decide

/-- `innumerado-tras-346-2` Del mismo artículo innumerado posterior al Art. 346: los empleadores
"asumirán las obligaciones que sobre la responsabilidad patronal por
accidentes de trabajo y enfermedades profesionales establece el Código del
Trabajo en caso de no estar afiliado a la seguridad social o no tener las
aportaciones mínimas para acceder a estos beneficios." -/
def empleadorAsumeLaResponsabilidadPatronal (afiliado conAportacionesMinimas : Bool) : Bool :=
  !afiliado || !conAportacionesMinimas

theorem afiliado_con_aportes_no_asume :
    empleadorAsumeLaResponsabilidadPatronal true true = false := rfl

end LeyesEcuador.CodigoTrabajo
