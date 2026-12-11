import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea
import LeyesEcuador.CodigoTrabajo.ClasesContrato

/-!
# Obligaciones del empleador (Código del Trabajo, Arts. 42, 42.2, 42.3, 42.4 y 43)

Autor: Daniel Sánchez

De los treinta y ocho numerales del Art. 42 se formalizan los que traen una
cifra o un umbral: comedores (4), escuelas (5), almacenes (6), permiso para
votar (9), enfermedad sin seguro (19), trabajadores sociales (24), reemplazos
(25), becas (27), licencia por luto (30), aviso al IESS (31), personas con
discapacidad (33). Los demás (registro, útiles, trato, certificados,
comisiones, vestido, exhibición de planillas, adaptación del puesto, reporte de
enfermedades) son deberes sin cifra y no tienen regla calculable.

El Art. 42.1 (prácticas prohibidas en la contratación) no se formaliza: exige
solo competencias y capacidades, un juicio sin medida, y remite al "artículo
19" que habla del contrato escrito, no de elementos diferenciadores.

Las lecturas que el texto no fija son I-76 a I-81 en `docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- Un kilómetro, en metros. -/
def kilometro : Nat := 1000

/-- Multa diaria en un rango de dólares, `minimo` a `maximo`. -/
def multaDiariaValida (minimo maximo diaria : Centavos) : Bool :=
  minimo ≤ diaria && diaria ≤ maximo

/-- Multa acumulada por los días que dura el incumplimiento. -/
def multaAcumulada (diaria : Centavos) (dias : Nat) : Centavos := diaria * dias

/-! ## Art. 42, numerales 4, 5 y 6: comedores, escuelas y almacenes -/

/-- Art. 42, numeral 4: "Establecer comedores para los trabajadores cuando
éstos laboren en número de cincuenta o más en la fábrica o empresa, y los
locales de trabajo estuvieren situados a más de dos kilómetros de la población
más cercana;". Las dos condiciones van juntas. -/
def debeHaberComedor (trabajadores distanciaEnMetros : Nat) : Bool :=
  50 ≤ trabajadores && 2 * kilometro < distanciaEnMetros

/-- Art. 42, numeral 5: "Establecer escuelas elementales en beneficio de los
hijos de los trabajadores, cuando se trate de centros permanentes de trabajo
ubicados a más de dos kilómetros de distancia de las poblaciones y siempre que
la población escolar sea por lo menos de veinte niños". -/
def debeHaberEscuela (centroPermanente : Bool) (distanciaEnMetros ninos : Nat) : Bool :=
  centroPermanente && 2 * kilometro < distanciaEnMetros && 20 ≤ ninos

/-- Art. 42, numeral 6: "Si se trata de fábricas u otras empresas que tuvieren
diez o más trabajadores, establecer almacenes de artículos de primera
necesidad". -/
def debeHaberAlmacen (trabajadores : Nat) : Bool := 10 ≤ trabajadores

/-- Art. 42, numeral 6: quienes no cumplan "serán sancionados con multa de 4 a
20 dólares de los Estados Unidos de América diarios". -/
def multaAlmacenValida (diaria : Centavos) : Bool := multaDiariaValida (usd 4) (usd 20) diaria

example : debeHaberComedor 50 2001 = true := by decide
example : debeHaberComedor 49 2001 = false := by decide
example : debeHaberComedor 50 2000 = false := by decide
example : debeHaberEscuela true 3000 20 = true := by decide
example : debeHaberEscuela true 3000 19 = false := by decide
example : debeHaberAlmacen 10 = true := by decide
example : multaAlmacenValida (usd 21) = false := by decide

/-! ## Art. 42, numeral 9: tiempo para votar -/

/-- Horas que el empleador concede para votar como máximo. -/
def maximoHorasSufragio : Nat := 4

/-- Art. 42, numeral 9: "Conceder a los trabajadores el tiempo necesario para
el ejercicio del sufragio en las elecciones populares establecidas por la ley,
siempre que dicho tiempo no exceda de cuatro horas". Se concede el tiempo
necesario, hasta cuatro horas. -/
def horasDeSufragioConcedidas (necesarias : Nat) : Nat := min necesarias maximoHorasSufragio

theorem sufragio_a_lo_sumo_cuatro (n : Nat) : horasDeSufragioConcedidas n ≤ 4 :=
  Nat.min_le_right n 4

theorem sufragio_no_excede_lo_necesario (n : Nat) : horasDeSufragioConcedidas n ≤ n :=
  Nat.min_le_left n 4

/-! ## Art. 42, numeral 19: enfermedad no profesional -/

/-- Art. 42, numeral 19: "Pagar al trabajador, cuando no tenga derecho a la
prestación por parte del Instituto Ecuatoriano de Seguridad Social, el
cincuenta por ciento de su remuneración en caso de enfermedad no profesional,
hasta por dos meses en cada año". Recibe la remuneración mensual y los meses
de baja del año. -/
def pagoPorEnfermedad (remuneracionMensual : Centavos) (mesesDeBaja : Nat)
    (iessPresta : Bool) : Centavos :=
  if iessPresta then 0 else porcentaje 50 remuneracionMensual * min mesesDeBaja 2

/-- Nunca se paga más que el cien por ciento de dos meses. -/
theorem enfermedad_le_dos_meses (r : Centavos) (m : Nat) (b : Bool) :
    pagoPorEnfermedad r m b ≤ r * 2 := by
  unfold pagoPorEnfermedad
  split
  · exact Nat.zero_le _
  · have h1 : porcentaje 50 r ≤ r := Nat.div_le_of_le_mul (by unfold Centavos at *; omega)
    have h2 : min m 2 ≤ 2 := Nat.min_le_right m 2
    calc porcentaje 50 r * min m 2 ≤ r * 2 := Nat.mul_le_mul h1 h2

example : pagoPorEnfermedad (usd 1000) 3 false = usd 1000 := by decide
example : pagoPorEnfermedad (usd 1000) 1 false = usd 500 := by decide
example : pagoPorEnfermedad (usd 1000) 3 true = 0 := by decide

/-! ## Art. 42, numeral 24: trabajadores sociales -/

/-- Art. 42, numeral 24: "La empresa que cuente con cien o más trabajadores
está obligada a contratar los servicios de un trabajador social titulado. Las
que tuvieren trescientos o más, contratarán otro trabajador social por cada
trescientos de excedente." Se cuenta un trabajador social desde cien y, desde
trescientos, uno más por cada trescientos (I-76). -/
def trabajadoresSocialesRequeridos (trabajadores : Nat) : Nat :=
  if trabajadores < 100 then 0
  else if trabajadores < 300 then 1
  else 1 + trabajadores / 300

theorem sociales_monotonos {a b : Nat} (h : a ≤ b) :
    trabajadoresSocialesRequeridos a ≤ trabajadoresSocialesRequeridos b := by
  unfold trabajadoresSocialesRequeridos
  repeat' split
  all_goals omega

example : trabajadoresSocialesRequeridos 99 = 0 := by decide
example : trabajadoresSocialesRequeridos 100 = 1 := by decide
example : trabajadoresSocialesRequeridos 299 = 1 := by decide
example : trabajadoresSocialesRequeridos 300 = 2 := by decide
example : trabajadoresSocialesRequeridos 600 = 3 := by decide

/-! ## Art. 42, numeral 25: reemplazos -/

/-- Art. 42, numeral 25: "Pagar al trabajador reemplazante una remuneración no
inferior a la básica que corresponda al reemplazado." -/
def pagoDeReemplazoValido (pago remuneracionBasicaDelReemplazado : Centavos) : Bool :=
  remuneracionBasicaDelReemplazado ≤ pago

/-- Art. 42, numeral 25: para los obreros del sector público el reemplazo exige
"informe favorable de la Unidad de Administración de Talento Humano", "la
verificación del cumplimiento del perfil requerido para el cargo", "certificación
de disponibilidad presupuestaria" y "la aceptación expresa de la persona
trabajadora". Todas juntas. -/
def reemplazoPublicoValido (informeFavorable perfilVerificado disponibilidadPresupuestaria
    aceptacionExpresa : Bool) : Bool :=
  informeFavorable && perfilVerificado && disponibilidadPresupuestaria && aceptacionExpresa

/-- Falta una sola condición y el reemplazo público no vale. -/
theorem reemplazo_publico_sin_aceptacion (a b c : Bool) :
    reemplazoPublicoValido a b c false = false := by
  simp [reemplazoPublicoValido]

/-! ## Art. 42, numeral 27: becas de estudio -/

/-- Lo que el numeral 27 necesita saber del trabajador becario y la empresa. -/
structure Beca where
  /-- Días de actividad laboral del trabajador. -/
  diasDeActividadLaboral : Nat
  /-- Días de trabajo en la misma empresa. -/
  diasEnLaEmpresa : Nat
  trabajadoresDeLaEmpresa : Nat
  /-- Becarios de la empresa, contado este. -/
  becarios : Nat
  deriving Repr

/-- Art. 42, numeral 27: al trabajador "que, teniendo más de cinco años de
actividad laboral y no menos de dos años de trabajo en la misma empresa,
obtuviere beca para estudios en el extranjero", "siempre que la empresa cuente
con quince o más trabajadores y el número de becarios no exceda del dos por
ciento del total de ellos." Los años se cuentan de 365 días (I-02). -/
def becaObligatoria (b : Beca) : Bool :=
  5 * diasDelAnio < b.diasDeActividadLaboral && 2 * diasDelAnio ≤ b.diasEnLaEmpresa
    && 15 ≤ b.trabajadoresDeLaEmpresa && b.becarios * 100 ≤ 2 * b.trabajadoresDeLaEmpresa

/-- Art. 42, numeral 27: "hasta por un año y con derecho a remuneración hasta
por seis meses". Días máximos de permiso. -/
def permisoMaximoDeBeca : Nat := diasDelAnio

/-- Meses máximos con remuneración. -/
def mesesDeBecaRemunerados (mesesDePermiso : Nat) : Nat := min mesesDePermiso 6

/-- Art. 42, numeral 27: "El becario, al regresar al país, deberá prestar sus
servicios por lo menos durante dos años en la misma empresa". -/
def servicioPosteriorCumplido (diasPrestados : Nat) : Bool := 2 * diasDelAnio ≤ diasPrestados

/-- Art. 42, numeral 27: "Los permisos por estudios se otorgarán hasta tres
horas, para estudios de educación media y superior". -/
def horasDePermisoDeEstudio (solicitadas : Nat) : Nat := min solicitadas 3

example : becaObligatoria
    { diasDeActividadLaboral := 5 * 365 + 1, diasEnLaEmpresa := 730,
      trabajadoresDeLaEmpresa := 100, becarios := 2 } = true := by decide
example : becaObligatoria
    { diasDeActividadLaboral := 5 * 365, diasEnLaEmpresa := 730,
      trabajadoresDeLaEmpresa := 100, becarios := 2 } = false := by decide
example : becaObligatoria
    { diasDeActividadLaboral := 3000, diasEnLaEmpresa := 730,
      trabajadoresDeLaEmpresa := 100, becarios := 3 } = false := by decide
example : mesesDeBecaRemunerados 12 = 6 := by decide

/-! ## Art. 42, numerales 30 y 31 -/

/-- Art. 42, numeral 30: "Conceder tres días de licencia con remuneración
completa al trabajador, en caso de fallecimiento de su cónyuge o de su
conviviente en unión de hecho o de sus parientes dentro del segundo grado de
consanguinidad o afinidad". -/
def diasDeLicenciaPorLuto : Nat := 3

/-- El pariente da derecho a la licencia hasta el segundo grado. -/
def parienteConLicencia (grado : Nat) : Bool := grado ≤ 2

/-- Art. 42, numeral 31: "Inscribir a los trabajadores en el Instituto
Ecuatoriano de Seguridad Social, desde el primer día de labores, dando aviso
de entrada dentro de los primeros quince días". -/
def avisoDeEntradaOportuno (diasDesdeElIngreso : Nat) : Bool := diasDesdeElIngreso ≤ 15

example : parienteConLicencia 2 = true := by decide
example : parienteConLicencia 3 = false := by decide
example : avisoDeEntradaOportuno 15 = true := by decide
example : avisoDeEntradaOportuno 16 = false := by decide

/-! ## Art. 42, numeral 33: personas con discapacidad -/

/-- Art. 42, numeral 33: "En el segundo año, la contratación será del 1% del
total de los trabajadores, en el tercer año el 2%, en el cuarto año el 3%
hasta llegar al quinto año en donde la contratación será del 4% del total de
los trabajadores, siendo ese el porcentaje fijo que se aplicará en los
sucesivos años." El primer año basta una persona. El año cuenta desde la
vigencia de la ley que sustituyó el numeral. -/
def porcentajeDiscapacidad (anioDeVigencia : Nat) : Nat :=
  if anioDeVigencia ≤ 1 then 0 else if 5 ≤ anioDeVigencia then 4 else anioDeVigencia - 1

/-- Art. 42, numeral 33: "El empleador público o privado, que cuente con un
número mínimo de veinticinco trabajadores, está obligado a contratar, al menos,
a una persona con discapacidad". Se exige al menos una persona y el porcentaje
del año, sin redondear (I-77). -/
def cumpleCupoDiscapacidad (anioDeVigencia total contratadas : Nat) : Bool :=
  total < 25 || (1 ≤ contratadas && alMenos (porcentajeDiscapacidad anioDeVigencia) 100 contratadas total)

/-- Desde el quinto año el porcentaje es fijo: 4 %. -/
theorem desde_quinto_anio_cuatro (a : Nat) (h : 5 ≤ a) : porcentajeDiscapacidad a = 4 := by
  unfold porcentajeDiscapacidad
  split <;> omega

/-- Art. 42, numeral 33: "una multa mensual equivalente a diez remuneraciones
básicas mínimas unificadas del trabajador en general". -/
def multaMensualPorDiscapacidad (salarioBasico : Centavos) : Centavos := 10 * salarioBasico

example : cumpleCupoDiscapacidad 5 24 0 = true := by decide
example : cumpleCupoDiscapacidad 5 25 0 = false := by decide
example : cumpleCupoDiscapacidad 5 25 1 = true := by decide
example : cumpleCupoDiscapacidad 5 26 1 = false := by decide
example : cumpleCupoDiscapacidad 5 100 4 = true := by decide
example : cumpleCupoDiscapacidad 5 100 3 = false := by decide
example : cumpleCupoDiscapacidad 2 100 1 = true := by decide
example : multaMensualPorDiscapacidad (usd 482) = usd 4820 := by decide

/-! ## Art. 42.2: reglas para la capacitación -/

/-- Art. 42.2, literal c): "La capacitación se realizará con un mínimo de 10
horas, de acuerdo a lo que determine el reglamento expedido por el ente rector
del trabajo." -/
def capacitacionMinimaEnHoras : Nat := 10

/-- Art. 42.2, literal a): el empleador capacitará "a todas las y los
trabajadores que consten en la nómina". Recibe las horas de cada uno. -/
def capacitacionCumple (horasPorTrabajador : List Nat) : Bool :=
  horasPorTrabajador.all (capacitacionMinimaEnHoras ≤ ·)

example : capacitacionCumple [10, 12] = true := by decide
example : capacitacionCumple [10, 9] = false := by decide

/-! ## Arts. 42.3 y 42.4: trabajadores mayores de cuarenta años -/

/-- "Mayor de cuarenta años" se lee como quien ha cumplido cuarenta (I-78, que
sigue a I-04). -/
def esMayorDeCuarenta (edad : Nat) : Bool := 40 ≤ edad

/-- Art. 42.3: "El empleador que cuente con veinticinco trabajadores, deberá
mantener a una o un trabajador mayor de cuarenta (40) años. Cuando mantenga el
empleador más de 25 trabajadores deberá mantener el 1% del total de su nómina
a trabajadores de más de 40 años de edad". Y: "Dicha obligación no podrá ser
menor del cuatro por ciento de la totalidad de sus trabajadores." El modelo
exige las tres condiciones: una persona, el 1 % y el 4 % (I-79). -/
def cumpleMayoresDeCuarenta (total mayores : Nat) : Bool :=
  total < 25 || (1 ≤ mayores && alMenos 1 100 mayores total && alMenos 4 100 mayores total)

/-- El 4 % ya incluye el 1 % y la persona: desde veinticinco trabajadores,
cumplir el 4 % es cumplirlo todo. -/
theorem mayores_basta_el_cuatro (total mayores : Nat) (h : 25 ≤ total) :
    cumpleMayoresDeCuarenta total mayores = alMenos 4 100 mayores total := by
  unfold cumpleMayoresDeCuarenta alMenos
  have h25 : ¬ total < 25 := by omega
  by_cases h4 : total * 4 ≤ mayores * 100
  · have h1 : 1 ≤ mayores := by omega
    have h2 : total ≤ mayores * 100 := by omega
    simp [h25, h4, h1, h2]
  · simp [h25, h4]

/-- Art. 42.4: "El empleador que incumpla con lo dispuesto en el artículo
precedente será sancionado con una multa de diez a veinte dólares diarios hasta
que cumpla con su obligación." -/
def multaMayoresDeCuarentaValida (diaria : Centavos) : Bool :=
  multaDiariaValida (usd 10) (usd 20) diaria

example : cumpleMayoresDeCuarenta 24 0 = true := by decide
example : cumpleMayoresDeCuarenta 25 0 = false := by decide
example : cumpleMayoresDeCuarenta 25 1 = true := by decide
example : cumpleMayoresDeCuarenta 26 1 = false := by decide
example : cumpleMayoresDeCuarenta 100 4 = true := by decide
example : multaMayoresDeCuarentaValida (usd 10) = true := by decide
example : multaMayoresDeCuarentaValida (usd 9) = false := by decide
example : multaAcumulada (usd 10) 30 = usd 300 := by decide

/-! ## Art. 43: servicio militar obligatorio -/

/-- Porcentaje del sueldo que se paga en cada mes de ausencia por servicio
militar. -/
def porcentajeServicioMilitar (mes : Nat) : Nat :=
  match mes with
  | 1 => 100
  | 2 => 50
  | 3 => 25
  | _ => 0

/-- Art. 43, numeral 3: "A pagarle el sueldo o salario, en la siguiente
proporción:" y luego: "Durante el primer mes de ausencia al trabajo, el ciento
por ciento." "Durante el segundo mes de ausencia al trabajo, el cincuenta por
ciento." "Durante el tercer mes de ausencia al trabajo, el veinticinco por
ciento." -/
def pagoPorServicioMilitar (sueldo : Centavos) (mes : Nat) : Centavos :=
  porcentaje (porcentajeServicioMilitar mes) sueldo

/-- Lo que se paga nunca sube mes tras mes. -/
theorem servicio_militar_decrece (sueldo : Centavos) :
    pagoPorServicioMilitar sueldo 3 ≤ pagoPorServicioMilitar sueldo 2 ∧
      pagoPorServicioMilitar sueldo 2 ≤ pagoPorServicioMilitar sueldo 1 := by
  simp only [pagoPorServicioMilitar, porcentajeServicioMilitar, porcentaje]
  constructor <;> exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (by decide))

/-- Art. 43, numeral 2: "A recibir al trabajador en el mismo cargo u
ocupación que tenía al momento de ser llamado al servicio, siempre que se
presentare dentro de los treinta días siguientes al de su licenciamiento". -/
def debeRecibirloEnSuCargo (diasTrasElLicenciamiento : Nat) : Bool :=
  diasTrasElLicenciamiento ≤ 30

example : pagoPorServicioMilitar (usd 1000) 1 = usd 1000 := by decide
example : pagoPorServicioMilitar (usd 1000) 2 = usd 500 := by decide
example : pagoPorServicioMilitar (usd 1000) 3 = usd 250 := by decide
example : pagoPorServicioMilitar (usd 1000) 4 = 0 := by decide
example : debeRecibirloEnSuCargo 30 = true := by decide
example : debeRecibirloEnSuCargo 31 = false := by decide

end LeyesEcuador.CodigoTrabajo
