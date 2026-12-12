import LeyesEcuador.Basico
import LeyesEcuador.CodigoTrabajo.ClasesContrato

/-!
# Artesanos y empleados privados (Código del Trabajo, Arts. 301, 302, 304, 308, 309, 310, 314 y 315)

Autor: Daniel Sánchez

Cierra el capítulo del trabajo de artesanos (nulidad, obligaciones de los
artesanos calificados y su exención) y recorre los capítulos de los empleados
privados (mandatario o empleado, contrato escrito, visto bueno) y de los
agentes de comercio y corredores de seguros (contrato escrito y prorrata de
las obligaciones).

Quedan sin regla que se pueda calcular:

* Art. 303: el IESS atiende las indemnizaciones de los operarios con los fondos
  de la Ley de Defensa del Artesano.
* El artículo innumerado posterior al 304 (trabajador minero): declaración de
  protección social y deber de inspección.
* Arts. 305, 306, 307 y 313: definiciones y alcance del capítulo.
* Arts. 311 y 312: derogados en 2015.

Defectos del texto vigente:

* Art. 301: dice que tampoco se aplica lo prescrito en el Capítulo del
  Procedimiento sobre el juramento deferido. El juramento deferido lo trataba
  el Art. 593, que está derogado. La remisión quedó sin destino.
* Art. 304: concede "la exención a la que se refiere el inciso primero del
  artículo 302", pero esa exención ya es de todo artesano calificado por la
  Junta Nacional de Defensa del Artesano. El artículo solo agrega algo si la
  organización clasista exime a quien no está calificado (I-160).

Las lecturas que el texto no fija son I-160, I-161 y I-185 en
`docs/interpretaciones.md`.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 301: alegación de nulidad -/

/-- Art. 301: "Para los contratos a los que se refiere el artículo 294 de este
Código no rigen las prescripciones del artículo 40 de este Código." Y: "En
estos casos, la nulidad podrá ser alegada según las reglas generales, por
cualquiera de las partes." Si el contrato es el del artesano que se obliga a
una obra cierta, cualquiera de las partes puede alegar la nulidad; si no, rige
el Art. 40 y solo el trabajador. -/
def nulidadPuedeAlegarla (contratoDeArtesanoArt294 esElTrabajador : Bool) : Bool :=
  contratoDeArtesanoArt294 || puedeAlegarNulidad esElTrabajador

/-- En el contrato de artesano, el empleador también puede alegar la nulidad. -/
theorem artesano_empleador_alega : nulidadPuedeAlegarla true false = true := rfl

/-- Fuera del Art. 294 rige el Art. 40: el empleador no puede alegarla. -/
theorem fuera_del_artesano_rige_el_art_40 (e : Bool) :
    nulidadPuedeAlegarla false e = puedeAlegarNulidad e := rfl

/-- Nunca se le quita al trabajador la posibilidad de alegar la nulidad. -/
theorem trabajador_siempre_alega (c : Bool) : nulidadPuedeAlegarla c true = true := by
  simp [nulidadPuedeAlegarla, puedeAlegarNulidad]

/-! ## Arts. 302 y 304: obligaciones de los artesanos calificados -/

/-- Las obligaciones que el Art. 302 nombra, más `otra` para cualquier otra
obligación del empleador en el Código. -/
inductive ObligacionDelArtesano where
  /-- "sueldos, salarios básicos y remuneraciones básicas mínimas unificadas" -/
  | remuneracionMinima
  /-- "indemnizaciones legales por despido intempestivo" -/
  | indemnizacionPorDespido
  /-- "Los operarios gozarán también de vacaciones" -/
  | vacaciones
  /-- "rige para ellos la jornada máxima de trabajo" -/
  | jornadaMaxima
  /-- Cualquier otra obligación impuesta a los empleadores. -/
  | otra
  deriving DecidableEq, Repr

/-- Art. 302: "Los artesanos calificados por la Junta Nacional de Defensa del
Artesano no están sujetos a las obligaciones impuestas a los empleadores por
este Código." Art. 304: "Los artesanos que pertenezcan a organizaciones
clasistas o interprofesionales con personería jurídica gozarán de la exención
a la que se refiere el inciso primero del artículo 302." Está exento quien es
calificado o quien pertenece a una de esas organizaciones (I-160). -/
def artesanoExento (calificado organizadoConPersoneria : Bool) : Bool :=
  calificado || organizadoConPersoneria

/-- Art. 302: "Sin embargo, los artesanos jefes de taller están sometidos, con
respecto a sus operarios, a las disposiciones sobre sueldos, salarios básicos y
remuneraciones básicas mínimas unificadas e indemnizaciones legales por despido
intempestivo." Y: "Los operarios gozarán también de vacaciones y rige para
ellos la jornada máxima de trabajo, de conformidad con lo dispuesto en este
Código." Si no está exento, rigen todas las obligaciones; si lo está, solo las
cuatro nombradas y solo si es jefe de taller. -/
def artesanoSujetoA (exento jefeDeTaller : Bool) (o : ObligacionDelArtesano) : Bool :=
  !exento || (jefeDeTaller && decide (o ≠ .otra))

/-- Quien no está exento responde por todas las obligaciones. -/
theorem no_exento_sujeto_a_todo (j : Bool) (o : ObligacionDelArtesano) :
    artesanoSujetoA false j o = true := by
  simp [artesanoSujetoA]

/-- El artesano calificado no está sujeto a ninguna otra obligación. -/
theorem exento_sin_otras_obligaciones (j : Bool) :
    artesanoSujetoA true j .otra = false := by
  simp [artesanoSujetoA]

/-- El jefe de taller calificado sí paga la remuneración mínima a sus
operarios. -/
theorem jefe_de_taller_paga_minimo :
    artesanoSujetoA (artesanoExento true false) true .remuneracionMinima = true := by
  decide

/-- Quien es calificado y no tiene operarios no debe nada. -/
theorem sin_operarios_no_debe_nada (o : ObligacionDelArtesano) :
    artesanoSujetoA (artesanoExento true false) false o = false := by
  cases o <;> decide

/-! ## Art. 308: mandatario o empleado -/

/-- El poder que tiene quien actúa por la empresa. -/
inductive PoderDelRepresentante where
  /-- "poder general para representar y obligar a la empresa" -/
  | general
  /-- "el mandato se refiere únicamente al régimen interno de la empresa" -/
  | soloRegimenInterno
  /-- Sin mandato. El Art. 308 no lo trata (I-161). -/
  | ninguno
  deriving DecidableEq, Repr

/-- Art. 308: "Cuando una persona tenga poder general para representar y obligar
a la empresa, será mandatario y no empleado, y sus relaciones con el mandante
se reglarán por el derecho común." Y: "Más si el mandato se refiere únicamente
al régimen interno de la empresa, el mandatario será considerado como
empleado." -/
def esMandatarioYNoEmpleado : PoderDelRepresentante → Bool
  | .general => true
  | .soloRegimenInterno => false
  | .ninguno => false

/-- Con poder general no hay relación laboral por este artículo. -/
theorem poder_general_no_es_empleado :
    esMandatarioYNoEmpleado .general = true := rfl

/-- El mandato limitado al régimen interno sí es de empleado. -/
theorem mandato_interno_es_empleado :
    esMandatarioYNoEmpleado .soloRegimenInterno = false := rfl

/-! ## Arts. 309 y 314: contrato escrito -/

/-- Quienes el Código llama empleados privados o agentes. -/
inductive ClaseDeEmpleado where
  | empleadoPrivado
  | agenteViajero
  | corredorDeSeguros
  | agenteResidente
  deriving DecidableEq, Repr

/-- Art. 309: "Los contratos de trabajo entre empleadores y empleados privados
se consignarán necesariamente por escrito." Art. 314: "se celebrarán,
necesariamente, por escrito." Para todas las clases el contrato debe ser
escrito. -/
def contratoDebeSerEscrito (_c : ClaseDeEmpleado) : Bool := true

theorem todas_las_clases_por_escrito (c : ClaseDeEmpleado) :
    contratoDebeSerEscrito c = true := rfl

/-- Consecuencia del Art. 40: si el contrato debía ser escrito y no lo fue, el
empleador no puede exigir lo que el trabajador se obligó a hacer. -/
theorem sin_escrito_empleador_no_exige (c : ClaseDeEmpleado) :
    empleadorPuedeExigir (contratoDebeSerEscrito c) false = false := by
  simp [empleadorPuedeExigir, contratoDebeSerEscrito]

/-! ## Art. 310: causas especiales de visto bueno -/

/-- Art. 310: "Estos contratos terminan por las causas generales, sin perjuicio
de que el empleador pueda también dar por concluido el contrato, previo visto
bueno, por las causas siguientes". Numeral 1: "Cuando el empleado revele
secretos o haga divulgaciones que ocasionen perjuicios al empleador". Numeral
2: "Cuando el empleado haya inducido al empleador a celebrar el contrato
mediante certificados falsos." -/
def causaEspecialDeEmpleado (revelaSecretosConPerjuicio indujoConCertificadosFalsos : Bool) :
    Bool :=
  revelaSecretosConPerjuicio || indujoConCertificadosFalsos

/-- Las causas especiales se suman a las generales. -/
def puedeSolicitarVistoBuenoElEmpleador (causaGeneral causaEspecial : Bool) : Bool :=
  causaGeneral || causaEspecial

theorem causa_general_basta (e : Bool) : puedeSolicitarVistoBuenoElEmpleador true e = true := by
  simp [puedeSolicitarVistoBuenoElEmpleador]

theorem certificado_falso_basta :
    puedeSolicitarVistoBuenoElEmpleador false (causaEspecialDeEmpleado false true) = true := by
  decide

/-! ## Art. 315: prorrata entre varios empleadores -/

/-- Art. 315: "las obligaciones laborales de éstas se regularán a prorrata del
valor de las comisiones pagadas por cada una de ellas." Reparte la obligación
total en proporción a las comisiones de cada persona o empresa, con el redondeo
hacia abajo de I-01 (I-185). -/
def obligacionPorComitente (obligacionTotal : Centavos) (comisiones : List Centavos) :
    List Centavos :=
  repartir obligacionTotal comisiones

/-- Entre todos los comitentes no se reparte más que la obligación total. -/
theorem prorrata_no_excede (total : Centavos) (comisiones : List Centavos) :
    (obligacionPorComitente total comisiones).sum ≤ total :=
  repartir_sum_le total comisiones

/-- Con comisiones de US$ 100 y US$ 200, la obligación de US$ 300 se reparte en
US$ 100 y US$ 200. -/
example : obligacionPorComitente (usd 300) [usd 100, usd 200] = [usd 100, usd 200] := by
  decide

end LeyesEcuador.CodigoTrabajo
