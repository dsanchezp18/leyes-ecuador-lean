import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Trabajo

/-!
# Seguridad social (Constitución, Arts. 369 a 374)

Autor: Daniel Sánchez

Qué contingencias cubre el seguro universal obligatorio, a quién cubre, quién lo
financia, cuándo se puede embargar una prestación en dinero, quién dispone de los
fondos, y el seguro social campesino.

Las enmiendas de 2015 a los Arts. 370 y 372 fueron declaradas inconstitucionales por la
forma en 2019 (Registro Oficial Suplemento 79, 30 de abril de 2019). Rige el texto de
2008, que es el que se cita aquí.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 369: contingencias y población cubierta -/

/-- Art. 369: las contingencias que nombra el texto, más las que defina la ley. -/
inductive Contingencia where
  | enfermedad
  | maternidad
  | paternidad
  | riesgosDeTrabajo
  | cesantia
  | desempleo
  | vejez
  | invalidez
  | discapacidad
  | muerte
  | otra
  deriving Repr, DecidableEq

/-- Art. 369: "El seguro universal obligatorio cubrirá las contingencias de enfermedad,
maternidad, paternidad, riesgos de trabajo, cesantía, desempleo, vejez, invalidez,
discapacidad, muerte y aquellas que defina la ley". Una contingencia que no está en la
lista se cubre solo si la ley la define. -/
def seguroUniversalCubre (c : Contingencia) (definidaPorLey : Bool) : Bool :=
  match c with
  | .otra => definidaPorLey
  | _ => true

/-- Las contingencias de la lista no dependen de la ley: la ley puede añadir, no quitar. -/
theorem lista_cubierta_sin_ley (c : Contingencia) (h : c ≠ .otra) :
    seguroUniversalCubre c false = true := by
  cases c <;> simp_all [seguroUniversalCubre]

theorem otra_sin_ley_no_cubierta : seguroUniversalCubre .otra false = false := rfl

/-- Art. 369: "Las prestaciones de salud de las contingencias de enfermedad y maternidad
se brindarán a través de la red pública integral de salud". -/
def saludPorRedPublica : Contingencia → Bool
  | .enfermedad => true
  | .maternidad => true
  | _ => false

/-- La situación laboral de una persona, a efectos de quién aporta. -/
inductive SituacionLaboral where
  | dependiente
  | independiente
  | domiciliadoEnElExterior
  | trabajoDomesticoNoRemunerado
  | sinTrabajo
  deriving Repr, DecidableEq

/-- Art. 369: "El seguro universal obligatorio se extenderá a toda la población urbana y
rural, con independencia de su situación laboral". El Art. 374 trata aparte a quien
vive en el exterior: su afiliación es voluntaria. -/
def afiliacionObligatoria : SituacionLaboral → Bool
  | .domiciliadoEnElExterior => false
  | _ => true

theorem sin_trabajo_tambien_cubierto : afiliacionObligatoria .sinTrabajo = true := rfl

theorem exterior_es_voluntario : afiliacionObligatoria .domiciliadoEnElExterior = false := rfl

/-- Art. 369: "La creación de nuevas prestaciones estará debidamente financiada". -/
def puedeCrearPrestacion (financiada : Bool) : Bool := financiada

theorem prestacion_sin_financiamiento : puedeCrearPrestacion false = false := rfl

/-! ## Arts. 369, 371 y 374: quién financia -/

/-- Quién aporta a la seguridad social. -/
inductive Aportante where
  | asegurado
  | empleador
  | estado
  deriving Repr, DecidableEq

/-- Art. 371: "Las prestaciones de la seguridad social se financiarán con el aporte de
las personas aseguradas en relación de dependencia y de sus empleadoras o empleadores;
con los aportes de las personas independientes aseguradas; con los aportes voluntarios
de las ecuatorianas y ecuatorianos domiciliados en el exterior; y con los aportes y
contribuciones del Estado".

Art. 369: "Las prestaciones para las personas que realizan trabajo doméstico no
remunerado y tareas de cuidado se financiarán con aportes y contribuciones del Estado".

Art. 374: "El financiamiento de estas prestaciones contará con el aporte de las personas
afiliadas voluntarias domiciliadas en el exterior".

El Estado aporta al sistema en todos los casos; la lista dice quién aporta por cada
persona. Para quien no tiene trabajo, el texto no nombra un aportante (I-48). -/
def aportantes : SituacionLaboral → List Aportante
  | .dependiente => [.asegurado, .empleador]
  | .independiente => [.asegurado]
  | .domiciliadoEnElExterior => [.asegurado]
  | .trabajoDomesticoNoRemunerado => [.estado]
  | .sinTrabajo => []

/-- Solo quien trabaja en relación de dependencia tiene un empleador que aporte. -/
theorem empleador_solo_en_dependencia (s : SituacionLaboral) :
    Aportante.empleador ∈ aportantes s ↔ s = .dependiente := by
  cases s <;> simp [aportantes]

/-- Quien hace trabajo doméstico no remunerado no paga su seguro: lo paga el Estado. -/
theorem domestico_no_aporta :
    Aportante.asegurado ∉ aportantes .trabajoDomesticoNoRemunerado := by
  simp [aportantes]

/-- Art. 371: "Los recursos del Estado destinados para el seguro universal obligatorio
constarán cada año en el Presupuesto General del Estado". -/
def presupuestoCumple (incluyeRecursosDelSeguro : Bool) : Bool := incluyeRecursosDelSeguro

theorem presupuesto_sin_seguro_no_cumple : presupuestoCumple false = false := rfl

/-! ## Art. 371: inembargabilidad y exención de impuestos -/

/-- Quién pretende embargar o retener una prestación en dinero. -/
inductive AcreedorDePrestacion where
  | alimentos
  | institucionAseguradora
  | otro
  deriving Repr, DecidableEq

/-- Art. 371: "Las prestaciones en dinero del seguro social no serán susceptibles de
cesión, embargo o retención, salvo los casos de alimentos debidos por ley o de
obligaciones contraídas a favor de la institución aseguradora". -/
def prestacionEmbargable : AcreedorDePrestacion → Bool
  | .alimentos => true
  | .institucionAseguradora => true
  | .otro => false

/-- Lo que se puede retener de una prestación de `monto` centavos cuando el acreedor
reclama `reclamado`. El texto no fija un tope; el modelo no retiene más de lo reclamado
ni más de la prestación (I-60). -/
def montoRetenible (acreedor : AcreedorDePrestacion) (monto reclamado : Nat) : Nat :=
  if prestacionEmbargable acreedor then min monto reclamado else 0

theorem otro_acreedor_no_retiene (monto reclamado : Nat) :
    montoRetenible .otro monto reclamado = 0 := rfl

theorem retencion_no_excede_la_prestacion (a : AcreedorDePrestacion) (monto reclamado : Nat) :
    montoRetenible a monto reclamado ≤ monto := by
  unfold montoRetenible; split <;> omega

/-- Las pensiones alimenticias pueden embargar tanto la remuneración (Art. 328) como la
prestación (Art. 371). La prestación admite además a la institución aseguradora. -/
theorem alimentos_embargan_sueldo_y_prestacion :
    remuneracionEmbargable .pensionAlimenticia = true
      ∧ prestacionEmbargable .alimentos = true := ⟨rfl, rfl⟩

/-- Art. 371: las prestaciones en dinero "estarán exentas del pago de impuestos". -/
def impuestoSobrePrestacion (_monto : Nat) : Nat := 0

/-- La prestación llega completa: no se le descuenta impuesto alguno. -/
theorem prestacion_neta_igual_bruta (monto : Nat) :
    monto - impuestoSobrePrestacion monto = monto := by
  simp [impuestoSobrePrestacion]

/-! ## Arts. 370 y 372: quién presta y quién dispone de los fondos -/

/-- Las instituciones que el texto nombra, más cualquier otra del Estado. -/
inductive Institucion where
  | iess
  | policiaNacional
  | fuerzasArmadas
  | otraDelEstado
  deriving Repr, DecidableEq

/-- Art. 370: "La Policía Nacional y las Fuerzas Armadas podrán contar con un régimen
especial de seguridad social, de acuerdo con la ley". -/
def puedeTenerRegimenEspecial : Institucion → Bool
  | .policiaNacional => true
  | .fuerzasArmadas => true
  | _ => false

theorem otra_institucion_sin_regimen_especial :
    puedeTenerRegimenEspecial .otraDelEstado = false := rfl

/-- Art. 372: "Ninguna institución del Estado podrá intervenir o disponer de sus fondos y
reservas, ni menoscabar su patrimonio". El modelo deja fuera de la prohibición al IESS,
que administra esos fondos según el Art. 370 (I-49). -/
def puedeDisponerDeFondos : Institucion → Bool
  | .iess => true
  | _ => false

theorem fisco_no_dispone_de_fondos : puedeDisponerDeFondos .otraDelEstado = false := rfl

/-- Art. 372: "Los fondos provisionales públicos y sus inversiones se canalizarán a través
de una institución financiera de propiedad del Instituto Ecuatoriano de Seguridad
Social". -/
def canalDeInversionValido (propiedadDelIess : Bool) : Bool := propiedadDelIess

theorem banco_ajeno_no_canaliza : canalDeInversionValido false = false := rfl

/-! ## Art. 373: seguro social campesino -/

/-- Art. 373: el seguro social campesino es un régimen especial "para proteger a la
población rural y a las personas dedicadas a la pesca artesanal". -/
def cubiertoPorCampesino (rural pescaArtesanal : Bool) : Bool := rural || pescaArtesanal

theorem pescador_urbano_cubierto : cubiertoPorCampesino false true = true := rfl

/-- Art. 373: "El seguro ofrecerá prestaciones de salud y protección contra las
contingencias de invalidez, discapacidad, vejez y muerte". Las prestaciones de salud se
cuentan aquí como enfermedad y maternidad, las dos que el Art. 369 atiende por la red
pública (I-50). -/
def campesinoCubre : Contingencia → Bool
  | .enfermedad => true
  | .maternidad => true
  | .invalidez => true
  | .discapacidad => true
  | .vejez => true
  | .muerte => true
  | _ => false

/-- El seguro campesino es un régimen del seguro universal: no cubre nada que el
universal no cubra. -/
theorem campesino_dentro_del_universal (c : Contingencia) (h : campesinoCubre c = true) :
    seguroUniversalCubre c false = true := by
  cases c <;> simp_all [campesinoCubre, seguroUniversalCubre]

theorem campesino_sin_desempleo : campesinoCubre .desempleo = false := rfl

/-- Art. 373: "Los seguros públicos y privados, sin excepción, contribuirán al
financiamiento del seguro social campesino". -/
def contribuyeAlCampesino (seguroPublico seguroPrivado : Bool) : Bool := seguroPublico || seguroPrivado

/-- Contribuyen los seguros públicos y los privados, sin excepción. -/
theorem aseguradora_privada_contribuye :
    contribuyeAlCampesino true false = true ∧ contribuyeAlCampesino false true = true := ⟨rfl, rfl⟩


/-! ## Art. 49: cuidadores de personas con discapacidad -/

/-- Art. 49: "Las personas y las familias que cuiden a personas con discapacidad que requieran
atención permanente serán cubiertas por la Seguridad Social". -/
def cuidadorCubiertoPorSeguridadSocial (cuidaPersonaConDiscapacidad requiereAtencionPermanente : Bool) :
    Bool :=
  cuidaPersonaConDiscapacidad && requiereAtencionPermanente

example : cuidadorCubiertoPorSeguridadSocial true true = true := by decide
example : cuidadorCubiertoPorSeguridadSocial true false = false := by decide

end LeyesEcuador.Constitucion
