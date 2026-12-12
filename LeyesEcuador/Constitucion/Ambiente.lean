import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Agua, ambiente y recursos naturales (Constitución, Arts. 318, 396 a 398, 401, 405, 407, 408 y 411)

Autor: Daniel Sánchez

El orden de prelación del agua y quién puede prestar sus servicios; el principio de
precaución, la responsabilidad objetiva y la carga de la prueba en daños ambientales; la
consulta ambiental; los transgénicos; las áreas protegidas, la actividad extractiva y la
minería metálica; y la participación del Estado en los recursos no renovables.

El segundo inciso del Art. 407 (minería metálica) se agregó por el referéndum del 4 de
febrero de 2018: el texto está en el Anexo 5 de la convocatoria (Registro Oficial, Segundo
Suplemento 135, 7 de diciembre de 2017) y el resultado en el Registro Oficial, Primer
Suplemento 180, 14 de febrero de 2018.
-/

namespace LeyesEcuador.Constitucion

/-! ## Arts. 318 y 411: agua -/

/-- Los destinos del agua que ordena el Art. 318. -/
inductive UsoDelAgua where
  | consumoHumano
  | riego
  | caudalEcologico
  | productivo
  deriving Repr, DecidableEq

/-- Art. 318: la autoridad única del agua planifica los recursos hídricos "que se destinarán
a consumo humano, riego que garantice la soberanía alimentaria, caudal ecológico y
actividades productivas, en este orden de prelación". Un número menor va primero. -/
def prelacion : UsoDelAgua → Nat
  | .consumoHumano => 1
  | .riego => 2
  | .caudalEcologico => 3
  | .productivo => 4

/-- `prevaleceSobre a b`: si el agua no alcanza para los dos usos, se atiende primero `a`. -/
def prevaleceSobre (a b : UsoDelAgua) : Bool := prelacion a < prelacion b

/-- El consumo humano prevalece sobre cualquier otro uso. -/
theorem consumo_humano_primero (b : UsoDelAgua) (h : b ≠ .consumoHumano) :
    prevaleceSobre .consumoHumano b = true := by
  cases b <;> simp_all [prevaleceSobre, prelacion]

/-- Art. 411 pone la sustentabilidad de los ecosistemas como prioritaria; frente a los usos productivos
el caudal ecológico prevalece. El Art. 411 no dice dónde queda frente al riego (I-51). -/
theorem caudal_prevalece_sobre_productivo : prevaleceSobre .caudalEcologico .productivo = true := rfl

/-- Las actividades productivas no prevalecen sobre ningún otro uso. -/
theorem productivo_ultimo (b : UsoDelAgua) : prevaleceSobre .productivo b = false := by
  cases b <;> rfl

/-- La prelación es un orden: si `a` va antes que `b` y `b` antes que `c`, `a` va antes que `c`. -/
theorem prevalece_transitiva (a b c : UsoDelAgua)
    (h1 : prevaleceSobre a b = true) (h2 : prevaleceSobre b c = true) :
    prevaleceSobre a c = true := by
  simp only [prevaleceSobre, decide_eq_true_eq] at *
  omega

/-- Art. 411: "La sustentabilidad de los ecosistemas y el consumo humano serán prioritarios
en el uso y aprovechamiento del agua". El modelo sigue el orden del Art. 318, donde el
caudal ecológico va después del riego (I-51). Los dos artículos coinciden en que el
consumo humano va primero. -/
theorem consumo_humano_prioritario_en_ambos :
    prelacion .consumoHumano = 1 ∧ prevaleceSobre .consumoHumano .caudalEcologico = true :=
  ⟨rfl, rfl⟩

/-- Quién presta un servicio de agua. -/
inductive PrestadorDeAgua where
  | estatal
  | comunitario
  | privado
  deriving Repr, DecidableEq

/-- Art. 318: "El servicio público de saneamiento, el abastecimiento de agua potable y el
riego serán prestados únicamente por personas jurídicas estatales o comunitarias". -/
def puedePrestarServicioDeAgua : PrestadorDeAgua → Bool
  | .privado => false
  | _ => true

theorem privado_no_presta_agua : puedePrestarServicioDeAgua .privado = false := rfl

/-- Art. 318: "Se requerirá autorización del Estado para el aprovechamiento del agua con
fines productivos por parte de los sectores público, privado y de la economía popular y
solidaria". Ningún sector queda exento. -/
def requiereAutorizacion (uso : UsoDelAgua) : Bool := uso == .productivo

theorem uso_productivo_requiere_autorizacion : requiereAutorizacion .productivo = true := rfl

/-! ## Art. 396: precaución y responsabilidad objetiva -/

/-- Art. 396: el Estado evita los impactos negativos "cuando exista certidumbre de daño",
y "En caso de duda sobre el impacto ambiental de alguna acción u omisión, aunque no exista
evidencia científica del daño, el Estado adoptará medidas protectoras eficaces y
oportunas". -/
def debeAdoptarMedidas (certidumbreDeDanio dudaSobreElImpacto : Bool) : Bool :=
  certidumbreDeDanio || dudaSobreElImpacto

/-- Principio de precaución: la duda basta, sin evidencia científica del daño. -/
theorem la_duda_basta (certidumbre : Bool) : debeAdoptarMedidas certidumbre true = true := by
  cases certidumbre <;> rfl

/-- Art. 396: "La responsabilidad por daños ambientales es objetiva". Responde quien causó el
daño, haya o no culpa. -/
def respondePorDanio (causoElDanio _huboCulpa : Bool) : Bool := causoElDanio

theorem responde_sin_culpa (culpa : Bool) : respondePorDanio true culpa = true := rfl

/-- Art. 396: todo daño "implicará también la obligación de restaurar integralmente los
ecosistemas e indemnizar a las personas y comunidades afectadas". Las dos obligaciones van
juntas: pagar la indemnización no exime de restaurar. -/
def reparacionCompleta (restauraLosEcosistemas indemnizaALosAfectados : Bool) : Bool :=
  restauraLosEcosistemas && indemnizaALosAfectados

theorem indemnizar_no_basta (indemniza : Bool) : reparacionCompleta false indemniza = false := rfl

/-- Restaurar sin indemnizar tampoco basta. -/
theorem restaurar_no_basta (restaura : Bool) : reparacionCompleta restaura false = false := by
  cases restaura <;> rfl

/-- Art. 396: "Las acciones legales para perseguir y sancionar por daños ambientales serán
imprescriptibles". La acción sigue viva sin importar los años transcurridos. -/
def accionAmbientalVigente (_aniosDesdeElDanio : Nat) : Bool := true

theorem accion_ambiental_imprescriptible (anios : Nat) : accionAmbientalVigente anios = true := rfl

/-! ## Art. 397: acceso a la justicia ambiental -/

/-- Art. 397, numeral 1: cualquier persona puede "ejercer las acciones legales y acudir a los
órganos judiciales y administrativos, sin perjuicio de su interés directo". -/
def legitimadoParaDemandar (_tieneInteresDirecto : Bool) : Bool := true

theorem sin_interes_directo_puede_demandar (interes : Bool) : legitimadoParaDemandar interes = true :=
  rfl

/-- Las partes de un juicio ambiental. -/
inductive ParteAmbiental where
  | demandante
  | gestorODemandado
  deriving Repr, DecidableEq

/-- Art. 397, numeral 1: "La carga de la prueba sobre la inexistencia de daño potencial o real
recaerá sobre el gestor de la actividad o el demandado". -/
def cargaDeLaPrueba : ParteAmbiental := .gestorODemandado

/-- Si el gestor no prueba que no hay daño, pierde la carga de la prueba; el modelo no concluye
que el daño esté probado. -/
def pierdeCargaDeLaPrueba (gestorProboLaInexistencia : Bool) : Bool := !gestorProboLaInexistencia

theorem sin_prueba_del_gestor_pierde_la_carga : pierdeCargaDeLaPrueba false = true := rfl

/-- Si el gestor prueba la inexistencia de daño, no pierde la carga. -/
theorem con_prueba_del_gestor_no_pierde_la_carga : pierdeCargaDeLaPrueba true = false := rfl

/-! ## Art. 398: consulta ambiental -/

/-- Quién decide si se ejecuta un proyecto consultado. -/
inductive DecideElProyecto where
  | autoridadOrdinaria
  | instanciaAdministrativaSuperior
  deriving Repr, DecidableEq

/-- Art. 398: "Si del referido proceso de consulta resulta una oposición mayoritaria de la
comunidad respectiva, la decisión de ejecutar o no el proyecto será adoptada por resolución
debidamente motivada de la instancia administrativa superior correspondiente". La mayoría
se cuenta sobre quienes participan en la consulta (I-52). -/
def quienDecide (votosEnContra participantes : Nat) : DecideElProyecto :=
  if mayoriaAbsoluta votosEnContra participantes then .instanciaAdministrativaSuperior
  else .autoridadOrdinaria

example : quienDecide 51 100 = .instanciaAdministrativaSuperior := by decide
example : quienDecide 50 100 = .autoridadOrdinaria := by decide

/-! ## Art. 401: transgénicos -/

/-- Art. 401: "Se declara al Ecuador libre de cultivos y semillas transgénicas.
Excepcionalmente, y sólo en caso de interés nacional debidamente fundamentado por la
Presidencia de la República y aprobado por la Asamblea Nacional, se podrán introducir
semillas y cultivos genéticamente modificados". -/
def puedeIntroducirTransgenicos (fundamentadoPorLaPresidencia aprobadoPorLaAsamblea : Bool) :
    Bool :=
  fundamentadoPorLaPresidencia && aprobadoPorLaAsamblea

/-- Ninguna de las dos instituciones basta por sí sola. -/
theorem una_sola_no_basta (p a : Bool) (h : p = false ∨ a = false) :
    puedeIntroducirTransgenicos p a = false := by
  cases p <;> cases a <;> simp_all [puedeIntroducirTransgenicos]

/-- Art. 401: "Se prohíbe la aplicación de biotecnologías riesgosas o experimentales". -/
def biotecnologiaPermitida (riesgosaOExperimental : Bool) : Bool := !riesgosaOExperimental

theorem biotecnologia_riesgosa_prohibida : biotecnologiaPermitida true = false := rfl

/-! ## Arts. 405 y 407: áreas protegidas, extracción y minería -/

/-- Art. 405: "Las personas naturales o jurídicas extranjeras no podrán adquirir a ningún
título tierras o concesiones en las áreas de seguridad nacional ni en áreas protegidas". -/
def puedeAdquirirEnAreaProtegida (extranjera : Bool) : Bool := !extranjera

theorem extranjera_no_adquiere : puedeAdquirirEnAreaProtegida true = false := rfl

/-- Dónde se pretende extraer. -/
inductive Zona where
  | areaProtegida
  | zonaIntangible
  | centroUrbano
  | otra
  deriving Repr, DecidableEq

/-- Art. 407: "Se prohíbe la actividad extractiva de recursos no renovables en las áreas
protegidas y en zonas declaradas como intangibles, incluida la explotación forestal.
Excepcionalmente dichos recursos se podrán explotar a petición fundamentada de la
Presidencia de la República y previa declaratoria de interés nacional por parte de la
Asamblea Nacional". La consulta popular es facultativa y no se modela. -/
def extraccionPermitida (z : Zona) (peticionPresidencial declaratoriaDeLaAsamblea : Bool) :
    Bool :=
  match z with
  | .areaProtegida | .zonaIntangible => peticionPresidencial && declaratoriaDeLaAsamblea
  | _ => true

/-- Art. 407, segundo inciso: "Se prohíbe todo tipo de minería metálica en cualquiera de sus
fases en áreas protegidas, centros urbanos y zonas intangibles". Aquí no hay excepción. -/
def mineriaMetalicaPermitida (z : Zona) (peticionPresidencial declaratoriaDeLaAsamblea : Bool) :
    Bool :=
  match z with
  | .otra => extraccionPermitida z peticionPresidencial declaratoriaDeLaAsamblea
  | _ => false

/-- Desde 2018, ni la petición presidencial ni la declaratoria de la Asamblea permiten la
minería metálica en un área protegida, aunque sí permitan otra extracción. -/
theorem excepcion_no_alcanza_a_la_mineria_metalica :
    extraccionPermitida .areaProtegida true true = true
      ∧ mineriaMetalicaPermitida .areaProtegida true true = false := ⟨rfl, rfl⟩

/-- La minería metálica nunca está permitida donde la extracción en general no lo está. -/
theorem mineria_metalica_mas_restringida (z : Zona) (p d : Bool)
    (h : mineriaMetalicaPermitida z p d = true) : extraccionPermitida z p d = true := by
  cases z <;> simp_all [mineriaMetalicaPermitida]

/-! ## Art. 408: participación del Estado en los recursos no renovables -/

/-- Art. 408: "El Estado participará en los beneficios del aprovechamiento de estos
recursos, en un monto que no será inferior a los de la empresa que los explota". Montos en
centavos. -/
def repartoValido (beneficioDelEstado beneficioDeLaEmpresa : Nat) : Bool :=
  beneficioDeLaEmpresa ≤ beneficioDelEstado

/-- Un reparto válido deja al Estado con al menos la mitad del beneficio total. -/
theorem estado_recibe_al_menos_la_mitad (e c : Nat) (h : repartoValido e c = true) :
    e + c ≤ 2 * e := by
  simp only [repartoValido, decide_eq_true_eq] at h
  omega

example : repartoValido 50 50 = true := by decide
example : repartoValido 49 51 = false := by decide

end LeyesEcuador.Constitucion
