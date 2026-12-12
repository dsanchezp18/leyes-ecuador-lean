import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Garantias

/-!
# Educación (Constitución, Arts. 28, 345, 348, 352 a 356)

Autor: Daniel Sánchez

Qué niveles son obligatorios y hasta cuál es gratuita la educación pública; qué instituciones
pueden recibir fondos públicos; cómo se crean universidades e institutos; y la inviolabilidad
de los recintos universitarios.
-/

namespace LeyesEcuador.Constitucion

/-- Niveles de educación superior. El tercer nivel son las carreras de grado (I-46). -/
inductive NivelEducativo where
  | tercero
  | cuarto
  deriving Repr, DecidableEq

/-- Art. 356: "La educación superior pública será gratuita hasta el tercer nivel." -/
def gratuitaEnPublica : NivelEducativo → Bool
  | .tercero => true
  | .cuarto => false

theorem cuarto_nivel_no_es_gratuito : gratuitaEnPublica .cuarto = false := rfl

example : gratuitaEnPublica .tercero = true := by decide

/-! ## Art. 28: obligatoriedad y gratuidad -/

/-- Todos los niveles, de la educación inicial al cuarto nivel. -/
inductive Nivel where
  | inicial
  | basico
  | bachillerato
  | superiorTercerNivel
  | superiorCuartoNivel
  deriving Repr, DecidableEq

/-- Art. 28: se garantizará "la obligatoriedad en el nivel inicial, básico y bachillerato o su
equivalente". -/
def obligatorio : Nivel → Bool
  | .inicial | .basico | .bachillerato => true
  | _ => false

/-- Art. 28: "La educación pública será universal y laica en todos sus niveles, y gratuita hasta
el tercer nivel de educación superior inclusive." -/
def gratuitaHastaTercerNivel : Nivel → Bool
  | .superiorCuartoNivel => false
  | _ => true

/-- Lo obligatorio es gratuito en la educación pública. -/
theorem obligatorio_es_gratuito (n : Nivel) (h : obligatorio n = true) :
    gratuitaHastaTercerNivel n = true := by
  cases n <;> simp_all [obligatorio, gratuitaHastaTercerNivel]

/-- Los Arts. 28 y 356 dicen lo mismo sobre la educación superior. -/
theorem arts_28_y_356_coinciden :
    gratuitaHastaTercerNivel .superiorTercerNivel = gratuitaEnPublica .tercero
      ∧ gratuitaHastaTercerNivel .superiorCuartoNivel = gratuitaEnPublica .cuarto := ⟨rfl, rfl⟩

/-! ## Arts. 345 y 348: servicios y financiamiento -/

/-- Art. 345: "En los establecimientos educativos se proporcionarán sin costo servicios de
carácter social y de apoyo psicológico". -/
def costoDeApoyoPsicologico (_precio : Nat) : Nat := 0

/-- Art. 348: el Estado "podrá apoyar financieramente a la educación fiscomisional, artesanal y
comunitaria, siempre que cumplan con los principios de gratuidad, obligatoriedad e igualdad de
oportunidades, rindan cuentas de sus resultados educativos y del manejo de los recursos
públicos, y estén debidamente calificadas". -/
def puedeRecibirApoyoEducativo (cumplePrincipios rindeCuentas calificada : Bool) : Bool :=
  cumplePrincipios && rindeCuentas && calificada

theorem sin_rendicion_de_cuentas_sin_apoyo (principios calificada : Bool) :
    puedeRecibirApoyoEducativo principios false calificada = false := by
  simp [puedeRecibirApoyoEducativo]

/-- Art. 348: "Las instituciones educativas que reciban financiamiento público no tendrán fines
de lucro." Art. 352: las instituciones de educación superior, "sean públicas o particulares, no
tendrán fines de lucro". -/
def lucroPermitido (educacionSuperior recibeFinanciamientoPublico : Bool) : Bool :=
  !educacionSuperior && !recibeFinanciamientoPublico

/-- Una universidad particular sin fondos públicos tampoco puede lucrar. -/
theorem universidad_particular_sin_lucro : lucroPermitido true false = false := rfl

/-- Solo un plantel que no es de educación superior y no recibe fondos públicos puede tener
fines de lucro. -/
example : lucroPermitido false false = true := by decide

/-- Art. 348: "La falta de transferencia de recursos en las condiciones señaladas será
sancionada con la destitución de la autoridad y de las servidoras y servidores públicos remisos
de su obligación." -/
def destituirPorFaltaDeTransferencia (transferenciaOportuna : Bool) : Bool := !transferenciaOportuna

/-! ## Arts. 353 y 354: organismos y creación de instituciones -/

/-- Art. 353, numeral 2: el organismo de acreditación "no podrá conformarse por representantes
de las instituciones objeto de regulación". -/
def acreditadorBienIntegrado (incluyeRepresentantesDeReguladas : Bool) : Bool :=
  !incluyeRepresentantesDeReguladas

theorem acreditador_con_regulados_invalido : acreditadorBienIntegrado true = false := rfl

/-- Clases de instituciones de educación superior, a efectos de su creación. -/
inductive TipoIES where
  | universidadOPolitecnica
  | institutoOConservatorio
  deriving Repr, DecidableEq

/-- Cómo se crea la institución. -/
inductive ActoDeCreacion where
  | ley
  | resolucionDelOrganismoDePlanificacion
  deriving Repr, DecidableEq

/-- Art. 354: las universidades y escuelas politécnicas "se crearán por ley, previo informe
favorable vinculante del organismo encargado de la planificación, regulación y coordinación del
sistema"; los institutos y conservatorios "se crearán por resolución del organismo encargado de
la planificación, regulación y coordinación del sistema, previo informe favorable de la
institución de aseguramiento de la calidad del sistema y del organismo nacional de
planificación". En los dos casos hacen falta los informes de calidad y de planificación
nacional: el de las universidades "tendrá como base" esos dos. -/
def creacionValida (tipo : TipoIES) (acto : ActoDeCreacion)
    (informeDelOrganismoDelSistema informeDeCalidad informeDePlanificacionNacional : Bool) : Bool :=
  match tipo, acto with
  | .universidadOPolitecnica, .ley =>
      informeDelOrganismoDelSistema && informeDeCalidad && informeDePlanificacionNacional
  | .institutoOConservatorio, .resolucionDelOrganismoDePlanificacion =>
      informeDeCalidad && informeDePlanificacionNacional
  | _, _ => false

/-- Una universidad no se crea por resolución, aunque tenga todos los informes. -/
theorem universidad_solo_por_ley (a b c : Bool) :
    creacionValida .universidadOPolitecnica .resolucionDelOrganismoDePlanificacion a b c
      = false := rfl

/-- Una ley no basta sin el informe vinculante del organismo del sistema. -/
theorem ley_sin_informe_vinculante (calidad planificacion : Bool) :
    creacionValida .universidadOPolitecnica .ley false calidad planificacion = false := by
  simp [creacionValida]

/-! ## Art. 355: autonomía universitaria -/

/-- Art. 355: los recintos universitarios "son inviolables, no podrán ser allanados sino en los
casos y términos en que pueda serlo el domicilio de una persona". La regla es la del Art. 66,
numeral 22. -/
def allanamientoUniversitarioPermitido (autorizacion ordenJudicial delitoFlagrante : Bool) :
    Bool :=
  ingresoAlDomicilioPermitido autorizacion ordenJudicial delitoFlagrante

theorem recinto_como_domicilio :
    allanamientoUniversitarioPermitido false false false = false
      ∧ (∀ o f, allanamientoUniversitarioPermitido false o f = true → o = true ∨ f = true)
      ∧ allanamientoUniversitarioPermitido true false false = true := by
  refine ⟨rfl, ?_, rfl⟩
  intro o f h
  cases o <;> cases f <;> simp_all [allanamientoUniversitarioPermitido, ingresoAlDomicilioPermitido]

/-- Art. 355: "La Función Ejecutiva no podrá privar de sus rentas o asignaciones
presupuestarias, o retardar las transferencias a ninguna institución del sistema, ni
clausurarlas o reorganizarlas de forma total o parcial." -/
inductive AccionSobreUniversidad where
  | privarDeRentas
  | retardarTransferencias
  | clausurar
  | reorganizarTotalmente
  | reorganizarParcialmente
  deriving Repr, DecidableEq

def ejecutivoPuedeIntervenirUniversidad (_accion : AccionSobreUniversidad) : Bool := false

/-- Ninguna de las acciones que enumera el Art. 355 está permitida a la Función Ejecutiva. -/
theorem ejecutivo_no_clausura (a : AccionSobreUniversidad) :
    ejecutivoPuedeIntervenirUniversidad a = false := rfl

end LeyesEcuador.Constitucion
