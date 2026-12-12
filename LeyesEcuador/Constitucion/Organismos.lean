import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Asamblea

/-!
# Transferencias, Corte Constitucional y Procuraduría (Arts. 236, 237, 271, 429, 432 a 434, 436 y 440)

Autor: Daniel Sánchez

El piso de las transferencias del Estado central a los gobiernos autónomos
descentralizados, la integración, renovación y requisitos de la Corte
Constitucional, la comisión que la designa, y algunas de sus atribuciones.
-/

namespace LeyesEcuador.Constitucion

/-! ## Art. 271: participación de los gobiernos autónomos descentralizados -/

/-- Ingresos del Estado central en un año, en centavos. `endeudamiento` es la
parte de los ingresos no permanentes que viene de deuda pública. -/
structure IngresosEstado where
  permanentes : Centavos
  noPermanentes : Centavos
  endeudamiento : Centavos
  deriving Repr

/-- Art. 271:

> Los gobiernos autónomos descentralizados participarán de al menos el quince
> por ciento de ingresos permanentes y de un monto no inferior al cinco por
> ciento de los no permanentes correspondientes al Estado central, excepto los
> de endeudamiento público.

Las dos partes se comprueban por separado y sin redondeo. -/
def cumpleArt271 (i : IngresosEstado) (aPermanentes aNoPermanentes : Centavos) : Bool :=
  i.permanentes * 15 ≤ aPermanentes * 100
    && (i.noPermanentes - i.endeudamiento) * 5 ≤ aNoPermanentes * 100

/-- Endeudarse más no sube el piso: la deuda entra a los ingresos no
permanentes y sale por la excepción. -/
theorem deuda_no_cuenta (i : IngresosEstado) (k a b : Centavos) :
    cumpleArt271 { i with noPermanentes := i.noPermanentes + k,
                          endeudamiento := i.endeudamiento + k } a b
      = cumpleArt271 i a b := by
  simp [cumpleArt271, Nat.add_sub_add_right]

/-- Con 10 000 millones de ingresos permanentes (cifra de ejemplo), el piso
es 1 500 millones. -/
example : cumpleArt271 ⟨usd 10000000000, 0, 0⟩ (usd 1500000000) 0 = true := by decide
example : cumpleArt271 ⟨usd 10000000000, 0, 0⟩ (usd 1499999999) 0 = false := by decide

/-! ## Art. 432: integración y renovación de la Corte Constitucional -/

/-- Art. 432: "La Corte Constitucional estará integrada por nueve miembros". -/
def miembrosCorte : Nat := 9

/-- Art. 432: "Desempeñarán sus cargos por un periodo de nueve años, sin
reelección inmediata y serán renovados por tercios cada tres años." -/
def aniosPeriodoCorte : Nat := 9

def aniosEntreRenovaciones : Nat := 3

/-- Cada renovación cambia a tres jueces. -/
def miembrosPorRenovacion : Nat := miembrosCorte / 3

/-- Tres renovaciones de tres jueces, una cada tres años, cubren exactamente
la Corte en un período de nueve años: las tres cifras del artículo son
coherentes. -/
theorem renovacion_coherente :
    miembrosPorRenovacion * (aniosPeriodoCorte / aniosEntreRenovaciones) = miembrosCorte ∧
      aniosEntreRenovaciones * 3 = aniosPeriodoCorte := by
  decide

/-- El tercio (0, 1 o 2) que se renueva en la renovación número `k`. -/
def tercioQueSeRenueva (k : Nat) : Nat := k % 3

/-- Cada tercio vuelve a renovarse tres renovaciones después, es decir, al
cumplir su período de nueve años. -/
theorem tercio_cada_periodo (k : Nat) : tercioQueSeRenueva (k + 3) = tercioQueSeRenueva k := by
  simp [tercioQueSeRenueva]

/-! ## Art. 433: requisitos para integrar la Corte Constitucional -/

/-- Lo que el Art. 433 necesita saber de una candidatura. -/
structure CandidaturaCorte where
  ecuatoriano : Bool
  enEjercicioDerechosPoliticos : Bool
  tituloTercerNivelDerecho : Bool
  /-- Años de ejercicio de la abogacía, la judicatura o la docencia
  universitaria en ciencias jurídicas. -/
  aniosEjercicio : Nat
  probidad : Bool
  /-- Años desde que dejó la directiva de un partido o movimiento político;
  `none` si nunca la integró y `some 0` si la integra hoy. -/
  aniosDesdeDirectiva : Option Nat
  /-- Fue miembro de la Corte en el período inmediatamente anterior. -/
  miembroPeriodoAnterior : Bool := false
  deriving Repr

/-- Art. 433, numeral 5: "No pertenecer ni haber pertenecido en los últimos
diez años a la directiva de ningún partido o movimiento político." -/
def sinDirectivaReciente : Option Nat → Bool
  | none => true
  | some anios => 10 ≤ anios

/-- Art. 433: ser ecuatoriano y estar "en ejercicio de sus derechos
políticos", "Tener título de tercer nivel en Derecho legalmente reconocido en
el país", haber ejercido "por un lapso mínimo de diez años", "Demostrar
probidad y ética" y no haber integrado una directiva partidista en los
últimos diez años. -/
def cumpleArt433 (c : CandidaturaCorte) : Bool :=
  c.ecuatoriano && c.enEjercicioDerechosPoliticos && c.tituloTercerNivelDerecho
    && 10 ≤ c.aniosEjercicio && c.probidad && sinDirectivaReciente c.aniosDesdeDirectiva

/-- Puede ser designado quien cumple el Art. 433 y no viene del período
anterior ("sin reelección inmediata", Art. 432). -/
def designableCorte (c : CandidaturaCorte) : Bool := cumpleArt433 c && !c.miembroPeriodoAnterior

/-- Quien integra hoy la directiva de un partido no puede ser juez de la
Corte. -/
theorem directivo_no_designable (c : CandidaturaCorte) (h : c.aniosDesdeDirectiva = some 0) :
    designableCorte c = false := by
  simp [designableCorte, cumpleArt433, sinDirectivaReciente, h]

/-- Un juez que termina su período no puede ser designado para el siguiente. -/
theorem sin_reeleccion_inmediata (c : CandidaturaCorte) (h : c.miembroPeriodoAnterior = true) :
    designableCorte c = false := by
  simp [designableCorte, h]

/-! ## Arts. 434 y 436: comisión calificadora y atribuciones de la Corte -/

/-- Art. 434: la comisión calificadora "estará integrada por dos personas
nombradas por cada una de las funciones, Legislativa, Ejecutiva y de
Transparencia y Control Social". -/
def funcionesComision : Nat := 3

def personasPorFuncion : Nat := 2

def integrantesComision : Nat := personasPorFuncion * funcionesComision

theorem comision_seis : integrantesComision = 6 := rfl

/-- Una sola función, con sus dos personas, no reúne la mayoría absoluta de la
comisión. El texto no dice cómo decide la comisión (I-33). -/
theorem una_funcion_no_hace_mayoria (v : Nat) (hv : v ≤ personasPorFuncion) :
    mayoriaAbsoluta v integrantesComision = false := by
  have h6 : integrantesComision = 6 := rfl
  have h2 : v ≤ 2 := by unfold personasPorFuncion at hv; omega
  unfold mayoriaAbsoluta
  rw [h6, decide_eq_false_iff_not]
  omega

example : mayoriaAbsoluta 4 integrantesComision = true := by decide
example : mayoriaAbsoluta 3 integrantesComision = false := by decide

/-- Art. 436, numeral 8: "Efectuar de oficio y de modo inmediato el control de
constitucionalidad de las declaratorias de los estados de excepción, cuando
impliquen la suspensión de derechos constitucionales." -/
def controlDeOficioEstadoExcepcion (suspendeDerechos : Bool) : Bool := suspendeDerechos

example : controlDeOficioEstadoExcepcion true = true := by decide
example : controlDeOficioEstadoExcepcion false = false := by decide

/-! ## Arts. 236 y 237: Procuraduría General del Estado -/

/-- Art. 236: los integrantes de la terna "deberán reunir los mismos requisitos exigidos
para ser miembros de la Corte Constitucional". -/
def puedeEnTernaProcuraduria (c : CandidaturaCorte) : Bool := cumpleArt433 c

theorem terna_con_requisitos_de_la_corte (c : CandidaturaCorte)
    (h : puedeEnTernaProcuraduria c = true) :
    c.ecuatoriano = true ∧ c.tituloTercerNivelDerecho = true ∧ 10 ≤ c.aniosEjercicio
      ∧ sinDirectivaReciente c.aniosDesdeDirectiva = true := by
  simp only [puedeEnTernaProcuraduria, cumpleArt433, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2⟩

/-- Art. 237, numeral 3: el asesoramiento del Procurador es "con carácter vinculante,
sobre la inteligencia o aplicación de la ley, en aquellos temas en que la Constitución o
la ley no otorguen competencias a otras autoridades u organismos". -/
def asesoriaVinculante (temaDeOtraAutoridad : Bool) : Bool := !temaDeOtraAutoridad

theorem tema_de_otra_autoridad_no_vinculante : asesoriaVinculante true = false := rfl

example : asesoriaVinculante false = true := by decide

/-- Art. 436, numeral 10: "Si transcurrido el plazo la omisión persiste, la Corte,
de manera provisional, expedirá la norma o ejecutará el acto omitido, de acuerdo
con la ley." -/
def expideProvisional (plazoVencido omisionPersiste : Bool) : Bool :=
  plazoVencido && omisionPersiste

/-- Si la omisión se corrige a tiempo, la Corte no expide nada provisional. -/
theorem sin_provisional_si_se_corrige (plazoVencido : Bool) :
    expideProvisional plazoVencido false = false := by
  simp [expideProvisional]

/-- Antes de vencer el plazo, la Corte no puede actuar de manera provisional. -/
theorem sin_provisional_antes_del_plazo (omisionPersiste : Bool) :
    expideProvisional false omisionPersiste = false := by
  simp [expideProvisional]

/-! ## Arts. 235, 428, 431, 435 y 437: Procuraduría y Corte Constitucional -/

/-- Art. 235: el Procurador "designado para un período de cuatro años". -/
def aniosProcurador : Nat := 4

theorem procurador_como_el_presidente : aniosProcurador = aniosPeriodo := rfl

/-- Art. 428: "en un plazo no mayor a cuarenta y cinco días, resolverá sobre la
constitucionalidad de la norma". -/
def plazoCorteConsulta : Nat := 45

/-- Art. 428: "Si transcurrido el plazo previsto la Corte no se pronuncia, el perjudicado
podrá interponer la acción correspondiente." -/
def puedeAccionarPerjudicado (dias : Nat) (seHaPronunciado : Bool) : Bool :=
  !seHaPronunciado && decide (plazoCorteConsulta < dias)

theorem sin_pronunciamiento_antes_del_plazo (dias : Nat) (h : dias ≤ 45) :
    puedeAccionarPerjudicado dias false = false := by
  unfold puedeAccionarPerjudicado plazoCorteConsulta
  simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not]
  omega

/-- Art. 431: "Su destitución será decidida por las dos terceras partes de los integrantes de
la Corte Constitucional". -/
def puedeDestituirMiembroCC (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

example : puedeDestituirMiembroCC 6 9 = true := by decide
example : puedeDestituirMiembroCC 5 9 = false := by decide

/-- Art. 435: el Presidente y el Vicepresidente de la Corte "desempeñarán sus funciones
durante tres años, y no podrán ser reelegidos de forma inmediata". -/
def aniosPresidenciaCC : Nat := 3

theorem tres_presidencias_en_el_periodo : aniosPresidenciaCC * 3 = aniosPeriodoCorte := rfl

/-- Art. 437: para admitir la acción extraordinaria, la Corte constata que las decisiones
sean "firmes o ejecutoriados" y que se haya violado "el debido proceso u otros derechos
reconocidos en la Constitución". -/
def admiteAccionExtraordinaria (firme violacionDeDerechos : Bool) : Bool :=
  firme && violacionDeDerechos

theorem sin_firmeza_no_se_admite (v : Bool) : admiteAccionExtraordinaria false v = false := rfl

/-! ## Arts. 429 y 440: pleno y firmeza de las decisiones de la Corte -/

/-- Art. 429: "Las decisiones relacionadas con las atribuciones previstas en la Constitución
serán adoptadas por el pleno de la Corte." -/
def decideElPleno (atribucionConstitucional : Bool) : Bool := atribucionConstitucional

/-- Art. 440: "Las sentencias y los autos de la Corte Constitucional tendrán el carácter de
definitivos e inapelables." -/
def admiteApelacion (decisionDeLaCorteConstitucional : Bool) : Bool :=
  !decisionDeLaCorteConstitucional

theorem corte_inapelable : admiteApelacion true = false := rfl

end LeyesEcuador.Constitucion
