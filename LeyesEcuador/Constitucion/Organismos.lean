import LeyesEcuador.Basico

/-!
# Transferencias a los gobiernos autónomos y Corte Constitucional (Arts. 271, 432 y 433)

Autor: Daniel Sánchez

El piso de las transferencias del Estado central a los gobiernos autónomos
descentralizados, y la integración, renovación y requisitos de la Corte
Constitucional.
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

end LeyesEcuador.Constitucion
