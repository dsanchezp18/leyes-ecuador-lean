import LeyesEcuador.Basico

/-!
# El voto (Constitución, Art. 62)

Autor: Daniel Sánchez

> Art. 62.- Las personas en goce de derechos políticos tienen derecho al voto
> universal, igual, directo, secreto y escrutado públicamente, de conformidad
> con las siguientes disposiciones:
> 1. El voto será obligatorio para las personas mayores de dieciocho años.
> Ejercerán su derecho al voto las personas privadas de libertad sin sentencia
> condenatoria ejecutoriada.
> 2. El voto será facultativo para las personas entre dieciséis y dieciocho
> años de edad, las mayores de sesenta y cinco años, las ecuatorianas y
> ecuatorianos que habitan en el exterior, los integrantes de las Fuerzas
> Armadas y Policía Nacional, y las personas con discapacidad.

Formalizar el artículo obliga a fijar qué edad exacta cubre "mayores de
dieciocho" y "entre dieciséis y dieciocho": leídos al pie de la letra, los dos
numerales se cruzan a los 18 años. La lectura elegida está en I-04.
-/

namespace LeyesEcuador.Constitucion

/-- Cómo vota una persona según el Art. 62. -/
inductive Voto where
  | obligatorio
  | facultativo
  | sinDerecho
  deriving Repr, DecidableEq

/-- Lo que el Art. 62 necesita saber de una persona. `edad` son los años
cumplidos el día de la elección. -/
structure Elector where
  edad : Nat
  enGoceDerechosPoliticos : Bool := true
  resideExterior : Bool := false
  fuerzaPublica : Bool := false
  discapacidad : Bool := false
  deriving Repr

/-- Art. 62. Las personas privadas de libertad sin sentencia ejecutoriada no
pierden los derechos políticos, así que entran por el numeral 1 como cualquier
otra persona (I-05). -/
def voto (e : Elector) : Voto :=
  if !e.enGoceDerechosPoliticos || e.edad < 16 then .sinDerecho
  else if e.edad < 18 || 65 ≤ e.edad || e.resideExterior || e.fuerzaPublica
      || e.discapacidad then .facultativo
  else .obligatorio

/-- Quien vota obligatoriamente tiene entre 18 y 64 años cumplidos. -/
theorem voto_obligatorio_edad (e : Elector) (h : voto e = .obligatorio) :
    18 ≤ e.edad ∧ e.edad < 65 := by
  unfold voto at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · simp_all

/-- Toda persona en goce de derechos políticos vota desde los 16 años. -/
theorem vota_desde_16 (e : Elector) (hg : e.enGoceDerechosPoliticos = true)
    (he : 16 ≤ e.edad) : voto e ≠ .sinDerecho := by
  unfold voto
  have : ¬ e.edad < 16 := by omega
  simp [hg, this]
  split <;> simp

example : voto { edad := 17 } = .facultativo := by decide
example : voto { edad := 18 } = .obligatorio := by decide
example : voto { edad := 70 } = .facultativo := by decide
example : voto { edad := 30, resideExterior := true } = .facultativo := by decide
example : voto { edad := 15 } = .sinDerecho := by decide

/-! ## Arts. 63 y 64: voto de extranjeros y suspensión de derechos políticos -/

/-- Art. 63: las personas extranjeras residentes tienen derecho al voto "siempre que hayan
residido legalmente en el país al menos cinco años". -/
def aniosResidenciaVotoExtranjero : Nat := 5

def tieneVotoExtranjero (aniosResidenciaLegal : Nat) : Bool :=
  aniosResidenciaVotoExtranjero ≤ aniosResidenciaLegal

example : tieneVotoExtranjero 4 = false := by decide
example : tieneVotoExtranjero 5 = true := by decide

/-- Art. 64: el goce de los derechos políticos se suspende "por las razones siguientes: 1.
Interdicción judicial, mientras ésta subsista, salvo en caso de insolvencia o quiebra que no
haya sido declarada fraudulenta. 2. Sentencia ejecutoriada que condene a pena privativa de
libertad, mientras ésta subsista." -/
def suspendidoPorArt64 (interdiccionVigente interdiccionPorInsolvenciaNoFraudulenta
    condenaPrivativaVigente : Bool) : Bool :=
  (interdiccionVigente && !interdiccionPorInsolvenciaNoFraudulenta) || condenaPrivativaVigente

/-- La insolvencia no fraudulenta no suspende los derechos políticos. -/
theorem insolvencia_no_suspende : suspendidoPorArt64 true true false = false := rfl

/-- Una condena privativa de libertad firme suspende mientras subsista. -/
theorem condena_suspende : suspendidoPorArt64 false false true = true := rfl

end LeyesEcuador.Constitucion
