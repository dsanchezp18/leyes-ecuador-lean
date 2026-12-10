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

end LeyesEcuador.Constitucion
