import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.Participacion

/-!
# Vías de reforma de la Constitución (Arts. 441 a 444)

Autor: Daniel Sánchez

La Constitución tiene tres vías para cambiarse: la enmienda (Art. 441, por
referéndum o por la Asamblea), la reforma parcial (Art. 442) y la asamblea
constituyente (Art. 444). Cada vía admite cambios de distinto alcance y tiene
sus propios plazos. Este módulo modela qué cambio admite cada vía, compara los
plazos entre debates y revisa los resultados del referéndum de 2024 con la
regla de aprobación.

`Participacion.lean` ya tiene las firmas y las mayorías que inician cada vía.
-/

namespace LeyesEcuador.Constitucion

/-- Las cuatro vías. La enmienda tiene dos formas de iniciarse y se tratan por
separado porque sus plazos no son los mismos. -/
inductive ViaReforma where
  /-- Art. 441, numeral 1: enmienda por referéndum. -/
  | enmiendaReferendum
  /-- Art. 441, numeral 2: enmienda aprobada por la Asamblea. -/
  | enmiendaAsamblea
  /-- Art. 442: reforma parcial. -/
  | reformaParcial
  /-- Art. 444: asamblea constituyente. -/
  | constituyente
  deriving Repr, DecidableEq

/-- Lo que un cambio hace a la Constitución, en los términos de los Arts. 441
y 442. Qué hace un cambio concreto lo califica la Corte Constitucional; el
modelo recibe esa calificación como dato.

Art. 443: "La Corte Constitucional calificará cual de los procedimientos
previstos en este capítulo corresponde en cada caso." -/
structure CambioConstitucional where
  /-- Art. 441: "que no altere su estructura fundamental" o "el carácter y
  elementos constitutivos del Estado". -/
  alteraEstructura : Bool
  /-- Art. 441: "que no establezca restricciones a los derechos y garantías". -/
  restringeDerechos : Bool
  /-- Art. 441: "o que no modifique el procedimiento de reforma de la
  Constitución". -/
  cambiaProcedimiento : Bool
  deriving Repr, DecidableEq

/-- Qué cambio admite cada vía.

* Art. 441: la enmienda vale para un cambio "que no altere su estructura
  fundamental", "que no establezca restricciones a los derechos y garantías",
  "o que no modifique el procedimiento de reforma de la Constitución". Las
  tres condiciones se exigen juntas (I-61).
* Art. 442: "La reforma parcial que no suponga una restricción en los derechos
  y garantías constitucionales, ni modifique el procedimiento de reforma de la
  Constitución".
* Art. 444: la constituyente no tiene límite de contenido en el texto. -/
def admite : ViaReforma → CambioConstitucional → Bool
  | .enmiendaReferendum, c | .enmiendaAsamblea, c =>
      !c.alteraEstructura && !c.restringeDerechos && !c.cambiaProcedimiento
  | .reformaParcial, c => !c.restringeDerechos && !c.cambiaProcedimiento
  | .constituyente, _ => true

/-- Lo que admite la enmienda lo admite la reforma parcial. -/
theorem enmienda_incluida_en_reforma (c : CambioConstitucional)
    (h : admite .enmiendaReferendum c = true) : admite .reformaParcial c = true := by
  cases c with
  | mk a r p => cases a <;> cases r <;> cases p <;> simp_all [admite]

/-- Todo cambio tiene una vía: la constituyente. -/
theorem todo_cambio_tiene_via (c : CambioConstitucional) : admite .constituyente c = true := rfl

/-- Un cambio que restringe derechos, o que cambia el procedimiento de reforma,
solo cabe en una constituyente. -/
theorem restringir_derechos_solo_constituyente (c : CambioConstitucional) (v : ViaReforma)
    (h : c.restringeDerechos = true ∨ c.cambiaProcedimiento = true)
    (hv : admite v c = true) : v = .constituyente := by
  cases v <;> cases c <;> simp_all [admite]

/-- Lo único que la reforma parcial agrega a la enmienda es poder alterar la
estructura. -/
example : admite .enmiendaReferendum ⟨true, false, false⟩ = false := by decide
example : admite .reformaParcial ⟨true, false, false⟩ = true := by decide

/-- La lectura literal del Art. 441 une las condiciones con "o". Leída como
disyunción, bastaría cumplir una: una enmienda que no altera la estructura
podría restringir derechos. El modelo no la usa (I-61); este ejemplo muestra
por qué. -/
def admiteEnmiendaLiteral (c : CambioConstitucional) : Bool :=
  !c.alteraEstructura || !c.restringeDerechos || !c.cambiaProcedimiento

example : admiteEnmiendaLiteral ⟨false, true, false⟩ = true := by decide
example : admite .enmiendaReferendum ⟨false, true, false⟩ = false := by decide

/-! ## Plazos entre debates -/

/-- Art. 441, numeral 2: "el segundo debate se realizará de modo impostergable
en los treinta días siguientes al año de realizado el primero". Con un año de
365 días (I-02), el segundo debate cae entre el día 366 y el 395 después del
primero (I-62). -/
def segundoDebateEnmiendaValido (dias : Nat) : Bool := 365 < dias && dias ≤ 365 + 30

/-- Art. 442: "El segundo debate se realizará al menos noventa días después del
primero." -/
def segundoDebateReformaValido (dias : Nat) : Bool := 90 ≤ dias

/-- La enmienda por la Asamblea es la vía de menor alcance, pero su segundo
debate espera más: todo día válido para la enmienda es válido para la reforma
parcial, y no al revés. -/
theorem plazo_enmienda_dentro_de_reforma (dias : Nat)
    (h : segundoDebateEnmiendaValido dias = true) : segundoDebateReformaValido dias = true := by
  simp only [segundoDebateEnmiendaValido, segundoDebateReformaValido, Bool.and_eq_true,
    decide_eq_true_eq] at *
  omega

example : segundoDebateReformaValido 90 = true := by decide
example : segundoDebateEnmiendaValido 90 = false := by decide

/-- La ventana de la enmienda se cierra: después del día 395 ya no hay segundo
debate válido. La reforma parcial no tiene límite superior. -/
example : segundoDebateEnmiendaValido 396 = false := by decide
example : segundoDebateReformaValido 396 = true := by decide

/-- Art. 442: "se convocará a referéndum dentro de los cuarenta y cinco días
siguientes" a la aprobación, y aprobada la reforma, "dentro de los siete días
siguientes, el Consejo Nacional Electoral dispondrá su publicación". -/
def convocatoriaReformaATiempo (dias : Nat) : Bool := dias ≤ 45

def publicacionReformaATiempo (dias : Nat) : Bool := dias ≤ 7

/-! ## Referéndum y consulta popular de 2024

Resultados definitivos que el Consejo Nacional Electoral publicó en el
Registro Oficial, Suplemento 554, de 9 de mayo de 2024. El casillero A fue una
reforma parcial del Art. 158; los B, C y E proponían enmiendas. Se aprueba con
más de la mitad de los votos válidos (Art. 442, I-17), y los votos válidos son
la suma del sí y del no. -/

/-- Un casillero del referéndum, con sus votos por el sí y por el no. -/
structure Casillero where
  letra : Char
  si : Nat
  no : Nat
  deriving Repr

def aprobado (c : Casillero) : Bool := apruebaReferendum c.si (c.si + c.no)

def referendum2024 : List Casillero :=
  [⟨'A', 7079407, 2720584⟩, ⟨'B', 6263941, 3472059⟩, ⟨'C', 5771174, 3860518⟩,
   ⟨'D', 3314564, 6199181⟩, ⟨'E', 2912979, 6638627⟩]

/-- Con la regla del Art. 442, los casilleros A, B y C se aprueban y los D y E
no, como proclamó el Consejo Nacional Electoral. -/
theorem referendum2024_aprobados :
    (referendum2024.filter aprobado).map (·.letra) = ['A', 'B', 'C'] := by decide

/-- La reforma parcial del Art. 158 (casillero A) habría pasado también con la
mayoría de dos tercios que el Art. 441 pide a la Asamblea para la enmienda. -/
example : alMenos 2 3 7079407 (7079407 + 2720584) = true := by decide

end LeyesEcuador.Constitucion
