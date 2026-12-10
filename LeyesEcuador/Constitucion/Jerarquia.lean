import LeyesEcuador.Basico

/-!
# Supremacía, jerarquía normativa y tratados (Constitución, Arts. 419, 424, 425 y 438)

Autor: Daniel Sánchez

Este módulo da al proyecto su columna vertebral: cada norma formalizada tiene
un rango, y la Constitución está arriba de todas. El Art. 424 dice además que
las normas inferiores deben "mantener conformidad con las disposiciones
constitucionales; en caso contrario carecerán de eficacia jurídica". En los
módulos del Código del Trabajo esa conformidad se escribe como teoremas
(`*_conforme_*`) que Lean comprueba.

Fuente: Constitución de la República del Ecuador, R.O. 449, 20-X-2008,
texto consolidado con última reforma del 30-V-2024 (ver `docs/fuentes.md`).
-/

namespace LeyesEcuador.Constitucion

/-- Los niveles del orden jerárquico, en el orden en que los enumera el
Art. 425, inciso primero:

> El orden jerárquico de aplicación de las normas será el siguiente: La
> Constitución; los tratados y convenios internacionales; las leyes orgánicas;
> las leyes ordinarias; las normas regionales y las ordenanzas distritales; los
> decretos y reglamentos; las ordenanzas; los acuerdos y las resoluciones; y
> los demás actos y decisiones de los poderes públicos. -/
inductive Rango where
  | constitucion
  | tratado
  | leyOrganica
  | leyOrdinaria
  | normaRegional
  | decreto
  | ordenanza
  | acuerdo
  | otroActo
  deriving Repr, DecidableEq

namespace Rango

/-- Lugar de cada rango en la enumeración del Art. 425; `0` es el más alto. -/
def lugar : Rango → Nat
  | constitucion => 0
  | tratado => 1
  | leyOrganica => 2
  | leyOrdinaria => 3
  | normaRegional => 4
  | decreto => 5
  | ordenanza => 6
  | acuerdo => 7
  | otroActo => 8

/-- `a` es de jerarquía superior a `b`. -/
def superior (a b : Rango) : Prop := a.lugar < b.lugar

instance (a b : Rango) : Decidable (superior a b) :=
  inferInstanceAs (Decidable (a.lugar < b.lugar))

theorem lugar_inj {a b : Rango} (h : a.lugar = b.lugar) : a = b := by
  cases a <;> cases b <;> simp_all [lugar]

/-- Ningún rango es superior a sí mismo. -/
theorem superior_irrefl (a : Rango) : ¬ superior a a := by
  unfold superior; omega

/-- Si `a` está sobre `b`, `b` no está sobre `a`. -/
theorem superior_asimetrico {a b : Rango} (h : superior a b) :
    ¬ superior b a := by
  unfold superior at *; omega

/-- La jerarquía es transitiva. -/
theorem superior_trans {a b c : Rango} (hab : superior a b)
    (hbc : superior b c) : superior a c := by
  unfold superior at *; omega

/-- El Art. 425 ordena todos los rangos: entre dos rangos distintos, uno
siempre está sobre el otro. -/
theorem superior_total {a b : Rango} (h : a ≠ b) :
    superior a b ∨ superior b a := by
  have : a.lugar ≠ b.lugar := fun e => h (lugar_inj e)
  unfold superior; omega

/-- Art. 424, inciso primero: "La Constitución es la norma suprema y
prevalece sobre cualquier otra del ordenamiento jurídico." -/
theorem constitucion_superior {r : Rango} (h : r ≠ constitucion) :
    superior constitucion r := by
  cases r <;> simp_all [superior, lugar]

end Rango

/-- Una norma del ordenamiento.

El campo `ddhhMasFavorable` marca un tratado internacional de derechos
humanos ratificado por el Ecuador que reconoce derechos más favorables que la
Constitución (Art. 424, inciso segundo). -/
structure Norma where
  nombre : String
  rango : Rango
  ddhhMasFavorable : Bool := false
  deriving Repr, DecidableEq

/-- La Constitución de 2008. -/
def constitucion : Norma :=
  { nombre := "Constitución de la República del Ecuador (2008)"
    rango := .constitucion }

/-- La norma que se aplica cuando `a` y `b` entran en conflicto.

1. Art. 424, inciso segundo: un tratado de derechos humanos más favorable
   prevalece "sobre cualquier otra norma jurídica" (I-03).
2. Art. 425, inciso segundo: "En caso de conflicto entre normas de distinta
   jerarquía, [...] lo resolverán mediante la aplicación de la norma
   jerárquica superior."

Devuelve `none` cuando estos dos artículos no deciden el conflicto: normas del
mismo rango, o dos tratados de derechos humanos. Esos casos se resuelven con
otros criterios (norma posterior, norma especial, competencia) que todavía no
están formalizados. -/
def prevaleciente (a b : Norma) : Option Norma :=
  match a.ddhhMasFavorable, b.ddhhMasFavorable with
  | true, false => some a
  | false, true => some b
  | true, true => none
  | false, false =>
    if a.rango.superior b.rango then some a
    else if b.rango.superior a.rango then some b
    else none

/-- El resultado no depende del orden en que se presenten las dos normas. -/
theorem prevaleciente_comm (a b : Norma) :
    prevaleciente a b = prevaleciente b a := by
  obtain ⟨na, ra, da⟩ := a
  obtain ⟨nb, rb, db⟩ := b
  cases da <;> cases db <;> simp only [prevaleciente]
  by_cases h1 : ra.superior rb <;> by_cases h2 : rb.superior ra <;>
    simp [h1, h2]
  exact absurd h2 (Rango.superior_asimetrico h1)

/-- Entre normas de rango distinto, y sin tratados de derechos humanos de por
medio, el conflicto siempre tiene solución. -/
theorem prevaleciente_existe (a b : Norma) (h : a.rango ≠ b.rango)
    (ha : a.ddhhMasFavorable = false) (hb : b.ddhhMasFavorable = false) :
    ∃ n, prevaleciente a b = some n := by
  obtain ⟨na, ra, da⟩ := a
  obtain ⟨nb, rb, db⟩ := b
  simp only at ha hb h
  subst ha hb
  rcases Rango.superior_total h with h1 | h2
  · exact ⟨⟨na, ra, false⟩, by simp [prevaleciente, h1]⟩
  · exact ⟨⟨nb, rb, false⟩, by
      simp [prevaleciente, h2, Rango.superior_asimetrico h2]⟩

/-- Art. 424: la Constitución prevalece sobre cualquier norma de rango
inferior que no sea un tratado de derechos humanos más favorable. -/
theorem constitucion_prevalece (n : Norma) (hr : n.rango ≠ .constitucion)
    (hd : n.ddhhMasFavorable = false) :
    prevaleciente constitucion n = some constitucion := by
  simp [prevaleciente, constitucion, hd, Rango.constitucion_superior hr]

/-! ## Arts. 419 y 438: tratados internacionales -/

/-- Los ocho casos del Art. 419 en que la ratificación de un tratado requiere
antes la aprobación de la Asamblea Nacional. -/
structure CasosTratado where
  territorialOLimites : Bool
  alianzasPoliticasOMilitares : Bool
  compromisoDeLey : Bool
  derechosYGarantias : Bool
  politicaEconomicaCondicionada : Bool
  integracionOComercio : Bool
  competenciasSupranacionales : Bool
  patrimonioNatural : Bool
  deriving Repr

/-- Art. 419: "La ratificación o denuncia de los tratados internacionales
requerirá la aprobación previa de la Asamblea Nacional en los casos que" tengan
uno de los ocho efectos del artículo. Por ejemplo: "Comprometan al país en
acuerdos de integración y de comercio". Basta uno de los ocho casos. -/
def requiereAprobacionAsamblea (c : CasosTratado) : Bool :=
  c.territorialOLimites || c.alianzasPoliticasOMilitares || c.compromisoDeLey
    || c.derechosYGarantias || c.politicaEconomicaCondicionada
    || c.integracionOComercio || c.competenciasSupranacionales || c.patrimonioNatural

/-- Art. 438: la Corte emite "dictamen previo y vinculante de constitucionalidad"
en tres casos: "Tratados internacionales, previamente a su ratificación por parte
de la Asamblea Nacional", las consultas populares y las objeciones de
inconstitucionalidad del Presidente. -/
structure CasosDictamen where
  tratado : Bool
  convocatoriaConsulta : Bool
  objecionPresidencial : Bool
  deriving Repr

def requiereDictamenCC (c : CasosDictamen) : Bool :=
  c.tratado || c.convocatoriaConsulta || c.objecionPresidencial

/-- Un tratado que el Art. 419 no somete a la Asamblea igual pasa por la Corte:
el Art. 438 pide dictamen de todo tratado antes de su ratificación. -/
example : requiereAprobacionAsamblea
    ⟨false, false, false, false, false, false, false, false⟩ = false ∧
      requiereDictamenCC ⟨true, false, false⟩ = true := by decide

example : requiereAprobacionAsamblea
    ⟨false, false, false, false, false, true, false, false⟩ = true := by decide

/-! ## Art. 418: ratificación de tratados -/

/-- Art. 418: "Un tratado sólo podrá ser ratificado, para su posterior canje o depósito, diez
días después de que la Asamblea haya sido notificada sobre el mismo." -/
def puedeRatificarTratado (diasDesdeLaNotificacion : Nat) : Bool := 10 ≤ diasDesdeLaNotificacion

example : puedeRatificarTratado 9 = false := by decide
example : puedeRatificarTratado 10 = true := by decide

end LeyesEcuador.Constitucion
