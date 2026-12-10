import LeyesEcuador.Basico
import LeyesEcuador.Constitucion.FuncionEjecutiva

/-!
# Asamblea Nacional (Constitución, Arts. 118, 119, 121 a 124, 129, 130 y 148)

Autor: Daniel Sánchez

Cuántos asambleístas elige cada provincia, quién puede ser candidato, cuánto
dura la directiva, cuántas bancadas pueden formarse, y las mayorías y plazos
del juicio político, la destitución del Presidente y la disolución de la
Asamblea.
-/

namespace LeyesEcuador.Constitucion

/-! ## Mayorías -/

/-- `votos` son al menos la fracción `num / den` de `miembros`. Sin redondeo:
con 151 miembros, las dos terceras partes son 101 votos, porque 100 no llegan
a 100,67. -/
def alMenos (num den votos miembros : Nat) : Bool := miembros * num ≤ votos * den

/-- Mayoría de los integrantes: más de la mitad. -/
def mayoriaAbsoluta (votos miembros : Nat) : Bool := miembros < votos * 2

/-- Quien reúne las dos terceras partes reúne también la tercera parte. -/
theorem dos_tercios_incluye_tercio (votos miembros : Nat)
    (h : alMenos 2 3 votos miembros = true) : alMenos 1 3 votos miembros = true := by
  simp [alMenos] at *
  omega

/-- Las dos terceras partes de una Asamblea con integrantes son mayoría. -/
theorem dos_tercios_es_mayoria (votos miembros : Nat) (hm : 0 < miembros)
    (h : alMenos 2 3 votos miembros = true) : mayoriaAbsoluta votos miembros = true := by
  simp [alMenos, mayoriaAbsoluta] at *
  omega

example : alMenos 2 3 101 151 = true := by decide
example : alMenos 2 3 100 151 = false := by decide
example : alMenos 1 3 51 151 = true := by decide
example : mayoriaAbsoluta 76 151 = true := by decide

/-! ## Art. 118: integración de la Asamblea -/

/-- Art. 118: "La Función Legislativa se ejerce por la Asamblea Nacional, que
se integrará por asambleístas elegidos para un periodo de cuatro años." -/
def aniosPeriodoAsamblea : Nat := 4

/-- La Asamblea y la Presidencia (Art. 144) duran lo mismo. -/
theorem periodos_iguales : aniosPeriodoAsamblea = aniosPeriodo := rfl

/-- Art. 118, numeral 1: "Quince asambleístas elegidos en circunscripción
nacional." -/
def asambleistasNacionales : Nat := 15

/-- Art. 118, numeral 2:

> Dos asambleístas elegidos por cada provincia, y uno más por cada doscientos
> mil habitantes o fracción que supere los ciento cincuenta mil, de acuerdo al
> último censo nacional de la población.

La fracción es lo que sobra después de contar los grupos completos de
doscientos mil (I-16). -/
def asambleistasProvinciales (habitantes : Nat) : Nat :=
  2 + habitantes / 200000 + (if 150000 < habitantes % 200000 then 1 else 0)

example : asambleistasProvinciales 150000 = 2 := by decide
example : asambleistasProvinciales 150001 = 3 := by decide
example : asambleistasProvinciales 350000 = 3 := by decide
example : asambleistasProvinciales 350001 = 4 := by decide

/-- Toda provincia elige al menos dos asambleístas. -/
theorem al_menos_dos (habitantes : Nat) : 2 ≤ asambleistasProvinciales habitantes := by
  unfold asambleistasProvinciales
  omega

/-- Una provincia con más habitantes nunca elige menos asambleístas. -/
theorem mas_habitantes_mas_escanos (a b : Nat) (h : a ≤ b) :
    asambleistasProvinciales a ≤ asambleistasProvinciales b := by
  unfold asambleistasProvinciales
  split <;> split <;> omega

/-- Asambleístas nacionales y provinciales, para una lista con la población
de cada provincia. No incluye a los de regiones, distritos metropolitanos y
el exterior, que el numeral 3 deja a la ley. -/
def integrantesArt118 (poblaciones : List Nat) : Nat :=
  asambleistasNacionales + (poblaciones.map asambleistasProvinciales).sum

/-- Con `n` provincias hay al menos `15 + 2n` asambleístas. -/
theorem integrantes_minimos (poblaciones : List Nat) :
    asambleistasNacionales + 2 * poblaciones.length ≤ integrantesArt118 poblaciones := by
  unfold integrantesArt118
  induction poblaciones with
  | nil => simp
  | cons p ps ih =>
    have := al_menos_dos p
    simp only [List.map_cons, List.sum_cons, List.length_cons] at *
    omega

/-! ## Art. 119: candidaturas a la Asamblea -/

/-- Lo que el Art. 119 necesita saber de una candidatura. -/
structure CandidaturaAsamblea where
  nacionalidadEcuatoriana : Bool
  edadAlInscribirse : Nat
  enGoceDerechosPoliticos : Bool
  deriving Repr

/-- Art. 119: "Para ser asambleísta se requerirá tener nacionalidad
ecuatoriana, haber cumplido dieciocho años de edad al momento de la
inscripción de la candidatura y estar en goce de los derechos políticos." -/
def cumpleArt119 (c : CandidaturaAsamblea) : Bool :=
  c.nacionalidadEcuatoriana && 18 ≤ c.edadAlInscribirse && c.enGoceDerechosPoliticos

/-- Quien cumple los requisitos para la Presidencia (Art. 142) cumple los de
la Asamblea: ser ecuatoriano por nacimiento da la nacionalidad, y 35 años
son más de 18. -/
theorem presidenciable_cumple_119 (c : Candidatura) (h : cumpleArt142 c = true) :
    cumpleArt119
      { nacionalidadEcuatoriana := c.ecuatorianoPorNacimiento
        edadAlInscribirse := c.edadAlInscribirse
        enGoceDerechosPoliticos := c.enGoceDerechosPoliticos } = true := by
  simp only [cumpleArt142, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  simp only [cumpleArt119, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨h.1.1.1, by have := h.1.1.2; omega⟩, h.1.2⟩

/-! ## Arts. 121 a 124: directiva, sesiones y bancadas -/

/-- Art. 121: la Asamblea elige a su directiva "para un período de dos años, y
podrán ser reelegidos". -/
def aniosDirectivaAsamblea : Nat := 2

/-- La directiva dura la mitad del período de la Asamblea: en cada período hay
dos elecciones de directiva. -/
theorem directiva_dos_veces_por_periodo :
    aniosPeriodoAsamblea = 2 * aniosDirectivaAsamblea := rfl

/-- Art. 122: el órgano de administración legislativa se integra "por quienes
ocupen la Presidencia y las dos Vicepresidencias, y por cuatro vocales elegidos
por la Asamblea Nacional de entre asambleístas pertenecientes a diferentes
bancadas legislativas". -/
def miembrosDirectiva : Nat := 1 + 2 + 4

/-- Los cuatro vocales salen de bancadas distintas, así que hacen falta cuatro
bancadas. El texto no dice qué pasa con menos (I-25). -/
def puedeLlenarVocales (bancadas : Nat) : Bool := 4 ≤ bancadas

example : miembrosDirectiva = 7 := rfl
example : puedeLlenarVocales 3 = false := by decide
example : puedeLlenarVocales 4 = true := by decide

/-- Art. 123: "dos recesos al año de quince días cada uno". -/
def diasDeRecesoAnual : Nat := 2 * 15

/-- Lo que queda del año para sesiones ordinarias, sin contar años bisiestos. -/
theorem sesiones_ordinarias_minimas : 365 - diasDeRecesoAnual = 335 := rfl

/-- Art. 123: los periodos extraordinarios los convoca la Presidencia "a petición
de la mayoría de los miembros de la Asamblea o de la Presidenta o Presidente de
la República". La mayoría absoluta basta por sí sola. -/
def peticionConvoca (firmantes miembros : Nat) (presidenteRepublica : Bool) : Bool :=
  mayoriaAbsoluta firmantes miembros || presidenteRepublica

example : peticionConvoca 76 151 false = true := by decide
example : peticionConvoca 75 151 false = false := by decide
example : peticionConvoca 75 151 true = true := by decide

/-- Art. 124: "Los partidos o movimientos políticos que cuenten con un número de
asambleístas que represente al menos el diez por ciento de los miembros de la
Asamblea Nacional podrán formar una bancada legislativa." -/
def puedeFormarBancada (asambleistas miembros : Nat) : Bool :=
  alMenos 1 10 asambleistas miembros

/-- Con 151 integrantes, 15 son el 9,9 % y 16 son el 10,6 %: la bancada
necesita 16. -/
example : puedeFormarBancada 15 151 = false := by decide
example : puedeFormarBancada 16 151 = true := by decide

/-- Bancadas distintas, cada una con al menos el diez por ciento de los
integrantes, no pueden ser más de diez: entre todas no pasan del total. -/
theorem bancadas_a_lo_sumo_diez (miembros : Nat) (hm : 0 < miembros)
    (bancadas : List Nat) (hmin : ∀ s ∈ bancadas, puedeFormarBancada s miembros = true)
    (hsuma : bancadas.sum ≤ miembros) : bancadas.length ≤ 10 := by
  have clave : ∀ l : List Nat, (∀ s ∈ l, puedeFormarBancada s miembros = true) →
      miembros * l.length ≤ 10 * l.sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons s resto ih =>
      intro h
      have hs := h s (by simp)
      have hr := ih (fun x hx => h x (by simp [hx]))
      simp [puedeFormarBancada, alMenos] at hs
      simp only [List.length_cons, List.sum_cons, Nat.mul_succ]
      omega
  have h1 := clave bancadas hmin
  have h2 : miembros * bancadas.length ≤ miembros * 10 := by omega
  exact Nat.le_of_mul_le_mul_left h2 hm

/-! ## Arts. 129, 130 y 148: juicio político, destitución y disolución -/

/-- Art. 129: el juicio político se pide "a solicitud de al menos una tercera
parte de sus miembros". -/
def puedeSolicitarJuicio (firmantes miembros : Nat) : Bool := alMenos 1 3 firmantes miembros

/-- Art. 129: "Para proceder a la censura y destitución se requerirá el voto
favorable de las dos terceras partes de los miembros de la Asamblea
Nacional." -/
def censura (votos miembros : Nat) : Bool := alMenos 2 3 votos miembros

/-- Los votos que alcanzan para censurar alcanzan para haber pedido el
juicio. -/
theorem censura_alcanza_solicitud (votos miembros : Nat) (h : censura votos miembros = true) :
    puedeSolicitarJuicio votos miembros = true :=
  dos_tercios_incluye_tercio votos miembros h

/-- Arts. 130 y 148: la destitución del Presidente por la Asamblea y la
disolución de la Asamblea por el Presidente se pueden usar "por una sola
vez" y solo en los tres primeros años del período. `anio` es el año del
período en curso, contado desde 1. -/
def dentroDePlazo (anio : Nat) (yaUsada : Bool) : Bool :=
  1 ≤ anio && anio ≤ 3 && !yaUsada

/-- Art. 130: destituir al Presidente requiere "el voto favorable de las dos
terceras partes de los miembros" y que la facultad no se haya usado en el
período, en sus tres primeros años. -/
def puedeDestituir (votos miembros anio : Nat) (yaUsada : Bool) : Bool :=
  alMenos 2 3 votos miembros && dentroDePlazo anio yaUsada

/-- Art. 148: "Esta facultad podrá ser ejercida por una sola vez en los tres
primeros años de su mandato." -/
def puedeDisolver (anio : Nat) (yaUsada : Bool) : Bool := dentroDePlazo anio yaUsada

/-- En el último año del período nadie puede usar la "muerte cruzada". -/
theorem sin_muerte_cruzada_ultimo_anio (votos miembros : Nat) (usada : Bool) :
    puedeDestituir votos miembros aniosPeriodoAsamblea usada = false ∧
      puedeDisolver aniosPeriodo usada = false := by
  simp [puedeDestituir, puedeDisolver, dentroDePlazo, aniosPeriodoAsamblea, aniosPeriodo]

/-- Ninguna de las dos facultades se usa dos veces en el mismo período. -/
theorem una_sola_vez (votos miembros anio : Nat) :
    puedeDestituir votos miembros anio true = false ∧ puedeDisolver anio true = false := by
  simp [puedeDestituir, puedeDisolver, dentroDePlazo]

end LeyesEcuador.Constitucion
