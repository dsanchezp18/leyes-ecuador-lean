import LeyesEcuador.Basico

/-!
# Presidencia de la República (Constitución, Arts. 142, 144, 146 y 149)

Autor: Daniel Sánchez

Requisitos para la candidatura, límite de reelección, y quién reemplaza a la
Presidencia y a la Vicepresidencia en las ausencias. El texto del Art. 144
es el vigente desde el referéndum del 4-II-2018 (R.O.-S. 180, 14-II-2018),
que volvió a limitar la reelección a una sola vez.
-/

namespace LeyesEcuador.Constitucion

/-- Lo que los Arts. 142 y 144 necesitan saber de una candidatura.
`vecesElecto` cuenta las veces que la persona ya fue elegida Presidenta o
Presidente (I-06). -/
structure Candidatura where
  ecuatorianoPorNacimiento : Bool
  edadAlInscribirse : Nat
  enGoceDerechosPoliticos : Bool
  incursoEnInhabilidad : Bool
  vecesElecto : Nat
  deriving Repr

/-- Art. 142:

> La Presidenta o Presidente de la República debe ser ecuatoriano por
> nacimiento, haber cumplido treinta y cinco años de edad a la fecha de
> inscripción de su candidatura, estar en goce de los derechos políticos y no
> encontrarse incurso en ninguna de las inhabilidades o prohibiciones
> establecidas en la Constitución. -/
def cumpleArt142 (c : Candidatura) : Bool :=
  c.ecuatorianoPorNacimiento && 35 ≤ c.edadAlInscribirse
    && c.enGoceDerechosPoliticos && !c.incursoEnInhabilidad

/-- Art. 144, inciso segundo: "La Presidenta o Presidente de la República
permanecerá cuatro años en sus funciones y podrá ser reelecto por una sola
vez." -/
def aniosPeriodo : Nat := 4

/-- Art. 144: se puede postular quien no ha sido elegido o lo fue una vez. -/
def puedeReelegirse (c : Candidatura) : Bool := c.vecesElecto ≤ 1

/-- Una candidatura es admisible si cumple los Arts. 142 y 144. -/
def admisible (c : Candidatura) : Bool := cumpleArt142 c && puedeReelegirse c

/-- Nadie puede ser elegido una tercera vez. -/
theorem sin_tercer_periodo (c : Candidatura) (h : 2 ≤ c.vecesElecto) :
    admisible c = false := by
  simp [admisible, puedeReelegirse]
  omega

/-- Nadie llega a la Presidencia antes de los 35 años. -/
theorem edad_minima (c : Candidatura) (h : admisible c = true) :
    35 ≤ c.edadAlInscribirse := by
  simp [admisible, cumpleArt142] at h
  exact h.1.1.1.2

/-! ## Arts. 146 y 149: ausencias y reemplazos -/

/-- Art. 146: "Se considerará ausencia temporal la enfermedad u otra circunstancia
de fuerza mayor que le impida ejercer su función durante un período máximo de tres
meses, o la licencia concedida por la Asamblea Nacional." Tres meses son 90 días
(I-29). -/
def ausenciaTemporal (fuerzaMayor : Bool) (diasImpedido : Nat) (licencia : Bool) : Bool :=
  licencia || (fuerzaMayor && diasImpedido ≤ 90)

/-- Una enfermedad de cuatro meses no es ausencia temporal; una licencia de la
Asamblea sí, sea cual sea su duración. -/
example : ausenciaTemporal true 120 false = false := by decide
example : ausenciaTemporal false 500 true = true := by decide

/-- Quién asume la Presidencia cuando faltan a la vez la Presidencia y la
Vicepresidencia. -/
inductive Sucesor where
  /-- La Presidenta o Presidente de la Asamblea Nacional. -/
  | presidenteAsamblea
  /-- Una elección convocada por el Consejo Nacional Electoral. -/
  | eleccion
  deriving Repr, DecidableEq

/-- Art. 146: "En el caso de que faltare un año o menos, la Presidenta o
Presidente de la Asamblea Nacional asumirá la Presidencia de la República por el
resto del período." Si faltan más de 365 días, el Consejo convoca elección "en el
término de cuarenta y ocho horas". -/
def sucesorVacanteDoble (diasQueFaltan : Nat) : Sucesor :=
  if diasQueFaltan ≤ 365 then .presidenteAsamblea else .eleccion

/-- Solo con más de un año por delante hay elección. -/
theorem eleccion_solo_con_mas_de_un_anio (dias : Nat) (h : sucesorVacanteDoble dias = .eleccion) :
    365 < dias := by
  unfold sucesorVacanteDoble at h
  split at h
  · cases h
  · omega

example : sucesorVacanteDoble 365 = .presidenteAsamblea := by decide
example : sucesorVacanteDoble 366 = .eleccion := by decide

/-- Art. 149: quien ejerza la Vicepresidencia "cumplirá los mismos requisitos,
estará sujeto a las mismas inhabilidades y prohibiciones establecidas para la
Presidenta o Presidente de la República, y desempeñará sus funciones por igual
período". -/
def cumpleArt149 (c : Candidatura) : Bool := cumpleArt142 c

/-- Art. 149 no repite el límite de reelección del Art. 144 (I-30): una persona
que ya fue elegida dos veces cumple los requisitos de la Vicepresidencia, pero
no puede ser candidata a la Presidencia. -/
theorem vicepresidencia_sin_limite_de_reeleccion (c : Candidatura)
    (h : 2 ≤ c.vecesElecto) (hc : cumpleArt142 c = true) :
    cumpleArt149 c = true ∧ admisible c = false :=
  ⟨by simp [cumpleArt149, hc], sin_tercer_periodo c h⟩

end LeyesEcuador.Constitucion
