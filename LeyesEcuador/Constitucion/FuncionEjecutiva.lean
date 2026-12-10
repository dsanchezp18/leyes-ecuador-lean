import LeyesEcuador.Basico

/-!
# Presidencia de la República (Constitución, Arts. 142 y 144)

Autor: Daniel Sánchez

Requisitos para la candidatura y límite de reelección. El texto del Art. 144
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

end LeyesEcuador.Constitucion
