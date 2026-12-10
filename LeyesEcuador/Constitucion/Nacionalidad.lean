import LeyesEcuador.Basico

/-!
# Nacionalidad (Constitución, Arts. 6, 7 y 8)

Autor: Daniel Sánchez

Quién es ecuatoriano por nacimiento y quién por naturalización, y qué hace
perder la nacionalidad.
-/

namespace LeyesEcuador.Constitucion

/-- Lo que los Arts. 6 a 8 necesitan saber de una persona. -/
structure Persona where
  nacioEnEcuador : Bool := false
  /-- Grado de consanguinidad con el ascendiente más cercano nacido en el
  Ecuador: 1 si lo es la madre o el padre, 2 si lo es una abuela o un abuelo.
  `none` si no hay ninguno. -/
  gradoAscendienteEcuador : Option Nat := none
  /-- Pertenece a una comunidad, pueblo o nacionalidad reconocida por el
  Ecuador con presencia en las zonas de frontera (Art. 7.3). -/
  comunidadFronteriza : Bool := false
  edad : Nat := 30
  cartaNaturalizacion : Bool := false
  /-- Extranjera adoptada siendo menor de edad por una persona ecuatoriana. -/
  adoptadaMenor : Bool := false
  /-- Nacida en el exterior de madre o padre ecuatorianos por naturalización. -/
  hijaDeNaturalizado : Bool := false
  /-- Matrimonio o unión de hecho con una persona ecuatoriana, en los términos
  de la ley. -/
  matrimonioConformeLey : Bool := false
  serviciosRelevantes : Bool := false
  /-- Expresó la "voluntad contraria" de los numerales 2 y 3 del Art. 8. -/
  voluntadContraria : Bool := false
  /-- Renunció expresamente a la nacionalidad ecuatoriana. -/
  renuncioExpresamente : Bool := false
  /-- Tiene otra nacionalidad. -/
  otraNacionalidad : Bool := false
  casadaODivorciada : Bool := false
  deriving Repr

/-- Art. 7, numeral 2: "Las personas nacidas en el extranjero de madre o padre
nacidos en el Ecuador; y sus descendientes hasta el tercer grado de
consanguinidad." Los descendientes se cuentan desde la persona nacida en el
extranjero, así que el ascendiente nacido en el Ecuador puede estar hasta en
el cuarto grado (I-21). -/
def gradoMaximoArt7 : Nat := 4

def porAscendencia : Option Nat → Bool
  | none => false
  | some g => 1 ≤ g && g ≤ gradoMaximoArt7

/-- Art. 7: "Son ecuatorianas y ecuatorianos por nacimiento: 1. Las personas
nacidas en el Ecuador." más el numeral 2 y "3. Las personas pertenecientes a
comunidades, pueblos o nacionalidades reconocidos por el Ecuador con presencia
en las zonas de frontera." -/
def porNacimiento (p : Persona) : Bool :=
  p.nacioEnEcuador || porAscendencia p.gradoAscendienteEcuador || p.comunidadFronteriza

/-- Art. 8. Las adoptadas conservan la nacionalidad "mientras no expresen
voluntad contraria"; las hijas de naturalizados la tienen "mientras aquéllas
sean menores de edad" y la conservan "si no expresan voluntad contraria". La
mayoría de edad es a los 18 años. Al final: "La nacionalidad ecuatoriana
adquirida por naturalización se perderá por renuncia expresa." -/
def porNaturalizacion (p : Persona) : Bool :=
  !p.renuncioExpresamente
    && (p.cartaNaturalizacion
      || (p.adoptadaMenor && !p.voluntadContraria)
      || (p.hijaDeNaturalizado && (p.edad < 18 || !p.voluntadContraria))
      || p.matrimonioConformeLey
      || p.serviciosRelevantes)

def ecuatoriano (p : Persona) : Bool := porNacimiento p || porNaturalizacion p

/-- Art. 6: la nacionalidad "no se perderá por el matrimonio o su disolución,
ni por la adquisición de otra nacionalidad". Art. 8: quienes se naturalizan
"no estarán obligados a renunciar a su nacionalidad de origen". Ninguno de
los dos datos cambia el resultado. -/
theorem otra_nacionalidad_no_cuenta (p : Persona) (b c : Bool) :
    ecuatoriano { p with otraNacionalidad := b, casadaODivorciada := c } = ecuatoriano p := rfl

/-- El Art. 8 hace perder por renuncia la nacionalidad por naturalización;
ningún artículo hace perder la nacionalidad por nacimiento. -/
theorem nacimiento_no_se_renuncia (p : Persona) (h : porNacimiento p = true) :
    ecuatoriano { p with renuncioExpresamente := true } = true := by
  simp [ecuatoriano, porNacimiento] at *
  simp [h]

/-- Quien es ecuatoriano solo por naturalización deja de serlo al renunciar. -/
theorem renuncia_naturalizado (p : Persona) (h : porNacimiento p = false) :
    ecuatoriano { p with renuncioExpresamente := true } = false := by
  simp [ecuatoriano, porNaturalizacion, porNacimiento] at *
  exact h

/-- Hija de padre naturalizado, nacida en el exterior: es ecuatoriana de
menor aunque haya dicho que no, y de mayor solo si no lo dijo. -/
example : ecuatoriano { hijaDeNaturalizado := true, edad := 10, voluntadContraria := true } = true := by
  decide
example : ecuatoriano { hijaDeNaturalizado := true, edad := 20, voluntadContraria := true } = false := by
  decide

/-- Con la lectura de I-21, la bisnieta de la hija nacida en el extranjero de
una ecuatoriana (cuarto grado) es ecuatoriana por nacimiento; la tataranieta,
no. -/
example : porNacimiento { gradoAscendienteEcuador := some 4 } = true := by decide
example : porNacimiento { gradoAscendienteEcuador := some 5 } = false := by decide

end LeyesEcuador.Constitucion
