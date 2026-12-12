import LeyesEcuador.Basico

/-!
# Cultura (Constitución, Arts. 378 y 379)

Autor: Daniel Sánchez

Quién integra el sistema nacional de cultura y rinde cuentas, y el régimen de los bienes del
patrimonio cultural del Estado. La Corte Constitucional interpretó el Art. 379 en la sentencia
0004-09-SIC-CC (Registro Oficial 50, 20 de octubre de 2009); el modelo sigue el texto.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 378: "El sistema nacional de cultura estará integrado por todas las instituciones del
ámbito cultural que reciban fondos públicos y por los colectivos y personas que voluntariamente
se vinculen al sistema." -/
def integraElSistemaDeCultura (recibeFondosPublicos vinculacionVoluntaria : Bool) : Bool :=
  recibeFondosPublicos || vinculacionVoluntaria

/-- Art. 378: "Las entidades culturales que reciban fondos públicos estarán sujetas a control y
rendición de cuentas." -/
def rindeCuentas (recibeFondosPublicos : Bool) : Bool := recibeFondosPublicos

/-- Quien rinde cuentas integra el sistema; no al revés: un colectivo vinculado sin fondos
públicos no rinde cuentas. -/
theorem rinde_cuentas_integra (f v : Bool) (h : rindeCuentas f = true) :
    integraElSistemaDeCultura f v = true := by
  simp_all [rindeCuentas, integraElSistemaDeCultura]

theorem vinculado_sin_fondos_no_rinde :
    integraElSistemaDeCultura false true = true ∧ rindeCuentas false = false := ⟨rfl, rfl⟩

/-- Art. 379: "Los bienes culturales patrimoniales del Estado serán inalienables, inembargables e
imprescriptibles." -/
def puedeEnajenarseOEmbargarse (bienPatrimonialDelEstado : Bool) : Bool := !bienPatrimonialDelEstado

/-- Nadie lo adquiere por prescripción, sin importar los años de posesión. -/
def adquiridoPorPrescripcion (bienPatrimonialDelEstado : Bool) (aniosDePosesion plazo : Nat) :
    Bool :=
  !bienPatrimonialDelEstado && plazo ≤ aniosDePosesion

theorem patrimonio_imprescriptible (a p : Nat) : adquiridoPorPrescripcion true a p = false := rfl

/-- Quién compra un bien del patrimonio cultural que se vende. -/
inductive Comprador where
  | estado
  | tercero
  deriving Repr, DecidableEq

/-- Art. 379: "El Estado tendrá derecho de prelación en la adquisición de los bienes del
patrimonio cultural". Si el Estado ejerce su derecho, compra él. -/
def comprador (estadoEjercePrelacion : Bool) : Comprador :=
  if estadoEjercePrelacion then .estado else .tercero

theorem prelacion_del_estado : comprador true = .estado := rfl

end LeyesEcuador.Constitucion
