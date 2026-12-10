import LeyesEcuador.Basico

/-!
# Empresas mixtas y delegación (Constitución, Art. 316)

Autor: Daniel Sánchez

Cuándo el Estado puede delegar sectores estratégicos y servicios públicos a empresas
mixtas, y cuándo puede delegar a la iniciativa privada.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 316: el Estado "podrá delegar la participación en los sectores estratégicos y
servicios públicos a empresas mixtas en las cuales tenga mayoría accionaria". Mayoría es
más de la mitad de las acciones. -/
def puedeDelegarEnMixta (accionesDelEstado accionesTotales : Nat) : Bool :=
  accionesTotales < 2 * accionesDelEstado

example : puedeDelegarEnMixta 50 100 = false := by decide
example : puedeDelegarEnMixta 51 100 = true := by decide

/-- Art. 316: el Estado puede "de forma excepcional, delegar a la iniciativa privada y a la
economía popular y solidaria" el ejercicio de estas actividades, "en los casos que
establezca la ley". -/
def delegacionExcepcionalPrivada (casoPrevistoEnLaLey : Bool) : Bool := casoPrevistoEnLaLey

/-- Sin un caso previsto en la ley no hay delegación a la iniciativa privada. -/
theorem sin_ley_no_hay_delegacion_privada : delegacionExcepcionalPrivada false = false := rfl

/-- Art. 315: en las empresas mixtas "el Estado siempre tendrá la mayoría accionaria". Es la
misma condición del Art. 316: más de la mitad de las acciones. -/
def estadoSiempreMayoritario (accionesDelEstado accionesTotales : Nat) : Bool :=
  puedeDelegarEnMixta accionesDelEstado accionesTotales

end LeyesEcuador.Constitucion
