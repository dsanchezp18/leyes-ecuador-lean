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

/-! ## Art. 313: sectores estratégicos -/

/-- Art. 313: "Se consideran sectores estratégicos la energía en todas sus formas, las telecomunicaciones,
los recursos naturales no renovables, el transporte y la refinación de hidrocarburos, la biodiversidad y el
patrimonio genético, el espectro radioeléctrico, el agua, y los demás que determine la ley". -/
def esSectorEstrategico (listadoEnLaConstitucion determinadoPorLaLey : Bool) : Bool :=
  listadoEnLaConstitucion || determinadoPorLaLey

/-- Un sector que la Constitución enumera (energía, telecomunicaciones, agua, entre otros) es
estratégico, lo diga o no la ley. -/
theorem sector_listado_es_estrategico (determinadoPorLaLey : Bool) :
    esSectorEstrategico true determinadoPorLaLey = true := rfl

theorem sin_listado_ni_ley_no_es_estrategico : esSectorEstrategico false false = false := rfl

end LeyesEcuador.Constitucion
