import LeyesEcuador.Basico

/-!
# Familia (Constitución, Art. 68)

Autor: Daniel Sánchez

Quiénes pueden adoptar según el Art. 68. La duración mínima de la unión de hecho la fija la
ley y no se codifica aquí (I-47).
-/

namespace LeyesEcuador.Constitucion

/-- Art. 68: "La adopción corresponderá sólo a parejas de distinto sexo." -/
def puedeAdoptarPareja (mismoSexo : Bool) : Bool := !mismoSexo

theorem pareja_del_mismo_sexo_no_adopta : puedeAdoptarPareja true = false := rfl

example : puedeAdoptarPareja false = true := by decide

end LeyesEcuador.Constitucion
