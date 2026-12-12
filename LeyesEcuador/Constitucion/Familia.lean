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


/-! ## Art. 67: matrimonio -/

/-- Art. 67: "El matrimonio es la unión entre hombre y mujer, se fundará en el libre
consentimiento de las personas contrayentes". El modelo sigue el texto vigente (I-254). -/
def matrimonioSegunTexto (esUnionDeHombreYMujer libreConsentimiento : Bool) : Bool :=
  esUnionDeHombreYMujer && libreConsentimiento

theorem sin_consentimiento_no_hay_matrimonio (u : Bool) : matrimonioSegunTexto u false = false := by
  cases u <;> rfl
end LeyesEcuador.Constitucion
