import LeyesEcuador.Basico

/-!
# Visto bueno (Código del Trabajo, Arts. 621 a 623)

Autor: Daniel Sánchez

El trámite para terminar un contrato por una causa de los Arts. 172 y 173: la
notificación y el plazo para contestar y resolver (Art. 621), la suspensión
inmediata con depósito de un mes de remuneración (Art. 622), y el plazo de los
jefes de bomberos (Art. 623).

Los plazos se cuentan como dice I-95 y el día de la notificación es el día cero
(I-229). El texto no dice a quién va el depósito si el visto bueno se concede
(I-230).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 621: plazos del trámite -/

/-- Art. 621: "notificará al interesado dentro de veinticuatro horas, concediéndole dos días para que conteste." -/
def horasParaNotificarVistoBueno : Nat := 24

/-- Art. 621: "concediéndole dos días para que conteste." -/
def diasParaContestarVistoBueno : Nat := 2

/-- Art. 621: "dictará su resolución dentro del tercer día, otorgando o negando el visto bueno." -/
def diaDeResolucionVistoBueno : Nat := 3

/-- Art. 621: la notificación llega dentro de veinticuatro horas. -/
def notificacionVistoBuenoOportuna (horas : Nat) : Bool :=
  decide (horas ≤ horasParaNotificarVistoBueno)

/-- Art. 621: la resolución se dicta a más tardar el tercer día. -/
def resolucionVistoBuenoOportuna (dia : Nat) : Bool :=
  decide (dia ≤ diaDeResolucionVistoBueno)

/-- Art. 621: el plazo para contestar vence antes del día en que el inspector
resuelve. -/
theorem contestar_antes_de_resolver :
    diasParaContestarVistoBueno < diaDeResolucionVistoBueno := by decide

/-! ## Art. 622: suspensión con depósito -/

/-- Art. 622: "siempre que consigne el valor de la remuneración equivalente a un mes" -/
def depositoDeSuspension (remuneracionMensual : Centavos) : Centavos := remuneracionMensual

/-- Art. 622: "la misma que será entregada al trabajador si el visto bueno fuere negado." Si el visto bueno se concede, el texto no dice a quién va el depósito; el modelo no lo entrega al trabajador (I-230). -/
def depositoParaElTrabajador (vistoBuenoNegado : Bool) (deposito : Centavos) : Centavos :=
  if vistoBuenoNegado then deposito else 0

/-- Art. 622: si el visto bueno se niega, el trabajador recibe el mes entero. -/
theorem negado_recibe_el_deposito (r : Centavos) :
    depositoParaElTrabajador true (depositoDeSuspension r) = r := by
  simp [depositoParaElTrabajador, depositoDeSuspension]

/-! ## Art. 623: jefes de cuerpos de bomberos -/

/-- Art. 623: "dictará su resolución en el término máximo de cuatro días improrrogables." -/
def diasParaResolverBomberos : Nat := 4

/-- Art. 623: la resolución llega dentro de cuatro días improrrogables. -/
def resolucionBomberosOportuna (dias : Nat) : Bool := decide (dias ≤ diasParaResolverBomberos)

/-- Art. 623: el plazo de los bomberos es más largo que el del Art. 621, que
resuelve en el tercer día. -/
theorem bomberos_mas_largo : diaDeResolucionVistoBueno < diasParaResolverBomberos := by decide

end LeyesEcuador.CodigoTrabajo
