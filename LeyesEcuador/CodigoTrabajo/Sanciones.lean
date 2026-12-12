import LeyesEcuador.Basico

/-!
# Multas y sanciones (Código del Trabajo, Arts. 520, 547, 588 y 628)

Autor: Daniel Sánchez

Los topes de las multas que imponen las autoridades del trabajo (Art. 628), los
que se aplican a quien no comparece ante un tribunal (Art. 520), la multa a un
inspector que se extralimita (Art. 547) y la multa por temeridad o mala fe en
un juicio, medida en remuneraciones básicas (Art. 588).

Las cifras en dólares están como dice el texto. Lexis trae una nota (que no es
ley) según la cual el Art. 628 fue reformado tácitamente. Esa lectura no se
modela: ver I-227.
-/

namespace LeyesEcuador.CodigoTrabajo


/-! ## Art. 628: topes generales -/

/-- Art. 628: "el Director Regional del Trabajo podrá imponer multas de hasta doscientos dólares de los Estados Unidos de América" -/
def multaMaximaDirectorRegional : Centavos := usd 200

/-- Art. 628: "Los jueces y los inspectores del trabajo podrán imponer multas hasta de cincuenta dólares de los Estados Unidos de América." -/
def multaMaximaJuezOInspector : Centavos := usd 50

/-- Art. 628: el Director Regional puede imponer más que un juez o un inspector. -/
theorem director_puede_mas : multaMaximaJuezOInspector < multaMaximaDirectorRegional := by
  decide

/-- Art. 628 frente a la nota de Lexis (I-227): si el tope del Director Regional
fuera entre tres y veinte salarios básicos de 2026 (US$ 482), el mínimo de ese
tope (US$ 1.446) superaría los US$ 200 que dice el texto. No pueden valer a la vez. -/
theorem tope_del_texto_no_es_el_de_la_nota : ¬ (3 * usd 482 ≤ multaMaximaDirectorRegional) := by
  decide

/-! ## Art. 520: comparecencia ante tribunales -/

/-- Art. 520: "pudiendo éstos imponer una multa en el monto previsto en el artículo 628 de este Código, para los inspectores de trabajo, si se tratare de tribunales de primera instancia, y en el monto previsto para el Director Regional del Trabajo, al tratarse de tribunales de segunda instancia" -/
def multaMaximaPorComparecencia (segundaInstancia : Bool) : Centavos :=
  if segundaInstancia then multaMaximaDirectorRegional else multaMaximaJuezOInspector

/-- Art. 520: en segunda instancia el tope es el del Director Regional. -/
example : multaMaximaPorComparecencia true = usd 200 := by decide

/-- Art. 520: en primera instancia el tope es el de los inspectores. -/
example : multaMaximaPorComparecencia false = usd 50 := by decide

/-! ## Art. 547: inspector que se extralimita -/

/-- Art. 547: "serán sancionados por el Director Regional del Trabajo, con multa de cuatro dólares de los Estados Unidos de América, y además con la destitución, si actuaren con parcialidad o malicia." -/
def multaInspectorExtralimitado : Centavos := usd 4

/-- Art. 547: la destitución depende de la parcialidad o la malicia. -/
def destituirInspector (parcialidadOMalicia : Bool) : Bool := parcialidadOMalicia

/-! ## Art. 588: temeridad o mala fe -/

/-- Art. 588: "la o las sancionará con multa de cinco a veinte remuneraciones básicas mínimas unificadas del trabajador en general." El monto se mide en `rbmu`, la remuneración básica mínima unificada, que es un dato del año (límites incluidos). -/
def multaTemeridadValida (rbmu monto : Centavos) : Bool :=
  decide (5 * rbmu ≤ monto) && decide (monto ≤ 20 * rbmu)

/-- Art. 588: con la remuneración básica de 2026 (US$ 482), la multa va de
US$ 2.410 a US$ 9.640. -/
example : multaTemeridadValida (usd 482) (usd 2410) = true := by decide
example : multaTemeridadValida (usd 482) (usd 9640) = true := by decide
example : multaTemeridadValida (usd 482) (usd 2409) = false := by decide

/-- Art. 588: "Las costas judiciales y los honorarios de la defensa del trabajador, serán de cuenta del empleador demandado, siempre y cuando la sentencia favorezca total o parcialmente al trabajador." -/
def costasAlEmpleador (sentenciaFavorableAlTrabajador : Bool) : Bool :=
  sentenciaFavorableAlTrabajador

end LeyesEcuador.CodigoTrabajo
