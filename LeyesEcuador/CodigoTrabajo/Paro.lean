import LeyesEcuador.Basico

/-!
# Paro (Código del Trabajo, Arts. 527, 528, 531 y 535)

Autor: Daniel Sánchez

El paro es la suspensión del trabajo que decide el empleador (Art. 525). Aquí
quedan sus plazos (Arts. 527 y 528), las únicas causas por las que puede
declararlo (Art. 531) y el aviso y el plazo de presentación al reanudar
parcialmente el trabajo (Art. 535).

Los plazos se cuentan como dice I-95, y las horas, como horas transcurridas.
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Art. 527: comité especial -/

/-- Art. 527: "Dentro de veinte y cuatro horas de recibida la comunicación, el inspector del trabajo se dirigirá a los trabajadores y les prevendrá la obligación de designar un comité especial, de no estar organizado el comité de empresa para que les represente." -/
def horasParaQueElInspectorSeDirija : Nat := 24

/-- Art. 527: el inspector se dirige a los trabajadores dentro de veinticuatro horas. -/
def inspectorSeDirigeOportuno (horas : Nat) : Bool :=
  decide (horas ≤ horasParaQueElInspectorSeDirija)

/-! ## Art. 528: plazo para contestar -/

/-- Art. 528: "Notificados los trabajadores, tendrán tres días para contestar." -/
def diasParaContestarParo : Nat := 3

/-- Art. 528: la contestación llega dentro de tres días. -/
def contestacionParoOportuna (dias : Nat) : Bool := decide (dias ≤ diasParaContestarParo)

/-! ## Art. 531: causas del paro del empleador -/

/-- Art. 531: "El empleador no podrá declarar el paro sino en los casos siguientes:"

1. "Cuando a consecuencia de una crisis económica general o por causas especiales que afecten directamente a una empresa o grupo de empresas, se imponga la suspensión del trabajo como único medio para equilibrar sus negocios en peligro de liquidación forzosa;"

2. "Por falta de materia prima si la industria o empresa necesita proveerse de ella fuera del país; y si la falta se debe a causas que no pudieron ser previstas por el empleador."

Las condiciones del numeral 1 (crisis o causas especiales, y único medio) entran
como un solo dato; las del numeral 2 (materia prima de fuera y causa imprevista)
entran como dos datos (I-225). -/
def paroPermitido (crisisSinOtroMedio necesitaImportar causaImprevista : Bool) : Bool :=
  crisisSinOtroMedio || (necesitaImportar && causaImprevista)

/-- Art. 531: sin la crisis del numeral 1, el paro exige a la vez materia prima
de fuera del país y una causa imprevista (numeral 2). -/
theorem paro_sin_crisis_exige_ambas (n i : Bool) : paroPermitido false n i = (n && i) := by
  simp [paroPermitido]

/-- Art. 531, numeral 2: si la materia prima no hay que importarla, una causa
imprevista no basta para declarar el paro. -/
example : paroPermitido false false true = false := by decide

/-! ## Art. 535: reanudación parcial -/

/-- Art. 535: "por medio de tres publicaciones en un periódico, o por carteles, con ocho días, por lo menos, de anticipación, para que se presenten los trabajadores a ocupar sus puestos." -/
def diasDeAvisoParaReanudar : Nat := 8

/-- Art. 535: el aviso llega con ocho días, por lo menos, de anticipación. -/
def avisoParaReanudarSuficiente (dias : Nat) : Bool := decide (diasDeAvisoParaReanudar ≤ dias)

/-- Art. 535: "Si no se presentaren durante los tres primeros días de trabajo, el empleador quedará en libertad de sustituirlos, salvo que comprueben causa justa dentro de ese término." -/
def puedeSustituirAlTrabajador (sePresentoEnTresDias causaJusta : Bool) : Bool :=
  !sePresentoEnTresDias && !causaJusta

/-- Art. 535: quien se presenta a tiempo conserva su puesto. -/
theorem presentado_no_se_sustituye (causaJusta : Bool) :
    puedeSustituirAlTrabajador true causaJusta = false := by
  simp [puedeSustituirAlTrabajador]

/-- Art. 535: el aviso de ocho días basta; uno de siete no. -/
example : avisoParaReanudarSuficiente 8 = true := by decide
example : avisoParaReanudarSuficiente 7 = false := by decide

end LeyesEcuador.CodigoTrabajo
