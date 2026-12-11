import LeyesEcuador.Constitucion.Trabajo
import LeyesEcuador.CodigoTrabajo.Jornada

/-!
# Descansos obligatorios (Código del Trabajo, Arts. 50 a 54, 62, 65 a 68 y 93)

Autor: Daniel Sánchez

Descanso semanal, trabajo en sábados y domingos, pérdida de remuneración por
faltas, días feriados y su traslado. Las horas se cuentan como números
naturales y el dinero en centavos (ver `Basico.lean`).

Todo plazo "de N días" se cuenta hasta el día N inclusive (I-95).
-/

namespace LeyesEcuador.CodigoTrabajo

open Constitucion

/-- Los días de la semana. -/
inductive Dia where
  | lunes
  | martes
  | miercoles
  | jueves
  | viernes
  | sabado
  | domingo
  deriving Repr, DecidableEq

/-! ## Art. 50: límite de jornada y descanso forzoso -/

/-- Art. 50, inciso 1: "Las jornadas de trabajo obligatorio no pueden exceder
de cinco en la semana, o sea de cuarenta horas hebdomadarias." -/
def semanaDeCincoJornadas (jornadas horas : Nat) : Bool :=
  jornadas ≤ 5 && horas ≤ 40

/-- Art. 50, inciso 2: "Los días sábados y domingos serán de descanso
forzoso". -/
def esDescansoForzoso : Dia → Bool
  | .sabado => true
  | .domingo => true
  | _ => false

/-- Art. 50, inciso 2: "si, en razón de las circunstancias, no pudiere
interrumpirse el trabajo en tales días, se designará otro tiempo igual de la
semana para el descanso, mediante acuerdo entre empleador y trabajadores."

`trabajados` son los días en que se trabaja. Si el trabajo puede
interrumpirse, no se trabaja en sábado ni domingo; si no, se trabaja a lo
sumo cinco días y el descanso se pasa a otro tiempo. -/
def semanaLaboralValida (puedeInterrumpirse : Bool) (trabajados : List Dia) :
    Bool :=
  trabajados.length ≤ 5 &&
    (!puedeInterrumpirse || trabajados.all (fun d => !esDescansoForzoso d))

/-- La semana de lunes a viernes cumple el Art. 50. -/
example : semanaLaboralValida true [.lunes, .martes, .miercoles, .jueves, .viernes]
    = true := by decide

/-- Trabajar el sábado, cuando el trabajo puede interrumpirse, no cumple el
Art. 50. -/
example : semanaLaboralValida true [.lunes, .martes, .miercoles, .jueves, .sabado]
    = false := by decide

/-- Cuando el trabajo no puede interrumpirse, se descansa otro tiempo igual:
cinco días de trabajo, incluido el sábado. -/
example : semanaLaboralValida false [.martes, .miercoles, .jueves, .viernes, .sabado]
    = true := by decide

/-- Una semana con jornadas de cuarenta horas en cinco días cumple las dos
mitades del Art. 50, y coincide con el máximo del Art. 47. -/
theorem semana_cinco_jornadas_art47 (semana : List Nat)
    (h : jornadaOrdinariaValida semana = true) (hd : semana.length ≤ 5) :
    semanaDeCincoJornadas semana.length semana.sum = true := by
  simp only [jornadaOrdinariaValida, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [semanaDeCincoJornadas, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hd, h.2⟩

/-! ## Art. 51: duración del descanso -/

/-- Art. 51: "Comprenderá un mínimo de cuarenta y ocho horas consecutivas." -/
def descansoSemanalValido (horasConsecutivas : Nat) : Bool :=
  48 ≤ horasConsecutivas

/-- El sábado y el domingo completos dan exactamente el mínimo del Art. 51. -/
theorem sabado_y_domingo_bastan : descansoSemanalValido (24 + 24) = true := by
  decide

/-! ## Art. 52: trabajo en sábados y domingos -/

/-- Art. 52: "Las circunstancias por las que, accidental o permanentemente, se
autorice el trabajo en los días sábados y domingos, no podrán ser otras que
éstas". -/
inductive CausaFinDeSemana where
  /-- Art. 52, numeral 1: "Necesidad de evitar un grave daño al establecimiento o
  explotación amenazado por la inminencia de un accidente; y, en general, por
  caso fortuito o fuerza mayor que demande atención impostergable." -/
  | danoInminente
  /-- Art. 52, numeral 2: "La condición manifiesta de que la industria, explotación o
  labor no pueda interrumpirse por la naturaleza de las necesidades que
  satisfacen, por razones de carácter técnico o porque su interrupción irrogue
  perjuicios al interés público." -/
  | actividadNoInterrumpible
  deriving Repr, DecidableEq

/-- El trabajo en sábado o domingo solo se autoriza con una de las dos
causas; sin causa no se autoriza. -/
def trabajoFinDeSemanaAutorizado (causa : Option CausaFinDeSemana) : Bool :=
  causa.isSome

/-- Art. 52, numeral 1: "Cuando esto ocurra no es necesario que preceda
autorización del inspector del trabajo, pero el empleador quedará obligado a
comunicárselo dentro de las veinticuatro horas siguientes al peligro o
accidente". -/
def comunicacionOportuna (horasDesdeElPeligro : Nat) : Bool :=
  horasDesdeElPeligro ≤ 24

/-- Art. 52, numeral 1: "el trabajo deberá limitarse al tiempo estrictamente
necesario para atender al daño o peligro". -/
def trabajoLimitadoAlDano (horasTrabajadas horasNecesarias : Nat) : Bool :=
  horasTrabajadas ≤ horasNecesarias

example : trabajoFinDeSemanaAutorizado none = false := by decide
example : trabajoFinDeSemanaAutorizado (some .danoInminente) = true := by decide
example : comunicacionOportuna 24 = true := by decide
example : comunicacionOportuna 25 = false := by decide

/-! ## Art. 53: descanso semanal remunerado -/

/-- Promedio de lo devengado en los días dados, redondeado hacia abajo (I-01).
Si no hay días, el promedio es cero. -/
def promedioDiario (devengado : List Centavos) : Centavos :=
  devengado.sum / devengado.length

/-- Art. 53, inciso 1: "El descanso semanal forzoso será pagado con la
cantidad equivalente a la remuneración íntegra, o sea de dos días, de acuerdo
con la naturaleza de la labor o industria." -/
def pagoDescansoSemanal (remuneracionDiaria : Centavos) : Centavos :=
  2 * remuneracionDiaria

/-- Art. 53, inciso 2: "En caso de trabajadores a destajo, dicho pago se hará
tomando como base el promedio de la remuneración devengada de lunes a viernes;
y, en ningún caso, será inferior a la remuneración mínima."

El promedio diario de lunes a viernes se paga por los dos días; la
"remuneración mínima" se toma como mínimo diario para cada uno de los dos
días (I-87). -/
def pagoDescansoDestajo (lunesAViernes : List Centavos) (minimoDiario : Centavos) :
    Centavos :=
  max (2 * promedioDiario lunesAViernes) (2 * minimoDiario)

/-- El pago a destajo nunca baja del mínimo. -/
theorem descanso_destajo_ge_minimo (lunesAViernes : List Centavos)
    (minimoDiario : Centavos) :
    2 * minimoDiario ≤ pagoDescansoDestajo lunesAViernes minimoDiario := by
  simp only [pagoDescansoDestajo, Nat.max_def, Centavos]
  split <;> omega

/-- El Art. 53 aplica el piso del Art. 326.2 de la Constitución: lo pagado a
destajo es el valor efectivo entre lo devengado y el mínimo. -/
theorem descanso_destajo_conforme_art326 (lunesAViernes : List Centavos)
    (minimoDiario : Centavos) :
    pagoDescansoDestajo lunesAViernes minimoDiario =
      valorEfectivo (2 * promedioDiario lunesAViernes) (2 * minimoDiario) := by
  simp only [pagoDescansoDestajo, valorEfectivo, Nat.max_def, Centavos]
  split <;> split <;> omega

/-- Un sueldo que gana lo mismo todos los días cobra dos días de descanso. -/
example : pagoDescansoDestajo [2000, 2000, 2000, 2000, 2000] 1000 = 4000 := by
  decide

/-! ## Art. 54: pérdida de la remuneración -/

/-- La falta injustificada de la semana. -/
inductive FaltaInjustificada where
  /-- Art. 54: "faltare injustificadamente a media jornada continua de trabajo" -/
  | mediaJornada
  /-- Art. 54: "faltare injustificadamente a una jornada completa de trabajo" -/
  | jornadaCompleta
  deriving Repr, DecidableEq

/-- Art. 54, inciso 1: quien falta injustificadamente a media jornada continua
"tendrá derecho a la remuneración de seis días", y quien falta a una jornada
completa "sólo tendrá derecho a la remuneración de cinco jornadas". Las cifras
son las del texto (I-86). -/
def diasRemunerados : FaltaInjustificada → Nat
  | .mediaJornada => 6
  | .jornadaCompleta => 5

/-- Art. 54, inciso 2: el trabajador "no perderá la remuneración si la falta
estuvo autorizada por el empleador o por la ley, o si se debiere a
enfermedad, calamidad doméstica o fuerza mayor debidamente comprobadas, y no
excediere de los máximos permitidos." -/
def faltaJustificada (autorizada causaComprobada dentroDelMaximo : Bool) : Bool :=
  (autorizada || causaComprobada) && dentroDelMaximo

/-- Art. 54, inciso 3: "La jornada completa de falta puede integrarse con
medias jornadas en días distintos." Con `medias` medias jornadas (en días
distintos) y `completas` jornadas completas faltadas, la falta de la semana. -/
def faltaDeLaSemana (medias completas : Nat) : Option FaltaInjustificada :=
  if completas ≥ 1 ∨ medias ≥ 2 then some .jornadaCompleta
  else if medias = 1 then some .mediaJornada
  else none

/-- Dos medias jornadas en días distintos cuentan como una jornada completa. -/
theorem dos_medias_son_una_completa :
    faltaDeLaSemana 2 0 = some .jornadaCompleta := by decide

/-- Faltar más no da más remuneración. -/
theorem falta_completa_menos_dias :
    diasRemunerados .jornadaCompleta < diasRemunerados .mediaJornada := by decide

/-! ## Art. 62: trabajo en días de descanso -/

/-- Art. 62: "En los días y horas de descanso obligatorio el empleador no
podrá exigir al trabajador labor alguna, ni aun por concepto de trabajo a
destajo, exceptuándose los casos contemplados en el artículo 52 de este
Código." -/
def puedeExigirTrabajoEnDescanso (causa : Option CausaFinDeSemana) : Bool :=
  trabajoFinDeSemanaAutorizado causa

/-! ## Art. 65: días de descanso obligatorio -/

/-- Art. 65, inciso 1: "Además de los sábados y domingos, son días de descanso
obligatorio los siguientes: 1 de enero, viernes santo, 1 y 24 de mayo, 10 de
agosto, 9 de octubre, 2 y 3 de noviembre, 25 de diciembre y los días lunes y
martes de carnaval." -/
inductive Feriado where
  | anioNuevo
  | viernesSanto
  | primeroDeMayo
  | veinticuatroDeMayo
  | diezDeAgosto
  | nueveDeOctubre
  | dosDeNoviembre
  | tresDeNoviembre
  | navidad
  | lunesDeCarnaval
  | martesDeCarnaval
  deriving Repr, DecidableEq

/-- Los once feriados del Art. 65. -/
def feriados : List Feriado :=
  [.anioNuevo, .viernesSanto, .primeroDeMayo, .veinticuatroDeMayo,
   .diezDeAgosto, .nueveDeOctubre, .dosDeNoviembre, .tresDeNoviembre,
   .navidad, .lunesDeCarnaval, .martesDeCarnaval]

theorem once_feriados : feriados.length = 11 := by decide

/-- Art. 65, inciso 3: "Se exceptúan de esta disposición los días 1 de enero,
25 de diciembre y martes de carnaval." Solo del traslado de martes, miércoles
y jueves (I-88). -/
def exceptuadoDelTrasladoDeSemana : Feriado → Bool
  | .anioNuevo => true
  | .navidad => true
  | .martesDeCarnaval => true
  | _ => false

/-- Art. 65, incisos 3 y 4: "Cuando los días feriados de descanso obligatorio
establecidos en este Código, correspondan al día martes, el descanso se
trasladará al día lunes inmediato anterior, y si coinciden con los días
miércoles o jueves, el descanso se pasará al día viernes de la misma semana."
Y: "Cuando los días feriados de descanso obligatorio a nivel nacional o local
establecidos en este Código, correspondan a los días sábados o domingos, el
descanso se trasladará, respectivamente, al anterior día viernes o al
posterior día lunes."

`dia` es el día de la semana en que cae el feriado. -/
def diaDeDescanso (f : Feriado) (dia : Dia) : Dia :=
  match dia with
  | .martes => if exceptuadoDelTrasladoDeSemana f then .martes else .lunes
  | .miercoles => if exceptuadoDelTrasladoDeSemana f then .miercoles else .viernes
  | .jueves => if exceptuadoDelTrasladoDeSemana f then .jueves else .viernes
  | .sabado => .viernes
  | .domingo => .lunes
  | d => d

/-- El descanso trasladado nunca cae en sábado ni en domingo. -/
theorem descanso_no_cae_en_fin_de_semana (f : Feriado) (d : Dia) :
    esDescansoForzoso (diaDeDescanso f d) = false := by
  cases f <;> cases d <;> decide

/-- Los feriados exceptuados del traslado se quedan en martes, miércoles o
jueves; los demás se mueven al lunes o al viernes. -/
example : diaDeDescanso .primeroDeMayo .martes = .lunes := by decide
example : diaDeDescanso .diezDeAgosto .miercoles = .viernes := by decide
example : diaDeDescanso .nueveDeOctubre .jueves = .viernes := by decide
example : diaDeDescanso .navidad .miercoles = .miercoles := by decide
example : diaDeDescanso .navidad .sabado = .viernes := by decide
example : diaDeDescanso .anioNuevo .domingo = .lunes := by decide

/-! ## Art. 66: jornada que se considerará realizada -/

/-- Art. 66: "En las fechas expresadas en el artículo anterior, la jornada se
considerará como realizada, para los efectos del pago de la remuneración,
siempre que no coincida con los días de descanso semanal." -/
def jornadaConsideradaRealizada (coincideConDescansoSemanal : Bool) : Bool :=
  !coincideConDescansoSemanal

/-! ## Art. 67: pago en caso de licenciamiento -/

/-- Art. 67: el empleador que licencia a los trabajadores por una fiesta que
no es del Art. 65 "estará obligado a pagarles la remuneración de ese día,
como si el trabajo se hubiere realizado, a menos que entre empleador y
trabajador hubiere mediado convenio expreso para la suspensión del trabajo". -/
def debeRemuneracionDelDiaLicenciado (convenioExpreso : Bool) : Bool :=
  !convenioExpreso

/-! ## Art. 68: prohibición de trabajo -/

/-- Art. 68: "En los días de descanso obligatorio queda prohibido el trabajo
que se haga por cuenta propia y públicamente en fábricas, talleres, casas de
comercio y demás establecimientos de trabajo, sin más excepciones que las
determinadas en el artículo 52 de este Código y en las regulaciones legales
sobre el trabajo en boticas, farmacias y droguerías." -/
def trabajoPorCuentaPropiaPermitido (causa : Option CausaFinDeSemana)
    (boticaFarmaciaODrogueria : Bool) : Bool :=
  causa.isSome || boticaFarmaciaODrogueria

/-! ## Art. 93: derecho a remuneración íntegra -/

/-- Art. 93, inciso 1: "En los días de descanso obligatorio señalados en el
artículo 65 de este Código, los trabajadores tendrán derecho a su
remuneración íntegra." -/
def remuneracionDeFeriado (remuneracionDiaria : Centavos) : Centavos :=
  remuneracionDiaria

/-- Art. 93, inciso 2: "Cuando el pago de la remuneración se haga por unidades
de obra, se promediará la correspondiente a los cinco días anteriores al día
de descanso de que se trate, para fijar la correspondiente a éste." -/
def remuneracionDeFeriadoPorObra (cincoDiasAnteriores : List Centavos) : Centavos :=
  promedioDiario cincoDiasAnteriores

/-- El feriado de quien cobra por obra nunca supera lo mayor de sus cinco
días anteriores. -/
theorem feriado_por_obra_le_mayor (dias : List Centavos) (m : Centavos)
    (h : ∀ x ∈ dias, x ≤ m) : remuneracionDeFeriadoPorObra dias ≤ m := by
  simp only [remuneracionDeFeriadoPorObra, promedioDiario]
  rcases Nat.eq_zero_or_pos dias.length with hl | hl
  · simp [hl]
  · apply Nat.div_le_of_le_mul
    have : ∀ l : List Nat, (∀ x ∈ l, x ≤ m) → l.sum ≤ l.length * m := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        have h1 := hl a List.mem_cons_self
        have h2 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        simp only [List.sum_cons, List.length_cons]
        rw [Nat.succ_mul]
        omega
    exact this dias h

example : remuneracionDeFeriadoPorObra [1000, 2000, 3000, 2000, 2000] = 2000 := by
  decide

end LeyesEcuador.CodigoTrabajo
