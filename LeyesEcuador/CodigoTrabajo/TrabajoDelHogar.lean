import LeyesEcuador.CodigoTrabajo.Contratos
import LeyesEcuador.CodigoTrabajo.Descansos
import LeyesEcuador.CodigoTrabajo.Menores
import LeyesEcuador.CodigoTrabajo.Terminacion

/-!
# Trabajo remunerado del hogar (Código del Trabajo, Arts. 262 a 270 y el artículo innumerado posterior al 268)

Autor: Daniel Sánchez

Quién es trabajador del hogar, desde qué edad puede serlo, qué establecimientos
quedan fuera, cómo el contrato pasa a indefinido, qué debe el empleador y cómo
se reparte la semana. El Art. 262 se sustituyó en 2025 y fue el que cambió el
nombre del capítulo; los Arts. 267, 268 y 270 siguen diciendo "doméstico"
(I-151).

Los Arts. 264 y 269 están derogados. El Art. 266 tiene dos textos con el mismo
número: el vigente (2025) y uno derogado en 2015 (I-150). El Art. 262.1
(garantía de cuidado de los hijos) y el Art. 266 (recepción temprana de
denuncias) son deberes del Estado sin regla que se pueda calcular.

Las lecturas que el texto no fija son I-149 a I-153 en
`docs/interpretaciones.md`. Un año tiene 365 días (I-02) y "ha cumplido N
años" es el sentido de "mayor de N años" (I-04).
-/

namespace LeyesEcuador.CodigoTrabajo

/-! ## Arts. 262 y 263: quién es trabajador del hogar -/

/-- Art. 262: "El trabajo remunerado del hogar es aquel que una persona
natural realiza para una persona natural en relación de dependencia y en un
hogar privado, pudiendo ser puertas adentro o externo." -/
def esTrabajoRemuneradoDelHogar (quienTrabajaEsPersonaNatural quienContrataEsPersonaNatural
    enRelacionDeDependencia enHogarPrivado : Bool) : Bool :=
  quienTrabajaEsPersonaNatural && quienContrataEsPersonaNatural && enRelacionDeDependencia &&
    enHogarPrivado

/-- Art. 262: "Los y las trabajadoras del hogar deben ser afiliadas al
Instituto Ecuatoriano de Seguridad Social." El empleador cumple si el
trabajador está afiliado. -/
def afiliacionDelHogarCumplida (afiliado : Bool) : Bool := afiliado

/-- Art. 262: "Se prohíbe el trabajo para el hogar doméstico a los niños, niñas
y adolescentes menores de dieciocho años, excepto adolescentes emancipados
mayores de quince años." Puede trabajar quien ha cumplido dieciocho años, o
quien emancipado ha cumplido quince (I-149). -/
def puedeTrabajarEnElHogar (edad : Nat) (emancipado : Bool) : Bool :=
  decide (18 ≤ edad) || (emancipado && decide (15 ≤ edad))

example : puedeTrabajarEnElHogar 17 false = false := by decide

example : puedeTrabajarEnElHogar 16 true = true := by decide

example : puedeTrabajarEnElHogar 14 true = false := by decide

/-- Quien puede trabajar en el hogar no está bajo la edad mínima del Art. 134
(la prohibición bajo los quince años de `Menores.lean`): el Art. 262 no abre
una excepción a esa edad. -/
theorem hogar_respeta_la_edad_minima (edad : Nat) (e : Bool)
    (h : puedeTrabajarEnElHogar edad e = true) : trabajoProhibido edad = false := by
  simp only [puedeTrabajarEnElHogar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [trabajoProhibido, decide_eq_false_iff_not]
  omega

/-- Entre los quince y los diecisiete años, solo el emancipado puede. -/
theorem adolescente_solo_si_emancipado (edad : Nat) (h1 : 15 ≤ edad) (h2 : edad < 18) :
    puedeTrabajarEnElHogar edad false = false ∧ puedeTrabajarEnElHogar edad true = true := by
  simp only [puedeTrabajarEnElHogar]
  constructor
  · simp [Nat.not_le.mpr h2]
  · simp [h1]

/-- Lugares de servicio, para separar el hogar de los establecimientos. -/
inductive LugarDeServicio where
  | hogarPrivado
  | hotel
  | bar
  | fonda
  | posada
  | hospital
  | establecimientoAnalogo
  | otro
  deriving Repr, DecidableEq

/-- Art. 263: "No son trabajadores remunerados del hogar sino trabajadores
sometidos a las reglas generales de este Código los que prestan servicios en
hoteles, bares, fondas, posadas, hospitales o establecimientos análogos." -/
def sometidoALasReglasGenerales : LugarDeServicio → Bool
  | .hotel => true
  | .bar => true
  | .fonda => true
  | .posada => true
  | .hospital => true
  | .establecimientoAnalogo => true
  | _ => false

/-- Quien sirve en un hogar privado no queda bajo las reglas generales por el
Art. 263. -/
theorem hogar_privado_no_es_excluido : sometidoALasReglasGenerales .hogarPrivado = false := rfl

/-! ## Art. 265: modalidad contractual -/

/-- Art. 265: "Una vez vencido el período de prueba, se convierte en un
contrato por tiempo indefinido." El período de prueba del trabajo del hogar es
el del Art. 15 (`pruebaMaxima`); vencido es pasados esos días (I-95). -/
def contratoDelHogarEsIndefinido (diasDeServicio : Nat) : Bool :=
  decide (pruebaMaxima true < diasDeServicio)

example : contratoDelHogarEsIndefinido 15 = false := by decide

example : contratoDelHogarEsIndefinido 16 = true := by decide

/-- Art. 265: "En caso de despido intempestivo, para el cómputo de la
indemnización, se tomará en cuenta la remuneración que perciba la persona
trabajadora." La indemnización es la del Art. 188 sobre la remuneración
percibida. -/
def indemnizacionDeDespidoDelHogar (remuneracionPercibida : Centavos) (diasDeServicio : Nat) :
    Centavos :=
  indemnizacionDespido remuneracionPercibida diasDeServicio

/-- El despido de quien trabaja en el hogar se indemniza como el de cualquier
otro trabajador. -/
theorem despido_del_hogar_como_art188 (r : Centavos) (d : Nat) :
    indemnizacionDeDespidoDelHogar r d = indemnizacionDespido r d := rfl

/-! ## Arts. 267, 268 y 270: deberes -/

/-- Art. 267: "Si falleciere el empleador se entenderá subsistir el contrato
con los herederos. Estos no podrán hacerlo cesar sino en los casos que lo
hubiere pedido el difunto." -/
def herederosPuedenHacerCesar (loPidioElDifunto : Bool) : Bool := loPidioElDifunto

/-- Art. 268: "es obligación del empleador proporcionar al doméstico
alimentación y albergue, a menos de pacto en contrario". -/
def debeAlimentacionYAlbergue (pactoEnContrario : Bool) : Bool := !pactoEnContrario

/-- Art. 268: "Si es adolescente que ha cumplido quince años, el empleador está
obligado a no perturbar o impedir el ejercicio del derecho a la educación
básica, alimentación, salud, recreación y descanso." Rige para el adolescente
de quince a diecisiete años. -/
def debeRespetarLosDerechosDelAdolescente (edad : Nat) : Bool :=
  decide (15 ≤ edad) && decide (edad < 18)

example : debeRespetarLosDerechosDelAdolescente 15 = true := by decide

example : debeRespetarLosDerechosDelAdolescente 18 = false := by decide

/-- Art. 270: "Si el doméstico quedare imposibilitado para el trabajo por el
largo servicio que hubiere prestado al empleador, éste no podrá despedirlo y
lo conservará dándole los recursos necesarios para su subsistencia, o le
jubilará de acuerdo con la ley." No puede despedirlo mientras esté
imposibilitado por el largo servicio (I-153). -/
def despidoDelImposibilitadoPermitido (imposibilitadoPorLargoServicio : Bool) : Bool :=
  !imposibilitadoPorLargoServicio

/-- Art. 270: "Es obligatorio para los herederos del empleador el cumplimiento de
lo prescrito en el inciso anterior." Los herederos no pueden despedirlo
tampoco. -/
theorem herederos_tampoco_despiden :
    despidoDelImposibilitadoPermitido true = false := rfl

/-! ## Artículo innumerado posterior al 268: jornada y descanso -/

/-- `innumerado-tras-268-1` Artículo innumerado posterior al 268: "A los empleados y trabajadores
domésticos se garantiza los mismos beneficios de cualquier otro trabajador en
general, debiendo sus jornadas de trabajo y descanso ser de cinco días a la
semana o sea cuarenta horas hebdomadarias y los días sábados y domingos serán
de descanso." "Si en razón de las circunstancias, no pudiere interrumpirse el
trabajo en tales días, se designará otro tiempo igual de la semana para el
descanso, mediante acuerdo entre empleador y trabajadores." Cinco días y
cuarenta horas, con sábado y domingo de descanso salvo que no pueda
interrumpirse el trabajo. -/
def semanaDelHogarValida (puedeInterrumpirse : Bool) (trabajados : List Dia) (horas : Nat) :
    Bool :=
  semanaLaboralValida puedeInterrumpirse trabajados && decide (horas ≤ 40)

/-- La semana de lunes a viernes con cuarenta horas cumple. -/
example : semanaDelHogarValida true [.lunes, .martes, .miercoles, .jueves, .viernes] 40 =
    true := by decide

/-- El trabajo en sábado, si el trabajo puede interrumpirse, no cumple. -/
example : semanaDelHogarValida true [.lunes, .martes, .miercoles, .jueves, .sabado] 40 =
    false := by decide

/-- La regla del hogar es la del Art. 50: cinco jornadas y cuarenta horas. -/
theorem semana_del_hogar_como_art50 (p : Bool) (ds : List Dia) (h : Nat)
    (hv : semanaDelHogarValida p ds h = true) :
    semanaDeCincoJornadas ds.length h = true := by
  simp only [semanaDelHogarValida, semanaLaboralValida, Bool.and_eq_true, decide_eq_true_eq] at hv
  simp only [semanaDeCincoJornadas, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hv.1.1, hv.2⟩

end LeyesEcuador.CodigoTrabajo
