import LeyesEcuador.Constitucion.Asamblea

/-!
# Leyes: clases, sanción y objeción (Constitución, Arts. 133, 137 y 138)

Autor: Daniel Sánchez

Qué clase de ley es cada proyecto, y qué pasa con un proyecto de ley aprobado
por la Asamblea según lo que haga el Presidente: sancionarlo, callar u
objetarlo total o parcialmente.

El texto del Art. 138 es el de la enmienda publicada en el R.O.-3S. 568,
30-V-2024. Antes de ella, ratificar el proyecto frente a una objeción parcial
también pedía las dos terceras partes de los miembros; desde 2024 basta la
mayoría absoluta.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 137: "Sancionado el proyecto de ley o de no haber objeciones dentro
del plazo de treinta días posteriores a su recepción por parte de la
Presidenta o Presidente de la República, se promulgará la ley". -/
def plazoObjecion : Nat := 30

/-- El silencio equivale a sanción. `dias` son los días desde que el
Presidente recibió el proyecto. -/
def promulgadaPorSilencio (dias : Nat) (objetado : Bool) : Bool :=
  !objetado && plazoObjecion < dias

/-- Art. 138, objeción total:

> Si la Presidenta o Presidente de la República objeta totalmente el proyecto
> de ley, la Asamblea podrá volver a considerarlo solamente después de un año
> contado a partir de la fecha de la objeción. Transcurrido este plazo, la
> Asamblea podrá ratificarlo en un solo debate, con el voto favorable de las
> dos terceras partes de sus miembros

`dias` son los días desde la objeción. Un año son 365 días (I-02). -/
def ratificaTrasObjecionTotal (dias votos miembros : Nat) : Bool :=
  365 ≤ dias && alMenos 2 3 votos miembros

/-- Antes de un año, ningún número de votos supera una objeción total. -/
theorem objecion_total_un_anio (dias votos miembros : Nat) (h : dias < 365) :
    ratificaTrasObjecionTotal dias votos miembros = false := by
  simp [ratificaTrasObjecionTotal]
  omega

/-- Lo que hace la Asamblea ante una objeción parcial. -/
inductive DecisionParcial where
  /-- "allanarse a ella y enmendar el proyecto con el voto favorable de la
  mayoría de asistentes a la sesión". -/
  | allanarse
  /-- "ratificar el proyecto inicialmente aprobado, con el voto de su mayoría
  absoluta". `dia` cuenta desde la entrega de la objeción. -/
  | ratificar (dia votos miembros : Nat)
  /-- No la trata. -/
  | nada
  deriving Repr

/-- El texto que se publica después de una objeción parcial. -/
inductive TextoPublicado where
  /-- El que aprobó la Asamblea. -/
  | original
  /-- El que propuso el Presidente en su objeción. -/
  | conObjecion
  deriving Repr, DecidableEq

/-- Art. 138, objeción parcial: la Asamblea la examina "dentro del plazo de
treinta días, contados a partir de la fecha de su entrega", y "Si la
Asamblea no considera la objeción en el plazo señalado, se entenderá que se
ha allanado a ésta". El texto original solo sobrevive si se ratifica a
tiempo con mayoría absoluta; una ratificación que no reúne esos votos se
trata como si la Asamblea no hubiera decidido (I-19). -/
def textoTrasObjecionParcial : DecisionParcial → TextoPublicado
  | .ratificar dia votos miembros =>
      if dia ≤ plazoObjecion && mayoriaAbsoluta votos miembros then .original else .conObjecion
  | _ => .conObjecion

/-- Sin mayoría absoluta de los miembros se publica el texto del Presidente. -/
theorem sin_mayoria_gana_la_objecion (dia votos miembros : Nat)
    (h : mayoriaAbsoluta votos miembros = false) :
    textoTrasObjecionParcial (.ratificar dia votos miembros) = .conObjecion := by
  simp [textoTrasObjecionParcial, h]

/-- Si la Asamblea deja pasar los treinta días, se publica el texto del
Presidente. -/
theorem tarde_gana_la_objecion (dia votos miembros : Nat) (h : plazoObjecion < dia) :
    textoTrasObjecionParcial (.ratificar dia votos miembros) = .conObjecion := by
  have : ¬ dia ≤ 30 := by simp [plazoObjecion] at h; omega
  simp [textoTrasObjecionParcial, plazoObjecion, this]

/-- Los votos que superan una objeción total superan una parcial: dos
tercios de los miembros son mayoría absoluta. -/
theorem total_pide_mas_que_parcial (dias votos miembros : Nat) (hm : 0 < miembros)
    (h : ratificaTrasObjecionTotal dias votos miembros = true) :
    textoTrasObjecionParcial (.ratificar 1 votos miembros) = .original := by
  simp [ratificaTrasObjecionTotal] at h
  have := dos_tercios_es_mayoria votos miembros hm h.2
  simp [textoTrasObjecionParcial, plazoObjecion, this]

/-! ## Art. 133: leyes orgánicas y ordinarias -/

/-- Las materias que el Art. 133 reserva a las leyes orgánicas, y las demás. -/
inductive MateriaLey where
  /-- "Las que regulen la organización y funcionamiento de las instituciones
  creadas por la Constitución." -/
  | institucionesConstitucionales
  /-- "Las que regulen el ejercicio de los derechos y garantías
  constitucionales." -/
  | derechosYGarantias
  /-- "Las que regulen la organización, competencias, facultades y
  funcionamiento de los gobiernos autónomos descentralizados." -/
  | gobiernosAutonomos
  /-- "Las relativas al régimen de partidos políticos y al sistema electoral." -/
  | partidosYElectoral
  /-- "Las demás serán leyes ordinarias". -/
  | otra
  deriving Repr, DecidableEq

def esOrganica : MateriaLey → Bool
  | .otra => false
  | _ => true

/-- Art. 133: la expedición, reforma, derogación e interpretación de las leyes
orgánicas "requerirán mayoría absoluta de los miembros de la Asamblea Nacional".
El texto no fija la mayoría de las leyes ordinarias (I-26). -/
def aprobaLeyOrganica (votos miembros : Nat) : Bool := mayoriaAbsoluta votos miembros

/-- Art. 133: "Las demás serán leyes ordinarias, que no podrán modificar ni
prevalecer sobre una ley orgánica." Una ley puede modificar a otra si es
orgánica o si la modificada es ordinaria. -/
def puedeModificar (dictada modificada : MateriaLey) : Bool :=
  esOrganica dictada || !esOrganica modificada

/-- Una ley ordinaria no modifica una orgánica. -/
theorem ordinaria_no_modifica_organica (dictada modificada : MateriaLey)
    (hd : esOrganica dictada = false) (hm : esOrganica modificada = true) :
    puedeModificar dictada modificada = false := by
  simp [puedeModificar, hd, hm]

/-- Solo "las demás" materias son ordinarias: toda otra es orgánica. -/
theorem solo_otra_es_ordinaria (m : MateriaLey) (h : esOrganica m = false) :
    m = .otra := by
  cases m <;> simp_all [esOrganica]

example : aprobaLeyOrganica 75 151 = false := by decide
example : aprobaLeyOrganica 76 151 = true := by decide
example : puedeModificar .otra .partidosYElectoral = false := by decide
example : puedeModificar .partidosYElectoral .otra = true := by decide

end LeyesEcuador.Constitucion
