import LeyesEcuador.Basico

/-!
# Garantías (Constitución, Arts. 76, 86 y 89)

Autor: Daniel Sánchez

Los plazos del hábeas corpus, la presunción de ciertos los hechos que la entidad pública
no desvirtúa, y la destitución de servidores que incumplen una sentencia.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 89: "Inmediatamente de interpuesta la acción, la jueza o juez convocará a una
audiencia que deberá realizarse en las veinticuatro horas siguientes". -/
def horasParaAudiencia : Nat := 24

/-- Art. 89: "La jueza o juez resolverá dentro de las veinticuatro horas siguientes a la
finalización de la audiencia". -/
def horasParaResolver : Nat := 24

/-- El hábeas corpus cumple los plazos si la audiencia llega dentro de 24 horas y la
resolución dentro de 24 horas más. -/
def habeasEnPlazo (horasHastaAudiencia horasHastaResolucion : Nat) : Bool :=
  decide (horasHastaAudiencia ≤ horasParaAudiencia)
    && decide (horasHastaResolucion ≤ horasParaResolver)

example : habeasEnPlazo 24 24 = true := by decide
example : habeasEnPlazo 25 0 = false := by decide

/-- Art. 89: "En caso de privación ilegítima o arbitraria, se dispondrá la libertad". Sin
privación ilegítima no se ordena la libertad por este camino. -/
def ordenaLibertad (ilegitimaOArbitraria : Bool) : Bool := ilegitimaOArbitraria

theorem privacion_legitima_no_libera : ordenaLibertad false = false := rfl

/-- Art. 86, numeral 3: "Se presumirán ciertos los fundamentos alegados por la persona
accionante cuando la entidad pública requerida no demuestre lo contrario o no suministre
información." -/
def sonCiertos (entidadDemuestraLoContrario entidadSuministraInformacion : Bool) : Bool :=
  !(entidadDemuestraLoContrario && entidadSuministraInformacion)

/-- No basta con demostrar lo contrario: si la entidad no suministra información, los
fundamentos se presumen ciertos. -/
theorem sin_informacion_presume_ciertos :
    sonCiertos true false = true := rfl

/-- Art. 86, numeral 4: si la sentencia no se cumple "por parte de servidoras o servidores
públicos, la jueza o juez ordenará su destitución del cargo o empleo". Un particular
responde "en la ley". -/
def debeDestituir (servidorPublico incumple : Bool) : Bool := servidorPublico && incumple

theorem particular_no_se_destituye (incumple : Bool) : debeDestituir false incumple = false := rfl

example : debeDestituir true true = true := by decide

/-! ## Art. 76: debido proceso -/

/-- Art. 76, numeral 2: "Se presumirá la inocencia de toda persona, y será tratada como tal,
mientras no se declare su responsabilidad mediante resolución firme o sentencia ejecutoriada". -/
def esResponsable (resolucionFirme : Bool) : Bool := resolucionFirme

theorem sin_firmeza_no_hay_responsabilidad : esResponsable false = false := rfl

/-- Art. 76, numeral 4: "Las pruebas obtenidas o actuadas con violación de la Constitución o la
ley no tendrán validez alguna y carecerán de eficacia probatoria." -/
def pruebaValida (violoConstitucionOLey : Bool) : Bool := !violoConstitucionOLey

theorem prueba_ilicita_no_vale : pruebaValida true = false := rfl

/-- Art. 76, numeral 5: "se aplicará la menos rigurosa, aún cuando su promulgación sea posterior
a la infracción". La sanción se mide en un número; la menos rigurosa es la menor. -/
def sancionAplicable (sancionA sancionB : Nat) : Nat := min sancionA sancionB

theorem menos_rigurosa (a b : Nat) : sancionAplicable a b ≤ a ∧ sancionAplicable a b ≤ b :=
  ⟨Nat.min_le_left a b, Nat.min_le_right a b⟩

/-- El orden de las dos leyes no cambia cuál se aplica. -/
theorem orden_irrelevante (a b : Nat) : sancionAplicable a b = sancionAplicable b a :=
  Nat.min_comm a b

example : sancionAplicable 3 5 = 3 := by decide

/-- Art. 76, numeral 7, letra i: "Nadie podrá ser juzgado más de una vez por la misma causa y
materia." -/
def puedeJuzgarseDeNuevo (yaJuzgadoPorLaMismaCausa : Bool) : Bool := !yaJuzgadoPorLaMismaCausa

theorem non_bis_in_idem : puedeJuzgarseDeNuevo true = false := rfl

/-- Art. 76, numeral 7, letra l: "Los actos administrativos, resoluciones o fallos que no se
encuentren debidamente motivados se considerarán nulos." -/
def esNulo (motivado : Bool) : Bool := !motivado

theorem sin_motivacion_es_nulo : esNulo false = true := rfl

/-! ## Arts. 42, 51 y 91: asistencia humanitaria, privados de libertad y acceso a la información -/

/-- Art. 42: "Las niñas, niños, adolescentes, mujeres embarazadas, madres con hijas o hijos
menores, personas adultas mayores y personas con discapacidad recibirán asistencia humanitaria
preferente y especializada". -/
inductive GrupoAsistencia where
  | ninezYAdolescencia
  | embarazada
  | madreConHijosMenores
  | adultoMayor
  | discapacidad
  | otro
  deriving Repr, DecidableEq

def asistenciaPreferente : GrupoAsistencia → Bool
  | .otro => false
  | _ => true

theorem otro_grupo_sin_preferencia : asistenciaPreferente .otro = false := rfl

/-- Art. 51, numeral 1: "No ser sometidas a aislamiento como sanción disciplinaria." -/
def aislamientoDisciplinarioPermitido : Bool := false

theorem sin_aislamiento_disciplinario : aislamientoDisciplinarioPermitido = false := rfl

/-- Art. 51, numeral 6: tratamiento preferente para mujeres embarazadas o en lactancia,
adolescentes, personas adultas mayores, enfermas o con discapacidad. -/
def tratamientoPreferenteEnCarcel (embarazadaOLactancia adolescente adultoMayorOEnfermaODiscapacidad : Bool) : Bool :=
  embarazadaOLactancia || adolescente || adultoMayorOEnfermaODiscapacidad

theorem sin_grupo_sin_preferencia : tratamientoPreferenteEnCarcel false false false = false := rfl

/-- Art. 91: "El carácter reservado de la información deberá ser declarado con anterioridad a la
petición, por autoridad competente y de acuerdo con la ley." -/
def reservaOponible (declaradaAntesDeLaPeticion porAutoridadCompetente : Bool) : Bool :=
  declaradaAntesDeLaPeticion && porAutoridadCompetente

theorem reserva_no_declarada_no_es_oponible (c : Bool) : reservaOponible false c = false := rfl

example : reservaOponible true true = true := by decide

end LeyesEcuador.Constitucion
