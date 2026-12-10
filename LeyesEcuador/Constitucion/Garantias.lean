import LeyesEcuador.Basico

/-!
# Garantías jurisdiccionales (Constitución, Arts. 86 y 89)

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

end LeyesEcuador.Constitucion
