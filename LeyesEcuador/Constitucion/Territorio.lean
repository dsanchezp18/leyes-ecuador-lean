import LeyesEcuador.Basico

/-!
# Organización territorial (Constitución, Arts. 243, 244, 251, 252 y 253)

Autor: Daniel Sánchez

Cuándo pueden formarse mancomunidades y regiones autónomas, cuánto duran los
consejos regionales, y quién preside los consejos provinciales y los concejos
cantonales con voto dirimente.
-/

namespace LeyesEcuador.Constitucion

/-- Art. 243: "Dos o más regiones, provincias, cantones o parroquias contiguas
podrán agruparse y formar mancomunidades". -/
def puedeMancomunarse (unidadesContiguas : Nat) : Bool := 2 ≤ unidadesContiguas

example : puedeMancomunarse 1 = false := by decide
example : puedeMancomunarse 2 = true := by decide

/-- Art. 244: "Dos o más provincias con continuidad territorial, superficie regional
mayor a veinte mil kilómetros cuadrados y un número de habitantes que en conjunto
sea superior al cinco por ciento de la población nacional, formarán regiones
autónomas de acuerdo con la ley." La superficie es estrictamente mayor, y el
cinco por ciento es estrictamente menor que la población de la región. -/
def puedeFormarRegion (provincias superficieKm2 habitantes poblacionNacional : Nat)
    (continuidad : Bool) : Bool :=
  2 ≤ provincias && continuidad && 20000 < superficieKm2
    && poblacionNacional < 20 * habitantes

theorem una_provincia_no_forma_region (s h n : Nat) (c : Bool) :
    puedeFormarRegion 1 s h n c = false := by
  simp [puedeFormarRegion]

example : puedeFormarRegion 2 20000 800001 16000000 true = false := by decide
example : puedeFormarRegion 2 20001 800001 16000000 true = true := by decide
example : puedeFormarRegion 2 20001 800000 16000000 true = false := by decide

/-- Art. 251: los consejeros regionales se eligen "por un período de cuatro años". -/
def aniosConsejoRegional : Nat := 4

/-- Art. 252: "La prefecta o prefecto será la máxima autoridad administrativa, que
presidirá el Consejo con voto dirimente". Art. 253: "y lo presidirá con voto
dirimente". Art. 251: el gobernador regional "lo presidirá y tendrá voto dirimente".
El voto dirimente solo se usa en los empates. -/
def resuelveConDirimente (votosSi votosNo : Nat) (votoDeQuienPreside : Bool) : Bool :=
  if votosSi = votosNo then votoDeQuienPreside else decide (votosNo < votosSi)

/-- En un empate decide quien preside. -/
theorem empate_decide_quien_preside (votos : Nat) (voto : Bool) :
    resuelveConDirimente votos votos voto = voto := by
  simp [resuelveConDirimente]

example : resuelveConDirimente 4 4 true = true := by decide
example : resuelveConDirimente 4 4 false = false := by decide
example : resuelveConDirimente 5 4 false = true := by decide

end LeyesEcuador.Constitucion
