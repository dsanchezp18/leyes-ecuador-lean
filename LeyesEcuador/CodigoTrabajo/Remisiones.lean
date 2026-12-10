/-!
# Estructura y remisiones del Código del Trabajo (codificación de 2005)

Generado por `scripts/verificar_remisiones.py` a partir del R.O.-S. 167,
16-XII-2005. No editar a mano.

Chequeos de la página "Ecuador legislation MCP":

* Chequeo 2: toda remisión interna apunta a un artículo que existe.
* Chequeo 1: qué artículos mencionan normas que estaban derogadas en una fecha.

Las fechas son números `AAAAMMDD`.
-/

namespace LeyesEcuador.CodigoTrabajo.Remisiones

/-- La codificación de 2005 tiene los artículos 1 a 637, sin huecos
ni duplicados. -/
def ultimoArticulo : Nat := 637

def existe (n : Nat) : Bool := 1 ≤ n && n ≤ ultimoArticulo

/-- Remisiones internas (artículo de origen, artículo citado). -/
def remisionesInternas : List (Nat × Nat) :=
  [(20, 18), (42, 38), (42, 122), (52, 628), (55, 47), (55, 49), (56, 52), (60, 55), (62, 52), (66, 93), (67, 65), (68, 52), (71, 95), (72, 74), (76, 71), (81, 117), (90, 42), (93, 65), (105, 628), (106, 633), (107, 97), (111, 95), (114, 112), (123, 122), (140, 138), (147, 134), (148, 628), (154, 14), (154, 172), (156, 148), (156, 628), (162, 42), (162, 45), (164, 161), (169, 172), (169, 173), (170, 169), (173, 52), (174, 14), (174, 153), (176, 179), (180, 14), (180, 14), (180, 172), (180, 173), (182, 172), (183, 172), (183, 173), (187, 172), (188, 185), (189, 181), (191, 187), (191, 188), (191, 173), (193, 185), (193, 188), (196, 95), (202, 200), (211, 200), (218, 216), (225, 474), (230, 476), (230, 477), (230, 478), (246, 40), (248, 233), (250, 169), (254, 256), (258, 252), (259, 252), (280, 126), (282, 279), (283, 276), (291, 286), (301, 294), (301, 40), (304, 302), (307, 10), (307, 316), (323, 82), (329, 172), (350, 353), (367, 369), (367, 370), (367, 371), (367, 372), (367, 373), (372, 374), (372, 385), (372, 398), (376, 363), (382, 369), (382, 377), (382, 379), (385, 374), (390, 95), (409, 406), (409, 539), (412, 628), (430, 365), (435, 628), (452, 172), (454, 452), (455, 452), (459, 452), (459, 447), (459, 456), (459, 447), (464, 459), (470, 476), (471, 497), (489, 469), (489, 502), (492, 628), (497, 472), (497, 479), (497, 488), (503, 172), (504, 497), (505, 499), (505, 500), (505, 501), (506, 498), (507, 513), (508, 514), (508, 514), (509, 503), (516, 172), (520, 628), (545, 542), (584, 609), (584, 610), (589, 621), (598, 405), (598, 406), (598, 407), (598, 409), (621, 172), (621, 173), (623, 621), (624, 184)]

def remisionesRotas : List (Nat × Nat) :=
  remisionesInternas.filter (fun r => !existe r.2)

/-- Chequeo 2: ninguna remisión interna de 2005 apunta a un artículo que no
existe. -/
theorem sin_remisiones_rotas : remisionesRotas = [] := by decide

/-- Normas que el Código menciona y que hoy están derogadas. -/
inductive NormaDerogada where
  /-- Constitución Política de la República (1998). Derogada por Constitución de la República, R.O. 449. -/
  | constitucion1998
  /-- Ley Orgánica de la Función Judicial. Derogada por Código Orgánico de la Función Judicial, R.O.-S. 544. -/
  | leyFuncionJudicial
  /-- Ley Orgánica de Servicio Civil y Carrera Administrativa (LOSCCA). Derogada por Ley Orgánica del Servicio Público, R.O.-S. 294. -/
  | loscca
  /-- Código Penal. Derogada por Código Orgánico Integral Penal, R.O.-S. 180. -/
  | codigoPenal
  /-- Ley de Régimen Monetario y Banco del Estado. Derogada por Código Orgánico Monetario y Financiero, R.O.-S. 332. -/
  | leyRegimenMonetario
  /-- Código de Procedimiento Civil. Derogada por Código Orgánico General de Procesos, R.O.-S. 506. -/
  | codigoProcedimientoCivil
  /-- Ley de Casación. Derogada por Código Orgánico General de Procesos, R.O.-S. 506. -/
  | leyCasacion
  deriving Repr, DecidableEq

/-- Fecha de publicación de la norma que derogó a cada una. -/
def fechaDerogacion : NormaDerogada → Nat
  | .constitucion1998 => 20081020
  | .leyFuncionJudicial => 20090309
  | .loscca => 20101006
  | .codigoPenal => 20140210
  | .leyRegimenMonetario => 20140912
  | .codigoProcedimientoCivil => 20150522
  | .leyCasacion => 20150522

/-- Menciones en el texto de 2005 (artículo, norma). -/
def menciones : List (Nat × NormaDerogada) :=
  [(445, .constitucion1998), (514, .constitucion1998), (585, .constitucion1998), (637, .constitucion1998), (484, .leyFuncionJudicial), (565, .leyFuncionJudicial), (569, .leyFuncionJudicial), (97, .loscca), (118, .loscca), (536, .codigoPenal), (131, .leyRegimenMonetario), (491, .codigoProcedimientoCivil), (576, .codigoProcedimientoCivil), (583, .codigoProcedimientoCivil), (605, .codigoProcedimientoCivil), (630, .codigoProcedimientoCivil), (634, .codigoProcedimientoCivil), (637, .codigoProcedimientoCivil), (584, .leyCasacion)]

/-- Menciones a normas ya derogadas en la fecha `f`. -/
def mencionesDerogadas (f : Nat) : List (Nat × NormaDerogada) :=
  menciones.filter (fun m => fechaDerogacion m.2 ≤ f)

/-- Chequeo 1 al codificar: en diciembre de 2005 ninguna de estas normas
estaba derogada. -/
theorem limpio_al_codificar : mencionesDerogadas 20051216 = [] := by decide

/-- Chequeo 1 hoy: las 19 menciones apuntan a normas derogadas. Cuáles
siguen en el texto vigente está en `data/fallas/codigo-trabajo.csv`. -/
theorem derogadas_hoy : mencionesDerogadas 20261209 = menciones := by decide

end LeyesEcuador.CodigoTrabajo.Remisiones
