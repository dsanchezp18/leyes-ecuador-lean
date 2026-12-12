# ============================================================
# Pruebas del índice laboral sin PDF ni cambios al registro del proyecto.
# Ejecutar con python -m unittest discover -s scripts
# ============================================================
import csv
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path


class LaborLedgerTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        project = Path(__file__).resolve().parent.parent
        self.script = root / "scripts/cobertura_codigo_trabajo.py"
        self.script.parent.mkdir()
        shutil.copyfile(project / "scripts" / self.script.name, self.script)
        self.ledger = root / "data/cobertura-codigo-trabajo.csv"
        self.ledger.parent.mkdir()
        (self.ledger.parent / "verificacion-citas.csv").write_text(
            "archivo,linea,norma,cita\n", encoding="utf-8"
        )
        with (project / "data" / self.ledger.name).open(encoding="utf-8") as handle:
            self.ids = [row["articulo"] for row in csv.DictReader(handle)]

    def check(self, ids):
        # Aislar la numeración de los controles de citas y archivos.
        with self.ledger.open("w", newline="", encoding="utf-8") as handle:
            writer = csv.writer(handle)
            writer.writerow(["articulo", "estado", "archivo", "nota"])
            writer.writerows([article, "sin_regla", "", ""] for article in ids)
        runpy.run_path(str(self.script))

    def expect_error(self, ids, expected):
        with (
            self.assertLogs("cobertura_codigo_trabajo", level="ERROR") as logs,
            self.assertRaises(SystemExit) as error,
        ):
            self.check(ids)
        self.assertEqual(error.exception.code, 1)
        self.assertIn(expected, " ".join(logs.output))

    def test_indice_completo_es_repetible(self):
        self.check(self.ids)
        first = self.ledger.read_bytes()
        runpy.run_path(str(self.script))
        self.assertEqual(self.ledger.read_bytes(), first)

    def test_no_acepta_huecos_incluso_si_falta_el_ultimo(self):
        for article in ["1", "24", "152.3", "innumerado-tras-156-5", "637"]:
            with self.subTest(article=article):
                ids = self.ids.copy()
                ids.remove(article)
                self.expect_error(ids, article)

    def test_rechaza_duplicado_y_sustitucion_con_el_mismo_total(self):
        self.expect_error([*self.ids, "637"], "637")
        ids = self.ids.copy()
        ids[ids.index("152.2")] = "152.1"
        self.expect_error(ids, "152.2")

    def test_rechaza_innumerado_mal_ubicado(self):
        ids = self.ids.copy()
        i = ids.index("innumerado-tras-16-1")
        ids[i], ids[i + 1] = ids[i + 1], ids[i]
        self.expect_error(ids, "innumerado-tras-16-1")

    def test_rechaza_registro_vacio(self):
        self.expect_error([], "1")
