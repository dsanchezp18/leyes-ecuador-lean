# ============================================================
# Pruebas de mutar_citas.py con artículos ficticios y sin archivos PDF.
# Ejecutar con python -m unittest discover -s scripts
# ============================================================
import csv
import runpy
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


class MutationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        self.scripts = root / "scripts"
        self.scripts.mkdir()
        for script in ("comparar_citas.py", "mutar_citas.py"):
            shutil.copyfile(Path(__file__).with_name(script), self.scripts / script)
        self.data = root / "data"
        texts = self.data / "texto"
        texts.mkdir(parents=True)
        for name in ("constitucion-2008", "codigo-trabajo"):
            (texts / f"{name}.txt").write_text("", encoding="utf-8")
        self.source = root / "LeyesEcuador" / "Constitucion" / "Caso.lean"
        self.source.parent.mkdir(parents=True)
        self.output = self.data / "mutacion-citas.csv"
        self.quote = "una frase ficticia de cinco palabras"
        self.source.write_text(f'/-- Art. 1. "{self.quote}" -/', encoding="utf-8")
        self.text = f"Art. 1.- {self.quote} Art. 2.- otro texto Art. 3.- fin"

    def run_script(self, script="mutar_citas.py"):
        with patch("subprocess.run") as extract:
            extract.return_value.stdout = self.text.encode()
            runpy.run_path(str(self.scripts / script))

    def article_mutations(self):
        self.run_script()
        with self.output.open(encoding="utf-8") as handle:
            return [
                (row["mutacion"], row["detectada"])
                for row in csv.DictReader(handle)
                if row["operador"] == "otro_articulo"
            ]

    def test_una_frase_compartida_sobrevive_y_una_exclusiva_no(self):
        for shared in (True, False):
            with self.subTest(shared=shared):
                self.text = f"Art. 1.- {self.quote} Art. 2.- "
                self.text += self.quote if shared else "otro texto"
                self.source.write_text(
                    f'/-- Art. 1. "{self.quote}" -/', encoding="utf-8"
                )
                self.assertEqual(
                    self.article_mutations(), [("2", "no" if shared else "sí")]
                )
                # Comprobar el resultado con el comentario alterado en el verificador real.
                self.source.write_text(
                    f'/-- Art. 2. "{self.quote}" -/', encoding="utf-8"
                )
                try:
                    self.run_script("comparar_citas.py")
                except SystemExit as error:
                    self.assertFalse(shared)
                    self.assertEqual(error.code, 1)
                with (self.data / "verificacion-citas.csv").open(
                    encoding="utf-8"
                ) as handle:
                    (row,) = csv.DictReader(handle)
                self.assertEqual(row["en_articulo_citado"], "sí" if shared else "no")

    def test_ultimo_articulo_vuelve_al_primero(self):
        self.text = f"Art. 1.- inicio Art. 2.- {self.quote}"
        self.source.write_text(f'/-- Art. 2. "{self.quote}" -/', encoding="utf-8")
        self.assertEqual(self.article_mutations(), [("1", "sí")])

    def test_omite_articulos_ya_citados_y_no_inventa_destinos(self):
        self.source.write_text(f'/-- Arts. 1 y 2. "{self.quote}" -/', encoding="utf-8")
        self.assertEqual(self.article_mutations(), [("3", "sí")])
        self.text = f"Art. 1.- {self.quote} Art. 2.- otro texto"
        self.assertEqual(self.article_mutations(), [])

    def test_repetir_con_temporal_incompleto_conserva_el_informe(self):
        self.run_script()
        expected = self.output.read_bytes()
        original = self.output.stat()
        stale = self.output.with_suffix(".csv.tmp")
        stale.write_bytes(b"interrumpido")
        self.run_script()
        self.assertEqual(self.output.read_bytes(), expected)
        self.assertEqual(self.output.stat().st_mtime_ns, original.st_mtime_ns)
        self.assertFalse(stale.exists())

    def test_si_falla_la_publicacion_puede_reintentarse(self):
        self.output.write_bytes(b"anterior")
        with (
            patch.object(Path, "replace", side_effect=OSError("fallo simulado")),
            self.assertRaises(OSError),
        ):
            self.run_script()
        self.assertEqual(self.output.read_bytes(), b"anterior")
        self.assertEqual(self.article_mutations(), [("2", "sí")])
        self.assertFalse(self.output.with_suffix(".csv.tmp").exists())

    def test_no_reemplaza_el_informe_si_faltan_las_citas(self):
        self.output.write_bytes(b"anterior")
        self.source.write_text("", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "No se generaron mutaciones"):
            self.run_script()
        self.assertEqual(self.output.read_bytes(), b"anterior")
