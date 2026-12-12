# ============================================================
# Pruebas de integridad del registro de cobertura constitucional.
# Ejecutar con python -m unittest discover -s scripts
# ============================================================
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class CoverageTests(unittest.TestCase):
    def test_ledger_y_modulo(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            script = root / "scripts/cobertura_constitucion.py"
            script.parent.mkdir()
            shutil.copyfile(Path(__file__).with_name(script.name), script)
            shutil.copyfile(
                Path(__file__).with_name("articulos_citas.py"),
                script.with_name("articulos_citas.py"),
            )
            modules = root / "LeyesEcuador/Constitucion"
            modules.mkdir(parents=True)
            quote = "una frase de cinco palabras"
            source = modules / "A.lean"
            source.write_text(f'/-- Art. 1. "{quote}" -/', encoding="utf-8")
            (modules / "B.lean").touch()
            data = root / "data"
            data.mkdir()
            (data / "verificacion-citas.csv").write_text(
                "norma,archivo,en_vigente,en_articulo_citado,articulos_citados,articulo_encontrado,linea,cita\n"
                f"constitucion-2008,A.lean,sí,sí,1,1 2,1,{quote}\n",
                encoding="utf-8",
            )
            baseline = "articulo,estado,archivo\n1,formalizado,A.lean\n" + "".join(
                f"{n},sin_regla,\n" for n in range(2, 445)
            )
            cases = {
                "intacto": (baseline, 0),
                "falta 92": (baseline.replace("\n92,sin_regla,\n", "\n"), 1),
                "repetido": (baseline.replace("\n92,", "\n91,"), 1),
                "estado inválido": (baseline.replace("sin_regla", "error", 1), 1),
                "módulo equivocado": (baseline.replace("A.lean", "B.lean"), 1),
                "texto repetido sin cita al 2": (
                    baseline.replace("\n2,sin_regla,", "\n2,formalizado,A.lean"),
                    1,
                ),
            }
            for name, (content, expected) in cases.items():
                with self.subTest(case=name):
                    (data / "cobertura-constitucion.csv").write_text(
                        content, encoding="utf-8"
                    )
                    run = subprocess.run(
                        [sys.executable, str(script)],
                        check=False,
                        capture_output=True,
                        text=True,
                    )
                    self.assertNotIn("Traceback", run.stderr)
                    self.assertEqual(run.returncode, expected, run.stderr)

            (data / "cobertura-constitucion.csv").write_text(baseline, encoding="utf-8")
            for changed in (
                f'/-- Art. 2. "{quote}" -/',
                '/-- Art. 1. "una frase con otra palabra" -/',
                "",
            ):
                with self.subTest(comentario=changed):
                    source.write_text(changed, encoding="utf-8")
                    run = subprocess.run(
                        [sys.executable, str(script)],
                        check=False,
                        capture_output=True,
                        text=True,
                    )
                    self.assertEqual(run.returncode, 1, run.stderr)
                    self.assertIn("fuera del texto citado", run.stderr)
