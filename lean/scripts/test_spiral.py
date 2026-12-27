"""Known witnesses, direct starts and refusal cases for scripts/spiral.py.

Run with python3 -B scripts/test_spiral.py from a checkout with the public data.
The search control walks only the known nine-square board.
"""

import copy
import sys
import unittest

import spiral

sys.path.insert(0, str(spiral.ROOT / "tools"))
import fold


class CertificateTest(unittest.TestCase):
    def setUp(self):
        self.catalog = spiral.ROOT / "data/boards.json"
        self.nine = self.cert(9)
        self.north, _ = spiral.start_and_certificate(self.nine, None, self.catalog)

    @staticmethod
    def cert(n):
        return spiral.read_json(spiral.ROOT / f"data/certificates/{n}.json")

    def test_examples(self):
        for n in range(9, 13):
            with self.subTest(n=n):
                b, c = spiral.start_and_certificate(self.cert(n), None, self.catalog)
                spiral.validate(b, c, fold)
                self.assertEqual(len(b["black"]), n)
                output = spiral.render(b["black"], c, "board_demo")
                self.assertIn(f"board_demo.card = {n}", output)
                self.assertIn("open LangtonAnt", output)
                self.assertIn("namespace MyAnt\n", output)
                self.assertIn("end MyAnt\n", output)
                self.assertNotIn("namespace LangtonAnt", output)
                self.assertIn("Spiral.not_eventuallyPeriodic_toFinset", output)
                self.assertEqual(output.count("Spiral.letters"), len(c["segments"]))
                self.assertEqual(output.count("decide +kernel"), 2)

    def test_list_search(self):
        xs = [list(z) for z in self.north["black"]]
        board, cert = spiral.start_and_certificate(xs, None, self.catalog)
        self.assertIsNone(cert)
        self.assertEqual(board, self.north)
        cert, _ = fold.search(board, limit=40_000)
        spiral.validate(board, cert, fold)

    def test_other_wall(self):
        for key in ("wall", "WALL", "V"):
            with self.assertRaisesRegex(ValueError, "unsupported wall"):
                spiral.start_and_certificate(dict(self.nine, **{key: "R" * 32}), None, self.catalog)
        displaced = dict(self.nine)
        displaced["from"] += 1
        with self.assertRaisesRegex(ValueError, "unsupported wall"):
            spiral.validate(self.north, displaced, fold)

    def test_corruption(self):
        for word in ("L" * 31, "L" * 38 + "X", spiral.WALL):
            corrupt = copy.deepcopy(self.nine)
            corrupt["segments"][0]["word"] = word
            with self.assertRaises(ValueError):
                spiral.validate(self.north, corrupt, fold)
        corrupt = copy.deepcopy(self.nine)
        corrupt["segments"][1]["word"] = "L" * 37
        with self.assertRaises(fold.Rejected):
            spiral.validate(self.north, corrupt, fold)

    def test_pose(self):
        # The same nine squares with the ant at (2,7) facing east.
        rotated = {"ant": [2, 7], "heading": 1,
                   "black": [[2 + y, 7 - x] for x, y in self.north["black"]]}
        cert = dict(self.nine)
        lo, hi = self.nine["band_y"]
        cert["band_x"] = [lo + 2, hi + 2]
        lo, hi = self.nine["band_x"]
        cert["band_y"] = [8 - hi, 8 - lo]
        board, normal = spiral.start_and_certificate(rotated, cert, self.catalog)
        self.assertEqual(board, self.north)
        self.assertEqual(normal, self.nine)
        spiral.validate(board, normal, fold)

    def test_public_eighteen(self):
        b, c = spiral.start_and_certificate(self.cert(18), None, self.catalog)
        self.assertEqual(c["band_x"], [-7, 11])
        self.assertEqual(c["band_y"], [-11, 7])
        spiral.validate(b, c, fold)

    def test_bad_input(self):
        for raw in ([[0, 0], [0, 0]], [[True, 1]], [[0, 1.0]],
                    {"black": [[0, 1]], "heading": 4}, {"black": [], "id": 9}):
            with self.assertRaises(ValueError):
                spiral.start_and_certificate(raw, None, self.catalog)


if __name__ == "__main__":
    unittest.main(verbosity=2)
