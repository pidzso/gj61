# Mutation tests. Run from the root of the Lake project:
#   python R/gj61/gen/mutate.py
# Each test changes one place of a file in a copy, compiles the copy with
# "lake env lean" and expects the proof to break. The copy is removed afterwards.
import pathlib
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent.parent
TESTS = [
    ("EightPoints.lean", "a point moved so that three points are on a line",
     "(8, 11)", "(8, 12)", "example8_spec"),
    ("EightPoints.lean", "a point moved so that one line separates three pairs",
     "(4, 12)", "(4, 6)", "example8_spec"),
    ("EightPoints.lean", "the last pair of the second alternative replaced",
     "Separates m' k' (q 6) (q 7)", "Separates m' k' (q 5) (q 7)", "eight_points"),
    ("LowerCount.lean", "even replaced by odd in the bound c + 2",
     "(Even c \u2192 c + 2 \u2264 m) := by", "(Odd c \u2192 c + 2 \u2264 m) := by", "parity_lower"),
    ("LowerCount.lean", "c + 1 replaced by c + 2 in the count",
     "Even (crossing v).card \u2227 c + 1 \u2264", "Even (crossing v).card \u2227 c + 2 \u2264",
     "crossing_count"),
    ("LowerCount.lean", "a vertex of the polygon of Figure 1 moved",
     "(10, 15)", "(10, 16)", "fig1_spec"),
    ("EightPoints.lean", "the bend of the path moved between the third and the fourth point",
     "m \u2260 m' \u2227 (q 3).1 < X \u2227 X < (q 4).1 \u2227\n    Continuous",
     "m \u2260 m' \u2227 (q 2).1 < X \u2227 X < (q 3).1 \u2227\n    Continuous",
     "eight_points_path"),
    ("Counts.lean", "107 replaced by 108 in the range of T",
     "T < 107 \u2192 (T +", "T < 108 \u2192 (T +", "T_least"),
    ("Counts.lean", "24 replaced by 23 in the bound of Theorem C",
     "n + 20 - (n - 16) / 5 < 4 / 5 * n + 24", "n + 20 - (n - 16) / 5 < 4 / 5 * n + 23",
     "thmC_count"),
]


def main():
    bad = 0
    mutant = HERE / "Mutant.lean"
    for name, what, old, new, theorem in TESTS:
        text = (HERE / name).read_text(encoding="utf-8")
        if text.count(old) != 1:
            print(f"{name}: {what}: the text occurs {text.count(old)} times, FAIL")
            bad += 1
            continue
        try:
            mutant.write_text(text.replace(old, new), encoding="utf-8")
            run = subprocess.run(["lake", "env", "lean", str(mutant)],
                                 capture_output=True, text=True, encoding="utf-8")
        finally:
            mutant.unlink(missing_ok=True)
        out = run.stdout + run.stderr
        errors = out.count("error:")
        broken = any(theorem + "'" in line and "sorryAx" in line for line in out.splitlines())
        ok = run.returncode != 0 and errors > 0 and broken
        bad += not ok
        print(f"{name}: {what}: exit {run.returncode}, {errors} errors, "
              f"{theorem} uses sorryAx: {broken}, {'broken as expected' if ok else 'FAIL'}")
    print("all mutations broke the proofs" if bad == 0 else f"{bad} tests FAILED")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
