"""Stream both module bodies and dependency order for a fresh Lean check."""
from pathlib import Path
import sys


def combined(files):
    imports, body = [], []
    for name in files:
        lines = (Path(__file__).resolve().parent / name).read_text("utf-8").splitlines()
        while lines and lines[0].startswith("import "):
            line = lines.pop(0)
            if line != "import Limits" and line not in imports:
                imports.append(line)
        body.extend(["", "-- " + name, ""] + lines + ["end"])
    return "\n".join(imports + body) + "\n"


if __name__ == "__main__":
    sys.stdout.buffer.write(combined(["Limits.lean", "IID.lean"]).encode("utf-8"))
