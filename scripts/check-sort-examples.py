"""Run the two printed sorting examples on Apple silicon with Clang and Node."""

import ctypes
import itertools
import json
from pathlib import Path
import platform
import re
import subprocess
import tempfile


def main():
    if (platform.system(), platform.machine()) != ("Darwin", "arm64"):
        raise SystemExit("The printed assembly uses the macOS ARM64 calling convention.")
    paper = Path(__file__).resolve().parents[1] / "papers/cognitive-systems" / "proof-notes.tex"
    section = paper.read_text().split(r"\textbf{Abstraction.}", 1)[1]
    section = section.split(r"\subsubsection*{2. Learning}", 1)[0]
    assembly, javascript = re.findall(r"\\begin\{verbatim\}\n(.*?)\\end\{verbatim\}", section, re.S)

    # The assembly compares bytes of zero-terminated strings. JavaScript compares
    # UTF-16 code units. The two orderings agree on the ASCII names tested here.
    cases = [["Cy", "Ana", "Bo"]]
    alphabet = ["", "A", "Al", "Ana", "Bo", "Cy", "Z", "a"]
    cases.extend(list(xs) for size in range(5) for xs in itertools.product(alphabet, repeat=size))
    program = ("const cases = JSON.parse(require('fs').readFileSync(0, 'utf8'));\n"
               "console.log(JSON.stringify(cases.map(names => {\n" + javascript +
               "\nreturn names;\n})));")
    js = json.loads(subprocess.check_output(["node", "-e", program], input=json.dumps(cases), text=True))
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "sort.s"
        lib = Path(tmp) / "sort.dylib"
        src.write_text(assembly)
        subprocess.run(["clang", "-dynamiclib", str(src), "-o", str(lib)], check=True)
        sort = ctypes.CDLL(str(lib)).sort_names
        sort.argtypes = [ctypes.POINTER(ctypes.c_char_p), ctypes.c_size_t]
        sort.restype = None
        if len(js) != len(cases):
            raise AssertionError("JavaScript returned the wrong number of results")
        for names, actual_js in zip(cases, js):
            encoded = [s.encode("ascii") for s in names]
            arr = (ctypes.c_char_p * len(names))(*encoded)
            sort(arr, len(names))
            actual_asm = [s.decode("ascii") for s in arr]
            if actual_asm != sorted(names) or actual_js != sorted(names):
                raise AssertionError((names, actual_asm, actual_js))
    print(f"Both printed implementations sorted {len(cases)} lists correctly, including {cases[0]}.")


if __name__ == "__main__":
    main()
