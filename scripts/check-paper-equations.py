#!/usr/bin/env python3
"""Compare math in both manuscripts with its reviewed, scoped Lean/source concordance.

Run with --list FILE to inspect math and line numbers when reviewing a change.
There is intentionally no operation that blesses changed mathematics.
"""
import argparse
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
PAPER = ROOT / "papers/cognitive-systems"
ENTRIES = ("proof-notes.tex", "technical-supplement.tex")
MATH_ENV = r"(?:align(?:at)?|aligned(?:at)?|equation|gather|multline|flalign|eqnarray|displaymath|math)\*?"
TOKENS = re.compile(
    r"\\\\|\\[%$]|%[^\n]*|\\input\s*\{([^{}]+)\}|\$\$|\$|\\[()[\]]"
    r"|\\(?:begin|end)\{" + MATH_ENV + r"\}|\\(?:ensuremath|include|subfile)\b"
)
RELATION = re.compile(r"[=<>]|\\(?:leq?|geq?|neq?|approx|sim|iff|equiv|propto|simeq|Longleftrightarrow|Longrightarrow)(?![A-Za-z])")
DECL = re.compile(r"^(?:(?:noncomputable|protected) )?(?:theorem|def|abbrev|structure) (\w+)", re.M)


def check_displacement_symbol(path, line, formula):
    # Check both generated equation bodies and handwritten mathematics.
    # TeX commands such as \Delta and initials in the bibliography are unrelated.
    if re.search(r"(?<![A-Za-z\\])D(?![A-Za-z])", formula):
        raise ValueError(f"{path}:{line}: retired displacement symbol D in {formula!r}. "
                         "Use Δa for cognitive displacement (in arcs).")


def normalized(s):
    return " ".join(s.split())


def scan(path):
    source = path.read_text()
    start = None
    pieces = []
    children = []
    for match in TOKENS.finditer(source):
        token = match[0]
        line = source.count("\n", 0, match.start()) + 1
        if token.startswith("%") or token in (r"\\", r"\%", r"\$"):
            continue
        if match[1]:
            if start is not None:
                raise ValueError(f"{path}:{line}: input inside math requires explicit review")
            child = path.parent / match[1]
            children.append(child if child.suffix else child.with_suffix(".tex"))
        elif token in (r"\ensuremath", r"\include", r"\subfile"):
            raise ValueError(f"{path}:{line}: use a supported math delimiter or literal input")
        elif start is None:
            if token.startswith(r"\end") or token in (r"\)", r"\]"):
                raise ValueError(f"{path}:{line}: unexpected closing delimiter")
            closer = {r"\(": r"\)", r"\[": r"\]"}.get(token, token.replace("begin", "end"))
            start = match.end(), line, closer
        elif token == start[2]:
            formula = re.sub(r"(?<!\\)%[^\n]*", "", source[start[0]:match.start()])
            pieces.append((start[1], normalized(formula)))
            start = None
        elif token.startswith(r"\begin{aligned") or token.startswith(r"\end{aligned"):
            continue
        else:
            raise ValueError(f"{path}:{line}: mismatched math delimiter {token}")
    if start is not None:
        raise ValueError(f"{path}:{start[1]}: unclosed math")
    # Numeric table cells in worked examples often have no TeX math delimiters.
    for table in re.finditer(r"\\begin\{tabular\}.*?\\end\{tabular\}", source, re.S):
        for row in re.finditer(r"^([^\n]*&[^\n]*?)(?:\\\\|$)", table[0], re.M):
            if re.search(r"&\s*\$?(?:\\sim\s+)?[-+]?\d", row[1]):
                line = source.count("\n", 0, table.start() + row.start()) + 1
                pieces.append((line, "table | " + normalized(row[1])))
    return sorted(pieces, key=lambda p: p[0]), children


def load_map(path, declarations, audited, namespace="Manuscript"):
    entries = []
    basis = None
    for i, line in enumerate(path.read_text().splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        if line.startswith("@"):
            category, *refs = line[1:].split()
            if category not in ("law", "definition", "premise", "deduction", "example", "source", "notation") or not refs:
                raise ValueError(f"{path}:{i}: supply a category and its basis")
            for ref in refs:
                if ref.startswith(("https://", "papers/cognitive-systems/evidence/")):
                    if category not in ("source", "premise", "notation"):
                        raise ValueError(f"{path}:{i}: deduction needs a Lean basis")
                    if ref.startswith("papers/cognitive-systems/evidence/"):
                        name, _, key = ref.partition("#")
                        evidence = ROOT / name
                        if not evidence.is_file():
                            raise ValueError(f"{path}:{i}: missing evidence {ref}")
                        if key and name == "papers/cognitive-systems/evidence/published-values.json":
                            studies = json.loads(evidence.read_text())["studies"]
                            if key not in {study["id"] for study in studies}:
                                raise ValueError(f"{path}:{i}: missing source record {ref}")
                elif ref not in declarations:
                    raise ValueError(f"{path}:{i}: unknown Lean basis {ref}")
            if category == "source" and not any(ref.startswith(("https://", "papers/cognitive-systems/evidence/")) for ref in refs):
                raise ValueError(f"{path}:{i}: supply the source of the reported quantity")
            if category in ("deduction", "example") and not any(ref in audited for ref in refs):
                raise ValueError(f"{path}:{i}: no audited theorem for {category}")
            basis = line
        else:
            if not basis:
                raise ValueError(f"{path}:{i}: missing basis")
            if not line.startswith("table |") and RELATION.search(line) and category not in ("source", "premise"):
                raise ValueError(f"{path}:{i}: write the derived relation in algebra.txt")
            formal = set(re.findall(r"\\([A-Za-z]+)", line))
            for name in formal:
                declaration = f"{namespace}.{name}"
                if declaration in declarations and declaration not in refs:
                    raise ValueError(f"{path}:{i}: this expression requires {declaration}")
            entries.append(line)
    return entries


def lean_declarations(path):
    """Resolve the dotted and nested namespaces used by the project modules."""
    scopes = []
    for line in path.read_text().splitlines():
        match = re.fullmatch(r"namespace ([\w.]+)", line)
        if match:
            scopes.append(match[1])
            continue
        if scopes and line == "end " + scopes[-1]:
            scopes.pop()
            continue
        decl = DECL.match(line)
        if decl:
            ns = ".".join(scopes).removeprefix("Proof.") or path.stem
            yield f"{ns}.{decl[1]}", line.startswith("theorem ")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", type=Path, metavar="MANUSCRIPT")
    args = parser.parse_args()
    if args.list:
        for line, formula in scan(args.list)[0]:
            print(f"{line:3} {formula}")
        return
    files = sorted((ROOT / "Proof").rglob("*.lean"))
    entries = [entry for p in files for entry in lean_declarations(p)]
    declarations = {name for name, _ in entries}
    audited = set(re.findall(r"^#print axioms Proof\.(\S+)$", (ROOT / "Proof/Audit.lean").read_text(), re.M))
    theorems = {name for name, is_theorem in entries if is_theorem}
    if theorems != audited:
        raise ValueError(f"update the axiom audit: {sorted(theorems ^ audited)}")
    for name, entries, namespace in [
        ("cognitive-systems", ENTRIES, "Manuscript"),
        ("deriving-ai-01", ("main.tex",), "DerivingAIEquations"),
    ]:
        check_publication(ROOT / "papers" / name, entries, namespace, declarations, audited)


def check_publication(PAPER, ENTRIES, namespace, declarations, audited):
    todo = [PAPER / name for name in ENTRIES]
    seen = set()
    total = 0
    generated = set(re.findall(r"^theorem (\w+)", (ROOT / "Proof" / (namespace + ".lean")).read_text(), re.M))
    algebra = PAPER / "checked-algebra.tex"
    for line, body in enumerate(algebra.read_text().splitlines(), 1):
        if body.startswith(r"\newcommand"):
            check_displacement_symbol(algebra, line, body)
    used = set()
    while todo:
        path = todo.pop()
        if path in seen:
            continue
        seen.add(path)
        pieces, children = scan(path)
        ledger = PAPER / "equations" / path.relative_to(PAPER).with_suffix(".map")
        source_displays = set()
        if ledger.exists():
            category = None
            for record in ledger.read_text().splitlines():
                if record.startswith("@"):
                    category = record.split()[0]
                elif category == "@source" and record and not record.startswith("#"):
                    source_displays.add(record)
        # Every display must come from a checked expression. Also validate the
        # inline uses in the concordance, including the five port-table rows.
        text = re.sub(r"(?<!\\)%[^\n]*", "", path.read_text())
        for display in re.finditer(r"(?<!\\)\\\[(.*?)\\\]|\$\$(.*?)\$\$|\\begin\{(" + MATH_ENV + r")\}(.*?)\\end\{\3\}", text, re.S):
            body = display[1] or display[2] or display[4] or ""
            if normalized(body) not in source_displays and not re.fullmatch(r"\s*(?:\\boxed\{)?\\(" + "|".join(sorted(generated)) + r")\}?\s*[.,]?\s*", body):
                raise ValueError(f"{path}: write displayed math in papers/cognitive-systems/equations/algebra.txt: {body.strip()}")
        for line, formula in pieces:
            check_displacement_symbol(path, line, formula)
            used.update(set(re.findall(r"\\([A-Za-z]+)", formula)) & generated)
        todo.extend(children)
        ledger = PAPER / "equations" / path.relative_to(PAPER).with_suffix(".map")
        if not pieces and not ledger.exists():
            continue
        expected = load_map(ledger, declarations, audited, namespace)
        actual = [formula for _, formula in pieces]
        if actual != expected:
            from difflib import SequenceMatcher
            for op, a, b, c, d in SequenceMatcher(None, expected, actual, autojunk=False).get_opcodes():
                if op != "equal":
                    where = pieces[min(c, len(pieces)-1)][0] if pieces else 1
                    raise ValueError(f"{path}:{where}: unreviewed mathematics\n"
                                     f"  recorded: {expected[a:b]}\n  manuscript: {actual[c:d]}\n"
                                     f"  Check the statement and its assumptions in Lean, then edit {ledger.name}.")
        total += len(pieces)
    stale = [p for p in (PAPER / "equations").rglob("*.map")
             if PAPER / p.relative_to(PAPER / "equations").with_suffix(".tex") not in seen]
    if used != generated:
        raise ValueError(f"unused typeset equation(s): {sorted(generated - used)}")
    if stale:
        raise ValueError(f"orphan equation records: {stale}")
    print(f"{PAPER.name}: equation concordance covers {total} math occurrences and numeric rows.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as error:
        sys.exit(str(error))
