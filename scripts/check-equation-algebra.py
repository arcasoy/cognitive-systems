#!/usr/bin/env python3
"""Render equations and check the very same expression trees in Lean.

Each block declares a local dictionary (paper symbol | Lean interpretation).
Only the dictionary assigns meanings. Fractions, products, comparisons and
chained equalities are rendered and proved from one parse tree.
"""
import ast
from pathlib import Path
import sys
import re

ROOT = Path(__file__).resolve().parents[1]
BOOK = ROOT / "papers/cognitive-systems/equations/algebra.txt"


def render(node, symbols, lean):
    if isinstance(node, ast.Name):
        return symbols[node.id][lean]
    if isinstance(node, ast.Constant) and type(node.value) in (int, float):
        value = ast.get_source_segment(symbols["formula"], node)
        if not re.fullmatch(r"\d+(?:\.\d+)?", value):
            raise ValueError(f"write decimal or integer literals explicitly: {value}")
        return f"({value} : {symbols[None]})" if lean else value
    if isinstance(node, ast.BinOp):
        left = render(node.left, symbols, lean)
        right = render(node.right, symbols, lean)
        op = {ast.Div: "/", ast.Mult: "*", ast.Add: "+", ast.Sub: "-", ast.Pow: "^"}[type(node.op)]
        if op == "^" and isinstance(node.right, ast.Constant) and type(node.right.value) is int and node.right.value >= 0:
            right = str(node.right.value)
        if lean:
            return f"({left} {op} {right})"
        if op == "/" and symbols.get("inline fractions"):
            if isinstance(node.left, ast.BinOp):
                left = f"({left})"
            if isinstance(node.right, ast.BinOp):
                right = f"({right})"
            return left + "/" + right
        if op == "/":
            return rf"\frac{{{left}}}{{{right}}}"
        if op == "^":
            if isinstance(node.left, (ast.BinOp, ast.UnaryOp)):
                left = rf"\left({left}\right)"
            return f"{left}^{{{right}}}"
        if op == "*":
            def factor(child, text):
                grouped = isinstance(child, ast.BinOp) and (
                    isinstance(child.op, (ast.Add, ast.Sub))
                    or (symbols.get("inline fractions") and isinstance(child.op, ast.Div))
                )
                return rf"\left({text}\right)" if grouped else text
            return factor(node.left, left) + r"\," + factor(node.right, right)
        if op == "-" and isinstance(node.right, ast.BinOp) and isinstance(node.right.op, (ast.Add, ast.Sub)):
            right = rf"\left({right}\right)"
        return f"{left}{op}{right}"
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return "-(" + render(node.operand, symbols, lean) + ")"
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("iff", "implies"):
        iff = node.func.id == "iff"
        if node.keywords or len(node.args) < 2 or (iff and len(node.args) != 2):
            raise ValueError("iff needs two propositions and implies needs at least two")
        terms = [render(arg, symbols, lean) for arg in node.args]
        if not lean:
            return (r"\quad\Longleftrightarrow\quad " if iff else r"\ \Longrightarrow\ ").join(terms)
        sign = " ↔ " if iff else " → "
        if len(terms) == 2:
            return f"({terms[0]}){sign}({terms[1]})"
        # A printed chain A ⇒ B ⇒ C asserts both arrows independently.
        return " ∧ ".join(f"(({a}) → ({b}))" for a, b in zip(terms, terms[1:]))
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in ("maximum", "minimum"):
        op = "max" if node.func.id == "maximum" else "min"
        args = [render(arg, symbols, lean) for arg in node.args]
        if len(args) < 2 or node.keywords:
            raise ValueError(f"{node.func.id} needs at least two positional arguments")
        if lean:
            result = args[-1]
            for arg in reversed(args[:-1]):
                result = f"({op} {arg} {result})"
            return result
        return "\\" + op + r"\!\left\{" + ", ".join(args) + r"\right\}"
    if isinstance(node, ast.Compare):
        values = [render(n, symbols, lean) for n in (node.left, *node.comparators)]
        signs = {ast.Eq: "=", ast.Lt: "<", ast.LtE: "≤" if lean else r"\le ",
                 ast.GtE: "≥" if lean else r"\ge ", ast.Gt: ">"}
        relations = [signs[type(op)] for op in node.ops]
        if lean:
            return " ∧ ".join(f"({a} {op} {b})" for a, op, b in zip(values, relations, values[1:]))
        return values[0] + "".join(op + b for op, b in zip(relations, values[1:]))
    raise ValueError(f"unsupported mathematical expression: {ast.dump(node)}")


def build(book, namespace="Manuscript", book_path="papers/cognitive-systems/equations/algebra.txt"):
    imports = (["ManyShotLearning"] if namespace == "DerivingAIEquations" else
               ["GoverningLaws", "Impedance", "ThinkingSystems", "Empirical", "AIEvidence", "Amortization"])
    proofs = ["module", "", *["public import Proof." + name for name in imports], "",
              f"-- Generated from {book_path}.", "@[expose] public section",
              f"namespace Proof.{namespace}", "open GoverningLaws"]
    macros = ["% Generated by scripts/check-equation-algebra.py --render"]
    keys = []
    for block in book.strip().split("\n\n"):
        title, *lines = block.splitlines()
        key, binders = (part.strip() for part in title.split("|", 1))
        if not key.isalpha() or key in keys:
            raise ValueError(f"invalid or duplicate equation name {key}")
        keys.append(key)
        cognitive_readings = {
            name + ".value": role
            for names, role in re.findall(r"\(([\w ]+?)\s*:\s*Reading\s+\.cognitive\s+\.(work|effort|coordinate)\s*\)", binders)
            for name in names.split()
        }
        # Endpoint readings are positions. The other scalar coordinate
        # readings used in the cognitive equations represent displacements.
        endpoints = {x + ".value" for pair in re.findall(r"\(displacement (\w+) (\w+)\)\.value", block)
                     for x in pair}
        symbols = {None: "ℝ"}
        math = []
        proof = None
        for line in lines:
            if line == "inline":
                symbols["inline fractions"] = True
            elif line in ("field ℚ", "field ℝ"):
                symbols[None] = line.split()[1]
            elif line.startswith("= "):
                formula = line[2:]
                expression = ast.parse(formula, mode="eval").body
                if not (isinstance(expression, ast.Compare) or (isinstance(expression, ast.Call) and isinstance(expression.func, ast.Name) and expression.func.id in ("iff", "implies"))):
                    raise ValueError(f"{key} needs a proposition")
                math.append((expression, dict(symbols, formula=formula)))
            elif line.startswith("by "):
                if proof is not None:
                    raise ValueError(f"{key} has two proofs")
                proof = line
            else:
                name, tex, term = line.split(" | ")
                if not name.isidentifier() or name in symbols:
                    raise ValueError(f"{key}: invalid or repeated symbol {name}")
                role = cognitive_readings.get(term)
                delta = re.fullmatch(r"\\Delta a(?:_(?:[A-Za-z0-9]|\{[^{}]+\}))?", tex)
                endpoint = re.fullmatch(r"a(?:_(?:[A-Za-z0-9]|\{[^{}]+\}))?", tex)
                if role == "coordinate" and term in endpoints and not endpoint:
                    raise ValueError(f"{key}: print cognitive position as a, optionally indexed")
                is_advance = (role == "coordinate" and term not in endpoints) or term.startswith(
                    ("CognitiveSystem.advance ", "roundAdvance ", "(sortTravel "))
                if is_advance and not delta:
                    raise ValueError(f"{key}: print cognitive displacement as Δa, optionally indexed")
                if role == "work" and re.match(r"w(?:_|$)", tex):
                    raise ValueError(f"{key}: print cognitive work with uppercase W and the cognitive subscript")
                if role == "effort" and not re.fullmatch(r"E(?:_(?:[A-Za-z0-9]|\{\d+\}|\{\\rm (?:in|out)(?:,\d+)?\}))?", tex):
                    raise ValueError(f"{key}: print cognitive effort as E, optionally indexed by step, condition or input/output")
                symbols[name] = (tex, f"({term})")
        if not math or proof is None:
            raise ValueError(f"{key} needs a statement and a Lean proof")
        statement = " ∧ ".join(f"({render(e, symbols, True)})" for e, symbols in math)
        signature = f"{key} {binders}".rstrip()
        proofs.append(f"\ntheorem {signature} :\n    {statement} := {proof}")
        tex = r",\qquad ".join(render(e, symbols, False) for e, symbols in math)
        macros.append(r"\newcommand{" + chr(92) + key + "}{" + tex + "}")
    proofs.append(f"\nend Proof.{namespace}")
    return "\n".join(macros) + "\n", "\n".join(proofs) + "\n", keys


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--render"]):
        sys.exit("usage: check-equation-algebra.py [--render]")
    for paper, namespace in [("cognitive-systems", "Manuscript"), ("deriving-ai-01", "DerivingAIEquations")]:
        folder = ROOT / "papers" / paper
        book = folder / "equations/algebra.txt"
        tex, proofs, keys = build(book.read_text(), namespace, str(book.relative_to(ROOT)))
        target = folder / "checked-algebra.tex"
        lean = ROOT / "Proof" / (namespace + ".lean")
        if sys.argv[1:] == ["--render"]:
            target.write_text(tex)
            lean.write_text(proofs)
        elif target.read_text() != tex or lean.read_text() != proofs:
            sys.exit(f"Stale TeX or Lean equations for {paper}. Review the source and run with --render.")
        print(f"{paper}: matched TeX and Lean statements for {len(keys)} equation groups.")
