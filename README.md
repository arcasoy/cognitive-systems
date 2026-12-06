# Cognitive Systems

<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/cognitive-systems-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/cognitive-systems.svg">
    <img src="assets/cognitive-systems.svg" alt="Cognitive Systems logo" width="144">
  </picture>
</p>

**Alexander Arcasoy** · Cognitive Systems v1.1 · Deriving AI 01 v1.0

[Read the paper (PDF)](papers/cognitive-systems/Cognitive-Systems.pdf) · [Technical supplement (PDF)](papers/cognitive-systems/Cognitive-Systems-Supplement.pdf) · [Release and source](https://github.com/arcasoy/cognitive-systems/releases/tag/v1.1)

I propose that the relationships among effort, displacement, work and power in mechanical and electrical systems extend to cognitive systems, including humans, other animals and artificial intelligence. From these relationships I derive **cognitive advantage** and the conditions under which reducing effort per operation increases the time required to complete a task.

The proposal makes a testable prediction. Measure how operation rate varies with effort for one method. Given the operations required by a second method, the same relationship should help predict which method will be faster on unfamiliar tasks at matched accuracy.

## Papers

| Paper | Read | Source |
|---|---|---|
| Cognitive Systems, v1.1 | [Paper PDF](papers/cognitive-systems/Cognitive-Systems.pdf) · [Supplement PDF](papers/cognitive-systems/Cognitive-Systems-Supplement.pdf) | [Manuscript and supplement](papers/cognitive-systems/) |
| Deriving AI 01, v1.0 | [Paper PDF](papers/deriving-ai-01/Deriving-AI-01.pdf) | [Derivation and equation records](papers/deriving-ai-01/) |

Deriving AI 01 derives the bounded power-law form fitted in Anthropic’s *Many-shot Jailbreaking* from a cognitive-system relaxation model, with the spectrum and observation assumptions stated explicitly.

This is the canonical public repository. Each paper has its own folder in `papers/` and uses the shared definitions and proofs in `Proof/`. The [proof repository](https://github.com/arcasoy/proof) is the development workspace. Each release tag identifies the source used for its PDFs. This edition follows the [verified development snapshot](https://github.com/arcasoy/proof/tree/v0.3). The first edition, published as *Mental Systems*, remains at the [v1.0 tag](https://github.com/arcasoy/cognitive-systems/tree/v1.0).

## Shared mathematics

```text
Fundamentals → CognitiveSystem → CognitiveAdvantage → GoverningLaws (applications)
Fundamentals → LinearElements → Correspondence
                             → RelaxationSpectrum
Correspondence + RelaxationSpectrum → ManyShotLearning
Shared proofs → Manuscript / DerivingAIEquations → printed equations
```

The shared laws are independent of any paper. Linear storage and resistance supply the relaxation model; the correspondence preserves work, power and relaxation rates under the stated coordinate mapping. The distribution of rates and the loss observation rule are separate assumptions in the AI application. Version 1.1 uses cognitive terminology in the text, notation and Lean declarations.

## Research status

This is a theoretical preprint. It has not undergone external peer review. The Lean proofs check deductions under explicit assumptions. Independent measurement of cognitive effort, its relationship to physical energy and the predictive test across methods remain open research problems.

I welcome criticism, counterexamples and proposed measurements through [GitHub Issues](https://github.com/arcasoy/cognitive-systems/issues).

## Explore the argument

| Material | Contents |
|---|---|
| [Manuscript](papers/cognitive-systems/proof-notes.tex) | Governing equations, cognitive advantage, evidence and inherited tuning |
| [Technical supplement](papers/cognitive-systems/technical-supplement.tex) | Derivations, assumptions, experiments and an index of proofs |
| [Lean proofs](Proof/) | Formal definitions, results and counterexamples |
| [Equation records](papers/cognitive-systems/equations/) | Correspondence between the printed mathematics and formal statements |
| [Evidence and references](papers/cognitive-systems/evidence/README.md) | Sources, reported measurements and limitations |
| [Experimental protocol](papers/cognitive-systems/evidence/experiment-protocol.md) | Proposed tests of effort, timing and energy consumption |

## Reproduce the results

Use a Unix shell, Git, Python 3.9 or later and [Elan](https://github.com/leanprover/elan) with Lake on your path. The repository pins Lean 4.35.0 and the Mathlib revision. The first run needs internet access to download dependencies.

```sh
git clone --branch v1.1 https://github.com/arcasoy/cognitive-systems.git
cd cognitive-systems
lake exe cache get
./scripts/check
```

The check reproduces the evidence calculations, compares the manuscript equations with their formal statements, builds the proofs and audits their logical foundations. The shared check covers 259 main-paper equation groups and 12 Deriving AI equation groups, and audits 511 declarations. To reproduce the original main-paper release instead, check out `v1.0`.

To rebuild all three PDFs, install [Tectonic](https://tectonic-typesetting.github.io/en-US/) (tested with 0.17.0) and run `./scripts/build-paper`. It repeats the checks and writes PDFs to each paper’s `build/` directory. Use `./scripts/build-paper deriving-ai-01` to build just Deriving AI, or `./scripts/build-paper cognitive-systems` for the main manuscript and supplement. The Deriving AI article also requires Times New Roman and STIX Two Math fonts. The figures are included. Regenerating them separately requires NumPy, Matplotlib and ReportLab.

On Apple silicon with Clang and Node.js, `python3 scripts/check-sort-examples.py` also tests the two printed sorting programs. See the [source guide](papers/cognitive-systems/README.md) for the equation workflow.

## Citation

Arcasoy, Alexander. (2026). *Cognitive Systems* (Version 1.1). [Preprint, technical supplement and formal proofs](https://github.com/arcasoy/cognitive-systems/releases/tag/v1.1).

Machine-readable citation metadata is in [CITATION.cff](CITATION.cff).

## Authorship and AI assistance

I developed the proposal and directed the research. I used OpenAI’s ChatGPT and Codex to assist with literature searches, drafting, mathematical development, Lean formalization, software, figures and critical review. I take responsibility for the claims and any errors.

## Reuse

Copyright © 2026 Alexander Arcasoy.

- The manuscript, supplement, original figures, documentation and original research annotations are available under [CC BY 4.0](LICENSE-CC-BY-4.0). Credit the author, link the license and indicate changes.
- The Lean proofs, scripts, build files and code examples are available under the [MIT License](LICENSE-MIT). Retain the copyright and permission notice.
- Third-party material and dependencies remain subject to their own terms. Cite the original studies when using their results.
