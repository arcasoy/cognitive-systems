# Deriving AI 01

[Read the PDF](Deriving-AI-01.pdf) · [Original v1.0 publication and source](https://github.com/arcasoy/cognitive-systems/releases/tag/deriving-ai-01-v1.0)

`main.tex` is the checked three-page article. This copy uses the Cognitive Systems terminology introduced in v1.1. The original Deriving AI 01 release remains available above.

## Shared proof chain

- `Proof/Fundamentals.lean`: generic work and power relationships; old `Proof.GoverningLaws` names are preserved.
- `Proof/LinearElements.lean`: storage, resistance, dissipation, relaxation balance and exponential solution.
- `Proof/Correspondence.lean`: explicit reciprocal effort/coordinate scaling preserves work, power, component laws and relaxation rate.
- `Proof/RelaxationSpectrum.lean`: gamma density normalization and the weighted exponential integral.
- `Proof/ManyShotLearning.lean`: processing-to-example conversion, loss observation rule, bounded power law and scale change.
- `Proof/DerivingAIEquations.lean`: generated from this paper's `equations/algebra.txt`; its expressions also generate `checked-algebra.tex`.

The correspondence is a mathematical model. Its applicability to cognition remains a scientific premise. The gamma spectrum, fixed processing clock, equal arcs per example and loss observation rule are stated model choices, not universal work laws. The central displayed derivation is Lean checked; the prose interpretation and source-to-symbol dictionary require human review.

`equations/main.map` records each mathematical occurrence and whether it is a source, premise, notation or checked deduction. The work law retains effort E and arc coordinate a. Internal storage displacement z has a different Lean type from the processing coordinate, even in the cognitive domain.

## Build

From the repo root, run `./scripts/build-paper deriving-ai-01`. It runs the same checks as the main paper before compiling. The PDF and logs are written to `build/` and remain out of Git.

The development-only image export workflow lives in the [proof repository](https://github.com/arcasoy/proof/tree/main/papers/deriving-ai-01). Building this PDF requires Tectonic, Times New Roman and STIX Two Math on macOS.

Source: Anil et al., *Many-shot Jailbreaking* (2024), Appendix H.1, Eq. 6: https://assets.claude.com/af5633c94ed2beb282f6a53c595eb437e8e7b630.pdf#page=28

Cognitive Systems coordinate definition: [cognitive-system.tex](../cognitive-systems/cognitive-system.tex).
