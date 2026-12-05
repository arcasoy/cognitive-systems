# Evidence for resource-dependent strategy

Targeted review, 2026-11-06. The strongest supported claim is that method rankings can depend on resource budgets and task difficulty. This review does not identify a study proving that greater electrical input power causes human knowledge to become mechanically mismatched.

## Sutton: the claim being explained

[The Bitter Lesson (2019), accessible reproduction](https://bitterlesson.org/); [author's original URL](http://www.incompleteideas.net/IncIdeas/BitterLesson.html) returned an access error during this review. Sutton argues that domain-specific approaches may help initially but obstruct scaling, while general search and learning exploit cheaper computation. He does not derive this from electrical watts or a brain force-speed curve. This is a historical essay, not a controlled experiment.

## Closest observed strategy crossover

**Snell et al., Scaling LLM Test-Time Compute Optimally can be More Effective than Scaling Model Parameters.** [Version 1, Figure 3 and Sections 5.3, 6](https://arxiv.org/html/2408.03314v1). Beam search initially performs best but falls below best-of-N at larger budgets. On easy problems it can degrade through verifier over-optimization; harder problems still benefit. This supports a resource-dependent strategy ranking, not a force-speed mechanism. Figure 4's 16-versus-64 generations comparison motivates an exact 4x budget-ratio calculation; it is not a measured watt ratio, and difficulty-estimation cost is omitted in that analysis. No accuracy values have been guessed from plots.

## Inductive bias changes value with data scale

**Dosovitskiy et al., An Image is Worth 16x16 Words (ICLR 2021).** [Version 2, Section 4.3/Figures 3-4 and Table 2](https://arxiv.org/html/2010.11929v2). CNNs outperform ViT with smaller pretraining datasets; ViT overtakes at larger scale. Table 2 provides the recorded accuracy and TPU-core-day summaries. This is evidence about architecture, data, and training resources, not isolated input power. Different models and recipes prevent a causal attribution to a single removed constraint. Standard deviations across three fine-tuning runs are not confidence bounds on a power mechanism.

## Removal of human examples can succeed

**Silver et al., Mastering the game of Go without human knowledge (2017).** [Nature paper](https://www.nature.com/articles/nature24270); [authors' account](https://deepmind.google/blog/alphago-zero-starting-from-scratch/). AlphaGo Zero defeated the previously published AlphaGo 100-0. Human demonstrations were removed, but learning, search, architecture, and training also changed. This does not isolate the effect of removing knowledge or show a watt-driven crossover. No transfer of that match result into motor parameters is justified.

## Counterweight to a universal claim

[Wei et al.](https://arxiv.org/abs/2201.11903) and [Sprague et al.](https://arxiv.org/abs/2409.12183v3), already in the evidence map, show benefits from reasoning structure on some tasks. More capable agents can still benefit from useful structure. The proposed hypothesis concerns a particular strategy outside its useful regime, not all knowledge.

The [source data](published-values.json) and [Lean calculations](../../../Proof/AIEvidence.lean) include the ViT training comparison, search budgets and Freehand estimates. The studies use different measures of capacity.
