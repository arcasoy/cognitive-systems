# Cognitive systems through the lens of computer science

Research note for [Cognitive Systems](../proof-notes.tex). Section 3 uses the scheduling example below. The [supplement](../cognitive-system.tex) gives the derivation. This note also considers alternative explanations and further tests.

**Verdict.** I found no conflict between the paper’s conditional results and standard models of computation. Computer science gives an exact example of the proposed effort trade and measured examples of a method losing its advantage on another machine. The strongest open claim is that an independent measure of cognitive effort can predict work across methods. Neither result establishes that claim.

## A computer equivalent of the pulley

Keep the cards. Give a computer the proposed order **Ana, Bo, Cy** and ask it to verify the order. It needs two checks.

1. Does Ana precede Bo?
2. Does Bo precede Cy?

If both answers are yes, the order is correct. The checks share a name, but neither needs the other's answer. Assume each comparison takes one round, both always run, and reading names and combining answers cost nothing. Count only the comparison stage. The computer can use two comparators together or reuse one twice.

| Quantity | Two together | One at a time |
|---|---:|---:|
| Input travel in rounds | 1 | 2 |
| Effort analog in comparisons per round | 2 | 1 |
| Total work in comparisons | 2 | 2 |
| Elapsed time at one round per second | 1 s | 2 s |
| Mean work rate in comparisons per second | 2 | 1 |
| Effort ratio relative to the first schedule | 1 | 2 |

A machine with one comparator can do the whole job. Give it a second comparator and insist on the old schedule, and half its capacity sits idle. Let it use both and it finishes in half the time. This is the low gear and the inherited gear in one example.

The work stays fixed for an identifiable reason. The schedule shows the very same two checks, each performed once. Merely getting the right answer would never establish that.

### How the equations line up

| Paper quantity | In this computer example | Units |
|---|---|---|
| Input displacement, change in $a$ | Rounds executed | rounds |
| Mean input velocity | Rounds divided by time | rounds/s |
| Effort $E$ | Comparisons executed in a round | comparisons/round |
| Work $W_{\rm cog}$ | Sum the comparisons across rounds | comparisons |
| Mean power $\bar P_{\rm cog}$ | Total comparisons divided by time | comparisons/s |
| Advantage $K_{\rm cog}$ | Reference effort divided by scheduled effort, constant within each schedule | dimensionless |

In each row the computer quantity plays the corresponding mathematical role. For example, comparisons per round times rounds per second gives comparisons per second. The sum over rounds is the discrete counterpart of integrating effort over displacement. The comparison rate measures computational throughput. Electrical watts would require a separate energy measurement.

This is a **schedule for verifying a proposed order**. Section 1 counts placement decisions while producing an order. Keep the two examples distinct. In particular, one computer round can contain several elementary operations. Calling every round a cognitive arc would assume the very correspondence under investigation.

[Parallel algorithms](https://www.cs.cmu.edu/~blelloch/papers/BM10.pdf) distinguish total work from *span*, the length of the longest chain of dependent operations. With unit costs the number of rounds is at least the work divided by the available processors, rounded up, and at least the span. [Carnegie Mellon gives both bounds](https://www.cs.cmu.edu/afs/cs/academic/class/15210-s18/www-s18/concurrency.html). For the comparisons alone the span is one. Section 3 then counts a final operation that combines the answers. This gives three operations, a span of two and a two-round schedule on two processors. Adding a comparator would save no time. With idle rounds or uneven loads, installed capacity times rounds can exceed work. Peak demand determines feasibility.

**Why the example belongs in Section 3.** A computer already obeys the electrical row. The new comparison explains how its *organization of work* can obey the same algebra in different units.

## What survives scrutiny, section by section

| Section | What holds | What needs care |
|---|---|---|
| 1. Governing equations | Counting operations at a declared level is standard. The card routes are valid on the printed input. | A count accumulates like rope paid out. It need not measure progress toward a solution. Use sums and mean rates for discrete decisions, as the text already does. |
| 2. Cognitive advantage | Less effort per operation can make a task feasible. Fewer units of total work can stretch a budget. | Equal output permits different amounts of work. The paper already states equal work as an ideal hypothesis and [proves a counterexample](../../../Proof/CognitiveSystem.lean) in `equal_output_different_work`. Keep this distinction. |
| 3. Evidence | Changes in strategy, interference and physiology motivate measuring effort. | An ordering of difficulty alone cannot establish “twice as hard.” A ratio needs a common scale with a meaningful zero. Adding effort across steps needs a further test of additivity. |
| 4. Inherited tuning | Mandatory steps can slow a more capable system. An easier step can still take too long. | A faster machine need never reverse the ranking. If every phase speeds up equally, the ranking survives. An optional method that costs nothing to retain, select or ignore cannot worsen the best attainable time. Actual selection can still be poor. |
| 5. Evidence for transfer | The reported reversals motivate comparing both methods on both systems. | Pooled minutes per pass measure time spent per accepted result. Different methods can succeed on different tasks. Keep the existing qualification about accuracy and avoid inferring effort from that statistic. |
| 6. Conclusion | Independent measurements and held-out tasks are the right test. | The supplement’s memory example admits two explanations with the same crossover. See the test below. |

### The most important safeguard for the arc

[MIT’s introduction to algorithms](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/477c78e0af2df61fa205bcc6cb613ceb_MIT6_006S20_lec1.pdf) starts by declaring which operations a machine can perform and what they cost. An arc needs the same discipline.

Imagine replaying a recording of one decision. One observer labels it a single step carrying 100 units. Another divides the same recording into two intervals and assigns 50 units to each. Comparing 100 with 50 gives an apparent twofold advantage. The person has done nothing differently.

More generally, subdividing the coordinate by a factor of $m>0$ multiplies the numerical displacement and rate by $m$. Dividing effort by $m$ preserves work and power. If both reference and input use the new units, the factor cancels in $K_{\rm cog}$. If only the input changes units, the apparent gain grows by $m$. [Lean checks both cases](../../../Proof/QuantityChecks.lean). Type checking alone cannot tell two incompatible counting conventions apart when both are labeled “arcs.”

**Counting rule for Section 1**

> Before comparing methods, I specify what counts as a decision and apply that rule to both methods. Dividing the description of a decision into smaller pieces cannot, by itself, make the decision easier.

Make the rule observable where possible. Have independent observers classify the same traces without knowing the expected advantage. Report disagreement. If two defensible ways of counting reverse the ranking, report how it depends on that choice. Across brains and AI, compare time and accuracy directly until the units of effort and operation have a demonstrated correspondence.

There is a second distinction worth making explicit. A spring scale can measure the output force of a pulley while it operates. The paper defines cognitive output effort by what a *different method* would have required. This is a reference comparison, like speedup against a baseline algorithm. It is legitimate, but the denominator and reference must name the system, task distribution, quality criterion and operation rule. If the reference method is beyond the system’s capacity, label its effort as estimated or unknown. Observing success with help cannot supply the missing number.

### Does the card example violate a sorting lower bound?

No. For three distinct keys in arbitrary order there are six possibilities. Two yes/no comparisons distinguish at most four. A general comparison sort therefore needs at least three comparisons in the worst case. [MIT’s decision-tree argument](https://ocw.mit.edu/courses/6-006-introduction-to-algorithms-spring-2020/78a3c3444de1ff837f81e52991c24a86_MIT6_006S20_lec5.pdf) counts comparisons. The manuscript counts placement decisions on one particular input. One placement can use several comparisons or prior knowledge.

Both methods are given the order of Ana and Bo. Without that premise, learning that each precedes Cy leaves their relative order unresolved. Starting with **Cy, Bo, Ana** and making the same two moves leaves **Bo, Ana, Cy**. The [Lean check](../../../Proof/QuantityChecks.lean) runs the route on both inputs.

Vary the insertion position while keeping the last pair ordered. Score the target pattern separately. Count recognizing the pattern and checking when to stop if they require separate decisions. Otherwise a participant can learn “always move the first card last” and stop sorting entirely.

### What abstraction and learning buy

The JavaScript example fits the standard distinction between specifying a computation and executing it. A programmer can delegate the design of a sort to a library. The machine still has to produce the ordered list. One line of source measures neither the programmer’s effort nor the machine’s work. The [existing protocol](experiment-protocol.md) wisely includes an assembly library call as a control. It isolates reuse from language syntax.

Learning can also move work earlier. A stored answer may cost less to retrieve than to recompute. A fair lifetime comparison includes acquiring and storing it over a stated number of uses. A faster method can instead do *more* arithmetic. [Dao and colleagues, FlashAttention, §3](https://arxiv.org/pdf/2205.14135) recomputed intermediate quantities during the backward pass and reduced traffic to slower memory. The extra arithmetic paid for itself in time. None of these outcomes alone gives an effort ratio.

## Direct precedents worth citing

- **Human operations and time.** [Card, Moran and Newell (1980)](https://doi.org/10.1145/358886.358895) predicted how long experienced users would take to perform specified computer tasks. They counted actions, cognitive preparation and system responses, then added estimated durations. Their [published abstract](https://iiif.library.cmu.edu/file/Newell_box00072_fld05107_doc0001/Newell_box00072_fld05107_doc0001.pdf) reports 21% prediction error for individual tasks across ten systems. This gives Section 1 a direct precedent for predicting human time from a sequence of operations. Cognitive effort and work balance remain separate hypotheses.
- **Changing the machine changes the best method.** [Fawzi and colleagues, Figure 5c](https://doi.org/10.1038/s41586-022-05172-4) optimized matrix multiplication separately for a GPU and a TPU, then ran both algorithms on both devices. Each device favored its own method. This is the strongest clean illustration in the evidence notes of why one should retest a method after changing hardware. Neither device needs to be universally stronger. Section 5 discusses this experiment.
- **Bottlenecks.** [Williams, Waterman and Patterson’s Roofline model](https://doi.org/10.1145/1498765.1498785) bounds performance using compute capacity, memory bandwidth and arithmetic per byte. The supplement’s lookup example adds the assumption that computation and transfer occur in sequence. Roofline alone cannot justify adding those times.

## A stronger test using the supplement’s lookup example

If the observed completion time supplies the operation rate, dividing the count by that rate recovers the observed time by definition. Section 4’s slowdown criterion is exact. Prediction comes from estimating the rates separately, as proposed in the [supplement](../technical-supplement.tex). The motor example has an independent relation between load and speed. A measured relation between decision difficulty and decision rate would play the same role for the cards.

The experiment also needs to distinguish sequential processing from overlap. Consider two ideal machines with bandwidth fixed at one byte per second. One computes and transfers in sequence, so the times add. The other overlaps the stages perfectly, so the longer stage sets the time. Keep the reference at eight operations and one byte. The lookup uses two operations.

| Lookup traffic | Compute rate at a tie, sequential | Compute rate at a tie, full overlap |
|---|---:|---:|
| 4 bytes, as printed | 2 operations/s | 2 operations/s |
| 5 bytes, proposed extra condition | 1.5 operations/s | 1.6 operations/s |

At the original tie, the sequential machine takes five seconds and the overlapping machine takes four. Even varying bandwidth moves the original tie proportionally in both models. The location of the tie alone cannot identify the mechanism. The [existing experiment](experiment-protocol.md) also measures absolute time gaps and overlap, which helps.

**At five bytes and 1.55 operations per second the models predict opposite winners.** Sequential execution favors recomputing. Full overlap favors looking up the result. [Lean verifies both ties and the opposite rankings](../../../Proof/QuantityChecks.lean). These are ideal examples. On hardware, measure actual traffic and overlap, vary the demand ratio enough to resolve the difference above timing noise, and compare both predictions on held-out runs. Partial overlap or other costs can defeat both.

## What would count against the cognitive hypothesis?

Calibrate effort on separate trials, fix the operation rule and reference, and specify an acceptable discrepancy before testing new lists. Let both methods succeed at the same quality. Measure the effort of the direct decision and each local decision independently of the assumed 100 units.

- If the local decisions are individually easier but their efforts sum to more than the direct decision, the effort advantage survives and ideal work balance fails for that pair.
- If only the time improves, report a time saving. The effort advantage remains unknown.
- If the measured sum agrees across new tasks and the independently estimated rates predict when to switch, the model has explained more than a relabelling of time.

The distinctive scientific claim is that an independently calibrated effort scale will carry across methods and predict new results. The computer example shows exactly what that claim would look like in a system whose operations are observable.
