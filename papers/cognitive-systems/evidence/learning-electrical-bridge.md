# Learning, electrical activity, and task energy

These studies measure different aspects of learning. A neural conversion ratio remains an open hypothesis.

## Physical setup

Electrical port power is P(t)=V(t)I(t); energy transferred over a task is the integral of that product. At constant voltage, the electrical energy transferred is $E_{\rm phys,in}=VQ$. These identities do not turn scalp EEG voltage times task rate into watts. Neuronal membrane current balance includes capacitance and ionic conductances; metabolic costs also include maintaining electrochemical gradients.

- OpenStax, University Physics 2, section 9.5: https://openstax.org/books/university-physics-volume-2/pages/9-5-electrical-energy-and-power
- Gerstner et al., Neuronal Dynamics, section 2.2: https://neuronaldynamics.epfl.ch/online/Ch2.S2.html

## What a lower resistance would mean

A synapse is a junction through which one neuron affects another. Strength describes the response to a given input. Resistance in ohms describes a particular electrical path. Before identifying a physical mechanism, specify which path and where the response was measured.

- [Xu et al.](https://pubmed.ncbi.nlm.nih.gov/19946267/) followed dendritic spines during skill acquisition in mice. Some newly formed spines persisted. [Rioult-Pedotti et al.](https://pubmed.ncbi.nlm.nih.gov/10195148/) found larger evoked field potentials in the forelimb region of rat motor cortex associated with the trained limb than in the corresponding region on the opposite side. These are structural and functional observations from separate studies.
- [Tønnesen et al.](https://pubmed.ncbi.nlm.nih.gov/24657968/) observed shorter and wider spine necks after long-term potentiation in mouse tissue. Applied to this segment, the [uniform conductor law](https://openstax.org/books/university-physics-volume-2/pages/9-3-resistivity-and-resistance) predicts lower axial resistance if resistivity stays fixed. The [Lean result](../../../Proof/LearningBridge.lean) checks the direction of this change under those assumptions.
- [Araya et al.](https://doi.org/10.1073/pnas.1321869111) examined alternative explanations for stronger voltage responses. A change in conductance at the synapse could account for them. A model relying entirely on neck resistance needed values inconsistent with earlier estimates. A larger response alone cannot identify the mechanism.

None of the studies establishes a resistance for the full pathway or a conversion from local resistance to effort per arc. Test the task claim separately at matched accuracy, accounting for failures, baseline metabolism and the cost of practice. Report a local physical change even if energy or effort per correct action stays constant or increases.

## Published observations

Wang et al. (2016), Differential Preparation Intervals Modulate Repetition Processes in Task Switching: An ERP Study, DOI 10.3389/fnhum.2016.00057. Full text: https://www.frontiersin.org/journals/human-neuroscience/articles/10.3389/fnhum.2016.00057/full

Location: Results, Behavioral Results; ERP results; Figures 6 and 7. Short cue intervals showed faster responses with repetition. P3 amplitude declined in the long response-stimulus / short cue-stimulus (LS) condition. Twelve participants had both EEG and behavioral data. Correlation of individual response-time and P3 slopes: r=0.628, p=0.029 in LS; other conditions did not show significant correlations. The endpoint-change correlation was borderline (r=0.568, p=0.050); significance strengthened after excluding a participant (r=0.682, p=0.021), so that exclusion is not concealed. Accuracy showed no significant repetition differences. This is short-run task repetition, not a longitudinal estimate of all knowledge. Neither metabolic watts nor per-task joules were measured.

Repeated practice of a Go/NoGo visuomotor task induces neuroplastic change in the human posterior parietal cortex: an MEG study (2013). Abstract: https://pubmed.ncbi.nlm.nih.gov/23455731/

Eleven healthy adult males, three days of practice. Posterior-parietal peak latency changed from 175.8 +/- 26.7 ms to 160.1 +/- 27.6 ms; reaction time decreased significantly. The first visual-evoked peak did not significantly change. MEG measures magnetic fields associated with neural currents. Earlier processing is supported; lower total electrical or metabolic energy is not established.

Haier et al. (1992), DOI 10.1016/0006-8993(92)90573-R. Abstract: https://pubmed.ncbi.nlm.nih.gov/1617405/

Eight young men, 4-8 weeks of Tetris practice; cortical regional glucose metabolism decreased despite more than sevenfold performance improvement. Small study, regional metabolic measurement; game performance is not identical to successful tasks per second. No conversion to joules per identical problem is justified by these summary results.

Yu et al. (2018), Evaluating the gray and white matter energy budgets of human brain function, DOI 10.1177/0271678X17708691. https://journals.sagepub.com/doi/10.1177/0271678X17708691

The introduction gives estimated brain requirements of 10-20 watts; the study distinguishes signaling and nonsignaling costs. This is not evidence for a universal 20 W maximum or a fully discretionary task budget.

A neurophysiological modeling study (2024), A neurophysiological basis for aperiodic EEG and the background spectral trend. https://www.nature.com/articles/s41467-024-45922-8

Biophysical modeling shows dependence of scalp EEG amplitude on dipole correlations and geometry. Reduced EEG amplitude is not a direct measurement of reduced metabolic power; EEG spectral power is not measured in metabolic watts.

## What enters Lean

The new studies are cited evidence, not Lean hypotheses disguised as experimentally proved facts. Their correlations are not re-computed or encoded as universal laws. LearningBridge proves resource identities and a stipulated electrical-source/converter model. Its 10 J, 2 J, 10 W, 4 W and 20 W example is explicitly hypothetical, separate from published-values.json.

## Proposed interpretation and discriminating result

The broad hypothesis is that learned organization acts as a transmission between available resources and task demands. At matched task quality define power advantage A_P=P_before/P_after, time advantage A_t=t_before/t_after, and energy advantage A_E=E_before/E_after. Then A_E=A_P*A_t. A common budget cancels from the power ratio. None of these definitions alone identifies the physical transmission ratio r.

The claim requires evidence that a separately measured r has the reciprocal effort/flow behavior and source-load law used by the electrical model, or a different validated mechanism yielding a crossover. A task that uses less energy with no additional delay stays faster at all equal delivered powers under $t=E_{\rm task}/P$. A fixed overhead h can create a crossover above saving/h, but the existence and power-independence of h require evidence. A broad claim that knowledge necessarily harms high-power AI is therefore not entailed by the present data.

## Human scans during the same practiced activity

Haier et al. compared the same eight Tetris players twice, with 35-minute FDG uptake periods during play and four to eight weeks between scans. The mean game score increased from 11.2 to 80.7 lines. Absolute glucose metabolic rates decreased in several regions in exploratory comparisons. The within-subject condition effect in the analysis across the surface cortex was p = .057. The study supports learned economy during the same game. The difficulty and score changed, and converting regional tracer uptake into local voltage, current, or electrical joules per accepted move would require further measurements. Picard et al. studied a different population and comparison after one to six years of practice; Wang et al. measured a scalp voltage component over short repetition sequences. These are distinct sources of evidence. [Haier et al., Methods, Fig. 2 and Tables I, III–V](https://haier.squarespace.com/s/regional-glucose-metabolic-changes-after-learning-a-complex-visuospatia-motor-task.pdf) · [Picard et al.](https://doi.org/10.1038/nn.3477) · [Wang et al.](https://doi.org/10.3389/fnhum.2016.00057)
