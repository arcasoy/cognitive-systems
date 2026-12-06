module

public import Proof.GoverningLaws
public import Proof.Impedance
public import Proof.ThinkingSystems
public import Proof.Empirical
public import Proof.AIEvidence
public import Proof.Amortization

-- Generated from papers/cognitive-systems/equations/algebra.txt.
@[expose] public section
namespace Proof.Manuscript
open GoverningLaws

theorem cognitiveEffortGain (E0 E1 : Reading .cognitive .effort) (hE1 : 0 < E1.value) :
    ((((effortGain E0 E1 hE1).value) = ((E0.value) / (E1.value)))) := by rfl

theorem sortBalance :
    (((CognitiveSystem.sortWork CognitiveSystem.direct (fun _ => sortingPort.outputEffort.value)) = (CognitiveSystem.sortWork CognitiveSystem.pairwise (fun _ => sortingPort.inputEffort.value))) ∧ ((CognitiveSystem.sortWork CognitiveSystem.pairwise (fun _ => sortingPort.inputEffort.value)) = (100 : ℝ))) := by exact ⟨sorting_balance.1.trans sorting_balance.2.1.symm, sorting_balance.2.1.trans sorting_balance.2.2.2.2⟩

theorem sortDirectEffort :
    (((sortingPort.outputEffort.value) = ((sortingLoad.value) / ((sortTravel CognitiveSystem.direct).value))) ∧ (((sortingLoad.value) / ((sortTravel CognitiveSystem.direct).value)) = ((100 : ℝ) / (1 : ℝ))) ∧ (((100 : ℝ) / (1 : ℝ)) = (100 : ℝ))) := by norm_num [sortingPort, uniformEffort, sortingLoad, sortTravel, CognitiveSystem.advance, CognitiveSystem.sortingTask, CognitiveSystem.direct]

theorem sortPairEffort :
    (((sortingPort.inputEffort.value) = ((sortingLoad.value) / ((sortTravel CognitiveSystem.pairwise).value))) ∧ (((sortingLoad.value) / ((sortTravel CognitiveSystem.pairwise).value)) = ((100 : ℝ) / (2 : ℝ))) ∧ (((100 : ℝ) / (2 : ℝ)) = (50 : ℝ))) := by norm_num [sortingPort, uniformEffort, sortingLoad, sortTravel, CognitiveSystem.advance, CognitiveSystem.sortingTask, CognitiveSystem.pairwise]

theorem sortingEffortGain :
    (((sortingPort.gain.value) = ((sortingPort.outputEffort.value) / (sortingPort.inputEffort.value))) ∧ (((sortingPort.outputEffort.value) / (sortingPort.inputEffort.value)) = ((100 : ℝ) / (50 : ℝ))) ∧ (((100 : ℝ) / (50 : ℝ)) = (2 : ℝ))) := by refine ⟨rfl, ?_⟩; rw [sorting_balance.2.2.1, sorting_balance.2.2.2.1]; norm_num

theorem sortSlower (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    ((((s) < (t))) ↔ ((((meanFlow (sortTravel CognitiveSystem.pairwise) t).value) < ((2 : ℝ) * ((meanFlow (sortTravel CognitiveSystem.direct) s).value))))) := by exact sorting_slower_iff s t hs ht

theorem commonAdvanceGain (E0 E1 : Reading .cognitive .effort) (a : Reading .cognitive .coordinate) (hE1 : 0 < E1.value) (ha : 0 < a.value) :
    ((((ratio (constantWork E0 a) (constantWork E1 a) (mul_pos hE1 ha)).value) = (((constantWork E0 a).value) / ((constantWork E1 a).value))) ∧ ((((constantWork E0 a).value) / ((constantWork E1 a).value)) = (((E0.value) * (a.value)) / ((E1.value) * (a.value)))) ∧ ((((E0.value) * (a.value)) / ((E1.value) * (a.value))) = ((E0.value) / (E1.value)))) := by exact ⟨rfl, rfl, mul_div_mul_right _ _ ha.ne'⟩

theorem timeEnergyGains (t s p q n : ℝ) (ht : 0 < t) (hs : 0 < s) (hn : 0 < n) :
    (((CognitiveAdvantage.advantage (t/n) (s/n)) = ((t/n) / (s/n))) ∧ (((t/n) / (s/n)) = ((n/s) / (n/t)))) ∧ (((CognitiveAdvantage.advantage (p*(t/n)) (q*(s/n))) = ((p*(t/n)) / (q*(s/n)))) ∧ (((p*(t/n)) / (q*(s/n))) = (((p) / (q)) * (CognitiveAdvantage.advantage (t/n) (s/n))))) := by exact ⟨⟨rfl, CognitiveAdvantage.time_advantage_eq_rate_gain n t s hn ht hs⟩, rfl, LearningBridge.advantage_decomposition ..⟩

theorem eventPowerBudget (n : ℕ) (e m : Fin n → ℝ) (p t energy : ℝ) (ht : 0 < t) (budget : energy = p*t + ∑ i, e i*m i) :
    (((energy) = (((p) * (t)) + (∑ i, e i*m i)))) ∧ (((energy/t) = ((p) + (∑ i, e i*(m i/t))))) := by exact ⟨budget, event_mean_power n e m p t energy ht budget⟩

theorem resourceBudgets (e n m p c b N T : ℝ) (he : e*N ≤ p*T) (hc : n*N ≤ c*T) (hb : m*N ≤ b*T) :
    ((((e) * (N)) ≤ ((p) * (T)))) ∧ ((((n) * (N)) ≤ ((c) * (T)))) ∧ ((((m) * (N)) ≤ ((b) * (T)))) := by exact ⟨he, hc, hb⟩

theorem sequentialGains (t a b : ℝ) (ha : 0 < a) :
    (((((t) / (a)) * ((a) / (b))) = ((t) / (b)))) := by exact CognitiveAdvantage.conditional_advantages_compose t a b ha

theorem serialTimeGap (x : Demand .operations) (y : Demand .bytes) (d : Demand .operations) (e : Demand .bytes) (c : Supply .operations) (b : Supply .bytes) :
    ((((serial x ⟨y.perOutput + e.perOutput⟩ c b) - (serial ⟨x.perOutput + d.perOutput⟩ y c b)) = (((e.perOutput) / (b.perSecond)) - ((d.perOutput) / (c.perSecond))))) := by exact serial_difference x y d e c b

theorem discreteCognitiveWork (task : CognitiveSystem.Task S) (states : ℕ → S) (E : ℕ → ℝ) (n : ℕ) :
    (((CognitiveSystem.discreteWork task states E n) = (∑ i ∈ Finset.range n, E i * CognitiveSystem.advance task (states i) (states (i+1))))) := by rfl

theorem totalCognitiveDisplacement (task : CognitiveSystem.Task S) (states : ℕ → S) (n : ℕ) :
    (((∑ i ∈ Finset.range n, CognitiveSystem.advance task (states i) (states (i+1))) = (∑ i ∈ Finset.range n, (task.inputPosition (states (i+1)) - task.inputPosition (states i)))) ∧ ((∑ i ∈ Finset.range n, (task.inputPosition (states (i+1)) - task.inputPosition (states i))) = ((task.inputPosition (states n)) - (task.inputPosition (states 0)))) ∧ (((task.inputPosition (states n)) - (task.inputPosition (states 0))) = (CognitiveSystem.advance task (states 0) (states n)))) := by exact ⟨rfl, CognitiveSystem.sum_advance task states n, rfl⟩

theorem constantCognitiveWork (task : CognitiveSystem.Task S) (states : ℕ → S) (E : ℝ) (n : ℕ) :
    (((CognitiveSystem.discreteWork task states (fun _ => E) n) = ((E) * (CognitiveSystem.advance task (states 0) (states n))))) := by exact CognitiveSystem.constant_effort_work task states E n

theorem pathWorkPower (task : CognitiveSystem.Task S) (run : CognitiveSystem.Trajectory S) (s t : ℝ) (hp : Continuous (CognitiveSystem.power task run)) :
    (((CognitiveSystem.work task run s t) = (∫ u in s..t, run.effort u * deriv (task.inputPosition ∘ run.state) u))) ∧ (((deriv (CognitiveSystem.work task run s) t) = (CognitiveSystem.power task run t))) := by exact ⟨rfl, (CognitiveSystem.work_has_derivative_power task run s t hp).deriv⟩

theorem inputAccounting (p : ℝ → ℝ) (t n : ℝ) (_integrable : IntervalIntegrable p MeasureTheory.volume 0 t) (ht : 0 < t) (hn : 0 < n) :
    (((∫ s in 0..t, p s) = (∫ s in 0..t, p s))) ∧ ((((∫ s in 0..t, p s)/t) = ((∫ s in 0..t, p s) / (t))) ∧ (((∫ s in 0..t, p s) / (t)) = (((∫ s in 0..t, p s) / (n)) * ((n) / (t))))) ∧ ((((∫ s in 0..t, p s)/n) = (((∫ s in 0..t, p s)/t) * (t/n)))) := by refine ⟨rfl, ⟨rfl, (CognitiveAdvantage.average_power_from_task_flow _ n t hn).symm⟩, ?_⟩; field_simp

theorem serviceTimeFloor (e : Demand .joules) (n : Demand .operations) (m : Demand .bytes) (p : Supply .joules) (c : Supply .operations) (b : Supply .bytes) (out t : ℝ) (hn : 0 < out) (he : e.perOutput*out ≤ p.perSecond*t) (hc : n.perOutput*out ≤ c.perSecond*t) (hb : m.perOutput*out ≤ b.perSecond*t) :
    (((t/out) ≥ (max ((e.perOutput) / (p.perSecond)) (max ((n.perOutput) / (c.perSecond)) ((m.perOutput) / (b.perSecond)))))) := by exact budget_floor e n m p c b out t hn he hc hb

theorem transmissionTime (l f j q r i v : ℝ) (hf : 0 < f) (hj : 0 < j) (hr : 0 < r) (hl : l < r*f) (source : l = r*(f*(1-i/j))) (port : v = i/r) :
    (((q/v) = (((q) / (j)) * (((r) ^ 2) / ((r) - ((l) / (f))))))) ∧ (((ElectricalChain.optimalRatio (l/f)) = (max (1 : ℝ) ((2 : ℝ) * ((l) / (f)))))) := by exact ⟨(CognitiveAdvantage.transmission_time_from_ports l f j q r i v hf hj hr hl source port).2, rfl⟩

theorem linearWork (a : ℝ → Reading .linear .coordinate) (f : ℝ → Reading .linear .effort) (s t : ℝ) :
    ((((pathWork f a s t).value) = (∫ u in s..t, (f u).value * deriv (fun z => (a z).value) u))) := by rfl

theorem linearPower (a : ℝ → Reading .linear .coordinate) (f : Reading .linear .effort) (t : ℝ) :
    ((((portPower f (flow a t)).value) = ((f.value) * (deriv (fun z => (a z).value) t)))) := by rfl

theorem rotaryWork (a : ℝ → Reading .rotary .coordinate) (f : ℝ → Reading .rotary .effort) (s t : ℝ) :
    ((((pathWork f a s t).value) = (∫ u in s..t, (f u).value * deriv (fun z => (a z).value) u))) := by rfl

theorem rotaryPower (a : ℝ → Reading .rotary .coordinate) (f : Reading .rotary .effort) (t : ℝ) :
    ((((portPower f (flow a t)).value) = ((f.value) * (deriv (fun z => (a z).value) t)))) := by rfl

theorem electricalWork (a : ℝ → Reading .electrical .coordinate) (f : ℝ → Reading .electrical .effort) (s t : ℝ) :
    ((((pathWork f a s t).value) = (∫ u in s..t, (f u).value * deriv (fun z => (a z).value) u))) := by rfl

theorem electricalPower (a : ℝ → Reading .electrical .coordinate) (f : Reading .electrical .effort) (t : ℝ) :
    ((((portPower f (flow a t)).value) = ((f.value) * (deriv (fun z => (a z).value) t)))) := by rfl

theorem hydraulicWork (a : ℝ → Reading .hydraulic .coordinate) (f : ℝ → Reading .hydraulic .effort) (s t : ℝ) :
    ((((pathWork f a s t).value) = (∫ u in s..t, (f u).value * deriv (fun z => (a z).value) u))) := by rfl

theorem hydraulicPower (a : ℝ → Reading .hydraulic .coordinate) (f : Reading .hydraulic .effort) (t : ℝ) :
    ((((portPower f (flow a t)).value) = ((f.value) * (deriv (fun z => (a z).value) t)))) := by rfl

theorem cognitiveWork (a : ℝ → Reading .cognitive .coordinate) (E : ℝ → Reading .cognitive .effort) (s t : ℝ) :
    ((((pathWork E a s t).value) = (∫ u in s..t, (E u).value * deriv (fun z => (a z).value) u))) := by rfl

theorem cognitivePower (a : ℝ → Reading .cognitive .coordinate) (E : Reading .cognitive .effort) (t : ℝ) :
    ((((portPower E (flow a t)).value) = ((E.value) * (deriv (fun z => (a z).value) t)))) := by rfl

theorem trainingSummary :
    ((((PublishedData.trainingBefore) - (PublishedData.trainingAfter)) = (50 : ℚ))) ∧ (((((PublishedData.trainingBefore) - (PublishedData.trainingAfter)) / (PublishedData.trainingBefore)) = ((50 : ℚ) / (61 : ℚ)))) ∧ (((81.96 : ℚ) < ((100 : ℚ) * (((PublishedData.trainingBefore) - (PublishedData.trainingAfter)) / (PublishedData.trainingBefore)))) ∧ (((100 : ℚ) * (((PublishedData.trainingBefore) - (PublishedData.trainingAfter)) / (PublishedData.trainingBefore))) < (81.97 : ℚ))) := by norm_num [PublishedData.trainingBefore, PublishedData.trainingAfter]

theorem scanningSummary :
    ((((PublishedData.scanningBefore) - (PublishedData.scanningAfter)) = (26 : ℚ))) ∧ (((((PublishedData.scanningBefore) - (PublishedData.scanningAfter)) / (PublishedData.scanningBefore)) = ((26 : ℚ) / (53 : ℚ)))) := by exact ⟨Empirical.scanning_delta, Empirical.scanning_fraction⟩

theorem extractedWorkSummary :
    (((0 : ℚ) < (PublishedData.koskiAll)) ∧ ((PublishedData.koskiAll) < (PublishedData.koskiSuccessful)) ∧ ((PublishedData.koskiSuccessful) < (1 : ℚ))) ∧ ((((PublishedData.koskiSuccessful) - (PublishedData.koskiAll)) = ((3 : ℚ) / (20 : ℚ)))) := by exact ⟨Empirical.koski_reported_order, Empirical.koski_reported_gap⟩

theorem sourceAndConverter (v r j k : ℝ) (hk : 1 ≤ k) :
    (((v-r*j) = ((v) - ((r) * (j))))) ∧ (((k*(v-r*j)) = ((k) * (v-r*j)))) ∧ (((j/k) = ((j) / (k)))) ∧ (((k) ≥ (1 : ℝ))) := by exact ⟨rfl, rfl, rfl, hk⟩

theorem sourceCurrentTime (L V J Q K : ℝ) :
    (((ElectricalChain.loadCurrent L V J K) = (((J) / (K)) * ((1 : ℝ) - ((L/V) / (K)))))) ∧ (((ElectricalChain.taskEnergy L Q) = ((L) * (Q)))) ∧ (((ElectricalChain.completionTime L V J Q K) = (((Q) / (J)) * (((K) ^ 2) / ((K) - (L/V)))))) := by exact ⟨by unfold ElectricalChain.loadCurrent ElectricalChain.sourceCurrent; ring, rfl, ElectricalChain.completion_time_formula ..⟩

theorem sourcePowerPeak (a K : ℝ) :
    (((Conversion.normalizedPower a K) ≤ ((1 : ℝ) / (4 : ℝ)))) ∧ ((((a) > (0 : ℝ))) → (((Conversion.normalizedPower a (2*a)) = ((1 : ℝ) / (4 : ℝ))))) := by exact ⟨Conversion.power_bound a K, Conversion.peak_power a⟩

theorem optimumGap (Q J a K : ℝ) (ha : 0 < a) (hk : a < K) :
    ((((Conversion.time Q J a K) - (Conversion.time Q J a (2*a))) = (((Q) / (J)) * ((((K) - ((2 : ℝ) * (a))) ^ 2) / ((K) - (a)))))) := by exact Conversion.time_gap Q J a K ha hk

theorem pairwiseGap (Q J a x y : ℝ) (hx : a < x) (hy : a < y) :
    ((((Conversion.time Q J a y) - (Conversion.time Q J a x)) = (((Q) / (J)) * ((((y) - (x)) * (((x) * (y)) - ((a) * ((x) + (y))))) / (((y) - (a)) * ((x) - (a))))))) := by exact Conversion.time_difference Q J a x y hx hy

theorem slowdownFactor (a x y : ℝ) (ha : 0 < a) (hx : 2*a ≤ x) (hy : x < y) :
    (((((x) * (y)) - ((a) * ((x) + (y)))) = ((((x) - (a)) * ((y) - (x))) + ((x) * ((x) - ((2 : ℝ) * (a)))))) ∧ (((((x) - (a)) * ((y) - (x))) + ((x) * ((x) - ((2 : ℝ) * (a))))) > (0 : ℝ))) := by exact ⟨by ring, add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))⟩

theorem latencyCrossover (N n C h : ℝ) (hc : 0 < C) (hh : 0 < h) :
    (((((N) / (C)) < (((n) / (C)) + (h)))) ↔ (((C) > (((N) - (n)) / (h))))) := by exact Crossover.fixed_overhead_crossover N n C h hc hh

theorem scalableCrossover (N n m C : ℝ) (hc : 0 < C) :
    (((((N) / (C)) < (((n) + (m)) / (C)))) ↔ (((N) < ((n) + (m))))) := by exact Crossover.scalable_overhead N n m C hc

theorem acquisitionBalance (A u b t : ℝ) :
    (((((A) + ((u) * (t))) < ((u) * (b)))) ↔ (((A) < ((u) * ((b) - (t)))))) := by exact Amortization.break_even A b t u

theorem acquisitionThreshold (A u b t : ℝ) (h : t < b) :
    (((((A) + ((u) * (t))) < ((u) * (b)))) ↔ (((u) > ((A) / ((b) - (t)))))) := by exact Amortization.use_threshold A b t u h

theorem feedbackPremise (work change thermal info : ℝ) (feedback : work ≤ -change + thermal*info) :
    (((work) ≤ (-((change)) + ((thermal) * (info))))) := by exact feedback

theorem visionSummary :
    ((((PublishedData.vitAccuracy) - (PublishedData.bitAccuracy)) = (1.01 : ℚ))) ∧ ((((PublishedData.bitCoreDays) / (PublishedData.vitCoreDays)) = ((99 : ℚ) / (25 : ℚ))) ∧ (((99 : ℚ) / (25 : ℚ)) = (3.96 : ℚ))) := by norm_num [PublishedData.vitAccuracy, PublishedData.bitAccuracy, PublishedData.bitCoreDays, PublishedData.vitCoreDays]

theorem converterBalance (L Q K V J : ℝ) (hk : K ≠ 0) (hv : V ≠ 0) (hj : J ≠ 0) :
    (((((L) / (K)) * ((K) * (Q))) = ((L) * (Q)))) ∧ ((((V) * ((1 : ℝ) - ((ElectricalChain.sourceCurrent L V J K) / (J)))) = ((L) / (K)))) ∧ (((((L) / (K)) * (ElectricalChain.sourceCurrent L V J K)) = ((L) * (ElectricalChain.loadCurrent L V J K)))) := by exact ⟨ElectricalChain.energy_conserved L Q K hk, ElectricalChain.voltage_balance L V J K hv hj, ElectricalChain.power_conserved ..⟩

theorem deliveredPowerTime (L V J Q K : ℝ) (hl : 0 < L) (hv : 0 < V) (hj : 0 < J) (hk : 0 < K) (feasible : L < K*V) :
    (((ElectricalChain.deliveredPower L V J K) = ((((L) * (J)) / (K)) * ((1 : ℝ) - ((L) / ((K) * (V)))))) ∧ (((((L) * (J)) / (K)) * ((1 : ℝ) - ((L) / ((K) * (V))))) > (0 : ℝ))) ∧ (((ElectricalChain.completionTime L V J Q K) = (((L) * (Q)) / (ElectricalChain.deliveredPower L V J K))) ∧ ((((L) * (Q)) / (ElectricalChain.deliveredPower L V J K)) = (((Q) / (J)) * (((K) ^ 2) / ((K) - ((L) / (V))))))) := by have hp := ElectricalChain.delivered_power_formula L V J K; have he := ElectricalChain.energy_over_power L V J Q K hl.ne'; exact ⟨⟨hp, hp ▸ ElectricalChain.delivered_power_positive L V J K hl hv hj hk feasible⟩, he, he.symm.trans (ElectricalChain.completion_time_formula ..)⟩

theorem lightLoadGap (Q J a K : ℝ) (hk : a < K) :
    ((((Conversion.time Q J a K) - (K*Q/J)) = ((K*Q/J) * ((a) / ((K) - (a)))))) := by exact ElectricalChain.light_load_error Q J a K hk

theorem lightLoadBound (Q J a K eps : ℝ) (hq : 0 < Q) (hj : 0 < J) (ha : 0 < a) (hk : 0 < K) (hs : a ≤ eps*K) (he : eps < 1) :
    (((0 : ℝ) ≤ ((Conversion.time Q J a K) - (K*Q/J))) ∧ (((Conversion.time Q J a K) - (K*Q/J)) ≤ ((K*Q/J) * ((eps) / ((1 : ℝ) - (eps)))))) := by exact ElectricalChain.light_load_error_bound Q J a K eps hq hj ha hk he hs

theorem availableSourcePower (v j : ℝ) (hv : 0 < v) (hj : 0 < j) :
    (((v*j/4) = (((v) * (j)) / (4 : ℝ))) ∧ ((((v) * (j)) / (4 : ℝ)) = (((v) ^ 2) / ((4 : ℝ) * (v/j))))) := by exact ⟨rfl, by field_simp⟩

theorem sourceScaling (Q J a K c V : ℝ) :
    (((Conversion.time Q (c*J) a K) = ((Conversion.time Q J a K) / (c)))) ∧ (((((V) * ((c) * (J))) / (4 : ℝ)) = ((c) * (((V) * (J)) / (4 : ℝ))))) := by exact ⟨ElectricalChain.current_scaling Q J a K c, ElectricalChain.peak_power_current_scaling V J c⟩

theorem loadPower (V R L K : ℝ) :
    (((Impedance.viaRatio V R L K) = ((((V) ^ 2) * ((L) / ((K) ^ 2))) / (((R) + ((L) / ((K) ^ 2))) ^ 2)))) := by rfl

theorem impedanceLoss (V R S : ℝ) (hr : 0 < R) (hs : 0 < S) :
    ((((((V) ^ 2) / ((4 : ℝ) * (R))) - (Impedance.delivered V R S)) = ((((V) ^ 2) * (((R) - (S)) ^ 2)) / (((4 : ℝ) * (R)) * (((R) + (S)) ^ 2)))) ∧ (((((V) ^ 2) * (((R) - (S)) ^ 2)) / (((4 : ℝ) * (R)) * (((R) + (S)) ^ 2))) ≥ (0 : ℝ))) := by exact ⟨Impedance.mismatch_gap V R S hr hs, by positivity⟩

theorem reciprocalPower (e j K : ℝ) (hk : K ≠ 0) :
    (((((K) * (e)) * ((j) / (K))) = ((e) * (j)))) := by exact ThinkingSystems.reciprocal_port_power e j K hk

theorem quadraticBand (V R I : ℝ) (hv : 0 < V) (hr : 0 < R) :
    (((I*(V-R*I)) = ((I) * ((V) - ((R) * (I))))) ∧ (((I) * ((V) - ((R) * (I)))) = (((V) * (I)) * ((1 : ℝ) - ((I) / ((V) / (R))))))) ∧ (((I*(V-R*I)) ≤ (((V) ^ 2) / ((4 : ℝ) * (R))))) := by exact ⟨⟨rfl, ThinkingSystems.electrical_source_shape V R I hv.ne'⟩, ThinkingSystems.electrical_power_bound V R I hr⟩

theorem squaredPowerGap (V R I : ℝ) (_hv : 0 < V) (hr : 0 < R) :
    ((((((V) ^ 2) / ((4 : ℝ) * (R))) - ((I) * ((V) - ((R) * (I))))) = ((((((2 : ℝ) * (R)) * (I)) - (V)) ^ 2) / ((4 : ℝ) * (R)))) ∧ (((((((2 : ℝ) * (R)) * (I)) - (V)) ^ 2) / ((4 : ℝ) * (R))) ≥ (0 : ℝ))) := by exact ⟨by field_simp; ring, by positivity⟩

theorem membranePremise (C ext slope : ℝ) (n : ℕ) (ionic : Fin n → ℝ) (balance : C*slope = ext - ∑ i, ionic i) :
    ((((C) * (slope)) = ((ext) - (∑ i, ionic i)))) := by exact balance

theorem switchingPremise (α C V f p : ℝ) (model : p = α*C*V^2*f) :
    (((p) = ((((α) * (C)) * ((V) ^ 2)) * (f)))) := by exact model

theorem energyPerCycle (α C V f : ℝ) (hf : f ≠ 0) :
    (((((((α) * (C)) * ((V) ^ 2)) * (f)) / (f)) = (((α) * (C)) * ((V) ^ 2)))) := by exact ThinkingSystems.cmos_energy_per_cycle α C V f hf

theorem transferMapping (Q J a k : ℝ) (time : ℝ → ℝ) (hk : 1 ≤ k) (mapping : ∀ r, 1 ≤ r → time r = Conversion.time Q J a r) :
    (((time k) = (((Q) / (J)) * (((k) ^ 2) / ((k) - (a)))))) := by exact mapping k hk

theorem electricalPortIntegral (voltage current : ℝ → ℝ) (t T : ℝ) :
    ((((portPower (d := .electrical) ⟨voltage t⟩ ⟨current t⟩).value) = ((voltage t) * (current t)))) ∧ (((∫ u in 0..T, (portPower (d := .electrical) ⟨voltage u⟩ ⟨current u⟩).value) = (∫ u in 0..T, voltage u * current u))) := by exact ⟨rfl,rfl⟩

theorem budgetShares (p q B : ℝ) (hb : B ≠ 0) (hq : q ≠ 0) :
    (((((p) / (B)) / ((q) / (B))) = ((p) / (q)))) := by exact LearningBridge.power_share_ratio p q B hb hq

theorem energyDecomposition (p q t s : ℝ) :
    ((((p*t) / (q*s)) = (((p) / (q)) * ((t) / (s))))) := by exact LearningBridge.advantage_decomposition p q t s

theorem lowerPowerCondition (e g t s : ℝ) (he : 0 < e) (ht : 0 < t) (hs : 0 < s) :
    (((((g) / (s)) < ((e) / (t)))) ↔ ((((g) / (e)) < ((s) / (t))))) := by exact LearningBridge.lower_task_power_iff e g t s he ht hs

theorem pulleyGain :
    (((pulleyPort.gain.value) = ((pulleyPort.outputEffort.value) / (pulleyPort.inputEffort.value))) ∧ (((pulleyPort.outputEffort.value) / (pulleyPort.inputEffort.value)) = ((100 : ℝ) / (50 : ℝ))) ∧ (((100 : ℝ) / (50 : ℝ)) = (2 : ℝ))) := by refine ⟨rfl, ?_⟩; norm_num [pulleyPort]

theorem voltageGain :
    (((transformerPort.gain.value) = ((transformerPort.outputEffort.value) / (transformerPort.inputEffort.value))) ∧ (((transformerPort.outputEffort.value) / (transformerPort.inputEffort.value)) = ((100 : ℝ) / (50 : ℝ))) ∧ (((100 : ℝ) / (50 : ℝ)) = (2 : ℝ))) := by refine ⟨rfl, ?_⟩; norm_num [transformerPort]

theorem startArc :
    (((CognitiveSystem.sortingTask.inputPosition []) = (0))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.direct, CognitiveSystem.pairwise]

theorem startCount :
    ((((CognitiveSystem.acceptedCount CognitiveSystem.sortingTask [[]] : ℝ)) = (0 : ℝ))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.acceptedCount, List.countP_cons, CognitiveSystem.cardsAfter, CognitiveSystem.direct, CognitiveSystem.pairwise, CognitiveSystem.applySortOp]

theorem directArc :
    (((CognitiveSystem.sortingTask.inputPosition CognitiveSystem.direct) = (1))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.direct, CognitiveSystem.pairwise]

theorem directCount :
    ((((CognitiveSystem.acceptedCount CognitiveSystem.sortingTask [CognitiveSystem.direct] : ℝ)) = (1 : ℝ))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.acceptedCount, List.countP_cons, CognitiveSystem.cardsAfter, CognitiveSystem.direct, CognitiveSystem.pairwise, CognitiveSystem.applySortOp]

theorem middleArc :
    (((CognitiveSystem.sortingTask.inputPosition (CognitiveSystem.pairwise.take 1)) = (1))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.direct, CognitiveSystem.pairwise]

theorem middleCount :
    ((((CognitiveSystem.acceptedCount CognitiveSystem.sortingTask [(CognitiveSystem.pairwise.take 1)] : ℝ)) = (0 : ℝ))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.acceptedCount, List.countP_cons, CognitiveSystem.cardsAfter, CognitiveSystem.direct, CognitiveSystem.pairwise, CognitiveSystem.applySortOp]

theorem pairArc :
    (((CognitiveSystem.sortingTask.inputPosition CognitiveSystem.pairwise) = (2))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.direct, CognitiveSystem.pairwise]

theorem pairCount :
    ((((CognitiveSystem.acceptedCount CognitiveSystem.sortingTask [CognitiveSystem.pairwise] : ℝ)) = (1 : ℝ))) := by norm_num [CognitiveSystem.sortingTask, CognitiveSystem.acceptedCount, List.countP_cons, CognitiveSystem.cardsAfter, CognitiveSystem.direct, CognitiveSystem.pairwise, CognitiveSystem.applySortOp]

theorem latencyDefinition (n t : ℝ) :
    (((t/n) = ((t) / (n)))) := by rfl

theorem throughputDefinition (n t : ℝ) :
    (((n/t) = ((n) / (t)))) := by rfl

theorem energyPerOutput (n e : ℝ) :
    (((e/n) = ((e) / (n)))) := by rfl

theorem reciprocalLatency (n t : ℝ) :
    (((n/t) = ((1 : ℝ) / (t/n)))) := by simp

theorem energyFromLatency (n t e : ℝ) (ht : 0 < t) :
    (((e/n) = ((e/t) * (t/n)))) := by field_simp

theorem namedSaving (b a : ℝ) :
    (((CognitiveAdvantage.advantage b a) = ((b) / (a)))) := by rfl

theorem sortingTimeGain :
    (((CognitiveAdvantage.advantage 6 4) = ((6 : ℝ) / (4 : ℝ))) ∧ (((6 : ℝ) / (4 : ℝ)) = (1.5 : ℝ))) := by norm_num [CognitiveAdvantage.advantage, CognitiveAdvantage.serialTime]

theorem sortingEnergyGain :
    (((CognitiveAdvantage.advantage 36 32) = ((36 : ℝ) / (32 : ℝ))) ∧ (((36 : ℝ) / (32 : ℝ)) = (1.125 : ℝ))) := by norm_num [CognitiveAdvantage.advantage, CognitiveAdvantage.serialTime]

theorem oldTimeGain :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime 8 1 1 1) (CognitiveAdvantage.serialTime 2 4 1 1)) = ((9 : ℝ) / (6 : ℝ))) ∧ (((9 : ℝ) / (6 : ℝ)) = (1.5 : ℝ))) := by norm_num [CognitiveAdvantage.advantage, CognitiveAdvantage.serialTime]

theorem inheritedTimeGain :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime 8 1 4 1) (CognitiveAdvantage.serialTime 2 4 4 1)) = ((3 : ℝ) / (4.5 : ℝ))) ∧ (((3 : ℝ) / (4.5 : ℝ)) = ((2 : ℝ) / (3 : ℝ)))) := by norm_num [CognitiveAdvantage.advantage, CognitiveAdvantage.serialTime]

theorem retunedTimeGain :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime 8 1 4 1) (CognitiveAdvantage.serialTime 5 1 4 1)) = ((3 : ℝ) / (2.25 : ℝ))) ∧ (((3 : ℝ) / (2.25 : ℝ)) = ((4 : ℝ) / (3 : ℝ)))) := by norm_num [CognitiveAdvantage.advantage, CognitiveAdvantage.serialTime]

theorem timeSavingDefinition (a i : ℝ) :
    (((CognitiveAdvantage.advantage a i) = ((a) / (i)))) := by rfl

theorem differentialWork (a : ℝ → Reading .cognitive .coordinate) (E : Reading .cognitive .effort) (t dt : ℝ) :
    ((((E.value) * ((flow a t).value * dt)) = (((E.value) * ((flow a t).value)) * (dt)))) := by ring

theorem jointBalance (t a b ab : ℝ) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b) (hab : 0 < ab) (product : CognitiveAdvantage.advantage t ab = CognitiveAdvantage.advantage t a * CognitiveAdvantage.advantage t b) :
    ((((t) * (ab)) = ((a) * (b)))) := by exact (CognitiveAdvantage.joint_advantage_eq_product t a b ab ht ha hb hab).mp product

theorem transferTie (x y d e c b : ℝ) (hc : 0 < c) (hb : 0 < b) (he : 0 < e) (tie : CognitiveAdvantage.serialTime x (y+e) c b = CognitiveAdvantage.serialTime (x+d) y c b) :
    ((((c) / (b)) = ((d) / (e)))) := by exact (CognitiveAdvantage.inherited_rankings x y d e c b hc hb he).2.1.mp tie

theorem integratedPower (task : CognitiveSystem.Task S) (run : CognitiveSystem.Trajectory S) (s t : ℝ) :
    (((CognitiveSystem.work task run s t) = (∫ u in s..t, CognitiveSystem.power task run u))) := by rfl

theorem derivativePower (task : CognitiveSystem.Task S) (run : CognitiveSystem.Trajectory S) (s t : ℝ) (h : Continuous (CognitiveSystem.power task run)) :
    (((deriv (CognitiveSystem.work task run s) t) = (CognitiveSystem.power task run t))) := by exact (CognitiveSystem.work_has_derivative_power task run s t h).deriv

theorem coordinateWork (task : CognitiveSystem.Task S) (run : CognitiveSystem.Trajectory S) (s t : ℝ) (E : ℝ → ℝ) (hE : Continuous E) (ha : Differentiable ℝ (task.inputPosition ∘ run.state)) (hm : ∀ u, run.effort u = E (task.inputPosition (run.state u))) (hp : IntervalIntegrable (CognitiveSystem.power task run) MeasureTheory.volume s t) :
    (((CognitiveSystem.work task run s t) = (∫ z in task.inputPosition (run.state s)..task.inputPosition (run.state t), E z))) := by exact CognitiveSystem.work_eq_arc_integral task run E s t hE ha hm hp

theorem finiteStepWork (task : CognitiveSystem.Task S) (states : ℕ → S) (E : ℕ → ℝ) (n : ℕ) :
    (((CognitiveSystem.discreteWork task states E n) = (∑ i ∈ Finset.range n, E i * (task.inputPosition (states (i+1)) - task.inputPosition (states i))))) := by rfl

theorem linearSourcePremise (L F J r u : ℝ) (source : L = r*(F*(1-u/J))) :
    (((L) = (((r) * (F)) * ((1 : ℝ) - ((u) / (J)))))) := by linear_combination source

theorem reciprocalFlow (u r : ℝ) (v : ℝ) (port : v = u/r) :
    (((v) = ((u) / (r)))) := by exact port

theorem solvedSourceFlow (L F J r u : ℝ) (hf : 0 < F) (hj : 0 < J) (hr : 0 < r) (source : L = r*(F*(1-u/J))) :
    (((u) = ((J) * ((1 : ℝ) - ((L) / ((r) * (F))))))) := by field_simp at source ⊢; linarith only [source]

theorem loadWorkMechanical (l : Reading .linear .effort) (q : Reading .linear .coordinate) :
    ((((constantWork l q).value) = ((l.value) * (q.value)))) := by rfl

theorem loadWorkElectrical (l : Reading .electrical .effort) (q : Reading .electrical .coordinate) :
    ((((constantWork l q).value) = ((l.value) * (q.value)))) := by rfl

theorem costFactor (B A : ℝ) :
    (((CognitiveAdvantage.advantage B A) = ((B) / (A)))) := by rfl

theorem costChain (B I A : ℝ) (hi : 0 < I) :
    ((((CognitiveAdvantage.advantage B I) * (CognitiveAdvantage.advantage I A)) = (CognitiveAdvantage.advantage B A))) := by exact CognitiveAdvantage.conditional_advantages_compose B I A hi

theorem throughputGain (T U N : ℝ) (ht : 0 < T) (hu : 0 < U) (hn : 0 < N) :
    (((CognitiveAdvantage.advantage (T/N) (U/N)) = (((T) / (N)) / ((U) / (N)))) ∧ ((((T) / (N)) / ((U) / (N))) = (((N) / (U)) / ((N) / (T))))) := by exact ⟨rfl, CognitiveAdvantage.time_advantage_eq_rate_gain N T U hn ht hu⟩

theorem serialDefinition (x y c b : ℝ) :
    (((CognitiveAdvantage.serialTime x y c b) = (((x) / (c)) + ((y) / (b))))) := by rfl

theorem serialDifference (x y d e c b : ℝ) :
    ((((CognitiveAdvantage.serialTime x (y+e) c b) - (CognitiveAdvantage.serialTime (x+d) y c b)) = (((e) / (b)) - ((d) / (c))))) := by exact CognitiveAdvantage.inherited_gap ..

theorem equalInitialTime :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime 8 1 1 1) (CognitiveAdvantage.serialTime 2 4 1 1)) = ((3 : ℝ) / (2 : ℝ)))) := by exact CognitiveAdvantage.equal_initial_advantage_opposite_transfer.1

theorem meanPowerIdentity (E N T : ℝ) (hn : 0 < N) :
    (((((E) / (N)) * ((N) / (T))) = ((E) / (T)))) := by exact CognitiveAdvantage.average_power_from_task_flow E N T hn

theorem sourceResistance (V J : ℝ) :
    (((V/J) = ((V) / (J)))) := by rfl

theorem normalizedLoad (L V : ℝ) :
    (((L/V) = ((L) / (V)))) := by rfl

theorem normalizedPower (a K : ℝ) :
    (((Conversion.normalizedPower a K) = (((a) / (K)) * ((1 : ℝ) - ((a) / (K)))))) := by rfl

theorem loadFraction (a K : ℝ) :
    (((a/K) = ((a) / (K)))) := by rfl

theorem quadraticSquare (x : ℝ) :
    ((((x) * ((1 : ℝ) - (x))) = (((1 : ℝ) / (4 : ℝ)) - (((x) - ((1 : ℝ) / (2 : ℝ))) ^ 2))) ∧ ((((1 : ℝ) / (4 : ℝ)) - (((x) - ((1 : ℝ) / (2 : ℝ))) ^ 2)) ≤ ((1 : ℝ) / (4 : ℝ)))) := by exact ⟨by ring, by nlinarith [sq_nonneg (x-1/2)]⟩

theorem peakLoadFraction (a : ℝ) (ha : 0 < a) :
    (((a/(2*a)) = ((1 : ℝ) / (2 : ℝ)))) := by field_simp

theorem normalizedOutputPower (L V J K : ℝ) (hv : 0 < V) (hj : 0 < J) (hk : 0 < K) :
    (((Conversion.normalizedPower (L/V) K) = ((ElectricalChain.deliveredPower L V J K) / ((V) * (J))))) := by rw [ElectricalChain.delivered_power_formula]; unfold Conversion.normalizedPower; field_simp

theorem sourcePeakOutput (V J : ℝ) (hv : 0 < V) (hj : 0 < J) :
    ((((J/2)*(V-(V/J)*(J/2))) = (((V) * (J)) / (4 : ℝ)))) := by field_simp; ring

theorem peakTime (a Q J : ℝ) (ha : 0 < a) :
    (((Conversion.time Q J a (2*a)) = ((((4 : ℝ) * (a)) * (Q)) / (J)))) := by unfold Conversion.time; field_simp; ring

theorem optimalSetting (a : ℝ) :
    (((ElectricalChain.optimalRatio a) = (max (1 : ℝ) ((2 : ℝ) * (a))))) := by rfl

theorem generationBudget :
    ((((PublishedData.baselineGenerations) / (PublishedData.adaptiveGenerations)) = (4 : ℚ))) := by exact AIEvidence.adaptive_generation_ratio

theorem chargeWork (L Q : ℝ) :
    (((ElectricalChain.taskEnergy L Q) = ((L) * (Q)))) := by rfl

theorem chargeTimePower (L V J Q K : ℝ) (hl : 0 < L) :
    (((ElectricalChain.completionTime L V J Q K) = ((ElectricalChain.taskEnergy L Q) / (ElectricalChain.deliveredPower L V J K))) ∧ (((ElectricalChain.taskEnergy L Q) / (ElectricalChain.deliveredPower L V J K)) = ((Q) / (ElectricalChain.loadCurrent L V J K)))) := by have h := ElectricalChain.energy_over_power L V J Q K hl.ne'; exact ⟨h,h.symm⟩

theorem sourceVoltage (v i J : ℝ) :
    (((v*(1-i/J)) = ((v) * ((1 : ℝ) - ((i) / (J)))))) := by rfl

theorem converterVoltage (L V J K : ℝ) (hv : V ≠ 0) (hj : J ≠ 0) :
    (((V*(1-ElectricalChain.sourceCurrent L V J K/J)) = ((L) / (K)))) := by exact ElectricalChain.voltage_balance L V J K hv hj

theorem converterCurrent (L V J K : ℝ) :
    (((ElectricalChain.loadCurrent L V J K) = ((ElectricalChain.sourceCurrent L V J K) / (K)))) := by rfl

theorem sourceCurrent (L V J K : ℝ) :
    (((ElectricalChain.sourceCurrent L V J K) = ((J) * ((1 : ℝ) - ((L) / ((K) * (V))))))) := by rfl

theorem loadCurrent (L V J K : ℝ) :
    (((ElectricalChain.loadCurrent L V J K) = ((ElectricalChain.sourceCurrent L V J K) / (K)))) := by rfl

theorem zeroCurrent (V J K : ℝ) (hv : V ≠ 0) (hk : K ≠ 0) :
    (((ElectricalChain.loadCurrent (K*V) V J K) = (0 : ℝ))) := by exact ElectricalChain.zero_current_at_threshold V J K hv hk

theorem solvedLoadCurrent (L V J K : ℝ) :
    (((ElectricalChain.loadCurrent L V J K) = (((J) / (K)) * ((1 : ℝ) - ((L) / ((K) * (V))))))) := by unfold ElectricalChain.loadCurrent ElectricalChain.sourceCurrent; ring

theorem outputPower (L V J K : ℝ) :
    (((ElectricalChain.deliveredPower L V J K) = ((L) * (ElectricalChain.loadCurrent L V J K)))) := by rfl

theorem outputChargeTime (L V J K : ℝ) (Q : ℝ) :
    (((ElectricalChain.completionTime L V J Q K) = ((Q) / (ElectricalChain.loadCurrent L V J K)))) := by rfl

theorem positiveLoad (L V : ℝ) (hl : 0 < L) (hv : 0 < V) :
    (((L/V) = ((L) / (V))) ∧ (((L) / (V)) > (0 : ℝ))) := by exact ⟨rfl, div_pos hl hv⟩

theorem lightLoadEstimate (K Q J : ℝ) :
    (((K*Q/J) = (((K) * (Q)) / (J)))) := by rfl

theorem feasibleLoad (L V K : ℝ) (feasible : L/V < K) :
    (((L/V) = ((L) / (V))) ∧ (((L) / (V)) < (K))) := by exact ⟨rfl,feasible⟩

theorem voltageCurrentPower (v : Reading .electrical .effort) (i : Reading .electrical .flow) :
    ((((portPower v i).value) = ((v.value) * (i.value)))) := by rfl

theorem taskEnergyRate (P r E : ℝ) (hr : r ≠ 0) (h : P = r*E) :
    (((E) = ((P) / (r)))) := by exact ThinkingSystems.task_energy_from_power P r E hr h

theorem steadyChargeWork (V Q : ℝ) :
    ((((constantWork (d := .electrical) ⟨V⟩ ⟨Q⟩).value) = ((V) * (Q)))) := by rfl

theorem steadyInputEnergy (V I T : ℝ) :
    (((∫ _ in (0:ℝ)..T, (portPower (d := .electrical) ⟨V⟩ ⟨I⟩).value) = (((V) * (I)) * (T)))) := by rw [constant_input_energy]; ring

theorem beforeShare :
    ((((10 : ℝ) / (20 : ℝ)) = ((1 : ℝ) / (2 : ℝ)))) := by norm_num

theorem afterShare :
    ((((4 : ℝ) / (20 : ℝ)) = ((1 : ℝ) / (5 : ℝ)))) := by norm_num

theorem powerSaving :
    ((((10 : ℝ) / (4 : ℝ)) = ((5 : ℝ) / (2 : ℝ)))) := by norm_num

theorem energySaving :
    ((((10 : ℝ) / (2 : ℝ)) = (5 : ℝ))) := by norm_num

theorem adaptedPower :
    ((((2 : ℝ) / ((1 : ℝ) / (2 : ℝ))) = (4 : ℝ))) := by norm_num

theorem energyFactor :
    ((((10:ℝ)/2) = (5 : ℝ))) := by norm_num

theorem powerFactor :
    ((((10:ℝ)/4) = (2.5 : ℝ))) := by norm_num

theorem timeFactor :
    ((((1:ℝ)/(1/2)) = (2 : ℝ))) := by norm_num

theorem energyTimesPower (P t : ℝ) :
    (((P*t) = ((P) * (t)))) := by rfl

theorem reflectedLoad (L K : ℝ) :
    (((L/K^2) = ((L) / ((K) ^ 2)))) := by rfl

theorem reflectionRatio (L K : ℝ) (hk : K ≠ 0) :
    (((((L) / (K)) / (K)) = ((L) / ((K) ^ 2)))) := by exact Impedance.reflected_resistance L K hk

theorem matchedPower (V R L K : ℝ) (hr : 0 < R) (hk : K ≠ 0) (h : L = R*K^2) :
    (((Impedance.viaRatio V R L K) = (((V) ^ 2) / ((4 : ℝ) * (R))))) := by exact Impedance.matched_ratio V R L K hr hk h

theorem optimalResistiveRatio (L R K : ℝ) (hr : 0 < R) (hk : 0 < K) (h : L = R*K^2) :
    (((K) = (Real.sqrt (L/R)))) := by rw [h, mul_div_cancel_left₀ _ hr.ne', Real.sqrt_sq hk.le]

theorem impedanceFactor :
    ((((100 : ℝ) / (64 : ℝ)) = ((25 : ℝ) / (16 : ℝ)))) := by norm_num

theorem timeFromEnergy (P T E : ℝ) (hp : P ≠ 0) (h : E = P*T) :
    (((T) = ((E) / (P)))) := by rw [h]; field_simp

theorem strictRecovery (n s A : ℝ) (recovered : A-n*s < 0) :
    ((((n) * (s)) > (A))) := by linarith

theorem forwardFlow (l f j q r i v : ℝ) (hf : 0 < f) (hj : 0 < j) (hr : 0 < r) (hl : l < r*f) (source : l = r*(f*(1-i/j))) (port : v = i/r) :
    (((v) > (0 : ℝ))) := by exact (CognitiveAdvantage.transmission_time_from_ports l f j q r i v hf hj hr hl source port).1

theorem savingAboveOne (B A : ℝ) (ha : 0 < A) (saved : A < B) :
    (((CognitiveAdvantage.advantage B A) > (1 : ℝ))) := by exact (CognitiveAdvantage.advantage_iff_saving B A ha).mpr saved

theorem lowerCost (B A : ℝ) (ha : 0 < A) (gain : 1 < CognitiveAdvantage.advantage B A) :
    (((A) < (B))) := by exact (CognitiveAdvantage.advantage_iff_saving B A ha).mp gain

theorem positiveRateProduct (b c : ℝ) (hb : 0 < b) (hp : 0 < c) :
    ((((b) * (c)) > (0 : ℝ))) := by exact mul_pos hb hp

theorem positiveTrafficProduct (b e : ℝ) (hb : 0 < b) (hp : 0 < e) :
    ((((b) * (e)) > (0 : ℝ))) := by exact mul_pos hb hp

theorem belowThresholdGain (x y d e w s b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (hs : 0 < s) (hb : 0 < b) (he : 0 < e) (low : w/b < d/e) (high : d/e < s/b) :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime (x+d) y w b) (CognitiveAdvantage.serialTime x (y+e) w b)) > (1 : ℝ))) := by exact (CognitiveAdvantage.inherited_advantage_crosses_one x y d e w s b hx hy hw hs hb he low high).1

theorem aboveThresholdGain (x y d e w s b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < w) (hs : 0 < s) (hb : 0 < b) (he : 0 < e) (low : w/b < d/e) (high : d/e < s/b) :
    (((CognitiveAdvantage.advantage (CognitiveAdvantage.serialTime (x+d) y s b) (CognitiveAdvantage.serialTime x (y+e) s b)) < (1 : ℝ))) := by exact (CognitiveAdvantage.inherited_advantage_crosses_one x y d e w s b hx hy hw hs hb he low high).2

theorem workAll :
    (((PublishedData.koskiAll) = ((3 : ℚ) / (4 : ℚ)))) := by norm_num [PublishedData.koskiAll]

theorem workSuccessful :
    (((PublishedData.koskiSuccessful) = ((9 : ℚ) / (10 : ℚ)))) := by norm_num [PublishedData.koskiSuccessful]

theorem orderedMeans (b a B A e : ℝ) (hb : B-e ≤ b) (ha : a ≤ A+e) (hg : 2*e < B-A) :
    (((a) < (b))) := by exact Empirical.reduction_robust_to_bounded_error b a B A e hb ha hg

theorem boundedDifference (b a B A e : ℝ) (hb : B-e ≤ b) (ha : a ≤ A+e) (hg : 2*e < B-A) :
    ((((b) - (a)) ≥ (((B) - (A)) - ((2 : ℝ) * (e)))) ∧ ((((B) - (A)) - ((2 : ℝ) * (e))) > (0 : ℝ))) := by constructor <;> linarith

theorem conditionalProxy (m p : ℝ) (hm : m < 1) (hp : 7 < p) :
    ((((m) / (p)) < ((1 : ℝ) / (7 : ℝ)))) := by exact Empirical.proxy_ratio_bound m p hm hp

theorem positivePerformance (p : ℝ) (hp : 7 < p) :
    (((p) > (0 : ℝ))) := by linarith

theorem proxyNumerator (m p : ℝ) (hm : m < 1) (hp : 7 < p) :
    ((((p) / (7 : ℝ)) > (1 : ℝ)) ∧ ((1 : ℝ) > (m))) := by constructor <;> linarith

theorem minimumAtPeak (Q J a K : ℝ) (hq : 0 < Q) (hj : 0 < J) (ha : 0 < a) (hk : a < K) :
    (((Conversion.time Q J a (2*a)) ≤ (Conversion.time Q J a K))) := by exact Conversion.minimum_at_double_load Q J a K hq hj ha hk

theorem aboveOptimum (Q J a x y : ℝ) (hq : 0 < Q) (hj : 0 < J) (ha : 0 < a) (hx : 2*a ≤ x) (hy : x < y) :
    (((Conversion.time Q J a x) < (Conversion.time Q J a y))) := by exact Conversion.time_increases_above_optimum Q J a x y hq hj ha hx hy

theorem unityOptimal (Q J a K : ℝ) (hq : 0 < Q) (hj : 0 < J) (ha : 0 < a) (low : 2*a ≤ 1) (hk : 1 ≤ K) :
    (((Conversion.time Q J a 1) ≤ (Conversion.time Q J a K))) := by exact Conversion.unity_ratio_optimal Q J a K hq hj ha low hk

theorem positiveSaving (b a : ℝ) (h : a < b) :
    ((((b) - (a)) > (0 : ℝ))) := by exact sub_pos.mpr h

theorem timeWithOverhead (E s P h : ℝ) (hp : 0 < P) (hh : 0 < h) (high : s/h < P) :
    ((((E) / (P)) < ((((E) - (s)) / (P)) + (h)))) := by exact (ElectricalChain.energy_latency_crossover E s P h hp hh).mpr high

theorem capacityThreshold (E s P h : ℝ) (hp : 0 < P) (hh : 0 < h) (gap : E/P < (E-s)/P+h) :
    (((P) > ((s) / (h)))) := by exact (ElectricalChain.energy_latency_crossover E s P h hp hh).mp gap

theorem converterFeasible (L V J K : ℝ) (hv : 0 < V) (hj : 0 < J) (hk : 0 < K) (feasible : L < K*V) :
    (((ElectricalChain.loadCurrent L V J K) > (0 : ℝ))) := by exact (ElectricalChain.positive_current_iff L V J K hv hj hk).mpr feasible

theorem forwardLoadBound (L V J K : ℝ) (hv : 0 < V) (hj : 0 < J) (hk : 0 < K) (forward : 0 < ElectricalChain.loadCurrent L V J K) :
    (((L) < ((K) * (V)))) := by exact (ElectricalChain.positive_current_iff L V J K hv hj hk).mp forward

theorem electricalSlowdown (L V J Q K : ℝ) (hl : 0 < L) (hv : 0 < V) (hj : 0 < J) (hq : 0 < Q) (light : 2*(L/V) ≤ 1) (hk : 1 < K) :
    (((ElectricalChain.completionTime L V J Q 1) < (ElectricalChain.completionTime L V J Q K))) := by exact ElectricalChain.inherited_conversion_slower L V J Q K hl hv hj hq light hk

theorem roundedPenalty :
    (((2.285 : ℝ) < ((16 : ℝ) / (7 : ℝ))) ∧ (((16 : ℝ) / (7 : ℝ)) < (2.295 : ℝ))) := by norm_num

theorem mappedSlowdown (Q J a K : ℝ) (T : ℝ → ℝ) (hq : 0 < Q) (hj : 0 < J) (ha : 0 < a) (low : 2*a ≤ 1) (hk : 1 < K) (mapping : ∀ k, 1 ≤ k → T k = Conversion.time Q J a k) :
    (((T 1) < (T K))) := by exact ThinkingSystems.conditional_thinking_system_slowdown T Q J a K hq hj ha low hk mapping

theorem crossMultipliedPower (e g t s : ℝ) (hs : 0 < s) (ht : 0 < t) (lower : g/s < e/t) :
    ((((g) * (t)) < ((e) * (s)))) := by exact (div_lt_div_iff₀ hs ht).mp lower

theorem fixedPowerSaving (e g P : ℝ) (saving : g < e) (hp : 0 < P) :
    ((((g) / (P)) < ((e) / (P)))) := by exact LearningBridge.energy_saving_alone_persists e g P saving hp

theorem mazeTimeBound (b a : ℝ) (hb : 60 < b) (ha : 0 < a) (hm : a < 20) :
    ((((b) / (a)) > (3 : ℝ))) := by exact (lt_div_iff₀ ha).mpr (by linarith)

theorem minutesPerAccepted (T N A : ℝ) (hA : 0 < A) (hN : 0 < N) :
    (((T/N) = ((T) / (N))) ∧ (((T) / (N)) = ((T/A) / (N/A))) ∧ (((T/A) / (N/A)) = ((T/A) / (N/A))) ∧ (((T/A) / (N/A)) = (AIEvidence.minutesPerPass (T/A) (100*(N/A))))) := by unfold AIEvidence.minutesPerPass; refine ⟨rfl, ?_, rfl, ?_⟩ <;> field_simp

theorem standardHarnessGain (r : PublishedData.FreehandRow) :
    (((AIEvidence.standardGain r) = ((AIEvidence.freehandTime r) / (AIEvidence.standardTime r)))) := by rfl

theorem harnessTimePenalty (reference standard : ℝ) :
    ((((100 : ℝ) * (((standard) / (reference)) - (1 : ℝ))) = ((100 : ℝ) * (((1 : ℝ) / (CognitiveAdvantage.advantage reference standard)) - (1 : ℝ))))) := by rw [CognitiveAdvantage.advantage, one_div, inv_div]

theorem equalCognitiveWork (E0 E1 : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (same : constantWork E0 a = constantWork E1 b) :
    ((((E0.value) * (a.value)) = ((E1.value) * (b.value)))) := by exact congrArg Reading.value same

theorem equalWorkGain (E0 E1 : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (hE : 0 < E1.value) (ha : 0 < a.value) (same : constantWork E0 a = constantWork E1 b) :
    ((((effortGain E0 E1 hE).value) = ((E0.value) / (E1.value))) ∧ (((E0.value) / (E1.value)) = ((b.value) / (a.value)))) := by exact ⟨rfl, effort_ratio_of_equal_work E0 E1 a b hE ha same⟩

theorem liftDisplacement (a b : Reading .linear .coordinate) :
    ((((displacement a b).value) = ((b.value) - (a.value)))) := by rfl

theorem liftMeanVelocity (a : Reading .linear .coordinate) (t : ℝ) (_ht : 0 < t) :
    ((((meanFlow a t).value) = ((a.value) / (t)))) := by rfl

theorem liftVelocity (q : ℝ → Reading .linear .coordinate) (t : ℝ) (_hq : DifferentiableAt ℝ (fun u => (q u).value) t) :
    ((((flow q t).value) = ((flow q t).value)) ∧ (((flow q t).value) = (deriv (fun u => (q u).value) t))) := by exact ⟨rfl, rfl⟩

theorem liftAcceleration (q : ℝ → Reading .linear .coordinate) (t : ℝ) (_hq : Differentiable ℝ (fun u => (q u).value)) (_hv : DifferentiableAt ℝ (fun u => (flow q u).value) t) :
    ((((acceleration q t).value) = (deriv (fun u => (flow q u).value) t)) ∧ ((deriv (fun u => (flow q u).value) t) = (deriv (deriv (fun u => (q u).value)) t))) := by exact ⟨rfl, rfl⟩

theorem liftFixedWork (f : Reading .linear .effort) (q : ℝ → Reading .linear .coordinate) (s t : ℝ) (hq : Differentiable ℝ (fun u => (q u).value)) (hi : IntervalIntegrable (fun u => (portPower f (flow q u)).value) MeasureTheory.volume s t) :
    ((((pathWork (fun _ => f) q s t).value) = ((f.value) * ((displacement (q s) (q t)).value)))) := by exact fixed_path_work q f s t hq hi

theorem liftInstantPower (f : Reading .linear .effort) (v : Reading .linear .flow) :
    ((((portPower f v).value) = ((f.value) * (v.value)))) := by rfl

theorem liftMeanPower (f : Reading .linear .effort) (a : Reading .linear .coordinate) (t : ℝ) (_ht : 0 < t) :
    ((((meanPower (constantWork f a) t).value) = (((constantWork f a).value) / (t))) ∧ ((((constantWork f a).value) / (t)) = ((f.value) * ((meanFlow a t).value)))) := by exact ⟨rfl, congrArg Reading.value (constant_mean_power f a t)⟩

theorem liftRate (f : Reading .linear .effort) (v : Reading .linear .flow) (hf : 0 < f.value) :
    (((v.value) = (((portPower f v).value) / (f.value)))) := by exact rate_from_power f v hf

theorem liftRateChange (f g : Reading .linear .effort) (v u : Reading .linear .flow) (hf : 0 < f.value) (hg : 0 < g.value) (hv : 0 < v.value) :
    ((((u.value) / (v.value)) = ((((portPower g u).value) / ((portPower f v).value)) * ((f.value) / (g.value))))) := by exact rate_change f g v u hf hg hv

theorem liftDurationChange (a b : Reading .linear .coordinate) (s t : ℝ) (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t) :
    ((((t) / (s)) = (((b.value) / (a.value)) * (((meanFlow a s).value) / ((meanFlow b t).value))))) := by exact duration_change a b s t ha hb hs ht

theorem taskDisplacement (a b : Reading .cognitive .coordinate) :
    ((((displacement a b).value) = ((b.value) - (a.value)))) := by rfl

theorem taskMeanVelocity (a : Reading .cognitive .coordinate) (t : ℝ) (_ht : 0 < t) :
    ((((meanFlow a t).value) = ((a.value) / (t)))) := by rfl

theorem taskVelocity (q : ℝ → Reading .cognitive .coordinate) (t : ℝ) (_hq : DifferentiableAt ℝ (fun u => (q u).value) t) :
    ((((flow q t).value) = ((flow q t).value)) ∧ (((flow q t).value) = (deriv (fun u => (q u).value) t))) := by exact ⟨rfl, rfl⟩

theorem taskAcceleration (q : ℝ → Reading .cognitive .coordinate) (t : ℝ) (_hq : Differentiable ℝ (fun u => (q u).value)) (_hv : DifferentiableAt ℝ (fun u => (flow q u).value) t) :
    ((((acceleration q t).value) = (deriv (fun u => (flow q u).value) t)) ∧ ((deriv (fun u => (flow q u).value) t) = (deriv (deriv (fun u => (q u).value)) t))) := by exact ⟨rfl, rfl⟩

theorem taskFixedWork (f : Reading .cognitive .effort) (q : ℝ → Reading .cognitive .coordinate) (s t : ℝ) (hq : Differentiable ℝ (fun u => (q u).value)) (hi : IntervalIntegrable (fun u => (portPower f (flow q u)).value) MeasureTheory.volume s t) :
    ((((pathWork (fun _ => f) q s t).value) = ((f.value) * ((displacement (q s) (q t)).value)))) := by exact fixed_path_work q f s t hq hi

theorem taskInstantPower (f : Reading .cognitive .effort) (v : Reading .cognitive .flow) :
    ((((portPower f v).value) = ((f.value) * (v.value)))) := by rfl

theorem taskMeanPower (f : Reading .cognitive .effort) (a : Reading .cognitive .coordinate) (t : ℝ) (_ht : 0 < t) :
    ((((meanPower (constantWork f a) t).value) = (((constantWork f a).value) / (t))) ∧ ((((constantWork f a).value) / (t)) = ((f.value) * ((meanFlow a t).value)))) := by exact ⟨rfl, congrArg Reading.value (constant_mean_power f a t)⟩

theorem taskRate (f : Reading .cognitive .effort) (v : Reading .cognitive .flow) (hf : 0 < f.value) :
    (((v.value) = (((portPower f v).value) / (f.value)))) := by exact rate_from_power f v hf

theorem taskRateChange (f g : Reading .cognitive .effort) (v u : Reading .cognitive .flow) (hf : 0 < f.value) (hg : 0 < g.value) (hv : 0 < v.value) :
    ((((u.value) / (v.value)) = ((((portPower g u).value) / ((portPower f v).value)) * ((f.value) / (g.value))))) := by exact rate_change f g v u hf hg hv

theorem taskDurationChange (a b : Reading .cognitive .coordinate) (s t : ℝ) (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t) :
    ((((t) / (s)) = (((b.value) / (a.value)) * (((meanFlow a s).value) / ((meanFlow b t).value))))) := by exact duration_change a b s t ha hb hs ht

theorem liftDifferential (q : ℝ → Reading .linear .coordinate) (f : Reading .linear .effort) (t dt : ℝ) :
    ((((f.value) * ((flow q t).value * dt)) = (((f.value) * ((flow q t).value)) * (dt)))) := by ring

theorem liftPathPower (q : ℝ → Reading .linear .coordinate) (f : ℝ → Reading .linear .effort) (s t : ℝ) (hp : Continuous (fun u => (portPower (f u) (flow q u)).value)) :
    ((((pathWork f q s t).value) = (∫ u in s..t, (f u).value * (flow q u).value))) ∧ (((deriv (fun z => (pathWork f q s z).value) t) = ((portPower (f t) (flow q t)).value))) := by exact ⟨rfl, (intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable s t) hp.aestronglyMeasurable.stronglyMeasurableAtFilter hp.continuousAt).deriv⟩

theorem liftTiming (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hp : meanPower (constantWork pulleyPort.inputEffort pulleyPort.inputMotion) t = meanPower (constantWork pulleyPort.outputEffort pulleyPort.outputMotion) s) :
    (((((meanFlow pulleyPort.inputMotion t).value) / ((meanFlow pulleyPort.outputMotion s).value)) = (pulleyPort.gain.value)) ∧ ((pulleyPort.gain.value) = (2 : ℝ))) ∧ (((t) = (s))) := by exact ⟨⟨(ideal_timing pulleyPort s t hs ht hp).1, pulleyGain.1.trans (pulleyGain.2.1.trans pulleyGain.2.2)⟩, (ideal_timing pulleyPort s t hs ht hp).2⟩

theorem taskTiming (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hp : meanPower (constantWork sortingPort.inputEffort sortingPort.inputMotion) t = meanPower (constantWork sortingPort.outputEffort sortingPort.outputMotion) s) :
    (((((meanFlow sortingPort.inputMotion t).value) / ((meanFlow sortingPort.outputMotion s).value)) = (sortingPort.gain.value)) ∧ ((sortingPort.gain.value) = (2 : ℝ))) ∧ (((t) = (s))) := by exact ⟨⟨(ideal_timing sortingPort s t hs ht hp).1, sortingEffortGain.1.trans (sortingEffortGain.2.1.trans sortingEffortGain.2.2)⟩, (ideal_timing sortingPort s t hs ht hp).2⟩

theorem forceOutput (o i : Reading .linear .effort) (hi : 0 < i.value) :
    (((o.value) = (((effortGain o i hi).value) * (i.value)))) := by exact output_effort o i hi

theorem voltageOutput (o i : Reading .electrical .effort) (hi : 0 < i.value) :
    (((o.value) = (((effortGain o i hi).value) * (i.value)))) := by exact output_effort o i hi

theorem cognitiveOutput (o i : Reading .cognitive .effort) (hi : 0 < i.value) :
    (((o.value) = (((effortGain o i hi).value) * (i.value)))) := by exact output_effort o i hi

theorem liftTransfer :
    ((((constantWork pulleyPort.inputEffort pulleyPort.inputMotion).value) = ((constantWork pulleyPort.outputEffort pulleyPort.outputMotion).value)) ∧ (((constantWork pulleyPort.outputEffort pulleyPort.outputMotion).value) = (100 : ℝ))) := by exact ⟨pulleyPort.balance, by norm_num [constantWork, pulleyPort]⟩

theorem transformerTransfer :
    ((((workAtMeanPower (portPower transformerPort.inputEffort transformerPort.inputMotion) 1).value) = ((workAtMeanPower (portPower transformerPort.outputEffort transformerPort.outputMotion) 1).value)) ∧ (((workAtMeanPower (portPower transformerPort.outputEffort transformerPort.outputMotion) 1).value) = (100 : ℝ))) := by exact ⟨congrArg Reading.value (balanced_interval transformerPort 1), by norm_num [workAtMeanPower, portPower, transformerPort]⟩

theorem cognitiveTransfer :
    (((CognitiveSystem.sortWork CognitiveSystem.pairwise (fun _ => sortingPort.inputEffort.value)) = (CognitiveSystem.sortWork CognitiveSystem.direct (fun _ => sortingPort.outputEffort.value))) ∧ ((CognitiveSystem.sortWork CognitiveSystem.direct (fun _ => sortingPort.outputEffort.value)) = (100 : ℝ))) := by exact ⟨sortBalance.1.symm, sortBalance.1.trans sortBalance.2⟩

theorem localResistanceLaw (rho L A : ℝ) (_ha : 0 < A) :
    (((LearningBridge.localResistance rho L A) = (((rho) * (L)) / (A)))) := by rfl

theorem localResistanceChange (rho l0 l1 a0 a1 : ℝ) (hr : 0 < rho) (hl : 0 < l1) (ha : 0 < a0) (shorter : l1 < l0) (wider : a0 < a1) :
    (((LearningBridge.localResistance rho l1 a1) < (LearningBridge.localResistance rho l0 a0))) := by exact LearningBridge.shorter_wider rho l0 l1 a0 a1 hr hl ha shorter wider

theorem abstractionGain (ref old new : Reading .cognitive .effort) (hr : 0 < ref.value) (ho : 0 < old.value) (hn : 0 < new.value) :
    ((((new.value) < (old.value))) → ((((effortGain ref new hn).value) > ((effortGain ref old ho).value)))) := by exact fun h => gain_increases_at_fixed_output ref old new hr ho hn h

theorem cognitiveTaskCapacity (b : Reading .cognitive .work) (ref e : Reading .cognitive .effort) (a : Reading .cognitive .coordinate) (hr : 0 < ref.value) (he : 0 < e.value) (ha : 0 < a.value) :
    (((taskCapacity b (constantWork e a)) = ((b.value) / ((constantWork e a).value))) ∧ (((b.value) / ((constantWork e a).value)) = ((b.value) / ((e.value) * (a.value)))) ∧ (((b.value) / ((e.value) * (a.value))) = (((b.value) * ((effortGain ref e he).value)) / ((ref.value) * (a.value))))) := by exact ⟨rfl, rfl, capacity_from_gain b ref e a hr he ha⟩

theorem cognitiveWorkAndPower (a : ℝ → Reading .cognitive .coordinate) (E : ℝ → Reading .cognitive .effort) (s t : ℝ) :
    ((((pathWork E a s t).value) = (∫ u in s..t, (E u).value * deriv (fun z => (a z).value) u))) ∧ ((((portPower (E t) (flow a t)).value) = (((E t).value) * (deriv (fun z => (a z).value) t)))) := by exact ⟨cognitiveWork a E s t, cognitivePower a (E t) t⟩

theorem liftEffortFromPower (f : Reading .linear .effort) (v : Reading .linear .flow) (hv : 0 < v.value) :
    (((f.value) = (((portPower f v).value) / (v.value)))) := by exact effort_from_power f v hv

theorem cognitiveEffortFromPower (e : Reading .cognitive .effort) (v : Reading .cognitive .flow) (hv : 0 < v.value) :
    (((e.value) = (((portPower e v).value) / (v.value)))) := by exact effort_from_power e v hv

theorem equalPowerPrediction (ref f g : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (s t : ℝ) (hr : 0 < ref.value) (hf : 0 < f.value) (hg : 0 < g.value) (ha : 0 < a.value) (_hb : 0 < b.value) (hs : 0 < s) (_ht : 0 < t) (hp : meanPower (constantWork f a) s = meanPower (constantWork g b) t) :
    ((((((meanFlow b t).value) > ((meanFlow a s).value))) → (((g.value) < (f.value)))) ∧ ((((g.value) < (f.value))) → ((((effortGain ref g hg).value) > ((effortGain ref f hf).value))))) := by exact ⟨less_effort_at_equal_mean_power f g a b s t ha hs hg hp, gain_increases_at_fixed_output ref f g hr hf hg⟩

theorem drumRate (load stall : Reading .rotary .effort) (free : Reading .rotary .flow) (r : ℝ) :
    ((((drumSpeed load stall free r).value) = (((free.value) / (r)) * ((1 : ℝ) - ((load.value) / ((r) * (stall.value))))))) := by simp only [drumSpeed]; ring

theorem bestGear (load stall : Reading .rotary .effort) :
    (((ElectricalChain.optimalRatio (load.value / stall.value)) = (max (1 : ℝ) (((2 : ℝ) * (load.value)) / (stall.value))))) := by simp [ElectricalChain.optimalRatio, mul_div_assoc]

theorem torqueOutput (o i : Reading .rotary .effort) (hi : 0 < i.value) :
    (((o.value) = (((effortGain o i hi).value) * (i.value)))) := by exact output_effort o i hi

theorem roundWorkBound (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C) :
    ((((roundWork load rounds).value) = (∑ i ∈ Finset.range rounds, (load i : ℝ))) ∧ ((∑ i ∈ Finset.range rounds, (load i : ℝ)) ≤ (((C : ℝ)) * (roundAdvance rounds)))) := by rw [round_advance]; exact ⟨counted_work load rounds, (counted_work load rounds).symm.trans_le (work_capacity load rounds C cap)⟩

theorem roundWorkLaw (load : ℕ → ℕ) (rounds C : ℕ) (hc : 0 < C) (cap : ∀ i < rounds, load i ≤ C) :
    (((roundAdvance rounds) ≥ (((roundWork load rounds).value) / ((C : ℝ))))) := by rw [round_advance]; exact work_law load rounds C hc cap

theorem roundSpanLaw (load : ℕ → ℕ) (rounds C S : ℕ) (hc : 0 < C) (cap : ∀ i < rounds, load i ≤ C) (slot : Fin S → Fin rounds) (later : StrictMono slot) :
    (((roundAdvance rounds) ≥ (max (((roundWork load rounds).value) / ((C : ℝ))) ((S : ℝ))))) := by rw [round_advance]; exact work_span_laws load rounds C S hc cap slot later

theorem roundPowerBound (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C) (t : ℝ) (ht : 0 < t) :
    ((((meanPower (roundWork load rounds) t).value) = (((roundWork load rounds).value) / (t))) ∧ ((((roundWork load rounds).value) / (t)) ≤ (((C : ℝ)) * ((meanFlow (d := .cognitive) ⟨rounds⟩ t).value)))) := by exact ⟨rfl, round_throughput load rounds C cap t ht⟩

theorem roundTimeBound (load : ℕ → ℕ) (rounds C S : ℕ) (hc : 0 < C) (cap : ∀ i < rounds, load i ≤ C) (slot : Fin S → Fin rounds) (later : StrictMono slot) (τ : ℝ) (hτ : 0 < τ) :
    (((τ * rounds) = ((τ) * (roundAdvance rounds))) ∧ (((τ) * (roundAdvance rounds)) ≥ ((τ) * (max (((roundWork load rounds).value) / ((C : ℝ))) ((S : ℝ)))))) := by rw [round_advance]; exact ⟨rfl, mul_le_mul_of_nonneg_left (work_span_laws load rounds C S hc cap slot later) hτ.le⟩

theorem boundedCognitiveWork (task : CognitiveSystem.Task S) (states : ℕ → S) (E : ℕ → ℝ) (n : ℕ) (limit : ℝ) (forward : ∀ i < n, 0 ≤ CognitiveSystem.advance task (states i) (states (i+1))) (cap : ∀ i < n, E i ≤ limit) :
    (((CognitiveSystem.discreteWork task states E n) = (∑ i ∈ Finset.range n, E i * CognitiveSystem.advance task (states i) (states (i+1)))) ∧ ((∑ i ∈ Finset.range n, E i * CognitiveSystem.advance task (states i) (states (i+1))) ≤ ((limit) * (CognitiveSystem.advance task (states 0) (states n))))) := by exact ⟨rfl, CognitiveSystem.bounded_effort_work task states E n limit forward cap⟩

theorem boundedCognitiveTravel (task : CognitiveSystem.Task S) (states : ℕ → S) (E : ℕ → ℝ) (n : ℕ) (limit : ℝ) (pos : 0 < limit) (forward : ∀ i < n, 0 ≤ CognitiveSystem.advance task (states i) (states (i+1))) (cap : ∀ i < n, E i ≤ limit) :
    (((CognitiveSystem.advance task (states 0) (states n)) ≥ ((CognitiveSystem.discreteWork task states E n) / (limit)))) := by exact CognitiveSystem.travel_at_bounded_effort task states E n limit pos forward cap

theorem processorTime (cycles : Reading .cognitive .coordinate) (n t : ℝ) (hc : 0 < cycles.value) (hn : 0 < n) (ht : 0 < t) :
    (((t) = ((cycles.value) / ((meanFlow cycles t).value))) ∧ (((cycles.value) / ((meanFlow cycles t).value)) = (((n) * (cycles.value / n)) / ((meanFlow cycles t).value)))) := by exact cpu_time cycles n t hc hn ht

theorem amdahlGain (a : Reading .cognitive .coordinate) (old new rest k : ℝ) (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k) (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    (((CognitiveAdvantage.advantage (rest + old) (rest + new)) = ((rest + old) / (rest + new))) ∧ (((rest + old) / (rest + new)) = ((1 : ℝ) / (((1 : ℝ) - (old / (rest + old))) + ((old / (rest + old)) / (k)))))) := by exact ⟨rfl, amdahl a old new rest k ha ho hn hr hk faster⟩

theorem amdahlCeiling (old new rest : ℝ) (ho : 0 < old) (hn : 0 < new) (hr : 0 < rest) :
    (((CognitiveAdvantage.advantage (rest + old) (rest + new)) < ((1 : ℝ) / ((1 : ℝ) - (old / (rest + old)))))) := by exact unchanged_time_ceiling old new rest ho hn hr

theorem rooflineBound (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C) (t peak : ℝ) (ht : 0 < t) (compute : (C : ℝ) * (meanFlow (d := .cognitive) ⟨rounds⟩ t).value ≤ peak) (bytes : Demand .bytes) (bandwidth : Supply .bytes) (hb : 0 < bytes.perOutput) (traffic : bytes.perOutput / t ≤ bandwidth.perSecond) :
    ((((meanPower (roundWork load rounds) t).value) ≤ (min (peak) ((bandwidth.perSecond) * ((roundWork load rounds).value / bytes.perOutput))))) := by exact roofline load rounds C cap t peak ht compute bytes bandwidth hb traffic

theorem brentBound (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C) (active : ∀ i < S, 0 < load i) :
    (((roundAdvance (batchStart load C S)) ≤ (((S : ℝ)) + ((((roundWork load S).value) - ((S : ℝ))) / ((C : ℝ)))))) := by rw [round_advance]; exact brent_batches load S C hc active

theorem amdahlTime (a : Reading .cognitive .coordinate) (old new rest k : ℝ) (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k) (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    (((rest + new) = ((((1 : ℝ) - (old / (rest + old))) * (rest + old)) + (((old / (rest + old)) * (rest + old)) / (k))))) := by exact amdahl_time a old new rest k ha ho hn hr hk faster

theorem trafficCeiling (load : ℕ → ℕ) (rounds : ℕ) (t : ℝ) (ht : 0 < t) (bytes : Demand .bytes) (bandwidth : Supply .bytes) (hb : 0 < bytes.perOutput) (traffic : bytes.perOutput / t ≤ bandwidth.perSecond) :
    ((((meanPower (roundWork load rounds) t).value) = (((roundWork load rounds).value) / (t))) ∧ ((((roundWork load rounds).value) / (t)) = (((bytes.perOutput) / (t)) * ((roundWork load rounds).value / bytes.perOutput))) ∧ ((((bytes.perOutput) / (t)) * ((roundWork load rounds).value / bytes.perOutput)) ≤ ((bandwidth.perSecond) * ((roundWork load rounds).value / bytes.perOutput)))) := by exact ⟨rfl, traffic_ceiling load rounds t ht bytes bandwidth hb traffic⟩

theorem batchSlots (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C) (active : ∀ i < S, 0 < load i) :
    (((((C : ℝ)) * (roundAdvance (batchStart load C S))) ≤ (((roundWork load S).value) + ((((C : ℝ)) - (1 : ℝ)) * ((S : ℝ)))))) := by rw [round_advance]; exact batch_slots load S C hc active

theorem parallelWorkTime (load : ℕ → ℕ) (rounds C : ℕ) (hc : 0 < C) (cap : ∀ i < rounds, load i ≤ C) :
    ((((rounds : ℝ)) ≥ (((roundWork load rounds).value) / ((C : ℝ))))) := by simpa only [round_advance] using roundWorkLaw load rounds C hc cap

theorem spanDisplacement (rounds S : ℕ) (slot : Fin S → Fin rounds) (later : StrictMono slot) :
    (((roundAdvance rounds) ≥ ((S : ℝ)))) := by rw [round_advance]; exact_mod_cast (show S ≤ rounds by simpa using Fintype.card_le_of_injective slot later.injective)

theorem parallelSpanTime (rounds S : ℕ) (slot : Fin S → Fin rounds) (later : StrictMono slot) :
    ((((rounds : ℝ)) ≥ ((S : ℝ)))) := by simpa only [round_advance] using spanDisplacement rounds S slot later

theorem cognitiveBatchLimit (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C) (active : ∀ i < S, 0 < load i) :
    (((roundAdvance (batchStart load C S)) ≤ (((S : ℝ)) + ((((roundWork load S).value) - ((S : ℝ))) / ((C : ℝ)))))) := by exact brentBound load S C hc active

theorem parallelBatchTime (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C) (active : ∀ i < S, 0 < load i) :
    ((((batchStart load C S : ℝ)) ≤ (((S : ℝ)) + ((((roundWork load S).value) - ((S : ℝ))) / ((C : ℝ)))))) := by simpa only [round_advance] using cognitiveBatchLimit load S C hc active

theorem cognitiveRunTime (cycles : Reading .cognitive .coordinate) (n t : ℝ) (hc : 0 < cycles.value) (hn : 0 < n) (ht : 0 < t) :
    (((t) = ((cycles.value) / ((meanFlow cycles t).value)))) := by exact (processorTime cycles n t hc hn ht).1

theorem cpuRunTime (cycles : Reading .cognitive .coordinate) (n t : ℝ) (hc : 0 < cycles.value) (hn : 0 < n) (ht : 0 < t) :
    (((t) = (((n) * (cycles.value / n)) / ((meanFlow cycles t).value)))) := by exact (cognitiveRunTime cycles n t hc hn ht).trans (processorTime cycles n t hc hn ht).2

theorem cognitiveSpeedup (a : Reading .cognitive .coordinate) (old new rest k : ℝ) (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k) (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    (((CognitiveAdvantage.advantage (rest + old) (rest + new)) = ((rest + old) / (rest + new)))) := by exact (amdahlGain a old new rest k ha ho hn hr hk faster).1

theorem computerSpeedup (a : Reading .cognitive .coordinate) (old new rest k : ℝ) (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k) (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    (((CognitiveAdvantage.advantage (rest + old) (rest + new)) = ((1 : ℝ) / (((1 : ℝ) - (old / (rest + old))) + ((old / (rest + old)) / (k)))))) := by exact (cognitiveSpeedup a old new rest k ha ho hn hr hk faster).trans (amdahlGain a old new rest k ha ho hn hr hk faster).2

theorem computerRoofline (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C) (t peak : ℝ) (ht : 0 < t) (compute : (C : ℝ) * (meanFlow (d := .cognitive) ⟨rounds⟩ t).value ≤ peak) (bytes : Demand .bytes) (bandwidth : Supply .bytes) (hb : 0 < bytes.perOutput) (traffic : bytes.perOutput / t ≤ bandwidth.perSecond) :
    ((((meanPower (roundWork load rounds) t).value) ≤ (min (peak) ((bandwidth.perSecond) * ((roundWork load rounds).value / bytes.perOutput))))) := by exact rooflineBound load rounds C cap t peak ht compute bytes bandwidth hb traffic

theorem transmissionAdvantage (load : Reading .rotary .effort) (r : ℝ) (hl : 0 < load.value) (hr : 0 < r) :
    ((((effortGain load ⟨load.value / r⟩ (div_pos hl hr)).value) = ((load.value) / (load.value / r))) ∧ (((load.value) / (load.value / r)) = (r))) := by exact ⟨rfl, transmission_advantage load r hl hr⟩

theorem motorPeak (stall : Reading .rotary .effort) (free : Reading .rotary .flow) (hs : 0 < stall.value) (hf : 0 < free.value) :
    ((((portPower ⟨stall.value / 2⟩ (drumSpeed ⟨stall.value / 2⟩ stall free 1)).value) = (((stall.value) * (free.value)) / (4 : ℝ)))) := by exact (motor_peak stall free hs hf).1

theorem transmissionGap (load stall : Reading .rotary .effort) (free : Reading .rotary .flow) (r : ℝ) (hs : 0 < stall.value) (hr : 1 < r) :
    (((((drumSpeed load stall free 1).value) - ((drumSpeed load stall free r).value)) = (((free.value) * ((1 : ℝ) - ((1 : ℝ) / (r)))) * ((1 : ℝ) - (((load.value) * ((1 : ℝ) + ((1 : ℝ) / (r)))) / (stall.value)))))) := by exact transmission_gap load stall free r hs hr

theorem inheritedLiftPenalty :
    ((((liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 4) / (liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 1)) = ((16 : ℝ) / (7 : ℝ))) ∧ (((16 : ℝ) / (7 : ℝ)) > (2 : ℝ))) := by norm_num [liftSeconds, drumSpeed]

theorem effortSlowdown (E0 E1 : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (s t : ℝ) (hE : 0 < E1.value) (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t) (same : constantWork E0 a = constantWork E1 b) :
    ((((t) > (s))) ↔ (((((meanFlow b t).value) / ((meanFlow a s).value)) < ((effortGain E0 E1 hE).value)))) := by exact slowdown_at_equal_work E0 E1 a b s t hE ha hb hs ht same

theorem serialStageTime (ops : Demand .operations) (bytes : Demand .bytes) (c : Supply .operations) (b : Supply .bytes) (u v t : ℝ) (hu : 0 < u) (hv : 0 < v) (hc : c.perSecond = ops.perOutput / u) (hb : b.perSecond = bytes.perOutput / v) (sequential : t = u + v) :
    (((t) = ((u) + (v))) ∧ (((u) + (v)) = (((ops.perOutput) / (c.perSecond)) + ((bytes.perOutput) / (b.perSecond))))) := by exact ⟨sequential, sequential.symm.trans (serial_from_rates ops bytes c b u v t hu hv hc hb sequential)⟩

theorem effortTimeRatio (E0 E1 : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (s t : ℝ) (hE : 0 < E1.value) (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t) (same : constantWork E0 a = constantWork E1 b) :
    ((((t) / (s)) = (((effortGain E0 E1 hE).value) * (((meanFlow a s).value) / ((meanFlow b t).value)))) ∧ ((((effortGain E0 E1 hE).value) * (((meanFlow a s).value) / ((meanFlow b t).value))) = (((meanPower (constantWork E0 a) s).value) / ((meanPower (constantWork E1 b) t).value)))) := by have h : t/s = (effortGain E0 E1 hE).value * ((meanFlow a s).value / (meanFlow b t).value) := (by rw [duration_change a b s t ha hb hs ht, effort_ratio_of_equal_work E0 E1 a b hE ha same]; rfl); exact ⟨h, h.symm.trans (equal_work_power_ratio _ _ s t (mul_pos hE hb) hs ht same)⟩

theorem calibratedEffortGain (E0 E1 : Reading .cognitive .effort) (a b : Reading .cognitive .coordinate) (j0 j1 c : ℝ) (ha : 0 < a.value) (hb : 0 < b.value) (hE : 0 < E1.value) (hc : 0 < c) (direct : j0 = c * (constantWork E0 a).value) (pairwise : j1 = c * (constantWork E1 b).value) :
    ((((effortGain E0 E1 hE).value) = ((E0.value) / (E1.value))) ∧ (((E0.value) / (E1.value)) = ((j0 / a.value) / (j1 / b.value)))) := by refine ⟨rfl, ?_⟩; rw [direct, pairwise]; simp only [constantWork]; field_simp

theorem methodEffort (ref e : Reading .cognitive .effort) (hr : 0 < ref.value) (he : 0 < e.value) :
    (((e.value) = ((ref.value) / ((effortGain ref e he).value)))) := by simp only [effortGain, ratio]; field_simp

theorem methodPower (ref e : Reading .cognitive .effort) (a : Reading .cognitive .coordinate) (t : ℝ) (limit : Reading .cognitive .flow) (budget : Reading .cognitive .power) (hr : 0 < ref.value) (he : 0 < e.value) (supply : (meanPower (constantWork e a) t).value ≤ budget.value) (speed : (meanFlow a t).value ≤ limit.value) :
    ((((meanPower (constantWork e a) t).value) ≤ (min (budget.value) (((ref.value) * (limit.value)) / ((effortGain ref e he).value))))) := by rw [constant_mean_power]; exact method_power_bound ref e _ limit budget hr he (by rw [← constant_mean_power]; exact supply) speed

theorem methodTime (ref e : Reading .cognitive .effort) (a : Reading .cognitive .coordinate) (t : ℝ) (limit : Reading .cognitive .flow) (budget : Reading .cognitive .power) (hr : 0 < ref.value) (he : 0 < e.value) (ht : 0 < t) (hl : 0 < limit.value) (hb : 0 < budget.value) (supply : (meanPower (constantWork e a) t).value ≤ budget.value) (speed : (meanFlow a t).value ≤ limit.value) :
    (((t) ≥ (max (((constantWork e a).value) / (budget.value)) ((((effortGain ref e he).value) * ((constantWork e a).value)) / ((ref.value) * (limit.value)))))) := by exact method_time_bound ref e a t limit budget hr he ht hl hb supply speed

end Proof.Manuscript
