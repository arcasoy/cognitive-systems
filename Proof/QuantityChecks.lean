module

import Proof.Manuscript
import Proof.Correspondence

open Proof.GoverningLaws

-- These must fail to elaborate for the intended quantity mismatch. The same
-- constructors succeed in the positive examples next to them.
section
variable (f : Reading .cognitive .effort) (a : Reading .cognitive .coordinate)
  (v : Reading .cognitive .flow) (voltage : Reading .electrical .effort)
  (ha : 0 < a.value) (hf : 0 < f.value)
#check (effortGain f f hf : Ratio .cognitive .effort)
#check (ratio a a ha : Ratio .cognitive .coordinate)
#check (constantWork f a : Reading .cognitive .work)
#check (portPower f v : Reading .cognitive .power)
variable (q : ℝ → Reading .cognitive .coordinate) (t : ℝ)
#check (displacement a a : Reading .cognitive .coordinate)
#check (meanFlow a t : Reading .cognitive .flow)
#check (acceleration q t : Reading .cognitive .acceleration)
#check_failure portPower f (acceleration q t)
#check_failure meanFlow v t
#check_failure meanPower (portPower f v) t
#check_failure (acceleration q t : Reading .linear .acceleration)
#check_failure (ratio a a ha : Ratio .cognitive .effort)
#check_failure effortGain a a ha
#check_failure constantWork voltage a
#check_failure constantWork f v
#check_failure portPower f a
#check_failure (portPower f v : Reading .cognitive .work)
#check_failure (constantWork f a : Reading .electrical .work)
end

section
variable (traffic : Demand .bytes) (gpu : Supply .operations) (bus : Supply .bytes)
#check serviceTime traffic bus
#check_failure serviceTime traffic gpu
end

-- Check the three printed gains against the inverse displacement or flow ratio.
-- The fixed output coordinate alone cannot witness an effort-increasing port.
example (p : IdealEffortGain d law) : p.inputMotion.value ≠ p.outputMotion.value :=
  ne_of_gt p.longerInput

example :
    pulleyPort.inputMotion.value / pulleyPort.outputMotion.value = 2 ∧
    transformerPort.inputMotion.value / transformerPort.outputMotion.value = 2 ∧
    sortingPort.inputMotion.value / sortingPort.outputMotion.value = 2 := by
  rw [← (ideal_gain_is_reciprocal pulleyPort).1,
      ← (ideal_gain_is_reciprocal transformerPort).1,
      ← (ideal_gain_is_reciprocal sortingPort).1]
  exact ⟨Proof.Manuscript.pulleyGain.1.trans (Proof.Manuscript.pulleyGain.2.1.trans Proof.Manuscript.pulleyGain.2.2),
    Proof.Manuscript.voltageGain.1.trans (Proof.Manuscript.voltageGain.2.1.trans Proof.Manuscript.voltageGain.2.2),
    Proof.Manuscript.sortingEffortGain.1.trans (Proof.Manuscript.sortingEffortGain.2.1.trans Proof.Manuscript.sortingEffortGain.2.2)⟩

-- A final arrangement is an output, never an operation history. The trace
-- supplies displacement and the declared workload supplies effort.
#check sortTravel Proof.CognitiveSystem.direct
#check_failure sortTravel (Proof.CognitiveSystem.cardsAfter Proof.CognitiveSystem.direct)
#check_failure effortGain sortingPort.outputMotion sortingPort.inputMotion
#check_failure (sortingLoad : Reading .cognitive .coordinate)
#check_failure uniformEffort sortingPort.inputEffort sortingPort.outputMotion

-- Only a power reading integrated over time supplies work here. Keep the
-- reference cognitive work in its own domain even when numerical totals coincide.
#check workAtMeanPower (portPower transformerPort.inputEffort transformerPort.inputMotion) 1
#check_failure workAtMeanPower transformerPort.inputEffort 1
#check_failure (sortingLoad : Reading .electrical .work)
#check_failure output_effort sortingPort.outputEffort pulleyPort.inputEffort pulleyPort.positiveInput

-- Keep the three examples numerically parallel. Checking the gain and the
-- product alone would also admit a rescaled pair with different readings.
private def matchesExample (p : IdealEffortGain d law) : Prop :=
  p.inputEffort.value = 50 ∧ p.inputMotion.value = 2 ∧
  p.outputEffort.value = 100 ∧ p.outputMotion.value = 1

example : matchesExample pulleyPort ∧ matchesExample transformerPort ∧
    matchesExample sortingPort := by
  norm_num [matchesExample, pulleyPort, transformerPort, sortingPort, uniformEffort,
    sortingLoad, sortTravel, Proof.CognitiveSystem.advance, Proof.CognitiveSystem.sortingTask,
    Proof.CognitiveSystem.direct, Proof.CognitiveSystem.pairwise]

-- Research checks for papers/cognitive-systems/evidence/computer-science.md.
-- Recounting the same trace in finer units preserves work and mean power.
-- A mixed-unit comparison manufactures a gain. Converting both sides cancels it.
example (ref input : Reading .cognitive .effort) (a : Reading .cognitive .coordinate)
    (t m : ℝ) (ht : 0 < t) (hm : 0 < m) (hi : 0 < input.value) :
    let finer : Reading .cognitive .effort := ⟨input.value / m⟩
    let finerRef : Reading .cognitive .effort := ⟨ref.value / m⟩
    let longer : Reading .cognitive .coordinate := ⟨m * a.value⟩
    (constantWork finer longer).value = (constantWork input a).value ∧
    (portPower finer (meanFlow longer t)).value = (portPower input (meanFlow a t)).value ∧
    (effortGain ref finer (div_pos hi hm)).value = m * (effortGain ref input hi).value ∧
    (effortGain finerRef finer (div_pos hi hm)).value = (effortGain ref input hi).value := by
  simp only [constantWork, portPower, meanFlow, effortGain, ratio]
  constructor
  · field_simp
  constructor
  · field_simp
  constructor <;> field_simp

-- The two placements succeed on the printed input. Swap the ranks of the
-- last two cards. Both still precede the first, yet the same route fails.
example :
    let observations := fun (x y z : ℕ) => (decide (y < x), decide (z < x))
    observations 2 0 1 = observations 2 1 0 ∧
    Proof.CognitiveSystem.pairwise.foldl Proof.CognitiveSystem.applySortOp (2, 0, 1) = (0, 1, 2) ∧
    Proof.CognitiveSystem.pairwise.foldl Proof.CognitiveSystem.applySortOp (2, 1, 0) = (1, 0, 2) := by
  decide

-- Two independent comparisons can instead certify a proposed order.
example (a b c : ℕ) (ab : a < b) (bc : b < c) : a < c := lt_trans ab bc

-- Both schedules execute both checks exactly once, with different peak demand.
-- The lists are batches, one per round. Each comparison costs one unit.
example :
    let together := [[0, 1]]
    let apart := [[0], [1]]
    together.flatten = apart.flatten ∧
    together.length = 1 ∧ apart.length = 2 ∧
    together.map List.length = [2] ∧ apart.map List.length = [1, 1] := by
  decide

-- With Section 4's demands, even perfect overlap gives the same tie as
-- sequential service at c = 2, b = 1. Increasing lookup
-- traffic from four to five bytes separates the two predicted ties.
example :
    let serial := fun (ops bytes c : ℚ) => ops / c + bytes
    let overlap := fun (ops bytes c : ℚ) => max (ops / c) bytes
    serial 8 1 2 = serial 2 4 2 ∧ serial 8 1 2 = 5 ∧
    overlap 8 1 2 = overlap 2 4 2 ∧ overlap 8 1 2 = 4 ∧
    serial 8 1 (3/2) = serial 2 5 (3/2) ∧
    overlap 8 1 (3/2) > overlap 2 5 (3/2) ∧
    overlap 8 1 (8/5) = overlap 2 5 (8/5) ∧
    serial 8 1 (8/5) < serial 2 5 (8/5) ∧
    serial 8 1 (31/20) < serial 2 5 (31/20) ∧
    overlap 8 1 (31/20) > overlap 2 5 (31/20) := by
  norm_num [max_def]

-- The CPU identity takes displacement. The memory ceiling must be a byte
-- rate even though the result of the Roofline bound is an operation rate.
#check cpu_time
#check_failure cpu_time (⟨1⟩ : Reading .cognitive .work)
section
variable (ops : Supply .operations) (bytes : Supply .bytes)
variable (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C)
  (t peak : ℝ) (ht : 0 < t)
  (compute : (C : ℝ) * (meanFlow (d := .cognitive) ⟨rounds⟩ t).value ≤ peak)
  (traffic : Demand .bytes)
#check roofline load rounds C cap t peak ht compute traffic bytes
#check_failure roofline load rounds C cap t peak ht compute traffic ops
end

-- The supplement's half-unchanged example. For every finite positive
-- phase speedup, total speedup stays strictly below two.
example (k : ℝ) (hk : 0 < k) :
    1 / (1 - 1/2 + (1/2)/k) < 2 := by
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num]
  apply (div_lt_iff₀ (by positivity)).mpr
  have h : 0 < (1/2 : ℝ)/k := by positivity
  linarith


-- A relaxing internal state is not the cumulative processing coordinate a.
section
open Proof.LinearElements
variable (s : Storage .cognitive) (r : Resistance .cognitive)
variable (z : StorageDisplacement .cognitive) (a : Reading .cognitive .coordinate)
variable (f : Reading .cognitive .flow) (electrical : StorageDisplacement .electrical)
#check (restoring s z : Reading .cognitive .effort)
#check (storedWork s z : Reading .cognitive .work)
#check (resisting r f : Reading .cognitive .effort)
#check_failure restoring s a
#check_failure restoring s electrical
#check_failure (storedWork s z : Reading .cognitive .power)
#check_failure resisting r a
end
