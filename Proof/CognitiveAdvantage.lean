module

public import Proof.LearningBridge
public import Proof.CognitiveSystem
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Proof.CognitiveAdvantage

/-- Constant output effort, linear source effort versus input flow, reciprocal
transmission. In translation the quantity delivered is distance, in a circuit
it is charge. The strict load bound ensures forward operation. -/
theorem transmission_time_from_ports
    (load capacity freeFlow quantity ratio inputFlow outputFlow : ℝ)
    (hCapacity : 0 < capacity) (hFlow : 0 < freeFlow)
    (hRatio : 0 < ratio) (hFeasible : load < ratio * capacity)
    (hEffort : load = ratio * (capacity * (1 - inputFlow/freeFlow)))
    (hTransmission : outputFlow = inputFlow/ratio) :
    0 < outputFlow ∧
    quantity/outputFlow = Proof.Conversion.time quantity freeFlow (load/capacity) ratio := by
  have hInput : inputFlow = Proof.ElectricalChain.sourceCurrent load capacity freeFlow ratio := by
    unfold Proof.ElectricalChain.sourceCurrent
    field_simp at hEffort ⊢
    linarith only [hEffort]
  have hOutput : outputFlow = Proof.ElectricalChain.loadCurrent load capacity freeFlow ratio := by
    rw [hTransmission, hInput]
    rfl
  rw [hOutput]
  exact ⟨(Proof.ElectricalChain.positive_current_iff load capacity freeFlow ratio
    hCapacity hFlow hRatio).mpr hFeasible,
    Proof.ElectricalChain.completion_time_formula load capacity freeFlow quantity ratio⟩

/-- Cost ratio for one resource. Empirical use requires matched accepted work. -/
noncomputable def advantage (baseline adapted : ℝ) : ℝ := baseline / adapted

theorem advantage_per_unit (baseline adapted work : ℝ) (hw : 0 < work) :
    advantage (baseline / work) (adapted / work) = advantage baseline adapted := by
  simp [advantage, div_div_div_cancel_right₀, hw.ne']

theorem advantage_iff_saving (baseline adapted : ℝ) (ha : 0 < adapted) :
    1 < advantage baseline adapted ↔ adapted < baseline := by
  simp [advantage, lt_div_iff₀ ha]

/-- For a common positive output, time advantage is the gain in throughput. -/
theorem time_advantage_eq_rate_gain (output baseTime adaptedTime : ℝ)
    (ho : 0 < output) (hb : 0 < baseTime) (ha : 0 < adaptedTime) :
    advantage (baseTime/output) (adaptedTime/output) =
      (output/adaptedTime) / (output/baseTime) := by
  unfold advantage
  field_simp

/-- At equal positive input displacement and a common task rule, the constant-effort work
ratio equals the effort ratio. Paths can have different intermediate states. -/
theorem arc_work_advantage (task : CognitiveSystem.Task State)
    (baseline adapted : ℕ → State) (n m : ℕ) (baseEffort adaptedEffort : ℝ)
    (sameAdvance : CognitiveSystem.advance task (baseline 0) (baseline n) =
      CognitiveSystem.advance task (adapted 0) (adapted m))
    (forward : 0 < CognitiveSystem.advance task (adapted 0) (adapted m)) :
    advantage (CognitiveSystem.discreteWork task baseline (fun _ => baseEffort) n)
      (CognitiveSystem.discreteWork task adapted (fun _ => adaptedEffort) m) =
      advantage baseEffort adaptedEffort := by
  rw [CognitiveSystem.constant_effort_work, CognitiveSystem.constant_effort_work, sameAdvance]
  exact mul_div_mul_right _ _ forward.ne'

/-- Standalone gains compose exactly when the four measured costs balance. -/
theorem joint_advantage_eq_product (baseline first second both : ℝ)
    (h0 : 0 < baseline) (h1 : 0 < first) (h2 : 0 < second) (h12 : 0 < both) :
    advantage baseline both = advantage baseline first * advantage baseline second ↔
      baseline * both = first * second := by
  unfold advantage
  rw [div_mul_div_comm, div_eq_div_iff h12.ne' (mul_pos h1 h2).ne']
  rw [mul_assoc baseline baseline both, mul_right_inj' h0.ne']
  exact eq_comm

/-- Gains measured sequentially telescope even when standalone gains overlap. -/
theorem conditional_advantages_compose (baseline intermediate both : ℝ)
    (hi : 0 < intermediate) :
    advantage baseline intermediate * advantage intermediate both = advantage baseline both := by
  unfold advantage
  field_simp

theorem overlap_example :
    advantage 12 8 = 3 / 2 ∧
    advantage 12 8 < advantage 12 8 * advantage 12 8 := by
  norm_num [advantage]

/-- Per-unit time when computation and data movement occur in series. -/
noncomputable def serialTime (operations bytes compute bandwidth : ℝ) : ℝ :=
  operations / compute + bytes / bandwidth

/-- Inherited demands are (x,y+e), alternative demands (x+d,y). -/
theorem inherited_gap (x y d e c b : ℝ) :
    serialTime x (y+e) c b - serialTime (x+d) y c b = e/b - d/c := by
  unfold serialTime
  ring

/-- Strictly faster below the threshold, tied at it, strictly slower above it. -/
theorem inherited_rankings (x y d e c b : ℝ)
    (hc : 0 < c) (hb : 0 < b) (he : 0 < e) :
    (serialTime x (y+e) c b < serialTime (x+d) y c b ↔ c/b < d/e) ∧
    (serialTime x (y+e) c b = serialTime (x+d) y c b ↔ c/b = d/e) ∧
    (serialTime (x+d) y c b < serialTime x (y+e) c b ↔ d/e < c/b) := by
  have gap := inherited_gap x y d e c b
  have faster : e/b < d/c ↔ c/b < d/e := by
    rw [div_lt_div_iff₀ hb hc, div_lt_div_iff₀ hb he]
    simp [mul_comm]
  have tie : e/b = d/c ↔ c/b = d/e := by
    rw [div_eq_div_iff hb.ne' hc.ne', div_eq_div_iff hb.ne' he.ne']
    simp [mul_comm]
  have slower : d/c < e/b ↔ d/e < c/b := by
    rw [div_lt_div_iff₀ hc hb, div_lt_div_iff₀ he hb]
    simp [mul_comm]
  rw [← faster, ← tie, ← slower]
  exact ⟨by constructor <;> intro h <;> linarith,
    by constructor <;> intro h <;> linarith, by constructor <;> intro h <;> linarith⟩

theorem transfer_across_threshold (x y d e cWeak cStrong b : ℝ)
    (hw : 0 < cWeak) (hs : 0 < cStrong) (hb : 0 < b) (he : 0 < e)
    (below : cWeak/b < d/e) (above : d/e < cStrong/b) :
    serialTime x (y+e) cWeak b < serialTime (x+d) y cWeak b ∧
    serialTime (x+d) y cStrong b < serialTime x (y+e) cStrong b :=
  ⟨(inherited_rankings x y d e cWeak b hw hb he).1.mpr below,
   (inherited_rankings x y d e cStrong b hs hb he).2.2.mpr above⟩

/-- Crossing the compute-to-bandwidth threshold turns a time advantage into
a penalty for the same inherited method, relative to the same alternative. -/
theorem inherited_advantage_crosses_one (x y d e cWeak cStrong b : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 < cWeak) (hs : 0 < cStrong)
    (hb : 0 < b) (he : 0 < e)
    (below : cWeak/b < d/e) (above : d/e < cStrong/b) :
    1 < advantage (serialTime (x+d) y cWeak b) (serialTime x (y+e) cWeak b) ∧
    advantage (serialTime (x+d) y cStrong b) (serialTime x (y+e) cStrong b) < 1 := by
  obtain ⟨weakRank, strongRank⟩ :=
    transfer_across_threshold x y d e cWeak cStrong b hw hs hb he below above
  have posTime (c : ℝ) (hc : 0 < c) : 0 < serialTime x (y+e) c b := by
    unfold serialTime
    positivity
  constructor
  · exact (advantage_iff_saving _ _ (posTime cWeak hw)).mpr weakRank
  · simpa [advantage, div_lt_one (posTime cStrong hs)] using strongRank

/-- For the same positive arc advance per output, the inherited method's mean
arc rate overtakes the alternative below the threshold and falls behind above it. -/
theorem inherited_arc_rates (task : CognitiveSystem.Task State) (start finish : State)
    (forward : 0 < CognitiveSystem.advance task start finish)
    (x y d e cWeak cStrong b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d)
    (he : 0 < e) (hw : 0 < cWeak) (hs : 0 < cStrong) (hb : 0 < b)
    (below : cWeak/b < d/e) (above : d/e < cStrong/b) :
    CognitiveSystem.meanRate task start finish (serialTime (x+d) y cWeak b) <
      CognitiveSystem.meanRate task start finish (serialTime x (y+e) cWeak b) ∧
    CognitiveSystem.meanRate task start finish (serialTime x (y+e) cStrong b) <
      CognitiveSystem.meanRate task start finish (serialTime (x+d) y cStrong b) := by
  obtain ⟨weakRank, strongRank⟩ :=
    transfer_across_threshold x y d e cWeak cStrong b hw hs hb he below above
  unfold CognitiveSystem.meanRate
  exact ⟨div_lt_div_of_pos_left forward (by unfold serialTime; positivity) weakRank,
    div_lt_div_of_pos_left forward (by unfold serialTime; positivity) strongRank⟩

theorem proportional_scaling (x y c b scale : ℝ) :
    serialTime x y (scale*c) (scale*b) = serialTime x y c b / scale := by
  unfold serialTime
  simp only [div_mul_eq_div_div, add_div, mul_comm scale]

/-- At the same positive demands and rates, full overlap can reverse a serial prediction. -/
theorem overlap_reverses_ranking :
    serialTime 8 1 3 1 < serialTime 6 2 3 1 ∧
    max ((6:ℝ)/3) (2/1) < max ((8:ℝ)/3) (1/1) := by
  norm_num [serialTime]

/-- Two procedures share a weak-system K and have opposite strong-system rankings
against the same reference procedure. Counts and rates are illustrative. -/
theorem equal_initial_advantage_opposite_transfer :
    advantage (serialTime 8 1 1 1) (serialTime 2 4 1 1) = 3/2 ∧
    advantage (serialTime 8 1 1 1) (serialTime 5 1 1 1) = 3/2 ∧
    serialTime 5 1 4 1 < serialTime 8 1 4 1 ∧
    serialTime 8 1 4 1 < serialTime 2 4 4 1 := by
  norm_num [advantage, serialTime]

/-- Same accounting boundary and observation window for all three averages. -/
theorem average_power_from_task_flow (energy output elapsed : ℝ) (hw : 0 < output) :
    (energy / output) * (output / elapsed) = energy / elapsed := by
  field_simp

/-- Lower bounds on resource requirements per accepted output and upper bounds
on sustained supply imply a time floor, even if the activities overlap. -/
theorem time_per_output_floor
    (output elapsed joules operations bytes power compute bandwidth : ℝ)
    (hw : 0 < output) (hp : 0 < power) (hc : 0 < compute) (hb : 0 < bandwidth)
    (energyBudget : joules * output ≤ power * elapsed)
    (computeBudget : operations * output ≤ compute * elapsed)
    (trafficBudget : bytes * output ≤ bandwidth * elapsed) :
    max (joules / power) (max (operations / compute) (bytes / bandwidth)) ≤
      elapsed / output := by
  apply max_le
  · exact (div_le_div_iff₀ hp hw).mpr (by linarith only [energyBudget])
  · exact max_le ((div_le_div_iff₀ hc hw).mpr (by linarith only [computeBudget]))
      ((div_le_div_iff₀ hb hw).mpr (by linarith only [trafficBudget]))

end Proof.CognitiveAdvantage
