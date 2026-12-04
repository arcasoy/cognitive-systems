module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

@[expose] public section
namespace Proof.MentalSystem

open MeasureTheory

/-- A task supplies an input coordinate in arcs and a separate rule for accepting a final state.
Different state spaces and rubrics can use the same equations. -/
structure Task (State : Type*) where
  inputPosition : State → ℝ
  accepts : State → Prop

/-- Counts accepted final states across attempts; partial progress and retries can
be recorded separately from acceptances. Each entry is one attempt's final state. -/
noncomputable def acceptedCount (task : Task State) (finalStates : List State) : ℕ := by
  classical
  exact finalStates.countP (fun s => decide (task.accepts s))

def advance (task : Task State) (start finish : State) : ℝ :=
  task.inputPosition finish - task.inputPosition start

/-- A run through task states. Its effort E is mental work per arc along the input coordinate. -/
structure Trajectory (State : Type*) where
  state : ℝ → State
  effort : ℝ → ℝ

noncomputable def power (task : Task State) (run : Trajectory State) (t : ℝ) : ℝ :=
  run.effort t * deriv (task.inputPosition ∘ run.state) t

/-- The time parametrization of the signed line integral of effort along the input coordinate.
Interpret on differentiable paths with integrable power. -/
noncomputable def work (task : Task State) (run : Trajectory State) (start finish : ℝ) : ℝ :=
  ∫ t in start..finish, power task run t

theorem work_has_derivative_power (task : Task State) (run : Trajectory State)
    (start t : ℝ) (hPower : Continuous (power task run)) :
    HasDerivAt (work task run start) (power task run t) t :=
  intervalIntegral.integral_hasDerivAt_right (hPower.intervalIntegrable _ _)
    hPower.aestronglyMeasurable.stronglyMeasurableAtFilter hPower.continuousAt

/-- If effort depends continuously on input position alone, the time-parametrized
work equals the integral in the arc coordinate, including on a reversing path. -/
theorem work_eq_arc_integral (task : Task State) (run : Trajectory State)
    (load : ℝ → ℝ) (start finish : ℝ) (hLoad : Continuous load)
    (hPosition : Differentiable ℝ (task.inputPosition ∘ run.state))
    (hEffort : ∀ t, run.effort t = load (task.inputPosition (run.state t)))
    (hPower : IntervalIntegrable (power task run) volume start finish) :
    work task run start finish =
      ∫ a in task.inputPosition (run.state start)..task.inputPosition (run.state finish), load a := by
  let position := task.inputPosition ∘ run.state
  let primitive := fun x => ∫ a in position start..x, load a
  have along (t : ℝ) : HasDerivAt (primitive ∘ position) (power task run t) t := by
    have atArc : HasDerivAt primitive (load (position t)) (position t) :=
      intervalIntegral.integral_hasDerivAt_right (hLoad.intervalIntegrable _ _)
        hLoad.aestronglyMeasurable.stronglyMeasurableAtFilter hLoad.continuousAt
    simpa [power, hEffort, position] using atArc.comp t (hPosition t).hasDerivAt
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => along t) hPower
  simpa [work, primitive, position, Function.comp_def] using result

/-- Signed work for n observed transitions, with constant effort on each transition. -/
noncomputable def discreteWork (task : Task State) (states : ℕ → State)
    (effort : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, effort i * advance task (states i) (states (i+1))

/-- Step displacements telescope even if the coordinate starts away from zero,
steps have unequal lengths, or the trace reverses. -/
theorem sum_advance (task : Task State) (states : ℕ → State) (n : ℕ) :
    (∑ i ∈ Finset.range n, advance task (states i) (states (i+1))) =
      advance task (states 0) (states n) := by
  induction n with
  | zero => simp [advance]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    unfold advance
    ring

theorem constant_effort_work (task : Task State) (states : ℕ → State) (E : ℝ) (n : ℕ) :
    discreteWork task states (fun _ => E) n = E * advance task (states 0) (states n) := by
  unfold discreteWork
  rw [← Finset.mul_sum, sum_advance]

/-- On a forward trace, replacing every effort by an upper bound can
only increase the work. This needs neither unit steps nor a computer. -/
theorem bounded_effort_work (task : Task State) (states : ℕ → State)
    (E : ℕ → ℝ) (n : ℕ) (limit : ℝ)
    (forward : ∀ i < n, 0 ≤ advance task (states i) (states (i+1)))
    (cap : ∀ i < n, E i ≤ limit) :
    discreteWork task states E n ≤ limit * advance task (states 0) (states n) := by
  rw [← constant_effort_work task states limit n]
  exact Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (cap i (Finset.mem_range.mp hi))
      (forward i (Finset.mem_range.mp hi))

theorem travel_at_bounded_effort (task : Task State) (states : ℕ → State)
    (E : ℕ → ℝ) (n : ℕ) (limit : ℝ) (pos : 0 < limit)
    (forward : ∀ i < n, 0 ≤ advance task (states i) (states (i+1)))
    (cap : ∀ i < n, E i ≤ limit) :
    discreteWork task states E n / limit ≤ advance task (states 0) (states n) := by
  rw [div_le_iff₀ pos, mul_comm]
  exact bounded_effort_work task states E n limit forward cap

/-- When effort is constant, integrating a smooth path and summing any finite
set of observed transitions with the same endpoints give identical work. -/
theorem continuous_discrete_agree (task : Task State) (run : Trajectory State)
    (states : ℕ → State) (n : ℕ) (start finish E : ℝ)
    (first : states 0 = run.state start) (last : states n = run.state finish)
    (hPosition : Differentiable ℝ (task.inputPosition ∘ run.state))
    (hEffort : ∀ t, run.effort t = E)
    (hPower : IntervalIntegrable (power task run) volume start finish) :
    work task run start finish = discreteWork task states (fun _ => E) n := by
  rw [work_eq_arc_integral task run (fun _ => E) start finish continuous_const
    hPosition hEffort hPower, constant_effort_work, intervalIntegral.integral_const]
  simp [advance, first, last, mul_comm]

/-- Example of a round trip with constant effort. Physical input is a separate observable. -/
theorem round_trip_work (task : Task State) (states : ℕ → State) (E : ℝ) (n : ℕ)
    (sameCoordinate : task.inputPosition (states n) = task.inputPosition (states 0)) :
    discreteWork task states (fun _ => E) n = 0 := by
  rw [constant_effort_work]
  simp [advance, sameCoordinate]

/-- Signed mean arc rate over a positive observation time. -/
noncomputable def meanRate (task : Task State) (start finish : State) (elapsed : ℝ) : ℝ :=
  advance task start finish / elapsed

/-- Change the units of the input coordinate while retaining acceptance. -/
def rescaleTask (task : Task State) (scale : ℝ) : Task State :=
  { task with inputPosition := fun s => scale * task.inputPosition s }

theorem rescaling_preserves_work (task : Task State) (states : ℕ → State)
    (effort : ℕ → ℝ) (n : ℕ) (scale : ℝ) (hs : 0 < scale) :
    discreteWork (rescaleTask task scale) states (fun i => effort i / scale) n =
      discreteWork task states effort n := by
  unfold discreteWork
  apply Finset.sum_congr rfl
  intro i _
  simp only [advance, rescaleTask]
  field_simp

/-- One declared mental decision per operation. Ranks 0, 1, 2 denote Ana, Bo, Cy.
The direct decision places the first card last. Each local decision orders one pair. -/
inductive SortOp where
  | placeFirstLast | orderFirstPair | orderLastPair
  deriving DecidableEq

def applySortOp (cards : ℕ × ℕ × ℕ) (op : SortOp) : ℕ × ℕ × ℕ :=
  let (x, y, z) := cards
  match op with
  | .placeFirstLast => (y, z, x)
  | .orderFirstPair => (min x y, max x y, z)
  | .orderLastPair => (x, min y z, max y z)

def direct : List SortOp := [.placeFirstLast]
def pairwise : List SortOp := [.orderFirstPair, .orderLastPair]

def cardsAfter (ops : List SortOp) := ops.foldl applySortOp (2, 0, 1)

/-- The state retains the input history. Equal output can occur at different
positions. Even an operation that undoes an earlier move consumes an arc. -/
def sortingTask : Task (List SortOp) where
  inputPosition := fun ops => ops.length
  accepts := fun ops => cardsAfter ops = (0, 1, 2)

theorem one_arc_per_operation (ops : List SortOp) (op : SortOp) :
    advance sortingTask ops (ops ++ [op]) = 1 := by
  simp [advance, sortingTask]

theorem sorting_example :
    cardsAfter [] = (2, 0, 1) ∧ cardsAfter (pairwise.take 1) = (0, 2, 1) ∧
    ¬ sortingTask.accepts [] ∧ ¬ sortingTask.accepts (pairwise.take 1) ∧
    sortingTask.accepts direct ∧ sortingTask.accepts pairwise ∧
    advance sortingTask [] direct = 1 ∧ advance sortingTask [] pairwise = 2 := by
  norm_num [sortingTask, advance, direct, pairwise, cardsAfter, applySortOp]

/-- One arc can end in success or leave a pair to sort. Conversely, no function
of the displayed cards alone can recover the input coordinate on both routes. -/
theorem output_does_not_determine_travel :
    sortingTask.inputPosition direct = sortingTask.inputPosition (pairwise.take 1) ∧
    ¬ ∃ a : (ℕ × ℕ × ℕ) → ℝ, ∀ ops, a (cardsAfter ops) = sortingTask.inputPosition ops := by
  refine ⟨rfl, ?_⟩
  rintro ⟨a, h⟩
  have clash : sortingTask.inputPosition direct = sortingTask.inputPosition pairwise :=
    (h direct).symm.trans (h pairwise)
  norm_num [sortingTask, direct, pairwise] at clash

/-- Accumulate effort on actual prefixes of a procedure. -/
noncomputable def sortWork (ops : List SortOp) (e : ℕ → ℝ) : ℝ :=
  discreteWork sortingTask (fun i => ops.take i) e ops.length

theorem sorting_work_sums (e : ℕ → ℝ) :
    sortWork direct e = e 0 ∧ sortWork pairwise e = e 0 + e 1 := by
  norm_num [sortWork, discreteWork, advance, sortingTask, direct, pairwise, Finset.sum_range_succ]

/-- Test the task-level work balance even when the local efforts differ.
Their mean is half the direct effort. A limit of half the direct effort suffices
for both comparisons exactly when they share the work equally. -/
theorem sorting_split (f : ℝ) (e : ℕ → ℝ)
    (same : sortWork direct (fun _ => f) = sortWork pairwise e) :
    f = e 0 + e 1 ∧ (e 0 + e 1) / 2 = f / 2 ∧
    (e 0 ≤ f / 2 ∧ e 1 ≤ f / 2 ↔ e 0 = e 1) := by
  rw [(sorting_work_sums _).1, (sorting_work_sums _).2] at same
  refine ⟨same, by linarith, ?_⟩
  constructor
  · rintro ⟨h, k⟩
    linarith
  · intro h
    constructor <;> linarith

/-- Relabel nonnegative effort scores by their squares. Reading the original
rate curve at the square root preserves every predicted rate, even though
doubling a positive score now quadruples its label. -/
theorem effort_scale_ambiguity (rate : ℝ → ℝ) :
    ∃ relabeled : ℝ → ℝ, (∀ e : ℝ, 0 ≤ e → relabeled (e ^ 2) = rate e) ∧
      (∀ e : ℝ, 0 < e → (2 * e) ^ 2 / e ^ 2 = 4) := by
  refine ⟨fun s => rate (Real.sqrt s), ?_, ?_⟩
  · intro e he
    exact congrArg rate (Real.sqrt_sq he)
  · intro e he
    apply (div_eq_iff (pow_ne_zero 2 he.ne')).2
    ring

/-- Uniform efforts under one specified task workload. -/
theorem fixed_sorting_work (w f g : ℝ) (hd : sortWork direct (fun _ => f) = w)
    (hp : sortWork pairwise (fun _ => g) = w) :
    f = w ∧ g = w / 2 := by
  rw [(sorting_work_sums _).1] at hd
  rw [(sorting_work_sums _).2] at hp
  exact ⟨hd, by linarith⟩

/-- Keeping the same effort on every operation gives the same accepted output
on both routes but different work. Acceptance alone cannot imply conservation. -/
theorem equal_output_different_work :
    sortingTask.accepts direct ∧ sortingTask.accepts pairwise ∧
    sortWork direct (fun _ => 1) ≠ sortWork pairwise (fun _ => 1) := by
  refine ⟨sorting_example.2.2.2.2.1, sorting_example.2.2.2.2.2.1, ?_⟩
  rw [(sorting_work_sums _).1, (sorting_work_sums _).2]
  norm_num

end Proof.MentalSystem
