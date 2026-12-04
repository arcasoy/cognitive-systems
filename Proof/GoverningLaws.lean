module

public import Proof.MentalAdvantage
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
namespace Proof.GoverningLaws

inductive Domain where
  | linear | rotary | electrical | hydraulic | mental

inductive Role where
  | coordinate | effort | flow | acceleration | work | power

/-- A signed reading in one domain, expressed in the declared units for its role. -/
structure Reading (domain : Domain) (role : Role) where
  value : ℝ

/-- Retain what was compared even after the physical units cancel. -/
structure Ratio (domain : Domain) (role : Role) where
  value : ℝ

noncomputable def ratio (before after : Reading d k) (_ : 0 < after.value) : Ratio d k :=
  ⟨before.value / after.value⟩

noncomputable abbrev effortGain (before after : Reading d .effort) (h : 0 < after.value) : Ratio d .effort :=
  ratio before after h

noncomputable def constantWork (force : Reading d .effort) (advance : Reading d .coordinate) :
    Reading d .work := ⟨force.value * advance.value⟩

noncomputable def portPower (force : Reading d .effort) (flow : Reading d .flow) :
    Reading d .power := ⟨force.value * flow.value⟩

noncomputable def flow (coordinate : ℝ → Reading d .coordinate) (t : ℝ) : Reading d .flow :=
  ⟨deriv (fun s => (coordinate s).value) t⟩

/-- The sign records the direction of the change on the chosen coordinate. -/
noncomputable def displacement (start finish : Reading d .coordinate) : Reading d .coordinate :=
  ⟨finish.value - start.value⟩

noncomputable def meanFlow (advance : Reading d .coordinate) (elapsed : ℝ) : Reading d .flow :=
  ⟨advance.value / elapsed⟩

noncomputable def meanPower (work : Reading d .work) (elapsed : ℝ) : Reading d .power :=
  ⟨work.value / elapsed⟩

/-- Interpret as acceleration where the coordinate has a differentiable velocity. -/
noncomputable def acceleration (q : ℝ → Reading d .coordinate) (t : ℝ) :
    Reading d .acceleration := ⟨deriv (fun u => (flow q u).value) t⟩

theorem steady_acceleration (q : ℝ → Reading d .coordinate) (v t : ℝ)
    (steady : ∀ u, (flow q u).value = v) : (acceleration q t).value = 0 := by
  simp [acceleration, steady]

theorem acceleration_of_linear_velocity (q : ℝ → Reading d .coordinate) (v k t : ℝ)
    (ramp : ∀ u, (flow q u).value = v + k * u) : (acceleration q t).value = k := by
  simp [acceleration, ramp]

theorem mental_mean_flow (task : MentalSystem.Task S) (a b : S) (t : ℝ) :
    (meanFlow (displacement (d := .mental) ⟨task.inputPosition a⟩ ⟨task.inputPosition b⟩) t).value =
      MentalSystem.meanRate task a b t := rfl

/-- At constant effort, the same power law holds for interval means, including
an operation for which no instantaneous velocity is available. -/
theorem constant_mean_power (f : Reading d .effort) (a : Reading d .coordinate) (t : ℝ) :
    meanPower (constantWork f a) t = portPower f (meanFlow a t) := by
  simp [meanPower, constantWork, portPower, meanFlow, mul_div_assoc]

theorem rate_from_power (f : Reading d .effort) (v : Reading d .flow) (hf : 0 < f.value) :
    v.value = (portPower f v).value / f.value := by
  exact (mul_div_cancel_left₀ _ hf.ne').symm

theorem effort_from_power (f : Reading d .effort) (v : Reading d .flow) (hv : 0 < v.value) :
    f.value = (portPower f v).value / v.value := by
  exact (mul_div_cancel_right₀ _ hv.ne').symm

/-- With constant effort on each path, compare interval means. Equal power
here refers to work on the path per unit time, measured on a common scale. -/
theorem less_effort_at_equal_mean_power (f g : Reading d .effort)
    (a b : Reading d .coordinate) (s t : ℝ) (ha : 0 < a.value) (hs : 0 < s)
    (hg : 0 < g.value)
    (hp : meanPower (constantWork f a) s = meanPower (constantWork g b) t)
    (faster : (meanFlow a s).value < (meanFlow b t).value) :
    g.value < f.value := by
  rw [constant_mean_power, constant_mean_power] at hp
  have same : f.value * (meanFlow a s).value = g.value * (meanFlow b t).value :=
    congrArg Reading.value hp
  apply lt_of_mul_lt_mul_right _ (div_pos ha hs).le
  exact (mul_lt_mul_of_pos_left faster hg).trans_eq same.symm

/-- Compare actual delivered powers on the same scale. Positive baseline flow
and positive efforts make both ratios meaningful. -/
theorem rate_change (f g : Reading d .effort) (v u : Reading d .flow)
    (hf : 0 < f.value) (hg : 0 < g.value) (hv : 0 < v.value) :
    (ratio u v hv).value =
      (ratio (portPower g u) (portPower f v) (mul_pos hf hv)).value *
      (effortGain f g hg).value := by
  simp only [ratio, effortGain, portPower]
  have h := hf.ne'
  have k := hg.ne'
  have l := hv.ne'
  field_simp

theorem double_power (f : Reading d .effort) (v u : Reading d .flow)
    (hf : 0 < f.value) (hv : 0 < v.value)
    (hp : (portPower f u).value = 2 * (portPower f v).value) :
    u.value = 2 * v.value := by
  have hp0 : 0 < (portPower f v).value := mul_pos hf hv
  have h := rate_change f f v u hf hf hv
  simp only [ratio, effortGain, hp, div_self hf.ne', mul_one,
    mul_div_cancel_right₀ _ hp0.ne'] at h
  exact (div_eq_iff hv.ne').mp h

theorem half_effort (f g : Reading d .effort) (v u : Reading d .flow)
    (hf : 0 < f.value) (hg : 0 < g.value) (hv : 0 < v.value)
    (half : g.value = f.value / 2) (hp : portPower g u = portPower f v) :
    u.value = 2 * v.value := by
  have hp0 : 0 < (portPower f v).value := mul_pos hf hv
  have h := rate_change f g v u hf hg hv
  simp only [ratio, effortGain, hp, div_self hp0.ne', one_mul, half] at h
  rw [(div_eq_iff hv.ne').mp h, div_div_eq_mul_div, mul_comm f.value,
    mul_div_cancel_right₀ _ hf.ne']

/-- The reverse inference in the practice example requires equal power at the
task. Equality of a separate input meter reading is not this premise. -/
theorem half_effort_iff_double_rate (f g : Reading d .effort) (v u : Reading d .flow)
    (hf : 0 < f.value) (hg : 0 < g.value) (hv : 0 < v.value)
    (hp : portPower g u = portPower f v) :
    g.value = f.value / 2 ↔ u.value = 2 * v.value := by
  refine ⟨fun h => half_effort f g v u hf hg hv h hp, ?_⟩
  intro twice
  have h := congrArg Reading.value hp
  simp only [portPower, twice, ← mul_assoc] at h
  exact (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr (mul_right_cancel₀ hv.ne' h)

/-- Time depends on how far the procedure must travel as well as its rate. -/
theorem duration_change (a b : Reading d .coordinate) (s t : ℝ)
    (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t) :
    t / s = (b.value / a.value) * ((meanFlow a s).value / (meanFlow b t).value) := by
  simp only [meanFlow]
  have h := ha.ne'
  have k := hb.ne'
  have l := hs.ne'
  have m := ht.ne'
  field_simp

/-- At fixed displacements, scaling both operation rates equally preserves
the time ratio. This restriction needs no assumption about effort or power. -/
theorem shared_rate_change (a b : Reading d .coordinate) (s t u v k : ℝ)
    (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (first : (meanFlow a u).value = k * (meanFlow a s).value)
    (second : (meanFlow b v).value = k * (meanFlow b t).value) :
    v / u = t / s := by
  rw [duration_change a b u v ha hb hu hv, duration_change a b s t ha hb hs ht,
      first, second, mul_div_mul_left _ _ hk.ne']

/-- For equal positive work, elapsed time varies inversely with mean
power delivered to that work. No constant effort or speed is required. -/
theorem equal_work_power_ratio (x y : Reading d .work) (s t : ℝ)
    (hy : 0 < y.value) (hs : 0 < s) (ht : 0 < t) (same : x = y) :
    t / s = (meanPower x s).value / (meanPower y t).value := by
  rw [same]
  simp only [meanPower]
  field_simp

theorem half_duration (a : Reading d .coordinate) (s t : ℝ)
    (ha : 0 < a.value) (hs : 0 < s) (ht : 0 < t)
    (twice : (meanFlow a t).value = 2 * (meanFlow a s).value) : t = s / 2 := by
  have h := duration_change a a s t ha ha hs ht
  have hv : 0 < (meanFlow a s).value := div_pos ha hs
  rw [twice, div_self ha.ne', one_mul] at h
  have hne := hv.ne'
  field_simp at h ⊢
  linarith

theorem unchanged_duration (a b : Reading d .coordinate) (s t : ℝ)
    (ha : 0 < a.value) (hb : 0 < b.value) (hs : 0 < s) (ht : 0 < t)
    (longer : b.value = 2 * a.value)
    (faster : (meanFlow b t).value = 2 * (meanFlow a s).value) : t = s := by
  have h := duration_change a b s t ha hb hs ht
  have hv : 0 < (meanFlow a s).value := div_pos ha hs
  rw [faster, longer, mul_div_cancel_right₀ _ ha.ne'] at h
  have hne := hv.ne'
  field_simp at h
  linarith

/-- A discrete operation trace uses interval means. The constant-effort sum over all moves
gives exactly the power used in the rate comparison, including any reversals. -/
theorem trace_mean_power (task : MentalSystem.Task S) (states : ℕ → S)
    (n : ℕ) (f : Reading .mental .effort) (t : ℝ) (_ht : 0 < t) :
    MentalSystem.discreteWork task states (fun _ => f.value) n / t =
      (portPower f ⟨MentalSystem.meanRate task (states 0) (states n) t⟩).value := by
  rw [MentalSystem.constant_effort_work]
  exact congrArg Reading.value (constant_mean_power f
    (displacement ⟨task.inputPosition (states 0)⟩ ⟨task.inputPosition (states n)⟩) t)

/-- A row of the paired example states the displacement, effort, delivered
power, mean velocity and elapsed time. Check both the work and rate accounts. -/
def rateRow (d : Domain) (a f p v t : ℝ) : Prop :=
  0 < t ∧ 0 < f ∧ (meanFlow (d := d) ⟨a⟩ t).value = v ∧
    (portPower (d := d) ⟨f⟩ ⟨v⟩).value = p ∧
    (meanPower (constantWork (d := d) ⟨f⟩ ⟨a⟩) t).value = p

noncomputable def pathWork (effort : ℝ → Reading d .effort)
    (coordinate : ℝ → Reading d .coordinate) (start finish : ℝ) : Reading d .work :=
  ⟨∫ t in start..finish, (portPower (effort t) (flow coordinate t)).value⟩

/-- All five rows instantiate the same signed port law. A coordinate-only load
can be integrated between the endpoints even when motion reverses. -/
theorem coordinate_integral (coordinate : ℝ → Reading d .coordinate)
    (load : ℝ → Reading d .effort) (start finish : ℝ)
    (hl : Continuous (fun x => (load x).value))
    (hq : Differentiable ℝ (fun t => (coordinate t).value))
    (hi : IntervalIntegrable
      (fun t => (portPower (load (coordinate t).value) (flow coordinate t)).value)
      MeasureTheory.volume start finish) :
    (pathWork (fun t => load (coordinate t).value) coordinate start finish).value =
      ∫ x in (coordinate start).value..(coordinate finish).value, (load x).value := by
  let task : MentalSystem.Task ℝ := ⟨id, fun _ => True⟩
  let run : MentalSystem.Trajectory ℝ :=
    ⟨fun t => (coordinate t).value, fun t => (load (coordinate t).value).value⟩
  exact MentalSystem.work_eq_arc_integral task run _ start finish hl hq (fun _ => rfl) hi

/-- The fixed-effort work formula follows from the same integral on either
smooth coordinate, including when the path reverses direction. -/
theorem fixed_path_work (q : ℝ → Reading d .coordinate) (f : Reading d .effort) (s t : ℝ)
    (hq : Differentiable ℝ (fun u => (q u).value))
    (hi : IntervalIntegrable (fun u => (portPower f (flow q u)).value)
      MeasureTheory.volume s t) :
    (pathWork (fun _ => f) q s t).value =
      (constantWork f (displacement (q s) (q t))).value := by
  rw [coordinate_integral q (fun _ => f) s t continuous_const hq hi,
    intervalIntegral.integral_const]
  simp [constantWork, displacement, smul_eq_mul, mul_comm]

theorem mental_work_is_port_work (task : MentalSystem.Task S) (run : MentalSystem.Trajectory S)
    (a b : ℝ) : MentalSystem.work task run a b =
    (pathWork (d := .mental) (fun t => ⟨run.effort t⟩)
      (fun t => ⟨task.inputPosition (run.state t)⟩) a b).value := rfl

/-- At constant efforts the work ratio has two independently variable factors. -/
theorem work_ratio (f g : Reading d .effort) (a b : Reading d .coordinate)
    (hg : 0 < g.value) (hb : 0 < b.value) :
    (ratio (constantWork f a) (constantWork g b) (mul_pos hg hb)).value =
      (effortGain f g hg).value * (ratio a b hb).value := by
  exact mul_div_mul_comm _ _ _ _

theorem effort_ratio_of_equal_work (f g : Reading d .effort) (a b : Reading d .coordinate)
    (hg : 0 < g.value) (ha : 0 < a.value)
    (sameWork : constantWork f a = constantWork g b) :
    (effortGain f g hg).value = (ratio b a ha).value := by
  apply (div_eq_div_iff hg.ne' ha.ne').mpr
  simpa [constantWork, mul_comm] using congrArg Reading.value sameWork

/-- At fixed work, the effort ratio is precisely the input rate ratio
needed to break even. This applies to the motor and the mental example. -/
theorem slowdown_at_equal_work (f g : Reading d .effort) (a b : Reading d .coordinate)
    (s t : ℝ) (hg : 0 < g.value) (ha : 0 < a.value) (hb : 0 < b.value)
    (_hs : 0 < s) (ht : 0 < t) (same : constantWork f a = constantWork g b) :
    s < t ↔ (meanFlow b t).value / (meanFlow a s).value < (effortGain f g hg).value := by
  rw [effort_ratio_of_equal_work f g a b hg ha same]
  change s < t ↔ (b.value / t) / (a.value / s) < b.value / a.value
  field_simp

/-- Input operation coordinate: twenty updates versus four. -/
theorem tally_work_ratio (f g : Reading .mental .effort) (hg : 0 < g.value) :
    (constantWork f ⟨20⟩).value / (constantWork g ⟨4⟩).value =
      5 * (effortGain f g hg).value := by
  dsimp [constantWork, effortGain, ratio]
  ring

/-- The very same two step counts admit different effort gains. -/
theorem tally_counterexample :
    (ratio (d := .mental) (k := .coordinate) ⟨20⟩ ⟨4⟩ (by norm_num)).value = 5 ∧
    (effortGain (d := .mental) ⟨1⟩ ⟨1⟩ (by norm_num)).value = 1 ∧
    (effortGain (d := .mental) ⟨1⟩ ⟨5⟩ (by norm_num)).value = 1/5 := by
  norm_num [ratio, effortGain]

/-- Travel is paired with effort for work; flow is paired with effort for power. -/
inductive PortLaw where
  | work | power

def PortLaw.motionRole : PortLaw → Role
  | .work => .coordinate
  | .power => .flow

noncomputable def PortLaw.transfer (law : PortLaw) (effort : Reading d .effort)
    (motion : Reading d law.motionRole) : ℝ :=
  match law with
  | .work => (constantWork effort motion).value
  | .power => (portPower effort motion).value

/-- A lossless effort-increasing port, with a direct drive as reference.
Input travel (or flow) must strictly exceed the corresponding output. -/
structure IdealEffortGain (d : Domain) (law : PortLaw) where
  inputEffort : Reading d .effort
  outputEffort : Reading d .effort
  inputMotion : Reading d law.motionRole
  outputMotion : Reading d law.motionRole
  positiveInput : 0 < inputEffort.value
  positiveOutputMotion : 0 < outputMotion.value
  longerInput : outputMotion.value < inputMotion.value
  balance : law.transfer inputEffort inputMotion = law.transfer outputEffort outputMotion

noncomputable def IdealEffortGain.gain (p : IdealEffortGain d law) : Ratio d .effort :=
  effortGain p.outputEffort p.inputEffort p.positiveInput

/-- Multiplying the supplied effort by its gain recovers the output effort.
This is a ratio identity. It does not require a work balance. -/
theorem output_effort (outEff inEff : Reading d .effort) (h : 0 < inEff.value) :
    outEff.value = (effortGain outEff inEff h).value * inEff.value := by
  exact (div_mul_cancel₀ outEff.value h.ne').symm

/-- With a fixed positive output reference, lowering the supplied effort
increases advantage, even when the work of the method changes. -/
theorem gain_increases_at_fixed_output (ref old new : Reading d .effort)
    (hr : 0 < ref.value) (ho : 0 < old.value) (hn : 0 < new.value)
    (less : new.value < old.value) :
    (effortGain ref old ho).value < (effortGain ref new hn).value := by
  change ref.value / old.value < ref.value / new.value
  rw [div_lt_div_iff₀ ho hn]
  exact mul_lt_mul_of_pos_left less hr

/-- Capacity in task equivalents. Whole completions must fit under this bound. -/
noncomputable def taskCapacity (budget cost : Reading d .work) : ℝ :=
  budget.value / cost.value

theorem tasks_fit_iff (budget cost : Reading d .work) (hc : 0 < cost.value) (n : ℕ) :
    (n : ℝ) * cost.value ≤ budget.value ↔ (n : ℝ) ≤ taskCapacity budget cost :=
  (le_div_iff₀ hc).symm

/-- A common positive conversion from work units to joules preserves capacity.
Whether such a conversion holds for a mental system is an empirical premise. -/
theorem capacity_under_common_conversion (budget cost : Reading d .work)
    (joulesPerUnit : ℝ) (h : 0 < joulesPerUnit) :
    (joulesPerUnit * budget.value) / (joulesPerUnit * cost.value) =
      taskCapacity budget cost :=
  mul_div_mul_left _ _ h.ne'

theorem capacity_from_gain (budget : Reading d .work) (ref supplied : Reading d .effort)
    (travel : Reading d .coordinate) (hr : 0 < ref.value) (he : 0 < supplied.value)
    (ht : 0 < travel.value) :
    taskCapacity budget (constantWork supplied travel) =
      budget.value * (effortGain ref supplied he).value / (ref.value * travel.value) := by
  change budget.value / (supplied.value * travel.value) =
    budget.value * (ref.value / supplied.value) / (ref.value * travel.value)
  field_simp

theorem capacity_increases_at_fixed_travel (budget : Reading d .work)
    (old new : Reading d .effort) (travel : Reading d .coordinate)
    (hb : 0 < budget.value) (hn : 0 < new.value) (ht : 0 < travel.value)
    (less : new.value < old.value) :
    taskCapacity budget (constantWork old travel) <
      taskCapacity budget (constantWork new travel) := by
  exact div_lt_div_of_pos_left hb (mul_pos hn ht) (mul_lt_mul_of_pos_right less ht)

/-- Each row records input effort, travel, gain, work per task and capacity.
All rows share the same illustrative reference effort and work budget. -/
def budgetRow (e a k w n : ℝ) : Prop :=
  ∃ h : 0 < e,
    (effortGain (d := .mental) ⟨100⟩ ⟨e⟩ h).value = k ∧
    (constantWork (d := .mental) ⟨e⟩ ⟨a⟩).value = w ∧
    taskCapacity ⟨1000⟩ (constantWork (d := .mental) ⟨e⟩ ⟨a⟩) = n

theorem mental_budget_examples :
    budgetRow 100 1 1 100 10 ∧ budgetRow 50 1 2 50 20 ∧ budgetRow 50 2 2 100 10 := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
    norm_num [effortGain, ratio, constantWork, taskCapacity]

/-- For a positive batch of identical tasks at constant effort, both the effort
per operation and the total work must fit. Assume no other limiting resource. -/
def fitsLimits (limit : Reading d .effort) (budget : Reading d .work)
    (e : Reading d .effort) (travel : Reading d .coordinate) (n : ℕ) : Prop :=
  0 < n ∧ e.value ≤ limit.value ∧ (n : ℝ) * (constantWork e travel).value ≤ budget.value

/-- Equal work can be redistributed across easier operations. -/
theorem easier_steps_enable_task (limit old new : Reading d .effort)
    (budget : Reading d .work) (a b : Reading d .coordinate) (n : ℕ) (hn : 0 < n)
    (tooHard : limit.value < old.value) (within : new.value ≤ limit.value)
    (same : constantWork old a = constantWork new b)
    (enough : (n : ℝ) * (constantWork old a).value ≤ budget.value) :
    ¬ fitsLimits limit budget old a 1 ∧ fitsLimits limit budget new b n := by
  exact ⟨fun h => (not_le_of_gt tooHard) h.2.1, hn, within, same ▸ enough⟩

theorem mental_effort_limit_example :
    ¬ fitsLimits (d := .mental) ⟨50⟩ ⟨1000⟩ ⟨100⟩ ⟨1⟩ 1 ∧
      fitsLimits (d := .mental) ⟨50⟩ ⟨1000⟩ ⟨50⟩ ⟨2⟩ 10 := by
  apply easier_steps_enable_task
  · norm_num
  · norm_num
  · exact le_rfl
  · norm_num [constantWork]
  · norm_num [constantWork]

/-- Work transferred over an interval at a specified mean power. -/
noncomputable def workAtMeanPower (power : Reading d .power) (seconds : ℝ) :
    Reading d .work := ⟨power.value * seconds⟩

theorem balanced_interval (p : IdealEffortGain d .power) (seconds : ℝ) :
    workAtMeanPower (portPower p.inputEffort p.inputMotion) seconds =
    workAtMeanPower (portPower p.outputEffort p.outputMotion) seconds := by
  have h : (portPower p.inputEffort p.inputMotion).value =
      (portPower p.outputEffort p.outputMotion).value := p.balance
  simp only [workAtMeanPower, h]

theorem ideal_gain_is_reciprocal (p : IdealEffortGain d law) :
    p.gain.value = p.inputMotion.value / p.outputMotion.value ∧
      1 < p.gain.value := by
  have balance := p.balance
  have products : p.outputEffort.value * p.outputMotion.value =
      p.inputMotion.value * p.inputEffort.value := by
    cases law <;> simpa [PortLaw.transfer, constantWork, portPower, mul_comm] using balance.symm
  have reciprocal : p.gain.value = p.inputMotion.value / p.outputMotion.value :=
    (div_eq_div_iff p.positiveInput.ne' p.positiveOutputMotion.ne').mpr products
  rw [reciprocal]
  exact ⟨rfl, (one_lt_div p.positiveOutputMotion).mpr p.longerInput⟩

/-- Equal work and equal delivered mean power fix elapsed time. The gain
appears in the rate at the input, where the longer travel takes place. -/
theorem ideal_timing (p : IdealEffortGain d .work) (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (power : meanPower (constantWork p.inputEffort p.inputMotion) t =
      meanPower (constantWork p.outputEffort p.outputMotion) s) :
    (meanFlow p.inputMotion t).value / (meanFlow p.outputMotion s).value = p.gain.value ∧
    t = s := by
  have ha := p.positiveOutputMotion
  have hb := ha.trans p.longerInput
  have hw : 0 < (constantWork p.inputEffort p.inputMotion).value :=
    mul_pos p.positiveInput hb
  have balance : (constantWork p.inputEffort p.inputMotion).value =
      (constantWork p.outputEffort p.outputMotion).value := p.balance
  have h := congrArg Reading.value power
  simp only [meanPower, ← balance] at h
  have same : t = s := by
    have eq := (div_eq_div_iff ht.ne' hs.ne').mp h
    exact (mul_left_cancel₀ hw.ne' eq).symm
  refine ⟨?_, same⟩
  rw [same, (ideal_gain_is_reciprocal p).1]
  exact div_div_div_cancel_right₀ hs.ne' _ _

noncomputable def pulleyPort : IdealEffortGain .linear .work where
  inputEffort := ⟨50⟩
  outputEffort := ⟨100⟩
  inputMotion := ⟨2⟩
  outputMotion := ⟨1⟩
  positiveInput := by norm_num
  positiveOutputMotion := by norm_num
  longerInput := by norm_num
  balance := by norm_num [PortLaw.transfer, constantWork]

noncomputable def transformerPort : IdealEffortGain .electrical .power where
  inputEffort := ⟨50⟩
  outputEffort := ⟨100⟩
  inputMotion := ⟨2⟩
  outputMotion := ⟨1⟩
  positiveInput := by norm_num
  positiveOutputMotion := by norm_num
  longerInput := by norm_num
  balance := by norm_num [PortLaw.transfer, portPower]

/-- The ideal task is assigned one workload. The operation trace supplies
travel independently. Constant effort on each route is work divided by travel. -/
noncomputable def sortingLoad : Reading .mental .work := ⟨100⟩

noncomputable def sortTravel (ops : List MentalSystem.SortOp) : Reading .mental .coordinate :=
  ⟨MentalSystem.advance MentalSystem.sortingTask [] ops⟩

noncomputable def uniformEffort (w : Reading d .work) (a : Reading d .coordinate)
    (_ha : 0 < a.value) : Reading d .effort := ⟨w.value / a.value⟩

/-- The input records the two actual decisions. The output is valued at the
direct method on the same list, not a third operation or a physical energy reading.
Equal work is built into this ideal example. -/
noncomputable def sortingPort : IdealEffortGain .mental .work where
  inputEffort := uniformEffort sortingLoad (sortTravel MentalSystem.pairwise)
    (by norm_num [sortTravel, MentalSystem.advance, MentalSystem.sortingTask, MentalSystem.pairwise])
  outputEffort := uniformEffort sortingLoad (sortTravel MentalSystem.direct)
    (by norm_num [sortTravel, MentalSystem.advance, MentalSystem.sortingTask, MentalSystem.direct])
  inputMotion := sortTravel MentalSystem.pairwise
  outputMotion := sortTravel MentalSystem.direct
  positiveInput := by norm_num [uniformEffort, sortingLoad, sortTravel, MentalSystem.advance,
    MentalSystem.sortingTask, MentalSystem.pairwise]
  positiveOutputMotion := by norm_num [sortTravel, MentalSystem.advance,
    MentalSystem.sortingTask, MentalSystem.direct]
  longerInput := by norm_num [sortTravel, MentalSystem.advance, MentalSystem.sortingTask,
    MentalSystem.pairwise, MentalSystem.direct]
  balance := by norm_num [PortLaw.transfer, constantWork, uniformEffort, sortingLoad, sortTravel,
    MentalSystem.advance, MentalSystem.sortingTask, MentalSystem.direct, MentalSystem.pairwise]

/-- Link the port to the actual sum over operations, including both local moves. -/
theorem sorting_balance :
    MentalSystem.sortWork MentalSystem.direct (fun _ => sortingPort.outputEffort.value) =
      sortingLoad.value ∧
    MentalSystem.sortWork MentalSystem.pairwise (fun _ => sortingPort.inputEffort.value) =
      sortingLoad.value ∧ sortingPort.outputEffort.value = 100 ∧
      sortingPort.inputEffort.value = 50 ∧ sortingLoad.value = 100 := by
  rw [(MentalSystem.sorting_work_sums _).1, (MentalSystem.sorting_work_sums _).2]
  norm_num [sortingPort, uniformEffort, sortingLoad, sortTravel, MentalSystem.advance,
    MentalSystem.sortingTask, MentalSystem.direct, MentalSystem.pairwise]

theorem sorting_gain : sortingPort.gain.value = 2 := by
  rw [(ideal_gain_is_reciprocal sortingPort).1]
  norm_num [sortingPort, sortTravel, MentalSystem.advance, MentalSystem.sortingTask,
    MentalSystem.direct, MentalSystem.pairwise]

/-- At fixed work, compare equal power with equal input rate. In the last
case the longer method takes twice the time and uses half the mean power. -/
def routeRates (p : IdealEffortGain d .work) : Prop :=
  rateRow d p.outputMotion.value p.outputEffort.value 50 (1/2) 2 ∧
  rateRow d p.inputMotion.value p.inputEffort.value 50 1 2 ∧
  rateRow d p.inputMotion.value p.inputEffort.value 25 (1/2) 4 ∧
  rateRow d p.outputMotion.value p.outputEffort.value 100 1 1

theorem paired_rates : routeRates pulleyPort ∧ routeRates sortingPort := by
  norm_num [routeRates, rateRow, pulleyPort, sortingPort, uniformEffort, sortingLoad, sortTravel,
    MentalSystem.advance, MentalSystem.sortingTask, MentalSystem.direct, MentalSystem.pairwise,
    meanFlow, portPower, meanPower, constantWork]

/-- The same observed operation counts, success and time also fit equal effort
and twice the pairwise power when we relax the ideal work balance. -/
theorem sorting_alternative :
    rateRow .mental (sortTravel MentalSystem.direct).value 100 50 (1/2) 2 ∧
    rateRow .mental (sortTravel MentalSystem.pairwise).value 100 100 1 2 ∧
    MentalSystem.sortWork MentalSystem.direct (fun _ => 100) = 100 ∧
    MentalSystem.sortWork MentalSystem.pairwise (fun _ => 100) = 200 := by
  rw [(MentalSystem.sorting_work_sums _).1, (MentalSystem.sorting_work_sums _).2]
  norm_num [rateRow, sortTravel, MentalSystem.advance, MentalSystem.sortingTask,
    MentalSystem.direct, MentalSystem.pairwise, meanFlow, portPower, meanPower, constantWork]

/-- The pairwise route loses exactly when its mean input rate falls short of
twice the direct rate. This comparison does not need the equal-work premise. -/
theorem sorting_slower_iff (s t : ℝ) (hs : 0 < s) (ht : 0 < t) :
    s < t ↔ (meanFlow (sortTravel MentalSystem.pairwise) t).value <
      2 * (meanFlow (sortTravel MentalSystem.direct) s).value := by
  change s < t ↔ (sortTravel MentalSystem.pairwise).value / t <
    2 * ((sortTravel MentalSystem.direct).value / s)
  have one : (sortTravel MentalSystem.direct).value = 1 := MentalSystem.sorting_example.2.2.2.2.2.2.1
  have two : (sortTravel MentalSystem.pairwise).value = 2 := MentalSystem.sorting_example.2.2.2.2.2.2.2
  rw [one, two, ← mul_div_assoc, mul_one, div_lt_div_iff₀ ht hs]
  exact (mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).symm

theorem sorting_equal_rate (s t : ℝ) (hs : 0 < s) (ht : 0 < t)
    (same : meanFlow (sortTravel MentalSystem.pairwise) t =
      meanFlow (sortTravel MentalSystem.direct) s) : t = 2 * s := by
  have h := congrArg Reading.value same
  change (sortTravel MentalSystem.pairwise).value / t =
    (sortTravel MentalSystem.direct).value / s at h
  rw [show (sortTravel MentalSystem.pairwise).value = 2 from
        MentalSystem.sorting_example.2.2.2.2.2.2.2,
      show (sortTravel MentalSystem.direct).value = 1 from
        MentalSystem.sorting_example.2.2.2.2.2.2.1,
      div_eq_div_iff ht.ne' hs.ne', one_mul] at h
  exact h.symm

theorem lift_and_transformer :
    (constantWork (d := .linear) ⟨100⟩ ⟨1⟩).value = 100 ∧
    (constantWork (d := .linear) ⟨50⟩ ⟨2⟩).value = 100 ∧
    (effortGain (d := .linear) ⟨100⟩ ⟨50⟩ (by norm_num)).value = 2 ∧
    (portPower (d := .electrical) ⟨50⟩ ⟨2⟩).value = 100 ∧
    (portPower (d := .electrical) ⟨100⟩ ⟨1⟩).value = 100 ∧
    (effortGain (d := .electrical) ⟨100⟩ ⟨50⟩ (by norm_num)).value = 2 := by
  norm_num [constantWork, portPower, effortGain, ratio]

/-- Constant background power and additive event energies are explicit premises. -/
theorem event_mean_power (n : ℕ) (cost count : Fin n → ℝ) (background elapsed energy : ℝ)
    (ht : 0 < elapsed)
    (budget : energy = background * elapsed + ∑ i, cost i * count i) :
    energy / elapsed = background + ∑ i, cost i * (count i / elapsed) := by
  rw [budget, add_div, mul_div_cancel_right₀ _ ht.ne', Finset.sum_div]
  simp only [mul_div_assoc]

theorem successive_savings (cost : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (cost i - cost (i+1)) = cost 0 - cost n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring


/-- Which boundary resource is counted. Fix the task, acceptance rule, boundary
and units for the whole comparison before assigning these readings. -/
inductive Resource where
  | joules | operations | bytes

structure Demand (r : Resource) where
  perOutput : ℝ
structure Supply (r : Resource) where
  perSecond : ℝ
  positive : 0 < perSecond

noncomputable def serviceTime (demand : Demand r) (supply : Supply r) : ℝ :=
  demand.perOutput / supply.perSecond

theorem budget_floor (energy : Demand .joules) (ops : Demand .operations) (bytes : Demand .bytes)
    (power : Supply .joules) (compute : Supply .operations) (bandwidth : Supply .bytes)
    (outputs elapsed : ℝ) (hn : 0 < outputs)
    (he : energy.perOutput * outputs ≤ power.perSecond * elapsed)
    (hc : ops.perOutput * outputs ≤ compute.perSecond * elapsed)
    (hb : bytes.perOutput * outputs ≤ bandwidth.perSecond * elapsed) :
    max (serviceTime energy power) (max (serviceTime ops compute) (serviceTime bytes bandwidth))
      ≤ elapsed / outputs :=
  MentalAdvantage.time_per_output_floor _ _ _ _ _ _ _ _ hn power.positive
    compute.positive bandwidth.positive he hc hb

noncomputable def serial (ops : Demand .operations) (traffic : Demand .bytes)
    (compute : Supply .operations) (bandwidth : Supply .bytes) : ℝ :=
  serviceTime ops compute + serviceTime traffic bandwidth

theorem serial_difference (ops : Demand .operations) (traffic : Demand .bytes)
    (saved : Demand .operations) (extra : Demand .bytes)
    (compute : Supply .operations) (bandwidth : Supply .bytes) :
    serial ops ⟨traffic.perOutput + extra.perOutput⟩ compute bandwidth -
      serial ⟨ops.perOutput + saved.perOutput⟩ traffic compute bandwidth =
        serviceTime extra bandwidth - serviceTime saved compute :=
  MentalAdvantage.inherited_gap _ _ _ _ _ _

theorem example_time_and_energy :
    (6:ℝ)*6 = 36 ∧ (8:ℝ)*4 = 32 ∧ (6:ℝ)/4 = 1.5 ∧ (36:ℝ)/32 = 1.125 := by norm_num

theorem example_service_times :
    max ((12:ℝ)/12) (max (24/24) (60/20)) = 3 ∧
    max ((12:ℝ)/12) (max (24/48) (60/20)) = 3 ∧
    max ((12:ℝ)/12) (max (24/24) (30/20)) = 1.5 := by norm_num

/-- The same amount/rate identity works in each resource's own units.
Adding times is a separate premise about the execution schedule. -/
theorem stage_duration (x : Demand r) (rate : Supply r) (t : ℝ)
    (ht : 0 < t) (observed : rate.perSecond = x.perOutput / t) :
    t = serviceTime x rate := by
  unfold serviceTime
  exact (eq_div_iff rate.positive.ne').mpr (by rw [observed]; field_simp)

theorem serial_from_rates (ops : Demand .operations) (bytes : Demand .bytes)
    (c : Supply .operations) (b : Supply .bytes) (u v t : ℝ)
    (hu : 0 < u) (hv : 0 < v) (hc : c.perSecond = ops.perOutput / u)
    (hb : b.perSecond = bytes.perOutput / v) (sequential : t = u + v) :
    t = serial ops bytes c b := by
  exact sequential.trans (congrArg₂ (· + ·) (stage_duration ops c u hu hc)
    (stage_duration bytes b v hv hb))

theorem example_transfer_times :
    MentalAdvantage.serialTime 8 1 1 1 = 9 ∧ MentalAdvantage.serialTime 8 1 4 1 = 3 ∧
    MentalAdvantage.serialTime 2 4 1 1 = 6 ∧ MentalAdvantage.serialTime 2 4 4 1 = 4.5 ∧
    MentalAdvantage.serialTime 5 1 1 1 = 6 ∧ MentalAdvantage.serialTime 5 1 4 1 = 2.25 ∧
    (3:ℝ)/4.5 = 2/3 ∧ (3:ℝ)/2.25 = 4/3 := by norm_num [MentalAdvantage.serialTime]


/-- A tally state records updates and marks accounted for. One update is one input arc,
regardless of how many marks it covers. Both must report exactly twenty. -/
def tallyTask : MentalSystem.Task (ℕ × ℕ) where
  inputPosition := fun state => state.1
  accepts := fun state => state.2 = 20

def countBy (groupSize updates : ℕ) : ℕ × ℕ := (updates, groupSize * updates)

theorem tally_same_answer :
    tallyTask.accepts (countBy 1 20) ∧ tallyTask.accepts (countBy 5 4) ∧
    MentalSystem.advance tallyTask (countBy 1 0) (countBy 1 20) = 20 ∧
    MentalSystem.advance tallyTask (countBy 5 0) (countBy 5 4) = 4 ∧
    (List.range 4).map (fun i => (countBy 5 (i+1)).2) = [5, 10, 15, 20] := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩ <;> norm_num [MentalSystem.advance, tallyTask, countBy]

def tallyAdvance (groupSize updates : ℕ) : Reading .mental .coordinate :=
  ⟨MentalSystem.advance tallyTask (countBy groupSize 0) (countBy groupSize updates)⟩

/-- Under equal work, four grouped updates require five times the effort per
operation. The single-to-group effort ratio is therefore one fifth. -/
theorem tally_effort_gain_at_equal_work (before after : Reading .mental .effort)
    (total : Reading .mental .work) (positive : 0 < after.value)
    (byOnes : constantWork before (tallyAdvance 1 20) = total)
    (byFives : constantWork after (tallyAdvance 5 4) = total) :
    (effortGain before after positive).value = 1/5 := by
  have ones : (tallyAdvance 1 20).value = 20 := tally_same_answer.2.2.1
  have fives : (tallyAdvance 5 4).value = 4 := tally_same_answer.2.2.2.1
  have forward : 0 < (tallyAdvance 1 20).value := by rw [ones]; norm_num
  rw [effort_ratio_of_equal_work _ _ _ _ positive forward (byOnes.trans byFives.symm)]
  norm_num [ratio, ones, fives]

/-- Total work for the route is the number of updates times the work per update.
Divide by its advance in operations to obtain the average effort along the route. -/
noncomputable def tallyMeanEffort (groupSize updates : ℕ) (w : Reading .mental .work) :
    Reading .mental .effort :=
  ⟨updates * w.value / (tallyAdvance groupSize updates).value⟩

theorem tally_work_balance (groupSize updates : ℕ) (w : Reading .mental .work)
    (forward : 0 < (tallyAdvance groupSize updates).value) :
    (constantWork (tallyMeanEffort groupSize updates w) (tallyAdvance groupSize updates)).value =
      updates * w.value :=
  div_mul_cancel₀ _ forward.ne'

theorem tally_group_effort_pos (w : Reading .mental .work) (hw : 0 < w.value) :
    0 < (tallyMeanEffort 5 4 w).value := by
  change 0 < (4 : ℝ) * w.value / MentalSystem.advance tallyTask (countBy 5 0) (countBy 5 4)
  rw [tally_same_answer.2.2.2.1]
  positivity

/-- The update counts alone leave the relative work of recognizing a group open. -/
theorem tally_gain_for_update_costs (single group : Reading .mental .work) (hg : 0 < group.value) :
    (effortGain (tallyMeanEffort 1 20 single) (tallyMeanEffort 5 4 group)
      (tally_group_effort_pos group hg)).value = single.value / group.value := by
  dsimp only [effortGain, ratio, tallyMeanEffort, tallyAdvance]
  rw [tally_same_answer.2.2.1, tally_same_answer.2.2.2.1]
  norm_num

theorem first_profitable_use (n : ℕ) : 60 < 2*n ↔ 31 ≤ n := by omega

theorem matched_positive_ratio (source load : ℝ) (hs : 0 < source) (hl : 0 < load) :
    let k := Real.sqrt (load/source)
    0 < k ∧ load = source * k^2 := by
  dsimp only
  rw [Real.sq_sqrt (div_pos hl hs).le]
  exact ⟨Real.sqrt_pos_of_pos (div_pos hl hs), by field_simp⟩

theorem constant_input_energy (voltage current duration : ℝ) :
    (∫ _ in (0:ℝ)..duration, (portPower (d := .electrical) ⟨voltage⟩ ⟨current⟩).value) =
      voltage * (current * duration) := by
  rw [intervalIntegral.integral_const]
  simp only [portPower, sub_zero, smul_eq_mul]
  ring

/-- Steady rotation, linear torque-speed curve and ideal reduction r.
The load torque divided by r is the torque required at the motor. -/
noncomputable def drumSpeed (load stall : Reading .rotary .effort)
    (free : Reading .rotary .flow) (r : ℝ) : Reading .rotary .flow :=
  ⟨free.value * (1 - load.value / (r * stall.value)) / r⟩

noncomputable def liftSeconds (load stall : Reading .rotary .effort)
    (free : Reading .rotary .flow) (angle : Reading .rotary .coordinate) (r : ℝ) :=
  angle.value / (drumSpeed load stall free r).value

/-- The electrical and rotary laws have the same scalar form after units are fixed. -/
theorem fastest_gear (load stall : Reading .rotary .effort)
    (free : Reading .rotary .flow) (angle : Reading .rotary .coordinate) (r : ℝ)
    (hl : 0 < load.value) (hs : 0 < stall.value) (hf : 0 < free.value)
    (ha : 0 < angle.value) (hr : 1 ≤ r) (moves : load.value / stall.value < r) :
    liftSeconds load stall free angle (max 1 (2 * load.value / stall.value)) ≤
      liftSeconds load stall free angle r :=
  ElectricalChain.physical_optimum _ _ _ _ _ hl hs hf ha hr moves

theorem best_gear_moves (load stall : Reading .rotary .effort) (free : Reading .rotary .flow)
    (hl : 0 < load.value) (hs : 0 < stall.value) (hf : 0 < free.value) :
    let r := ElectricalChain.optimalRatio (load.value / stall.value)
    1 ≤ r ∧ 0 < (drumSpeed load stall free r).value := by
  obtain ⟨hr, hm⟩ := ElectricalChain.optimal_ratio_feasible _ (div_pos hl hs)
  exact ⟨hr, (ElectricalChain.positive_current_iff _ _ _ _ hs hf (lt_of_lt_of_le zero_lt_one hr)).mpr
    ((div_lt_iff₀ hs).mp hm)⟩

theorem gear_work (m : Reading .rotary .effort) (a : Reading .rotary .coordinate)
    (r : ℝ) (hr : 0 < r) :
    constantWork (d := .rotary) ⟨m.value / r⟩ ⟨r * a.value⟩ = constantWork m a := by
  unfold constantWork
  congr 1
  field_simp

theorem geared_lift_example :
    (constantWork (d := .rotary) ⟨50⟩ ⟨2⟩).value = 100 ∧
    (constantWork (d := .rotary) ⟨100⟩ ⟨1⟩).value = 100 ∧
    max 1 (2 * (100:ℝ) / 50) = 4 ∧ max 1 (2 * (100:ℝ) / 200) = 1 ∧
    (drumSpeed ⟨100⟩ ⟨50⟩ ⟨4⟩ 4).value = 1/2 ∧
    (drumSpeed ⟨100⟩ ⟨200⟩ ⟨4⟩ 4).value = 7/8 ∧
    (drumSpeed ⟨100⟩ ⟨200⟩ ⟨4⟩ 1).value = 2 ∧
    liftSeconds ⟨100⟩ ⟨50⟩ ⟨4⟩ ⟨1⟩ 4 = 2 ∧
    liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 4 = 8/7 ∧
    liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 1 = 1/2 ∧
    liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 4 - liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 1 = 9/14 := by
  norm_num [constantWork, liftSeconds, drumSpeed]

/-- In a lossless transmission the input torque is load torque divided by
the reduction. The resulting effort ratio is mechanical advantage. -/
theorem transmission_advantage (load : Reading .rotary .effort) (r : ℝ)
    (hl : 0 < load.value) (hr : 0 < r) :
    (effortGain load ⟨load.value / r⟩ (div_pos hl hr)).value = r := by
  simp only [effortGain, ratio]
  field_simp

/-- At the motor shaft (direct drive), torque times angular speed peaks at
half stall torque for the stated linear speed law. -/
theorem motor_peak (stall : Reading .rotary .effort) (free : Reading .rotary .flow)
    (hs : 0 < stall.value) (hf : 0 < free.value) :
    let half : Reading .rotary .effort := ⟨stall.value / 2⟩
    (portPower half (drumSpeed half stall free 1)).value = stall.value * free.value / 4 ∧
    ∀ m : Reading .rotary .effort,
      (portPower m (drumSpeed m stall free 1)).value ≤ stall.value * free.value / 4 := by
  simp only [portPower, drumSpeed, one_mul, div_one]
  constructor
  · field_simp
    ring
  · intro m
    have h := mul_nonneg hf.le (sq_nonneg (stall.value - 2 * m.value))
    field_simp
    nlinarith

/-- Compare both transmission settings on each motor. Direct drive demands
more than the smaller motor's stall torque, so no lift time is assigned. -/
theorem transmission_comparison :
    (50 : ℝ) * 4 / 4 = 50 ∧ (200 : ℝ) * 4 / 4 = 200 ∧
    (100 : ℝ) / 1 = 100 ∧ (100 : ℝ) / 1 > 50 ∧
    ¬ (0 < (drumSpeed ⟨100⟩ ⟨50⟩ ⟨4⟩ 1).value) ∧
    (100 : ℝ) / 4 = 25 ∧
    (constantWork (d := .rotary) ⟨25⟩ ⟨4⟩).value = 100 ∧
    4 * (drumSpeed ⟨100⟩ ⟨200⟩ ⟨4⟩ 4).value = 7/2 ∧
    (drumSpeed ⟨100⟩ ⟨200⟩ ⟨4⟩ 1).value = 2 ∧
    liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 4 /
      liftSeconds ⟨100⟩ ⟨200⟩ ⟨4⟩ ⟨1⟩ 1 = 16/7 ∧ (16 : ℝ)/7 > 2 := by
  norm_num [constantWork, liftSeconds, drumSpeed]

/-- Parameterize the shaft by speed for the plotted four-radian/s motors.
The corresponding torque gives that same speed under the existing motor law. -/
theorem motor_curve (stall : Reading .rotary .effort) (ω : ℝ) (hs : 0 < stall.value) :
    let torque : Reading .rotary .effort := ⟨stall.value * (1 - ω / 4)⟩
    (drumSpeed torque stall ⟨4⟩ 1).value = ω ∧
    (portPower torque (drumSpeed torque stall ⟨4⟩ 1)).value =
      stall.value * (1 - ω / 4) * ω := by
  simp only [drumSpeed, portPower]
  constructor <;> field_simp <;> ring

/-- A load line gives the same power at the shaft and the drum. -/
theorem lift_load_line (load stall : Reading .rotary .effort) (free : Reading .rotary .flow)
    (r : ℝ) (hr : 0 < r) :
    (portPower load (drumSpeed load stall free r)).value =
      (load.value / r) * (r * (drumSpeed load stall free r).value) := by
  simp only [portPower]
  field_simp

/-- Motor speed and shaft watts at the three positive intersections.
The missing fourth setting is ruled out by transmission_comparison. -/
theorem lift_operating_points :
    let point := fun (stall r : ℝ) =>
      let speed := drumSpeed ⟨100⟩ ⟨stall⟩ ⟨4⟩ r
      (r * speed.value, (portPower ⟨100⟩ speed).value)
    point 50 4 = (2, 50) ∧ point 200 4 = (3.5, 87.5) ∧ point 200 1 = (2, 200) := by
  norm_num [drumSpeed, portPower]

/-- With linear speed response the sign of the speed difference changes at
load times (1 + 1/r). The comparison of times requires both speeds positive. -/
theorem transmission_gap (load stall : Reading .rotary .effort)
    (free : Reading .rotary .flow) (r : ℝ) (hs : 0 < stall.value) (hr : 1 < r) :
    (drumSpeed load stall free 1).value - (drumSpeed load stall free r).value =
      free.value * (1 - 1/r) * (1 - load.value * (1 + 1/r) / stall.value) := by
  have hp : 0 < r := by linarith
  simp only [drumSpeed]
  field_simp
  ring

/-- Rank actual steady lift times only above direct stall. Both strict
orders and their common boundary follow from the same speed difference. -/
theorem transmission_crossing (load stall : Reading .rotary .effort)
    (free : Reading .rotary .flow) (angle : Reading .rotary .coordinate) (r : ℝ)
    (hl : 0 < load.value) (hs : load.value < stall.value) (hf : 0 < free.value)
    (ha : 0 < angle.value) (hr : 1 < r) :
    let direct := liftSeconds load stall free angle 1
    let reduced := liftSeconds load stall free angle r
    let tie := load.value * (1 + 1/r)
    (reduced < direct ↔ stall.value < tie) ∧
    (direct = reduced ↔ stall.value = tie) ∧
    (direct < reduced ↔ tie < stall.value) := by
  have hS := hl.trans hs
  have hp : 0 < r := by linarith
  have pos (k : ℝ) (hk : 1 ≤ k) : 0 < (drumSpeed load stall free k).value := by
    have hk' : 0 < k := by linarith
    have bound : load.value < k * stall.value :=
      hs.trans_le (le_mul_of_one_le_left hS.le hk)
    exact div_pos (mul_pos hf (sub_pos.mpr ((div_lt_one (by positivity)).mpr bound))) hk'
  have d := pos 1 le_rfl
  have g := pos r hr.le
  have gap := transmission_gap load stall free r hS hr
  have c := mul_pos hf (sub_pos.mpr ((div_lt_one hp).mpr hr))
  have faster : liftSeconds load stall free angle 1 < liftSeconds load stall free angle r ↔
      load.value * (1 + 1/r) < stall.value := by
    unfold liftSeconds
    rw [div_lt_div_iff₀ d g, mul_lt_mul_iff_right₀ ha, ← sub_pos, gap,
        mul_pos_iff_of_pos_left c, sub_pos, div_lt_one hS]
  have slower : liftSeconds load stall free angle r < liftSeconds load stall free angle 1 ↔
      stall.value < load.value * (1 + 1/r) := by
    unfold liftSeconds
    rw [div_lt_div_iff₀ g d, mul_lt_mul_iff_right₀ ha, ← sub_neg, gap,
        ← mul_zero (free.value * (1 - 1/r)), mul_lt_mul_iff_right₀ c,
        sub_neg, one_lt_div hS]
  refine ⟨slower, ?_, faster⟩
  simp only [le_antisymm_iff, ← not_lt, slower, faster]
  exact and_comm

/-- Points on the delivered-power plot and the two feasible lift times
on the low side of its crossing. All use the same 100 J load. -/
theorem lift_crossing_values :
    let t := fun (s r : ℝ) => liftSeconds ⟨100⟩ ⟨s⟩ ⟨4⟩ ⟨1⟩ r
    (100 : ℝ) * (1 + 1/4) = 125 ∧
    t 110 1 = 2.75 ∧ t 110 4 = 22/17 ∧ 1.285 < t 110 4 ∧ t 110 4 < 1.295 ∧
    t 125 1 = 5/4 ∧ t 125 4 = 5/4 ∧
    (portPower ⟨100⟩ (drumSpeed ⟨100⟩ ⟨125⟩ ⟨4⟩ 1)).value = 80 ∧
    (portPower ⟨100⟩ (drumSpeed ⟨100⟩ ⟨125⟩ ⟨4⟩ 4)).value = 80 := by
  norm_num [liftSeconds, drumSpeed, portPower]

/-- A shared continuous normalized rate g can be nonlinear. At zero
load fraction direct is faster, at full load it stalls. The interior tie
is feasible for both methods. This requires a response hypothesis in
addition to equal work and assumes neither uniqueness nor a mental stall. -/
theorem continuous_rate_tie (g : ℝ → ℝ) (r : ℝ) (hr : 1 < r)
    (hc : ContinuousOn g (Set.Icc 0 1)) (stall : g 1 = 0)
    (active : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 < g x) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, 0 < g x ∧ g x = g (x/r) / r := by
  have hp : 0 < r := by linarith
  have unit : 1/r < 1 := (div_lt_one hp).mpr hr
  have mapped : Set.MapsTo (fun x : ℝ => x/r) (Set.Icc 0 1) (Set.Icc 0 1) :=
    fun _ hx => ⟨div_nonneg hx.1 hp.le, ((div_le_div_of_nonneg_right hx.2 hp.le).trans unit.le)⟩
  have cont : ContinuousOn (fun x => g (x/r) / r - g x) (Set.Icc 0 1) :=
    ((hc.comp (continuousOn_id.div_const r) mapped).div_const r).sub hc
  have lo : g (0/r) / r - g 0 < 0 := by
    rw [zero_div, sub_neg, div_lt_iff₀ hp]
    exact lt_mul_of_one_lt_right (active 0 ⟨le_rfl, zero_lt_one⟩) hr
  have hi : 0 < g (1/r) / r - g 1 := by
    rw [stall, sub_zero]
    exact div_pos (active _ ⟨by positivity, unit⟩) hp
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one cont ⟨lo.le, hi.le⟩
  have hx0 : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact lo.ne he)
  have hx1 : x < 1 := hx.2.lt_of_ne (by rintro rfl; exact hi.ne he.symm)
  exact ⟨x, ⟨hx0, hx1⟩, active x ⟨hx0.le, hx1⟩, (sub_eq_zero.mp he).symm⟩

/-- For a given method, the measured rate ceiling and the available task
power are independent upper bounds. Neither needs to be attained. -/
theorem method_power_bound (ref e : Reading d .effort) (v limit : Reading d .flow)
    (budget : Reading d .power) (hr : 0 < ref.value) (he : 0 < e.value)
    (supply : (portPower e v).value ≤ budget.value) (speed : v.value ≤ limit.value) :
    (portPower e v).value ≤ min budget.value
      (ref.value * limit.value / (effortGain ref e he).value) := by
  refine le_min supply ?_
  have eq : ref.value * limit.value / (effortGain ref e he).value = e.value * limit.value := by
    simp only [effortGain, ratio]
    field_simp
  rw [eq]
  exact mul_le_mul_of_nonneg_left speed he.le

/-- The time needed for positive work obeys both reciprocal power bounds. -/
theorem method_time_bound (ref e : Reading d .effort) (a : Reading d .coordinate)
    (t : ℝ) (limit : Reading d .flow) (budget : Reading d .power)
    (hr : 0 < ref.value) (he : 0 < e.value) (ht : 0 < t)
    (hl : 0 < limit.value) (hb : 0 < budget.value)
    (supply : (meanPower (constantWork e a) t).value ≤ budget.value)
    (speed : (meanFlow a t).value ≤ limit.value) :
    max ((constantWork e a).value / budget.value)
      ((effortGain ref e he).value * (constantWork e a).value /
        (ref.value * limit.value)) ≤ t := by
  have h := method_power_bound ref e (meanFlow a t) limit budget hr he
    (by rw [← constant_mean_power]; exact supply) speed
  rw [← constant_mean_power] at h
  have hk : 0 < (effortGain ref e he).value := div_pos hr he
  refine max_le ?_ ?_
  · rw [div_le_iff₀ hb, mul_comm]
    exact (div_le_iff₀ ht).mp supply
  · have h' := (div_le_iff₀ ht).mp (show (constantWork e a).value / t ≤
        ref.value * limit.value / (effortGain ref e he).value from
        le_trans h (min_le_right _ _))
    rw [div_mul_eq_mul_div, le_div_iff₀ hk] at h'
    rw [div_le_iff₀ (mul_pos hr hl), mul_comm, mul_comm t]
    exact h'

/-- Hold work and the rate-limited time floor fixed across the intervention.
This concerns the lower bound only. Actual completion times can exceed it. -/
theorem fixed_rate_floor (work : Reading d .work) (before after : Reading d .power)
    (floor : ℝ) (hw : 0 ≤ work.value) (hb : 0 < before.value)
    (more : before.value ≤ after.value) (limited : work.value / before.value ≤ floor) :
    max (work.value / after.value) floor = max (work.value / before.value) floor := by
  have h := div_le_div_of_nonneg_left hw hb more
  rw [max_eq_right (h.trans limited), max_eq_right limited]

/-- A schedule with a fixed number of rounds. Completion here means reaching the end of the
schedule. Correctness of the chosen computation is a separate premise. -/
noncomputable def roundTask (rounds : ℕ) : MentalSystem.Task ℕ :=
  ⟨fun i => (i : ℝ), fun i => i = rounds⟩

/-- The displacement of a schedule uses the same step sum as any mental task. -/
noncomputable def roundAdvance (rounds : ℕ) : ℝ :=
  ∑ i ∈ Finset.range rounds, MentalSystem.advance (roundTask rounds) (id i) (id (i+1))

/-- One arc per round makes displacement numerically equal to the round count. -/
theorem round_advance (rounds : ℕ) : roundAdvance rounds = (rounds : ℝ) := by
  unfold roundAdvance
  rw [MentalSystem.sum_advance (roundTask rounds) id]
  simp [MentalSystem.advance, roundTask]

/-- Each elementary operation costs one work unit. Count the operations
actually run in a round, allowing the load to vary and processors to idle. -/
noncomputable def roundWork (load : ℕ → ℕ) (rounds : ℕ) : Reading .mental .work :=
  ⟨MentalSystem.discreteWork (roundTask rounds) id (fun i => load i) rounds⟩

theorem counted_work (load : ℕ → ℕ) (rounds : ℕ) :
    (roundWork load rounds).value = ∑ i ∈ Finset.range rounds, (load i : ℝ) := by
  simp [roundWork, MentalSystem.discreteWork, MentalSystem.advance, roundTask]

private theorem round_forward (rounds i : ℕ) (_ : i < rounds) :
    0 ≤ MentalSystem.advance (roundTask rounds) (id i) (id (i+1)) := by
  simp [MentalSystem.advance, roundTask]

theorem work_capacity (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C) :
    (roundWork load rounds).value ≤ (C : ℝ) * rounds := by
  have h := MentalSystem.bounded_effort_work (roundTask rounds) id (fun i => (load i : ℝ))
    rounds C (round_forward rounds) (fun i hi => Nat.cast_le.mpr (cap i hi))
  simpa [roundWork, MentalSystem.advance, roundTask] using h

theorem work_law (load : ℕ → ℕ) (rounds C : ℕ) (hc : 0 < C) (cap : ∀ i < rounds, load i ≤ C) :
    (roundWork load rounds).value / C ≤ (rounds : ℝ) := by
  have h := MentalSystem.travel_at_bounded_effort (roundTask rounds) id (fun i => (load i : ℝ))
    rounds C (by exact_mod_cast hc) (round_forward rounds) (fun i hi => Nat.cast_le.mpr (cap i hi))
  simpa [roundWork, MentalSystem.advance, roundTask] using h

/-- The dependency premise assigns successive operations on a chain to
strictly later rounds. Any chain works, including one of maximum length. -/
theorem work_span_laws (load : ℕ → ℕ) (rounds C S : ℕ) (hc : 0 < C)
    (cap : ∀ i < rounds, load i ≤ C) (slot : Fin S → Fin rounds) (later : StrictMono slot) :
    max ((roundWork load rounds).value / C) (S : ℝ) ≤ (rounds : ℝ) := by
  refine max_le (work_law load rounds C hc cap) ?_
  have h : S ≤ rounds := by simpa using Fintype.card_le_of_injective slot later.injective
  exact_mod_cast h

theorem round_throughput (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C)
    (t : ℝ) (ht : 0 < t) :
    (meanPower (roundWork load rounds) t).value ≤
      (C : ℝ) * (meanFlow (d := .mental) ⟨rounds⟩ t).value := by
  simp only [meanPower, meanFlow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (work_capacity load rounds C cap) ht.le

/-- Execute the same two checks together or separately, at one round per
second. The reference effort is the two simultaneous checks. -/
theorem comparison_schedules :
    (roundWork (fun _ => 2) 1).value = 2 ∧
    (roundWork (fun _ => 1) 2).value = 2 ∧
    (meanFlow (d := .mental) ⟨1⟩ 1).value = 1 ∧
    (meanFlow (d := .mental) ⟨2⟩ 2).value = 1 ∧
    (effortGain (d := .mental) ⟨2⟩ ⟨2⟩ (by norm_num)).value = 1 ∧
    (effortGain (d := .mental) ⟨2⟩ ⟨1⟩ (by norm_num)).value = 2 ∧
    (meanPower (roundWork (fun _ => 2) 1) 1).value = 2 ∧
    (meanPower (roundWork (fun _ => 1) 2) 2).value = 1 := by
  norm_num [meanFlow, meanPower, counted_work, effortGain, ratio, Finset.sum_range_succ]

/-- For one execution, count cycles as displacement. Mean cycles per
instruction includes stalls. The clock rate uses the same elapsed interval. -/
theorem cpu_time (cycles : Reading .mental .coordinate) (n t : ℝ)
    (hc : 0 < cycles.value) (hn : 0 < n) (ht : 0 < t) :
    t = cycles.value / (meanFlow cycles t).value ∧
    cycles.value / (meanFlow cycles t).value = n * (cycles.value / n) / (meanFlow cycles t).value := by
  constructor
  · simp only [meanFlow]
    field_simp
  · rw [mul_div_cancel₀ cycles.value hn.ne']

/-- Only the selected phase changes rate. Both phases run in sequence,
with the same travel in the selected phase and no added overhead. -/
theorem amdahl_time (a : Reading .mental .coordinate) (old new rest k : ℝ)
    (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k)
    (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    let f := old / (rest + old)
    rest + new = (1 - f) * (rest + old) + f * (rest + old) / k := by
  have rate : 0 < (meanFlow a old).value := div_pos ha ho
  have change := duration_change a a old new ha ha ho hn
  rw [faster, div_self ha.ne', one_mul] at change
  have phase : new = old / k := by
    field_simp at change
    field_simp
    linarith
  have total : 0 < rest + old := by positivity
  simp only [phase]
  field_simp
  ring

theorem amdahl (a : Reading .mental .coordinate) (old new rest k : ℝ)
    (ha : 0 < a.value) (ho : 0 < old) (hn : 0 < new) (hr : 0 ≤ rest) (hk : 0 < k)
    (faster : (meanFlow a new).value = k * (meanFlow a old).value) :
    let f := old / (rest + old)
    MentalAdvantage.advantage (rest + old) (rest + new) = 1 / (1 - f + f / k) := by
  have total : 0 < rest + old := by positivity
  have phase := amdahl_time a old new rest k ha ho hn hr hk faster
  dsimp only at phase ⊢
  unfold MentalAdvantage.advantage
  rw [phase, show (1 - old / (rest + old)) * (rest + old) +
      old / (rest + old) * (rest + old) / k =
      (1 - old / (rest + old) + old / (rest + old) / k) * (rest + old) by ring]
  simpa only [one_mul] using mul_div_mul_right (1 : ℝ)
    (1 - old / (rest + old) + old / (rest + old) / k) total.ne'

theorem traffic_ceiling (load : ℕ → ℕ) (rounds : ℕ) (t : ℝ) (ht : 0 < t)
    (bytes : Demand .bytes) (bandwidth : Supply .bytes) (hb : 0 < bytes.perOutput)
    (traffic : bytes.perOutput / t ≤ bandwidth.perSecond) :
    (roundWork load rounds).value / t =
      bytes.perOutput / t * ((roundWork load rounds).value / bytes.perOutput) ∧
    bytes.perOutput / t * ((roundWork load rounds).value / bytes.perOutput) ≤
      bandwidth.perSecond * ((roundWork load rounds).value / bytes.perOutput) := by
  have hw : 0 ≤ (roundWork load rounds).value := by rw [counted_work]; positivity
  exact ⟨by field_simp, mul_le_mul_of_nonneg_right traffic (div_nonneg hw hb.le)⟩

/-- Add a bandwidth limit to the work-rate limit. The two restrictions
hold over the same interval whether transfers overlap computation or not. -/
theorem roofline (load : ℕ → ℕ) (rounds C : ℕ) (cap : ∀ i < rounds, load i ≤ C)
    (t peak : ℝ) (ht : 0 < t)
    (compute : (C : ℝ) * (meanFlow (d := .mental) ⟨rounds⟩ t).value ≤ peak)
    (bytes : Demand .bytes) (bandwidth : Supply .bytes) (hb : 0 < bytes.perOutput)
    (traffic : bytes.perOutput / t ≤ bandwidth.perSecond) :
    (meanPower (roundWork load rounds) t).value ≤
      min peak (bandwidth.perSecond * ((roundWork load rounds).value / bytes.perOutput)) := by
  have h := traffic_ceiling load rounds t ht bytes bandwidth hb traffic
  exact le_min ((round_throughput load rounds C cap t ht).trans compute) (h.1.trans_le h.2)

/-- Brent's level-by-level simulation. The input is a valid schedule of
nonempty levels, each containing independent unit operations. Keep levels
in order. Within a level use quotient as batch and remainder as processor. -/
def batchCount (n C : ℕ) : ℕ := (n - 1) / C + 1

theorem batch_assignment (n C : ℕ) (hc : 0 < C) :
    ∃ assign : Fin n → Fin (batchCount n C) × Fin C, Function.Injective assign := by
  let assign : Fin n → Fin (batchCount n C) × Fin C := fun j =>
    (⟨j.val / C, Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : j.val ≤ n - 1))⟩,
     ⟨j.val % C, Nat.mod_lt _ hc⟩)
  refine ⟨assign, ?_⟩
  intro i j h
  have q : i.val / C = j.val / C := congrArg (fun p => p.1.val) h
  have r : i.val % C = j.val % C := congrArg (fun p => p.2.val) h
  apply Fin.ext
  exact (Nat.mod_add_div i.val C).symm.trans (by rw [q, r, Nat.mod_add_div])

/-- Concatenating the batches preserves every dependency between levels.
Within a level the assignment is injective, and different levels occupy
disjoint intervals in their original order. -/
def batchStart (load : ℕ → ℕ) (C i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, batchCount (load j) C

theorem ordered_batches (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C) :
    ∃ slot : (i : Fin S) → Fin (load i) → Fin (batchStart load C S) × Fin C,
      (∀ i, Function.Injective (slot i)) ∧
      ∀ i j, i < j → ∀ a b, (slot i a).1 < (slot j b).1 := by
  choose localSlot unique using fun i : Fin S => batch_assignment (load i) C hc
  have mono : Monotone (batchStart load C) := monotone_nat_of_le_succ fun i => by
    simp [batchStart, Finset.sum_range_succ]
  have before (i : Fin S) (a : Fin (load i)) :
      batchStart load C i + (localSlot i a).1.val < batchStart load C (i.val + 1) := by
    unfold batchStart
    rw [Finset.sum_range_succ]
    exact Nat.add_lt_add_left (localSlot i a).1.isLt _
  let slot : (i : Fin S) → Fin (load i) → Fin (batchStart load C S) × Fin C := fun i a =>
    (⟨batchStart load C i + (localSlot i a).1.val,
      lt_of_lt_of_le (before i a) (mono i.isLt)⟩, (localSlot i a).2)
  refine ⟨slot, ?_, ?_⟩
  · intro i a b h
    apply unique i
    apply Prod.ext
    · apply Fin.ext
      exact Nat.add_left_cancel (congrArg (fun p => p.1.val) h :
        batchStart load C i + (localSlot i a).1.val =
        batchStart load C i + (localSlot i b).1.val)
    · have eq := congrArg Prod.snd h
      exact eq
  · intro i j hij a b
    change batchStart load C i + (localSlot i a).1.val < batchStart load C j + (localSlot j b).1.val
    exact lt_of_lt_of_le (before i a) ((mono (show i.val + 1 ≤ j.val from hij)).trans
      (Nat.le_add_right _ (localSlot j b).1.val))

/-- Count all processor slots. In each original round, at most C-1
slots can be unused in its final batch. -/
theorem batch_slots (load : ℕ → ℕ) (S C : ℕ) (_hc : 0 < C)
    (active : ∀ i < S, 0 < load i) :
    (C : ℝ) * (batchStart load C S : ℝ) ≤
      (roundWork load S).value + ((C : ℝ) - 1) * S := by
  simp only [batchStart, Nat.cast_sum, Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.range S, ((load i : ℝ) + ((C : ℝ) - 1)) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hn := active i (Finset.mem_range.mp hi)
      have h : (((load i - 1) / C : ℕ) : ℝ) * C ≤ ((load i - 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (load i - 1) C
      rw [Nat.cast_sub (by omega : 1 ≤ load i), Nat.cast_one] at h
      simp only [batchCount, Nat.cast_add, Nat.cast_one]
      linarith
    _ = _ := by
      rw [counted_work, Finset.sum_add_distrib]
      simp [mul_comm, mul_sub]

theorem brent_batches (load : ℕ → ℕ) (S C : ℕ) (hc : 0 < C)
    (active : ∀ i < S, 0 < load i) :
    (batchStart load C S : ℝ) ≤ (S : ℝ) + ((roundWork load S).value - S) / C := by
  have cp : (0 : ℝ) < C := by exact_mod_cast hc
  rw [← sub_le_iff_le_add', le_div_iff₀ cp]
  linarith [batch_slots load S C hc active]

/-- Any positive unchanged duration bounds total speedup, regardless of
the new positive duration of the accelerated phase. -/
theorem unchanged_time_ceiling (old new rest : ℝ)
    (ho : 0 < old) (hn : 0 < new) (hr : 0 < rest) :
    MentalAdvantage.advantage (rest + old) (rest + new) <
      1 / (1 - old / (rest + old)) := by
  have total : 0 < rest + old := by positivity
  have fraction : 1 - old / (rest + old) = rest / (rest + old) := by
    field_simp
    ring
  rw [fraction, one_div, inv_div]
  exact div_lt_div_of_pos_left total hr (by linarith)

/-- Two independent comparisons followed by a verdict. The chain forces
two rounds. Brent allows at most 5/2, and batching attains two. -/
theorem verdict_schedule :
    let load : ℕ → ℕ := fun i => if i = 0 then 2 else 1
    (roundWork load 2).value = 3 ∧
    max ((roundWork load 2).value / 2) 2 = 2 ∧
    (2 : ℝ) + ((roundWork load 2).value - 2) / 2 = 5 / 2 ∧
    batchStart load 2 2 = 2 ∧
    (∀ rounds : ℕ, 2 ≤ rounds → (rounds : ℝ) ≤ 5 / 2 → rounds = 2) := by
  norm_num [counted_work, batchStart, batchCount, Finset.sum_range_succ]
  intro rounds lo hi
  have upper : (rounds : ℝ) < 3 := by linarith
  have : rounds < 3 := by exact_mod_cast upper
  omega

/-- Section 3 uses billions for instruction counts, cycles and rates,
and seconds for durations. Check the clock, partial speedup, asymptotic
ceiling and bandwidth examples in those units. -/
theorem performance_examples :
    (2 : ℝ) * 2 / 1 = 4 ∧
    (meanFlow (d := .mental) ⟨3⟩ 1).value =
      3 * (meanFlow (d := .mental) ⟨3⟩ 3).value ∧
    (1 : ℝ) + 3 / 3 = 2 ∧
    MentalAdvantage.advantage (1 + 3) (1 + 1) = 2 ∧
    (1 : ℝ) / (1 - 3 / (1 + 3)) = 4 ∧
    ∀ peak : ℝ, 6 ≤ peak → min peak (3 * 2) = 6 := by
  norm_num [meanFlow, MentalAdvantage.advantage, min_eq_right]

end Proof.GoverningLaws
