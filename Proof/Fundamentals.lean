module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/- Shared effort--flow mathematics. Mechanical force/velocity and electrical
voltage/current instantiate the same typed definitions. No task, empirical data,
or application module is imported here. Keep the original namespace so existing
published theorem references and variable meanings remain stable. -/
@[expose] public section
namespace Proof.GoverningLaws

inductive Domain where
  | linear | rotary | electrical | hydraulic | cognitive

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
  let q := fun t => (coordinate t).value
  let primitive := fun x => ∫ a in q start..x, (load a).value
  have along (t : ℝ) : HasDerivAt (primitive ∘ q)
      ((portPower (load (coordinate t).value) (flow coordinate t)).value) t := by
    have h : HasDerivAt primitive (load (q t)).value (q t) :=
      intervalIntegral.integral_hasDerivAt_right (hl.intervalIntegrable _ _)
      hl.aestronglyMeasurable.stronglyMeasurableAtFilter hl.continuousAt
    exact h.comp t (hq t).hasDerivAt
  have result := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => along t) hi
  simpa [pathWork, primitive, q, Function.comp_def] using result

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
needed to break even. This applies to the motor and the cognitive example. -/
theorem slowdown_at_equal_work (f g : Reading d .effort) (a b : Reading d .coordinate)
    (s t : ℝ) (hg : 0 < g.value) (ha : 0 < a.value) (hb : 0 < b.value)
    (_hs : 0 < s) (ht : 0 < t) (same : constantWork f a = constantWork g b) :
    s < t ↔ (meanFlow b t).value / (meanFlow a s).value < (effortGain f g hg).value := by
  rw [effort_ratio_of_equal_work f g a b hg ha same]
  change s < t ↔ (b.value / t) / (a.value / s) < b.value / a.value
  field_simp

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
Whether such a conversion holds for a cognitive system is an empirical premise. -/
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


end Proof.GoverningLaws
