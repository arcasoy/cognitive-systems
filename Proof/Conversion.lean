module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section




namespace Proof.Conversion

noncomputable def time (Q J a k : ℝ) : ℝ := (Q / J) * (k ^ 2 / (k - a))
noncomputable def normalizedPower (a k : ℝ) : ℝ := (a / k) * (1 - a / k)

theorem power_bound (a k : ℝ) : normalizedPower a k ≤ 1 / 4 := by
  unfold normalizedPower
  nlinarith [sq_nonneg (a / k - 1 / 2)]

theorem peak_power (a : ℝ) (ha : 0 < a) :
    normalizedPower a (2 * a) = 1 / 4 := by
  unfold normalizedPower
  field_simp
  nlinarith

/-- For a fixed load the source peak must be reachable at an allowed ratio. -/
theorem boost_peak_attainable (a : ℝ) (ha : 0 < a) :
    (∃ k : ℝ, 1 ≤ k ∧ a < k ∧ normalizedPower a k = 1 / 4) ↔ 1 ≤ 2 * a := by
  constructor
  · rintro ⟨k, hk, _, h⟩
    unfold normalizedPower at h
    have half : a / k = 1 / 2 := by nlinarith [sq_nonneg (a / k - 1 / 2)]
    have he := (div_eq_iff (by linarith : k ≠ 0)).mp half
    linarith
  · exact fun h => ⟨2 * a, h, by linarith, peak_power a ha⟩

/-- Below the boost range, unity is feasible and maximizes delivered power. -/
theorem unity_power_ceiling (a k : ℝ) (ha : 0 < a) (low : 2 * a < 1) (hk : 1 ≤ k) :
    a < 1 ∧ normalizedPower a k ≤ normalizedPower a 1 := by
  have h : a / k ≤ a := (div_le_iff₀ (by linarith : 0 < k)).mpr
    (le_mul_of_one_le_right ha.le hk)
  unfold normalizedPower
  rw [div_one]
  have gap : 0 ≤ 1 - a - a / k := by linarith
  exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr h) gap]⟩

theorem time_gap (Q J a k : ℝ) (ha : 0 < a) (hk : a < k) :
    time Q J a k - time Q J a (2*a) =
      (Q/J) * ((k-2*a)^2 / (k-a)) := by
  unfold time
  have hka : k-a ≠ 0 := ne_of_gt (sub_pos.mpr hk)
  have haa : 2*a-a ≠ 0 := by linarith
  field_simp
  ring

theorem minimum_at_double_load (Q J a k : ℝ)
    (hd : 0 < Q) (hv : 0 < J) (ha : 0 < a) (hk : a < k) :
    time Q J a (2*a) ≤ time Q J a k := by
  have h := time_gap Q J a k ha hk
  have hnon : 0 ≤ (Q/J) * ((k-2*a)^2 / (k-a)) := by positivity
  linarith

theorem time_difference (Q J a k1 k2 : ℝ)
    (h1 : a < k1) (h2 : a < k2) :
    time Q J a k2 - time Q J a k1 =
    (Q/J) * ((k2-k1) * (k1*k2-a*(k1+k2)) / ((k2-a)*(k1-a))) := by
  unfold time
  have hn1 : k1-a ≠ 0 := ne_of_gt (sub_pos.mpr h1)
  have hn2 : k2-a ≠ 0 := ne_of_gt (sub_pos.mpr h2)
  field_simp
  ring

theorem time_increases_above_optimum (Q J a k1 k2 : ℝ)
    (hd : 0 < Q) (hv : 0 < J) (ha : 0 < a)
    (hopt : 2*a ≤ k1) (hinc : k1 < k2) :
    time Q J a k1 < time Q J a k2 := by
  have h1 : a < k1 := by linarith
  have h2 : a < k2 := by linarith
  have hk1 : 0 < k1 := by linarith
  have hp : 0 < (k1-a)*(k2-k1) := mul_pos (by linarith) (by linarith)
  have hq : 0 ≤ k1*(k1-2*a) := mul_nonneg (le_of_lt hk1) (by linarith)
  have hnum : 0 < k1*k2-a*(k1+k2) := by nlinarith
  have hdiff := time_difference Q J a k1 k2 h1 h2
  have hpos : 0 < (Q/J) * ((k2-k1) * (k1*k2-a*(k1+k2)) /
      ((k2-a)*(k1-a))) := by positivity
  linarith

theorem unity_ratio_optimal (Q J a k : ℝ)
    (hd : 0 < Q) (hv : 0 < J) (ha : 0 < a)
    (hstrong : 2*a ≤ 1) (hk : 1 ≤ k) :
    time Q J a 1 ≤ time Q J a k := by
  rcases eq_or_lt_of_le hk with heq | hlt
  · rw [← heq]
  · exact le_of_lt (time_increases_above_optimum Q J a 1 k hd hv ha hstrong hlt)

end Proof.Conversion
