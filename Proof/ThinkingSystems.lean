module
public import Proof.Conversion
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Proof.ThinkingSystems

/-- Effort/flow analogy only: ideal reciprocal scaling preserves port power. -/
theorem reciprocal_port_power (effort flow K : ℝ) (hK : K ≠ 0) :
    (K*effort)*(flow/K) = effort*flow := by field_simp

/-- Ideal voltage source with series resistance; not a general neural law. -/
theorem electrical_source_shape (V R I : ℝ) (hV : V ≠ 0) :
    I*(V-R*I) = V*I*(1-I/(V/R)) := by
  by_cases hR : R = 0
  · simp [hR, mul_comm]
  field_simp

theorem electrical_power_bound (V R I : ℝ) (hR : 0 < R) :
    I*(V-R*I) ≤ V^2/(4*R) := by
  apply (le_div_iff₀ (by positivity : 0 < 4*R)).mpr
  nlinarith [sq_nonneg (2*R*I-V)]

theorem electrical_power_peak (V R : ℝ) (hR : R ≠ 0) :
    (V/(2*R))*(V-R*(V/(2*R))) = V^2/(4*R) := by
  field_simp
  ring

/-- Fixed alpha, capacitance and voltage; excludes leakage and other costs. -/
theorem cmos_energy_per_cycle (α C V f : ℝ) (hf : f ≠ 0) :
    (α*C*V^2*f)/f = α*C*V^2 := by field_simp

/-- Steady incremental resource accounting, not a claim about observed brain power. -/
theorem task_energy_from_power (power rate energy : ℝ)
    (hr : rate ≠ 0) (haccount : power = rate*energy) :
    energy = power/rate := by rw [haccount]; field_simp

/-- The cognitive/electrical mapping is an explicit premise, not established data. -/
theorem conditional_thinking_system_slowdown
    (T : ℝ → ℝ) (d v a K : ℝ)
    (hd : 0 < d) (hv : 0 < v) (ha : 0 < a)
    (hstrong : 2*a ≤ 1) (hK : 1 < K)
    (hmap : ∀ k, 1 ≤ k → T k = Proof.Conversion.time d v a k) :
    T 1 < T K := by
  rw [hmap 1 (le_refl 1), hmap K (le_of_lt hK)]
  exact Proof.Conversion.time_increases_above_optimum d v a 1 K hd hv ha hstrong hK

end Proof.ThinkingSystems
