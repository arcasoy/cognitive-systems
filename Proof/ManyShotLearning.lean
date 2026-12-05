module

public import Proof.Correspondence
public import Proof.RelaxationSpectrum

@[expose] public section
namespace Proof.ManyShotLearning
open Real LinearElements RelaxationSpectrum

/-- v_a is arcs per unit time; δ is arcs per example. k_m/R is a rate per time. -/
noncomputable def ratePerExample (k_m R δ v_a : ℝ) : ℝ := δ * k_m / (v_a * R)

theorem response_by_examples (k_m R z₀ δ v_a n : ℝ) :
    response k_m R z₀ (δ * n / v_a) =
      z₀ * exp (-(ratePerExample k_m R δ v_a * n)) := by
  unfold response ratePerExample
  congr 2
  ring

/-- Observation rule: loss is a fixed floor plus weighted residual displacement.
It is an explicit model definition, not the work law or a measured identification. -/
noncomputable def loss (C K α n_c n : ℝ) : ℝ := K + C * residual α n_c n

theorem bounded_power_law (C K α n_c n : ℝ) (hα : 0 < α) (hc : 0 < n_c)
    (hn : 0 ≤ n) : loss C K α n_c n = C * (1 + n / n_c) ^ (-α) + K := by
  rw [loss, gamma_mixture α n_c n hα hc hn]
  ring

theorem initial_loss (C K α n_c : ℝ) (hα : 0 < α) (hc : 0 < n_c) :
    loss C K α n_c 0 = K + C := by
  rw [bounded_power_law C K α n_c 0 hα hc (by norm_num)]
  simp [add_comm]

/-- Increasing every relaxation time by s divides every rate by s. -/
theorem resistance_scaling (k_m R δ v_a s : ℝ) :
    ratePerExample k_m (s * R) δ v_a = ratePerExample k_m R δ v_a / s := by
  unfold ratePerExample
  ring

theorem scaled_curve (C K α n_c n s : ℝ) (hα : 0 < α) (hc : 0 < n_c)
    (hn : 0 ≤ n) (hs : 0 < s) :
    loss C K α (s*n_c) n = loss C K α n_c (n/s) := by
  rw [bounded_power_law C K α (s*n_c) n hα (mul_pos hs hc) hn,
    bounded_power_law C K α n_c (n/s) hα hc (div_nonneg hn hs.le)]
  congr 3
  ring

end Proof.ManyShotLearning
