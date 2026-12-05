module

public import Proof.LinearElements
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section
namespace Proof.RelaxationSpectrum
open Real MeasureTheory Set

/-- Amplitude-weighted density on positive decay rates, not a count of modes. -/
noncomputable def density (α n_c lam : ℝ) : ℝ :=
  n_c ^ α / Gamma α * lam ^ (α - 1) * exp (-(n_c * lam))

noncomputable def residual (α n_c n : ℝ) : ℝ :=
  ∫ lam : ℝ in Ioi 0, density α n_c lam * exp (-(n * lam))

theorem gamma_mixture (α n_c n : ℝ) (hα : 0 < α) (hc : 0 < n_c) (hn : 0 ≤ n) :
    residual α n_c n = (1 + n / n_c) ^ (-α) := by
  have hs : 0 < n_c + n := add_pos_of_pos_of_nonneg hc hn
  have hg : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have combine (lam : ℝ) : density α n_c lam * exp (-(n * lam)) =
      (n_c ^ α / Gamma α) * (lam ^ (α - 1) * exp (-((n_c+n)*lam))) := by
    unfold density
    rw [show -((n_c+n)*lam) = -(n_c*lam) + -(n*lam) by ring, exp_add]
    ring
  unfold residual
  simp_rw [combine]
  rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hα hs,
    div_rpow zero_le_one hs.le, one_rpow]
  have algebra : n_c ^ α / Gamma α * (1 / (n_c+n)^α * Gamma α) =
      (n_c / (n_c+n)) ^ α := by
    rw [div_rpow hc.le hs.le]
    field_simp
  rw [algebra]
  rw [rpow_neg (by positivity : 0 ≤ 1 + n / n_c)]
  rw [← inv_rpow (by positivity : 0 ≤ 1 + n / n_c)]
  congr 1
  field_simp

theorem density_normalized (α n_c : ℝ) (hα : 0 < α) (hc : 0 < n_c) :
    ∫ lam : ℝ in Ioi 0, density α n_c lam = 1 := by
  simpa [residual] using gamma_mixture α n_c 0 hα hc (by norm_num)

end Proof.RelaxationSpectrum
