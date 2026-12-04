module

public import Proof.Conversion
public import Proof.Crossover
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Proof.ElectricalChain

/-! Constant-voltage load L, charge Q, source voltage V, short-circuit current J.
The source has resistance V/J. An ideal lossless boost converter has ratio K.
Physical completion time is interpreted only for positive output current. -/

noncomputable def taskEnergy (load charge : ℝ) := load * charge
noncomputable def sourceCurrent (load voltage current ratio : ℝ) :=
  current * (1-load/(ratio*voltage))
noncomputable def loadCurrent (load voltage current ratio : ℝ) :=
  sourceCurrent load voltage current ratio / ratio
noncomputable def deliveredPower (load voltage current ratio : ℝ) :=
  load * loadCurrent load voltage current ratio
noncomputable def completionTime (load voltage current charge ratio : ℝ) :=
  charge / loadCurrent load voltage current ratio
noncomputable def optimalRatio (a : ℝ) := max 1 (2*a)


theorem energy_conserved (L Q K : ℝ) (hK : K ≠ 0) :
    (L/K)*(K*Q) = taskEnergy L Q := by
  unfold taskEnergy
  field_simp


theorem voltage_balance (L V J K : ℝ) (hF : V ≠ 0) (hv : J ≠ 0) :
    V*(1-sourceCurrent L V J K/J) = L/K := by
  unfold sourceCurrent
  field_simp
  ring


theorem positive_current_iff (L V J K : ℝ)
    (hF : 0 < V) (hv : 0 < J) (hK : 0 < K) :
    0 < loadCurrent L V J K ↔ L < K*V := by
  unfold loadCurrent sourceCurrent
  rw [div_pos_iff_of_pos_right hK, mul_pos_iff_of_pos_left hv,
      sub_pos, div_lt_one (mul_pos hK hF)]

theorem zero_current_at_threshold (V J K : ℝ) (hF : V ≠ 0) (hK : K ≠ 0) :
    loadCurrent (K*V) V J K = 0 := by
  simp [loadCurrent, sourceCurrent, hF, hK]

theorem power_conserved (L V J K : ℝ) :
    (L/K)*sourceCurrent L V J K = deliveredPower L V J K := by
  unfold deliveredPower loadCurrent
  ring

theorem delivered_power_formula (L V J K : ℝ) :
    deliveredPower L V J K = L*J/K*(1-L/(K*V)) := by
  unfold deliveredPower loadCurrent sourceCurrent
  ring


theorem delivered_power_positive (L V J K : ℝ)
    (hL : 0 < L) (hF : 0 < V) (hv : 0 < J) (hK : 0 < K)
    (hload : L < K*V) : 0 < deliveredPower L V J K := by
  unfold deliveredPower
  exact mul_pos hL ((positive_current_iff L V J K hF hv hK).mpr hload)

theorem energy_over_power (L V J Q K : ℝ) (hL : L ≠ 0) :
    completionTime L V J Q K = taskEnergy L Q / deliveredPower L V J K := by
  unfold completionTime taskEnergy deliveredPower
  simp [mul_div_mul_left, hL]


theorem completion_time_formula (L V J Q K : ℝ) :
    completionTime L V J Q K = Proof.Conversion.time Q J (L/V) K := by
  unfold completionTime loadCurrent sourceCurrent Proof.Conversion.time
  by_cases hK : K = 0
  · simp [hK]
  field_simp


theorem conversion_restores_feasibility (L V J K : ℝ)
    (hF : 0 < V) (hv : 0 < J) (hK : 0 < K)
    (hweak : V ≤ L) (hgeared : L < K*V) :
    ¬ 0 < loadCurrent L V J 1 ∧ 0 < loadCurrent L V J K := by
  constructor
  · rw [positive_current_iff L V J 1 hF hv (by norm_num)]
    simpa using (not_lt.mpr hweak)
  · exact (positive_current_iff L V J K hF hv hK).mpr hgeared

theorem optimal_ratio_feasible (a : ℝ) (ha : 0 < a) :
    1 ≤ optimalRatio a ∧ a < optimalRatio a := by
  unfold optimalRatio
  constructor
  · exact le_max_left _ _
  · have h := le_max_right (1:ℝ) (2*a)
    linarith

theorem constrained_optimum (Q J a K : ℝ)
    (hd : 0 < Q) (hv : 0 < J) (ha : 0 < a)
    (hK : 1 ≤ K) (hfeas : a < K) :
    Proof.Conversion.time Q J a (optimalRatio a) ≤ Proof.Conversion.time Q J a K := by
  unfold optimalRatio
  by_cases h : 2*a ≤ 1
  · rw [max_eq_left h]
    exact Proof.Conversion.unity_ratio_optimal Q J a K hd hv ha h hK
  · rw [max_eq_right (le_of_lt (lt_of_not_ge h))]
    exact Proof.Conversion.minimum_at_double_load Q J a K hd hv ha hfeas


theorem physical_optimum (L V J Q K : ℝ)
    (hL : 0 < L) (hF : 0 < V) (hv : 0 < J) (hd : 0 < Q)
    (hK : 1 ≤ K) (hfeas : L/V < K) :
    completionTime L V J Q (max 1 (2*L/V)) ≤ completionTime L V J Q K := by
  rw [completion_time_formula, completion_time_formula]
  have h := constrained_optimum Q J (L/V) K hd hv (div_pos hL hF) hK hfeas
  simpa [optimalRatio, mul_div_assoc] using h

theorem inherited_conversion_slower (L V J Q K : ℝ)
    (hL : 0 < L) (hF : 0 < V) (hv : 0 < J) (hd : 0 < Q)
    (hstrong : 2*(L/V) ≤ 1) (hK : 1 < K) :
    completionTime L V J Q 1 < completionTime L V J Q K := by
  rw [completion_time_formula, completion_time_formula]
  exact Proof.Conversion.time_increases_above_optimum Q J (L/V) 1 K
    hd hv (div_pos hL hF) hstrong hK


theorem light_load_error (Q J a K : ℝ) (ha : a < K) :
    Proof.Conversion.time Q J a K - K*Q/J = (K*Q/J)*(a/(K-a)) := by
  unfold Proof.Conversion.time
  have hn : K-a ≠ 0 := ne_of_gt (sub_pos.mpr ha)
  field_simp
  ring


theorem light_load_error_bound (Q J a K ε : ℝ)
    (hd : 0 < Q) (hv : 0 < J) (ha : 0 < a) (hK : 0 < K)
    (hε : ε < 1) (hsmall : a ≤ ε*K) :
    0 ≤ Proof.Conversion.time Q J a K - K*Q/J ∧
    Proof.Conversion.time Q J a K - K*Q/J ≤ (K*Q/J)*(ε/(1-ε)) := by
  have hfeas : a < K := by nlinarith
  rw [light_load_error Q J a K hfeas]
  have hratio : a/(K-a) ≤ ε/(1-ε) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  constructor
  · positivity
  · exact mul_le_mul_of_nonneg_left hratio (by positivity)


theorem current_scaling (Q J a K s : ℝ) :
    Proof.Conversion.time Q (s*J) a K = Proof.Conversion.time Q J a K / s := by
  unfold Proof.Conversion.time
  field_simp

theorem optimal_ratio_monotone (a b : ℝ) (hab : a ≤ b) :
    optimalRatio a ≤ optimalRatio b := by
  exact max_le_max (le_refl 1) (by linarith)


theorem energy_latency_crossover (E saving P h : ℝ) (hP : 0 < P) (hh : 0 < h) :
    E/P < (E-saving)/P+h ↔ saving/h < P := by
  have h := Proof.Crossover.fixed_overhead_crossover E (E-saving) P h hP hh
  simpa only [sub_sub_cancel] using h



theorem higher_voltage_reduces_optimal_ratio (L F1 F2 : ℝ)
    (hL : 0 < L) (hF : 0 < F1) (hmore : F1 ≤ F2) :
    optimalRatio (L/F2) ≤ optimalRatio (L/F1) := by
  apply optimal_ratio_monotone
  apply (div_le_div_iff₀ (by linarith : 0 < F2) hF).mpr
  nlinarith


theorem peak_power_current_scaling (V J s : ℝ) :
    V*(s*J)/4 = s*(V*J/4) := by ring


/-- Illustrative electrical circuit, not neuroscience measurements. -/
theorem capacity_mismatch_example :
    (5:ℝ)*4/4 = 5 ∧ (20:ℝ)*4/4 = 20 ∧
    optimalRatio (10/5) = 4 ∧ optimalRatio (10/20) = 1 ∧
    completionTime 10 5 4 1 4 = 2 ∧
    completionTime 10 20 4 1 4 = 8/7 ∧
    completionTime 10 20 4 1 1 = 1/2 ∧
    deliveredPower 10 20 4 4 = 35/4 ∧
    deliveredPower 10 20 4 1 = 20 := by
  norm_num [optimalRatio, completionTime, loadCurrent, sourceCurrent, deliveredPower]

theorem inherited_time_penalty_example :
    completionTime 10 20 4 1 4 / completionTime 10 20 4 1 1 = 16/7 := by
  norm_num [completionTime, loadCurrent, sourceCurrent]

end Proof.ElectricalChain

