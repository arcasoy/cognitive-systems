module
public import Proof.ElectricalChain
@[expose] public section
namespace Proof.Impedance

/-- RMS voltage, positive source and load resistances, ideal AC transformer.
Equivalent DC use requires a suitable converter, not a bare transformer. -/
noncomputable def delivered (V R S : ℝ) := V^2*S/(R+S)^2
noncomputable def viaRatio (V R L K : ℝ) := delivered V R (L/K^2)

theorem reflected_resistance (L K : ℝ) (hK : K ≠ 0) :
    (L/K)/(K:ℝ) = L/K^2 := by field_simp

theorem mismatch_gap (V R S : ℝ) (hR : 0 < R) (hS : 0 < S) :
    V^2/(4*R) - delivered V R S =
      V^2*(R-S)^2/(4*R*(R+S)^2) := by
  unfold delivered
  have hn : R+S ≠ 0 := by positivity
  field_simp
  ring

theorem matching_maximum (V R S : ℝ) (hR : 0 < R) (hS : 0 < S) :
    delivered V R S ≤ V^2/(4*R) := by
  have h := mismatch_gap V R S hR hS
  have hp : 0 ≤ V^2*(R-S)^2/(4*R*(R+S)^2) := by positivity
  linarith

theorem mismatch_strict (V R S : ℝ) (hV : 0 < V) (hR : 0 < R)
    (hS : 0 < S) (hm : R ≠ S) :
    delivered V R S < V^2/(4*R) := by
  have h := mismatch_gap V R S hR hS
  have hsq : 0 < (R-S)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hm)
  have hp : 0 < V^2*(R-S)^2/(4*R*(R+S)^2) := by positivity
  linarith

theorem matched_ratio (V R L K : ℝ) (hR : 0 < R) (hK : K ≠ 0)
    (hm : L = R*K^2) : viaRatio V R L K = V^2/(4*R) := by
  unfold viaRatio delivered
  rw [hm]
  have hc : R*K^2/K^2 = R := by field_simp
  rw [hc]
  field_simp
  ring

/-- Voltage-only scaling preserves the fractional mismatch penalty. -/
theorem voltage_scaling (V R S c : ℝ) :
    delivered (c*V) R S = c^2*delivered V R S := by
  unfold delivered
  ring

/-- Higher power via lower source resistance; an inherited ratio misses the new peak. -/
theorem resistance_upgrade_example :
    viaRatio 20 4 4 1 = 25 ∧ viaRatio 20 1 4 1 = 64 ∧
    viaRatio 20 1 4 2 = 100 ∧ (100:ℝ)/64 = 25/16 := by
  norm_num [viaRatio, delivered]

end Proof.Impedance
