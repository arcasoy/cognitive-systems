module
public import Proof.ElectricalChain
public import Mathlib.Tactic.NormNum
@[expose] public section
namespace Proof.LearningBridge

/-- Resistance along a uniform conductor. An application to a spine neck
assumes that this geometry and a common resistivity are appropriate. -/
noncomputable def localResistance (rho length area : ℝ) : ℝ := rho * length / area

/-- A local consequence of geometry only. No task effort or energy is inferred. -/
theorem shorter_wider (rho l0 l1 a0 a1 : ℝ)
    (hr : 0 < rho) (hl : 0 < l1) (ha : 0 < a0) (shorter : l1 < l0) (wider : a0 < a1) :
    localResistance rho l1 a1 < localResistance rho l0 a0 := by
  unfold localResistance
  rw [div_lt_div_iff₀ (ha.trans wider) ha]
  have h := mul_pos hr hl
  exact (mul_lt_mul_of_pos_left wider h).trans
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left shorter hr) (ha.trans wider))

/-- Normalizing by a common budget does not identify a transmission ratio. -/
theorem power_share_ratio (P0 P1 budget : ℝ)
    (hb : budget ≠ 0) (hP : P1 ≠ 0) :
    (P0 / budget) / (P1 / budget) = P0 / P1 := by field_simp

/-- Energy, power, and time advantages are different dimensionless quantities. -/
theorem advantage_decomposition (P0 P1 t0 t1 : ℝ) :
    (P0*t0)/(P1*t1) = (P0/P1)*(t0/t1) := by ring

theorem lower_task_power_iff (E0 E1 t0 t1 : ℝ)
    (hE : 0 < E0) (h0 : 0 < t0) (h1 : 0 < t1) :
    E1/t1 < E0/t0 ↔ E1/E0 < t1/t0 := by
  rw [div_lt_div_iff₀ h1 h0, div_lt_div_iff₀ hE h0]
  ring_nf

/-- Illustrative numbers only, not measured brain data or a physiological cap. -/
theorem hypothetical_learning_example :
    (10:ℝ)/20 = 1/2 ∧ (4:ℝ)/20 = 1/5 ∧
    (10:ℝ)/4 = 5/2 ∧ (10:ℝ)/2 = 5 ∧
    (2:ℝ)/(1/2) = 4 := by norm_num

/-- A countermodel to inevitable high-power harm: energy savings alone persist. -/
theorem energy_saving_alone_persists (E0 E1 P : ℝ)
    (hsaving : E1 < E0) (hP : 0 < P) : E1/P < E0/P := by
  exact div_lt_div_of_pos_right hsaving hP

/-- Stipulated resistive source, ideal voltage-boost converter and fixed charge.
This is not a definition of a cognitive task or a model fitted to neural data. -/
noncomputable def electricalTime (loadVoltage sourceVoltage shortCurrent charge K : ℝ) :=
  charge / ((shortCurrent*(1-loadVoltage/(K*sourceVoltage)))/K)

theorem source_balance (L V J K : ℝ) (hV : V ≠ 0) (hJ : J ≠ 0) :
    V*(1-(J*(1-L/(K*V)))/J) = L/K := by
  exact Proof.ElectricalChain.voltage_balance L V J K hV hJ

theorem electrical_time_formula (L V J Q K : ℝ) :
    electricalTime L V J Q K = Proof.Conversion.time Q J (L/V) K := by
  exact Proof.ElectricalChain.completion_time_formula L V J Q K

theorem electrical_optimum (L V J Q K : ℝ)
    (hL : 0 < L) (hV : 0 < V) (hJ : 0 < J) (hQ : 0 < Q)
    (hK : 1 ≤ K) (hfeas : L/V < K) :
    electricalTime L V J Q (max 1 (2*L/V)) ≤ electricalTime L V J Q K := by
  exact Proof.ElectricalChain.physical_optimum L V J Q K hL hV hJ hQ hK hfeas

theorem electrical_inherited_slowdown (L V J Q K : ℝ)
    (hL : 0 < L) (hV : 0 < V) (hJ : 0 < J) (hQ : 0 < Q)
    (hstrong : 2*(L/V) ≤ 1) (hK : 1 < K) :
    electricalTime L V J Q 1 < electricalTime L V J Q K := by
  exact Proof.ElectricalChain.inherited_conversion_slower L V J Q K hL hV hJ hQ hstrong hK

end Proof.LearningBridge
