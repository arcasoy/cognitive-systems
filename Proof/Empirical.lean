module

public import Proof.PublishedData
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace Proof.Empirical
open Proof.PublishedData

/-- Participant-weighted daily expenditure in watts. Use 4184 joules
per thermochemical kilocalorie and 86400 seconds per day. -/
def hadzaMeanWatts : ℚ :=
  ((hadzaWomen * hadzaWomenKcalDay + hadzaMen * hadzaMenKcalDay) /
    (hadzaWomen + hadzaMen)) * 4184 / 86400

/-- Rounding checks for a comparison across studies. The ratio is not a
measurement of brain metabolism in the Hadza participants. -/
theorem brain_body_scale :
    hadzaWomen + hadzaMen = 30 ∧
    106.5 < hadzaMeanWatts ∧ hadzaMeanWatts < 107.5 ∧
    15.5 < 100 * brainGlucoseWatts / hadzaMeanWatts ∧
    100 * brainGlucoseWatts / hadzaMeanWatts < 16.5 := by
  norm_num [hadzaMeanWatts, hadzaWomen, hadzaMen, hadzaWomenKcalDay,
    hadzaMenKcalDay, brainGlucoseWatts]

/-- Descriptive difference in reported means, in milliseconds. -/
theorem training_delta : trainingBefore - trainingAfter = 50 := by
  norm_num [trainingBefore, trainingAfter]

theorem training_fraction :
    (trainingBefore-trainingAfter)/trainingBefore = 50/61 := by
  norm_num [trainingBefore, trainingAfter]

/-- Bounds for percent reduction of the reported dual-task cost, not task energy. -/
theorem training_percent_bounds :
    (8196/100 : ℚ) < 100*(trainingBefore-trainingAfter)/trainingBefore ∧
    100*(trainingBefore-trainingAfter)/trainingBefore < (8197/100 : ℚ) := by
  norm_num [trainingBefore, trainingAfter]

theorem scanning_delta : scanningBefore - scanningAfter = 26 := by
  norm_num [scanningBefore, scanningAfter]

theorem scanning_fraction :
    (scanningBefore-scanningAfter)/scanningBefore = 26/53 := by
  norm_num [scanningBefore, scanningAfter]

/-- Ordering of printed approximate summaries, not an uncertainty analysis. -/
theorem koski_reported_order :
    0 < koskiAll ∧ koskiAll < koskiSuccessful ∧ koskiSuccessful < 1 := by
  norm_num [koskiAll, koskiSuccessful]

theorem koski_reported_gap : koskiSuccessful - koskiAll = 3/20 := by
  norm_num [koskiAll, koskiSuccessful]

/-- If external bounds on each mean's error total less than the observed gap,
    the ordering survives. No error bound is claimed for the study here. -/
theorem reduction_robust_to_bounded_error
    (before after estimateBefore estimateAfter error : ℝ)
    (hb : estimateBefore-error ≤ before)
    (ha : after ≤ estimateAfter+error)
    (hgap : 2*error < estimateBefore-estimateAfter) :
    after < before := by
  linarith

/-- Conditional proxy arithmetic inspired by Haier's directional results.
This does not identify game performance with throughput or metabolism with joules. -/
theorem proxy_ratio_bound (metabolicRatio performanceRatio : ℝ)
    (hm : metabolicRatio < 1) (hp : 7 < performanceRatio) :
    metabolicRatio/performanceRatio < 1/7 := by
  apply (div_lt_iff₀ (by linarith : 0 < performanceRatio)).mpr
  linarith

/-- Frequency-weighted seconds per call added by the proposed workstation. -/
theorem workstation_times :
    callPrediction = 63/100 ∧ callObserved = 65/100 ∧
    callObserved - callPrediction = 2/100 := by
  norm_num [callPrediction, callObserved]

/-- Contact monitoring minus word monitoring, in seconds per error-free run.
These are contrasts of experienced group means on the two feet. -/
theorem attention_reversal :
    leftContact - leftWords = -(120/100) ∧ rightContact - rightWords = 183/100 ∧
    leftContact < leftWords ∧ rightWords < rightContact := by
  norm_num [leftContact, leftWords, rightContact, rightWords]

end Proof.Empirical
