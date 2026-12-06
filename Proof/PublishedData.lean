module

public import Mathlib.Data.Rat.Defs

@[expose] public section
namespace Proof.PublishedData

-- GENERATED from papers/cognitive-systems/evidence/published-values.json. Do not edit.
-- Exact representations of reported rounded summaries, not true parameters.
def trainingBefore : ℚ := (61 / 1 : ℚ)
def trainingAfter : ℚ := (11 / 1 : ℚ)
def scanningBefore : ℚ := (53 / 1 : ℚ)
def scanningAfter : ℚ := (27 / 1 : ℚ)
def koskiAll : ℚ := (3 / 4 : ℚ)
def koskiSuccessful : ℚ := (9 / 10 : ℚ)
def vitAccuracy : ℚ := (1771 / 20 : ℚ)
def bitAccuracy : ℚ := (4377 / 50 : ℚ)
def vitCoreDays : ℚ := (2500 / 1 : ℚ)
def bitCoreDays : ℚ := (9900 / 1 : ℚ)
def adaptiveGenerations : ℚ := (16 / 1 : ℚ)
def baselineGenerations : ℚ := (64 / 1 : ℚ)
def callPrediction : ℚ := (63 / 100 : ℚ)
def callObserved : ℚ := (13 / 20 : ℚ)
def leftContact : ℚ := (701 / 100 : ℚ)
def leftWords : ℚ := (821 / 100 : ℚ)
def rightContact : ℚ := (419 / 50 : ℚ)
def rightWords : ℚ := (131 / 20 : ℚ)
def hadzaWomen : ℚ := (17 / 1 : ℚ)
def hadzaMen : ℚ := (13 / 1 : ℚ)
def hadzaWomenKcalDay : ℚ := (1877 / 1 : ℚ)
def hadzaMenKcalDay : ℚ := (2649 / 1 : ℚ)
def brainGlucoseWatts : ℚ := (17 / 1 : ℚ)
def mazeBeforeBound : ℚ := (60 / 1 : ℚ)
def mazeAfterBound : ℚ := (20 / 1 : ℚ)
def reachBeforePercent : ℚ := (20 / 1 : ℚ)
def reachAfterPercent : ℚ := (50 / 1 : ℚ)
def glucoseSuccessR2 : ℚ := (274 / 625 : ℚ)
structure ChatRun where
  watts : ℚ
  tokensPerSecond : ℚ
  joulesPerToken : ℚ
  medianGapMs : ℚ

def chat8 : ChatRun := ⟨(3451 / 1 : ℚ), (1329 / 5 : ℚ), (1299 / 100 : ℚ), (146 / 5 : ℚ)⟩
def chat16 : ChatRun := ⟨(3393 / 1 : ℚ), (959 / 2 : ℚ), (177 / 25 : ℚ), (158 / 5 : ℚ)⟩


structure FreehandRow where
  standardPercent : ℚ
  freehandPercent : ℚ
  standardMinutes : ℚ
  freehandMinutes : ℚ
  printedGap : ℚ
  printedStandardTime : ℚ
  printedFreehandTime : ℚ
  printedGain : ℚ
  printedTimeChange : ℚ

def freehandSol : FreehandRow :=
  ⟨(349 / 10 : ℚ), (146 / 5 : ℚ), (193 / 10 : ℚ), (163 / 10 : ℚ), (-57 / 10 : ℚ), (553 / 10 : ℚ), (279 / 5 : ℚ), (101 / 100 : ℚ), (-9 / 10 : ℚ)⟩

def freehandAstra : FreehandRow :=
  ⟨(273 / 5 : ℚ), (571 / 10 : ℚ), (19 / 1 : ℚ), (187 / 10 : ℚ), (5 / 2 : ℚ), (174 / 5 : ℚ), (327 / 10 : ℚ), (47 / 50 : ℚ), (63 / 10 : ℚ)⟩

def freehandSonnet : FreehandRow :=
  ⟨(208 / 5 : ℚ), (349 / 10 : ℚ), (137 / 5 : ℚ), (131 / 5 : ℚ), (-67 / 10 : ℚ), (659 / 10 : ℚ), (751 / 10 : ℚ), (57 / 50 : ℚ), (-123 / 10 : ℚ)⟩

def freehandOpus : FreehandRow :=
  ⟨(549 / 10 : ℚ), (619 / 10 : ℚ), (218 / 5 : ℚ), (393 / 10 : ℚ), (7 / 1 : ℚ), (397 / 5 : ℚ), (127 / 2 : ℚ), (4 / 5 : ℚ), (251 / 10 : ℚ)⟩

end Proof.PublishedData
