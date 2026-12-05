module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.BoardAndQueens
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Greedy Algorithm Process, Probability Measure, and Filtration

Parameters, trajectories, board states, probability mass function `rgaPMF`, probability measure
`rgaMeasure`, natural filtration `rgaFiltration`, and exact one-step conditional expectation formula
for the random greedy toroidal $n$-queens algorithm of Luria and Simkin (`arXiv:2105.11431v2`,
Sections 2 and 3). Stopping times, shifted processes, and supermartingale drift proofs live in
`RGAStoppedProcess.lean` and `RGASupermartingale.lean`.

## Source correspondence

* `torus.tex`:
  - Section ``: $\alpha = 10^{-4}$, $T = \lfloor (1 - n^{-\alpha}) n
    \rfloor$, and Algorithm ``.
  - Section ``: trajectory functions $p(t), s(t), \varepsilon(t)$, probability
    law, and natural filtration $\{\mathcal{F}_t\}_{t \ge 0}$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators

/-! ### RGA Parameters and Deterministic Trajectory Functions -/

/-- The exponent $\alpha = 10^{-4}$ governing the horizon of Algorithm 1. -/
noncomputable def rgaAlpha : ℝ := 1 / 10000

/-- Definitional unfolding of `rgaAlpha`. -/
theorem rgaAlpha_def : rgaAlpha = 1 / 10000 := by rw [rgaAlpha]

/-- The time horizon $T = \lfloor (1 - n^{-\alpha}) n \rfloor$ of Algorithm 1. -/
noncomputable def rgaHorizon (n : ℕ) : ℕ := Nat.floor ((1 - (n : ℝ) ^ (-rgaAlpha)) * n)

/-- Definitional unfolding of `rgaHorizon`. -/
theorem rgaHorizon_def (n : ℕ) :
    rgaHorizon n = Nat.floor ((1 - (n : ℝ) ^ (-rgaAlpha)) * n) := by rw [rgaHorizon]

/-- The fraction of unoccupied lines $p(t) = 1 - t / n$. -/
noncomputable def rgaProbFrac (n t : ℕ) : ℝ := 1 - (t : ℝ) / n

/-- Definitional unfolding of `rgaProbFrac`. -/
theorem rgaProbFrac_def (n t : ℕ) : rgaProbFrac n t = 1 - (t : ℝ) / n := by rw [rgaProbFrac]

@[simp] theorem rgaProbFrac_zero (n : ℕ) : rgaProbFrac n 0 = 1 := by simp [rgaProbFrac]

/-- The expected number of available positions on an unoccupied line, $s(t) = n p(t)^3$. -/
noncomputable def expectedLineAvail (n t : ℕ) : ℝ := (n : ℝ) * (rgaProbFrac n t) ^ 3

/-- Definitional unfolding of `expectedLineAvail`. -/
theorem expectedLineAvail_def (n t : ℕ) :
    expectedLineAvail n t = (n : ℝ) * (rgaProbFrac n t) ^ 3 := by rw [expectedLineAvail]

@[simp] theorem expectedLineAvail_zero (n : ℕ) : expectedLineAvail n 0 = n := by
  simp [expectedLineAvail]

/-- The error function $\varepsilon(t) = n^{0.51} p(t)^{-50}$ from `torus.tex:240`. -/
noncomputable def rgaEps (n t : ℕ) : ℝ :=
  (n : ℝ) ^ ((51 : ℝ) / 100) * ((rgaProbFrac n t) ^ 50)⁻¹

/-- Definitional unfolding of `rgaEps`. -/
theorem rgaEps_def (n t : ℕ) :
    rgaEps n t = (n : ℝ) ^ ((51 : ℝ) / 100) * ((rgaProbFrac n t) ^ 50)⁻¹ := by
  rw [rgaEps]

@[simp] theorem rgaEps_zero (n : ℕ) : rgaEps n 0 = (n : ℝ) ^ ((51 : ℝ) / 100) := by
  simp [rgaEps]

/-- The horizon $T$ never exceeds $n$. -/
theorem rgaHorizon_le (n : ℕ) : rgaHorizon n ≤ n := by
  rw [rgaHorizon_def]; apply Nat.floor_le_of_le
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (-rgaAlpha) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith

/-- Remaining steps after the horizon satisfy $n - T \le n^{1 - \alpha} + 1$ for $n \ge 1$. -/
theorem sub_rgaHorizon_le {n : ℕ} (hn : 1 ≤ n) :
    ((n - rgaHorizon n : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - rgaAlpha) + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Nat.cast_sub (rgaHorizon_le n), rgaHorizon_def]
  have hlt := Nat.lt_floor_add_one ((1 - (n : ℝ) ^ (-rgaAlpha)) * n)
  have hpow : (n : ℝ) ^ (-rgaAlpha) * n = (n : ℝ) ^ (1 - rgaAlpha) := by
    conv_lhs => rhs; rw [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  linarith

/-- For $t \le T$ and $n \ge 1$, $p(t) \ge n^{-\alpha}$. -/
theorem rgaProbFrac_ge_of_le_horizon {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ rgaHorizon n) :
    (n : ℝ) ^ (-rgaAlpha) ≤ rgaProbFrac n t := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 : (n : ℝ) ^ (-rgaAlpha) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (by rw [rgaAlpha_def]; norm_num : -rgaAlpha ≤ 0)
  have ht_real : (t : ℝ) ≤ (1 - (n : ℝ) ^ (-rgaAlpha)) * n :=
    le_trans (by exact_mod_cast ht) (Nat.floor_le (by nlinarith))
  rw [rgaProbFrac_def]; linarith [(div_le_iff₀ hn_pos).mpr ht_real]

/-- For $t \le T$ and $n \ge 1$, $0 < p(t)$. -/
theorem rgaProbFrac_pos_of_le_horizon {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ rgaHorizon n) :
    0 < rgaProbFrac n t :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _)
    (rgaProbFrac_ge_of_le_horizon hn ht)

/-- For all $t$, $p(t) \le 1$. -/
theorem rgaProbFrac_le_one (n t : ℕ) : rgaProbFrac n t ≤ 1 := by
  rw [rgaProbFrac_def]
  linarith [div_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- For $t \le T$ and $n \ge 1$, $0 < \varepsilon(t)$. -/
theorem rgaEps_pos_of_le_horizon {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ rgaHorizon n) :
    0 < rgaEps n t := by
  rw [rgaEps_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hp_pos := rgaProbFrac_pos_of_le_horizon hn ht; positivity

/-! ### RGA Trajectories, Board States, and PMF -/

/-- Trajectory of length $T$ of Algorithm 1 (`some q` or `none` abort/stutter). -/
abbrev RGATraj (n T : ℕ) := Fin T → Option (Board n)

/-- Every subset of the finite trajectory space `RGATraj n T` is measurable. -/
theorem discreteMeasurableSpace_rgaTraj (n T : ℕ) :
    DiscreteMeasurableSpace (RGATraj n T) := by
  have hsing : MeasurableSingletonClass (RGATraj n T) := ⟨fun ω => by
    rw [show ({ω} : Set (RGATraj n T)) = Set.univ.pi fun i => ({ω i} : Set (Option (Board n))) by
      ext x; simp [funext_iff]]
    exact MeasurableSet.univ_pi fun i => by
      cases h : ω i with
      | none => exact Option.measurableSet_none
      | some q =>
        rw [show ({some q} : Set (Option (Board n))) = some '' {q} by ext y; simp]
        exact Option.measurableEmbedding_some.measurableSet_image.mpr (MeasurableSet.singleton q)⟩
  refine ⟨fun s => ?_⟩
  rw [show s = ⋃ ω ∈ s, ({ω} : Set (RGATraj n T)) by ext ω; simp]
  exact s.toFinite.measurableSet_biUnion fun ω _ => MeasurableSet.singleton ω

/-- The set of queens $Q(t)$ placed strictly before step $t$ along trajectory $\omega$. -/
def rgaBoard {n T : ℕ} (ω : RGATraj n T) (t : ℕ) : Finset (Board n) :=
  (Finset.univ.filter fun s : Fin T => s.val < t).biUnion fun s => (ω s).toFinset

/-- Definitional unfolding of `rgaBoard`. -/
theorem rgaBoard_def {n T : ℕ} (ω : RGATraj n T) (t : ℕ) :
    rgaBoard ω t =
      (Finset.univ.filter fun s : Fin T => s.val < t).biUnion fun s => (ω s).toFinset := by
  rw [rgaBoard]

@[simp] theorem rgaBoard_zero {n T : ℕ} (ω : RGATraj n T) : rgaBoard ω 0 = ∅ := by simp [rgaBoard]

/-- Membership in `rgaBoard ω t`. -/
theorem mem_rgaBoard_iff {n T : ℕ} {ω : RGATraj n T} {t : ℕ} {q : Board n} :
    q ∈ rgaBoard ω t ↔ ∃ s : Fin T, s.val < t ∧ ω s = some q := by
  simp [rgaBoard, Option.mem_toFinset]

/-- Monotonicity of `rgaBoard` in time. -/
theorem rgaBoard_mono {n T : ℕ} (ω : RGATraj n T) {s t : ℕ} (hst : s ≤ t) :
    rgaBoard ω s ⊆ rgaBoard ω t := fun _ hq =>
  let ⟨i, hi, hqi⟩ := mem_rgaBoard_iff.mp hq; mem_rgaBoard_iff.mpr ⟨i, lt_of_lt_of_le hi hst, hqi⟩

/-- One-step update of `rgaBoard` at $t < T$. -/
theorem rgaBoard_succ {n T : ℕ} (ω : RGATraj n T) {t : ℕ} (ht : t < T) :
    rgaBoard ω (t + 1) = rgaBoard ω t ∪ (ω ⟨t, ht⟩).toFinset := by
  ext q; simp only [Finset.mem_union, mem_rgaBoard_iff, Option.mem_toFinset]
  refine ⟨fun ⟨s, hs, hsq⟩ => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hs)).elim
      (fun h => Or.inl ⟨s, h, hsq⟩) (fun h => Or.inr ((Fin.ext h : s = ⟨t, ht⟩) ▸ hsq)),
    fun h => h.elim (fun ⟨s, hs, h⟩ => ⟨s, Nat.lt_succ_of_lt hs, h⟩)
      (fun h => ⟨⟨t, ht⟩, Nat.lt_succ_self t, h⟩)⟩

/-- After time $T$, `rgaBoard` is constant. -/
theorem rgaBoard_eq_of_ge {n T : ℕ} (ω : RGATraj n T) {t : ℕ} (ht : T ≤ t) :
    rgaBoard ω t = rgaBoard ω T := by
  ext q; simp only [mem_rgaBoard_iff]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, s.isLt, h⟩, fun ⟨s, hs, h⟩ => ⟨s, lt_of_lt_of_le hs ht, h⟩⟩

/-- Available positions $\mathcal{A}(t)$ at time $t$ along trajectory $\omega$. -/
def rgaAvail {n T : ℕ} (ω : RGATraj n T) (t : ℕ) : Finset (Board n) :=
  availablePositions (rgaBoard ω t)

/-- Definitional unfolding of `rgaAvail`. -/
theorem rgaAvail_def {n T : ℕ} (ω : RGATraj n T) (t : ℕ) :
    rgaAvail ω t = availablePositions (rgaBoard ω t) := by rw [rgaAvail]

@[simp] theorem rgaAvail_zero {n T : ℕ} (ω : RGATraj n T) :
    rgaAvail ω 0 = (Finset.univ : Finset (Board n)) := by simp [rgaAvail]

/-- Number $S_\ell(t)$ of available positions on line $\ell$ at time $t$. -/
def rgaLineAvail {n T : ℕ} (ω : RGATraj n T) (t : ℕ) (ℓ : Line n) : ℕ :=
  availableCountOnLine (rgaBoard ω t) ℓ

/-- Definitional unfolding of `rgaLineAvail`. -/
theorem rgaLineAvail_def {n T : ℕ} (ω : RGATraj n T) (t : ℕ) (ℓ : Line n) :
    rgaLineAvail ω t ℓ = availableCountOnLine (rgaBoard ω t) ℓ := by rw [rgaLineAvail]

@[simp] theorem rgaLineAvail_zero {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) :
    rgaLineAvail ω 0 ℓ = n := by simp [rgaLineAvail]

/-- Line $\ell$ is occupied at time $t$ iff $Q(t)$ meets `lineSquares n ℓ`. -/
def rgaLineOccupied {n T : ℕ} (ω : RGATraj n T) (t : ℕ) (ℓ : Line n) : Prop :=
  ¬Disjoint (lineSquares n ℓ) (rgaBoard ω t)

/-- Decidable instance for `rgaLineOccupied`. -/
instance instDecidableRgaLineOccupied {n T : ℕ} (ω : RGATraj n T) (t : ℕ) (ℓ : Line n) :
    Decidable (rgaLineOccupied ω t ℓ) :=
  inferInstanceAs (Decidable (¬Disjoint (lineSquares n ℓ) (rgaBoard ω t)))

/-- Definitional unfolding of `rgaLineOccupied`. -/
theorem rgaLineOccupied_def {n T : ℕ} (ω : RGATraj n T) (t : ℕ) (ℓ : Line n) :
    rgaLineOccupied ω t ℓ ↔ ¬Disjoint (lineSquares n ℓ) (rgaBoard ω t) := Iff.rfl

@[simp] theorem not_rgaLineOccupied_zero {n T : ℕ} (ω : RGATraj n T) (ℓ : Line n) :
    ¬rgaLineOccupied ω 0 ℓ := by simp [rgaLineOccupied]

/-- Occupancy of a line is monotone in time. -/
theorem rgaLineOccupied_mono {n T : ℕ} {ω : RGATraj n T} {s t : ℕ} {ℓ : Line n}
    (hst : s ≤ t) (h : rgaLineOccupied ω s ℓ) : rgaLineOccupied ω t ℓ :=
  fun hd => h (hd.mono_right (rgaBoard_mono ω hst))

private noncomputable def uniformFinsetPMF {α : Type*} [DecidableEq α] (s : Finset α)
    (hs : s.Nonempty) : PMF α :=
  PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s
    (by rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (by exact_mod_cast hs.card_ne_zero) (ENNReal.natCast_ne_top _))
    (fun _ ha => by simp [ha])

private noncomputable def rgaStepPMF (n t : ℕ) (pref : RGATraj n t) : PMF (RGATraj n (t + 1)) :=
  let A := rgaAvail pref t
  if hA : A.Nonempty then (uniformFinsetPMF A hA).map fun q => Fin.snoc pref (some q)
  else PMF.pure (Fin.snoc pref none)

/-- Recursive PMF of length-$t$ prefixes of Algorithm 1. -/
noncomputable def rgaPrefixPMF (n : ℕ) : ∀ t : ℕ, PMF (RGATraj n t)
  | 0 => PMF.pure Fin.elim0
  | t + 1 => (rgaPrefixPMF n t).bind (rgaStepPMF n t)

/-- The PMF of length-$T$ trajectories of Algorithm 1. -/
noncomputable def rgaPMF (n T : ℕ) : PMF (RGATraj n T) := rgaPrefixPMF n T

/-- Definitional unfolding of `rgaPMF`. -/
theorem rgaPMF_def (n T : ℕ) : rgaPMF n T = rgaPrefixPMF n T := by rw [rgaPMF]

/-- The probability measure on `RGATraj n T` induced by Algorithm 1. -/
noncomputable def rgaMeasure (n T : ℕ) : Measure (RGATraj n T) := (rgaPMF n T).toMeasure

/-- Definitional unfolding of `rgaMeasure`. -/
theorem rgaMeasure_def (n T : ℕ) : rgaMeasure n T = (rgaPMF n T).toMeasure := by rw [rgaMeasure]

/-- `rgaMeasure n T` is a probability measure. -/
instance instIsProbabilityMeasureRgaMeasure (n T : ℕ) : IsProbabilityMeasure (rgaMeasure n T) :=
  PMF.toMeasure.isProbabilityMeasure (rgaPMF n T)

/-- A trajectory is valid for Algorithm 1 if at every step $s$, either $\mathcal{A}(s)$ is
nonempty and $\omega(s) = \mathrm{some}\,q$ with $q \in \mathcal{A}(s)$, or $\mathcal{A}(s) =
\emptyset$ and $\omega(s) = \mathrm{none}$. -/
def IsValidRGATraj {n T : ℕ} (ω : RGATraj n T) : Prop :=
  ∀ s : Fin T,
    ((rgaAvail ω s.val).Nonempty ∧ ∃ q ∈ rgaAvail ω s.val, ω s = some q) ∨
      (rgaAvail ω s.val = ∅ ∧ ω s = none)

/-- Definitional unfolding of `IsValidRGATraj`. -/
theorem isValidRGATraj_def {n T : ℕ} (ω : RGATraj n T) :
    IsValidRGATraj ω ↔
      ∀ s : Fin T,
        ((rgaAvail ω s.val).Nonempty ∧ ∃ q ∈ rgaAvail ω s.val, ω s = some q) ∨
          (rgaAvail ω s.val = ∅ ∧ ω s = none) := Iff.rfl

private theorem rgaAvail_snoc_of_le {n t : ℕ} (pref : RGATraj n t) (x : Option (Board n))
    {s : ℕ} (hs : s ≤ t) : rgaAvail (Fin.snoc pref x) s = rgaAvail pref s := by
  simp only [rgaAvail_def]; congr 1; ext q; simp only [mem_rgaBoard_iff]
  refine ⟨fun ⟨i, hi, hiq⟩ => ⟨⟨i.1, lt_of_lt_of_le hi hs⟩, hi, ?_⟩,
    fun ⟨i, hi, hiq⟩ => ⟨Fin.castSucc i, hi, by simpa [Fin.snoc_castSucc] using hiq⟩⟩
  have hcast : i = Fin.castSucc ⟨i.1, lt_of_lt_of_le hi hs⟩ := Fin.ext rfl
  rwa [hcast, Fin.snoc_castSucc] at hiq

private theorem rgaStepPMF_apply_snoc {n t : ℕ} (pref pref' : RGATraj n t) (x : Option (Board n)) :
    rgaStepPMF n t pref (Fin.snoc pref' x) =
      if pref' = pref then
        if (rgaAvail pref t).Nonempty then
          match x with
          | some q => if q ∈ rgaAvail pref t then ((rgaAvail pref t).card : ℝ≥0∞)⁻¹ else 0
          | none => 0
        else if x = none then 1 else 0
      else 0 := by
  have hinj : ∀ a b : RGATraj n t, ∀ u v : Option (Board n),
      Fin.snoc (α := fun _ => Option (Board n)) a u = Fin.snoc b v ↔ a = b ∧ u = v := fun a b u v =>
    ⟨fun h => ⟨funext fun i => by simpa using congrFun h i.castSucc,
        by simpa using congrFun h (Fin.last t)⟩, fun ⟨ha, hu⟩ => ha ▸ hu ▸ rfl⟩
  unfold rgaStepPMF; dsimp only; by_cases hpp : pref' = pref
  · subst hpp; simp only [ite_true]; by_cases hA : (rgaAvail pref' t).Nonempty
    · simp only [hA, ↓reduceDIte, ↓reduceIte, PMF.map_apply]
      cases x with
      | none => rw [tsum_eq_zero_iff.mpr]; intro q; simp [hinj]
      | some q =>
        rw [tsum_eq_single q (fun q' hq' => by simp [hinj, hq'.symm])]
        simp [uniformFinsetPMF]
    · simp only [hA, ↓reduceDIte, ↓reduceIte, PMF.pure_apply, hinj, true_and]
  · simp only [hpp, ↓reduceIte]; by_cases hA : (rgaAvail pref t).Nonempty
    · simp only [hA, ↓reduceDIte, PMF.map_apply, tsum_eq_zero_iff]; intro q; simp [hinj, hpp]
    · simp only [hA, ↓reduceDIte, PMF.pure_apply, hinj, hpp, false_and, ↓reduceIte]

private theorem rgaPrefixPMF_succ_apply_snoc (n t : ℕ) (pref : RGATraj n t)
    (x : Option (Board n)) :
    rgaPrefixPMF n (t + 1) (Fin.snoc pref x) =
      rgaPrefixPMF n t pref * rgaStepPMF n t pref (Fin.snoc pref x) := by
  change ((rgaPrefixPMF n t).bind (rgaStepPMF n t)) (Fin.snoc pref x) = _
  rw [PMF.bind_apply, tsum_eq_single pref]
  intro pref' hne; rw [rgaStepPMF_apply_snoc, ite_eq_right hne.symm, mul_zero]

private theorem rgaPrefixPMF_apply_eq_prod {n T : ℕ} (ω : RGATraj n T) :
    rgaPrefixPMF n T ω =
      @ite _ (IsValidRGATraj ω) (Classical.propDecidable _)
        (∏ s : Fin T,
          if (rgaAvail ω s.val).Nonempty then ((rgaAvail ω s.val).card : ℝ≥0∞)⁻¹ else 1) 0 := by
  classical
  induction T with
  | zero =>
    obtain rfl : ω = Fin.elim0 := funext fun i => i.elim0
    simp [rgaPrefixPMF, show IsValidRGATraj (Fin.elim0 : RGATraj n 0) from fun i => i.elim0]
  | succ t ih =>
    let pref : RGATraj n t := Fin.init ω; let x : Option (Board n) := ω (Fin.last t)
    have hω_snoc : Fin.snoc pref x = ω := Fin.snoc_init_self ω
    have hval_iff : IsValidRGATraj ω ↔ IsValidRGATraj pref ∧
        (((rgaAvail pref t).Nonempty ∧ ∃ q ∈ rgaAvail pref t, x = some q) ∨
          (rgaAvail pref t = ∅ ∧ x = none)) := by
      rw [← hω_snoc, isValidRGATraj_def, isValidRGATraj_def, Fin.forall_fin_succ']
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun s => by simpa [rgaAvail_snoc_of_le pref x s.isLt.le] using h1 s,
          by simpa [rgaAvail_snoc_of_le pref x le_rfl] using h2⟩,
        fun ⟨h1, h2⟩ => ⟨fun s => by simpa [rgaAvail_snoc_of_le pref x s.isLt.le] using h1 s,
          by simpa [rgaAvail_snoc_of_le pref x le_rfl] using h2⟩⟩
    have hprod_eq :
        (∏ s : Fin (t + 1), if (rgaAvail ω s.val).Nonempty then
            ((rgaAvail ω s.val).card : ℝ≥0∞)⁻¹ else 1) =
        (∏ s : Fin t, if (rgaAvail pref s.val).Nonempty then
            ((rgaAvail pref s.val).card : ℝ≥0∞)⁻¹ else 1) *
          (if (rgaAvail pref t).Nonempty then ((rgaAvail pref t).card : ℝ≥0∞)⁻¹ else 1) := by
      rw [Fin.prod_univ_castSucc]; congr 1
      · exact Finset.prod_congr rfl fun s _ => by
          rw [Fin.val_castSucc, ← hω_snoc, rgaAvail_snoc_of_le pref x s.isLt.le]
      · rw [Fin.val_last, ← hω_snoc, rgaAvail_snoc_of_le pref x le_rfl]
    rw [← hω_snoc, rgaPrefixPMF_succ_apply_snoc, ih pref, rgaStepPMF_apply_snoc, ite_eq_left rfl,
      hω_snoc, hprod_eq]
    by_cases hvp : IsValidRGATraj pref
    · simp only [hvp, ↓reduceIte]; by_cases hA : (rgaAvail pref t).Nonempty
      · simp only [hA, ↓reduceIte]; cases hx : x with
        | none => simp [show ¬IsValidRGATraj ω by rw [hval_iff, hx]; simp [hA.ne_empty]]
        | some q =>
          by_cases hq : q ∈ rgaAvail pref t
          · simp [hval_iff.mpr ⟨hvp, Or.inl ⟨hA, q, hq, hx⟩⟩, hq]
          · simp [show ¬IsValidRGATraj ω by rw [hval_iff, hx]; simp [hA.ne_empty, hq], hq]
      · simp only [hA, ↓reduceIte]; have hAe := Finset.not_nonempty_iff_eq_empty.mp hA
        by_cases hx : x = none
        · simp [hval_iff.mpr ⟨hvp, Or.inr ⟨hAe, hx⟩⟩, hx]
        · simp [show ¬IsValidRGATraj ω by rw [hval_iff]; simp [hA, hx], hx]
    · simp [hvp, show ¬IsValidRGATraj ω from fun h => hvp (hval_iff.mp h).1]

/-- Exact probability mass formula for `rgaPMF n T` on every trajectory. -/
theorem rgaPMF_apply_eq_prod {n T : ℕ} (ω : RGATraj n T) :
    rgaPMF n T ω =
      @ite _ (IsValidRGATraj ω) (Classical.propDecidable _)
        (∏ s : Fin T,
          if (rgaAvail ω s.val).Nonempty then ((rgaAvail ω s.val).card : ℝ≥0∞)⁻¹ else 1) 0 := by
  rw [rgaPMF_def, rgaPrefixPMF_apply_eq_prod]

/-- A trajectory lies in the support of `rgaPMF n T` iff it is valid. -/
theorem mem_support_rgaPMF_iff {n T : ℕ} {ω : RGATraj n T} :
    ω ∈ (rgaPMF n T).support ↔ IsValidRGATraj ω := by
  classical
  rw [PMF.mem_support_iff, rgaPMF_def, rgaPrefixPMF_apply_eq_prod]
  by_cases hv : IsValidRGATraj ω
  · rw [ite_eq_left hv]
    simp only [hv, iff_true, ne_eq, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists]
    intro s; split_ifs <;> simp [ENNReal.natCast_ne_top]
  · rw [ite_eq_right hv]; simp [hv]

/-- Every trajectory in `(rgaPMF n T).support` is valid. -/
theorem isValidRGATraj_of_mem_support {n T : ℕ} {ω : RGATraj n T}
    (hω : ω ∈ (rgaPMF n T).support) : IsValidRGATraj ω := mem_support_rgaPMF_iff.mp hω

/-- Almost surely under `rgaMeasure n T`, the trajectory is valid. -/
theorem ae_isValidRGATraj (n T : ℕ) : ∀ᵐ ω ∂(rgaMeasure n T), IsValidRGATraj ω := by
  have _ := discreteMeasurableSpace_rgaTraj n T
  rw [ae_iff, rgaMeasure_def, PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete,
    Set.disjoint_left]
  exact fun _ hω hnot => hnot (isValidRGATraj_of_mem_support hω)

/-- Along any valid trajectory, `rgaBoard ω t` is a partial toroidal $n$-queens configuration. -/
theorem isPartialToroidalNQueens_rgaBoard {n T : ℕ} {ω : RGATraj n T}
    (hω : IsValidRGATraj ω) (t : ℕ) : IsPartialToroidalNQueens n (rgaBoard ω t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t < T
    · rw [rgaBoard_succ ω ht]; rcases hω ⟨t, ht⟩ with ⟨_, q, hq, hEq⟩ | ⟨_, hEq⟩
      · rw [hEq, Option.toFinset_some, Finset.union_comm, ← Finset.insert_eq]
        exact isPartialToroidalNQueens_insert_of_mem_availablePositions ih hq
      · simp [hEq, ih]
    · have hge := Nat.le_of_not_lt ht
      rwa [rgaBoard_eq_of_ge ω (Nat.le_succ_of_le hge), ← rgaBoard_eq_of_ge ω hge]

/-- Along a non-aborting valid trajectory up to $t \le T$, `(rgaBoard ω t).card = t`. -/
theorem card_rgaBoard_of_nonAbort {n T : ℕ} {ω : RGATraj n T} (hω : IsValidRGATraj ω)
    {t : ℕ} (ht : t ≤ T) (hno : ∀ s : Fin T, s.val < t → (ω s).isSome) :
    (rgaBoard ω t).card = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht' : t < T := Nat.lt_of_succ_le ht; rw [rgaBoard_succ ω ht']
    rcases hω ⟨t, ht'⟩ with ⟨_, q, hq, hEq⟩ | ⟨_, hEq⟩
    · rw [hEq, Option.toFinset_some, Finset.union_comm, ← Finset.insert_eq,
        Finset.card_insert_of_notMem (Finset.disjoint_left.mp (disjoint_availablePositions _) hq),
        ih ht'.le fun s hs => hno s (Nat.lt_succ_of_lt hs)]
    · exfalso; exact absurd (hno ⟨t, ht'⟩ (Nat.lt_succ_self t)) (by simp [hEq])

/-- Exact singleton probability formula for valid non-aborting trajectories:
$\mathbb{P}[\{\omega\}] = \prod_{s=0}^{T-1} |\mathcal{A}(s)|^{-1}$. -/
theorem rgaMeasure_singleton_of_nonAbort {n T : ℕ} {ω : RGATraj n T} (hω : IsValidRGATraj ω)
    (hno : ∀ s : Fin T, (ω s).isSome) :
    (rgaMeasure n T).real {ω} = ∏ s : Fin T, ((rgaAvail ω s.val).card : ℝ)⁻¹ := by
  classical
  have _ := discreteMeasurableSpace_rgaTraj n T
  rw [measureReal_def, rgaMeasure_def,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω),
    rgaPMF_def, rgaPrefixPMF_apply_eq_prod, ite_eq_left hω, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  have hne : (rgaAvail ω s.val).Nonempty := by
    rcases hω s with ⟨hA, _⟩ | ⟨_, hnone⟩
    · exact hA
    · exact absurd (hno s) (by simp [hnone])
  rw [ite_eq_left hne, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-! ### Natural Filtration and Conditional Expectation -/

/-- Projection of a length-$T$ trajectory onto its first $\min(t, T)$ coordinates. -/
def rgaPrefixProj {n T : ℕ} (t : ℕ) (ω : RGATraj n T) : RGATraj n (min t T) :=
  fun i => ω ⟨i.1, lt_of_lt_of_le i.2 (min_le_right t T)⟩

/-- Definitional unfolding of `rgaPrefixProj`. -/
theorem rgaPrefixProj_def {n T : ℕ} (t : ℕ) (ω : RGATraj n T) :
    rgaPrefixProj t ω = fun i => ω ⟨i.1, lt_of_lt_of_le i.2 (min_le_right t T)⟩ :=
  funext (rgaPrefixProj.eq_def t ω)

/-- Prefix projections compose coherently for `s ≤ t`. -/
theorem rgaPrefixProj_comp_eq {n T : ℕ} {s t : ℕ} (hst : s ≤ t) :
    (rgaPrefixProj s : RGATraj n T → RGATraj n (min s T)) =
      (fun p i => p ⟨i.1, lt_of_lt_of_le i.2 (min_le_min_right T hst)⟩) ∘ rgaPrefixProj t := by
  funext ω i; simp [rgaPrefixProj_def]

/-- The natural filtration $\mathcal{F}_t = \sigma(\omega_0, \dots, \omega_{\min(t,T)-1})$ on
`RGATraj n T`. -/
def rgaFiltration (n T : ℕ) : Filtration ℕ (inferInstance : MeasurableSpace (RGATraj n T)) where
  seq t := MeasurableSpace.comap (rgaPrefixProj (n := n) (T := T) t) ⊤
  mono' s t hst := by
    dsimp only; rw [rgaPrefixProj_comp_eq (n := n) (T := T) hst, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' _ := by
    have _ := discreteMeasurableSpace_rgaTraj n T; intro _ _; exact MeasurableSet.of_discrete

/-- Definitional characterization of `rgaFiltration`. -/
theorem rgaFiltration_apply (n T t : ℕ) :
    rgaFiltration n T t = MeasurableSpace.comap (rgaPrefixProj (n := n) (T := T) t) ⊤ := by
  rw [rgaFiltration]

/-- Any function depending only on the first `min t T` coordinates is strongly measurable with
respect to `rgaFiltration n T t`. -/
theorem stronglyMeasurable_rgaFiltration_iff {n T t : ℕ} {α : Type*}
    [TopologicalSpace α] {f : RGATraj n T → α}
    (hf : ∀ ω₁ ω₂ : RGATraj n T, rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂ → f ω₁ = f ω₂) :
    StronglyMeasurable[rgaFiltration n T t] f := by
  let g : RGATraj n (min t T) → α := fun p =>
    f fun i => if h : i.val < min t T then p ⟨i.val, h⟩ else none
  have hfg : f = g ∘ rgaPrefixProj t := by
    funext ω; apply hf; funext i; simp only [rgaPrefixProj_def, dite_eq_left i.isLt]
  rw [hfg, rgaFiltration_apply]
  exact (@SimpleFunc.mk (RGATraj n (min t T)) ⊤ α g (fun _ => trivial)
    (Set.finite_range g)).stronglyMeasurable.comp_measurable
    (@comap_measurable (RGATraj n T) (RGATraj n (min t T)) ⊤ (rgaPrefixProj t))

/-- Trajectories agreeing on the first `min t T` steps have identical boards at time `t`. -/
theorem rgaBoard_eq_of_prefixProj_eq {n T t : ℕ} {ω₁ ω₂ : RGATraj n T}
    (h : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂) : rgaBoard ω₁ t = rgaBoard ω₂ t := by
  ext q; simp only [mem_rgaBoard_iff]
  exact ⟨fun ⟨s, hs, hsq⟩ => ⟨s, hs, (congrFun h ⟨s.1, lt_min hs s.isLt⟩).symm.trans hsq⟩,
    fun ⟨s, hs, hsq⟩ => ⟨s, hs, (congrFun h ⟨s.1, lt_min hs s.isLt⟩).trans hsq⟩⟩

private theorem rgaPMF_marginal_prefix {n T : ℕ} {t : ℕ} (ht : t ≤ T) (p : RGATraj n t) :
    ∑ ω : RGATraj n T with (fun i : Fin t => ω ⟨i.1, lt_of_lt_of_le i.2 ht⟩) = p,
      rgaPMF n T ω = rgaPrefixPMF n t p := by
  induction T with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ht; obtain rfl : p = Fin.elim0 := funext fun i => i.elim0
    rw [show (Finset.univ.filter fun ω : RGATraj n 0 =>
        (fun i : Fin 0 => ω ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = Fin.elim0) = {Fin.elim0} by
      ext ω; simp [funext_iff], Finset.sum_singleton, rgaPMF_def]
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · rw [show (Finset.univ.filter fun ω : RGATraj n (k + 1) =>
          (fun i : Fin (k + 1) => ω ⟨i.1, lt_of_lt_of_le i.2 le_rfl⟩) = p) = {p} by
        ext ω; simp [funext_iff], Finset.sum_singleton, rgaPMF_def]
    · have htk : t ≤ k := Nat.le_of_lt_succ hlt
      let S : Finset (RGATraj n (k + 1)) :=
        Finset.univ.filter fun ω => (fun i : Fin t => ω ⟨i.1, lt_of_lt_of_le i.2 ht⟩) = p
      have hbind : ∀ ω : RGATraj n (k + 1), rgaPMF n (k + 1) ω =
          ∑ pref : RGATraj n k, rgaPrefixPMF n k pref * rgaStepPMF n k pref ω := fun ω => by
        change ((rgaPrefixPMF n k).bind (rgaStepPMF n k)) ω = _; rw [PMF.bind_apply, tsum_fintype]
      change ∑ ω ∈ S, rgaPMF n (k + 1) ω = _
      simp_rw [hbind]; rw [Finset.sum_comm]
      have hinner : ∀ pref : RGATraj n k,
          (∑ ω ∈ S, rgaPrefixPMF n k pref * rgaStepPMF n k pref ω) =
            if (fun i : Fin t => pref ⟨i.1, lt_of_lt_of_le i.2 htk⟩) = p
            then rgaPrefixPMF n k pref else 0 := fun pref => by
        rw [← Finset.mul_sum]
        have hzero : ∀ ω : RGATraj n (k + 1), Fin.init ω ≠ pref → rgaStepPMF n k pref ω = 0 :=
          fun ω hne => by rw [← Fin.snoc_init_self ω, rgaStepPMF_apply_snoc, ite_eq_right hne]
        by_cases hp : (fun i : Fin t => pref ⟨i.1, lt_of_lt_of_le i.2 htk⟩) = p
        · rw [ite_eq_left hp]
          have hsub : ∑ ω ∈ S, rgaStepPMF n k pref ω = ∑ ω, rgaStepPMF n k pref ω := by
            refine Finset.sum_subset (Finset.subset_univ S) fun ω _ hnot => hzero ω fun hi => ?_
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              funext fun i => (congrFun hi ⟨i.1, lt_of_lt_of_le i.2 htk⟩).trans (congrFun hp i)⟩)
          rw [hsub, ← tsum_fintype (L := SummationFilter.unconditional _) (rgaStepPMF n k pref),
            PMF.tsum_coe, mul_one]
        · rw [ite_eq_right hp]
          have hsum0 : ∑ ω ∈ S, rgaStepPMF n k pref ω = 0 :=
            Finset.sum_eq_zero fun ω hω => hzero ω fun hi => hp (funext fun i =>
              (congrFun hi ⟨i.1, lt_of_lt_of_le i.2 htk⟩).symm.trans
                (congrFun (Finset.mem_filter.mp hω).2 i))
          rw [hsum0, mul_zero]
      simp_rw [hinner, ← Finset.sum_filter, ← rgaPMF_def]; exact ih htk

private theorem rgaPrefixProj_update_eq {n T t : ℕ} (ht : t < T) {ω₁ ω₂ : RGATraj n T}
    (hproj : rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂) (x : Option (Board n)) :
    rgaPrefixProj (t + 1) (Function.update ω₁ ⟨t, ht⟩ x) =
      rgaPrefixProj (t + 1) (Function.update ω₂ ⟨t, ht⟩ x) := by
  funext i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (lt_of_lt_of_le i.isLt (min_le_left _ _)))
    with hlt | heq
  · have hne : (⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ : Fin T) ≠ ⟨t, ht⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp at this; omega
    simp only [rgaPrefixProj_def, Function.update_of_ne hne]
    exact congrFun hproj ⟨i.val, lt_min hlt (lt_of_lt_of_le i.2 (min_le_right _ _))⟩
  · simp only [rgaPrefixProj_def, (Fin.ext heq :
      (⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ : Fin T) = ⟨t, ht⟩), Function.update_self]

/-- Full conditional expectation formula on `rgaFiltration n T t` (including the zero-availability
branch) for any $\mathcal{F}_{t+1}$-measurable function at $t < T$. -/
theorem condExp_rgaMeasure_eq_full {n T t : ℕ} (ht : t < T) (f : RGATraj n T → ℝ)
    (hf : StronglyMeasurable[rgaFiltration n T (t + 1)] f) :
    (rgaMeasure n T)[f | rgaFiltration n T t] =ᵐ[rgaMeasure n T]
      fun ω => if (rgaAvail ω t).Nonempty then
          ((rgaAvail ω t).card : ℝ)⁻¹ *
            ∑ q ∈ rgaAvail ω t, f (Function.update ω ⟨t, ht⟩ (some q))
        else f (Function.update ω ⟨t, ht⟩ none) := by
  classical
  have _ := discreteMeasurableSpace_rgaTraj n T
  let g : RGATraj n T → ℝ := fun ω =>
    if (rgaAvail ω t).Nonempty then
      ((rgaAvail ω t).card : ℝ)⁻¹ * ∑ q ∈ rgaAvail ω t, f (Function.update ω ⟨t, ht⟩ (some q))
    else f (Function.update ω ⟨t, ht⟩ none)
  have hf_eq : ∀ ω₁ ω₂ : RGATraj n T,
      rgaPrefixProj (t + 1) ω₁ = rgaPrefixProj (t + 1) ω₂ → f ω₁ = f ω₂ := by
    intro ω₁ ω₂ hproj; obtain ⟨s, -, hs⟩ := hf.measurable (MeasurableSet.singleton (f ω₁))
    have hmem : ω₂ ∈ f ⁻¹' {f ω₁} := by
      rw [← hs]; change rgaPrefixProj (t + 1) ω₂ ∈ s
      rw [← hproj]; change ω₁ ∈ rgaPrefixProj (t + 1) ⁻¹' s; rw [hs]; rfl
    exact hmem.symm
  have hg_eq : ∀ {ω₁ ω₂ : RGATraj n T}, rgaPrefixProj t ω₁ = rgaPrefixProj t ω₂ → g ω₁ = g ω₂ := by
    intro ω₁ ω₂ hproj
    have hA : rgaAvail ω₁ t = rgaAvail ω₂ t := by
      rw [rgaAvail_def, rgaAvail_def, rgaBoard_eq_of_prefixProj_eq hproj]
    have hupd : ∀ x, f (Function.update ω₁ ⟨t, ht⟩ x) = f (Function.update ω₂ ⟨t, ht⟩ x) :=
      fun x => hf_eq _ _ (rgaPrefixProj_update_eq ht hproj x)
    simp only [g, hA]; split_ifs
    · exact congrArg _ (Finset.sum_congr rfl fun q _ => hupd (some q))
    · exact hupd none
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((rgaFiltration n T).le t)
    Integrable.of_finite (fun _ _ _ => Integrable.integrableOn Integrable.of_finite)
    (fun s hs _ => ?_) (stronglyMeasurable_rgaFiltration_iff
      fun _ _ hproj => hg_eq hproj).aestronglyMeasurable).symm
  obtain ⟨u, -, rfl⟩ := hs
  let fib : RGATraj n (min t T) → Finset (RGATraj n T) :=
    fun p => Finset.univ.filter fun ω => rgaPrefixProj t ω = p
  have hset_int : ∀ h : RGATraj n T → ℝ, ∫ ω in rgaPrefixProj t ⁻¹' u, h ω ∂(rgaMeasure n T) =
      ∑ p ∈ Finset.univ.filter (· ∈ u), ∑ ω ∈ fib p, (rgaPMF n T ω).toReal * h ω := by
    intro h; rw [← integral_indicator MeasurableSet.of_discrete]
    change ∫ ω, (rgaPrefixProj t ⁻¹' u).indicator h ω ∂(rgaPMF n T).toMeasure = _
    rw [PMF.integral_eq_sum]; simp_rw [smul_eq_mul, Set.indicator_apply, Set.mem_preimage]
    rw [show ∑ ω : RGATraj n T, (rgaPMF n T ω).toReal * (if rgaPrefixProj t ω ∈ u then h ω else 0) =
        ∑ ω : RGATraj n T with rgaPrefixProj t ω ∈ u, (rgaPMF n T ω).toReal * h ω by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp]
    rw [← Finset.sum_fiberwise (Finset.univ.filter fun ω => rgaPrefixProj t ω ∈ u)
      (rgaPrefixProj t) (fun ω => (rgaPMF n T ω).toReal * h ω), Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_; by_cases hp : p ∈ u
    · rw [ite_eq_left hp]; exact Finset.sum_congr (by ext ω; aesop) fun _ _ => rfl
    · rw [ite_eq_right hp]; exact Finset.sum_eq_zero fun ω hω => by aesop
  rw [hset_int g, hset_int f]; refine Finset.sum_congr rfl fun p _ => ?_
  have hmin_eq : min t T = t := min_eq_left ht.le
  let p0 : RGATraj n t := fun i => p ⟨i.1, lt_of_lt_of_eq i.2 hmin_eq.symm⟩
  let ω₀ : RGATraj n T := fun i => if h : i.val < t then p0 ⟨i.val, h⟩ else none
  have hproj₀ : rgaPrefixProj t ω₀ = p := by
    funext i; simp [rgaPrefixProj_def, ω₀, lt_of_lt_of_eq i.2 hmin_eq, p0]
  have hfib_sum : ∑ ω ∈ fib p, rgaPMF n T ω = rgaPrefixPMF n t p0 := by
    rw [show fib p = Finset.univ.filter fun ω : RGATraj n T =>
        (fun i : Fin t => ω ⟨i.1, lt_of_lt_of_le i.2 ht.le⟩) = p0 by
      ext ω; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
        rgaPrefixProj_def]
      exact ⟨fun h i => h ⟨i.1, lt_of_lt_of_eq i.2 hmin_eq.symm⟩,
        fun h i => h ⟨i.1, lt_of_lt_of_eq i.2 hmin_eq⟩⟩]
    exact rgaPMF_marginal_prefix ht.le p0
  have hlhs : ∑ ω ∈ fib p, (rgaPMF n T ω).toReal * g ω = (rgaPrefixPMF n t p0).toReal * g ω₀ := by
    rw [Finset.sum_congr rfl fun ω hω => by
        rw [hg_eq ((Finset.mem_filter.mp hω).2.trans hproj₀.symm)],
      ← Finset.sum_mul, ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _), hfib_sum]
  have hrhs : ∑ ω ∈ fib p, (rgaPMF n T ω).toReal * f ω = (rgaPrefixPMF n t p0).toReal * g ω₀ := by
    rw [← Finset.sum_fiberwise (fib p) (fun ω : RGATraj n T => ω ⟨t, ht⟩)
      (fun ω => (rgaPMF n T ω).toReal * f ω)]
    have hfib_x : ∀ x : Option (Board n),
        ∑ ω ∈ (fib p).filter (fun ω => ω ⟨t, ht⟩ = x), (rgaPMF n T ω).toReal * f ω =
          (rgaPrefixPMF n (t + 1) (Fin.snoc p0 x)).toReal * f (Function.update ω₀ ⟨t, ht⟩ x) := by
      intro x
      have hfeq : ∀ ω ∈ (fib p).filter (fun ω => ω ⟨t, ht⟩ = x),
          f ω = f (Function.update ω₀ ⟨t, ht⟩ x) := by
        intro ω hω; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        apply hf_eq; funext i
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (lt_of_lt_of_le i.isLt (min_le_left _ _)))
          with hlt | heq
        · have hne : (⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ : Fin T) ≠ ⟨t, ht⟩ :=
            fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp only [rgaPrefixProj_def, Function.update_of_ne hne]
          exact (congrFun hω.1 ⟨i.1, lt_min hlt (lt_of_lt_of_le i.2 (min_le_right _ _))⟩).trans
            (congrFun hproj₀ ⟨i.1, lt_min hlt (lt_of_lt_of_le i.2 (min_le_right _ _))⟩).symm
        · simp only [rgaPrefixProj_def, (Fin.ext heq :
            (⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩ : Fin T) = ⟨t, ht⟩),
            Function.update_self, hω.2]
      rw [Finset.sum_congr rfl fun ω hω => by rw [hfeq ω hω], ← Finset.sum_mul,
        ← ENNReal.toReal_sum (fun _ _ => PMF.apply_ne_top _ _)]
      congr 2
      have hfilt : (fib p).filter (fun ω => ω ⟨t, ht⟩ = x) =
          Finset.univ.filter fun ω : RGATraj n T =>
            (fun i : Fin (t + 1) => ω ⟨i.1, lt_of_lt_of_le i.2 ht⟩) = Fin.snoc p0 x := by
        ext ω; simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
          rgaPrefixProj_def]
        refine ⟨fun ⟨h1, h2⟩ i => (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt)).elim
            (fun hlt => by rw [show i = Fin.castSucc ⟨i.1, hlt⟩ from Fin.ext rfl,
              Fin.snoc_castSucc]; exact h1 ⟨i.1, lt_of_lt_of_eq hlt hmin_eq.symm⟩)
            (fun heq => by rw [show i = Fin.last t from Fin.ext heq, Fin.snoc_last]; exact h2),
          fun h => ⟨fun i => by
            have hi := h (Fin.castSucc ⟨i.1, lt_of_lt_of_eq i.2 hmin_eq⟩)
            rw [Fin.snoc_castSucc] at hi; simpa [p0] using hi,
            by simpa [Fin.snoc_last] using h (Fin.last t)⟩⟩
      rw [hfilt]; exact rgaPMF_marginal_prefix ht (Fin.snoc p0 x)
    simp_rw [hfib_x, rgaPrefixPMF_succ_apply_snoc, ENNReal.toReal_mul, mul_assoc]
    rw [← Finset.mul_sum]; congr 1
    have hA_eq : rgaAvail p0 t = rgaAvail ω₀ t := by
      rw [rgaAvail_def, rgaAvail_def]; congr 1; ext q; simp only [mem_rgaBoard_iff]
      exact ⟨fun ⟨s, hs, hsq⟩ => ⟨⟨s.1, lt_trans hs ht⟩, hs, by simpa [ω₀, hs] using hsq⟩,
        fun ⟨s, hs, hsq⟩ => ⟨⟨s.1, hs⟩, hs, by simpa [ω₀, hs] using hsq⟩⟩
    simp only [g, ← hA_eq, Fintype.sum_option]; by_cases hA : (rgaAvail p0 t).Nonempty
    · simp only [rgaStepPMF_apply_snoc, ↓reduceIte, hA, ENNReal.toReal_zero, zero_mul, zero_add]
      have hsum0 :
          ∑ i ∈ Finset.univ.filter (fun i : Board n => i ∉ rgaAvail p0 t),
            (if i ∈ rgaAvail p0 t then ((rgaAvail p0 t).card : ℝ≥0∞)⁻¹ else 0).toReal *
              f (Function.update ω₀ ⟨t, ht⟩ (some i)) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          simp [(Finset.mem_filter.mp hi).2]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ rgaAvail p0 t),
        hsum0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp [hq]
    · simp only [rgaStepPMF_apply_snoc, ↓reduceIte, hA]; simp
  rw [hlhs, hrhs]

/-- Exact conditional expectation formula on `rgaFiltration n T t` for any `ℱ_{t+1}`-measurable
function $f$ at a step $t < T$ along a trajectory with nonempty $\mathcal{A}(t)$. -/
theorem condExp_rgaMeasure_eq {n T t : ℕ} (ht : t < T) (f : RGATraj n T → ℝ)
    (hf : StronglyMeasurable[rgaFiltration n T (t + 1)] f) :
    ∀ᵐ ω ∂(rgaMeasure n T),
      (rgaAvail ω t).Nonempty →
        (rgaMeasure n T)[f | rgaFiltration n T t] ω =
          ((rgaAvail ω t).card : ℝ)⁻¹ *
            ∑ q ∈ rgaAvail ω t, f (Function.update ω ⟨t, ht⟩ (some q)) := by
  filter_upwards [condExp_rgaMeasure_eq_full ht f hf] with ω hω hA
  rw [hω, ite_eq_left hA]

end Papers.arxiv_2105_11431
