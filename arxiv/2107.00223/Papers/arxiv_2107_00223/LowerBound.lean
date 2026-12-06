module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00223.MatrixRank
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Lower Bounds for Threshold Circuits of Bounded Depth, Energy, and Weight

This module formalizes Section 3 and Appendices 7.1–7.2 of `arXiv:2107.00223` (`disj.tex:397-561`,
`694-760`), including:

* `ThresholdFunc` and Claim 1 (`clm:UB_RankofTP`, `disj.tex:488-490`, `694-709`):
  `rk(M[T]) ≤ (2 * n * w + 1) ^ |T|`.
* Internal representations `repOf`, active representation set `activeReps`, inclusion-exclusion
  matrices `inclExclMatrix`, and Claim 2 (`clm:M_P=Prod_H`, `disj.tex:506-510`, `711-760`):
  - Repaired statement (`repMatrix_eq_hadamardProd_inclExcl`) using cardinality bound `|T| ≤ e`
    instead of `|T| ≤ e - 1`.
  - Concrete counterexample (`exists_counterexample_claim_M_P_sub_one`) showing that the literal
    bound `|T| ≤ e - 1` at `disj.tex:499` can fail when `g^{clf}(a, b) = 0` and `e` gates at a
    lower level output `1` simultaneously.
* Theorem 1 (`thm:Intro`, `disj.tex:118-123`) and Theorem 4 restated (`thm:LB_size`,
  `disj.tex:400-405`): `log₂(rk(M_C)) ≤ e * d * (log₂ s + log₂ w + log₂ n)` for `2 ≤ s, d`,
  `10 ≤ e`, `1 ≤ w`, `1 ≤ n` (proved over any field `K` and specialized to `ZMod 2`).
* Corollary 1 (`cor:LB_conj`, `disj.tex:541-547`): lower bounds for `CD_n`, `DISJ_n`, and
  `¬DISJ_n` in both logarithmic and explicit size `2 ^ (n / (e * d)) / (n * w) ≤ s` forms.
* Corollary 2 (`cor:LB_eq`, `disj.tex:555-561`): lower bounds for `EQ_n`.

## Main results

* `Papers.arxiv_2107_00223.rank_thresholdAndMatrix_le`: Claim 1 (`clm:UB_RankofTP`).
* `Papers.arxiv_2107_00223.repMatrix_eq_hadamardProd_inclExcl`: repaired Claim 2
  (`clm:M_P=Prod_H`).
* `Papers.arxiv_2107_00223.exists_counterexample_claim_M_P_sub_one`: counterexample to the
  unrepaired `|T| ≤ e - 1` bound in Claim 2.
* `Papers.arxiv_2107_00223.log_rank_circuitCommMatrix_le`: Theorem 1 (`thm:Intro`, `10 ≤ e`).
* `Papers.arxiv_2107_00223.thm_LB_size`: Theorem 1 restated (`thm:LB_size`, `11 ≤ e`).
* `Papers.arxiv_2107_00223.cor_LB_conj`, `cor_LB_disj`, `cor_LB_coincidence`, `cor_LB_eq`:
  Corollaries 1 and 2 (`cor:LB_conj`, `cor:LB_eq`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset

/-! ### Threshold Functions and Claim 1 (`clm:UB_RankofTP`) -/

/-- A single-gate threshold function on `{0, 1}^n × {0, 1}^n` (`disj.tex:464-471`). -/
@[ext]
structure ThresholdFunc (n : ℕ) where
  /-- Weights on the left input vector `x`. -/
  wx : Fin n → ℝ
  /-- Weights on the right input vector `y`. -/
  wy : Fin n → ℝ
  /-- Threshold value `t`. -/
  threshold : ℝ

/-- Potential contributed by the `x`-inputs of a threshold function. -/
def ThresholdFunc.px {n : ℕ} (τ : ThresholdFunc n) (a : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, τ.wx i * (a i).toNat

/-- Potential contributed by the `y`-inputs of a threshold function. -/
def ThresholdFunc.py {n : ℕ} (τ : ThresholdFunc n) (b : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, τ.wy i * (b i).toNat

/-- Boolean output of a threshold function on `(a, b)`. -/
noncomputable def ThresholdFunc.eval {n : ℕ} (τ : ThresholdFunc n)
    (a b : Fin n → Bool) : Bool :=
  decide (τ.threshold ≤ τ.px a + τ.py b)

/-- Integer `x`-weight bound: every `x`-weight of `τ` is an integer in `[-w, w]`. -/
def ThresholdFunc.HasIntXWeightsLe {n : ℕ} (τ : ThresholdFunc n) (w : ℕ) : Prop :=
  ∀ i : Fin n, ∃ k : ℤ, τ.wx i = (k : ℝ) ∧ |k| ≤ (w : ℤ)

/-- The matrix `M[T]` whose `(a, b)` entry is `1` iff every `τ ∈ T` outputs `true` on `(a, b)`
(`disj.tex:478-486`). -/
noncomputable def thresholdAndMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (T : Finset (ThresholdFunc n)) : Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun a b => if ∀ τ ∈ T, τ.eval a b = true then 1 else 0

/-- The set of `x`-potentials attained by a threshold function with integer `x`-weights bounded by
`w` has cardinality at most `2 * n * w + 1` (`disj.tex:697-700`). -/
private theorem card_image_px_le {n w : ℕ} (τ : ThresholdFunc n)
    (hw : τ.HasIntXWeightsLe w) :
    ((Finset.univ : Finset (Fin n → Bool)).image τ.px).card ≤ 2 * n * w + 1 := by
  classical
  choose kx hkx_eq hkx_abs using hw
  let intPx (a : Fin n → Bool) : ℤ := ∑ i : Fin n, kx i * ((a i).toNat : ℤ)
  have hcast : ∀ a : Fin n → Bool, τ.px a = (intPx a : ℝ) := by
    intro a
    simp only [ThresholdFunc.px, intPx, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hkx_eq]
  have hmem : ∀ a : Fin n → Bool, intPx a ∈ Finset.Icc (-(n * w : ℤ)) (n * w : ℤ) := by
    intro a
    rw [Finset.mem_Icc]
    have habs : |intPx a| ≤ (n * w : ℤ) := by
      calc
        |intPx a| ≤ ∑ i : Fin n, |kx i * ((a i).toNat : ℤ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, (w : ℤ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          cases a i
          · simp
          · simpa using hkx_abs i
        _ = (n * w : ℤ) := by simp
    exact abs_le.mp habs
  have hsub : (Finset.univ : Finset (Fin n → Bool)).image τ.px ⊆
      (Finset.Icc (-(n * w : ℤ)) (n * w : ℤ)).image (Int.cast : ℤ → ℝ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
    rw [hcast a]
    exact Finset.mem_image_of_mem _ (hmem a)
  calc
    ((Finset.univ : Finset (Fin n → Bool)).image τ.px).card
        ≤ ((Finset.Icc (-(n * w : ℤ)) (n * w : ℤ)).image (Int.cast : ℤ → ℝ)).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.Icc (-(n * w : ℤ)) (n * w : ℤ)).card := Finset.card_image_le
    _ = 2 * n * w + 1 := by
      rw [Int.card_Icc, sub_neg_eq_add]
      have hcast : (n : ℤ) * (w : ℤ) + 1 + (n : ℤ) * (w : ℤ) = ((2 * n * w + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hcast, Int.toNat_natCast]

/-- **Claim 1 (`clm:UB_RankofTP`, `disj.tex:488-490`, proof `disj.tex:694-709`)**: over any field
`K`, if every threshold function in `T` has integer `x`-weights bounded by `w`, then
`rk(M[T]) ≤ (2 * n * w + 1) ^ |T|`. -/
theorem rank_thresholdAndMatrix_le (K : Type*) [Field K] {n w : ℕ}
    (T : Finset (ThresholdFunc n)) (hw : ∀ τ ∈ T, τ.HasIntXWeightsLe w) :
    (thresholdAndMatrix K T).rank ≤ (2 * n * w + 1) ^ T.card := by
  classical
  let R (τ : T) : Finset ℝ := (Finset.univ : Finset (Fin n → Bool)).image τ.1.px
  let Idx := (τ : T) → { r : ℝ // r ∈ R τ }
  let L : Matrix (Fin n → Bool) Idx K :=
    Matrix.of fun a r => if ∀ τ : T, τ.1.px a = (r τ).1 then 1 else 0
  let Rmat : Matrix Idx (Fin n → Bool) K :=
    Matrix.of fun r b => if ∀ τ : T, τ.1.threshold ≤ (r τ).1 + τ.1.py b then 1 else 0
  have hfac : thresholdAndMatrix K T = L * Rmat := by
    ext a b
    simp only [thresholdAndMatrix, Matrix.of_apply, Matrix.mul_apply, L, Rmat]
    let r₀ : Idx := fun τ => ⟨τ.1.px a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩
    rw [Finset.sum_eq_single r₀]
    · have hl : ∀ τ : T, τ.1.px a = (r₀ τ).1 := fun _ => rfl
      have h1 : (if ∀ τ : T, τ.1.px a = (r₀ τ).1 then (1 : K) else 0) = 1 := by
        split_ifs
        rfl
      rw [h1, one_mul]
      simp only [r₀, ThresholdFunc.eval, decide_eq_true_eq]
      by_cases h : ∀ τ ∈ T, τ.threshold ≤ τ.px a + τ.py b
      · have h' : ∀ τ : T, τ.1.threshold ≤ τ.1.px a + τ.1.py b := fun τ => h τ.1 τ.2
        have hL : (if ∀ τ ∈ T, τ.threshold ≤ τ.px a + τ.py b then (1 : K) else 0) = 1 := by
          split_ifs; rfl
        have hR : (if ∀ τ : T, τ.1.threshold ≤ τ.1.px a + τ.1.py b then (1 : K) else 0) = 1 := by
          split_ifs; rfl
        rw [hL, hR]
      · have h' : ¬ ∀ τ : T, τ.1.threshold ≤ τ.1.px a + τ.1.py b :=
          fun h' => h fun τ hτ => h' ⟨τ, hτ⟩
        have hL : (if ∀ τ ∈ T, τ.threshold ≤ τ.px a + τ.py b then (1 : K) else 0) = 0 := by
          split_ifs; rfl
        have hR : (if ∀ τ : T, τ.1.threshold ≤ τ.1.px a + τ.1.py b then (1 : K) else 0) = 0 := by
          split_ifs; rfl
        rw [hL, hR]
    · intro r _ hne
      have hnot : ¬ ∀ τ : T, τ.1.px a = (r τ).1 := by
        intro hall
        apply hne
        funext τ
        exact Subtype.ext (hall τ).symm
      have h0 : (if ∀ τ : T, τ.1.px a = (r τ).1 then (1 : K) else 0) = 0 := by
        split_ifs
        rfl
      rw [h0, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ r₀) h
  have hcard : Fintype.card Idx ≤ (2 * n * w + 1) ^ T.card := by
    calc
      Fintype.card Idx = ∏ τ : T, Fintype.card { r : ℝ // r ∈ R τ } := Fintype.card_pi
      _ = ∏ τ : T, (R τ).card := by
        refine Finset.prod_congr rfl fun τ _ => Fintype.card_coe (R τ)
      _ ≤ ∏ _τ : T, (2 * n * w + 1) :=
        Finset.prod_le_prod fun τ _ => card_image_px_le τ.1 (hw τ.1 τ.2)
      _ = (2 * n * w + 1) ^ T.card := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  calc
    (thresholdAndMatrix K T).rank = (L * Rmat).rank := congrArg Matrix.rank hfac
    _ ≤ L.rank := Matrix.rank_mul_le_left L Rmat
    _ ≤ Fintype.card Idx := Matrix.rank_le_card_width L
    _ ≤ (2 * n * w + 1) ^ T.card := hcard

/-! ### Internal Representations and Inclusion-Exclusion (Claim 2, `clm:M_P=Prod_H`) -/

/-- Gates at depth strictly below `gclf` together with `gclf` itself (realizing the paper's WLOG
restriction `G_d = {g^{clf}}` at `disj.tex:408`). -/
def relevantGates {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size) :
    Finset (Fin c.size) :=
  Finset.univ.filter fun g => c.program.depths g < c.program.depths gclf ∨ g = gclf

/-- Gates in `relevantGates c gclf` situated at level `l` (`disj.tex:211`). -/
def levelGates {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size) (l : ℕ) :
    Finset (Fin c.size) :=
  (relevantGates c gclf).filter fun g => c.program.depths g = l

/-- Set of active gates in `relevantGates c gclf` on input pair `(a, b)` (internal representation
`P*(a, b)`, `disj.tex:421-425`). -/
noncomputable def repOf {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size)
    (a b : Fin n → Bool) : Finset (Fin c.size) :=
  (relevantGates c gclf).filter fun g =>
    c.program.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) g = true

/-- Slice `P_l` of an internal representation `P` at level `l`. -/
def repAtLevel {n : ℕ} (c : ThresholdCircuit n) (P : Finset (Fin c.size)) (l : ℕ) :
    Finset (Fin c.size) :=
  P.filter fun g => c.program.depths g = l

/-- Active internal representations `𝒫_1` arising on inputs where `g^{clf}(a, b) = 1`
(`disj.tex:423-425`). -/
noncomputable def activeReps {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size) :
    Finset (Finset (Fin c.size)) :=
  ((Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).filter
    fun ab => evalPair c ab.1 ab.2 = true).image
    fun ab => repOf c gclf ab.1 ab.2

/-- Indicator matrix `M_P` of an internal representation `P` (`disj.tex:435-443`). -/
noncomputable def repMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : ThresholdCircuit n) (gclf : Fin c.size) (P : Finset (Fin c.size)) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun a b => if repOf c gclf a b = P then 1 else 0

/-- Threshold function `τ[g, P]` obtained by fixing lower-level gate outputs according to `P`
(`disj.tex:465-471`). -/
def gateThresholdFunc {n : ℕ} (c : ThresholdCircuit n) (P : Finset (Fin c.size))
    (g : Fin c.size) : ThresholdFunc n where
  wx i := WeightedThreshold.inputWeight c.program g ((splitInputs n).symm (.inl i))
  wy i := WeightedThreshold.inputWeight c.program g ((splitInputs n).symm (.inr i))
  threshold := (c.program.lines g).op.threshold -
    ∑ h ∈ P, WeightedThreshold.gateWeight c.program g h

/-- Conjunction matrix `M[T]` indexed by a subset `S` of gates at level `l`. -/
noncomputable def gateAndMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : ThresholdCircuit n) (P : Finset (Fin c.size)) (S : Finset (Fin c.size)) :
    Matrix (Fin n → Bool) (Fin n → Bool) K :=
  Matrix.of fun a b => if ∀ g ∈ S, (gateThresholdFunc c P g).eval a b = true then 1 else 0

/-- Inclusion-exclusion family `𝒯_bound(Q_l)` of subsets `S ⊆ G_l` containing `P_l` with
`|S| ≤ bound`. Setting `bound = e` gives the sound repair; setting `bound = e - 1` reproduces the
literal definition at `disj.tex:499`. -/
def inclExclFamily {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size)
    (P : Finset (Fin c.size)) (l bound : ℕ) : Finset (Finset (Fin c.size)) :=
  (levelGates c gclf l).powerset.filter fun S => repAtLevel c P l ⊆ S ∧ S.card ≤ bound

/-- Inclusion-exclusion matrix `H[Q_l]` at level `l` with cardinality cutoff `bound`
(`disj.tex:503`). -/
noncomputable def inclExclMatrix (K : Type*) [CommRing K] {n : ℕ}
    (c : ThresholdCircuit n) (gclf : Fin c.size) (P : Finset (Fin c.size))
    (l bound : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) K :=
  ∑ S ∈ inclExclFamily c gclf P l bound,
    (-1 : K) ^ (S.card - (repAtLevel c P l).card) • gateAndMatrix K c P S

/-- If `gateWeight c.program g prior ≠ 0`, then `prior` has strictly smaller depth than `g`. -/
private theorem depths_lt_of_gateWeight_ne_zero {n : ℕ} (c : ThresholdCircuit n)
    {g prior : Fin c.size} (h : WeightedThreshold.gateWeight c.program g prior ≠ 0) :
    c.program.depths prior < c.program.depths g := by
  unfold WeightedThreshold.gateWeight WeightedThreshold.lineWeight at h
  obtain ⟨a, ha, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hw := (Finset.mem_filter.mp ha).2
  have hlt := c.program.wireDepths_lines_lt g a
  rw [hw] at hlt
  exact hlt

/-- Every gate in `relevantGates c gclf` has depth in `[1, depths gclf]`. -/
private theorem depths_mem_Icc_of_mem_relevantGates {n : ℕ} (c : ThresholdCircuit n)
    (gclf : Fin c.size) {g : Fin c.size} (hg : g ∈ relevantGates c gclf) :
    c.program.depths g ∈ Finset.Icc 1 (c.program.depths gclf) := by
  rw [Finset.mem_Icc]
  have hpos : 0 < c.program.depths g := c.program.depths_pos g
  have hle : c.program.depths g ≤ c.program.depths gclf := by
    rcases (Finset.mem_filter.mp hg).2 with hlt | rfl
    · exact hlt.le
    · exact le_rfl
  omega

/-- Every gate `g` in `levelGates c gclf l` evaluates identically to `gateThresholdFunc c P g`
whenever `P` agrees with `repOf c gclf a b` at all depths strictly below `l` (`disj.tex:724`). -/
private theorem gateThresholdFunc_eval_eq_of_agree_lt {n : ℕ} (c : ThresholdCircuit n)
    (gclf : Fin c.size) (P : Finset (Fin c.size)) (hPsub : P ⊆ relevantGates c gclf)
    (a b : Fin n → Bool) (l : ℕ)
    (hagree : ∀ l' < l, repAtLevel c P l' = repAtLevel c (repOf c gclf a b) l')
    {g : Fin c.size} (hg : g ∈ levelGates c gclf l) :
    (gateThresholdFunc c P g).eval a b =
      c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs n) a b) g := by
  have hgdep : c.program.depths g = l := (Finset.mem_filter.mp hg).2
  have hgrel : g ∈ relevantGates c gclf := (Finset.mem_filter.mp hg).1
  have hgle : c.program.depths g ≤ c.program.depths gclf := by
    rcases (Finset.mem_filter.mp hgrel).2 with hlt | rfl
    · exact hlt.le
    · exact le_rfl
  rw [WeightedThreshold.eval_gate_eq]
  -- Match the input sum via `splitInputs n`.
  have hinput :
      (∑ i : Fin (2 * n), WeightedThreshold.inputWeight c.program g i *
        ((WeightedThreshold.inputOfSplit (splitInputs n) a b i).toNat : ℝ)) =
      (gateThresholdFunc c P g).px a + (gateThresholdFunc c P g).py b := by
    rw [← (splitInputs n).symm.sum_comp, Fintype.sum_sum_type]
    simp [gateThresholdFunc, ThresholdFunc.px, ThresholdFunc.py]
  -- Match the gate sum using agreement on depths `< l`.
  have hgate :
      (∑ h : Fin c.size, WeightedThreshold.gateWeight c.program g h *
        ((c.program.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b) h).toNat : ℝ)) =
      ∑ h ∈ P, WeightedThreshold.gateWeight c.program g h := by
    rw [← Finset.sum_subset (Finset.subset_univ P)]
    · refine Finset.sum_congr rfl fun h hp => ?_
      by_cases hw : WeightedThreshold.gateWeight c.program g h = 0
      · simp [hw]
      · have hdep_lt : c.program.depths h < l := hgdep ▸ depths_lt_of_gateWeight_ne_zero c hw
        have hmem_iff : h ∈ P ↔ h ∈ repOf c gclf a b := by
          have ha_eq := hagree (c.program.depths h) hdep_lt
          have h1 : h ∈ repAtLevel c P (c.program.depths h) ↔ h ∈ P := by
            simp [repAtLevel]
          have h2 : h ∈ repAtLevel c (repOf c gclf a b) (c.program.depths h) ↔
              h ∈ repOf c gclf a b := by
            simp [repAtLevel]
          rw [← h1, ha_eq, h2]
        have hev : c.program.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) h = true :=
          (Finset.mem_filter.mp (hmem_iff.mp hp)).2
        simp [hev]
    · intro h _ hnotP
      by_cases hw : WeightedThreshold.gateWeight c.program g h = 0
      · simp [hw]
      · have hdep_lt : c.program.depths h < l := hgdep ▸ depths_lt_of_gateWeight_ne_zero c hw
        have hrel_h : h ∈ relevantGates c gclf := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, Or.inl ?_⟩
          omega
        have ha_eq := hagree (c.program.depths h) hdep_lt
        have hnot_rep : h ∉ repOf c gclf a b := by
          intro hrep
          have hmem : h ∈ repAtLevel c (repOf c gclf a b) (c.program.depths h) :=
            Finset.mem_filter.mpr ⟨hrep, rfl⟩
          rw [← ha_eq] at hmem
          exact hnotP (Finset.mem_filter.mp hmem).1
        have hev : c.program.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) h = false := by
          cases hval : c.program.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) h
          · rfl
          · exact absurd (Finset.mem_filter.mpr ⟨hrel_h, hval⟩) hnot_rep
        simp [hev]
  rw [ThresholdFunc.eval, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, hinput, hgate]
  change (c.program.lines g).op.threshold - ∑ h ∈ P, WeightedThreshold.gateWeight c.program g h ≤
    (gateThresholdFunc c P g).px a + (gateThresholdFunc c P g).py b ↔ _
  exact sub_le_iff_le_add

/-- Every internal representation `repOf c gclf a b` has size at most `energy c`. -/
private theorem card_repOf_le_energy {n : ℕ} (c : ThresholdCircuit n) (gclf : Fin c.size)
    (a b : Fin n → Bool) : (repOf c gclf a b).card ≤ energy c := by
  have hle : BitString.weight (c.program.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b)) ≤ energy c :=
    (energy_le_iff (e := energy c)).mp le_rfl _
  calc
    (repOf c gclf a b).card ≤
        (Finset.univ.filter fun g : Fin c.size =>
          c.program.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs n) a b) g = true).card := by
      refine Finset.card_le_card fun g hg => ?_
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ g, (Finset.mem_filter.mp hg).2⟩
    _ = BitString.weight (c.program.eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs n) a b)) := rfl
    _ ≤ energy c := hle

/-- Every `P ∈ activeReps c gclf` is a subset of `relevantGates c gclf`, contains `gclf`, and has
cardinality at most `energy c`. -/
private theorem mem_activeReps_props {n : ℕ} (c : ThresholdCircuit n) {gclf : Fin c.size}
    (hgclf : c.outputs 0 = .gate gclf) {P : Finset (Fin c.size)}
    (hP : P ∈ activeReps c gclf) :
    P ⊆ relevantGates c gclf ∧ gclf ∈ P ∧ P.card ≤ energy c := by
  rcases Finset.mem_image.mp hP with ⟨⟨a, b⟩, hab, rfl⟩
  have heval : evalPair c a b = true := (Finset.mem_filter.mp hab).2
  have hgclf_eval : c.program.eval WeightedThreshold.interpretation
      (WeightedThreshold.inputOfSplit (splitInputs n) a b) gclf = true := by
    rwa [evalPair_of_output_eq_gate hgclf] at heval
  refine ⟨Finset.filter_subset _ _, ?_, card_repOf_le_energy c gclf a b⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩, hgclf_eval⟩

/-- Alternating sum over a Boolean interval `[A, B]` vanishes when `A ⊂ B` and equals `1` when
`A = B`. -/
private theorem sum_neg_one_pow_interval {α K : Type*} [DecidableEq α] [CommRing K]
    {A B : Finset α} (hAB : A ⊆ B) :
    (∑ S ∈ B.powerset.filter (fun S => A ⊆ S), (-1 : K) ^ (S.card - A.card)) =
      if A = B then 1 else 0 := by
  have hbij :
      (∑ S ∈ B.powerset.filter (fun S => A ⊆ S), (-1 : K) ^ (S.card - A.card)) =
      ∑ E ∈ (B \ A).powerset, (-1 : K) ^ E.card := by
    refine Finset.sum_nbij (fun S => S \ A) ?_ ?_ ?_ ?_
    · intro S hS
      have hSB : S ⊆ B := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hSB (Finset.Subset.refl _))
    · intro S1 hS1 S2 hS2 heq
      have h1 : A ⊆ S1 := (Finset.mem_filter.mp hS1).2
      have h2 : A ⊆ S2 := (Finset.mem_filter.mp hS2).2
      dsimp only at heq
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro E hE
      have hEsub : E ⊆ B \ A := Finset.mem_powerset.mp hE
      refine ⟨E ∪ A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (hEsub.trans Finset.sdiff_subset) hAB), Finset.subset_union_right⟩, ?_⟩
      exact Finset.union_sdiff_cancel_right
        (Finset.disjoint_of_subset_left hEsub Finset.sdiff_disjoint)
    · intro S hS
      rw [Finset.card_sdiff_of_subset (Finset.mem_filter.mp hS).2]
  rw [hbij]
  have hpow : ∀ s : Finset α, (∑ E ∈ s.powerset, (-1 : K) ^ E.card) = if s = ∅ then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx _ =>
      simp only [Finset.insert_ne_empty, ↓reduceIte, Finset.powerset_insert]
      have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
        refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact hx (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x u))
      have hinj : Set.InjOn (insert x) (s.powerset : Set (Finset α)) := by
        intro t1 ht1 t2 ht2 heq
        have h1 : x ∉ t1 := fun h => hx (Finset.mem_powerset.mp ht1 h)
        have h2 : x ∉ t2 := fun h => hx (Finset.mem_powerset.mp ht2 h)
        rw [← Finset.erase_insert h1, heq, Finset.erase_insert h2]
      rw [Finset.sum_union hdisj, Finset.sum_image hinj]
      have hneg : (∑ u ∈ s.powerset, (-1 : K) ^ (insert x u).card) =
          -(∑ u ∈ s.powerset, (-1 : K) ^ u.card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u hu => ?_
        have hxu : x ∉ u := fun h => hx (Finset.mem_powerset.mp hu h)
        rw [Finset.card_insert_of_notMem hxu, pow_succ]
        ring
      rw [hneg, add_neg_cancel]
  rw [hpow]
  have hiff : B \ A = ∅ ↔ A = B := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hAB h, fun h => h ▸ Finset.Subset.refl _⟩
  by_cases h : A = B
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- **Repaired Claim 2 (`clm:M_P=Prod_H`, `disj.tex:506-510`, proof `disj.tex:711-760`)**:
with inclusion-exclusion cutoff `|T| ≤ e` (where `energy c ≤ e`), `M_P` equals the entrywise
Hadamard product of `H[Q_1], ..., H[Q_{d₀}]` over any commutative ring `K`. -/
theorem repMatrix_eq_hadamardProd_inclExcl (K : Type*) [CommRing K] {n e : ℕ}
    (c : ThresholdCircuit n) {gclf : Fin c.size} (hgclf : c.outputs 0 = .gate gclf)
    (he : energy c ≤ e) {P : Finset (Fin c.size)} (hP : P ∈ activeReps c gclf) :
    repMatrix K c gclf P =
      hadamardProd (Finset.Icc 1 (c.program.depths gclf))
        (fun l => inclExclMatrix K c gclf P l e) := by
  classical
  obtain ⟨hPsub, _, hPcard⟩ := mem_activeReps_props c hgclf hP
  ext a b
  rw [repMatrix, Matrix.of_apply, hadamardProd_apply]
  set Pstar := repOf c gclf a b with hPstar_def
  have hPstar_sub : Pstar ⊆ relevantGates c gclf := Finset.filter_subset _ _
  have hPstar_card : Pstar.card ≤ e := (card_repOf_le_energy c gclf a b).trans he
  -- Helper evaluating `inclExclMatrix` at any level `l` where lower levels agree.
  have heval_level : ∀ l ∈ Finset.Icc 1 (c.program.depths gclf),
      (∀ l' < l, repAtLevel c P l' = repAtLevel c Pstar l') →
      inclExclMatrix K c gclf P l e a b =
        if repAtLevel c P l = repAtLevel c Pstar l then 1 else 0 := by
    intro l _ hagree
    have hgate_iff : ∀ g ∈ levelGates c gclf l,
        (gateThresholdFunc c P g).eval a b = true ↔ g ∈ repAtLevel c Pstar l := by
      intro g hg
      rw [gateThresholdFunc_eval_eq_of_agree_lt c gclf P hPsub a b l hagree hg]
      have hgrel : g ∈ relevantGates c gclf := (Finset.mem_filter.mp hg).1
      have hgdep : c.program.depths g = l := (Finset.mem_filter.mp hg).2
      simp [repAtLevel, Pstar, repOf, hgrel, hgdep]
    have hand_apply : ∀ S ∈ inclExclFamily c gclf P l e,
        gateAndMatrix K c P S a b = if S ⊆ repAtLevel c Pstar l then 1 else 0 := by
      intro S hS
      have hSsub : S ⊆ levelGates c gclf l :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      simp only [gateAndMatrix, Matrix.of_apply]
      have hiff : (∀ g ∈ S, (gateThresholdFunc c P g).eval a b = true) ↔
          S ⊆ repAtLevel c Pstar l :=
        ⟨fun h g hg => (hgate_iff g (hSsub hg)).mp (h g hg),
          fun h g hg => (hgate_iff g (hSsub hg)).mpr (h hg)⟩
      by_cases h : S ⊆ repAtLevel c Pstar l
      · have h1 : (if ∀ g ∈ S, (gateThresholdFunc c P g).eval a b = true
            then (1 : K) else 0) = 1 := by
          split_ifs with h'
          · rfl
          · exact absurd (hiff.mpr h) h'
        rw [h1]
        simp only [h, ↓reduceIte]
      · have h1 : (if ∀ g ∈ S, (gateThresholdFunc c P g).eval a b = true
            then (1 : K) else 0) = 0 := by
          split_ifs with h'
          · exact absurd (hiff.mp h') h
          · rfl
        rw [h1]
        simp only [h, ↓reduceIte]
    simp only [inclExclMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hsub : repAtLevel c P l ⊆ repAtLevel c Pstar l
    · have hsum_eq :
          (∑ S ∈ inclExclFamily c gclf P l e,
            (-1 : K) ^ (S.card - (repAtLevel c P l).card) * gateAndMatrix K c P S a b) =
          ∑ S ∈ (repAtLevel c Pstar l).powerset.filter (fun S => repAtLevel c P l ⊆ S),
            (-1 : K) ^ (S.card - (repAtLevel c P l).card) := by
        rw [Finset.sum_congr rfl fun S hS => by rw [hand_apply S hS]]
        simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext S
        simp only [Finset.mem_filter, inclExclFamily, Finset.mem_powerset]
        constructor
        · rintro ⟨⟨_, hPS, _⟩, hSPstar⟩
          exact ⟨hSPstar, hPS⟩
        · rintro ⟨hSPstar, hPS⟩
          have hPstar_lvl_sub : repAtLevel c Pstar l ⊆ levelGates c gclf l := by
            intro g hg
            have ⟨h1, h2⟩ := Finset.mem_filter.mp hg
            exact Finset.mem_filter.mpr ⟨hPstar_sub h1, h2⟩
          have hcardS : S.card ≤ e :=
            (Finset.card_le_card hSPstar).trans
              ((Finset.card_le_card (Finset.filter_subset _ _)).trans hPstar_card)
          exact ⟨⟨hSPstar.trans hPstar_lvl_sub, hPS, hcardS⟩, hSPstar⟩
      rw [hsum_eq, sum_neg_one_pow_interval hsub]
    · have hne : repAtLevel c P l ≠ repAtLevel c Pstar l := fun h => hsub (h ▸ Finset.Subset.refl _)
      simp only [hne, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro S hS
      rw [hand_apply S hS]
      have hPS : repAtLevel c P l ⊆ S := (Finset.mem_filter.mp hS).2.1
      have hnotS : ¬ S ⊆ repAtLevel c Pstar l := fun h => hsub (hPS.trans h)
      simp [hnotS]
  by_cases heq : Pstar = P
  · simp only [heq, ↓reduceIte]
    symm
    refine Finset.prod_eq_one fun l hl => ?_
    rw [heval_level l hl (fun _ _ => by rw [heq])]
    simp [heq]
  · simp only [heq, ↓reduceIte]
    -- Find the minimum level `l₀ ∈ Icc 1 (depths gclf)` where `P` and `Pstar` differ.
    let diffLevels := (Finset.Icc 1 (c.program.depths gclf)).filter
      fun l => repAtLevel c P l ≠ repAtLevel c Pstar l
    have hdiff_ne : diffLevels.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply heq
      ext g
      by_cases hg : g ∈ relevantGates c gclf
      · have hl : c.program.depths g ∈ Finset.Icc 1 (c.program.depths gclf) :=
          depths_mem_Icc_of_mem_relevantGates c gclf hg
        have hnot : c.program.depths g ∉ diffLevels := by simp [hempty]
        have heql : repAtLevel c P (c.program.depths g) =
            repAtLevel c Pstar (c.program.depths g) := by
          by_contra hne'
          exact hnot (Finset.mem_filter.mpr ⟨hl, hne'⟩)
        have h1 : g ∈ repAtLevel c P (c.program.depths g) ↔ g ∈ P := by simp [repAtLevel]
        have h2 : g ∈ repAtLevel c Pstar (c.program.depths g) ↔ g ∈ Pstar := by simp [repAtLevel]
        rw [← h2, ← heql, h1]
      · exact iff_of_false (fun h => hg (hPstar_sub h)) (fun h => hg (hPsub h))
    let l₀ := diffLevels.min' hdiff_ne
    have hl₀_mem : l₀ ∈ diffLevels := Finset.min'_mem diffLevels hdiff_ne
    have hl₀_icc : l₀ ∈ Finset.Icc 1 (c.program.depths gclf) := (Finset.mem_filter.mp hl₀_mem).1
    have hl₀_ne : repAtLevel c P l₀ ≠ repAtLevel c Pstar l₀ := (Finset.mem_filter.mp hl₀_mem).2
    have hagree : ∀ l' < l₀, repAtLevel c P l' = repAtLevel c Pstar l' := by
      intro l' hl'
      by_cases hl'1 : 1 ≤ l'
      · by_contra hne'
        have hl'_mem : l' ∈ diffLevels := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl'1, ?_⟩, hne'⟩
          exact (le_of_lt hl').trans (Finset.mem_Icc.mp hl₀_icc).2
        exact absurd (Finset.min'_le diffLevels l' hl'_mem) (not_le_of_gt hl')
      · have hl'0 : l' = 0 := by omega
        subst hl'0
        have hemp : ∀ Q : Finset (Fin c.size), repAtLevel c Q 0 = ∅ := by
          intro Q
          ext g
          simp only [repAtLevel, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro _
          exact (c.program.depths_pos g).ne'
        rw [hemp P, hemp Pstar]
    have hzero : inclExclMatrix K c gclf P l₀ e a b = 0 := by
      rw [heval_level l₀ hl₀_icc hagree]
      simp [hl₀_ne]
    exact (Finset.prod_eq_zero hl₀_icc hzero).symm

/-- Concrete counterexample to the literal `|T| ≤ e - 1` cutoff in Claim 2 (`disj.tex:499`):
there exists a 3-gate, depth-2, energy-2, weight-2 threshold circuit on `2` Boolean variables
(`n = 1`) and an active representation `P ∈ 𝒫_1` such that `M_P ≠ H_{e-1}[Q_1] ⊙ H_{e-1}[Q_2]`
over `ZMod 2`. -/
theorem exists_counterexample_claim_M_P_sub_one :
    ∃ (c : ThresholdCircuit 1) (gclf : Fin c.size),
      c.outputs 0 = .gate gclf ∧
      c.size = 3 ∧
      c.depth = 2 ∧
      energy c = 2 ∧
      HasSimpleIntWeightsLe c.program 2 ∧
      ∃ P ∈ activeReps c gclf,
        repMatrix (ZMod 2) c gclf P ≠
          hadamardProd (Finset.Icc 1 (c.program.depths gclf))
            (fun l => inclExclMatrix (ZMod 2) c gclf P l (energy c - 1)) := by
  -- Gate 0: x_0 (weight 1 on input 0, threshold 1).
  -- Gate 1: y_0 (weight 1 on input 1, threshold 1).
  -- Gate 2 (gclf): sign(g_0 - 2 * g_1 - 1) (outputs 1 iff x_0 = 1 and y_0 = 0).
  let l0 : Line WeightedThreshold.signature 2 0 :=
    ⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 0⟩
  let l1 : Line WeightedThreshold.signature 2 1 :=
    ⟨⟨1, fun _ => 1, 1⟩, fun _ => .input 1⟩
  let l2 : Line WeightedThreshold.signature 2 2 :=
    ⟨⟨2, ![1, -2], 1⟩, ![.gate 0, .gate 1]⟩
  let prog : Program WeightedThreshold.signature 2 3 :=
    ((Program.empty.gate l0).gate l1).gate l2
  let c : ThresholdCircuit 1 := ⟨prog, fun _ => .gate 2⟩
  have h_eval0 : ∀ a b : Fin 1 → Bool,
      c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 0 = a 0 := by
    intro a b
    have h0 : WeightedThreshold.inputOfSplit (splitInputs 1) a b 0 = a 0 := by
      change Sum.elim a b (splitInputs 1 (0 : Fin (2 * 1))) = a 0
      rw [splitInputs_one_zero]
      rfl
    change decide ((1 : ℝ) ≤ ∑ _ : Fin 1, (1 : ℝ) *
      (WeightedThreshold.inputOfSplit (splitInputs 1) a b 0).toNat) = a 0
    rw [h0]
    cases a 0 <;> norm_num
  have h_eval1 : ∀ a b : Fin 1 → Bool,
      c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 1 = b 0 := by
    intro a b
    have h1 : WeightedThreshold.inputOfSplit (splitInputs 1) a b 1 = b 0 := by
      change Sum.elim a b (splitInputs 1 (1 : Fin (2 * 1))) = b 0
      rw [splitInputs_one_one]
      rfl
    change decide ((1 : ℝ) ≤ ∑ _ : Fin 1, (1 : ℝ) *
      (WeightedThreshold.inputOfSplit (splitInputs 1) a b 1).toNat) = b 0
    rw [h1]
    cases b 0 <;> norm_num
  have h_eval2 : ∀ a b : Fin 1 → Bool,
      c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 2 = (a 0 && !b 0) := by
    intro a b
    have he2 : c.program.eval WeightedThreshold.interpretation
        (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 2 =
        decide ((1 : ℝ) ≤ (1 : ℝ) * ((a 0).toNat : ℝ) + (-2 : ℝ) * ((b 0).toNat : ℝ)) := by
      change decide ((1 : ℝ) ≤ ∑ k : Fin 2, (![(1 : ℝ), -2] k) *
        ((Wire.elim (WeightedThreshold.inputOfSplit (splitInputs 1) a b)
          ((Program.empty.gate l0).gate l1 |>.eval WeightedThreshold.interpretation
            (WeightedThreshold.inputOfSplit (splitInputs 1) a b))
          (![.gate 0, .gate 1] k)).toNat : ℝ)) = _
      rw [Fin.sum_univ_two]
      have g0 : ((Program.empty.gate l0).gate l1).eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 0 = a 0 := h_eval0 a b
      have g1 : ((Program.empty.gate l0).gate l1).eval WeightedThreshold.interpretation
          (WeightedThreshold.inputOfSplit (splitInputs 1) a b) 1 = b 0 := h_eval1 a b
      simp [g0, g1]
    rw [he2]
    cases a 0 <;> cases b 0 <;> norm_num
  have hdepth_all : ∀ g : Fin 3, c.program.depths g = if g = 2 then 2 else 1 := by decide
  have hdepth2 : c.program.depths 2 = 2 := by decide
  have hdepth : c.depth = 2 := rfl
  have henergy : energy c = 2 := by
    apply le_antisymm
    · rw [energy_le_iff]
      intro x
      let a : Fin 1 → Bool := fun i => x ((splitInputs 1).symm (.inl i))
      let b : Fin 1 → Bool := fun i => x ((splitInputs 1).symm (.inr i))
      have hx : WeightedThreshold.inputOfSplit (splitInputs 1) a b = x := by
        funext i
        cases hsp : splitInputs 1 i with
        | inl j =>
          simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inl, a]
          rw [← hsp, Equiv.symm_apply_apply]
        | inr j =>
          simp only [WeightedThreshold.inputOfSplit, Function.comp_apply, hsp, Sum.elim_inr, b]
          rw [← hsp, Equiv.symm_apply_apply]
      rw [← hx, BitString.weight_eq_sum_toNat, Fin.sum_univ_three, h_eval0, h_eval1, h_eval2]
      cases a 0 <;> cases b 0 <;> decide
    · have hle := (energy_le_iff (e := energy c)).mp le_rfl
        (WeightedThreshold.inputOfSplit (splitInputs 1) (fun _ => true) (fun _ => false))
      rw [BitString.weight_eq_sum_toNat, Fin.sum_univ_three, h_eval0, h_eval1, h_eval2] at hle
      simpa using hle
  have hweights : HasSimpleIntWeightsLe c.program 2 := by
    have h0 : HasSimpleIntWeightsLe (Program.empty : Program WeightedThreshold.signature 2 0) 2 :=
      hasSimpleIntWeightsLe_iff.mpr fun g => g.elim0
    have h1 := hasSimpleIntWeightsLe_gate h0 l0 (fun i j _ => Subsingleton.elim i j)
      (fun _ => ⟨1, by simp [l0], by norm_num⟩)
    have h2 := hasSimpleIntWeightsLe_gate h1 l1 (fun i j _ => Subsingleton.elim i j)
      (fun _ => ⟨1, by simp [l1], by norm_num⟩)
    refine hasSimpleIntWeightsLe_gate h2 l2 (fun i j hij => ?_) (fun a => ?_)
    · fin_cases i <;> fin_cases j <;> simp_all [l2]
    · fin_cases a
      · exact ⟨1, by simp [l2], by norm_num⟩
      · exact ⟨-2, by simp [l2], by norm_num⟩
  let a1 : Fin 1 → Bool := fun _ => true
  let b0 : Fin 1 → Bool := fun _ => false
  let b1 : Fin 1 → Bool := fun _ => true
  let P : Finset (Fin 3) := repOf c 2 a1 b0
  refine ⟨c, 2, rfl, rfl, hdepth, henergy, hweights, P, ?_, ?_⟩
  · refine Finset.mem_image.mpr ⟨(a1, b0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [evalPair_of_output_eq_gate (rfl : c.outputs 0 = .gate 2), h_eval2]
    rfl
  · intro heq
    have hentry := congrArg (fun M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) (ZMod 2) => M a1 b1) heq
    have hfin2 : (⟨2, by omega⟩ : Fin 3) = (2 : Fin 3) := rfl
    have hP_eq : P = {0, 2} := by
      ext g
      fin_cases g
      · simp [P, repOf, relevantGates, hdepth_all, h_eval0, a1]
      · simp [P, repOf, relevantGates, hdepth_all, h_eval1, b0]
      · simp [P, repOf, relevantGates, hfin2, hdepth_all, h_eval2, a1, b0]
    have hP11_eq : repOf c 2 a1 b1 = {0, 1} := by
      ext g
      fin_cases g
      · simp [repOf, relevantGates, hdepth_all, h_eval0, a1]
      · simp [repOf, relevantGates, hdepth_all, h_eval1, b1]
      · simp [repOf, relevantGates, hfin2, hdepth_all, h_eval2, a1, b1]
    have hneP : repOf c 2 a1 b1 ≠ P := by
      rw [hP11_eq, hP_eq]
      decide
    have hlhs : repMatrix (ZMod 2) c 2 P a1 b1 = 0 := by
      simp [repMatrix, hneP]
    have hG1 : levelGates c 2 1 = {0, 1} := by
      ext g
      fin_cases g <;> simp [levelGates, relevantGates, hfin2, hdepth_all]
    have hG2 : levelGates c 2 2 = {2} := by
      ext g
      fin_cases g <;> simp [levelGates, relevantGates, hfin2, hdepth_all]
    have hP1 : repAtLevel c P 1 = {0} := by
      ext g
      fin_cases g <;> simp [repAtLevel, hP_eq, hfin2, hdepth_all]
    have hP2 : repAtLevel c P 2 = {2} := by
      ext g
      fin_cases g <;> simp [repAtLevel, hP_eq, hfin2, hdepth_all]
    have hfam1 : inclExclFamily c 2 P 1 (energy c - 1) = {{0}} := by
      rw [henergy]
      ext S
      rw [inclExclFamily, hG1, hP1, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hsub, hcard⟩
        exact (Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)).symm
      · rintro rfl
        exact ⟨by decide, Finset.Subset.refl _, by decide⟩
    have hfam2 : inclExclFamily c 2 P 2 (energy c - 1) = {{2}} := by
      rw [henergy]
      ext S
      rw [inclExclFamily, hG2, hP2, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub1, hsub2, _⟩
        exact Finset.Subset.antisymm hsub1 hsub2
      · rintro rfl
        exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, by decide⟩
    have htau0 : (gateThresholdFunc c P 0).eval a1 b1 = true := by
      have h := gateThresholdFunc_eval_eq_of_agree_lt c 2 P (by
        intro g hg
        rw [hP_eq] at hg
        fin_cases g <;> simp [relevantGates, hfin2, hdepth_all]) a1 b1 1 (fun l' hl' => by
          have hl'0 : l' = 0 := by omega
          subst hl'0
          ext g
          fin_cases g <;> simp [repAtLevel, hfin2, hdepth_all])
        (g := (0 : Fin 3)) (by rw [hG1]; decide)
      rw [h, h_eval0]
    have htau2 : (gateThresholdFunc c P 2).eval a1 b1 = true := by
      have hline2 : c.program.lines 2 = l2.mapWires Wire.Renaming.castSucc :=
        Program.lines_gate_last ((Program.empty.gate l0).gate l1) l2
      have hwx : WeightedThreshold.inputWeight c.program 2 ((splitInputs 1).symm (.inl 0)) = 0 := by
        rw [WeightedThreshold.inputWeight, hline2, WeightedThreshold.lineWeight]
        apply Finset.sum_eq_zero
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        fin_cases a <;> simp [l2, Wire.Renaming.apply, Wire.Renaming.castSucc] at ha
      have hwy : WeightedThreshold.inputWeight c.program 2 ((splitInputs 1).symm (.inr 0)) = 0 := by
        rw [WeightedThreshold.inputWeight, hline2, WeightedThreshold.lineWeight]
        apply Finset.sum_eq_zero
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        fin_cases a <;> simp [l2, Wire.Renaming.apply, Wire.Renaming.castSucc] at ha
      have hgw0 : WeightedThreshold.gateWeight c.program 2 0 = 1 := by
        rw [WeightedThreshold.gateWeight, hline2, WeightedThreshold.lineWeight, Finset.sum_filter]
        change (∑ a : Fin 2, if (l2.mapWires Wire.Renaming.castSucc).wires a = .gate 0 then
          (l2.mapWires Wire.Renaming.castSucc).op.weight a else 0) = 1
        rw [Fin.sum_univ_two]
        simp [l2, Wire.Renaming.apply, Wire.Renaming.castSucc]
      have hgw2 : WeightedThreshold.gateWeight c.program 2 2 = 0 :=
        WeightedThreshold.gateWeight_eq_zero_of_le c.program 2 2 le_rfl
      have hth : (c.program.lines 2).op.threshold = 1 := by
        rw [hline2]
        rfl
      rw [ThresholdFunc.eval, decide_eq_true_eq]
      simp only [ThresholdFunc.px, ThresholdFunc.py, gateThresholdFunc, Fin.sum_univ_one]
      rw [hwx, hwy, hP_eq, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), hgw0, hgw2, hth]
      norm_num
    have hH1 : inclExclMatrix (ZMod 2) c 2 P 1 (energy c - 1) a1 b1 = 1 := by
      simp only [inclExclMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hfam1,
        Finset.sum_singleton, hP1]
      simp [gateAndMatrix, htau0]
    have hH2 : inclExclMatrix (ZMod 2) c 2 P 2 (energy c - 1) a1 b1 = 1 := by
      simp only [inclExclMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hfam2,
        Finset.sum_singleton, hP2]
      simp [gateAndMatrix, htau2]
    have hrhs : hadamardProd (Finset.Icc 1 (c.program.depths 2))
        (fun l => inclExclMatrix (ZMod 2) c 2 P l (energy c - 1)) a1 b1 = 1 := by
      rw [hadamardProd_apply, hdepth2, show Finset.Icc 1 2 = {1, 2} by decide,
        Finset.prod_pair (by decide : 1 ≠ 2), hH1, hH2, mul_one]
    rw [hlhs, hrhs] at hentry
    exact zero_ne_one hentry

/-! ### Rank Bounds for `M_P`, `M_C`, Theorem 1 (`thm:Intro`), and Corollaries 1–2 -/

/-- `gateAndMatrix` coincides with `thresholdAndMatrix` on the image set of threshold functions. -/
private theorem rank_gateAndMatrix_le (K : Type*) [Field K] {n w : ℕ}
    (c : ThresholdCircuit n) (hw : HasIntWeightsLe c.program w)
    (P S : Finset (Fin c.size)) :
    (gateAndMatrix K c P S).rank ≤ (2 * n * w + 1) ^ S.card := by
  classical
  let T := S.image (gateThresholdFunc c P)
  have hEq : gateAndMatrix K c P S = thresholdAndMatrix K T := by
    ext a b
    simp only [gateAndMatrix, thresholdAndMatrix, Matrix.of_apply, T, Finset.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  have hwT : ∀ τ ∈ T, τ.HasIntXWeightsLe w := by
    intro τ hτ
    rcases Finset.mem_image.mp hτ with ⟨g, _, rfl⟩
    intro i
    exact hw.inputWeight_int g ((splitInputs n).symm (.inl i))
  rw [hEq]
  exact (rank_thresholdAndMatrix_le K T hwT).trans
    (Nat.pow_le_pow_right (by omega) Finset.card_image_le)

/-- Cardinality of subsets of size at most `k` of a finset `A` of size `≤ s`. -/
private theorem card_powerset_filter_card_le {α : Type*}
    (A : Finset α) (k s : ℕ) (hA : A.card ≤ s) :
    (A.powerset.filter fun S => S.card ≤ k).card ≤ ∑ j ∈ Finset.range (k + 1), s.choose j := by
  classical
  have hbi : A.powerset.filter (fun S => S.card ≤ k) =
      (Finset.range (k + 1)).biUnion fun j => A.powersetCard j := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hS, hc⟩ => ⟨S.card, Nat.lt_succ_of_le hc, hS, rfl⟩,
      fun ⟨j, hj, hS, hc⟩ => ⟨hS, hc ▸ Nat.lt_succ_iff.mp hj⟩⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.card_powersetCard]
    exact Nat.choose_le_choose j hA
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun S hSi hSj => ?_
    exact hij ((Finset.mem_powersetCard.mp hSi).2.symm.trans (Finset.mem_powersetCard.mp hSj).2)

/-- For `2 ≤ s < e` and `10 ≤ e`, `2 * 6 ^ s ≤ s ^ e`. -/
private theorem two_mul_six_pow_le_pow {s e : ℕ} (hs : 2 ≤ s) (hse : s < e) (he : 10 ≤ e) :
    2 * 6 ^ s ≤ s ^ e := by
  by_cases h6 : 6 ≤ s
  · have h1 : 2 * 6 ^ s ≤ 6 ^ (s + 1) := by
      rw [pow_succ']
      omega
    have h2 : 6 ^ (s + 1) ≤ s ^ (s + 1) := Nat.pow_le_pow_left h6 (s + 1)
    have h3 : s ^ (s + 1) ≤ s ^ e := Nat.pow_le_pow_right (by omega) hse
    exact h1.trans (h2.trans h3)
  · have hs5 : s ≤ 5 := by omega
    have hpow : s ^ 10 ≤ s ^ e := Nat.pow_le_pow_right (by omega) he
    interval_cases s <;> omega

/-- Core multiplicative rank bound over any field `K` (yielding both Theorem 1 and the `+1` slack
needed for `¬DISJ_n`): for `2 ≤ s, d`, `10 ≤ e`, `1 ≤ w`, `1 ≤ n`, any threshold circuit `c` of
size `≤ s`, depth `≤ d`, energy `≤ e`, weight `≤ w`, and gate output satisfies
`2 * rk_K(M_c) ≤ (s * w * n) ^ (e * d)` (and in particular `rk_K(M_c) ≤ (s * w * n) ^ (e * d)`).
-/
theorem two_mul_rank_circuitCommMatrix_field_le (K : Type*) [Field K] {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n)
    (hout : HasGateOutput c)
    (hsize : c.size ≤ s)
    (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e)
    (hweight : HasIntWeightsLe c.program w) :
    2 * (communicationMatrix K (evalPair c)).rank ≤ (s * w * n) ^ (e * d) := by
  classical
  obtain ⟨gclf, hgclf⟩ := hasGateOutput_iff.mp hout
  set d₀ := c.program.depths gclf with hd₀_def
  have hd₀_pos : 1 ≤ d₀ := c.program.depths_pos gclf
  have hd₀_le : d₀ ≤ d := by
    have hcd : c.depth = d₀ := by
      have h1 := c.depthWith_eq_sup 1
      rw [Circuit.depthWith_one] at h1
      rw [h1]
      simp [hgclf, d₀]
    omega
  -- Decompose `M_c = ∑_{P ∈ 𝒫_1} M_P`.
  have hdecomp : communicationMatrix K (evalPair c) =
      ∑ P ∈ activeReps c gclf, repMatrix K c gclf P := by
    ext a b
    simp only [communicationMatrix_apply, Matrix.sum_apply, repMatrix, Matrix.of_apply]
    by_cases h : evalPair c a b = true
    · simp only [h, ↓reduceIte]
      have hmem : repOf c gclf a b ∈ activeReps c gclf :=
        Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩
      rw [Finset.sum_eq_single (repOf c gclf a b)]
      · simp
      · intro P _ hne
        simp [Ne.symm hne]
      · intro hnmem
        exact absurd hmem hnmem
    · simp only [h]
      symm
      apply Finset.sum_eq_zero
      intro P hP
      have hgclf_in : gclf ∈ P := (mem_activeReps_props c hgclf hP).2.1
      have hgclf_not : gclf ∉ repOf c gclf a b := by
        intro hmem
        have hev : evalPair c a b = true := by
          rw [evalPair_of_output_eq_gate hgclf]
          exact (Finset.mem_filter.mp hmem).2
        exact h hev
      have hne : repOf c gclf a b ≠ P := fun heq => hgclf_not (heq ▸ hgclf_in)
      simp [hne]
  -- Top-level matrix at `l = d₀` has rank at most `2 * n * w + 1`.
  have htop_rank : ∀ P ∈ activeReps c gclf,
      (inclExclMatrix K c gclf P d₀ e).rank ≤ 2 * n * w + 1 := by
    intro P hP
    obtain ⟨_, hgclf_in, _⟩ := mem_activeReps_props c hgclf hP
    have hGd₀ : levelGates c gclf d₀ = {gclf} := by
      ext g
      simp only [levelGates, relevantGates, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hlt | rfl, hdep⟩
        · exact absurd hdep (ne_of_lt hlt)
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, rfl⟩
    have hPd₀ : repAtLevel c P d₀ = {gclf} := by
      ext g
      have hPsub := (mem_activeReps_props c hgclf hP).1
      simp only [repAtLevel, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hgP, hdep⟩
        have hgGd₀ : g ∈ levelGates c gclf d₀ := Finset.mem_filter.mpr ⟨hPsub hgP, hdep⟩
        rwa [hGd₀, Finset.mem_singleton] at hgGd₀
      · rintro rfl
        exact ⟨hgclf_in, rfl⟩
    have hfam_top : inclExclFamily c gclf P d₀ e = {{gclf}} := by
      ext S
      simp only [inclExclFamily, hGd₀, hPd₀, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2, _⟩
        exact Finset.Subset.antisymm h1 h2
      · rintro rfl
        exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, by simp; omega⟩
    rw [inclExclMatrix, hfam_top, Finset.sum_singleton, hPd₀]
    simp only [Finset.card_singleton, Nat.sub_self, pow_zero, one_smul]
    simpa only [Finset.card_singleton, pow_one] using rank_gateAndMatrix_le K c hweight P {gclf}
  -- General rank bound for any level `l < d₀`.
  have hlow_rank : ∀ (P : Finset (Fin c.size)) (l : ℕ) (B : ℕ) (r : ℕ),
      (inclExclFamily c gclf P l e).card ≤ B →
      (∀ S ∈ inclExclFamily c gclf P l e, S.card ≤ r) →
      (inclExclMatrix K c gclf P l e).rank ≤ B * (2 * n * w + 1) ^ r := by
    intro P l B r hB hr
    calc
      (inclExclMatrix K c gclf P l e).rank
          ≤ ∑ S ∈ inclExclFamily c gclf P l e,
              ((-1 : K) ^ (S.card - (repAtLevel c P l).card) • gateAndMatrix K c P S).rank :=
            rank_sum_le _ _
      _ ≤ ∑ S ∈ inclExclFamily c gclf P l e, (gateAndMatrix K c P S).rank :=
            Finset.sum_le_sum fun _ _ => Matrix.rank_smul_le _ _
      _ ≤ ∑ S ∈ inclExclFamily c gclf P l e, (2 * n * w + 1) ^ r := by
            refine Finset.sum_le_sum fun S hS => ?_
            exact (rank_gateAndMatrix_le K c hweight P S).trans
              (Nat.pow_le_pow_right (by omega) (hr S hS))
      _ = (inclExclFamily c gclf P l e).card * (2 * n * w + 1) ^ r := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ B * (2 * n * w + 1) ^ r := Nat.mul_le_mul_right _ hB
  -- Combine levels via Claim 2 and Fact 1(ii).
  have hrep_rank : ∀ (B r : ℕ),
      (∀ P ∈ activeReps c gclf, ∀ l ∈ Finset.Icc 1 (d₀ - 1),
        (inclExclFamily c gclf P l e).card ≤ B ∧
        ∀ S ∈ inclExclFamily c gclf P l e, S.card ≤ r) →
      ∀ P ∈ activeReps c gclf,
        (repMatrix K c gclf P).rank ≤ (B * (2 * n * w + 1) ^ r) ^ (d₀ - 1) * (2 * n * w + 1) := by
    intro B r hBr P hP
    rw [repMatrix_eq_hadamardProd_inclExcl K c hgclf henergy hP]
    have hsplit : Finset.Icc 1 d₀ = insert d₀ (Finset.Icc 1 (d₀ - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : d₀ ∉ Finset.Icc 1 (d₀ - 1) := by
      simp only [Finset.mem_Icc]
      omega
    calc
      (hadamardProd (Finset.Icc 1 d₀) (fun l => inclExclMatrix K c gclf P l e)).rank
          ≤ ∏ l ∈ Finset.Icc 1 d₀, (inclExclMatrix K c gclf P l e).rank :=
            rank_hadamardProd_le _ _
      _ = (inclExclMatrix K c gclf P d₀ e).rank *
            ∏ l ∈ Finset.Icc 1 (d₀ - 1), (inclExclMatrix K c gclf P l e).rank := by
            rw [hsplit, Finset.prod_insert hnotmem]
      _ ≤ (2 * n * w + 1) * ∏ _l ∈ Finset.Icc 1 (d₀ - 1), (B * (2 * n * w + 1) ^ r) := by
            refine Nat.mul_le_mul (htop_rank P hP) ?_
            refine Finset.prod_le_prod fun l hl => ?_
            exact hlow_rank P l B r (hBr P hP l hl).1 (hBr P hP l hl).2
      _ = (B * (2 * n * w + 1) ^ r) ^ (d₀ - 1) * (2 * n * w + 1) := by
            rw [Finset.prod_const, Nat.card_Icc]
            have hc : d₀ - 1 + 1 - 1 = d₀ - 1 := by omega
            rw [hc, mul_comm]
  -- Now split into `e ≤ s` (binomial-sum bound) vs `s < e` (powerset bound `2 ^ s`).
  have h2nw3 : 2 * n * w + 1 ≤ 3 * n * w := by nlinarith
  have hswn_ge2 : 2 ≤ s * w * n := by nlinarith
  by_cases hes : e ≤ s
  · -- Case 1: `e ≤ s`, use `B = ∑_{k=0}^e C(s, k)` and `r = e`.
    let B := ∑ k ∈ Finset.range (e + 1), s.choose k
    have hact_card : (activeReps c gclf).card ≤ B := by
      have hsub : activeReps c gclf ⊆
          (Finset.univ : Finset (Fin c.size)).powerset.filter fun P => P.card ≤ e := by
        intro P hP
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          (mem_activeReps_props c hgclf hP).2.2.trans henergy⟩
      exact (Finset.card_le_card hsub).trans
        (card_powerset_filter_card_le Finset.univ e s (by simpa using hsize))
    have hBr : ∀ P ∈ activeReps c gclf, ∀ l ∈ Finset.Icc 1 (d₀ - 1),
        (inclExclFamily c gclf P l e).card ≤ B ∧
        ∀ S ∈ inclExclFamily c gclf P l e, S.card ≤ e := by
      intro P _ l _
      refine ⟨?_, fun S hS => (Finset.mem_filter.mp hS).2.2⟩
      have hsub : inclExclFamily c gclf P l e ⊆
          (levelGates c gclf l).powerset.filter fun S => S.card ≤ e := by
        intro S hS
        exact Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hS).1, (Finset.mem_filter.mp hS).2.2⟩
      have hG_le : (levelGates c gclf l).card ≤ s :=
        (Finset.card_le_univ _).trans (by simpa using hsize)
      exact (Finset.card_le_card hsub).trans (card_powerset_filter_card_le _ e s hG_le)
    have hrank_nat : (communicationMatrix K (evalPair c)).rank ≤
        B ^ d₀ * (2 * n * w + 1) ^ (e * (d₀ - 1) + 1) := by
      calc
        (communicationMatrix K (evalPair c)).rank
            = (∑ P ∈ activeReps c gclf, repMatrix K c gclf P).rank := congrArg Matrix.rank hdecomp
        _ ≤ ∑ P ∈ activeReps c gclf, (repMatrix K c gclf P).rank := rank_sum_le _ _
        _ ≤ ∑ _P ∈ activeReps c gclf,
              (B * (2 * n * w + 1) ^ e) ^ (d₀ - 1) * (2 * n * w + 1) :=
            Finset.sum_le_sum fun P hP => hrep_rank B e hBr P hP
        _ = (activeReps c gclf).card *
              ((B * (2 * n * w + 1) ^ e) ^ (d₀ - 1) * (2 * n * w + 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B * ((B * (2 * n * w + 1) ^ e) ^ (d₀ - 1) * (2 * n * w + 1)) :=
            Nat.mul_le_mul_right _ hact_card
        _ = B ^ d₀ * (2 * n * w + 1) ^ (e * (d₀ - 1) + 1) := by
            rw [mul_pow, ← pow_mul, ← mul_assoc, ← mul_assoc, mul_comm B (B ^ (d₀ - 1)),
              ← pow_succ, Nat.sub_add_cancel hd₀_pos, mul_assoc, ← pow_succ]
    -- Real inequality: `B ≤ (exp 1 * s / e) ^ e` and `3 * exp 1 / e ≤ 9 / 10`.
    have hB_real : (B : ℝ) ≤ (Real.exp 1 * s / e) ^ e := by
      simpa only [B, Nat.cast_sum] using Cslib.sum_choose_le_exp_one_mul_div_pow hes
    have hrank_real : (2 : ℝ) * ((communicationMatrix K (evalPair c)).rank : ℝ) ≤
        ((s * w * n : ℕ) : ℝ) ^ (e * d) := by
      have he_pos : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
      have h3e_le : Real.exp 1 * (3 : ℝ) / e ≤ 9 / 10 := by
        rw [div_le_div_iff₀ he_pos (by norm_num : (0 : ℝ) < 10)]
        have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
        have he10 : (10 : ℝ) ≤ e := by exact_mod_cast he
        nlinarith
      have hpow_ratio : (Real.exp 1 * (3 : ℝ) / e) ^ (e * d₀) ≤ (1 : ℝ) / 2 := by
        have hed : 10 ≤ e * d₀ := by nlinarith
        calc
          (Real.exp 1 * (3 : ℝ) / e) ^ (e * d₀)
              ≤ ((9 : ℝ) / 10) ^ (e * d₀) := pow_le_pow_left₀ (by positivity) h3e_le _
          _ ≤ ((9 : ℝ) / 10) ^ 10 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hed
          _ ≤ (1 : ℝ) / 2 := by norm_num
      have h2nw_real : ((2 * n * w + 1 : ℕ) : ℝ) ≤ 3 * (w : ℝ) * (n : ℝ) := by
        have : (2 * n * w + 1 : ℕ) ≤ 3 * w * n := by nlinarith
        exact_mod_cast this
      have h1le_3wn : (1 : ℝ) ≤ 3 * (w : ℝ) * (n : ℝ) := by
        have : (1 : ℕ) ≤ 3 * w * n := by nlinarith
        exact_mod_cast this
      have hexp_le : e * (d₀ - 1) + 1 ≤ e * d₀ := by
        have : e * (d₀ - 1) + e = e * d₀ := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hd₀_pos]
        omega
      have hstep : ((communicationMatrix K (evalPair c)).rank : ℝ) ≤
          (Real.exp 1 * (3 : ℝ) / e) ^ (e * d₀) * ((s * w * n : ℕ) : ℝ) ^ (e * d₀) := by
        calc
          ((communicationMatrix K (evalPair c)).rank : ℝ)
              ≤ (B : ℝ) ^ d₀ * ((2 * n * w + 1 : ℕ) : ℝ) ^ (e * (d₀ - 1) + 1) := by
                exact_mod_cast hrank_nat
          _ ≤ ((Real.exp 1 * s / e) ^ e) ^ d₀ * (3 * (w : ℝ) * (n : ℝ)) ^ (e * d₀) := by
                refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg B) hB_real d₀) ?_
                  (by positivity) (by positivity)
                calc
                  ((2 * n * w + 1 : ℕ) : ℝ) ^ (e * (d₀ - 1) + 1)
                      ≤ (3 * (w : ℝ) * (n : ℝ)) ^ (e * (d₀ - 1) + 1) :=
                        pow_le_pow_left₀ (Nat.cast_nonneg _) h2nw_real _
                  _ ≤ (3 * (w : ℝ) * (n : ℝ)) ^ (e * d₀) :=
                        pow_le_pow_right₀ h1le_3wn hexp_le
          _ = (Real.exp 1 * (3 : ℝ) / e) ^ (e * d₀) * ((s * w * n : ℕ) : ℝ) ^ (e * d₀) := by
                rw [← pow_mul, ← mul_pow]
                push_cast
                ring
      have hmono_d : ((s * w * n : ℕ) : ℝ) ^ (e * d₀) ≤ ((s * w * n : ℕ) : ℝ) ^ (e * d) := by
        refine pow_le_pow_right₀ ?_ (Nat.mul_le_mul_left e hd₀_le)
        exact_mod_cast (show 1 ≤ s * w * n by omega)
      calc
        (2 : ℝ) * ((communicationMatrix K (evalPair c)).rank : ℝ)
            ≤ 2 * ((Real.exp 1 * (3 : ℝ) / e) ^ (e * d₀) * ((s * w * n : ℕ) : ℝ) ^ (e * d₀)) :=
              mul_le_mul_of_nonneg_left hstep (by norm_num)
        _ ≤ 2 * ((1 / 2 : ℝ) * ((s * w * n : ℕ) : ℝ) ^ (e * d₀)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hpow_ratio (by positivity)) (by norm_num)
        _ = ((s * w * n : ℕ) : ℝ) ^ (e * d₀) := by ring
        _ ≤ ((s * w * n : ℕ) : ℝ) ^ (e * d) := hmono_d
    exact_mod_cast hrank_real
  · -- Case 2: `s < e`, use `B = 2 ^ s` and `r = s`.
    have hse : s < e := by omega
    let B := 2 ^ s
    have hact_card : (activeReps c gclf).card ≤ B := by
      calc
        (activeReps c gclf).card ≤ Fintype.card (Finset (Fin c.size)) :=
          Finset.card_le_univ _
        _ = 2 ^ c.size := by rw [Fintype.card_finset, Fintype.card_fin]
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hsize
    have hBr : ∀ P ∈ activeReps c gclf, ∀ l ∈ Finset.Icc 1 (d₀ - 1),
        (inclExclFamily c gclf P l e).card ≤ B ∧
        ∀ S ∈ inclExclFamily c gclf P l e, S.card ≤ s := by
      intro P _ l _
      refine ⟨?_, fun S _ => (Finset.card_le_univ S).trans (by simpa using hsize)⟩
      calc
        (inclExclFamily c gclf P l e).card ≤ Fintype.card (Finset (Fin c.size)) :=
          Finset.card_le_univ _
        _ = 2 ^ c.size := by rw [Fintype.card_finset, Fintype.card_fin]
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hsize
    have hexp_le : s * (d₀ - 1) + 1 ≤ s * d₀ := by
      have : s * (d₀ - 1) + s = s * d₀ := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel hd₀_pos]
      omega
    have hrank_nat : (communicationMatrix K (evalPair c)).rank ≤
        (2 ^ s) ^ d₀ * (3 * w * n) ^ (s * d₀) := by
      calc
        (communicationMatrix K (evalPair c)).rank
            = (∑ P ∈ activeReps c gclf, repMatrix K c gclf P).rank := congrArg Matrix.rank hdecomp
        _ ≤ ∑ P ∈ activeReps c gclf, (repMatrix K c gclf P).rank := rank_sum_le _ _
        _ ≤ ∑ _P ∈ activeReps c gclf,
              (B * (2 * n * w + 1) ^ s) ^ (d₀ - 1) * (2 * n * w + 1) :=
            Finset.sum_le_sum fun P hP => hrep_rank B s hBr P hP
        _ = (activeReps c gclf).card *
              ((B * (2 * n * w + 1) ^ s) ^ (d₀ - 1) * (2 * n * w + 1)) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ B * ((B * (2 * n * w + 1) ^ s) ^ (d₀ - 1) * (2 * n * w + 1)) :=
            Nat.mul_le_mul_right _ hact_card
        _ = B ^ d₀ * (2 * n * w + 1) ^ (s * (d₀ - 1) + 1) := by
            rw [mul_pow, ← mul_assoc, ← mul_assoc, mul_comm B (B ^ (d₀ - 1)),
              ← pow_succ, Nat.sub_add_cancel hd₀_pos, mul_assoc]
            congr 1
            rw [← pow_mul, ← pow_succ]
        _ ≤ (2 ^ s) ^ d₀ * (3 * w * n) ^ (s * d₀) := by
            refine Nat.mul_le_mul_left _ ?_
            exact (Nat.pow_le_pow_left (by nlinarith : 2 * n * w + 1 ≤ 3 * w * n) _).trans
              (Nat.pow_le_pow_right (by nlinarith) hexp_le)
    have h2six : 2 * 6 ^ s ≤ s ^ e := two_mul_six_pow_le_pow hs hse he
    have hwn_le : (w * n) ^ s ≤ (w * n) ^ e :=
      Nat.pow_le_pow_right (by nlinarith) hse.le
    calc
      2 * (communicationMatrix K (evalPair c)).rank
          ≤ 2 * ((2 ^ s) ^ d₀ * (3 * w * n) ^ (s * d₀)) := Nat.mul_le_mul_left 2 hrank_nat
      _ = 2 * ((6 ^ s * (w * n) ^ s) ^ d₀) := by
            congr 1
            have hlhs : (2 ^ s) ^ d₀ * (3 * w * n) ^ (s * d₀) =
                2 ^ (s * d₀) * 3 ^ (s * d₀) * w ^ (s * d₀) * n ^ (s * d₀) := by
              rw [← pow_mul, mul_pow, mul_pow]
              ring
            have hrhs : (6 ^ s * (w * n) ^ s) ^ d₀ =
                2 ^ (s * d₀) * 3 ^ (s * d₀) * w ^ (s * d₀) * n ^ (s * d₀) := by
              rw [show (6 : ℕ) = 2 * 3 by rfl, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
                ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
              ring
            rw [hlhs, hrhs]
      _ ≤ 2 * ((6 ^ s * (w * n) ^ s) ^ d) :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by positivity) hd₀_le)
      _ ≤ (2 * 6 ^ s) ^ d * ((w * n) ^ s) ^ d := by
            rw [mul_pow, ← mul_assoc]
            refine Nat.mul_le_mul_right _ ?_
            have h2d : 2 ≤ 2 ^ d := by
              calc 2 = 2 ^ 1 := (pow_one 2).symm
                _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
            rw [mul_pow]
            exact Nat.mul_le_mul_right _ h2d
      _ ≤ (s ^ e) ^ d * ((w * n) ^ e) ^ d :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h2six d) (Nat.pow_le_pow_left hwn_le d)
      _ = (s * w * n) ^ (e * d) := by
            rw [← pow_mul, ← pow_mul, ← mul_pow, mul_assoc]

/-- Multiplicative rank bound over `ZMod 2`: `rk(M_C) ≤ (s * w * n) ^ (e * d)`. -/
theorem rank_circuitCommMatrix_le {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w) :
    (circuitCommMatrix c).rank ≤ (s * w * n) ^ (e * d) := by
  have h2 := two_mul_rank_circuitCommMatrix_field_le (ZMod 2) hn hs hd he hw c hout hsize hdepth
    henergy hweight
  change 2 * (circuitCommMatrix c).rank ≤ (s * w * n) ^ (e * d) at h2
  omega

/-- **Theorem 1 (`thm:Intro`, `disj.tex:118-123`)**: for any integers `2 ≤ s, d`, `10 ≤ e`,
`1 ≤ w`, `1 ≤ n`, if a threshold circuit `C` of size `≤ s`, depth `≤ d`, energy `≤ e`, and weight
`≤ w` computes a Boolean function of `2n` variables, then
`log₂(rk(M_C)) ≤ e * d * (log₂ s + log₂ w + log₂ n)`. -/
theorem log_rank_circuitCommMatrix_le {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w) :
    Real.logb 2 ((circuitCommMatrix c).rank : ℝ) ≤
      (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1s : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have h1w : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hr0 : (circuitCommMatrix c).rank = 0
  · rw [hr0, Nat.cast_zero, Real.logb_zero]
    have hls : 0 ≤ Real.logb 2 (s : ℝ) := Real.logb_nonneg (by norm_num) h1s
    have hlw : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) h1w
    have hln : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) h1n
    positivity
  · have hr_pos : (0 : ℝ) < ((circuitCommMatrix c).rank : ℝ) :=
      by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hle_real : ((circuitCommMatrix c).rank : ℝ) ≤
        ((s : ℝ) * (w : ℝ) * (n : ℝ)) ^ (e * d) := by
      exact_mod_cast rank_circuitCommMatrix_le hn hs hd he hw c hout hsize hdepth henergy hweight
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hr_pos hle_real
    rw [Real.logb_pow, Real.logb_mul (mul_pos hs_pos hw_pos).ne' hn_pos.ne',
      Real.logb_mul hs_pos.ne' hw_pos.ne', Nat.cast_mul] at hlog
    exact hlog

/-- **Theorem 1 restated (`thm:LB_size`, `disj.tex:400-405`)**: the same rank bound stated with
`11 ≤ e`. -/
theorem thm_LB_size {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 11 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w) :
    Real.logb 2 ((circuitCommMatrix c).rank : ℝ) ≤
      (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) :=
  log_rank_circuitCommMatrix_le hn hs hd (by omega) hw c hout hsize hdepth henergy hweight

/-- Helper deducing both the logarithmic bound `n ≤ e * d * (log₂ s + log₂ w + log₂ n)` and the
explicit size lower bound `2 ^ (n / (e * d)) / (n * w) ≤ s` from `2 ^ n ≤ (s * w * n) ^ (e * d)`.
-/
private theorem cor_bounds_of_two_pow_le {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (h : 2 ^ n ≤ (s * w * n) ^ (e * d)) :
    (n : ℝ) ≤
        (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hed_pos : (0 : ℝ) < (e : ℝ) * (d : ℝ) := by positivity
  have hreal : (2 : ℝ) ^ n ≤ ((s : ℝ) * (w : ℝ) * (n : ℝ)) ^ (e * d) := by exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hreal
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
    Real.logb_pow, Real.logb_mul (mul_pos hs_pos hw_pos).ne' hn_pos.ne',
    Real.logb_mul hs_pos.ne' hw_pos.ne', Nat.cast_mul] at hlog
  refine ⟨hlog, ?_⟩
  have hdiv : (n : ℝ) / ((e : ℝ) * (d : ℝ)) ≤
      Real.logb 2 ((s : ℝ) * (w : ℝ) * (n : ℝ)) := by
    rw [Real.logb_mul (mul_pos hs_pos hw_pos).ne' hn_pos.ne',
      Real.logb_mul hs_pos.ne' hw_pos.ne', div_le_iff₀ hed_pos]
    linarith
  have hrpow : (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) ≤ (s : ℝ) * (w : ℝ) * (n : ℝ) :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by positivity)).mp hdiv
  rw [div_le_iff₀ (mul_pos hn_pos hw_pos)]
  linarith

/-- **Corollary 1 (`cor:LB_conj`, `disj.tex:541-547`)** for `CD_n` (`disj.tex:126`). -/
theorem cor_LB_conj {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w)
    (hcomp : Computes c (cd n)) :
    (n : ℝ) ≤
        (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hrank : (circuitCommMatrix c).rank = 2 ^ n := by
    rw [circuitCommMatrix_eq_of_computes hcomp, rank_cd]
  have hle := rank_circuitCommMatrix_le hn hs hd he hw c hout hsize hdepth henergy hweight
  rw [hrank] at hle
  exact cor_bounds_of_two_pow_le hn hs hd he hw hle

/-- **Corollary 1** for `DISJ_n` (`disj.tex:370`). -/
theorem cor_LB_disj {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w)
    (hcomp : Computes c (disj n)) :
    (n : ℝ) ≤
        (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hrank : (circuitCommMatrix c).rank = 2 ^ n := by
    rw [circuitCommMatrix_eq_of_computes hcomp, rank_disj]
  have hle := rank_circuitCommMatrix_le hn hs hd he hw c hout hsize hdepth henergy hweight
  rw [hrank] at hle
  exact cor_bounds_of_two_pow_le hn hs hd he hw hle

/-- **Corollary 1** for the Boolean complement `¬DISJ_n(x, y) = ⋁_{i=1}^n (x_i ∧ y_i)`
(`disj.tex:128,820`), whose communication matrix has rank `2 ^ n - 1`: the factor-of-2 margin in
`two_mul_rank_circuitCommMatrix_field_le` yields the exact same bound
`2 ^ n ≤ (s * w * n) ^ (e * d)`. -/
theorem cor_LB_coincidence {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w)
    (hcomp : Computes c (coincidence n)) :
    (n : ℝ) ≤
        (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hrank : (circuitCommMatrix c).rank = 2 ^ n - 1 := by
    rw [circuitCommMatrix_eq_of_computes hcomp, rank_coincidence]
  have h2 := two_mul_rank_circuitCommMatrix_field_le (ZMod 2) hn hs hd he hw c hout hsize hdepth
    henergy hweight
  change 2 * (circuitCommMatrix c).rank ≤ (s * w * n) ^ (e * d) at h2
  rw [hrank] at h2
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  have hle : 2 ^ n ≤ (s * w * n) ^ (e * d) := by omega
  exact cor_bounds_of_two_pow_le hn hs hd he hw hle

/-- **Corollary 2 (`cor:LB_eq`, `disj.tex:555-561`)**: lower bound for `EQ_n`. -/
theorem cor_LB_eq {n s d e w : ℕ}
    (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 2 ≤ d) (he : 10 ≤ e) (hw : 1 ≤ w)
    (c : ThresholdCircuit n) (hout : HasGateOutput c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : energy c ≤ e) (hweight : HasIntWeightsLe c.program w)
    (hcomp : Computes c (eqFun n)) :
    (n : ℝ) ≤
        (e : ℝ) * (d : ℝ) * (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ∧
      (2 : ℝ) ^ ((n : ℝ) / ((e : ℝ) * (d : ℝ))) / ((n : ℝ) * (w : ℝ)) ≤ (s : ℝ) := by
  have hrank : (circuitCommMatrix c).rank = 2 ^ n := by
    rw [circuitCommMatrix_eq_of_computes hcomp, rank_eqFun]
  have hle := rank_circuitCommMatrix_le hn hs hd he hw c hout hsize hdepth henergy hweight
  rw [hrank] at hle
  exact cor_bounds_of_two_pow_le hn hs hd he hw hle

end Papers.arxiv_2107_00223
