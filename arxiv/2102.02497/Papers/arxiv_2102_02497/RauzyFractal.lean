module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mélodie Andrieu, "A Rauzy fractal unbounded
   in all directions of the plane", arXiv:2102.02497v2 (arXiv:2102.02497),
   https://arxiv.org/abs/2102.02497, DOI: https://doi.org/10.5802/crmath.162. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2102_02497.FactorDifferences
public import Papers.arxiv_2102_02497.Frequencies

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Oblique Projections, Rauzy Fractals, and Directional Unboundedness

This module formalizes the geometric carriers and preliminary equivalences from Mélodie Andrieu,
*"A Rauzy fractal unbounded in all directions of the plane"* (`arXiv:2102.02497v2`,
`Arxiv_Rauzy_fractalv2.tex`, under standard Lean axioms,
Sections 3 and 4):

1. Equivalence between finite word imbalance (`imbalance w < ⊤`) and boundedness of the prefix
   discrepancy function (`BddAbove (Set.range (discrepancy w))`) for words admitting letter
   frequencies (`imbalance_lt_top_iff_bddAbove_discrepancy`).
2. Canonical Euclidean embeddings `intVecEuclidean`, `abelianizeEuclidean`, and `freqVecEuclidean`
   into `EuclideanSpace ℝ (Fin d)`, the zero-sum hyperplane `diagSubmodule d` (`diagPlane` at
   `d = 3`), and the direct-sum decomposition `ℝ ∙ f_w ⊕ Δ₀ = ℝ^d`
   (`isCompl_span_freqVecEuclidean_diagSubmodule`).
3. The oblique projection `obliqueProj w` onto `Δ₀` parallel to `f_w` (bridged to
   `Submodule.projection` via `obliqueProj_toLinearMap_eq_projection`), the Rauzy fractal
   `rauzyFractal w`, and the equivalence between infinite imbalance and unboundedness of the Rauzy
   fractal (`imbalance_eq_top_iff_not_isBounded_rauzyFractal`).
4. Directional unboundedness `IsUnboundedInAllDirectionsOfPlane` /
   `IsUnboundedInAllDirectionsOfDiagPlane`, its equivalences with parallel-strip non-containment
   and unbounded distance to every affine line in the plane, and invariance under replacing `Δ₀` by
   any plane complementary to `ℝ ∙ f_w` (`isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff`).

## Main declarations

- `imbalance_lt_top_iff_bddAbove_discrepancy`, `imbalance_eq_top_iff_not_bddAbove_discrepancy`.
- `intVecEuclidean`, `abelianizeEuclidean`, `freqVecEuclidean`, `diagSubmodule`, `diagPlane`,
  `finrank_diagSubmodule`, `finrank_diagPlane`, `isCompl_span_freqVecEuclidean_diagSubmodule`.
- `obliqueProj`, `obliqueProj_toLinearMap_eq_projection`, `rauzyFractal`,
  `isBounded_rauzyFractal_iff_imbalance_lt_top`, `imbalance_eq_top_iff_not_isBounded_rauzyFractal`.
- `IsUnboundedInAllDirectionsOfPlane`, `IsUnboundedInAllDirectionsOfDiagPlane`,
  `IsNotTrappedBetweenParallelLines`, `isUnboundedInAllDirectionsOfPlane_iff_not_trapped`,
  `isUnboundedInAllDirectionsOfPlane_iff_forall_line_infDist_unbounded`,
  `obliqueProjOn`, `rauzyFractalOn`, `isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff`.

## Source correspondence

Anchored to `Arxiv_Rauzy_fractalv2.tex`:
- Section 3 (``, lines 326–330):
  `imbalance_lt_top_iff_bddAbove_discrepancy`, `diagPlane`, `obliqueProj`, `rauzyFractal`,
  `isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff`.
- Section 4 (``, line 387):
  `isBounded_rauzyFractal_iff_imbalance_lt_top`, `imbalance_eq_top_iff_not_isBounded_rauzyFractal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02497

open scoped RealInnerProductSpace

/-! ### 1. Finite Imbalance iff Bounded Discrepancy -/

section ImbalanceDiscrepancy

private lemma count_infPrefix_mul_sub_bound {α : Type*} [DecidableEq α] {w : ℕ → α} {B : ℕ}
    (hB : ∀ (m : ℕ), ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w m,
      ∀ v ∈ InfiniteWord.oneSidedLanguageOfLength w m, ∀ a : α,
        (abelianize u a - abelianize v a).natAbs ≤ B)
    (n k : ℕ) (a : α) :
    (((List.infPrefix w (k * n)).count a : ℤ) -
      (k : ℤ) * ((List.infPrefix w n).count a : ℤ)).natAbs ≤ k * B := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : List.infPrefix w ((k + 1) * n) =
        List.infPrefix w (k * n) ++ InfiniteWord.infSlice w (k * n) n := by
      rw [Nat.succ_mul, List.infPrefix_add, infSlice_eq_list_infSlice]
    have hu : InfiniteWord.infSlice w (k * n) n ∈ InfiniteWord.oneSidedLanguageOfLength w n :=
      InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr ⟨k * n, rfl⟩
    have hv : List.infPrefix w n ∈ InfiniteWord.oneSidedLanguageOfLength w n :=
      InfiniteWord.mem_oneSidedLanguageOfLength_iff.mpr
        ⟨0, by rw [infSlice_eq_list_infSlice, List.infSlice_zero_left]⟩
    have hstep := hB n _ hu _ hv a
    simp only [abelianize_apply] at hstep
    rw [hsplit, List.count_append]
    push_cast
    have hrew : (((List.infPrefix w (k * n)).count a : ℤ) +
          ((InfiniteWord.infSlice w (k * n) n).count a : ℤ)) -
          ((k : ℤ) + 1) * ((List.infPrefix w n).count a : ℤ) =
        (((List.infPrefix w (k * n)).count a : ℤ) -
          (k : ℤ) * ((List.infPrefix w n).count a : ℤ)) +
        (((InfiniteWord.infSlice w (k * n) n).count a : ℤ) -
          ((List.infPrefix w n).count a : ℤ)) := by ring
    rw [hrew, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add ih hstep)

/-- Sharp quantitative bound: if `w` admits letter frequencies and `imbalance w ≤ B`, then the
prefix discrepancy satisfies `discrepancy w n ≤ B` for every `n : ℕ`. -/
theorem discrepancy_le_of_imbalance_le {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {w : ℕ → α} (hw : AdmitsLetterFrequencies w) {B : ℕ} (hB : imbalance w ≤ (B : ℕ∞))
    (n : ℕ) : discrepancy w n ≤ (B : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Nat.cast_nonneg B]
  · rw [discrepancy_le_iff]
    intro a
    have hB_fac : ∀ (m : ℕ), ∀ u ∈ InfiniteWord.oneSidedLanguageOfLength w m,
        ∀ v ∈ InfiniteWord.oneSidedLanguageOfLength w m, ∀ b : α,
          (abelianize u b - abelianize v b).natAbs ≤ B := fun m u hu v hv b ↦
      Nat.cast_le.mp ((imbalance_le_iff.mp hB) m u hu v hv b)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hf : Filter.Tendsto (fun k : ℕ ↦
        ((List.infPrefix w (k * n)).count a : ℝ) / ((k * n : ℕ) : ℝ))
        Filter.atTop (nhds (letterFreqVec w a)) :=
      (hw.hasLetterFrequencies_letterFreqVec a).comp
        (Filter.tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun k hk ↦ hk.trans (Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hn))⟩)
    have hdist_tendsto : Filter.Tendsto (fun k : ℕ ↦
        |((List.infPrefix w (k * n)).count a : ℝ) / ((k * n : ℕ) : ℝ) -
          ((List.infPrefix w n).count a : ℝ) / (n : ℝ)|)
        Filter.atTop (nhds |letterFreqVec w a - ((List.infPrefix w n).count a : ℝ) / (n : ℝ)|) :=
      (hf.sub tendsto_const_nhds).abs
    have hev : ∀ᶠ k : ℕ in Filter.atTop,
        |((List.infPrefix w (k * n)).count a : ℝ) / ((k * n : ℕ) : ℝ) -
          ((List.infPrefix w n).count a : ℝ) / (n : ℝ)| ≤ (B : ℝ) / (n : ℝ) := by
      refine (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have hkn_pos : (0 : ℝ) < (k : ℝ) * (n : ℝ) := mul_pos hk_pos hn_pos
      have hnat := count_infPrefix_mul_sub_bound hB_fac n k a
      have hreal : |((List.infPrefix w (k * n)).count a : ℝ) -
          (k : ℝ) * ((List.infPrefix w n).count a : ℝ)| ≤ (k : ℝ) * (B : ℝ) := by
        have hcast : ((Int.natAbs (((List.infPrefix w (k * n)).count a : ℤ) -
            (k : ℤ) * ((List.infPrefix w n).count a : ℤ)) : ℕ) : ℝ) ≤ ((k * B : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
        simpa [Int.cast_abs] using hcast
      have hdiv : ((List.infPrefix w (k * n)).count a : ℝ) / ((k * n : ℕ) : ℝ) -
          ((List.infPrefix w n).count a : ℝ) / (n : ℝ) =
          (((List.infPrefix w (k * n)).count a : ℝ) -
            (k : ℝ) * ((List.infPrefix w n).count a : ℝ)) / ((k : ℝ) * (n : ℝ)) := by
        rw [Nat.cast_mul]
        field_simp [hk_pos.ne', hn_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hkn_pos, div_le_div_iff₀ hkn_pos hn_pos]
      nlinarith
    have hlim_le : |letterFreqVec w a - ((List.infPrefix w n).count a : ℝ) / (n : ℝ)| ≤
        (B : ℝ) / (n : ℝ) := le_of_tendsto hdist_tendsto hev
    have hmul := mul_le_mul_of_nonneg_right hlim_le hn_pos.le
    rw [div_mul_cancel₀ _ hn_pos.ne'] at hmul
    have hrew : |((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| =
        |letterFreqVec w a - ((List.infPrefix w n).count a : ℝ) / (n : ℝ)| * (n : ℝ) := by
      have hid : ((List.infPrefix w n).count a : ℝ) - (n : ℝ) * letterFreqVec w a =
          -(letterFreqVec w a - ((List.infPrefix w n).count a : ℝ) / (n : ℝ)) * (n : ℝ) := by
        field_simp [hn_pos.ne']
        ring
      rw [hid, abs_mul, abs_neg, abs_of_pos hn_pos]
    rwa [hrew]

/-- If `discrepancy w` is bounded above on a finite nonempty alphabet, then `imbalance w < ⊤`. -/
theorem imbalance_lt_top_of_bddAbove_discrepancy {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {w : ℕ → α} (hbdd : BddAbove (Set.range (discrepancy w))) :
    imbalance w < ⊤ := by
  obtain ⟨C, hC⟩ := hbdd
  have hC0 : 0 ≤ C := (discrepancy_nonneg w 0).trans (hC ⟨0, rfl⟩)
  obtain ⟨B, hB⟩ := exists_nat_ge (4 * C)
  rw [imbalance_lt_top_iff]
  refine ⟨B, fun n u hu v hv a ↦ ?_⟩
  obtain ⟨i, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hu
  obtain ⟨j, rfl⟩ := InfiniteWord.mem_oneSidedLanguageOfLength_iff.mp hv
  have hslice_cnt : ∀ k : ℕ, ((InfiniteWord.infSlice w k n).count a : ℝ) -
      (n : ℝ) * letterFreqVec w a =
      (((List.infPrefix w (k + n)).count a : ℝ) - ((k + n : ℕ) : ℝ) * letterFreqVec w a) -
      (((List.infPrefix w k).count a : ℝ) - (k : ℝ) * letterFreqVec w a) := fun k ↦ by
    have happ : List.infPrefix w (k + n) = List.infPrefix w k ++ InfiniteWord.infSlice w k n := by
      rw [List.infPrefix_add, infSlice_eq_list_infSlice]
    rw [happ, List.count_append, Nat.cast_add, Nat.cast_add]
    ring
  have hi_err : |((InfiniteWord.infSlice w i n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| ≤
      2 * C := by
    rw [hslice_cnt i]
    have h1 := (abs_count_sub_le_discrepancy w (i + n) a).trans (hC ⟨i + n, rfl⟩)
    have h2 := (abs_count_sub_le_discrepancy w i a).trans (hC ⟨i, rfl⟩)
    linarith [abs_sub ((List.infPrefix w (i + n)).count a - ↑(i + n) * letterFreqVec w a)
      ((List.infPrefix w i).count a - ↑i * letterFreqVec w a)]
  have hj_err : |((InfiniteWord.infSlice w j n).count a : ℝ) - (n : ℝ) * letterFreqVec w a| ≤
      2 * C := by
    rw [hslice_cnt j]
    have h1 := (abs_count_sub_le_discrepancy w (j + n) a).trans (hC ⟨j + n, rfl⟩)
    have h2 := (abs_count_sub_le_discrepancy w j a).trans (hC ⟨j, rfl⟩)
    linarith [abs_sub ((List.infPrefix w (j + n)).count a - ↑(j + n) * letterFreqVec w a)
      ((List.infPrefix w j).count a - ↑j * letterFreqVec w a)]
  have hdiff_real : |((InfiniteWord.infSlice w i n).count a : ℝ) -
      ((InfiniteWord.infSlice w j n).count a : ℝ)| ≤ (B : ℝ) := by
    have hrew : ((InfiniteWord.infSlice w i n).count a : ℝ) -
        ((InfiniteWord.infSlice w j n).count a : ℝ) =
        (((InfiniteWord.infSlice w i n).count a : ℝ) - (n : ℝ) * letterFreqVec w a) -
        (((InfiniteWord.infSlice w j n).count a : ℝ) - (n : ℝ) * letterFreqVec w a) := by ring
    rw [hrew]
    exact (abs_sub _ _).trans (by linarith)
  have hcast : ((Int.natAbs (abelianize (InfiniteWord.infSlice w i n) a -
      abelianize (InfiniteWord.infSlice w j n) a) : ℕ) : ℝ) ≤ (B : ℝ) := by
    simpa [abelianize_apply, Int.cast_abs] using hdiff_real
  exact Nat.cast_le.mp hcast

/-- If `w` admits letter frequencies and `imbalance w < ⊤`, then `discrepancy w` is bounded above.
-/
theorem bddAbove_discrepancy_of_imbalance_lt_top {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w) (himb : imbalance w < ⊤) :
    BddAbove (Set.range (discrepancy w)) := by
  obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp himb.ne
  refine ⟨(B : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact discrepancy_le_of_imbalance_le hw hB.symm.le n

/-- For any right-infinite word `w` over a finite nonempty alphabet admitting letter frequencies,
`imbalance w` is finite if and only if its discrepancy function is bounded above. -/
theorem imbalance_lt_top_iff_bddAbove_discrepancy {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w) :
    imbalance w < ⊤ ↔ BddAbove (Set.range (discrepancy w)) :=
  ⟨bddAbove_discrepancy_of_imbalance_lt_top hw, imbalance_lt_top_of_bddAbove_discrepancy⟩

/-- For any right-infinite word `w` over a finite nonempty alphabet admitting letter frequencies,
`imbalance w = ⊤` if and only if its discrepancy function is not bounded above. -/
theorem imbalance_eq_top_iff_not_bddAbove_discrepancy {α : Type*} [Fintype α] [Nonempty α]
    [DecidableEq α] {w : ℕ → α} (hw : AdmitsLetterFrequencies w) :
    imbalance w = ⊤ ↔ ¬ BddAbove (Set.range (discrepancy w)) := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, not_not]
  exact imbalance_lt_top_iff_bddAbove_discrepancy hw

end ImbalanceDiscrepancy

/-! ### 2. Canonical Euclidean Embeddings and the Diagonal Hyperplane `Δ₀` -/

section EuclideanCarriers

/-- Canonical embedding of an integer vector `x : Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)`. -/
def intVecEuclidean {d : ℕ} (x : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (x i : ℝ)

theorem intVecEuclidean_def {d : ℕ} (x : Fin d → ℤ) :
    intVecEuclidean x = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by rfl

@[simp, grind =]
theorem intVecEuclidean_apply {d : ℕ} (x : Fin d → ℤ) (i : Fin d) :
    intVecEuclidean x i = (x i : ℝ) := by rfl

@[simp, grind =]
theorem intVecEuclidean_zero {d : ℕ} : intVecEuclidean (0 : Fin d → ℤ) = 0 := by
  ext i; simp

@[simp, grind =]
theorem intVecEuclidean_add {d : ℕ} (x y : Fin d → ℤ) :
    intVecEuclidean (x + y) = intVecEuclidean x + intVecEuclidean y := by
  ext i; simp

@[simp, grind =]
theorem intVecEuclidean_sub {d : ℕ} (x y : Fin d → ℤ) :
    intVecEuclidean (x - y) = intVecEuclidean x - intVecEuclidean y := by
  ext i; simp

@[simp, grind =]
theorem intVecEuclidean_neg {d : ℕ} (x : Fin d → ℤ) :
    intVecEuclidean (-x) = -intVecEuclidean x := by
  ext i; simp

/-- `intVecEuclidean` is injective. -/
theorem intVecEuclidean_injective {d : ℕ} : Function.Injective (intVecEuclidean (d := d)) := by
  intro x y h
  ext i
  exact Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h)

/-- Euclidean abelianization (Parikh vector) of a finite word `u : List (Fin d)` in
`EuclideanSpace ℝ (Fin d)`. -/
def abelianizeEuclidean {d : ℕ} (u : List (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  intVecEuclidean (abelianize u)

theorem abelianizeEuclidean_def {d : ℕ} (u : List (Fin d)) :
    abelianizeEuclidean u = intVecEuclidean (abelianize u) := by rfl

@[simp, grind =]
theorem abelianizeEuclidean_apply {d : ℕ} (u : List (Fin d)) (i : Fin d) :
    abelianizeEuclidean u i = (u.count i : ℝ) := by
  simp [abelianizeEuclidean_def]

@[simp, grind =]
theorem abelianizeEuclidean_nil {d : ℕ} : abelianizeEuclidean ([] : List (Fin d)) = 0 := by
  ext i; simp

/-- `abelianizeEuclidean` is additive under word concatenation. -/
theorem abelianizeEuclidean_append {d : ℕ} (u v : List (Fin d)) :
    abelianizeEuclidean (u ++ v) = abelianizeEuclidean u + abelianizeEuclidean v := by
  rw [abelianizeEuclidean_def, abelianize_append, intVecEuclidean_add, ← abelianizeEuclidean_def,
    ← abelianizeEuclidean_def]

/-- Coordinate sum of `abelianizeEuclidean u` equals `(u.length : ℝ)`. -/
theorem sum_abelianizeEuclidean {d : ℕ} (u : List (Fin d)) :
    ∑ i : Fin d, abelianizeEuclidean u i = (u.length : ℝ) := by
  have h := congrArg (Int.cast (R := ℝ)) (sum_abelianize_eq_length u)
  simpa only [abelianizeEuclidean_apply, abelianize_apply, Int.cast_sum, Int.cast_natCast] using h

/-- Letter frequency vector of `w : ℕ → Fin d` viewed inside `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def freqVecEuclidean {d : ℕ} (w : ℕ → Fin d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (letterFreqVec w)

theorem freqVecEuclidean_def {d : ℕ} (w : ℕ → Fin d) :
    freqVecEuclidean w = WithLp.toLp 2 (letterFreqVec w) := by rfl

@[simp, grind =]
theorem freqVecEuclidean_apply {d : ℕ} (w : ℕ → Fin d) (i : Fin d) :
    freqVecEuclidean w i = letterFreqVec w i := by rfl

/-- When `w` admits letter frequencies, the coordinates of `freqVecEuclidean w` sum to `1`. -/
theorem sum_freqVecEuclidean_eq_one {d : ℕ} {w : ℕ → Fin d} (hw : AdmitsLetterFrequencies w) :
    ∑ i : Fin d, freqVecEuclidean w i = 1 :=
  hw.hasLetterFrequencies_letterFreqVec.sum_eq_one

/-- Coordinate-sum continuous linear functional `x ↦ ∑ i, x i` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def coordSumCLM (d : ℕ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ i : Fin d, EuclideanSpace.proj i

theorem coordSumCLM_def (d : ℕ) :
    coordSumCLM d = ∑ i : Fin d, EuclideanSpace.proj i := by rfl

@[simp, grind =]
theorem coordSumCLM_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    coordSumCLM d x = ∑ i : Fin d, x i := by
  simp [coordSumCLM_def]

/-- The zero-sum diagonal hyperplane `Δ₀ = {x ∈ ℝ^d | ∑ i, x i = 0}` as an `ℝ`-submodule of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def diagSubmodule (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.ker (coordSumCLM d).toLinearMap

theorem diagSubmodule_def (d : ℕ) :
    diagSubmodule d = LinearMap.ker (coordSumCLM d).toLinearMap := by rfl

@[simp, grind =]
theorem mem_diagSubmodule_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ diagSubmodule d ↔ ∑ i : Fin d, x i = 0 := by
  simp [diagSubmodule_def]

/-- The diagonal plane `Δ₀ : x + y + z = 0` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable abbrev diagPlane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  diagSubmodule 3

/-- Membership in `diagPlane` is `x 0 + x 1 + x 2 = 0`. -/
theorem mem_diagPlane_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ diagPlane ↔ x 0 + x 1 + x 2 = 0 := by
  rw [mem_diagSubmodule_iff, Fin.sum_univ_three]

/-- Any vector `v` with nonzero coordinate sum generates a line complementary to `diagSubmodule d`.
-/
theorem isCompl_span_singleton_diagSubmodule {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hv : ∑ i : Fin d, v i ≠ 0) :
    IsCompl (Submodule.span ℝ {v}) (diagSubmodule d) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨hspan, hker⟩
    rcases Submodule.mem_span_singleton.mp hspan with ⟨c, rfl⟩
    have hker' : ∑ i : Fin d, (c • v) i = 0 := mem_diagSubmodule_iff.mp hker
    have hc : c * ∑ i : Fin d, v i = 0 := by
      simpa [Finset.mul_sum] using hker'
    rcases mul_eq_zero.mp hc with rfl | hsum
    · simp
    · exact absurd hsum hv
  · rw [eq_top_iff]
    intro x _
    let c : ℝ := (∑ i : Fin d, x i) / (∑ i : Fin d, v i)
    have hmem_span : c • v ∈ Submodule.span ℝ {v} :=
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
    have hmem_diag : x - c • v ∈ diagSubmodule d := by
      rw [mem_diagSubmodule_iff]
      have hsum : (∑ i : Fin d, (x - c • v) i) = (∑ i : Fin d, x i) - c * ∑ i : Fin d, v i := by
        simp [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsum]
      dsimp only [c]
      rw [div_mul_cancel₀ _ hv, sub_self]
    have hdecomp : x = c • v + (x - c • v) := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup hmem_span hmem_diag

/-- For `1 ≤ d`, `diagSubmodule d` has dimension `d - 1`. -/
theorem finrank_diagSubmodule {d : ℕ} (hd : 1 ≤ d) :
    Module.finrank ℝ (diagSubmodule d) = d - 1 := by
  let e₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))
  have he₀_sum : ∑ i : Fin d, e₀ i = 1 := by
    change ∑ i : Fin d, (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℝ) : Fin d → ℝ) i = 1
    simp
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    rw [h0] at he₀_sum
    simp at he₀_sum
  have hcompl := isCompl_span_singleton_diagSubmodule (v := e₀) (by rw [he₀_sum]; exact one_ne_zero)
  have htot := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [finrank_span_singleton he₀_ne, finrank_euclideanSpace_fin] at htot
  omega

/-- `diagPlane` has dimension `2` in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem finrank_diagPlane : Module.finrank ℝ diagPlane = 2 :=
  finrank_diagSubmodule (by decide)

/-- Whenever `w : ℕ → Fin d` admits letter frequencies, `ℝ ∙ freqVecEuclidean w` and
`diagSubmodule d` form a direct sum `ℝ ∙ f_w ⊕ Δ₀ = ℝ^d`. -/
theorem isCompl_span_freqVecEuclidean_diagSubmodule {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) :
    IsCompl (Submodule.span ℝ {freqVecEuclidean w}) (diagSubmodule d) :=
  isCompl_span_singleton_diagSubmodule (by rw [sum_freqVecEuclidean_eq_one hw]; exact one_ne_zero)

/-- For any word `w : ℕ → Fin 3` admitting letter frequencies, `ℝ ∙ freqVecEuclidean w ⊕ diagPlane`
is a direct-sum decomposition of `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompl_span_freqVecEuclidean_diagPlane {w : ℕ → Fin 3}
    (hw : AdmitsLetterFrequencies w) :
    IsCompl (Submodule.span ℝ {freqVecEuclidean w}) diagPlane :=
  isCompl_span_freqVecEuclidean_diagSubmodule hw

end EuclideanCarriers

/-! ### 3. Oblique Projection `π_w`, Rauzy Fractal `ℛ_w`, and Boundedness -/

section RauzyFractalDefs

/-- Oblique projection `π_w : ℝ^d → ℝ^d` onto `diagSubmodule d` parallel to `freqVecEuclidean w`
when `w` admits letter frequencies (and `0` otherwise so totalized frequency defaults cannot
produce spurious projections). -/
noncomputable def obliqueProj {d : ℕ} (w : ℕ → Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := by
  classical
  exact if AdmitsLetterFrequencies w then
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
      (coordSumCLM d).smulRight (freqVecEuclidean w)
  else 0

theorem obliqueProj_def {d : ℕ} (w : ℕ → Fin d) :
    obliqueProj w = (by
      classical
      exact if AdmitsLetterFrequencies w then
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (coordSumCLM d).smulRight (freqVecEuclidean w)
      else 0) := by rfl

/-- Explicit evaluation of `obliqueProj w` when `w` admits letter frequencies. -/
theorem obliqueProj_apply_of_admitsLetterFrequencies {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) (x : EuclideanSpace ℝ (Fin d)) :
    obliqueProj w x = x - (∑ i : Fin d, x i) • freqVecEuclidean w := by
  rw [obliqueProj_def]
  split_ifs
  simp

/-- When `w` does not admit letter frequencies, `obliqueProj w = 0`. -/
theorem obliqueProj_of_not_admitsLetterFrequencies {d : ℕ} {w : ℕ → Fin d}
    (hw : ¬ AdmitsLetterFrequencies w) : obliqueProj w = 0 := by
  rw [obliqueProj_def]
  split_ifs
  rfl

/-- Every image `obliqueProj w x` lies in `diagSubmodule d`. -/
theorem obliqueProj_mem_diagSubmodule {d : ℕ} (w : ℕ → Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    obliqueProj w x ∈ diagSubmodule d := by
  by_cases hw : AdmitsLetterFrequencies w
  · rw [obliqueProj_apply_of_admitsLetterFrequencies hw, mem_diagSubmodule_iff]
    have hsum := sum_freqVecEuclidean_eq_one hw
    have hcalc : (∑ i : Fin d, (x - (∑ j : Fin d, x j) • freqVecEuclidean w) i) =
        (∑ i : Fin d, x i) - (∑ j : Fin d, x j) * (∑ i : Fin d, freqVecEuclidean w i) := by
      simp [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hcalc, hsum, mul_one, sub_self]
  · rw [obliqueProj_of_not_admitsLetterFrequencies hw]
    exact Submodule.zero_mem _

/-- When `w` admits letter frequencies, `obliqueProj w` acts as the identity on `diagSubmodule d`.
-/
theorem obliqueProj_eq_self_of_mem_diagSubmodule {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ diagSubmodule d) :
    obliqueProj w x = x := by
  rw [obliqueProj_apply_of_admitsLetterFrequencies hw, mem_diagSubmodule_iff.mp hx, zero_smul,
    sub_zero]

/-- `obliqueProj w` annihilates `freqVecEuclidean w`. -/
@[simp]
theorem obliqueProj_freqVecEuclidean {d : ℕ} (w : ℕ → Fin d) :
    obliqueProj w (freqVecEuclidean w) = 0 := by
  by_cases hw : AdmitsLetterFrequencies w
  · rw [obliqueProj_apply_of_admitsLetterFrequencies hw, sum_freqVecEuclidean_eq_one hw, one_smul,
      sub_self]
  · rw [obliqueProj_of_not_admitsLetterFrequencies hw]
    rfl

/-- When `w` admits letter frequencies, `(obliqueProj w).toLinearMap` coincides with Mathlib's
canonical `Submodule.projection` onto `diagSubmodule d` along `ℝ ∙ freqVecEuclidean w`. -/
theorem obliqueProj_toLinearMap_eq_projection {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) :
    (obliqueProj w).toLinearMap =
      (diagSubmodule d).projection (Submodule.span ℝ {freqVecEuclidean w})
        (isCompl_span_freqVecEuclidean_diagSubmodule hw).symm := by
  refine LinearMap.ext fun x ↦ ?_
  have hcompl := isCompl_span_freqVecEuclidean_diagSubmodule hw
  have hdecomp : x = ((diagSubmodule d).projectionOnto _ hcompl.symm x : EuclideanSpace ℝ (Fin d)) +
      ((Submodule.span ℝ {freqVecEuclidean w}).projectionOnto _ hcompl x :
        EuclideanSpace ℝ (Fin d)) := by
    rw [Submodule.coe_projectionOnto_apply, Submodule.coe_projectionOnto_apply,
      Submodule.projection_add_projection_eq_self]
  have h1 : obliqueProj w
      ((diagSubmodule d).projectionOnto _ hcompl.symm x : EuclideanSpace ℝ (Fin d)) =
      (diagSubmodule d).projection _ hcompl.symm x := by
    rw [Submodule.coe_projectionOnto_apply]
    exact obliqueProj_eq_self_of_mem_diagSubmodule hw
      (Submodule.projection_apply_mem hcompl.symm x)
  have h2 : obliqueProj w
      ((Submodule.span ℝ {freqVecEuclidean w}).projectionOnto _ hcompl x :
        EuclideanSpace ℝ (Fin d)) = 0 := by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((Submodule.span ℝ {freqVecEuclidean w}).projectionOnto _ hcompl x).2
    rw [← hc, map_smul, obliqueProj_freqVecEuclidean, smul_zero]
  change obliqueProj w x = _
  conv_lhs => rw [hdecomp]
  rw [map_add, h1, h2, add_zero]

/-- Coordinate formula for the projected broken-line vertices when `w` admits letter frequencies. -/
theorem obliqueProj_abelianizeEuclidean_infPrefix {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) (k : ℕ) (i : Fin d) :
    obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) i =
      ((List.infPrefix w k).count i : ℝ) - (k : ℝ) * letterFreqVec w i := by
  rw [obliqueProj_apply_of_admitsLetterFrequencies hw, sum_abelianizeEuclidean,
    List.length_infPrefix]
  simp [smul_eq_mul]

/-- The Rauzy fractal `ℛ_w ⊆ Δ₀` of `w : ℕ → Fin d`, defined as the topological closure in
`EuclideanSpace ℝ (Fin d)` of the oblique projections of the abelianized prefixes of `w`. -/
noncomputable def rauzyFractal {d : ℕ} (w : ℕ → Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  closure (Set.range fun k : ℕ ↦ obliqueProj w (abelianizeEuclidean (List.infPrefix w k)))

theorem rauzyFractal_def {d : ℕ} (w : ℕ → Fin d) :
    rauzyFractal w =
      closure (Set.range fun k : ℕ ↦ obliqueProj w (abelianizeEuclidean (List.infPrefix w k))) := by
  rfl

/-- `rauzyFractal w` is a closed set. -/
theorem isClosed_rauzyFractal {d : ℕ} (w : ℕ → Fin d) : IsClosed (rauzyFractal w) :=
  isClosed_closure

/-- Every projected prefix `obliqueProj w (abelianizeEuclidean (List.infPrefix w k))` belongs to
`rauzyFractal w`. -/
theorem obliqueProj_abelianizeEuclidean_infPrefix_mem_rauzyFractal {d : ℕ} (w : ℕ → Fin d)
    (k : ℕ) :
    obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) ∈ rauzyFractal w :=
  subset_closure ⟨k, rfl⟩

/-- `0` always belongs to `rauzyFractal w` (arising from `k = 0`). -/
theorem zero_mem_rauzyFractal {d : ℕ} (w : ℕ → Fin d) : (0 : EuclideanSpace ℝ (Fin d)) ∈
    rauzyFractal w := by
  simpa using obliqueProj_abelianizeEuclidean_infPrefix_mem_rauzyFractal w 0

/-- `rauzyFractal w` is nonempty. -/
theorem rauzyFractal_nonempty {d : ℕ} (w : ℕ → Fin d) : (rauzyFractal w).Nonempty :=
  ⟨0, zero_mem_rauzyFractal w⟩

/-- `rauzyFractal w` is contained in `diagSubmodule d`. -/
theorem rauzyFractal_subset_diagSubmodule {d : ℕ} (w : ℕ → Fin d) :
    rauzyFractal w ⊆ (diagSubmodule d : Set (EuclideanSpace ℝ (Fin d))) := by
  have hclosed : IsClosed (diagSubmodule d : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [diagSubmodule_def]
    exact isClosed_eq (coordSumCLM d).continuous continuous_const
  refine closure_minimal ?_ hclosed
  rintro _ ⟨k, rfl⟩
  exact obliqueProj_mem_diagSubmodule w _

/-- For `w : ℕ → Fin 3`, `rauzyFractal w ⊆ diagPlane`. -/
theorem rauzyFractal_subset_diagPlane (w : ℕ → Fin 3) :
    rauzyFractal w ⊆ (diagPlane : Set (EuclideanSpace ℝ (Fin 3))) :=
  rauzyFractal_subset_diagSubmodule w

/-- When `w` does not admit letter frequencies, `rauzyFractal w = {0}`. -/
theorem rauzyFractal_of_not_admitsLetterFrequencies {d : ℕ} {w : ℕ → Fin d}
    (hw : ¬ AdmitsLetterFrequencies w) : rauzyFractal w = {0} := by
  have hrange : (Set.range fun k : ℕ ↦ obliqueProj w (abelianizeEuclidean (List.infPrefix w k))) =
      {0} := by
    ext x
    simp [obliqueProj_of_not_admitsLetterFrequencies hw]
  rw [rauzyFractal_def, hrange, closure_singleton]

/-- For a word `w : ℕ → Fin d` admitting letter frequencies, `rauzyFractal w` is bounded if and
only if the prefix discrepancy function `discrepancy w` is bounded above. -/
theorem isBounded_rauzyFractal_iff_bddAbove_discrepancy {d : ℕ} [NeZero d] {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) :
    Bornology.IsBounded (rauzyFractal w) ↔ BddAbove (Set.range (discrepancy w)) := by
  rw [rauzyFractal_def, Metric.isBounded_closure_iff, isBounded_iff_forall_norm_le]
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [discrepancy_le_iff]
    intro a
    have hnorm := hC _ ⟨k, rfl⟩
    have hcoord : |obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) a| ≤
        ‖obliqueProj w (abelianizeEuclidean (List.infPrefix w k))‖ := by
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (obliqueProj w (abelianizeEuclidean (List.infPrefix w k))) a
    rw [obliqueProj_abelianizeEuclidean_infPrefix hw] at hcoord
    exact hcoord.trans hnorm
  · rintro ⟨C, hC⟩
    have hC0 : 0 ≤ C := (discrepancy_nonneg w 0).trans (hC ⟨0, rfl⟩)
    refine ⟨Real.sqrt d * C, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hk_disc : discrepancy w k ≤ C := hC ⟨k, rfl⟩
    rw [EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin d,
        ‖obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) i‖ ^ 2 ≤
        (d : ℝ) * C ^ 2 := by
      calc
        ∑ i : Fin d, ‖obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) i‖ ^ 2
          ≤ ∑ _i : Fin d, C ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [Real.norm_eq_abs, obliqueProj_abelianizeEuclidean_infPrefix hw]
            have hi := (abs_count_sub_le_discrepancy w k i).trans hk_disc
            nlinarith [abs_nonneg (((List.infPrefix w k).count i : ℝ) -
              (k : ℝ) * letterFreqVec w i)]
        _ = (d : ℝ) * C ^ 2 := by simp
    calc
      Real.sqrt (∑ i : Fin d,
          ‖obliqueProj w (abelianizeEuclidean (List.infPrefix w k)) i‖ ^ 2)
        ≤ Real.sqrt ((d : ℝ) * C ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt d * C := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq hC0]

/-- A word `w : ℕ → Fin d` admitting letter frequencies has a bounded Rauzy fractal if and only if
its combinatorial imbalance is finite. -/
theorem isBounded_rauzyFractal_iff_imbalance_lt_top {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) :
    Bornology.IsBounded (rauzyFractal w) ↔ imbalance w < ⊤ := by
  have hd : NeZero d := ⟨(Fin.pos (w 0)).ne'⟩
  exact (@isBounded_rauzyFractal_iff_bddAbove_discrepancy d hd w hw).trans
    (@imbalance_lt_top_iff_bddAbove_discrepancy (Fin d) _ ⟨w 0⟩ _ w hw).symm

/-- A word `w : ℕ → Fin d` admitting letter frequencies has infinite imbalance if and only if its
Rauzy fractal is unbounded. -/
theorem imbalance_eq_top_iff_not_isBounded_rauzyFractal {d : ℕ} {w : ℕ → Fin d}
    (hw : AdmitsLetterFrequencies w) :
    imbalance w = ⊤ ↔ ¬ Bornology.IsBounded (rauzyFractal w) := by
  rw [← not_iff_not, ← ne_eq, ← lt_top_iff_ne_top, not_not]
  exact (isBounded_rauzyFractal_iff_imbalance_lt_top hw).symm

/-- Corollary: the Rauzy fractal of `unbalancedArWord` is unbounded. -/
theorem not_isBounded_rauzyFractal_unbalancedArWord :
    ¬ Bornology.IsBounded (rauzyFractal unbalancedArWord) :=
  (imbalance_eq_top_iff_not_isBounded_rauzyFractal
    isArnouxRauzyWord_unbalancedArWord.admitsLetterFrequencies).mp cor_imbalance_eq_top

end RauzyFractalDefs

/-! ### 4. Directional Unboundedness on Planes and Plane-Choice Invariance -/

section DirectionalUnboundedness

/-- A subset `S` of `EuclideanSpace ℝ (Fin 3)` is unbounded in all directions of a plane `P` if
`S ⊆ P` and for every nonzero direction `v ∈ P`, the scalar projections `{⟪x, v⟫ | x ∈ S}` form an
unbounded subset of `ℝ`. -/
def IsUnboundedInAllDirectionsOfPlane (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
    ∀ v ∈ P, v ≠ 0 → ¬ Bornology.IsBounded ((fun x ↦ ⟪x, v⟫) '' S)

theorem isUnboundedInAllDirectionsOfPlane_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsUnboundedInAllDirectionsOfPlane P S =
      (S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ v ∈ P, v ≠ 0 → ¬ Bornology.IsBounded ((fun x ↦ ⟪x, v⟫) '' S)) := by rfl

/-- Specialization of `IsUnboundedInAllDirectionsOfPlane` to the diagonal plane `Δ₀`
(`x + y + z = 0`). -/
abbrev IsUnboundedInAllDirectionsOfDiagPlane (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  IsUnboundedInAllDirectionsOfPlane diagPlane S

/-- Explicit quantifier characterization of `IsUnboundedInAllDirectionsOfPlane`: `S ⊆ P` and for
every nonzero `v ∈ P` and bound `M : ℝ`, some `x ∈ S` satisfies `M < |⟪x, v⟫|`. -/
theorem isUnboundedInAllDirectionsOfPlane_iff_forall_gt_abs_inner
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsUnboundedInAllDirectionsOfPlane P S ↔
      S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ v ∈ P, v ≠ 0 → ∀ M : ℝ, ∃ x ∈ S, M < |⟪x, v⟫| := by
  refine and_congr_right' (forall_congr' fun v ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_)
  rw [isBounded_iff_forall_norm_le]
  push Not
  simp [Real.norm_eq_abs]

/-- A subset `S` is not trapped between two parallel lines in `P` if there is no nonzero normal
`v ∈ P` and bounds `a, b : ℝ` such that `a ≤ ⟪x, v⟫ ≤ b` for all `x ∈ S`. -/
def IsNotTrappedBetweenParallelLines (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ¬ ∃ v ∈ P, v ≠ 0 ∧ ∃ a b : ℝ, ∀ x ∈ S, a ≤ ⟪x, v⟫ ∧ ⟪x, v⟫ ≤ b

theorem isNotTrappedBetweenParallelLines_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    IsNotTrappedBetweenParallelLines P S =
      (¬ ∃ v ∈ P, v ≠ 0 ∧ ∃ a b : ℝ, ∀ x ∈ S, a ≤ ⟪x, v⟫ ∧ ⟪x, v⟫ ≤ b) := by rfl

/-- Explicit characterization of `IsNotTrappedBetweenParallelLines P S`: for every nonzero `v ∈ P`
and every `M : ℝ`, there exists `x ∈ S` with `M < |⟪x, v⟫|`. -/
theorem isNotTrappedBetweenParallelLines_iff {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))}
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsNotTrappedBetweenParallelLines P S ↔
      ∀ v ∈ P, v ≠ 0 → ∀ M : ℝ, ∃ x ∈ S, M < |⟪x, v⟫| := by
  rw [isNotTrappedBetweenParallelLines_def]
  constructor
  · intro h v hvP hv0 M
    by_contra! hle
    exact h ⟨v, hvP, hv0, -max M 0, max M 0, fun x hx ↦ abs_le.mp
      ((hle x hx).trans (le_max_left M 0))⟩
  · rintro h ⟨v, hvP, hv0, a, b, hab⟩
    obtain ⟨x, hx, hgt⟩ := h v hvP hv0 (max |a| |b|)
    obtain ⟨ha, hb⟩ := hab x hx
    rcases lt_abs.mp hgt with hgt' | hlt'
    · have := le_max_right |a| |b|
      linarith [le_abs_self b]
    · have := le_max_left |a| |b|
      linarith [neg_abs_le a]

/-- A subset `S ⊆ P` is unbounded in all directions of `P` if and only if `S` is not trapped
between any two parallel lines in `P`. -/
theorem isUnboundedInAllDirectionsOfPlane_iff_not_trapped
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsUnboundedInAllDirectionsOfPlane P S ↔
      S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧ IsNotTrappedBetweenParallelLines P S := by
  rw [isUnboundedInAllDirectionsOfPlane_iff_forall_gt_abs_inner,
    isNotTrappedBetweenParallelLines_iff]

/-- Every `IsUnboundedInAllDirectionsOfPlane P S` set is unbounded in `EuclideanSpace ℝ (Fin 3)`
whenever `P ≠ ⊥`. -/
theorem IsUnboundedInAllDirectionsOfPlane.not_isBounded
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P ≠ ⊥) (hS : IsUnboundedInAllDirectionsOfPlane P S) :
    ¬ Bornology.IsBounded S := by
  obtain ⟨v, hvP, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  intro hbdd
  rw [isBounded_iff_forall_norm_le] at hbdd
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨x, hx, hgt⟩ := (isUnboundedInAllDirectionsOfPlane_iff_forall_gt_abs_inner.mp hS).2
    v hvP hv0 (C * ‖v‖)
  have hcs := (abs_real_inner_le_norm x v).trans
    (mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg v))
  linarith

/-- Any word whose Rauzy fractal is unbounded in all directions of `diagPlane` necessarily admits
letter frequencies (ruling out totalized zero-projection artifacts). -/
theorem admitsLetterFrequencies_of_isUnboundedInAllDirectionsOfDiagPlane
    {w : ℕ → Fin 3} (h : IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal w)) :
    AdmitsLetterFrequencies w := by
  by_contra hw
  have h0 : rauzyFractal w = {0} := rauzyFractal_of_not_admitsLetterFrequencies hw
  have hne : diagPlane ≠ ⊥ := by
    intro hbot
    have := finrank_diagPlane
    rw [hbot, finrank_bot] at this
    omega
  exact h.not_isBounded hne (by rw [h0]; exact Bornology.isBounded_singleton)

/-- An affine subspace `s` whose direction has positive `finrank` is nonempty. -/
theorem nonempty_of_finrank_direction_pos {n : ℕ}
    {s : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hs : 0 < Module.finrank ℝ s.direction) :
    (s : Set (EuclideanSpace ℝ (Fin n))).Nonempty := by
  rw [AffineSubspace.nonempty_iff_ne_bot]
  rintro rfl
  rw [AffineSubspace.direction_bot, finrank_bot] at hs
  omega

/-- On a 2-dimensional plane `P` in `EuclideanSpace ℝ (Fin 3)`, `S` is unbounded in all directions
of `P` if and only if `S ⊆ P` and for every affine line `L ⊆ P` (`finrank L.direction = 1`) and
every `D : ℝ`, some point `x ∈ S` has Euclidean distance `D < Metric.infDist x L`. -/
theorem isUnboundedInAllDirectionsOfPlane_iff_forall_line_infDist_unbounded
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} (hP : Module.finrank ℝ P = 2)
    {S : Set (EuclideanSpace ℝ (Fin 3))} :
    IsUnboundedInAllDirectionsOfPlane P S ↔
      S ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) ∧
        ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          (L : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) →
          Module.finrank ℝ L.direction = 1 →
          ∀ D : ℝ, ∃ x ∈ S, D < Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [isUnboundedInAllDirectionsOfPlane_iff_forall_gt_abs_inner]
  refine and_congr_right fun hSP ↦ ⟨fun hall L hLP hLdim D ↦ ?_, fun hlines v hvP hv0 M ↦ ?_⟩
  · obtain ⟨p₀, hp₀⟩ :=
      nonempty_of_finrank_direction_pos (by omega : 0 < Module.finrank ℝ L.direction)
    have hLdir_le : L.direction ≤ P := by
      intro w hw
      have hmem : w +ᵥ p₀ ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) :=
        AffineSubspace.vadd_mem_of_mem_direction hw hp₀
      have hp₀P : p₀ ∈ P := hLP hp₀
      have hwP : w + p₀ ∈ P := hLP hmem
      simpa using P.sub_mem hwP hp₀P
    let Lsub : Submodule ℝ P := L.direction.comap P.subtype
    have hmap_Lsub : Lsub.map P.subtype = L.direction := by
      ext y
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hy ↦ ⟨⟨y, hLdir_le hy⟩, hy, rfl⟩⟩
    have hfin_Lsub : Module.finrank ℝ Lsub = 1 := by
      have hinj := Submodule.finrank_map_subtype_eq P Lsub
      rw [hmap_Lsub, hLdim] at hinj
      exact hinj.symm
    have horth_ne : Lsubᗮ ≠ ⊥ := by
      intro hbot
      have htot := Submodule.finrank_add_eq_of_isCompl Lsub.isCompl_orthogonal
      rw [hfin_Lsub, hbot, finrank_bot, hP] at htot
      omega
    obtain ⟨u, hu_orth, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have huP_ne : (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h0 ↦ hu0 (Subtype.ext h0)
    have hu_norm_pos : 0 < ‖(u : EuclideanSpace ℝ (Fin 3))‖ := norm_pos_iff.mpr huP_ne
    let n : EuclideanSpace ℝ (Fin 3) :=
      ‖(u : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (u : EuclideanSpace ℝ (Fin 3))
    have hnP : n ∈ P := P.smul_mem _ u.2
    have hn_norm : ‖n‖ = 1 := by
      simp [n, norm_smul, inv_mul_cancel₀ hu_norm_pos.ne']
    have hn_ne : n ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
    have hn_orth_L : ∀ w ∈ L.direction, ⟪w, n⟫ = 0 := by
      intro w hw
      have hw_sub : (⟨w, hLdir_le hw⟩ : P) ∈ Lsub := hw
      have hinner0 : ⟪(⟨w, hLdir_le hw⟩ : P), u⟫ = 0 :=
        (Submodule.mem_orthogonal Lsub u).mp hu_orth _ hw_sub
      have hcoe : ⟪w, (u : EuclideanSpace ℝ (Fin 3))⟫ = 0 := hinner0
      simp [n, inner_smul_right, hcoe]
    obtain ⟨x, hxS, hx_gt⟩ := hall n hnP hn_ne (max D 0 + |⟪p₀, n⟫| + 1)
    refine ⟨x, hxS, ?_⟩
    have hle_inf : max D 0 + 1 ≤ Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [Metric.le_infDist ⟨p₀, hp₀⟩]
      intro y hy
      have hy_sub : y - p₀ ∈ L.direction := AffineSubspace.vsub_mem_direction hy hp₀
      have hyn : ⟪y, n⟫ = ⟪p₀, n⟫ := by
        have := hn_orth_L (y - p₀) hy_sub
        rw [inner_sub_left] at this
        linarith
      have hcs : |⟪x - y, n⟫| ≤ dist x y := by
        calc
          |⟪x - y, n⟫| ≤ ‖x - y‖ * ‖n‖ := abs_real_inner_le_norm (x - y) n
          _ = dist x y := by rw [hn_norm, mul_one, dist_eq_norm]
      rw [inner_sub_left, hyn] at hcs
      have habs : |⟪x, n⟫| - |⟪p₀, n⟫| ≤ |⟪x, n⟫ - ⟪p₀, n⟫| := abs_sub_abs_le_abs_sub _ _
      linarith
    linarith [le_max_left D 0]
  · let vP : P := ⟨v, hvP⟩
    have hvP0 : vP ≠ 0 := fun h0 ↦ hv0 (congrArg Subtype.val h0)
    let Lsub : Submodule ℝ P := (Submodule.span ℝ ({vP} : Set P))ᗮ
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({vP} : Set P)) = 1 :=
      finrank_span_singleton hvP0
    have hfin_Lsub : Module.finrank ℝ Lsub = 1 := by
      have htot := Submodule.finrank_add_eq_of_isCompl
        (Submodule.span ℝ ({vP} : Set P)).isCompl_orthogonal
      rw [hfin_span, hP] at htot
      dsimp only [Lsub]
      omega
    let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (Lsub.map P.subtype).toAffineSubspace
    have hLP : (L : Set (EuclideanSpace ℝ (Fin 3))) ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro y hy
      change y ∈ Lsub.map P.subtype at hy
      rcases hy with ⟨u, _, rfl⟩
      exact u.2
    have hLdim : Module.finrank ℝ L.direction = 1 := by
      rw [Submodule.toAffineSubspace_direction, Submodule.finrank_map_subtype_eq]
      exact hfin_Lsub
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    obtain ⟨x, hxS, hx_gt⟩ := hlines L hLP hLdim (max M 0 / ‖v‖)
    refine ⟨x, hxS, ?_⟩
    have hxP : x ∈ P := hSP hxS
    let proj_x : EuclideanSpace ℝ (Fin 3) := (⟪x, v⟫ / ‖v‖ ^ 2) • v
    have hy_mem : x - proj_x ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) := by
      change x - proj_x ∈ Lsub.map P.subtype
      refine ⟨⟨x - proj_x, P.sub_mem hxP (P.smul_mem _ hvP)⟩, ?_, rfl⟩
      refine Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
      change ⟪x - proj_x, v⟫ = 0
      simp [proj_x, inner_sub_left, inner_smul_left,
        div_mul_cancel₀ _ (pow_ne_zero 2 hv_pos.ne')]
    have hdist_le : Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin 3))) ≤ |⟪x, v⟫| / ‖v‖ := by
      calc
        Metric.infDist x (L : Set (EuclideanSpace ℝ (Fin 3)))
          ≤ dist x (x - proj_x) := Metric.infDist_le_dist_of_mem hy_mem
        _ = ‖proj_x‖ := by rw [dist_eq_norm, sub_sub_cancel]
        _ = |⟪x, v⟫| / ‖v‖ := by
          dsimp only [proj_x]
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_norm]
          have : |⟪x, v⟫| / ‖v‖ ^ 2 * ‖v‖ = |⟪x, v⟫| / ‖v‖ := by
            field_simp [hv_pos.ne']
          exact this
    have hlt : max M 0 / ‖v‖ < |⟪x, v⟫| / ‖v‖ := hx_gt.trans_le hdist_le
    rw [div_lt_div_iff_of_pos_right hv_pos] at hlt
    exact (le_max_left M 0).trans_lt hlt

/-- Generalized oblique projection onto any plane `P` complementary to `ℝ ∙ freqVecEuclidean w`
when `w` admits letter frequencies (and `0` otherwise). -/
noncomputable def obliqueProjOn (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (w : ℕ → Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : AdmitsLetterFrequencies w ∧
      IsCompl (Submodule.span ℝ {freqVecEuclidean w}) P then
    P.projection (Submodule.span ℝ {freqVecEuclidean w}) h.2.symm
  else 0

theorem obliqueProjOn_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (w : ℕ → Fin 3) :
    obliqueProjOn P w = (by
      classical
      exact if h : AdmitsLetterFrequencies w ∧
          IsCompl (Submodule.span ℝ {freqVecEuclidean w}) P then
        P.projection (Submodule.span ℝ {freqVecEuclidean w}) h.2.symm
      else 0) := by rfl

/-- Generalized Rauzy fractal obtained by projecting the broken line of `w` onto a plane `P`
parallel to `freqVecEuclidean w` and taking the closure. -/
noncomputable def rauzyFractalOn (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
    (w : ℕ → Fin 3) : Set (EuclideanSpace ℝ (Fin 3)) :=
  closure (Set.range fun k : ℕ ↦ obliqueProjOn P w (abelianizeEuclidean (List.infPrefix w k)))

theorem rauzyFractalOn_def (P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (w : ℕ → Fin 3) :
    rauzyFractalOn P w =
      closure (Set.range fun k : ℕ ↦
        obliqueProjOn P w (abelianizeEuclidean (List.infPrefix w k))) := by rfl

/-- On `diagPlane`, `rauzyFractalOn diagPlane w` coincides with `rauzyFractal w`. -/
@[simp]
theorem rauzyFractalOn_diagPlane (w : ℕ → Fin 3) :
    rauzyFractalOn diagPlane w = rauzyFractal w := by
  by_cases hw : AdmitsLetterFrequencies w
  · have hcompl := isCompl_span_freqVecEuclidean_diagPlane hw
    have heq : ∀ x, obliqueProjOn diagPlane w x = obliqueProj w x := fun x ↦ by
      rw [obliqueProjOn_def]
      split_ifs with h
      · rw [← obliqueProj_toLinearMap_eq_projection hw]
        rfl
      · exact absurd ⟨hw, hcompl⟩ h
    simp [rauzyFractalOn_def, rauzyFractal_def, heq]
  · have hrange : (Set.range fun k : ℕ ↦
        obliqueProjOn diagPlane w (abelianizeEuclidean (List.infPrefix w k))) = {0} := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        rw [obliqueProjOn_def]
        split_ifs with h
        · exact absurd h.1 hw
        · simp
      · rintro rfl
        refine ⟨0, ?_⟩
        rw [obliqueProjOn_def]
        split_ifs with h
        · exact absurd h.1 hw
        · simp
    rw [rauzyFractalOn_def, hrange, closure_singleton,
      rauzyFractal_of_not_admitsLetterFrequencies hw]

/-- Plane-choice invariance of Theorem 1: for any word `w : ℕ → Fin 3` admitting letter
frequencies and any plane `P` complementary to `ℝ ∙ freqVecEuclidean w`, `rauzyFractalOn P w` is
unbounded in all directions of `P` if and only if `rauzyFractal w` is unbounded in all directions
of `diagPlane`. -/
theorem isUnboundedInAllDirectionsOfPlane_rauzyFractalOn_iff
    {P : Submodule ℝ (EuclideanSpace ℝ (Fin 3))} {w : ℕ → Fin 3}
    (hw : AdmitsLetterFrequencies w)
    (hP : IsCompl (Submodule.span ℝ {freqVecEuclidean w}) P) :
    IsUnboundedInAllDirectionsOfPlane P (rauzyFractalOn P w) ↔
      IsUnboundedInAllDirectionsOfDiagPlane (rauzyFractal w) := by
  have hΔ := isCompl_span_freqVecEuclidean_diagPlane hw
  set L := Submodule.span ℝ {freqVecEuclidean w}
  let e : diagPlane ≃ₗ[ℝ] P :=
    (L.quotientEquivOfIsCompl diagPlane hΔ).symm.trans (L.quotientEquivOfIsCompl P hP)
  let E : diagPlane ≃L[ℝ] P := e.toContinuousLinearEquiv
  have hE_apply : ∀ x : EuclideanSpace ℝ (Fin 3),
      (E ((diagPlane).projectionOnto L hΔ.symm x) : EuclideanSpace ℝ (Fin 3)) =
        P.projection L hP.symm x := fun x ↦ by
    have hq : L.quotientEquivOfIsCompl diagPlane hΔ (Submodule.Quotient.mk x) =
        (diagPlane).projectionOnto L hΔ.symm x :=
      Submodule.quotientEquivOfIsCompl_apply_mk hΔ x
    have hp : L.quotientEquivOfIsCompl P hP (Submodule.Quotient.mk x) =
        P.projectionOnto L hP.symm x :=
      Submodule.quotientEquivOfIsCompl_apply_mk hP x
    change ((L.quotientEquivOfIsCompl P hP
      ((L.quotientEquivOfIsCompl diagPlane hΔ).symm
        ((diagPlane).projectionOnto L hΔ.symm x)) : P) : EuclideanSpace ℝ (Fin 3)) = _
    rw [← hq, LinearEquiv.symm_apply_apply, hp, Submodule.coe_projectionOnto_apply]
  let SΔ : Set diagPlane := (↑) ⁻¹' rauzyFractal w
  let SP : Set P := (↑) ⁻¹' rauzyFractalOn P w
  have hrauzy_im : rauzyFractal w = ((↑) : diagPlane → EuclideanSpace ℝ (Fin 3)) '' SΔ := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, rauzyFractal_subset_diagPlane w hx⟩, hx, rfl⟩,
      by rintro ⟨y, hy, rfl⟩; exact hy⟩
  have hP_sub : rauzyFractalOn P w ⊆ (P : Set (EuclideanSpace ℝ (Fin 3))) := by
    refine closure_minimal ?_ (Submodule.isClosed_of_finiteDimensional P)
    rintro _ ⟨k, rfl⟩
    rw [obliqueProjOn_def]
    split_ifs with h
    · exact Submodule.projection_apply_mem h.2.symm _
    · exact absurd ⟨hw, hP⟩ h
  have hrauzyP_im : rauzyFractalOn P w = ((↑) : P → EuclideanSpace ℝ (Fin 3)) '' SP := by
    ext x
    exact ⟨fun hx ↦ ⟨⟨x, hP_sub hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  have hSP_eq : SP = E '' SΔ := by
    let seqΔ : ℕ → diagPlane := fun k ↦
      (diagPlane).projectionOnto L hΔ.symm (abelianizeEuclidean (List.infPrefix w k))
    let seqP : ℕ → P := fun k ↦
      P.projectionOnto L hP.symm (abelianizeEuclidean (List.infPrefix w k))
    have hseqE : ∀ k, E (seqΔ k) = seqP k := fun k ↦ by
      ext1
      simpa [seqΔ, seqP, Submodule.coe_projectionOnto_apply] using
        hE_apply (abelianizeEuclidean (List.infPrefix w k))
    have hSΔ_cl : SΔ = closure (Set.range seqΔ) := by
      have hind : Topology.IsInducing ((↑) : diagPlane → EuclideanSpace ℝ (Fin 3)) :=
        Topology.IsEmbedding.subtypeVal.isInducing
      have himg : ((↑) : diagPlane → EuclideanSpace ℝ (Fin 3)) '' Set.range seqΔ =
          Set.range (fun k : ℕ ↦ obliqueProj w (abelianizeEuclidean (List.infPrefix w k))) := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          refine ⟨k, ?_⟩
          have hproj := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _ ↦
            f (abelianizeEuclidean (List.infPrefix w k)))
            (obliqueProj_toLinearMap_eq_projection hw)
          exact hproj.trans (Submodule.coe_projectionOnto_apply hΔ.symm _).symm
        · rintro ⟨k, rfl⟩
          refine ⟨seqΔ k, ⟨k, rfl⟩, ?_⟩
          have hproj := congrArg (fun f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _ ↦
            f (abelianizeEuclidean (List.infPrefix w k)))
            (obliqueProj_toLinearMap_eq_projection hw)
          exact (Submodule.coe_projectionOnto_apply hΔ.symm _).trans hproj.symm
      dsimp only [SΔ]
      rw [rauzyFractal_def, ← himg, ← hind.closure_eq_preimage_closure_image]
    have hSP_cl : SP = closure (Set.range seqP) := by
      have hind : Topology.IsInducing ((↑) : P → EuclideanSpace ℝ (Fin 3)) :=
        Topology.IsEmbedding.subtypeVal.isInducing
      have himg : ((↑) : P → EuclideanSpace ℝ (Fin 3)) '' Set.range seqP =
          Set.range (fun k : ℕ ↦ obliqueProjOn P w (abelianizeEuclidean (List.infPrefix w k))) := by
        ext x; constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
          refine ⟨k, ?_⟩
          rw [obliqueProjOn_def]
          split_ifs with h
          · exact Submodule.coe_projectionOnto_apply h.2.symm _
          · exact absurd ⟨hw, hP⟩ h
        · rintro ⟨k, rfl⟩
          refine ⟨seqP k, ⟨k, rfl⟩, ?_⟩
          rw [obliqueProjOn_def]
          split_ifs with h
          · exact (Submodule.coe_projectionOnto_apply h.2.symm _).symm
          · exact absurd ⟨hw, hP⟩ h
      dsimp only [SP]
      rw [rauzyFractalOn_def, ← himg, ← hind.closure_eq_preimage_closure_image]
    have hrangeE : E '' Set.range seqΔ = Set.range seqP := by
      ext y; constructor
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, (hseqE k).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨seqΔ k, ⟨k, rfl⟩, hseqE k⟩
    have hcl_im : (E : diagPlane → P) '' closure (Set.range seqΔ) =
        closure ((E : diagPlane → P) '' Set.range seqΔ) :=
      E.toHomeomorph.image_closure (Set.range seqΔ)
    rw [hSP_cl, hSΔ_cl, hcl_im, hrangeE]
  change IsUnboundedInAllDirectionsOfPlane P (rauzyFractalOn P w) ↔
    IsUnboundedInAllDirectionsOfPlane diagPlane (rauzyFractal w)
  rw [isUnboundedInAllDirectionsOfPlane_def, isUnboundedInAllDirectionsOfPlane_def]
  refine ⟨fun ⟨_, hallP⟩ ↦ ⟨rauzyFractal_subset_diagPlane w, fun v hvΔ hv0 ↦ ?_⟩,
    fun ⟨_, hallΔ⟩ ↦ ⟨hP_sub, fun u huP hu0 ↦ ?_⟩⟩
  · let vΔ : diagPlane := ⟨v, hvΔ⟩
    have hvΔ0 : vΔ ≠ 0 := fun h0 ↦ hv0 (congrArg Subtype.val h0)
    let φ : P →L[ℝ] ℝ := (innerSL ℝ vΔ).comp E.symm.toContinuousLinearMap
    let uP : P := (InnerProductSpace.toDual ℝ P).symm φ
    have hφ_apply : ∀ y : P, ⟪(y : EuclideanSpace ℝ (Fin 3)), (uP : EuclideanSpace ℝ (Fin 3))⟫ =
        ⟪(vΔ : EuclideanSpace ℝ (Fin 3)), (E.symm y : EuclideanSpace ℝ (Fin 3))⟫ := fun y ↦ by
      have hdual : ⟪uP, y⟫ = φ y := InnerProductSpace.toDual_symm_apply
      have hsymm : ⟪(y : EuclideanSpace ℝ (Fin 3)), (uP : EuclideanSpace ℝ (Fin 3))⟫ = ⟪uP, y⟫ :=
        real_inner_comm _ _
      rw [hsymm, hdual]
      rfl
    have huP0 : uP ≠ 0 := by
      intro h0
      have hval := hφ_apply (E vΔ)
      rw [h0, Submodule.coe_zero, inner_zero_right, ContinuousLinearEquiv.symm_apply_apply] at hval
      exact hvΔ0 (Subtype.ext (inner_self_eq_zero.mp hval.symm))
    have himg : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, (uP : EuclideanSpace ℝ (Fin 3))⟫) ''
        rauzyFractalOn P w =
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, v⟫) '' rauzyFractal w := by
      rw [hrauzyP_im, hrauzy_im, hSP_eq]
      ext r; constructor
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z, ⟨z, hz, rfl⟩, ?_⟩
        dsimp only
        rw [hφ_apply (E z), ContinuousLinearEquiv.symm_apply_apply]
        exact real_inner_comm _ _
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨E z, ⟨E z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        dsimp only
        rw [hφ_apply (E z), ContinuousLinearEquiv.symm_apply_apply]
        exact real_inner_comm _ _
    rw [← himg]
    exact hallP uP uP.2 (fun h0 ↦ huP0 (Subtype.ext h0))
  · let uP : P := ⟨u, huP⟩
    have huP0 : uP ≠ 0 := fun h0 ↦ hu0 (congrArg Subtype.val h0)
    let ψ : diagPlane →L[ℝ] ℝ := (innerSL ℝ uP).comp E.toContinuousLinearMap
    let vΔ : diagPlane := (InnerProductSpace.toDual ℝ diagPlane).symm ψ
    have hψ_apply : ∀ z : diagPlane,
        ⟪(z : EuclideanSpace ℝ (Fin 3)), (vΔ : EuclideanSpace ℝ (Fin 3))⟫ =
          ⟪(uP : EuclideanSpace ℝ (Fin 3)), (E z : EuclideanSpace ℝ (Fin 3))⟫ := fun z ↦ by
      have hdual : ⟪vΔ, z⟫ = ψ z := InnerProductSpace.toDual_symm_apply
      have hsymm : ⟪(z : EuclideanSpace ℝ (Fin 3)), (vΔ : EuclideanSpace ℝ (Fin 3))⟫ = ⟪vΔ, z⟫ :=
        real_inner_comm _ _
      rw [hsymm, hdual]
      rfl
    have hvΔ0 : vΔ ≠ 0 := by
      intro h0
      have hval := hψ_apply (E.symm uP)
      rw [h0, Submodule.coe_zero, inner_zero_right, ContinuousLinearEquiv.apply_symm_apply] at hval
      exact huP0 (Subtype.ext (inner_self_eq_zero.mp hval.symm))
    have himg : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, (vΔ : EuclideanSpace ℝ (Fin 3))⟫) ''
        rauzyFractal w =
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪x, u⟫) '' rauzyFractalOn P w := by
      rw [hrauzyP_im, hrauzy_im, hSP_eq]
      ext r; constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        refine ⟨E z, ⟨E z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        dsimp only
        rw [hψ_apply z]
        exact real_inner_comm _ _
      · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        refine ⟨z, ⟨z, hz, rfl⟩, ?_⟩
        dsimp only
        rw [hψ_apply z]
        exact real_inner_comm _ _
    rw [← himg]
    exact hallΔ vΔ vΔ.2 (fun h0 ↦ hvΔ0 (Subtype.ext h0))

end DirectionalUnboundedness

end Papers.arxiv_2102_02497
end
