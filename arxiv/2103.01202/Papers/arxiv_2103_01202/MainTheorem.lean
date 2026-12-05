module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Krupski, "On the descriptive
   complexity of homogeneous continua", arXiv:2103.01202, https://arxiv.org/abs/2103.01202, DOI:
   https://doi.org/10.1016/j.topol.2021.107794. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.Pi03Completeness
public import Papers.arxiv_2103_01202.AnalyticComplexity
public import Papers.arxiv_2103_01202.SawtoothEmbedding

import PaperLib.Topology.Baire.GDeltaSigma

/-!
# Closed Embedding $c_0 \hookrightarrow \hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$,
# $\boldsymbol{\Pi}^0_3$-Completeness, and Main Theorem

This module completes the formalization of Paweł Krupski, *On the descriptive complexity of
homogeneous continua* (`arXiv:2103.01202`, lines 141–151), under standard Lean axioms:

1. An explicit closed embedding `cZeroEmbed : cZeroSet → cZeroCube`
   ($c_0 \hookrightarrow \hat{c}_0$) via `Nat.unpair` coordinate truncation, composed with the
   sawtooth lift to yield $c_0 \hookrightarrow \mathcal{H}(I^n)$ for $2 \le n \le \omega$.
2. A Wadge reduction from `Descriptive.eventuallyFalseMatrix` to `cZeroSet`, proving
   $\boldsymbol{\Pi}^0_3$-completeness of $c_0$ in $\mathbb{R}^\omega$.
3. Lavrentiev's $G_{\delta\sigma}$ obstruction theorem applied to
   $c_0 \hookrightarrow \mathcal{H}(I^n)$, proving $\mathcal{H}(I^n)$ is not $G_{\delta\sigma}$
   and is $\boldsymbol{\Pi}^0_3$-hard in $C(I^n)$ and $2^{I^n}$.
4. The unified Main Theorem for $2 \le n \le \omega$, finite $n \ge 2$, and $I^\omega$, with
   domain-authentic positive and negative benchmarks.

## Main declarations

- `Papers.arxiv_2103_01202.cZeroCubeMap`, `continuous_cZeroCubeMap`,
  `cZeroCubeMap_mem_cZeroCube`, `cZeroEmbed`, `cZeroLeftInv`, `cZeroLeftInv_cZeroCubeMap`,
  `isClosedEmbedding_cZeroEmbed`: closed embedding $c_0 \hookrightarrow \hat{c}_0$.
- `Papers.arxiv_2103_01202.exists_closedEmbedding_cZeroSet_homogeneousContinua`,
  `Papers.arxiv_2103_01202.exists_closedEmbedding_cZeroSet_homogeneousContinuaInHyperspace`:
  closed embeddings of $c_0$ into $\mathcal{H}(I^n) \subseteq C(I^n)$ and $2^{I^n}$ for
  $2 \le n \le \omega$.
- `Papers.arxiv_2103_01202.wadgeReducible_eventuallyFalseMatrix_cZeroSet`,
  `isBoldfacePi0Hard_three_cZeroSet`, `not_exists_isGδ_iUnion_cZeroSet`,
  `isBoldfacePi0_three_cZeroSet`, `isBoldfacePi0Complete_three_cZeroSet`:
  $\boldsymbol{\Pi}^0_3$-completeness of $c_0$ in $\mathbb{R}^\omega$.
- `Papers.arxiv_2103_01202.not_exists_isGδ_iUnion_homogeneousContinua`,
  `isBoldfacePi0Hard_three_homogeneousContinua`,
  `not_exists_isGδ_iUnion_homogeneousContinuaInHyperspace`,
  `isBoldfacePi0Hard_three_homogeneousContinuaInHyperspace`:
  non-$G_{\delta\sigma}$ and $\boldsymbol{\Pi}^0_3$-hardness of $\mathcal{H}(I^n)$ in $C(I^n)$ and
  $2^{I^n}$.
- `Papers.arxiv_2103_01202.mainTheorem_homogeneousContinua`,
  `mainTheorem_homogeneousContinua_finite`, `mainTheorem_homogeneousContinua_hilbertCube`:
  Main Theorem for $2 \le n \le \omega$, finite $n \ge 2$, and $I^\omega$.
- `Papers.arxiv_2103_01202.zero_mem_cZeroSet`, `one_notMem_cZeroSet`,
  `cZeroCubeMap_zero`, `cZeroCubeMap_one_notMem_cZeroCube`,
  `homogeneousContinua_nonVacuity_benchmarks`: positive and negative benchmarks.

## Source correspondence

- `main.tex` (`arXiv:2103.01202`):
  - Main Theorem (lines 141–143): `mainTheorem_homogeneousContinua`,
    `mainTheorem_homogeneousContinua_finite`, `mainTheorem_homogeneousContinua_hilbertCube`.
  - Closed embedding $c_0 \hookrightarrow \hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$ (lines 142,
    149): `cZeroCubeMap`, `cZeroEmbed`, `cZeroLeftInv`, `isClosedEmbedding_cZeroEmbed`,
    `exists_closedEmbedding_cZeroSet_homogeneousContinua`.
  - $\boldsymbol{\Pi}^0_3$-completeness of $c_0$ and Lavrentiev non-$G_{\delta\sigma}$ (lines 142,
    149–150): `wadgeReducible_eventuallyFalseMatrix_cZeroSet`,
    `isBoldfacePi0Complete_three_cZeroSet`, `not_exists_isGδ_iUnion_homogeneousContinua`,
    `isBoldfacePi0Hard_three_homogeneousContinua`,
    `not_exists_isGδ_iUnion_homogeneousContinuaInHyperspace`,
    `isBoldfacePi0Hard_three_homogeneousContinuaInHyperspace`.

## Formalization Notes

- None beyond the sawtooth indexing and degeneracy notes documented in `SawtoothEmbedding.lean`.
  Here `cZeroEmbed : cZeroSet → cZeroCube` is constructed directly by coordinate truncation rather
  than via the $F_{\sigma\delta}$-absorber equivalence cited on line 149.
-/

@[expose] public section

namespace Papers.arxiv_2103_01202

open Filter Function Set Topology TopologicalSpace PaperLib PaperLib.Topology.Baire

/-! ### Part 1: Closed Embedding $c_0 \hookrightarrow \hat{c}_0 \hookrightarrow \mathcal{H}(I^n)$ -/

private noncomputable def cZeroCubeCoordVal (x : ℕ → ℝ) (k j : ℕ) : ℝ :=
  match j with
  | 0 => max (x k) 0 / (1 + max (x k) 0)
  | 1 => max (-x k) 0 / (1 + max (-x k) 0)
  | m + 2 => max 0 (min 1 (|x k| - (m : ℝ)))

private lemma cZeroCubeCoordVal_lt_one_zero (x : ℕ → ℝ) (k : ℕ) :
    cZeroCubeCoordVal x k 0 < 1 :=
  (div_lt_one (by linarith [le_max_right (x k) 0])).mpr (by linarith)

private lemma cZeroCubeCoordVal_lt_one_one (x : ℕ → ℝ) (k : ℕ) :
    cZeroCubeCoordVal x k 1 < 1 :=
  (div_lt_one (by linarith [le_max_right (-x k) 0])).mpr (by linarith)

private lemma cZeroCubeCoordVal_le_abs (x : ℕ → ℝ) (k j : ℕ) :
    cZeroCubeCoordVal x k j ≤ |x k| := by
  cases j with
  | zero =>
    have h1 : 1 ≤ 1 + max (x k) 0 := by linarith [le_max_right (x k) 0]
    exact (div_le_self (le_max_right _ _) h1).trans (max_le (le_abs_self _) (abs_nonneg _))
  | succ j =>
    cases j with
    | zero =>
      have h1 : 1 ≤ 1 + max (-x k) 0 := by linarith [le_max_right (-x k) 0]
      exact (div_le_self (le_max_right _ _) h1).trans (max_le (neg_le_abs _) (abs_nonneg _))
    | succ m =>
      exact max_le (abs_nonneg _) ((min_le_right _ _).trans (sub_le_self _ (Nat.cast_nonneg m)))

/-- Explicit coordinate-truncation map `ℕ → ℝ` into `HilbertCube` via `Nat.unpair`:
at `(k, 0)` it stores `max (x k) 0 / (1 + max (x k) 0)`, at `(k, 1)` it stores
`max (-x k) 0 / (1 + max (-x k) 0)`, and at `(k, m + 2)` it stores
`max 0 (min 1 (|x k| - m))`. -/
noncomputable def cZeroCubeMap (x : ℕ → ℝ) : HilbertCube := fun n ↦
  match (Nat.unpair n).2 with
  | 0 => ⟨max (x (Nat.unpair n).1) 0 / (1 + max (x (Nat.unpair n).1) 0),
      div_nonneg (le_max_right _ _) (by linarith [le_max_right (x (Nat.unpair n).1) 0]),
      (div_lt_one (by linarith [le_max_right (x (Nat.unpair n).1) 0])).mpr (by linarith) |>.le⟩
  | 1 => ⟨max (-x (Nat.unpair n).1) 0 / (1 + max (-x (Nat.unpair n).1) 0),
      div_nonneg (le_max_right _ _) (by linarith [le_max_right (-x (Nat.unpair n).1) 0]),
      (div_lt_one (by linarith [le_max_right (-x (Nat.unpair n).1) 0])).mpr (by linarith) |>.le⟩
  | m + 2 => ⟨max 0 (min 1 (|x (Nat.unpair n).1| - (m : ℝ))),
      le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma coe_cZeroCubeMap_eq_coordVal (x : ℕ → ℝ) (n : ℕ) :
    (cZeroCubeMap x n : ℝ) = cZeroCubeCoordVal x (Nat.unpair n).1 (Nat.unpair n).2 := by
  dsimp only [cZeroCubeMap, cZeroCubeCoordVal]
  cases (Nat.unpair n).2 with
  | zero => rfl
  | succ j => cases j <;> rfl

/-- Definitional unfolding of `cZeroCubeMap` via coordinate cases. -/
lemma cZeroCubeMap_def (x : ℕ → ℝ) (n : ℕ) :
    (cZeroCubeMap x n : ℝ) =
      match (Nat.unpair n).2 with
      | 0 => max (x (Nat.unpair n).1) 0 / (1 + max (x (Nat.unpair n).1) 0)
      | 1 => max (-x (Nat.unpair n).1) 0 / (1 + max (-x (Nat.unpair n).1) 0)
      | m + 2 => max 0 (min 1 (|x (Nat.unpair n).1| - (m : ℝ))) := by
  rw [coe_cZeroCubeMap_eq_coordVal]; rfl

/-- Evaluation of `cZeroCubeMap` at pair index `(k, 0)`. -/
@[simp, grind =] lemma coe_cZeroCubeMap_pair_zero (x : ℕ → ℝ) (k : ℕ) :
    (cZeroCubeMap x (Nat.pair k 0) : ℝ) = max (x k) 0 / (1 + max (x k) 0) := by
  rw [coe_cZeroCubeMap_eq_coordVal, Nat.unpair_pair]; rfl

/-- Evaluation of `cZeroCubeMap` at pair index `(k, 1)`. -/
@[simp, grind =] lemma coe_cZeroCubeMap_pair_one (x : ℕ → ℝ) (k : ℕ) :
    (cZeroCubeMap x (Nat.pair k 1) : ℝ) = max (-x k) 0 / (1 + max (-x k) 0) := by
  rw [coe_cZeroCubeMap_eq_coordVal, Nat.unpair_pair]; rfl

/-- Evaluation of `cZeroCubeMap` at pair index `(k, m + 2)`. -/
@[simp, grind =] lemma coe_cZeroCubeMap_pair_add_two (x : ℕ → ℝ) (k m : ℕ) :
    (cZeroCubeMap x (Nat.pair k (m + 2)) : ℝ) = max 0 (min 1 (|x k| - (m : ℝ))) := by
  rw [coe_cZeroCubeMap_eq_coordVal, Nat.unpair_pair]; rfl

/-- `cZeroCubeMap : (ℕ → ℝ) → HilbertCube` is continuous. -/
theorem continuous_cZeroCubeMap : Continuous cZeroCubeMap := by
  refine continuous_pi fun n ↦ continuous_induced_rng.mpr ?_
  have heq : (Subtype.val ∘ fun x : ℕ → ℝ ↦ cZeroCubeMap x n) =
      fun x ↦ cZeroCubeCoordVal x (Nat.unpair n).1 (Nat.unpair n).2 :=
    funext fun x ↦ coe_cZeroCubeMap_eq_coordVal x n
  rw [heq]
  set k := (Nat.unpair n).1
  cases (Nat.unpair n).2 with
  | zero =>
    have hpos : Continuous fun x : ℕ → ℝ ↦ max (x k) 0 :=
      (continuous_apply k).max continuous_const
    exact hpos.div ((continuous_const : Continuous fun _ : ℕ → ℝ ↦ (1 : ℝ)).add hpos)
      fun x ↦ by linarith [le_max_right (x k) 0]
  | succ j =>
    cases j with
    | zero =>
      have hneg : Continuous fun x : ℕ → ℝ ↦ max (-x k) 0 :=
        (continuous_apply k).neg.max continuous_const
      exact hneg.div ((continuous_const : Continuous fun _ : ℕ → ℝ ↦ (1 : ℝ)).add hneg)
        fun x ↦ by linarith [le_max_right (-x k) 0]
    | succ m =>
      exact continuous_const.max
        (continuous_const.min (((continuous_apply k).abs).sub continuous_const))

private lemma nat_unpair_out_of_box (A B n : ℕ)
    (hn : (Finset.range A ×ˢ Finset.range B).sup (fun p ↦ Nat.pair p.1 p.2) + 1 ≤ n) :
    A ≤ (Nat.unpair n).1 ∨ B ≤ (Nat.unpair n).2 := by
  by_contra h
  rw [not_or, not_le, not_le] at h
  have hmem : Nat.unpair n ∈ Finset.range A ×ˢ Finset.range B :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1, Finset.mem_range.mpr h.2⟩
  have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) hmem
  rw [Nat.pair_unpair] at hle
  omega

/-- If `x ∈ cZeroSet`, then `cZeroCubeMap x ∈ cZeroCube`. -/
theorem cZeroCubeMap_mem_cZeroCube {x : ℕ → ℝ} (hx : x ∈ cZeroSet) :
    cZeroCubeMap x ∈ cZeroCube := by
  rw [mem_cZeroCube_iff, Metric.tendsto_atTop]
  rw [mem_cZeroSet_iff, Metric.tendsto_atTop] at hx
  intro ε hε
  obtain ⟨K, hK⟩ := hx ε hε
  let B : NNReal := (Finset.range K).sup fun i ↦ ‖x i‖₊
  let M : ℕ := Nat.ceil (B : ℝ)
  have hM : ∀ k < K, |x k| ≤ (M : ℝ) := fun k hk ↦ by
    have hle : ‖x k‖₊ ≤ B := Finset.le_sup (f := fun i ↦ ‖x i‖₊) (Finset.mem_range.mpr hk)
    exact (show |x k| ≤ (B : ℝ) by
      simpa [Real.nnNorm_of_nonneg (abs_nonneg _)] using (NNReal.coe_le_coe.mpr hle)).trans
      (Nat.le_ceil _)
  refine ⟨(Finset.range K ×ˢ Finset.range (M + 2)).sup (fun p ↦ Nat.pair p.1 p.2) + 1,
    fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (unitInterval.nonneg _), coe_cZeroCubeMap_eq_coordVal]
  rcases nat_unpair_out_of_box K (M + 2) n hn with hk | hj
  · exact (cZeroCubeCoordVal_le_abs x _ _).trans_lt (by simpa [Real.dist_eq] using hK _ hk)
  · by_cases hk : K ≤ (Nat.unpair n).1
    · exact (cZeroCubeCoordVal_le_abs x _ _).trans_lt (by simpa [Real.dist_eq] using hK _ hk)
    · set m := (Nat.unpair n).2 - 2
      have hm_eq : (Nat.unpair n).2 = m + 2 := by omega
      have hle0 : |x (Nat.unpair n).1| - (m : ℝ) ≤ 0 :=
        sub_nonpos.mpr ((hM _ (not_le.mp hk)).trans (by exact_mod_cast (by omega : M ≤ m)))
      rw [hm_eq]
      dsimp only [cZeroCubeCoordVal]
      rwa [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]

/-- The canonical embedding `cZeroSet → cZeroCube` induced by `cZeroCubeMap`. -/
noncomputable def cZeroEmbed (x : cZeroSet) : cZeroCube :=
  ⟨cZeroCubeMap x.1, cZeroCubeMap_mem_cZeroCube x.2⟩

/-- Definitional unfolding of `cZeroEmbed`. -/
lemma cZeroEmbed_def (x : cZeroSet) :
    cZeroEmbed x = ⟨cZeroCubeMap x.1, cZeroCubeMap_mem_cZeroCube x.2⟩ :=
  rfl

/-- Underlying `HilbertCube` value of `cZeroEmbed x`. -/
@[simp, grind =]
lemma coe_cZeroEmbed (x : cZeroSet) : (cZeroEmbed x).1 = cZeroCubeMap x.1 :=
  rfl

/-- Explicit left inverse `HilbertCube → (ℕ → ℝ)` of `cZeroCubeMap`. -/
noncomputable def cZeroLeftInv (y : HilbertCube) (k : ℕ) : ℝ :=
  (y (Nat.pair k 0) : ℝ) / (1 - (y (Nat.pair k 0) : ℝ)) -
    (y (Nat.pair k 1) : ℝ) / (1 - (y (Nat.pair k 1) : ℝ))

/-- Definitional unfolding of `cZeroLeftInv`. -/
lemma cZeroLeftInv_def (y : HilbertCube) :
    cZeroLeftInv y = fun k ↦
      (y (Nat.pair k 0) : ℝ) / (1 - (y (Nat.pair k 0) : ℝ)) -
        (y (Nat.pair k 1) : ℝ) / (1 - (y (Nat.pair k 1) : ℝ)) :=
  rfl

/-- Coordinate evaluation of `cZeroLeftInv`. -/
@[simp, grind =]
lemma cZeroLeftInv_apply (y : HilbertCube) (k : ℕ) :
    cZeroLeftInv y k =
      (y (Nat.pair k 0) : ℝ) / (1 - (y (Nat.pair k 0) : ℝ)) -
        (y (Nat.pair k 1) : ℝ) / (1 - (y (Nat.pair k 1) : ℝ)) :=
  rfl

/-- `cZeroLeftInv` is a left inverse to `cZeroCubeMap` on all sequences `ℕ → ℝ`. -/
theorem cZeroLeftInv_cZeroCubeMap (x : ℕ → ℝ) : cZeroLeftInv (cZeroCubeMap x) = x := by
  ext k
  rw [cZeroLeftInv_apply, coe_cZeroCubeMap_pair_zero, coe_cZeroCubeMap_pair_one]
  set a : ℝ := max (x k) 0
  set b : ℝ := max (-x k) 0
  have ha0 : 0 < 1 + a := by linarith [le_max_right (x k) 0]
  have hb0 : 0 < 1 + b := by linarith [le_max_right (-x k) 0]
  have h1 : a / (1 + a) / (1 - a / (1 + a)) = a := by field_simp [ha0.ne']; ring
  have h2 : b / (1 + b) / (1 - b / (1 + b)) = b := by field_simp [hb0.ne']; ring
  rw [h1, h2]
  dsimp only [a, b]
  rcases le_total (x k) 0 with hxk | hxk
  · rw [max_eq_right hxk, max_eq_left (neg_nonneg.mpr hxk)]; ring
  · rw [max_eq_left hxk, max_eq_right (neg_nonpos.mpr hxk)]; ring

private lemma continuousAt_cZeroLeftInv {y : HilbertCube}
    (hy0 : ∀ k : ℕ, (y (Nat.pair k 0) : ℝ) < 1)
    (hy1 : ∀ k : ℕ, (y (Nat.pair k 1) : ℝ) < 1) : ContinuousAt cZeroLeftInv y := by
  rw [ContinuousAt, tendsto_pi_nhds]
  intro k
  have hc0 : ContinuousAt (fun z : HilbertCube ↦ (z (Nat.pair k 0) : ℝ)) y :=
    (continuous_subtype_val.comp (continuous_apply (Nat.pair k 0))).continuousAt
  have hc1 : ContinuousAt (fun z : HilbertCube ↦ (z (Nat.pair k 1) : ℝ)) y :=
    (continuous_subtype_val.comp (continuous_apply (Nat.pair k 1))).continuousAt
  exact (hc0.div (continuousAt_const.sub hc0) (sub_ne_zero.mpr (hy0 k).ne')).sub
    (hc1.div (continuousAt_const.sub hc1) (sub_ne_zero.mpr (hy1 k).ne'))

private lemma tendsto_div_one_add_max_one {u : ℕ → ℝ}
    (hu : Tendsto (fun r ↦ max (u r) 0 / (1 + max (u r) 0)) atTop (𝓝 1)) (m : ℕ) :
    ∀ᶠ r in atTop, (m : ℝ) + 1 ≤ u r := by
  have hlt : 1 - 1 / ((m : ℝ) + 2) < 1 := by
    have : 0 < 1 / ((m : ℝ) + 2) := by positivity
    linarith
  filter_upwards [hu (Ioi_mem_nhds hlt)] with r hr
  change 1 - 1 / ((m : ℝ) + 2) < max (u r) 0 / (1 + max (u r) 0) at hr
  have ha0 : 0 < 1 + max (u r) 0 := by linarith [le_max_right (u r) 0]
  have hm0 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hsub : 1 / ((m : ℝ) + 2) > 1 / (1 + max (u r) 0) := by
    have hcalc : max (u r) 0 / (1 + max (u r) 0) = 1 - 1 / (1 + max (u r) 0) := by
      field_simp [ha0.ne']; ring
    linarith
  rw [one_div, one_div] at hsub
  have hmax : (m : ℝ) + 1 < max (u r) 0 := by linarith [(inv_lt_inv₀ ha0 hm0).mp hsub]
  by_contra hle
  have : max (u r) 0 ≤ (m : ℝ) + 1 := max_le (not_le.mp hle).le (by positivity)
  linarith

private lemma coord_lt_one_of_tendsto_cZeroCubeMap {x : ℕ → cZeroSet} {y : cZeroCube}
    (htend : Tendsto (fun r ↦ cZeroCubeMap (x r).1) atTop (𝓝 y.1)) (k : ℕ) :
    (y.1 (Nat.pair k 0) : ℝ) < 1 ∧ (y.1 (Nat.pair k 1) : ℝ) < 1 := by
  have hcoord : ∀ n : ℕ, Tendsto (fun r ↦ (cZeroCubeMap (x r).1 n : ℝ)) atTop (𝓝 (y.1 n : ℝ)) :=
    fun n ↦ (continuous_subtype_val.comp (continuous_apply n : Continuous fun z : HilbertCube ↦
      z n)).continuousAt.tendsto.comp htend
  have habs_large : (y.1 (Nat.pair k 0) : ℝ) = 1 ∨ (y.1 (Nat.pair k 1) : ℝ) = 1 →
      ∀ m : ℕ, ∀ᶠ r in atTop, (m : ℝ) + 1 ≤ |(x r).1 k| := by
    rintro (hy0 | hy1) m
    · have h0 := hcoord (Nat.pair k 0)
      simp_rw [coe_cZeroCubeMap_pair_zero, hy0] at h0
      exact (tendsto_div_one_add_max_one h0 m).mono fun r hr ↦ hr.trans (le_abs_self _)
    · have h1 := hcoord (Nat.pair k 1)
      simp_rw [coe_cZeroCubeMap_pair_one, hy1] at h1
      exact (tendsto_div_one_add_max_one h1 m).mono fun r hr ↦ hr.trans (neg_le_abs _)
  have not_eq_one : ¬ ((y.1 (Nat.pair k 0) : ℝ) = 1 ∨ (y.1 (Nat.pair k 1) : ℝ) = 1) := by
    intro hor
    have hy_one : ∀ m : ℕ, (y.1 (Nat.pair k (m + 2)) : ℝ) = 1 := fun m ↦ by
      have hev : ∀ᶠ r in atTop, (cZeroCubeMap (x r).1 (Nat.pair k (m + 2)) : ℝ) = 1 :=
        (habs_large hor m).mono fun r hr ↦ by
          rw [coe_cZeroCubeMap_pair_add_two]
          have h1 : 1 ≤ |(x r).1 k| - (m : ℝ) := by linarith
          rw [min_eq_left h1, max_eq_right zero_le_one]
      exact tendsto_nhds_unique (hcoord (Nat.pair k (m + 2)))
        (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    have hy_zero : Tendsto (fun m : ℕ ↦ (y.1 (Nat.pair k (m + 2)) : ℝ)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun m : ℕ ↦ Nat.pair k (m + 2)) atTop atTop :=
        tendsto_atTop_mono (fun m ↦ Nat.le_trans (Nat.le_add_right m 2)
          (Nat.right_le_pair k (m + 2))) tendsto_id
      exact (mem_cZeroCube_iff.mp y.2).comp hsub
    have hy_const : Tendsto (fun m : ℕ ↦ (y.1 (Nat.pair k (m + 2)) : ℝ)) atTop (𝓝 1) := by
      simpa only [hy_one] using tendsto_const_nhds
    exact one_ne_zero (tendsto_nhds_unique hy_const hy_zero)
  push Not at not_eq_one
  exact ⟨lt_of_le_of_ne (unitInterval.le_one _) not_eq_one.1,
    lt_of_le_of_ne (unitInterval.le_one _) not_eq_one.2⟩

private lemma cZeroLeftInv_mem_cZeroSet (y : cZeroCube) : cZeroLeftInv y.1 ∈ cZeroSet := by
  rw [mem_cZeroSet_iff]
  have hy_lim := mem_cZeroCube_iff.mp y.2
  have ht0 : Tendsto (fun k : ℕ ↦ (y.1 (Nat.pair k 0) : ℝ)) atTop (𝓝 0) :=
    hy_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.left_le_pair k 0) tendsto_id)
  have ht1 : Tendsto (fun k : ℕ ↦ (y.1 (Nat.pair k 1) : ℝ)) atTop (𝓝 0) :=
    hy_lim.comp (tendsto_atTop_mono (fun k ↦ Nat.left_le_pair k 1) tendsto_id)
  have hdiv0 := ht0.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0) (by norm_num)
  have hdiv1 := ht1.div ((tendsto_const_nhds (x := (1 : ℝ))).sub ht1) (by norm_num)
  rw [cZeroLeftInv_def]
  simpa using hdiv0.sub hdiv1

/-- `cZeroEmbed : cZeroSet → cZeroCube` is a closed topological embedding. -/
theorem isClosedEmbedding_cZeroEmbed : Topology.IsClosedEmbedding cZeroEmbed := by
  have hinj_map : Injective cZeroCubeMap := fun x₁ x₂ h ↦ by
    have hinv := congrArg cZeroLeftInv h
    rwa [cZeroLeftInv_cZeroCubeMap, cZeroLeftInv_cZeroCubeMap] at hinv
  have hind_map : Topology.IsInducing cZeroCubeMap := by
    rw [Topology.isInducing_iff_nhds]
    intro x
    refine le_antisymm continuous_cZeroCubeMap.continuousAt.tendsto.le_comap ?_
    have hcont : ContinuousAt cZeroLeftInv (cZeroCubeMap x) :=
      continuousAt_cZeroLeftInv
        (fun k ↦ by rw [coe_cZeroCubeMap_pair_zero]; exact cZeroCubeCoordVal_lt_one_zero x k)
        (fun k ↦ by rw [coe_cZeroCubeMap_pair_one]; exact cZeroCubeCoordVal_lt_one_one x k)
    have hle : Filter.comap cZeroCubeMap (𝓝 (cZeroCubeMap x)) ≤
        Filter.comap cZeroCubeMap (Filter.comap cZeroLeftInv (𝓝 x)) :=
      Filter.comap_mono (by simpa only [cZeroLeftInv_cZeroCubeMap] using hcont.tendsto.le_comap)
    have hcomp : cZeroLeftInv ∘ cZeroCubeMap = id := funext cZeroLeftInv_cZeroCubeMap
    simpa only [Filter.comap_comap, hcomp, Filter.comap_id] using hle
  have hemb : Topology.IsEmbedding cZeroEmbed :=
    Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
      ((⟨hind_map, hinj_map⟩ : Topology.IsEmbedding cZeroCubeMap).comp
        Topology.IsEmbedding.subtypeVal)
  refine ⟨hemb, IsSeqClosed.isClosed fun z y hz_mem hz_tend ↦ ?_⟩
  choose x hx using hz_mem
  have hval_tend : Tendsto (fun r ↦ cZeroCubeMap (x r).1) atTop (𝓝 y.1) :=
    (continuous_subtype_val.continuousAt.tendsto.comp hz_tend).congr fun r ↦ by
      dsimp only [Function.comp_def]; rw [← hx r, coe_cZeroEmbed]
  have hy01 := coord_lt_one_of_tendsto_cZeroCubeMap hval_tend
  have hcont_y := continuousAt_cZeroLeftInv (fun k ↦ (hy01 k).1) (fun k ↦ (hy01 k).2)
  have hx_tend : Tendsto (fun r ↦ (x r).1) atTop (𝓝 (cZeroLeftInv y.1)) :=
    (hcont_y.tendsto.comp hval_tend).congr fun r ↦ cZeroLeftInv_cZeroCubeMap (x r).1
  have h_eq : cZeroCubeMap (cZeroLeftInv y.1) = y.1 :=
    tendsto_nhds_unique (continuous_cZeroCubeMap.continuousAt.tendsto.comp hx_tend) hval_tend
  exact ⟨⟨cZeroLeftInv y.1, cZeroLeftInv_mem_cZeroSet y⟩,
    Subtype.ext (by rw [coe_cZeroEmbed, h_eq])⟩

/-- For every `n : ℕ∞` with `2 ≤ n`, `cZeroSet` ($c_0$) embeds as a closed subspace of
`homogeneousContinua n` ($\mathcal{H}(I^n)$). -/
theorem exists_closedEmbedding_cZeroSet_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    ∃ f : cZeroSet → homogeneousContinua n, Topology.IsClosedEmbedding f := by
  obtain ⟨g, hg⟩ := exists_closedEmbedding_cZeroCube_homogeneousContinua hn
  exact ⟨g ∘ cZeroEmbed, hg.comp isClosedEmbedding_cZeroEmbed⟩

/-- For every `n : ℕ∞` with `2 ≤ n`, `cZeroSet` ($c_0$) embeds as a closed subspace of
`homogeneousContinuaInHyperspace n` ($\mathcal{H}(I^n)$ inside $2^{I^n}$). -/
theorem exists_closedEmbedding_cZeroSet_homogeneousContinuaInHyperspace {n : ℕ∞} (hn : 2 ≤ n) :
    ∃ f : cZeroSet → homogeneousContinuaInHyperspace n, Topology.IsClosedEmbedding f := by
  obtain ⟨f, hf⟩ := exists_closedEmbedding_cZeroSet_homogeneousContinua hn
  let e : homogeneousContinua n ≃ₜ homogeneousContinuaInHyperspace n :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (homogeneousContinua n)).trans
      (Homeomorph.setCongr (homogeneousContinuaInHyperspace_def n).symm)
  exact ⟨e ∘ f, e.isClosedEmbedding.comp hf⟩

/-!
### Part 2: $\boldsymbol{\Pi}^0_3$-Completeness of $c_0$ and Lavrentiev Non-$G_{\delta\sigma}$
-/

private noncomputable def matrixToSeq (α : ℕ → ℕ → Bool) (n : ℕ) : ℝ :=
  if α (Nat.unpair n).1 (Nat.unpair n).2 then 1 / (((Nat.unpair n).1 : ℝ) + 1) else 0

/-- The canonical `∀∃∀` Cantor-matrix set `Descriptive.eventuallyFalseMatrix` is Wadge reducible
to `cZeroSet` ($c_0 \subseteq \mathbb{R}^\omega$). -/
theorem wadgeReducible_eventuallyFalseMatrix_cZeroSet :
    TopologicalSpace.WadgeReducible Descriptive.eventuallyFalseMatrix cZeroSet := by
  refine ⟨matrixToSeq, continuous_pi fun n ↦ ?_, ?_⟩
  · have hcoord : Continuous fun α : ℕ → ℕ → Bool ↦ α (Nat.unpair n).1 (Nat.unpair n).2 :=
      (continuous_apply (Nat.unpair n).2).comp (continuous_apply (Nat.unpair n).1)
    exact (continuous_of_discreteTopology : Continuous fun b : Bool ↦
      if b then 1 / (((Nat.unpair n).1 : ℝ) + 1) else 0).comp hcoord
  · ext α
    rw [mem_preimage, mem_cZeroSet_iff, Descriptive.mem_eventuallyFalseMatrix_iff,
      Metric.tendsto_atTop]
    constructor
    · intro h m
      have hpos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
      obtain ⟨N₀, hN₀⟩ := h (1 / (2 * ((m : ℝ) + 1))) hpos
      refine ⟨N₀, fun k hk ↦ ?_⟩
      have hpair : N₀ ≤ Nat.pair m k := hk.trans (Nat.right_le_pair m k)
      have hdist := hN₀ (Nat.pair m k) hpair
      rw [Real.dist_eq, sub_zero] at hdist
      by_contra htrue
      have hα : α m k = true := Bool.eq_true_of_not_eq_false htrue
      have hval : matrixToSeq α (Nat.pair m k) = 1 / ((m : ℝ) + 1) := by
        simp [matrixToSeq, Nat.unpair_pair, hα]
      rw [hval, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))] at hdist
      have hle : 1 / (2 * ((m : ℝ) + 1)) < 1 / ((m : ℝ) + 1) := by
        have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        rw [div_lt_div_iff₀ (by positivity) hm0]
        linarith
      linarith
    · intro h ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      choose N hN using h
      refine ⟨(Finset.range M ×ˢ Finset.range ((Finset.range M).sup N)).sup
        (fun p ↦ Nat.pair p.1 p.2) + 1, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      set m := (Nat.unpair n).1
      set k := (Nat.unpair n).2
      have hzero : α m k = false → |matrixToSeq α n| < ε := fun hf ↦ by
        simpa [matrixToSeq, m, k, hf] using hε
      by_cases hm : M ≤ m
      · by_cases hα : α m k = true
        · have hval : matrixToSeq α n = 1 / ((m : ℝ) + 1) := by simp [matrixToSeq, m, k, hα]
          rw [hval, abs_of_pos (by positivity)]
          exact (one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hm 1)).trans_lt hM
        · exact hzero (Bool.eq_false_of_not_eq_true hα)
      · have hk := (nat_unpair_out_of_box M ((Finset.range M).sup N) n hn).resolve_left hm
        exact hzero (hN m k ((Finset.le_sup (f := N) (Finset.mem_range.mpr (not_le.mp hm))).trans
          hk))

/-- `cZeroSet` is boldface $\boldsymbol{\Pi}^0_3$-hard in `ℕ → ℝ`. -/
theorem isBoldfacePi0Hard_three_cZeroSet : Descriptive.IsBoldfacePi0Hard 3 cZeroSet :=
  Descriptive.isBoldfacePi0Hard_three_eventuallyFalseMatrix.of_wadgeReducible
    wadgeReducible_eventuallyFalseMatrix_cZeroSet

/-- `cZeroSet` is not a countable union of $G_\delta$ subsets of `ℕ → ℝ`. -/
theorem not_exists_isGδ_iUnion_cZeroSet :
    ¬ ∃ G : ℕ → Set (ℕ → ℝ), (∀ k : ℕ, IsGδ (G k)) ∧ cZeroSet = ⋃ k : ℕ, G k :=
  isBoldfacePi0Hard_three_cZeroSet.not_exists_isGδ_iUnion

/-- `cZeroSet` belongs to $\boldsymbol{\Pi}^0_3$ ($F_{\sigma\delta}$) in `ℕ → ℝ`. -/
theorem isBoldfacePi0_three_cZeroSet : Descriptive.IsBoldfacePi0 3 cZeroSet := by
  let F : ℕ → ℕ → Set (ℕ → ℝ) := fun m N ↦
    {x : ℕ → ℝ | ∀ k : ℕ, N ≤ k → |x k| ≤ 1 / ((m : ℝ) + 1)}
  have hF_closed : ∀ m N : ℕ, IsClosed (F m N) := fun m N ↦ by
    have h_eq : F m N =
        ⋂ k : ℕ, ⋂ (_ : N ≤ k), (fun x : ℕ → ℝ ↦ |x k|) ⁻¹' Set.Iic (1 / ((m : ℝ) + 1)) := by
      ext x
      simp [F]
    rw [h_eq]
    exact isClosed_iInter fun k ↦ isClosed_iInter fun _ ↦
      isClosed_Iic.preimage (continuous_apply k).abs
  have hc_eq : cZeroSet = ⋂ m : ℕ, ⋃ N : ℕ, F m N := by
    ext x
    rw [mem_cZeroSet_iff, Metric.tendsto_atTop]
    simp only [mem_iInter, mem_iUnion, F, mem_ofPred_eq]
    constructor
    · intro hx m
      obtain ⟨N, hN⟩ := hx (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq, sub_zero] using (hN k hk).le⟩
    · intro hx ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨N, hN⟩ := hx m
      exact ⟨N, fun k hk ↦ by simpa [Real.dist_eq, sub_zero] using (hN k hk).trans_lt hm⟩
  rw [hc_eq]
  refine Descriptive.IsBoldfacePi0.iInter_nat fun m ↦ ?_
  refine Descriptive.IsBoldfaceSigma0.isBoldfacePi0_succ ?_
  exact Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mpr ⟨F m, hF_closed m, rfl⟩

/-- `cZeroSet` is boldface $\boldsymbol{\Pi}^0_3$-complete in `ℕ → ℝ`. -/
theorem isBoldfacePi0Complete_three_cZeroSet : Descriptive.IsBoldfacePi0Complete 3 cZeroSet :=
  ⟨isBoldfacePi0_three_cZeroSet, isBoldfacePi0Hard_three_cZeroSet⟩

/-- For every `n : ℕ∞` with `2 ≤ n`, `homogeneousContinua n` ($\mathcal{H}(I^n)$) is not a
countable union of $G_\delta$ subsets of `ContinuumSpace n` ($C(I^n)$). -/
theorem not_exists_isGδ_iUnion_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    ¬ ∃ G : ℕ → Set (ContinuumSpace n),
      (∀ k : ℕ, IsGδ (G k)) ∧ homogeneousContinua n = ⋃ k : ℕ, G k := by
  obtain ⟨f, hf⟩ := exists_closedEmbedding_cZeroSet_homogeneousContinua hn
  let g : cZeroSet → ContinuumSpace n := Subtype.val ∘ f
  let B : Set (ContinuumSpace n) := Set.range g
  have hBS : B ⊆ homogeneousContinua n := by
    rintro _ ⟨x, rfl⟩
    exact (f x).2
  have hB_closed :
      IsClosed ((Subtype.val : homogeneousContinua n → ContinuumSpace n) ⁻¹' B) := by
    have hpre :
        (Subtype.val : homogeneousContinua n → ContinuumSpace n) ⁻¹' B = Set.range f := by
      ext y
      simp only [B, g, mem_preimage, mem_range, Function.comp_apply]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨x, Subtype.ext hx⟩
      · rintro ⟨x, rfl⟩
        exact ⟨x, rfl⟩
    rw [hpre]
    exact hf.isClosed_range
  have hg_emb : Topology.IsEmbedding g := Topology.IsEmbedding.subtypeVal.comp hf.isEmbedding
  let e : cZeroSet ≃ₜ B := hg_emb.toHomeomorph.trans (Homeomorph.setCongr rfl)
  exact not_exists_isGδ_iUnion_of_closed_homeomorph_copy hBS hB_closed e
    not_exists_isGδ_iUnion_cZeroSet

/-- For every `n : ℕ∞` with `2 ≤ n`, `homogeneousContinua n` is boldface
$\boldsymbol{\Pi}^0_3$-hard in `ContinuumSpace n` ($C(I^n)$). -/
theorem isBoldfacePi0Hard_three_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    Descriptive.IsBoldfacePi0Hard 3 (homogeneousContinua n) := by
  have h1 : TopologicalSpace.WadgeReducible cZeroSet cZeroCube := by
    refine ⟨cZeroCubeMap, continuous_cZeroCubeMap, ?_⟩
    ext x
    refine ⟨fun hx ↦ ?_, cZeroCubeMap_mem_cZeroCube⟩
    have hmem := cZeroLeftInv_mem_cZeroSet ⟨cZeroCubeMap x, hx⟩
    rwa [cZeroLeftInv_cZeroCubeMap] at hmem
  have h2 : TopologicalSpace.WadgeReducible cZeroCube (homogeneousContinua n) :=
    ⟨sawtoothN n hn, (isClosedEmbedding_sawtoothN hn).continuous,
      Set.ext fun x ↦ sawtoothN_mem_homogeneousContinua_iff hn⟩
  exact isBoldfacePi0Hard_three_cZeroSet.of_wadgeReducible (h1.trans h2)

/-- For every `n : ℕ∞` with `2 ≤ n`, `homogeneousContinuaInHyperspace n` ($\mathcal{H}(I^n)$
viewed in $2^{I^n}$) is boldface $\boldsymbol{\Pi}^0_3$-hard in `CompactSubsets n`. -/
theorem isBoldfacePi0Hard_three_homogeneousContinuaInHyperspace {n : ℕ∞} (hn : 2 ≤ n) :
    Descriptive.IsBoldfacePi0Hard 3 (homogeneousContinuaInHyperspace n) := by
  have hpre :
      (Subtype.val : ContinuumSpace n → CompactSubsets n) ⁻¹'
        homogeneousContinuaInHyperspace n = homogeneousContinua n := by
    rw [homogeneousContinuaInHyperspace_def]
    exact Subtype.val_injective.preimage_image _
  exact Descriptive.IsBoldfacePi0Hard.of_preimage_subtype_val
    (hpre ▸ isBoldfacePi0Hard_three_homogeneousContinua hn)

/-- For every `n : ℕ∞` with `2 ≤ n`, `homogeneousContinuaInHyperspace n` ($\mathcal{H}(I^n)$
viewed in $2^{I^n}$) is not a countable union of $G_\delta$ subsets of `CompactSubsets n`. -/
theorem not_exists_isGδ_iUnion_homogeneousContinuaInHyperspace {n : ℕ∞} (hn : 2 ≤ n) :
    ¬ ∃ G : ℕ → Set (CompactSubsets n),
      (∀ k : ℕ, IsGδ (G k)) ∧ homogeneousContinuaInHyperspace n = ⋃ k : ℕ, G k :=
  (isBoldfacePi0Hard_three_homogeneousContinuaInHyperspace hn).not_exists_isGδ_iUnion

/-! ### Part 3: Main Theorem and Concrete Benchmarks ($2 \le n \le \omega$) -/

/-- **Main Theorem**: For every `n : ℕ∞` with `2 ≤ n`, the space `homogeneousContinua n`
($\mathcal{H}(I^n)$) is a $\boldsymbol{\Sigma}^1_1$ (analytic) subset of `ContinuumSpace n`
($C(I^n)$), contains a closed homeomorphic copy of `cZeroSet` ($c_0$), and consequently is
neither a countable union of $G_\delta$ sets ($G_{\delta\sigma}$) nor $\boldsymbol{\Sigma}^0_3$
(i.e. it is $\boldsymbol{\Pi}^0_3$-hard). -/
theorem mainTheorem_homogeneousContinua {n : ℕ∞} (hn : 2 ≤ n) :
    Descriptive.IsProjectiveSigma 1 (homogeneousContinua n) ∧
      MeasureTheory.AnalyticSet (homogeneousContinua n) ∧
      (∃ f : cZeroSet → homogeneousContinua n, Topology.IsClosedEmbedding f) ∧
      ¬ (∃ G : ℕ → Set (ContinuumSpace n),
        (∀ k : ℕ, IsGδ (G k)) ∧ homogeneousContinua n = ⋃ k : ℕ, G k) ∧
      Descriptive.IsBoldfacePi0Hard 3 (homogeneousContinua n) :=
  ⟨isProjectiveSigma_one_homogeneousContinua n,
    analyticSet_homogeneousContinua n,
    exists_closedEmbedding_cZeroSet_homogeneousContinua hn,
    not_exists_isGδ_iUnion_homogeneousContinua hn,
    isBoldfacePi0Hard_three_homogeneousContinua hn⟩

/-- **Main Theorem (finite-dimensional cubes $I^n$, $2 \le n < \omega$)**: specialization of
`mainTheorem_homogeneousContinua` to every finite dimension `n : ℕ` with `2 ≤ n`. -/
theorem mainTheorem_homogeneousContinua_finite (n : ℕ) (hn : 2 ≤ n) :
    Descriptive.IsProjectiveSigma 1 (homogeneousContinua (n : ℕ∞)) ∧
      MeasureTheory.AnalyticSet (homogeneousContinua (n : ℕ∞)) ∧
      (∃ f : cZeroSet → homogeneousContinua (n : ℕ∞), Topology.IsClosedEmbedding f) ∧
      ¬ (∃ G : ℕ → Set (ContinuumSpace (n : ℕ∞)),
        (∀ k : ℕ, IsGδ (G k)) ∧ homogeneousContinua (n : ℕ∞) = ⋃ k : ℕ, G k) ∧
      Descriptive.IsBoldfacePi0Hard 3 (homogeneousContinua (n : ℕ∞)) :=
  mainTheorem_homogeneousContinua (by exact_mod_cast hn)

/-- **Main Theorem (Hilbert cube $I^\omega$, $n = \top$)**: specialization of
`mainTheorem_homogeneousContinua` to `n = ⊤`. -/
theorem mainTheorem_homogeneousContinua_hilbertCube :
    Descriptive.IsProjectiveSigma 1 (homogeneousContinua ⊤) ∧
      MeasureTheory.AnalyticSet (homogeneousContinua ⊤) ∧
      (∃ f : cZeroSet → homogeneousContinua ⊤, Topology.IsClosedEmbedding f) ∧
      ¬ (∃ G : ℕ → Set (ContinuumSpace ⊤),
        (∀ k : ℕ, IsGδ (G k)) ∧ homogeneousContinua ⊤ = ⋃ k : ℕ, G k) ∧
      Descriptive.IsBoldfacePi0Hard 3 (homogeneousContinua ⊤) :=
  mainTheorem_homogeneousContinua le_top

/-- Positive benchmark check: the zero sequence `0 : ℕ → ℝ` belongs to `cZeroSet`. -/
theorem zero_mem_cZeroSet : (0 : ℕ → ℝ) ∈ cZeroSet := by
  rw [mem_cZeroSet_iff]
  change Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0)
  exact tendsto_const_nhds

/-- Negative benchmark check: the constant-one sequence `1 : ℕ → ℝ` does not belong to
`cZeroSet`. -/
theorem one_notMem_cZeroSet : (1 : ℕ → ℝ) ∉ cZeroSet := fun h ↦ by
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique h1 (mem_cZeroSet_iff.mp h))

/-- `cZeroCubeMap` sends `0 : ℕ → ℝ` to `hilbertCubeZero`. -/
theorem cZeroCubeMap_zero : cZeroCubeMap (0 : ℕ → ℝ) = hilbertCubeZero := by
  ext n
  rw [coe_cZeroCubeMap_eq_coordVal, coe_hilbertCubeZero_apply]
  cases (Nat.unpair n).2 with
  | zero => simp [cZeroCubeCoordVal]
  | succ j' => cases j' <;> simp [cZeroCubeCoordVal]

/-- Negative benchmark check: `cZeroCubeMap (1 : ℕ → ℝ)` does not belong to `cZeroCube`. -/
theorem cZeroCubeMap_one_notMem_cZeroCube : cZeroCubeMap (1 : ℕ → ℝ) ∉ cZeroCube := by
  intro h
  have hp : Tendsto (fun k : ℕ ↦ Nat.pair k 0) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.left_le_pair k 0) tendsto_id
  have ht : Tendsto (fun k : ℕ ↦ (cZeroCubeMap (1 : ℕ → ℝ) (Nat.pair k 0) : ℝ))
      atTop (𝓝 0) :=
    (mem_cZeroCube_iff.mp h).comp hp
  have hhalf : (fun k : ℕ ↦ (cZeroCubeMap (1 : ℕ → ℝ) (Nat.pair k 0) : ℝ)) =
      fun _ ↦ (1 / 2 : ℝ) := by
    ext k
    rw [coe_cZeroCubeMap_pair_zero]
    norm_num
  rw [hhalf] at ht
  exact (by norm_num : (1 / 2 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds ht)

/-- Non-vacuity and negative benchmark bundle for `2 ≤ n`: witnesses that `circleContinuum n hn`
lies in `homogeneousContinua n`, `cZeroEmbed` maps `0 ∈ cZeroSet` to `hilbertCubeZero` whose
sawtooth image lies in `homogeneousContinua n`, while
`segmentContinuum n hn ∉ homogeneousContinua n` and `(1 : ℕ → ℝ) ∉ cZeroSet`. -/
theorem homogeneousContinua_nonVacuity_benchmarks {n : ℕ∞} (hn : 2 ≤ n) :
    circleContinuum n hn ∈ homogeneousContinua n ∧
      (0 : ℕ → ℝ) ∈ cZeroSet ∧
      (cZeroEmbed ⟨0, zero_mem_cZeroSet⟩).1 = hilbertCubeZero ∧
      sawtoothN n hn (cZeroEmbed ⟨0, zero_mem_cZeroSet⟩).1 ∈ homogeneousContinua n ∧
      segmentContinuum n hn ∉ homogeneousContinua n ∧
      (1 : ℕ → ℝ) ∉ cZeroSet := by
  refine ⟨circleContinuum_mem_homogeneousContinua hn, zero_mem_cZeroSet, ?_, ?_,
    segmentContinuum_notMem_homogeneousContinua hn, one_notMem_cZeroSet⟩
  · rw [coe_cZeroEmbed, cZeroCubeMap_zero]
  · rw [coe_cZeroEmbed, cZeroCubeMap_zero]
    exact sawtoothN_hilbertCubeZero_mem_homogeneousContinua hn

end Papers.arxiv_2103_01202
