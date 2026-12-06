module
/-
Source paper attribution (adapted work):
- Author: Zhou Lu
- Title: "A Note on the Representation Power of GHHs"
- Source: arXiv:2101.11286 (v1), https://arxiv.org/abs/2101.11286
- Copyright: Copyright (c) 2021 Zhou Lu (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided as-is without warranties; see Section 5 of CC BY 4.0.
- Adaptation notice: This Lean 4 module is an AI-generated formalization adapted from the above
  source preprint. Changes were made to express the mathematical content in Lean 4.
- Non-endorsement: Neither the original author nor any attribution party endorses this adaptation.
-/

public import Papers.arxiv_2101_11286.Defs
public import Papers.arxiv_2101_11286.UpperBound
public import Papers.arxiv_2101_11286.PeriodicSum

import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Theorem 2.3 and Corollary 3.1: Representation Lower Bound for GHHs and Shallow Neural Networks

This module formalizes the main theorems of Zhou Lu, *"A Note on the Representation Power of GHHs"*
(`arXiv:2101.11286v1`), Sections 2 and 3:

1. **The CPWL Pyramid Function (`pyramidHat`)**:
   We construct $g(x) \triangleq \max\{0, 1 - \|x\|_\infty\}$ on `EuclideanSpace ℝ (Fin n)`, where
   $\|x\|_\infty = \max_{1 \le i \le n} |x_i|$ (`linfNorm`), and prove:
   - `isCPWL_linfNorm` and `isCPWL_pyramidHat`: $g$ is a continuous piecewise linear (CPWL)
     function on $\mathbb{R}^n$.
   - `hasCompactSupport_pyramidHat` and `integrable_pyramidHat`: $g$ has compact support contained
     in the closed Euclidean ball of radius $\sqrt{n}$ and is Lebesgue integrable on $\mathbb{R}^n$.
   - `integral_pyramidHat_pos`: $\int_{\mathbb{R}^n} g(x) \, dx > 0$.

2. **Theorem 2.3 (GHH Representation Lower Bound)**:
   - `not_isOrderHH_sub_two_pyramidHat`: for every $n \ge 2$, the CPWL function `pyramidHat` cannot
     be represented by any $(n - 2)$-order hinging hyperplane ($(n - 2)$-HH) model.
   - `exists_isCPWL_not_isOrderHH_sub_two`: for every $n \ge 2$, there exists a CPWL function
     $g : \mathbb{R}^n \to \mathbb{R}$ that cannot be represented by any $(n - 2)$-HH model.
   - `sub_one_le_of_forall_isCPWL_isOrderHH`: for $n \ge 2$, if $k$-order HH models represent all
     CPWL functions on $\mathbb{R}^n$, then $k \ge n - 1$.

3. **Corollary 3.1 (Limitation of Shallow Neural Networks on $\mathbb{R}^n$)**:
   - `not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork` and
     `not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`: for $n \ge 2$, any
     integrable function $f : \mathbb{R}^n \to \mathbb{R}$, and any one-hidden-layer neural network
     $g(x) = \sum_{j=1}^m c_j \sigma(w_j^\top x + b_j)$, either $f - g$ is non-integrable or
     $g = 0$ almost everywhere and $\int_{\mathbb{R}^n} |f - g| = \int_{\mathbb{R}^n} |f|$.
   - `lintegral_sub_shallowNetwork_eq_top_or_eq`,
     `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`, and
     `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`: for a.e.-measurable
     networks (in particular, any Borel measurable activation $\sigma$),
     $\int_{\mathbb{R}^n} |f - g| = \infty$ or
     $\int_{\mathbb{R}^n} |f - g| = \int_{\mathbb{R}^n} |f|$ in $\mathbb{R}_{\ge 0}^\infty$,
     and likewise with an explicit additive output bias $c_0 \in \mathbb{R}$.

## Main declarations

* `Papers.arxiv_2101_11286.linfNorm`, `Papers.arxiv_2101_11286.pyramidHat`,
  `Papers.arxiv_2101_11286.isCPWL_pyramidHat`,
  `Papers.arxiv_2101_11286.exists_polyhedral_cover_pyramidHat_card_le`,
  `Papers.arxiv_2101_11286.integrable_pyramidHat`,
  `Papers.arxiv_2101_11286.integral_pyramidHat_pos`:
  the CPWL witness $g(x) = \max\{0, 1 - \|x\|_\infty\}$ with at most $4n \le 2^{n+1}$ ($n \ge 2$)
  convex polyhedral affine regions, compact support, and strictly positive Lebesgue integral.
* `Papers.arxiv_2101_11286.not_isOrderHH_sub_two_pyramidHat`,
  `Papers.arxiv_2101_11286.exists_isCPWL_not_isOrderHH_sub_two`,
  `Papers.arxiv_2101_11286.sub_one_le_of_forall_isCPWL_isOrderHH`:
  Theorem 2.3, proving that for $n \ge 2$ no $(n - 2)$-HH model represents
  all CPWL functions on $\mathbb{R}^n$.
* `Papers.arxiv_2101_11286.not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`,
  `Papers.arxiv_2101_11286.not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`,
  `Papers.arxiv_2101_11286.lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`,
  `Papers.arxiv_2101_11286.lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`,
  `Papers.arxiv_2101_11286.lintegral_sub_shallowNetwork_eq_top_or_eq`,
  `Papers.arxiv_2101_11286.lintegral_sub_add_const_mem_hypothesisSpace_eq_top_or_eq`,
  `Papers.arxiv_2101_11286.exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne`:
  Corollary 3.1, proving global $L^1(\mathbb{R}^n)$ approximation impossibility
  for one-hidden-layer neural networks on $\mathbb{R}^n$ ($n \ge 2$), together with a
  counterexample showing why measurability of $\sigma$ is strictly necessary in the extended-real
  `lintegral` form.

## Source correspondence

* `main.tex` (`arXiv:2101.11286v1`):
  * Theorem 2.3 (`main.tex:143-150`) — `pyramidHat`,
    `exists_polyhedral_cover_pyramidHat_card_le`, `not_isOrderHH_sub_two_pyramidHat`,
    `exists_isCPWL_not_isOrderHH_sub_two`, `sub_one_le_of_forall_isCPWL_isOrderHH`.
  * Corollary 3.1 (`main.tex:154-162`) —
    `not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`,
    `not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`,
    `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`,
    `lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`,
    `lintegral_sub_shallowNetwork_eq_top_or_eq`,
    `lintegral_sub_add_const_mem_hypothesisSpace_eq_top_or_eq`.

## Formalization notes

In `main.tex:154-159` (Corollary 3.1), the Bochner-integrability forms
(`not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace`,
`not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork`) require no measurability hypothesis
on $\sigma$ or $g$, whereas the extended-real lower Lebesgue integral (`lintegral`) forms
(`lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable`,
`lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`) assume `AEMeasurable g` / `Measurable σ`, which is
strictly necessary (`exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne` constructs a
non-measurable Bernstein-set activation $\sigma = \mathbf{1}_B$ and integrable target
$f = \mathbf{1}_{[0,1)^n}$ with $\int^- |f - g| = 0 \notin \{\infty, \int^- |f|\}$).
-/

public section

namespace Papers.arxiv_2101_11286

open scoped ENNReal NNReal InnerProductSpace
open MeasureTheory Set

/-! ### The $\ell^\infty$ Norm and the CPWL Function $g(x) = \max\{0, 1 - \|x\|_\infty\}$ -/

section PyramidHat

variable {n : ℕ}

/-- The $\ell^\infty$ coordinate norm $\|x\|_\infty = \max_{1 \le i \le n} |x_i|$ on
`EuclideanSpace ℝ (Fin n)` (taking value `0` when `n = 0`). -/
noncomputable def linfNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (((Finset.univ.sup fun i : Fin n ↦ Real.toNNReal |x.ofLp i|) : ℝ≥0) : ℝ)

theorem linfNorm_def (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = (((Finset.univ.sup fun i : Fin n ↦ Real.toNNReal |x.ofLp i|) : ℝ≥0) : ℝ) := by
  rfl

/-- `linfNorm x` agrees with the canonical sup norm `‖x.ofLp‖` on `Fin n → ℝ`. -/
theorem linfNorm_eq_norm_ofLp (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = ‖x.ofLp‖ := by
  rw [linfNorm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ ?_
  ext
  simp

/-- The $\ell^\infty$ norm `linfNorm x` is always nonnegative. -/
theorem linfNorm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfNorm x :=
  NNReal.coe_nonneg _

@[simp]
theorem linfNorm_zero : linfNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [linfNorm_def]

/-- Every coordinate $|x_i|$ is bounded above by `linfNorm x`. -/
theorem abs_ofLp_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ linfNorm x := by
  have hle : Real.toNNReal |x.ofLp i| ≤
      Finset.univ.sup fun j : Fin n ↦ Real.toNNReal |x.ofLp j| :=
    Finset.le_sup (f := fun j : Fin n ↦ Real.toNNReal |x.ofLp j|) (Finset.mem_univ i)
  have hcoe : ((Real.toNNReal |x.ofLp i| : ℝ≥0) : ℝ) ≤ linfNorm x :=
    NNReal.coe_le_coe.mpr hle
  rwa [Real.coe_toNNReal |x.ofLp i| (abs_nonneg _)] at hcoe

/-- When $n > 0$, `linfNorm x` equals the finite supremum $\max_{i \in \mathrm{Fin}\, n} |x_i|$. -/
theorem linfNorm_eq_sup' (hn : 0 < n) (x : EuclideanSpace ℝ (Fin n)) :
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x.ofLp i|) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  refine le_antisymm ?_ ?_
  · set M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x.ofLp i|)
    have hM_nonneg : 0 ≤ M := by
      obtain ⟨i₀, hi₀⟩ := Finset.univ_nonempty (α := Fin n)
      exact (abs_nonneg (x.ofLp i₀)).trans
        (Finset.le_sup' (fun i : Fin n ↦ |x.ofLp i|) hi₀)
    have hsup : (Finset.univ.sup fun i : Fin n ↦ Real.toNNReal |x.ofLp i|) ≤ Real.toNNReal M := by
      refine Finset.sup_le fun i hi ↦ Real.toNNReal_mono ?_
      exact Finset.le_sup' (fun j : Fin n ↦ |x.ofLp j|) hi
    have hcoe : linfNorm x ≤ ((Real.toNNReal M : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr hsup
    rwa [Real.coe_toNNReal M hM_nonneg] at hcoe
  · exact Finset.sup'_le Finset.univ_nonempty (fun i : Fin n ↦ |x.ofLp i|) fun i _ ↦
      abs_ofLp_le_linfNorm x i

/-- Each coordinate evaluation $x \mapsto x_i$ on `EuclideanSpace ℝ (Fin n)` is a CPWL function. -/
theorem isCPWL_coord (i : Fin n) :
    IsCPWL (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) =
      fun x : EuclideanSpace ℝ (Fin n) ↦
        inner ℝ (EuclideanSpace.single i (1 : ℝ)) x + 0 := by
    funext x
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [heq]
  exact isCPWL_inner_add_const (EuclideanSpace.single i (1 : ℝ)) 0

/-- The $\ell^\infty$ norm `linfNorm` is a CPWL function on `EuclideanSpace ℝ (Fin n)`. -/
theorem isCPWL_linfNorm (n : ℕ) : IsCPWL (linfNorm (n := n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (linfNorm (n := 0)) = 0 := by
      funext x
      simp [linfNorm]
    rw [hzero]
    exact isCPWL_zero
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have heq : (linfNorm (n := n)) =
        fun x : EuclideanSpace ℝ (Fin n) ↦
          Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x.ofLp i|) := by
      funext x
      exact linfNorm_eq_sup' hn x
    rw [heq]
    exact IsCPWL.finsetSup' Finset.univ_nonempty fun i _ ↦ (isCPWL_coord i).abs

/-- The witness function $g(x) \triangleq \max\{0, 1 - \|x\|_\infty\}$ used in the proof of
Theorem 2.3. -/
noncomputable def pyramidHat (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max 0 (1 - linfNorm x)

theorem pyramidHat_def (x : EuclideanSpace ℝ (Fin n)) :
    pyramidHat x = max 0 (1 - linfNorm x) := by
  rfl

/-- `pyramidHat x` is nonnegative everywhere. -/
theorem pyramidHat_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ pyramidHat x :=
  le_max_left 0 (1 - linfNorm x)

/-- `pyramidHat x` is bounded above by `1` everywhere. -/
theorem pyramidHat_le_one (x : EuclideanSpace ℝ (Fin n)) : pyramidHat x ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [linfNorm_nonneg x]

@[simp]
theorem pyramidHat_zero : pyramidHat (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
  simp [pyramidHat_def]

/-- The witness function $g(x) = \max\{0, 1 - \|x\|_\infty\}$ is a CPWL function on
`EuclideanSpace ℝ (Fin n)`. -/
theorem isCPWL_pyramidHat (n : ℕ) : IsCPWL (pyramidHat (n := n)) :=
  isCPWL_zero.sup ((isCPWL_const 1).sub (isCPWL_linfNorm n))

/-- Explicit affine polyhedral cover for `pyramidHat` matching the region-count bound in the proof
of Theorem 2.3 (`main.tex:147`): for every `n ≥ 2`, `ℝ^n` is covered by `m = 4 * n ≤ 2 ^ (n + 1)`
convex polyhedral regions on each of which `pyramidHat` agrees with an affine functional. -/
theorem exists_polyhedral_cover_pyramidHat_card_le (hn : 2 ≤ n) :
    ∃ (m : ℕ) (C : Fin m → Set (EuclideanSpace ℝ (Fin n)))
      (w : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ),
      m ≤ 2 ^ (n + 1) ∧
      (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
      (⋃ i, C i) = Set.univ ∧
      (∀ i, ∀ x ∈ C i, pyramidHat x = inner ℝ (w i) x + b i) := by
  have h4n : 4 * n ≤ 2 ^ (n + 1) := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk4 : 4 ≤ 2 ^ (k + 1) := by
        have h2 : 2 ^ 3 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      calc
        4 * (k + 1) = 4 * k + 4 := by ring
        _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := Nat.add_le_add ih hk4
        _ = 2 ^ (k + 1 + 1) := by rw [pow_succ]; ring
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i (1 : ℝ)
  have he_inner (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
      inner ℝ (e i) x = x.ofLp i := by
    simp [e, EuclideanSpace.inner_single_left]
  let idxEquiv : Fin 4 × Fin n ≃ Fin (4 * n) := finProdFinEquiv
  let C' : Fin 4 × Fin n → Set (EuclideanSpace ℝ (Fin n)) := fun ⟨t, i⟩ ↦
    match t with
    | ⟨0, _⟩ => {x | 1 ≤ x.ofLp i}
    | ⟨1, _⟩ => {x | x.ofLp i ≤ -1}
    | ⟨2, _⟩ => {x | x.ofLp i ≤ 1 ∧ ∀ j : Fin n, x.ofLp j ≤ x.ofLp i ∧ -x.ofLp j ≤ x.ofLp i}
    | ⟨3, _⟩ => {x | -x.ofLp i ≤ 1 ∧ ∀ j : Fin n, x.ofLp j ≤ -x.ofLp i ∧ -x.ofLp j ≤ -x.ofLp i}
  let w' : Fin 4 × Fin n → EuclideanSpace ℝ (Fin n) := fun ⟨t, i⟩ ↦
    match t with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => -e i
    | ⟨3, _⟩ => e i
  let b' : Fin 4 × Fin n → ℝ := fun ⟨t, _⟩ ↦
    match t with
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => 1
  have hpoly' : ∀ p : Fin 4 × Fin n, TauCeti.IsConvexPolyhedron (C' p) := by
    rintro ⟨⟨t, ht⟩, i⟩
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl
    · have hset : C' (⟨0, ht⟩, i) = {x | affineFunc (-e i) 1 x ≤ 0} := by
        ext x; simp [C', affineFunc_apply, inner_neg_left, he_inner]
      rw [hset]
      exact TauCeti.isConvexPolyhedron_setOf_le (affineFunc (-e i) 1)
    · have hset : C' (⟨1, ht⟩, i) = {x | affineFunc (e i) 1 x ≤ 0} := by
        ext x; simp only [C', affineFunc_apply, he_inner, mem_ofPred_eq]
        constructor <;> intro h <;> linarith
      rw [hset]
      exact TauCeti.isConvexPolyhedron_setOf_le (affineFunc (e i) 1)
    · let g : Unit ⊕ (Fin n ⊕ Fin n) → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun s ↦
        match s with
        | Sum.inl () => affineFunc (e i) (-1)
        | Sum.inr (Sum.inl j) => affineFunc (e j - e i) 0
        | Sum.inr (Sum.inr j) => affineFunc (-e j - e i) 0
      have hset : C' (⟨2, ht⟩, i) = {x | ∀ s, g s x ≤ 0} := by
        ext x
        simp only [C', Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, hj⟩ s
          rcases s with ⟨⟩ | j | j
          · simp [g, affineFunc_apply, he_inner]; linarith
          · simp [g, affineFunc_apply, inner_sub_left, he_inner]; linarith [(hj j).1]
          · simp [g, affineFunc_apply, inner_sub_left, inner_neg_left, he_inner]
            linarith [(hj j).2]
        · intro hs
          refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
          · have h0 := hs (Sum.inl ()); simp [g, affineFunc_apply, he_inner] at h0; linarith
          · have h1 := hs (Sum.inr (Sum.inl j))
            simp [g, affineFunc_apply, inner_sub_left, he_inner] at h1; linarith
          · have h2 := hs (Sum.inr (Sum.inr j))
            simp [g, affineFunc_apply, inner_sub_left, inner_neg_left, he_inner] at h2; linarith
      rw [hset]
      exact TauCeti.isConvexPolyhedron_setOf_forall g
    · let g : Unit ⊕ (Fin n ⊕ Fin n) → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun s ↦
        match s with
        | Sum.inl () => affineFunc (-e i) (-1)
        | Sum.inr (Sum.inl j) => affineFunc (e j + e i) 0
        | Sum.inr (Sum.inr j) => affineFunc (-e j + e i) 0
      have hset : C' (⟨3, ht⟩, i) = {x | ∀ s, g s x ≤ 0} := by
        ext x
        simp only [C', Set.mem_ofPred_eq]
        constructor
        · rintro ⟨h1, hj⟩ s
          rcases s with ⟨⟩ | j | j
          · simp [g, affineFunc_apply, inner_neg_left, he_inner]; linarith
          · simp [g, affineFunc_apply, inner_add_left, he_inner]; linarith [(hj j).1]
          · simp [g, affineFunc_apply, inner_add_left, inner_neg_left, he_inner]
            linarith [(hj j).2]
        · intro hs
          refine ⟨?_, fun j ↦ ⟨?_, ?_⟩⟩
          · have h0 := hs (Sum.inl ())
            simp [g, affineFunc_apply, inner_neg_left, he_inner] at h0; linarith
          · have h1 := hs (Sum.inr (Sum.inl j))
            simp [g, affineFunc_apply, inner_add_left, he_inner] at h1; linarith
          · have h2 := hs (Sum.inr (Sum.inr j))
            simp [g, affineFunc_apply, inner_add_left, inner_neg_left, he_inner] at h2; linarith
      rw [hset]
      exact TauCeti.isConvexPolyhedron_setOf_forall g
  have hcov' : ∀ x : EuclideanSpace ℝ (Fin n), ∃ p : Fin 4 × Fin n, x ∈ C' p := by
    intro x
    have hn_pos : 0 < n := by omega
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ |x.ofLp j|)
    have hlinf_eq : linfNorm x = |x.ofLp i| := (linfNorm_eq_sup' hn_pos x).trans hi
    rcases le_total 1 |x.ofLp i| with hge | hle
    · rcases le_total 0 (x.ofLp i) with hpos | hneg
      · refine ⟨(⟨0, by decide⟩, i), ?_⟩
        rw [abs_of_nonneg hpos] at hge
        exact hge
      · refine ⟨(⟨1, by decide⟩, i), ?_⟩
        rw [abs_of_nonpos hneg] at hge
        change x.ofLp i ≤ -1
        linarith
    · rcases le_total 0 (x.ofLp i) with hpos | hneg
      · refine ⟨(⟨2, by decide⟩, i), ?_, fun j ↦ ?_⟩
        · rw [abs_of_nonneg hpos] at hle; exact hle
        · have hj : |x.ofLp j| ≤ x.ofLp i := by
            rw [← abs_of_nonneg hpos, ← hlinf_eq]; exact abs_ofLp_le_linfNorm x j
          exact ⟨(le_abs_self _).trans hj, (neg_le_abs _).trans hj⟩
      · refine ⟨(⟨3, by decide⟩, i), ?_, fun j ↦ ?_⟩
        · rw [abs_of_nonpos hneg] at hle; exact hle
        · have hj : |x.ofLp j| ≤ -x.ofLp i := by
            rw [← abs_of_nonpos hneg, ← hlinf_eq]; exact abs_ofLp_le_linfNorm x j
          exact ⟨(le_abs_self _).trans hj, (neg_le_abs _).trans hj⟩
  have heq' : ∀ p : Fin 4 × Fin n, ∀ x ∈ C' p,
      pyramidHat x = inner ℝ (w' p) x + b' p := by
    rintro ⟨⟨t, ht⟩, i⟩ x hx
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl
    · have h1 : 1 ≤ linfNorm x := by
        have hxi : 1 ≤ x.ofLp i := hx
        exact (hxi.trans (le_abs_self _)).trans (abs_ofLp_le_linfNorm x i)
      simp [pyramidHat_def, w', b', max_eq_left (by linarith : 1 - linfNorm x ≤ 0)]
    · have h1 : 1 ≤ linfNorm x := by
        have hxi : x.ofLp i ≤ -1 := hx
        have habs : 1 ≤ |x.ofLp i| := by
          have : 1 ≤ -x.ofLp i := by linarith
          exact this.trans (neg_le_abs _)
        exact habs.trans (abs_ofLp_le_linfNorm x i)
      simp [pyramidHat_def, w', b', max_eq_left (by linarith : 1 - linfNorm x ≤ 0)]
    · rcases hx with ⟨h1, hj⟩
      have hn_pos : 0 < n := by omega
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
      have hlinf_eq : linfNorm x = x.ofLp i := by
        rw [linfNorm_eq_sup' hn_pos x]
        refine le_antisymm
          (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
            abs_le.mpr ⟨by linarith [(hj j).2], (hj j).1⟩)
          ((le_abs_self _).trans (Finset.le_sup' (fun j : Fin n ↦ |x.ofLp j|) (Finset.mem_univ i)))
      rw [pyramidHat_def, hlinf_eq, max_eq_right (by linarith : 0 ≤ 1 - x.ofLp i)]
      simp [w', b', inner_neg_left, he_inner]; ring
    · rcases hx with ⟨h1, hj⟩
      have hn_pos : 0 < n := by omega
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn_pos
      have hlinf_eq : linfNorm x = -x.ofLp i := by
        rw [linfNorm_eq_sup' hn_pos x]
        refine le_antisymm
          (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦
            abs_le.mpr ⟨by linarith [(hj j).2], (hj j).1⟩)
          ((neg_le_abs _).trans (Finset.le_sup' (fun j : Fin n ↦ |x.ofLp j|) (Finset.mem_univ i)))
      rw [pyramidHat_def, hlinf_eq, max_eq_right (by linarith : 0 ≤ 1 - -x.ofLp i)]
      simp [w', b', he_inner]; ring
  refine ⟨4 * n, fun k ↦ C' (idxEquiv.symm k), fun k ↦ w' (idxEquiv.symm k),
    fun k ↦ b' (idxEquiv.symm k), h4n, fun k ↦ hpoly' (idxEquiv.symm k), ?_,
    fun k x hx ↦ heq' (idxEquiv.symm k) x hx⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨p, hp⟩ := hcov' x
  exact ⟨idxEquiv p, by simpa using hp⟩

/-- Wherever `pyramidHat x ≠ 0`, we have `linfNorm x < 1`. -/
theorem linfNorm_lt_one_of_pyramidHat_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : pyramidHat x ≠ 0) : linfNorm x < 1 := by
  by_contra hge
  have h0 : pyramidHat x = 0 := max_eq_left (by linarith)
  exact hx h0

/-- Wherever `pyramidHat x ≠ 0`, the Euclidean norm $\|x\|_2$ is at most $\sqrt{n}$. -/
theorem norm_le_sqrt_of_pyramidHat_ne_zero {x : EuclideanSpace ℝ (Fin n)}
    (hx : pyramidHat x ≠ 0) : ‖x‖ ≤ √(n : ℝ) := by
  have hlinf : linfNorm x ≤ 1 := (linfNorm_lt_one_of_pyramidHat_ne_zero hx).le
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin n, ‖x.ofLp i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_le_one_iff_abs_le_one, abs_abs]
      exact (abs_ofLp_le_linfNorm x i).trans hlinf
    _ = (n : ℝ) := by simp

/-- The witness function `pyramidHat` has compact support on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasCompactSupport_pyramidHat (n : ℕ) : HasCompactSupport (pyramidHat (n := n)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) √(n : ℝ)) ?_
  intro x hx
  rw [Function.mem_support] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_sqrt_of_pyramidHat_ne_zero hx

/-- The witness function `pyramidHat` is Lebesgue integrable on `EuclideanSpace ℝ (Fin n)`. -/
theorem integrable_pyramidHat (n : ℕ) : Integrable (pyramidHat (n := n)) volume :=
  (isCPWL_pyramidHat n).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_pyramidHat n)

/-- The Lebesgue integral $\int_{\mathbb{R}^n} g(x) \, dx$ of `pyramidHat` is strictly positive. -/
theorem integral_pyramidHat_pos (n : ℕ) :
    0 < ∫ x : EuclideanSpace ℝ (Fin n), pyramidHat x ∂volume := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg
    (fun x ↦ pyramidHat_nonneg x) (integrable_pyramidHat n)]
  have hopen : IsOpen (Function.support (pyramidHat (n := n))) :=
    isOpen_compl_singleton.preimage (isCPWL_pyramidHat n).continuous
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Function.support (pyramidHat (n := n)) := by
    simp [Function.mem_support]
  exact hopen.measure_pos volume ⟨0, h0⟩

/-- The extended-real Lebesgue integral $\int_{\mathbb{R}^n} |g(x)| \, dx$ of `pyramidHat` is
strictly positive. -/
theorem lintegral_pyramidHat_pos (n : ℕ) :
    0 < ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |pyramidHat x| ∂volume := by
  have hpos := integral_pyramidHat_pos n
  have hle : ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), pyramidHat x ∂volume) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |pyramidHat x| ∂volume := by
    have heq : (∫ x : EuclideanSpace ℝ (Fin n), pyramidHat x ∂volume) =
        (∫⁻ x : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (pyramidHat x) ∂volume).toReal :=
      integral_eq_lintegral_of_nonneg_ae
        (Filter.Eventually.of_forall pyramidHat_nonneg)
        (isCPWL_pyramidHat n).continuous.aestronglyMeasurable
    rw [heq]
    have hlt : (∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (pyramidHat x) ∂volume) ≠ ⊤ := by
      have h2 := (integrable_pyramidHat n).2
      rw [HasFiniteIntegral] at h2
      refine ne_of_lt (lt_of_le_of_lt ?_ h2)
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [ENNReal.ofReal_toReal hlt]
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact (ENNReal.ofReal_pos.mpr hpos).trans_le hle

/-- The extended-real Lebesgue integral $\int_{\mathbb{R}^n} |g(x)| \, dx$ of `pyramidHat` is
finite (`< ⊤`). -/
theorem lintegral_pyramidHat_lt_top (n : ℕ) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal |pyramidHat x| ∂volume) < ⊤ := by
  have h2 := (integrable_pyramidHat n).2
  rw [HasFiniteIntegral] at h2
  convert h2 using 3 with x
  exact (Real.eNorm_eq_ofReal_abs (pyramidHat x)).symm

end PyramidHat

/-! ### Theorem 2.3: GHH Representation Lower Bound -/

section MainTheorem

variable {n : ℕ}

/-- Core claim of Theorem 2.3: for any dimension $n \ge 2$, the CPWL function
$g(x) = \max\{0, 1 - \|x\|_\infty\}$ (`pyramidHat`) cannot be represented by any $(n - 2)$-order
hinging hyperplane ($(n - 2)$-HH) model. -/
theorem not_isOrderHH_sub_two_pyramidHat (hn : 2 ≤ n) :
    ¬ IsOrderHH (n - 2) (pyramidHat (n := n)) := by
  intro hHH
  have hzero :=
    hHH.eq_zero_of_integrable_sub_two hn (integrable_pyramidHat n)
      (0 : EuclideanSpace ℝ (Fin n))
  rw [pyramidHat_zero] at hzero
  exact one_ne_zero hzero

/-- **Theorem 2.3**: For any integer $n \ge 2$, there exists a CPWL function
$g : \mathbb{R}^n \to \mathbb{R}$ that is Lebesgue integrable with strictly positive integral and
cannot be represented by any $(n - 2)$-HH model (`¬ IsOrderHH (n - 2) g`). -/
theorem exists_isCPWL_not_isOrderHH_sub_two (hn : 2 ≤ n) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      IsCPWL g ∧ Integrable g volume ∧ (0 < ∫ x, g x ∂volume) ∧ ¬ IsOrderHH (n - 2) g :=
  ⟨pyramidHat, isCPWL_pyramidHat n, integrable_pyramidHat n,
    integral_pyramidHat_pos n, not_isOrderHH_sub_two_pyramidHat hn⟩

/-- Consequence of Theorem 2.3: for $n \ge 2$, in order for $k$-order hinging
hyperplane ($k$-HH) models to have universal representation power over all CPWL functions on
$\mathbb{R}^n$, the order must satisfy $k \ge n - 1$. -/
theorem sub_one_le_of_forall_isCPWL_isOrderHH {k : ℕ} (hn : 2 ≤ n)
    (huniv : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ, IsCPWL g → IsOrderHH k g) :
    n - 1 ≤ k := by
  by_contra hlt
  have hle : k ≤ n - 2 := by omega
  have hHH : IsOrderHH (n - 2) (pyramidHat (n := n)) :=
    (huniv pyramidHat (isCPWL_pyramidHat n)).mono hle
  exact not_isOrderHH_sub_two_pyramidHat hn hHH

end MainTheorem

/-! ### Section 3, Corollary 3.1: Implications for One-Hidden-Layer ANNs -/

section ShallowNetworkBounds

variable {n : ℕ}

/-- If $n \ge 2$, $f : \mathbb{R}^n \to \mathbb{R}$ is integrable, and $g$ belongs to the shallow
neural network hypothesis space `ShallowNetwork.hypothesisSpace n σ` with $f - g$ integrable, then
$g = 0$ almost everywhere with respect to Lebesgue measure. -/
theorem ae_eq_zero_of_integrable_sub_of_mem_hypothesisSpace (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ)
    (hfg : Integrable (fun x ↦ f x - g x) volume) :
    g =ᵐ[volume] 0 := by
  obtain ⟨m, h, v, hper, hgeq⟩ := exists_sum_periodic_of_mem_hypothesisSpace hn hg
  have hg_int : Integrable g volume := by
    have heq : g = fun x ↦ f x - (f x - g x) := by
      funext x
      ring
    rw [heq]
    exact hf.sub hfg
  have hsum_int : Integrable (fun x ↦ ∑ j : Fin m, h j x) volume := by
    convert hg_int using 1
    funext x
    exact (hgeq x).symm
  have hsum_zero := ae_eq_zero_of_integrable_sum_periodic m h v hper hsum_int
  filter_upwards [hsum_zero] with x hx
  rw [hgeq x]
  exact hx

/-- **Corollary 3.1** (hypothesis-space integrability & Bochner integral form):
For any $n \ge 2$, any integrable function $f : \mathbb{R}^n \to \mathbb{R}$, and any
one-hidden-layer neural network $g \in \mathrm{hypothesisSpace}\,n\,\sigma$ with traditional
activation $\sigma(w^\top x + b)$, either $f - g$ is not integrable on $\mathbb{R}^n$, or $g = 0$
almost everywhere and
$\int_{\mathbb{R}^n} |f(x) - g(x)| \, dx = \int_{\mathbb{R}^n} |f(x)| \, dx$. -/
theorem not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    ¬ Integrable (fun x ↦ f x - g x) volume ∨
      (g =ᵐ[volume] 0 ∧
        (∫ x, |f x - g x| ∂volume) = ∫ x, |f x| ∂volume) := by
  by_cases hfg : Integrable (fun x ↦ f x - g x) volume
  · refine Or.inr ?_
    have hgae := ae_eq_zero_of_integrable_sub_of_mem_hypothesisSpace hn hf hg hfg
    refine ⟨hgae, integral_congr_ae ?_⟩
    filter_upwards [hgae] with x hx
    rw [hx, Pi.zero_apply, sub_zero]
  · exact Or.inl hfg

/-- **Corollary 3.1** (explicit parameter configuration form):
For any $n \ge 2$, any integrable function $f : \mathbb{R}^n \to \mathbb{R}$, and any
one-hidden-layer neural network parameter configuration
$\theta : \mathrm{ShallowNetwork.Params}\,n\,m$, either $f - \mathrm{eval}\,\sigma\,\theta$
is not integrable on $\mathbb{R}^n$, or $\mathrm{eval}\,\sigma\,\theta = 0$ almost everywhere and
$\int_{\mathbb{R}^n} |f(x) - \mathrm{eval}\,\sigma\,\theta\,x| \, dx =
\int_{\mathbb{R}^n} |f(x)| \, dx$. -/
theorem not_integrable_sub_or_integral_abs_sub_eq_of_shallowNetwork (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume)
    (σ : ℝ → ℝ) {m : ℕ} (θ : ShallowNetwork.Params n m) :
    ¬ Integrable (fun x ↦ f x - ShallowNetwork.eval σ θ x) volume ∨
      (ShallowNetwork.eval σ θ =ᵐ[volume] 0 ∧
        (∫ x, |f x - ShallowNetwork.eval σ θ x| ∂volume) = ∫ x, |f x| ∂volume) :=
  not_integrable_sub_or_integral_abs_sub_eq_of_mem_hypothesisSpace hn hf
    (ShallowNetwork.eval_mem_hypothesisSpace σ θ)

/-- If the univariate activation $\sigma : \mathbb{R} \to \mathbb{R}$ is Borel measurable, then
every one-hidden-layer neural network `ShallowNetwork.eval σ θ` is measurable on
`EuclideanSpace ℝ (Fin n)`. -/
theorem measurable_shallowNetwork_eval {σ : ℝ → ℝ} (hσ : Measurable σ) {m : ℕ}
    (θ : ShallowNetwork.Params n m) :
    Measurable (ShallowNetwork.eval σ θ) := by
  change Measurable fun x ↦ ShallowNetwork.eval σ θ x
  simp_rw [ShallowNetwork.eval_def, ShallowNetwork.ridgeAtom_def]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine measurable_const.mul (hσ.comp ?_)
  exact ((continuous_const.inner continuous_id).add continuous_const).measurable

/-- If the univariate activation $\sigma : \mathbb{R} \to \mathbb{R}$ is Borel measurable, then
every function $g \in \mathrm{ShallowNetwork.hypothesisSpace}\,n\,\sigma$ is measurable. -/
theorem measurable_of_mem_hypothesisSpace {σ : ℝ → ℝ} (hσ : Measurable σ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    Measurable g := by
  have hmem : g ∈ ⋃ N : ℕ, ShallowNetwork.widthClass n σ N := by
    rw [ShallowNetwork.iUnion_widthClass_eq_hypothesisSpace]
    exact hg
  rcases Set.mem_iUnion.mp hmem with ⟨N, hN⟩
  rcases ShallowNetwork.mem_widthClass.mp hN with ⟨θ, rfl⟩
  exact measurable_shallowNetwork_eval hσ θ

/-- **Corollary 3.1** (extended-real Lebesgue integral form under minimal
a.e.-measurability): for any $n \ge 2$, any integrable function $f : \mathbb{R}^n \to \mathbb{R}$,
and any a.e.-measurable shallow neural network $g \in \mathrm{hypothesisSpace}\,n\,\sigma$, either
$\int_{\mathbb{R}^n} |f - g| = \infty$ or
$\int_{\mathbb{R}^n} |f - g| = \int_{\mathbb{R}^n} |f|$. -/
theorem lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume) (hg_meas : AEMeasurable g volume)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume = ⊤) ∨
      ((∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) =
        ∫⁻ x, ENNReal.ofReal |f x| ∂volume) := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) = ⊤
  · exact Or.inl htop
  · refine Or.inr ?_
    have hfg_int : Integrable (fun x ↦ f x - g x) volume := by
      refine ⟨hf.1.sub hg_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun x ↦ ‖f x - g x‖ₑ) = fun x ↦ ENNReal.ofReal |f x - g x| := by
        funext x
        exact Real.eNorm_eq_ofReal_abs (f x - g x)
      rw [heq]
      exact lt_top_iff_ne_top.mpr htop
    have hgae := ae_eq_zero_of_integrable_sub_of_mem_hypothesisSpace hn hf hg hfg_int
    refine lintegral_congr_ae ?_
    filter_upwards [hgae] with x hx
    rw [hx, Pi.zero_apply, sub_zero]

/-- **Corollary 3.1** (extended-real Lebesgue integral form on
`ShallowNetwork.hypothesisSpace n σ`):
For any $n \ge 2$, any integrable function $f : \mathbb{R}^n \to \mathbb{R}$, any Borel measurable
activation $\sigma : \mathbb{R} \to \mathbb{R}$, and any one-hidden-layer neural network
$g \in \mathrm{hypothesisSpace}\,n\,\sigma$, we have
$$\int_{\mathbb{R}^n} |f - g| = \infty \quad\text{or}\quad
  \int_{\mathbb{R}^n} |f - g| = \int_{\mathbb{R}^n} |f|.$$ -/
theorem lintegral_sub_mem_hypothesisSpace_eq_top_or_eq (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume) (hσ : Measurable σ)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume = ⊤) ∨
      ((∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) =
        ∫⁻ x, ENNReal.ofReal |f x| ∂volume) :=
  lintegral_sub_mem_hypothesisSpace_eq_top_or_eq_of_aemeasurable hn hf
    (measurable_of_mem_hypothesisSpace hσ hg).aemeasurable hg

/-- **Corollary 3.1** (extended-real Lebesgue integral form for explicit network
parameters $\theta$):
For any $n \ge 2$, any integrable function $f : \mathbb{R}^n \to \mathbb{R}$, any Borel measurable
activation $\sigma : \mathbb{R} \to \mathbb{R}$, and any one-hidden-layer parameter configuration
$\theta : \mathrm{ShallowNetwork.Params}\,n\,m$, we have
$$\int_{\mathbb{R}^n} |f - \mathrm{eval}\,\sigma\,\theta| = \infty \quad\text{or}\quad
  \int_{\mathbb{R}^n} |f - \mathrm{eval}\,\sigma\,\theta| = \int_{\mathbb{R}^n} |f|.$$ -/
theorem lintegral_sub_shallowNetwork_eq_top_or_eq (hn : 2 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : Integrable f volume)
    {σ : ℝ → ℝ} (hσ : Measurable σ) {m : ℕ}
    (θ : ShallowNetwork.Params n m) :
    (∫⁻ x, ENNReal.ofReal |f x - ShallowNetwork.eval σ θ x| ∂volume = ⊤) ∨
      ((∫⁻ x, ENNReal.ofReal |f x - ShallowNetwork.eval σ θ x| ∂volume) =
        ∫⁻ x, ENNReal.ofReal |f x| ∂volume) :=
  lintegral_sub_mem_hypothesisSpace_eq_top_or_eq hn hf hσ
    (ShallowNetwork.eval_mem_hypothesisSpace σ θ)

/-- **Corollary 3.1** (explicit additive output-bias form): for any $n \ge 2$,
any integrable function $f : \mathbb{R}^n \to \mathbb{R}$, any a.e.-measurable shallow network
$g \in \mathrm{hypothesisSpace}\,n\,\sigma$, and any output bias $c_0 \in \mathbb{R}$, setting
$g_{c_0}(x) = g(x) + c_0$ gives $\int_{\mathbb{R}^n} |f - g_{c_0}| = \infty$ or
$\int_{\mathbb{R}^n} |f - g_{c_0}| = \int_{\mathbb{R}^n} |f|$. -/
theorem lintegral_sub_add_const_mem_hypothesisSpace_eq_top_or_eq (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume) (hg_meas : AEMeasurable g volume)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) (c₀ : ℝ) :
    (∫⁻ x, ENNReal.ofReal |f x - (g x + c₀)| ∂volume = ⊤) ∨
      ((∫⁻ x, ENNReal.ofReal |f x - (g x + c₀)| ∂volume) =
        ∫⁻ x, ENNReal.ofReal |f x| ∂volume) := by
  by_cases htop : (∫⁻ x, ENNReal.ofReal |f x - (g x + c₀)| ∂volume) = ⊤
  · exact Or.inl htop
  · refine Or.inr ?_
    obtain ⟨m, h, hlow, hgeq⟩ := exists_sum_isLowDimensional_of_mem_hypothesisSpace hn hg
    let h' : Fin (m + 1) → EuclideanSpace ℝ (Fin n) → ℝ :=
      Fin.snoc h (fun _ ↦ c₀)
    have hlow' : ∀ j : Fin (m + 1), IsPeriodicWithNonzeroPeriod (h' j) := fun j ↦ by
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa [h'] using
          (isLowDimensional_const (n := n) (by omega) c₀).isPeriodicWithNonzeroPeriod
      · simpa [h'] using (hlow i).isPeriodicWithNonzeroPeriod
    have hsum_eq (x : EuclideanSpace ℝ (Fin n)) : g x + c₀ = ∑ j : Fin (m + 1), h' j x := by
      rw [Fin.sum_univ_castSucc, hgeq x]
      simp [h']
    have hfg_int : Integrable (fun x ↦ f x - (g x + c₀)) volume := by
      refine ⟨hf.1.sub (hg_meas.add_const c₀).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : (fun x ↦ ‖f x - (g x + c₀)‖ₑ) = fun x ↦ ENNReal.ofReal |f x - (g x + c₀)| := by
        funext x; exact Real.eNorm_eq_ofReal_abs (f x - (g x + c₀))
      rw [heq]
      exact lt_top_iff_ne_top.mpr htop
    have hgc_int : Integrable (fun x ↦ ∑ j : Fin (m + 1), h' j x) volume := by
      have heq : (fun x ↦ ∑ j : Fin (m + 1), h' j x) = fun x ↦ f x - (f x - (g x + c₀)) := by
        funext x; rw [← hsum_eq x]; ring
      rw [heq]
      exact hf.sub hfg_int
    have hzero : (fun x ↦ ∑ j : Fin (m + 1), h' j x) =ᵐ[volume] 0 :=
      (not_integrable_or_ae_eq_zero_of_forall_isPeriodicWithNonzeroPeriod h' hlow').resolve_left
        (not_not.mpr hgc_int)
    refine lintegral_congr_ae ?_
    filter_upwards [hzero] with x hx
    rw [hsum_eq x, hx, Pi.zero_apply, sub_zero]

/-- Consequence of Corollary 3.1: no one-hidden-layer neural network
$g \in \mathrm{hypothesisSpace}\,n\,\sigma$ on $\mathbb{R}^n$ ($n \ge 2$) with measurable activation
$\sigma$ can achieve a strictly smaller global $L^1(\mathbb{R}^n)$ approximation error to an
integrable target $f$ than the zero function ($\|f\|_{L^1} \le \|f - g\|_{L^1}$). -/
theorem lintegral_le_lintegral_sub_of_mem_hypothesisSpace (hn : 2 ≤ n)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ → ℝ}
    (hf : Integrable f volume) (hσ : Measurable σ)
    (hg : g ∈ ShallowNetwork.hypothesisSpace n σ) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂volume) ≤
      ∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume := by
  rcases lintegral_sub_mem_hypothesisSpace_eq_top_or_eq hn hf hσ hg with htop | heq
  · rw [htop]
    exact le_top
  · rw [heq]

end ShallowNetworkBounds

/-! ### Concrete Intended-Domain Verification on $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) -/

section ConcreteVerificationR2

/-- On $\mathbb{R}^2$, the CPWL witness function $g(x) = \max\{0, 1 - \|x\|_\infty\}$ is
representable by a $2$-order hinging hyperplane model (by Theorem 1.3),
while simultaneously it cannot be represented by any $0$-order hinging hyperplane model (by
Theorem 2.3). -/
theorem pyramidHat_two_isOrderHH_two_and_not_zero :
    IsCPWL (pyramidHat (n := 2)) ∧
      IsOrderHH 2 (pyramidHat (n := 2)) ∧
      ¬ IsOrderHH 0 (pyramidHat (n := 2)) :=
  ⟨isCPWL_pyramidHat 2,
    (isCPWL_pyramidHat 2).isOrderHH,
    not_isOrderHH_sub_two_pyramidHat (n := 2) (by decide)⟩

/-- On $\mathbb{R}^2$, for the integrable CPWL target $f = \mathrm{pyramidHat}$ and any
one-hidden-layer ReLU neural network $g \in \mathrm{hypothesisSpace}\,2\,\mathrm{ReLU}$, the global
$L^1(\mathbb{R}^2)$ approximation error $\int_{\mathbb{R}^2} |f - g|$ is bounded below by the
strictly positive integral $\int_{\mathbb{R}^2} |f| > 0$. -/
theorem relu_shallowNetwork_l1_error_pos_on_R2
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg : g ∈ ShallowNetwork.hypothesisSpace 2 (fun t : ℝ ↦ max 0 t)) :
    0 < ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal |pyramidHat x - g x| ∂volume := by
  have hσ : Measurable (fun t : ℝ ↦ max (0 : ℝ) t) :=
    (continuous_const.max continuous_id).measurable
  exact (lintegral_pyramidHat_pos 2).trans_le
    (lintegral_le_lintegral_sub_of_mem_hypothesisSpace (by decide)
      (integrable_pyramidHat 2) hσ hg)

/-- Unconditional non-vacuity witness for Corollary 3.1 on $\mathbb{R}^2$:
the single-neuron ReLU network $g(x) = \max\{0, x_0\}$ belongs to
`ShallowNetwork.hypothesisSpace 2 (fun t ↦ max 0 t)`, is nonzero, and satisfies
$\int_{\mathbb{R}^2} |\mathrm{pyramidHat}(x) - g(x)| \, dx = \infty$. -/
theorem exists_relu_shallowNetwork_lintegral_sub_eq_top_R2 :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ,
      g ∈ ShallowNetwork.hypothesisSpace 2 (fun t : ℝ ↦ max 0 t) ∧
      g ≠ 0 ∧
      (∫⁻ x : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal |pyramidHat x - g x| ∂volume) = ⊤ := by
  let σ : ℝ → ℝ := fun t ↦ max 0 t
  let w : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := ShallowNetwork.ridgeAtom σ w 0
  have hg_mem : g ∈ ShallowNetwork.hypothesisSpace 2 σ :=
    ShallowNetwork.ridgeAtom_mem_hypothesisSpace σ w 0
  have hg_cont : Continuous g :=
    ShallowNetwork.continuous_ridgeAtom (continuous_const.max continuous_id) w 0
  have hgw : g w = 1 := by
    simp [g, σ, w, ShallowNetwork.ridgeAtom_def]
  refine ⟨g, hg_mem, fun h0 ↦ by rw [h0] at hgw; simp at hgw, ?_⟩
  by_contra hne
  have hfg_int : Integrable (fun x ↦ pyramidHat x - g x) volume := by
    refine ⟨(integrable_pyramidHat 2).1.sub hg_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖pyramidHat x - g x‖ₑ) =
        fun x ↦ ENNReal.ofReal |pyramidHat x - g x| :=
      funext fun x ↦ Real.eNorm_eq_ofReal_abs (pyramidHat x - g x)
    exact heq ▸ lt_top_iff_ne_top.mpr hne
  have hae := ae_eq_zero_of_integrable_sub_of_mem_hypothesisSpace (by decide)
    (integrable_pyramidHat 2) hg_mem hfg_int
  exact one_ne_zero (hgw.symm.trans (eq_zero_of_continuous_of_ae_eq_zero hg_cont hae w))

/-- Counterexample showing why `Measurable σ` / `AEMeasurable g` is strictly necessary in the
extended-real lower Lebesgue integral (`lintegral`) form of Corollary 3.1
(`lintegral_sub_mem_hypothesisSpace_eq_top_or_eq`): using a 1-dimensional Bernstein set
`B : Set ℝ` and non-measurable activation `σ = 1_B`, for every `n ≥ 2` there exist an
integrable function `f = 1_{[0,1)^n}` and a single-neuron network
`g(x) = σ(x₀) ∈ ShallowNetwork.hypothesisSpace n σ` such that
`∫⁻ |f - g| = 0 ∉ {⊤, ∫⁻ |f| = 1}`. -/
theorem exists_nonmeasurable_shallowNetwork_lintegral_sub_ne_top_ne {n : ℕ} (hn : 2 ≤ n) :
    ∃ (f g : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ → ℝ),
      Integrable f volume ∧
      g ∈ ShallowNetwork.hypothesisSpace n σ ∧
      (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) ≠ ⊤ ∧
      (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) ≠ ∫⁻ x, ENNReal.ofReal |f x| ∂volume := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨B, hB_null, hBc_null⟩ := exists_bernstein_set_real
  let Q : Set (EuclideanSpace ℝ (Fin (m + 1))) :=
    {x | ∀ i : Fin (m + 1), x.ofLp i ∈ Set.Ico 0 1}
  have hQ_meas : MeasurableSet Q := by
    have hQ_eq : Q = ⋂ i : Fin (m + 1), (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦ x.ofLp i) ⁻¹'
        Set.Ico 0 1 := by
      ext x
      simp [Q]
    rw [hQ_eq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable
  have hQ_vol : volume Q = 1 := by
    let e₁ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵐ (Fin (m + 1) → ℝ) :=
      { toEquiv := WithLp.equiv 2 (Fin (m + 1) → ℝ)
        measurable_toFun := (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable
        measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).measurable }
    have he₁ : MeasurePreserving e₁ volume volume :=
      PiLp.volume_preserving_ofLp (Fin (m + 1))
    have hpre : e₁.symm ⁻¹' Q = Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ico (0 : ℝ) 1) := by
      ext y
      have he₁_symm (i : Fin (m + 1)) : (e₁.symm y).ofLp i = y i := rfl
      simp only [Set.mem_preimage, Q, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies,
        he₁_symm]
    rw [← he₁.symm.measure_preimage hQ_meas.nullMeasurableSet, hpre, MeasureTheory.volume_pi_pi]
    simp [Real.volume_Ico]
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := Q.indicator (fun _ ↦ (1 : ℝ))
  have hf_int : Integrable f volume := by
    rw [integrable_indicator_iff hQ_meas]
    exact integrableOn_const (by rw [hQ_vol]; exact ENNReal.one_lt_top.ne)
  have hf_lintegral : (∫⁻ x, ENNReal.ofReal |f x| ∂volume) = 1 := by
    have h_ind : (fun x ↦ ENNReal.ofReal |f x|) = Q.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ Q <;> simp [f, hx]
    rw [h_ind, lintegral_indicator hQ_meas, setLIntegral_one, hQ_vol]
  let σ : ℝ → ℝ := fun t ↦ if t ∈ B then 1 else 0
  let w : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := ShallowNetwork.ridgeAtom σ w 0
  have hg_mem : g ∈ ShallowNetwork.hypothesisSpace (m + 1) σ :=
    ShallowNetwork.ridgeAtom_mem_hypothesisSpace σ w 0
  have hg_eq (x : EuclideanSpace ℝ (Fin (m + 1))) : g x = if x.ofLp 0 ∈ B then 1 else 0 := by
    have hw : ⟪w, x⟫_ℝ = x.ofLp 0 := by
      simp [w, EuclideanSpace.inner_single_left]
    simp [g, σ, ShallowNetwork.ridgeAtom_def, hw]
  have hsub_lintegral : (∫⁻ x, ENNReal.ofReal |f x - g x| ∂volume) = 0 := by
    obtain ⟨h, hh_meas, hh_le, hh_eq⟩ :=
      exists_measurable_le_lintegral_eq volume (fun x ↦ ENNReal.ofReal |f x - g x|)
    rw [hh_eq]
    let E : Set (EuclideanSpace ℝ (Fin (m + 1))) := {x | h x ≠ 0}
    have hE_meas : MeasurableSet E := measurableSet_support hh_meas
    have hEQ_null : volume (E ∩ Q) = 0 := by
      refine volume_eq_zero_of_subset_coord_zero (hE_meas.inter hQ_meas) hBc_null
        fun x ⟨hxE, hxQ⟩ ↦ ?_
      have hx_pos : 0 < ENNReal.ofReal |f x - g x| :=
        (pos_iff_ne_zero.mpr hxE).trans_le (hh_le x)
      intro hxB
      have hfx : f x = 1 := Set.indicator_of_mem hxQ _
      have hgx : g x = 1 := by simp [hg_eq x, hxB]
      rw [hfx, hgx, sub_self, abs_zero, ENNReal.ofReal_zero] at hx_pos
      exact lt_irrefl 0 hx_pos
    have hEQc_null : volume (E ∩ Qᶜ) = 0 := by
      refine volume_eq_zero_of_subset_coord_zero (hE_meas.inter hQ_meas.compl) hB_null
        fun x ⟨hxE, hxQ⟩ ↦ ?_
      have hx_pos : 0 < ENNReal.ofReal |f x - g x| :=
        (pos_iff_ne_zero.mpr hxE).trans_le (hh_le x)
      by_contra hxB
      have hxB' : x.ofLp 0 ∉ B := hxB
      have hfx : f x = 0 := Set.indicator_of_notMem hxQ _
      have hgx : g x = 0 := by simp [hg_eq x, hxB']
      rw [hfx, hgx, sub_self, abs_zero, ENNReal.ofReal_zero] at hx_pos
      exact lt_irrefl 0 hx_pos
    have hE_null : volume E = 0 := by
      have hcov : E ⊆ (E ∩ Q) ∪ (E ∩ Qᶜ) := fun x hx ↦ by
        by_cases hxQ : x ∈ Q
        · exact Or.inl ⟨hx, hxQ⟩
        · exact Or.inr ⟨hx, hxQ⟩
      exact measure_mono_null hcov (measure_union_null hEQ_null hEQc_null)
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    rw [Filter.EventuallyEq, ae_iff]
    simpa [E] using hE_null
  refine ⟨f, g, σ, hf_int, hg_mem, ?_, ?_⟩
  · rw [hsub_lintegral]
    exact ENNReal.zero_ne_top
  · rw [hsub_lintegral, hf_lintegral]
    exact zero_ne_one

end ConcreteVerificationR2

end Papers.arxiv_2101_11286
