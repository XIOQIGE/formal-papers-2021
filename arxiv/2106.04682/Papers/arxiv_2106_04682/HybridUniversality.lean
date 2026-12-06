/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aryan Deshwal, Syrine Belakaria, Janardhan Rao Doppa, "Bayesian Optimization over Hybrid Spaces",
arXiv:2106.04682 (v1), https://arxiv.org/abs/2106.04682. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import PaperLib.Analysis.PositiveDefinite.Universal
public import Papers.arxiv_2106_04682.AdditiveKernel
public import Papers.arxiv_2106_04682.HyBOAlgorithm

import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Hybrid Kernel Universality and Strict Positive Definiteness

Formalization of Section 4.4 of *Bayesian Optimization over Hybrid Spaces*
(`arXiv:2106.04682v1`), building on `Papers.arxiv_2106_04682.AdditiveKernel` and
`Papers.arxiv_2106_04682.HyBOAlgorithm` under standard Lean axioms:

1. **Tensor-product permanence of universal kernels
   (Lemma 4.2, `files/technical_section.tex:164-173`)**:
   `Papers.arxiv_2106_04682.isUniversalKernel_tensorProd` proves that the product of two universal
   kernels on compact Hausdorff spaces is universal on their Cartesian product.
2. **Universality of the additive hybrid diffusion kernel (Theorem 4.1,
   `files/technical_section.tex:160-162`)**:
   `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel` establishes universality on
   `(∀ i : Fin m, α i) × Xc` for arbitrary finite categorical products, arbitrary compact subsets
   `Xc ⊆ EuclideanSpace ℝ (Fin n)`, arbitrary `β : Fin m → ℝ`, `θ (m + n) ≠ 0`, and `σ j ≠ 0`,
   specialized to `(Fin m → Bool) × Xc` in
   `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_bool` and to the paper's
   continuous-first factor order `Xc × (Fin m → Bool)` in
   `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_cont_bool`.
3. **Strict positive definiteness, sharpness, and non-vacuity**:
   `Papers.arxiv_2106_04682.additiveHybridKernel_isStrictlyPosDef` proves strict positive
   definiteness on all finite pairwise-distinct hybrid configurations whenever `1 ≤ m + n`,
   `θ (m + n) ≠ 0`, and `∀ j, σ j ≠ 0`;
   `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_top`,
   `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_dim`, and
   `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_sigma` witness failure
   of universality when `θ (m + n) = 0`, `m + n = 0`, or `σ j = 0`; and
   `Papers.arxiv_2106_04682.hybo_intended_domain_witness` jointly inhabits the intended domain
   `{0, 1}² × closedBall 0 1 ⊆ ℝ²` together with GP Gram positive definiteness and posterior
   variance nonnegativity.

## Main declarations

* `Papers.arxiv_2106_04682.isUniversalKernel_tensorProd`
* `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel`
* `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_bool`
* `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_cont_bool`
* `Papers.arxiv_2106_04682.additiveHybridKernel_isStrictlyPosDef`
* `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_top`
* `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_dim`
* `Papers.arxiv_2106_04682.not_isUniversalKernel_additiveHybridKernel_zero_sigma`
* `Papers.arxiv_2106_04682.hybo_intended_domain_witness`

## Source correspondence

* `files/technical_section.tex` (`arXiv:2106.04682v1`):
  - Lemma 4.2 (lines 164–173):
    `Papers.arxiv_2106_04682.isUniversalKernel_tensorProd`.
  - Theorem 4.1 (lines 160–162):
    `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel`,
    `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_bool`,
    `Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_cont_bool`,
    `Papers.arxiv_2106_04682.additiveHybridKernel_isStrictlyPosDef`.

## Formalization Notes

* Theorem 4.1 (`files/technical_section.tex:160-175`) tacitly assumes `1 ≤ m + n`, `θ (m + n) ≠ 0`,
  and `∀ j, σ j ≠ 0`; all three nondegeneracy hypotheses are explicit in the Lean signatures and
  proved sharp by `not_isUniversalKernel_additiveHybridKernel_zero_dim`,
  `not_isUniversalKernel_additiveHybridKernel_zero_top`, and
  `not_isUniversalKernel_additiveHybridKernel_zero_sigma`.
-/

public section

namespace Papers.arxiv_2106_04682

open Finset Matrix Real
open scoped BigOperators Kronecker Topology

section UniversalityAndStrictPosDef

private lemma posSemidef_finset_sum {ι X : Type*} (s : Finset ι)
    {K : ι → X → X → ℝ} (hK : ∀ i ∈ s, Matrix.PosSemidef (K i)) :
    Matrix.PosSemidef (fun x y ↦ ∑ i ∈ s, K i x y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : (fun x y : X ↦ ∑ i ∈ (∅ : Finset ι), K i x y) = (0 : Matrix X X ℝ) := by
      ext x y; simp
    rw [hzero]
    exact Matrix.PosSemidef.zero
  | @insert i s hi ih =>
    have heq : (fun x y : X ↦ ∑ j ∈ insert i s, K j x y) =
        (K i : Matrix X X ℝ) + (fun x y : X ↦ ∑ j ∈ s, K j x y) := by
      ext x y; simp [Finset.sum_insert hi]
    rw [heq]
    exact (hK i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hK j (Finset.mem_insert_of_mem hj))

/-- **Tensor product of universal kernels** (`Lemma 4.2`, `files/technical_section.tex:164-173`):
on compact Hausdorff spaces `X_I` and `X_J`, the product of two universal real kernels `k_I` and
`k_J` is universal on `X_I × X_J`. -/
theorem isUniversalKernel_tensorProd {XI XJ : Type*} [TopologicalSpace XI] [CompactSpace XI]
    [T2Space XI] [TopologicalSpace XJ] [CompactSpace XJ] [T2Space XJ]
    {kI : XI → XI → ℝ} {kJ : XJ → XJ → ℝ}
    (hkI : TauCeti.IsUniversalKernel kI) (hkJ : TauCeti.IsUniversalKernel kJ) :
    TauCeti.IsUniversalKernel (fun p q : XI × XJ ↦ kI p.1 q.1 * kJ p.2 q.2) :=
  hkI.prod hkJ

private lemma isCompact_finOne_Icc (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc a b} := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun r ↦ WithLp.toLp 2 fun _ ↦ r
      left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := PiLp.continuous_apply 2 _ 0
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id) }
  change IsCompact (e ⁻¹' Set.Icc a b)
  rw [e.isCompact_preimage]
  exact isCompact_Icc

private lemma isUniversalKernel_rbfCoordKernel_Icc (a b : ℝ) {σ₀ : ℝ} (hσ : σ₀ ≠ 0) :
    TauCeti.IsUniversalKernel (fun u v : Set.Icc a b ↦
      rbfCoordKernel (fun _ : Fin 1 ↦ σ₀) 0 u v) := by
  let Xc : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc a b}
  have hXc_comp : IsCompact Xc := isCompact_finOne_Icc a b
  have huniv_eucl := isUniversalKernel_rbfKernel hXc_comp hσ
  let homeo : Set.Icc a b ≃ₜ Xc :=
    { toFun := fun u ↦ ⟨WithLp.toLp 2 fun _ ↦ (u : ℝ), u.2⟩
      invFun := fun p ↦ ⟨p.1 0, p.2⟩
      left_inv := fun u ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext (by ext i; fin_cases i; rfl)
      continuous_toFun := Continuous.subtype_mk
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk
        ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val) _ }
  have heq : (fun u v : Set.Icc a b ↦
      rbfKernel (E := EuclideanSpace ℝ (Fin 1)) σ₀ (homeo u) (homeo v)) =
      fun u v : Set.Icc a b ↦ rbfCoordKernel (fun _ : Fin 1 ↦ σ₀) 0 u v := by
    ext u v
    exact (rbfCoordKernel_eq_rbfKernel_finOne (fun _ : Fin 1 ↦ σ₀) 0 u v).symm
  have htrans := (TauCeti.isUniversalKernel_comp_homeomorph_iff
    (fun p q : Xc ↦ rbfKernel (E := EuclideanSpace ℝ (Fin 1)) σ₀ p q) homeo).mpr huniv_eucl
  rwa [heq] at htrans

private lemma continuous_uncurry_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Y → Y → ℝ} (hK : Continuous (Function.uncurry K)) {f : X → Y} (hf : Continuous f) :
    Continuous (Function.uncurry fun p q : X ↦ K (f p) (f q)) := by
  have hfun : Function.uncurry (fun p q : X ↦ K (f p) (f q)) =
      Function.uncurry K ∘ fun z : X × X ↦ (f z.1, f z.2) := rfl
  rw [hfun]
  exact hK.comp ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))

private def boxEmb {m n : ℕ} {α : Fin m → Type*} (R : ℝ)
    (p : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R)) :
    (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n) :=
  (p.1, WithLp.toLp 2 fun j ↦ (p.2 j : ℝ))

private lemma continuous_boxEmb {m : ℕ} (n : ℕ) {α : Fin m → Type*}
    [TopologicalSpace (∀ i, α i)] (R : ℝ) : Continuous (boxEmb (α := α) (n := n) R) :=
  continuous_fst.prodMk
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)))

private noncomputable def boxLowKernel {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] (θ : ℕ → ℝ) (β : Fin m → ℝ) (σ : Fin n → ℝ) (R : ℝ)
    (p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R)) : ℝ :=
  ∑ r ∈ Finset.Icc 1 (m + n - 1), additiveOrderKernel θ β σ r (boxEmb R p) (boxEmb R q)

private def boxSlice {m n : ℕ} {α : Fin m → Type*} (R : ℝ)
    (Xc : Set (EuclideanSpace ℝ (Fin n))) :
    Set ((∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R)) :=
  {p | (WithLp.toLp 2 fun j ↦ (p.2 j : ℝ)) ∈ Xc}

private lemma additiveHybridKernel_isUniversalKernel_box {m n : ℕ} (hm_n : 1 ≤ m + n)
    {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [TopologicalSpace (∀ i, α i)] [DiscreteTopology (∀ i, α i)]
    {θ : ℕ → ℝ} (hθ : θ (m + n) ≠ 0) (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) (R : ℝ) :
    TauCeti.IsUniversalKernel (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
      additiveHybridKernel θ β σ (boxEmb R p) (boxEmb R q)) := by
  have htop_disc : TauCeti.IsUniversalKernel (discreteDiffusionKernel (α := α) β) :=
    isUniversalKernel_discreteDiffusionKernel β
  have htop_cont : TauCeti.IsUniversalKernel
      (fun u v : Fin n → Set.Icc (-R) R ↦ ∏ j : Fin n, rbfCoordKernel σ j (u j) (v j)) := by
    refine TauCeti.IsUniversalKernel.finPi (X := fun _ : Fin n ↦ Set.Icc (-R) R)
      (k := fun j (u v : Set.Icc (-R) R) ↦ rbfCoordKernel σ j u v) fun j ↦ ?_
    have h1 := isUniversalKernel_rbfCoordKernel_Icc (-R) R (hσ j)
    have heq : (fun u v : Set.Icc (-R) R ↦ rbfCoordKernel (fun _ : Fin 1 ↦ σ j) 0 u v) =
        fun u v : Set.Icc (-R) R ↦ rbfCoordKernel σ j u v := by
      ext u v; simp [rbfCoordKernel_def]
    rwa [heq] at h1
  have hprod_univ : TauCeti.IsUniversalKernel
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        discreteDiffusionKernel β p.1 q.1 * ∏ j : Fin n, rbfCoordKernel σ j (p.2 j) (q.2 j)) :=
    htop_disc.prod htop_cont
  have htop_eq : (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
      (θ (m + n)) ^ 2 * (discreteDiffusionKernel β p.1 q.1 *
        ∏ j : Fin n, rbfCoordKernel σ j (p.2 j) (q.2 j))) =
      fun p q ↦ additiveOrderKernel θ β σ (m + n) (boxEmb R p) (boxEmb R q) := by
    ext p q
    rw [additiveOrderKernel_eq_mul_unweighted, unweightedAdditiveKernel_top, prod_baseKernel_eq]
    rfl
  have htop_univ : TauCeti.IsUniversalKernel
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveOrderKernel θ β σ (m + n) (boxEmb R p) (boxEmb R q)) := by
    rw [← htop_eq]
    exact hprod_univ.const_mul (pow_ne_zero 2 hθ)
  have hemb_cont : Continuous (boxEmb (α := α) (n := n) R) := continuous_boxEmb n R
  have hKlow_psd : Matrix.PosSemidef (boxLowKernel (α := α) θ β σ R) :=
    posSemidef_finset_sum _ fun r _ ↦
      (additiveOrderKernel_posSemidef θ β σ r).submatrix (boxEmb R)
  have hKlow_cont : Continuous (Function.uncurry (boxLowKernel (α := α) θ β σ R)) := by
    have hfun : Function.uncurry (boxLowKernel (α := α) θ β σ R) =
        fun z : ((∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R)) ×
            ((∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R)) ↦
          ∑ r ∈ Finset.Icc 1 (m + n - 1),
            Function.uncurry (fun p q ↦
              additiveOrderKernel (α := α) θ β σ r (boxEmb R p) (boxEmb R q)) z := by
      ext ⟨p, q⟩; simp [boxLowKernel]
    rw [hfun]
    exact continuous_finsetSum _ fun r _ ↦
      continuous_uncurry_comp (continuous_additiveOrderKernel θ β σ r) hemb_cont
  have hKtop_psd : Matrix.PosSemidef
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveOrderKernel θ β σ (m + n) (boxEmb R p) (boxEmb R q)) :=
    (additiveOrderKernel_posSemidef θ β σ (m + n)).submatrix (boxEmb R)
  have hKtop_cont : Continuous (Function.uncurry
      fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveOrderKernel θ β σ (m + n) (boxEmb R p) (boxEmb R q)) :=
    continuous_uncurry_comp (continuous_additiveOrderKernel θ β σ (m + n)) hemb_cont
  have hsum_univ := TauCeti.IsUniversalKernel.posSemidef_add
    hKlow_psd hKtop_psd htop_univ hKlow_cont hKtop_cont
  have hsplit : boxLowKernel (α := α) θ β σ R +
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveOrderKernel θ β σ (m + n) (boxEmb R p) (boxEmb R q)) =
      fun p q ↦ additiveHybridKernel θ β σ (boxEmb R p) (boxEmb R q) := by
    ext p q
    simp only [Pi.add_apply, boxLowKernel, additiveHybridKernel_def]
    have hIcc : Finset.Icc 1 (m + n) = insert (m + n) (Finset.Icc 1 (m + n - 1)) := by
      ext r
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
  rwa [← hsplit]

/-- **Universality of the additive hybrid diffusion kernel** (`Theorem 4.1`,
`files/technical_section.tex:160-162`) on arbitrary finite categorical products times arbitrary
compact subsets of `ℝⁿ`: whenever `1 ≤ m + n`, `θ (m + n) ≠ 0`, and `∀ j, σ j ≠ 0`,
`Papers.arxiv_2106_04682.additiveHybridKernel θ β σ` is universal on `(∀ i, α i) × Xc` for every
`β : Fin m → ℝ`. -/
theorem isUniversalKernel_additiveHybridKernel {m n : ℕ} (hm_n : 1 ≤ m + n)
    {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [TopologicalSpace (∀ i, α i)] [DiscreteTopology (∀ i, α i)]
    {Xc : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact Xc)
    {θ : ℕ → ℝ} (hθ : θ (m + n) ≠ 0) (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    TauCeti.IsUniversalKernel
      (fun x y : (∀ i : Fin m, α i) × Xc ↦
        additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin n)))
          (y.1, (y.2 : EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ x ∈ Xc, ∀ j : Fin n, x j ∈ Set.Icc (-R) R := by
    by_cases hne : Xc.Nonempty
    · obtain ⟨C, hC⟩ := hXc.isBounded.subset_closedBall 0
      refine ⟨C, fun x hx j ↦ ?_⟩
      have hnorm : ‖x‖ ≤ C := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hC hx
      have hcoord : |x j| ≤ C :=
        (PiLp.norm_apply_le x j).trans hnorm
      exact abs_le.mp hcoord
    · exact ⟨1, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  have hemb_cont : Continuous (boxEmb (α := α) (n := n) R) := continuous_boxEmb n R
  have hbox_univ : TauCeti.IsUniversalKernel
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveHybridKernel θ β σ (boxEmb R p) (boxEmb R q)) :=
    additiveHybridKernel_isUniversalKernel_box (α := α) hm_n hθ β hσ R
  have hbox_psd : Matrix.PosSemidef
      (fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveHybridKernel θ β σ (boxEmb R p) (boxEmb R q)) :=
    (additiveHybridKernel_posSemidef θ β σ).submatrix (boxEmb R)
  have hbox_cont : Continuous (Function.uncurry
      fun p q : (∀ i : Fin m, α i) × (Fin n → Set.Icc (-R) R) ↦
        additiveHybridKernel θ β σ (boxEmb R p) (boxEmb R q)) :=
    continuous_uncurry_comp (continuous_additiveHybridKernel θ β σ) hemb_cont
  have hs_closed : IsClosed (boxSlice (α := α) R Xc) :=
    hXc.isClosed.preimage ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)))
  have hs_univ : TauCeti.IsUniversalKernel
      (fun p q : boxSlice (α := α) R Xc ↦
        additiveHybridKernel θ β σ (boxEmb R p.1) (boxEmb R q.1)) :=
    hbox_univ.restrict_isClosed hs_closed hbox_psd hbox_cont
  let homeo : ((∀ i : Fin m, α i) × Xc) ≃ₜ boxSlice (α := α) R Xc :=
    { toFun := fun x ↦
        ⟨(x.1, fun j ↦ ⟨(x.2 : EuclideanSpace ℝ (Fin n)) j, hR _ x.2.2 j⟩), by
          have heq_x2 : (WithLp.toLp 2 fun j ↦ (x.2 : EuclideanSpace ℝ (Fin n)) j) = x.2 :=
            PiLp.ext fun _ ↦ rfl
          simpa only [boxSlice, Set.mem_ofPred_eq, heq_x2] using x.2.2⟩
      invFun := fun p ↦ (p.1.1, ⟨WithLp.toLp 2 fun j ↦ (p.1.2 j : ℝ), p.2⟩)
      left_inv := fun x ↦ Prod.ext rfl (Subtype.ext (PiLp.ext fun _ ↦ rfl))
      right_inv := fun p ↦ Subtype.ext (Prod.ext rfl (funext fun _ ↦ rfl))
      continuous_toFun := Continuous.subtype_mk
        (continuous_fst.prodMk (continuous_pi fun j ↦ Continuous.subtype_mk
          ((PiLp.continuous_apply 2 _ j).comp (continuous_subtype_val.comp continuous_snd))
          (fun x ↦ hR _ x.2.2 j)))
        (fun x ↦ by
          simp only [boxSlice, Set.mem_ofPred_eq, Function.comp_apply]
          have heq_x2 : (WithLp.toLp 2 fun j ↦ (x.2 : EuclideanSpace ℝ (Fin n)) j) = x.2 :=
            PiLp.ext fun _ ↦ rfl
          rw [heq_x2]
          exact x.2.2)
      continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
        (Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun j ↦ continuous_subtype_val.comp
            ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)))) _) }
  have hx : ∀ x : (∀ i : Fin m, α i) × Xc,
      boxEmb R (homeo x).1 = (x.1, (x.2 : EuclideanSpace ℝ (Fin n))) :=
    fun x ↦ Prod.ext rfl (PiLp.ext fun _ ↦ rfl)
  have htrans := (TauCeti.isUniversalKernel_comp_homeomorph_iff
    (fun p q : boxSlice (α := α) R Xc ↦
      additiveHybridKernel θ β σ (boxEmb R p.1) (boxEmb R q.1)) homeo).mpr hs_univ
  have heq : (fun x y : (∀ i : Fin m, α i) × Xc ↦
      additiveHybridKernel θ β σ (boxEmb R (homeo x).1) (boxEmb R (homeo y).1)) =
      fun x y : (∀ i : Fin m, α i) × Xc ↦
        additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin n)))
          (y.1, (y.2 : EuclideanSpace ℝ (Fin n))) := by
    ext x y
    rw [hx x, hx y]
  rwa [← heq]

/-- **Universality of the additive hybrid diffusion kernel on binary-continuous spaces**
`{0, 1}^m × Xc` (`Theorem 4.1`, `files/technical_section.tex:160-162`): for `1 ≤ m + n`,
compact `Xc ⊆ EuclideanSpace ℝ (Fin n)`, `θ (m + n) ≠ 0`, `β : Fin m → ℝ`, and `∀ j, σ j ≠ 0`,
`Papers.arxiv_2106_04682.additiveHybridKernel θ β σ` is universal on `(Fin m → Bool) × Xc`. -/
theorem isUniversalKernel_additiveHybridKernel_bool {m n : ℕ} (hm_n : 1 ≤ m + n)
    [TopologicalSpace (Fin m → Bool)] [DiscreteTopology (Fin m → Bool)]
    {Xc : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact Xc)
    {θ : ℕ → ℝ} (hθ : θ (m + n) ≠ 0) (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    TauCeti.IsUniversalKernel
      (fun x y : (Fin m → Bool) × Xc ↦
        additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin n)))
          (y.1, (y.2 : EuclideanSpace ℝ (Fin n)))) :=
  isUniversalKernel_additiveHybridKernel (α := fun _ ↦ Bool) hm_n hXc hθ β hσ

/-- **Universality of the additive hybrid diffusion kernel in continuous-first factor order**
`Xc × {0, 1}^m` (`Theorem 4.1`, `files/technical_section.tex:160-162`): for `1 ≤ m + n`,
compact `Xc ⊆ EuclideanSpace ℝ (Fin n)`, `θ (m + n) ≠ 0`, `β : Fin m → ℝ`, and `∀ j, σ j ≠ 0`,
`Papers.arxiv_2106_04682.additiveHybridKernel θ β σ` is universal on `Xc × (Fin m → Bool)`. -/
theorem isUniversalKernel_additiveHybridKernel_cont_bool {m n : ℕ} (hm_n : 1 ≤ m + n)
    [TopologicalSpace (Fin m → Bool)] [DiscreteTopology (Fin m → Bool)]
    {Xc : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact Xc)
    {θ : ℕ → ℝ} (hθ : θ (m + n) ≠ 0) (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    TauCeti.IsUniversalKernel
      (fun x y : Xc × (Fin m → Bool) ↦
        additiveHybridKernel θ β σ (x.2, (x.1 : EuclideanSpace ℝ (Fin n)))
          (y.2, (y.1 : EuclideanSpace ℝ (Fin n)))) :=
  (TauCeti.isUniversalKernel_comp_homeomorph_iff
    (fun x y : (Fin m → Bool) × Xc ↦
      additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin n)))
        (y.1, (y.2 : EuclideanSpace ℝ (Fin n))))
    (Homeomorph.prodComm Xc (Fin m → Bool))).mpr
    (isUniversalKernel_additiveHybridKernel_bool hm_n hXc hθ β hσ)

private lemma posDef_of_prod_discrete_rbf {m n : ℕ} {α : Fin m → Type*} [∀ i, Fintype (α i)]
    [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)] (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    Matrix.IsStrictlyPosDef (fun x y : (∀ i : Fin m, α i) × EuclideanSpace ℝ (Fin n) ↦
      ∏ d : Fin (m + n), baseKernel β σ d x y) := by
  refine Matrix.isStrictlyPosDef_iff.mpr ⟨?_, fun N z hz ↦ ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) d
    · simp [discreteCoordKernel_def, eq_comm]
    · simp only [baseKernel_natAdd, rbfCoordKernel_def]
      congr 2
      ring
  · let xcFinset : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image (fun r ↦ (z r).2)
    let xcVals (j : Fin n) : Finset ℝ := xcFinset.image (fun v ↦ v j)
    let Rd : Type _ := ∀ i, α i
    have hdisc_pd : Matrix.PosDef (discreteDiffusionKernel (α := α) β) :=
      discreteDiffusionKernel_posDef β
    have hc_pd : ∀ j : Fin n,
        (Matrix.of fun u v : xcVals j ↦ rbfCoordKernel σ j u v).PosDef := fun j ↦
      (rbfCoordKernel_isStrictlyPosDef j (hσ j)).posDef_submatrix Subtype.val_injective
    have hfinPi_pd : (Matrix.of fun u v : (∀ j : Fin n, xcVals j) ↦
        ∏ j : Fin n, rbfCoordKernel σ j (u j) (v j)).PosDef := by
      have h_aux : ∀ (k : ℕ) (γ : Fin k → Type) [∀ j, Finite (γ j)]
          {M : ∀ j, Matrix (γ j) (γ j) ℝ} (_hM : ∀ j, (M j).PosDef),
          (Matrix.of fun u v : (∀ j, γ j) ↦ ∏ j, M j (u j) (v j)).PosDef := by
        intro k
        induction k with
        | zero =>
          intro γ _ M _
          classical
          let _ : ∀ j, Fintype (γ j) := fun j ↦ Fintype.ofFinite (γ j)
          refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by ext u v; simp, fun w hw ↦ ?_⟩
          have hw0 : w default ≠ 0 := fun h0 ↦
            hw (funext fun x ↦ by rw [Unique.eq_default x]; exact h0)
          have hdot : star w ⬝ᵥ (Matrix.of fun u v : ∀ j : Fin 0, γ j ↦
              ∏ j : Fin 0, M j (u j) (v j)) *ᵥ w = w default * w default := by
            simp [dotProduct, Matrix.mulVec]
          rw [hdot]
          exact mul_self_pos.mpr hw0
        | succ k ih =>
          intro γ _ M hM
          let e : (∀ j : Fin (k + 1), γ j) ≃ γ 0 × ∀ j : Fin k, γ j.succ :=
            { toFun := fun x ↦ (x 0, fun j ↦ x j.succ)
              invFun := fun p ↦ Fin.cons p.1 p.2
              left_inv := fun x ↦
                funext (Fin.cases (Fin.cons_zero _ _) (fun j ↦ Fin.cons_succ _ _ j))
              right_inv := fun ⟨p₁, p₂⟩ ↦
                Prod.ext (Fin.cons_zero p₁ p₂) (funext fun j ↦ Fin.cons_succ p₁ p₂ j) }
          have hkr := (hM 0).kronecker (ih (fun j ↦ γ j.succ) (fun j ↦ hM j.succ))
          have hsub := hkr.submatrix e.injective
          have heq : Matrix.submatrix (M 0 ⊗ₖ Matrix.of fun u v : ∀ j : Fin k, γ j.succ ↦
              ∏ j, M j.succ (u j) (v j)) e e =
              Matrix.of fun u v : ∀ j : Fin (k + 1), γ j ↦ ∏ j, M j (u j) (v j) := by
            ext u v
            simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Fin.prod_univ_succ, e]
          exact heq ▸ hsub
      exact h_aux n (fun j ↦ xcVals j) hc_pd
    have hgrid_pd : (Matrix.of fun p q : Rd × (∀ j : Fin n, xcVals j) ↦
        discreteDiffusionKernel β p.1 q.1 * ∏ j, rbfCoordKernel σ j (p.2 j) (q.2 j)).PosDef := by
      have hkr := hdisc_pd.kronecker hfinPi_pd
      have heq : (Matrix.of (discreteDiffusionKernel β) ⊗ₖ
          Matrix.of fun u v : (∀ j : Fin n, xcVals j) ↦
            ∏ j, rbfCoordKernel σ j (u j) (v j)) =
          Matrix.of fun p q : Rd × (∀ j : Fin n, xcVals j) ↦
            discreteDiffusionKernel β p.1 q.1 * ∏ j, rbfCoordKernel σ j (p.2 j) (q.2 j) := by
        ext p q
        simp [Matrix.kroneckerMap_apply]
      exact heq ▸ hkr
    let φ : Fin N → Rd × (∀ j : Fin n, xcVals j) := fun r ↦
      ((z r).1, fun j ↦
        ⟨(z r).2 j, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ r))⟩)
    have hφ : Function.Injective φ := fun r₁ r₂ heq ↦ by
      have h1 : (z r₁).1 = (z r₂).1 :=
        congrArg (fun p : Rd × (∀ j : Fin n, xcVals j) ↦ p.1) heq
      have h2 : (z r₁).2 = (z r₂).2 := by
        ext j
        exact congrArg Subtype.val
          (congrFun (congrArg (fun p : Rd × (∀ j : Fin n, xcVals j) ↦ p.2) heq) j)
      exact hz (Prod.ext h1 h2)
    have hsub := hgrid_pd.submatrix hφ
    have heq_sub : Matrix.submatrix
        (Matrix.of fun p q : Rd × (∀ j : Fin n, xcVals j) ↦
          discreteDiffusionKernel β p.1 q.1 * ∏ j, rbfCoordKernel σ j (p.2 j) (q.2 j)) φ φ =
        Matrix.of fun r s : Fin N ↦ ∏ d : Fin (m + n), baseKernel β σ d (z r) (z s) := by
      ext r s
      simp [φ, prod_baseKernel_eq]
    exact heq_sub ▸ hsub

/-- **Strict positive definiteness of the additive hybrid diffusion kernel**
(`Theorem 4.1`, `files/technical_section.tex:160-162`) on
`(∀ i, α i) × EuclideanSpace ℝ (Fin n)`: whenever `1 ≤ m + n`, `θ (m + n) ≠ 0`, and
`∀ j, σ j ≠ 0`, `Papers.arxiv_2106_04682.additiveHybridKernel θ β σ` is strictly positive definite
on every finite pairwise-distinct sample configuration for every `β : Fin m → ℝ`. -/
theorem additiveHybridKernel_isStrictlyPosDef {m n : ℕ} (hm_n : 1 ≤ m + n)
    {α : Fin m → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {θ : ℕ → ℝ} (hθ : θ (m + n) ≠ 0) (β : Fin m → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ j, σ j ≠ 0) :
    Matrix.IsStrictlyPosDef (additiveHybridKernel (α := α) θ β σ) := by
  have htop_strict : Matrix.IsStrictlyPosDef (additiveOrderKernel (α := α) θ β σ (m + n)) := by
    have hbase :=
      (posDef_of_prod_discrete_rbf (α := α) β hσ).const_mul_of_pos (sq_pos_of_ne_zero hθ)
    have heq : (fun x y : (∀ i, α i) × EuclideanSpace ℝ (Fin n) ↦
        (θ (m + n)) ^ 2 * ∏ d : Fin (m + n), baseKernel β σ d x y) =
        additiveOrderKernel (α := α) θ β σ (m + n) := by
      ext x y
      rw [additiveOrderKernel_eq_mul_unweighted, unweightedAdditiveKernel_top]
    exact heq ▸ hbase
  have hlow_psd : Matrix.PosSemidef fun x y : (∀ i, α i) × EuclideanSpace ℝ (Fin n) ↦
      ∑ p ∈ Finset.Icc 1 (m + n - 1), additiveOrderKernel (α := α) θ β σ p x y :=
    posSemidef_finset_sum _ fun p _ ↦ additiveOrderKernel_posSemidef θ β σ p
  have hadd := htop_strict.add_posSemidef hlow_psd
  have hsplit : additiveOrderKernel (α := α) θ β σ (m + n) +
      (fun x y ↦ ∑ p ∈ Finset.Icc 1 (m + n - 1), additiveOrderKernel (α := α) θ β σ p x y) =
      additiveHybridKernel (α := α) θ β σ := by
    ext x y
    simp only [Pi.add_apply, additiveHybridKernel_def]
    have hIcc : Finset.Icc 1 (m + n) = insert (m + n) (Finset.Icc 1 (m + n - 1)) := by
      ext p; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  exact hsplit ▸ hadd

/-- **Sharpness witness for additive hybrid kernel universality**:
on `{0, 1} × [0, 1]` (`m = 1, n = 1`), setting `θ 1 = 1` and `θ 2 = 0` yields the first-order
additive kernel `K₁(x, x') = k_d(x_d, x'_d) + k_c(x_c, x'_c)`, which fails universality because
every linear combination of sections has zero mixed discrete-continuous difference across the four
corners `(0, 0), (0, 1), (1, 0), (1, 1)`. -/
theorem not_isUniversalKernel_additiveHybridKernel_zero_top :
    let Xc : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let θ : ℕ → ℝ := fun p ↦ if p = 1 then 1 else 0
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    IsCompact Xc ∧ Xc.Nonempty ∧
      ¬ TauCeti.IsUniversalKernel
        (fun x y : (Fin 1 → Bool) × Xc ↦
          additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
            (y.1, (y.2 : EuclideanSpace ℝ (Fin 1)))) := by
  intro Xc θ β σ
  have hXc_comp : IsCompact Xc := isCompact_finOne_Icc 0 1
  have hXc_ne : Xc.Nonempty := ⟨0, by simp [Xc]⟩
  refine ⟨hXc_comp, hXc_ne, ?_⟩
  have : CompactSpace Xc := isCompact_iff_compactSpace.mp hXc_comp
  intro huniv
  let b₀ : Fin 1 → Bool := fun _ ↦ false
  let b₁ : Fin 1 → Bool := fun _ ↦ true
  let c₀ : Xc := ⟨0, by simp [Xc]⟩
  let c₁ : Xc := ⟨WithLp.toLp 2 fun _ ↦ 1, by simp [Xc]⟩
  let x00 : (Fin 1 → Bool) × Xc := (b₀, c₀)
  let x01 : (Fin 1 → Bool) × Xc := (b₀, c₁)
  let x10 : (Fin 1 → Bool) × Xc := (b₁, c₀)
  let x11 : (Fin 1 → Bool) × Xc := (b₁, c₁)
  let K : (Fin 1 → Bool) × Xc → (Fin 1 → Bool) × Xc → ℝ := fun x y ↦
    additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
      (y.1, (y.2 : EuclideanSpace ℝ (Fin 1)))
  have hK_add : ∀ x y : (Fin 1 → Bool) × Xc,
      K x y = discreteCoordKernel (fun _ ↦ Bool) β 0 (x.1 0) (y.1 0) +
        rbfCoordKernel σ 0 ((x.2 : EuclideanSpace ℝ (Fin 1)) 0)
          ((y.2 : EuclideanSpace ℝ (Fin 1)) 0) := by
    intro x y
    have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    rw [show K x y = additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
        (y.1, (y.2 : EuclideanSpace ℝ (Fin 1))) from rfl,
      additiveHybridKernel_def, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
      additiveOrderKernel_def, additiveOrderKernel_def]
    simp only [θ, ↓reduceIte, one_pow, one_mul,
      show ¬((2 : ℕ) = 1) by decide, zero_pow two_ne_zero, zero_mul, add_zero]
    rw [h1, Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
      Finset.prod_singleton, Finset.prod_singleton,
      show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
      show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
      baseKernel_castAdd, baseKernel_natAdd]
  have hcross_K : ∀ x : (Fin 1 → Bool) × Xc,
      K x x00 - K x x01 - K x x10 + K x x11 = 0 := by
    intro x
    simp only [hK_add, x00, x01, x10, x11]
    ring
  have hcross_span : ∀ f ∈ Submodule.span ℝ {h : C((Fin 1 → Bool) × Xc, ℝ) | ∃ x, ⇑h = K x},
      f x00 - f x01 - f x10 + f x11 = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, hgx⟩ := hg
      rw [congrFun hgx x00, congrFun hgx x01, congrFun hgx x10, congrFun hgx x11]
      exact hcross_K x
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ =>
      simp only [ContinuousMap.coe_add, Pi.add_apply]
      linarith
    | smul r g _ ih =>
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      calc r * g x00 - r * g x01 - r * g x10 + r * g x11
          = r * (g x00 - g x01 - g x10 + g x11) := by ring
        _ = r * 0 := by rw [ih]
        _ = 0 := mul_zero r
  let target : C((Fin 1 → Bool) × Xc, ℝ) :=
    { toFun := fun p ↦ if p.1 0 = true then ((p.2 : EuclideanSpace ℝ (Fin 1)) 0) else 0
      continuous_toFun := by
        refine Continuous.if ?_ ?_ continuous_const
        · intro a ha
          exfalso
          have hmem : a ∈ frontier {p : (Fin 1 → Bool) × Xc | p.1 0 = true} := ha
          have hclopen : IsClopen {p : (Fin 1 → Bool) × Xc | p.1 0 = true} :=
            (isClopen_discrete {true}).preimage ((continuous_apply 0).comp continuous_fst)
          rw [hclopen.frontier_eq] at hmem
          exact hmem
        · exact (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd) }
  have htarget_vals : target x00 = 0 ∧ target x01 = 0 ∧ target x10 = 0 ∧ target x11 = 1 := by
    simp [target, x00, x01, x10, x11, b₀, b₁, c₀, c₁]
  have hdense := (TauCeti.isUniversalKernel_def K).mp huniv
  obtain ⟨f, hf_mem, hf_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ target) (1 / 8 : ℝ) (by norm_num)
  have h00 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x00
  have h01 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x01
  have h10 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x10
  have h11 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x11
  rw [Real.dist_eq, htarget_vals.1] at h00
  rw [Real.dist_eq, htarget_vals.2.1] at h01
  rw [Real.dist_eq, htarget_vals.2.2.1] at h10
  rw [Real.dist_eq, htarget_vals.2.2.2] at h11
  have hf0 := hcross_span f hf_mem
  have ha : |(0 - f x00) - (0 - f x01)| < 1 / 4 := by
    calc |(0 - f x00) - (0 - f x01)| ≤ |0 - f x00| + |0 - f x01| := abs_sub _ _
      _ < 1 / 8 + 1 / 8 := add_lt_add h00 h01
      _ = 1 / 4 := by norm_num
  have hb : |-(0 - f x10) + (1 - f x11)| < 1 / 4 := by
    calc |-(0 - f x10) + (1 - f x11)| ≤ |-(0 - f x10)| + |1 - f x11| := abs_add_le _ _
      _ = |0 - f x10| + |1 - f x11| := by rw [abs_neg]
      _ < 1 / 8 + 1 / 8 := add_lt_add h10 h11
      _ = 1 / 4 := by norm_num
  have htri : |((0 - f x00) - (0 - f x01)) + (-(0 - f x10) + (1 - f x11))| < 1 / 2 :=
    (abs_add_le _ _).trans_lt (by linarith)
  have hbound : |(0 - f x00) - (0 - f x01) - (0 - f x10) + (1 - f x11)| < 1 / 2 := by
    simpa [sub_eq_add_neg, add_assoc] using htri
  have heval1 : (0 - f x00) - (0 - f x01) - (0 - f x10) + (1 - f x11) = 1 := by linarith
  rw [heval1, abs_one] at hbound
  norm_num at hbound

/-- **Sharpness witness for `1 ≤ m + n`**: when `m = 0` and `n = 0`, the additive hybrid
kernel sums over the empty range `Finset.Icc 1 0 = ∅` and vanishes identically, failing
universality on the nonempty compact space `(Fin 0 → Bool) × Set.univ`. -/
theorem not_isUniversalKernel_additiveHybridKernel_zero_dim :
    let Xc : Set (EuclideanSpace ℝ (Fin 0)) := Set.univ
    let θ : ℕ → ℝ := fun _ ↦ 1
    let β : Fin 0 → ℝ := Fin.elim0
    let σ : Fin 0 → ℝ := Fin.elim0
    IsCompact Xc ∧ Xc.Nonempty ∧
      ¬ TauCeti.IsUniversalKernel
        (fun x y : (Fin 0 → Bool) × Xc ↦
          additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 0)))
            (y.1, (y.2 : EuclideanSpace ℝ (Fin 0)))) := by
  intro Xc θ β σ
  have hXc_comp : IsCompact Xc := isCompact_univ
  have hXc_ne : Xc.Nonempty := ⟨0, Set.mem_univ _⟩
  refine ⟨hXc_comp, hXc_ne, ?_⟩
  have : CompactSpace Xc := isCompact_iff_compactSpace.mp hXc_comp
  intro huniv
  let K : (Fin 0 → Bool) × Xc → (Fin 0 → Bool) × Xc → ℝ := fun x y ↦
    additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 0)))
      (y.1, (y.2 : EuclideanSpace ℝ (Fin 0)))
  have hK0 : ∀ x y, K x y = 0 := by
    intro x y
    simp [K, additiveHybridKernel_def]
  have hspan0 : ∀ f ∈ Submodule.span ℝ {h : C((Fin 0 → Bool) × Xc, ℝ) | ∃ x, ⇑h = K x},
      f (Fin.elim0, ⟨0, Set.mem_univ _⟩) = 0 := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, hgx⟩ := hg
      rw [congrFun hgx _, hK0]
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul r g _ ih => simp [ih]
  have hdense := (TauCeti.isUniversalKernel_def K).mp huniv
  obtain ⟨f, hf_mem, hf_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ (1 : C((Fin 0 → Bool) × Xc, ℝ)))
      (1 / 2 : ℝ) (by norm_num)
  have hpt := (ContinuousMap.dist_lt_iff (by norm_num)).mp
    hf_dist (Fin.elim0, ⟨0, Set.mem_univ _⟩)
  rw [Real.dist_eq, ContinuousMap.one_apply, hspan0 f hf_mem, sub_zero, abs_one] at hpt
  norm_num at hpt

/-- **Sharpness witness for `∀ j, σ j ≠ 0`**: on `{0, 1} × [0, 1]` (`m = 1, n = 1`) with
`θ ≡ 1`, `β ≡ 1`, and `σ 0 = 0`, the continuous coordinate kernel vanishes identically
(`1 / 0 = 0`), so every kernel section is constant in the continuous variable and fails
universality. -/
theorem not_isUniversalKernel_additiveHybridKernel_zero_sigma :
    let Xc : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
    let θ : ℕ → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 0
    IsCompact Xc ∧ Xc.Nonempty ∧
      ¬ TauCeti.IsUniversalKernel
        (fun x y : (Fin 1 → Bool) × Xc ↦
          additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
            (y.1, (y.2 : EuclideanSpace ℝ (Fin 1)))) := by
  intro Xc θ β σ
  have hXc_comp : IsCompact Xc := isCompact_finOne_Icc 0 1
  have hXc_ne : Xc.Nonempty := ⟨0, by simp [Xc]⟩
  refine ⟨hXc_comp, hXc_ne, ?_⟩
  have : CompactSpace Xc := isCompact_iff_compactSpace.mp hXc_comp
  intro huniv
  let b₀ : Fin 1 → Bool := fun _ ↦ false
  let c₀ : Xc := ⟨0, by simp [Xc]⟩
  let c₁ : Xc := ⟨WithLp.toLp 2 fun _ ↦ 1, by simp [Xc]⟩
  let x₀ : (Fin 1 → Bool) × Xc := (b₀, c₀)
  let x₁ : (Fin 1 → Bool) × Xc := (b₀, c₁)
  let K : (Fin 1 → Bool) × Xc → (Fin 1 → Bool) × Xc → ℝ := fun x y ↦
    additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
      (y.1, (y.2 : EuclideanSpace ℝ (Fin 1)))
  have hrbf0 : ∀ u v : ℝ, rbfCoordKernel σ 0 u v = 0 := fun u v ↦ by
    simp [rbfCoordKernel_def, σ]
  have hK_eq : ∀ x : (Fin 1 → Bool) × Xc, K x x₀ = K x x₁ := by
    intro x
    have hIcc : Finset.Icc 1 (1 + 1) = {1, 2} := by decide
    have h1 : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
    have h2 : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by decide
    have hval : ∀ y : (Fin 1 → Bool) × Xc,
        K x y = discreteCoordKernel (fun _ ↦ Bool) β 0 (x.1 0) (y.1 0) := by
      intro y
      rw [show K x y = additiveHybridKernel θ β σ (x.1, (x.2 : EuclideanSpace ℝ (Fin 1)))
          (y.1, (y.2 : EuclideanSpace ℝ (Fin 1))) from rfl,
        additiveHybridKernel_def, hIcc, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
        additiveOrderKernel_def, additiveOrderKernel_def]
      simp only [θ, one_pow, one_mul]
      rw [h1, h2, Finset.sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
        Finset.sum_singleton, Finset.prod_singleton, Finset.prod_singleton,
        Fin.prod_univ_two,
        show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
        show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl,
        baseKernel_castAdd, baseKernel_natAdd, hrbf0, add_zero, mul_zero, add_zero]
    rw [hval x₀, hval x₁]
  have hspan_eq : ∀ f ∈ Submodule.span ℝ {h : C((Fin 1 → Bool) × Xc, ℝ) | ∃ x, ⇑h = K x},
      f x₀ = f x₁ := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨x, hgx⟩ := hg
      rw [congrFun hgx x₀, congrFun hgx x₁, hK_eq x]
    | zero => simp
    | add g₁ g₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
    | smul r g _ ih => simp [ih]
  let target : C((Fin 1 → Bool) × Xc, ℝ) :=
    { toFun := fun p ↦ (p.2 : EuclideanSpace ℝ (Fin 1)) 0
      continuous_toFun :=
        (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd) }
  have hdense := (TauCeti.isUniversalKernel_def K).mp huniv
  obtain ⟨f, hf_mem, hf_dist⟩ :=
    Metric.mem_closure_iff.mp (hdense.closure_eq ▸ Set.mem_univ target) (1 / 4 : ℝ) (by norm_num)
  have h0 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x₀
  have h1 := (ContinuousMap.dist_lt_iff (by norm_num)).mp hf_dist x₁
  rw [Real.dist_eq] at h0 h1
  have ht0 : target x₀ = 0 := by simp [target, x₀, c₀]
  have ht1 : target x₁ = 1 := by simp [target, x₁, c₁]
  rw [ht0, zero_sub, abs_neg, hspan_eq f hf_mem] at h0
  rw [ht1] at h1
  have htri : |(1 : ℝ)| ≤ |1 - f x₁| + |f x₁| := by
    simpa using abs_add_le (1 - f x₁) (f x₁)
  rw [abs_one] at htri
  linarith

/-- **Joint intended-domain non-vacuity witness**: on `{0, 1}² × closedBall 0 1 ⊆ ℝ²`
(`m = 2`, `n = 2`, non-degenerate `2`-dimensional discrete and continuous components, `θ ≡ 1`,
`β ≡ 1`, `σ ≡ 1`), all hypotheses of
`Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel`,
`Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_bool`,
`Papers.arxiv_2106_04682.isUniversalKernel_additiveHybridKernel_cont_bool`,
`Papers.arxiv_2106_04682.additiveHybridKernel_isStrictlyPosDef`,
`Papers.arxiv_2106_04682.gpGramMatrix_posDef`, and
`Papers.arxiv_2106_04682.gpPosteriorVar_nonneg` are jointly satisfied on a concrete 2-point
hybrid observation design. -/
theorem hybo_intended_domain_witness :
    IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty ∧
      (1 ≤ 2 + 2) ∧ ((fun _ : ℕ ↦ (1 : ℝ)) (2 + 2) ≠ 0) ∧
      (∀ j : Fin 2, (fun _ : Fin 2 ↦ (1 : ℝ)) j ≠ 0) ∧
      TauCeti.IsUniversalKernel
        (fun x y : (Fin 2 → Bool) × Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
          @additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _
            (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (x.1, (x.2 : EuclideanSpace ℝ (Fin 2)))
            (y.1, (y.2 : EuclideanSpace ℝ (Fin 2)))) ∧
      TauCeti.IsUniversalKernel
        (fun x y : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × (Fin 2 → Bool) ↦
          @additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _
            (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (x.2, (x.1 : EuclideanSpace ℝ (Fin 2)))
            (y.2, (y.1 : EuclideanSpace ℝ (Fin 2)))) ∧
      Matrix.IsStrictlyPosDef
        (@additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)) ∧
      (gpGramMatrix
        (@additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
        ![(fun _ ↦ false, (0 : EuclideanSpace ℝ (Fin 2))),
          (fun _ ↦ true, (0 : EuclideanSpace ℝ (Fin 2)))]
        1).PosDef ∧
      0 ≤ gpPosteriorVar
        (@additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _
          (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1))
        ![(fun _ ↦ false, (0 : EuclideanSpace ℝ (Fin 2))),
          (fun _ ↦ true, (0 : EuclideanSpace ℝ (Fin 2)))]
        1
        ((fun i : Fin 2 ↦ decide (i = 0)), (0 : EuclideanSpace ℝ (Fin 2))) := by
  let Xc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let θ : ℕ → ℝ := fun _ ↦ 1
  let β : Fin 2 → ℝ := fun _ ↦ 1
  let σ : Fin 2 → ℝ := fun _ ↦ 1
  let K := @additiveHybridKernel 2 2 (fun _ : Fin 2 ↦ Bool) _ _ θ β σ
  let xs : Fin 2 → (Fin 2 → Bool) × EuclideanSpace ℝ (Fin 2) :=
    ![(fun _ ↦ false, 0), (fun _ ↦ true, 0)]
  let x₀ : (Fin 2 → Bool) × EuclideanSpace ℝ (Fin 2) := (fun i ↦ decide (i = 0), 0)
  have hXc : IsCompact Xc := isCompact_closedBall 0 1
  have hne : Xc.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hpsd : Matrix.PosSemidef K := additiveHybridKernel_posSemidef θ β σ
  refine ⟨hXc, hne, by decide, by simp, fun _ ↦ one_ne_zero,
    isUniversalKernel_additiveHybridKernel_bool (by decide) hXc (by simp) β
      (fun _ ↦ one_ne_zero),
    isUniversalKernel_additiveHybridKernel_cont_bool (by decide) hXc (by simp) β
      (fun _ ↦ one_ne_zero),
    additiveHybridKernel_isStrictlyPosDef (by decide) (by simp) β
      (fun _ ↦ one_ne_zero),
    gpGramMatrix_posDef hpsd xs zero_lt_one,
    gpPosteriorVar_nonneg hpsd xs zero_lt_one x₀⟩

end UniversalityAndStrictPosDef

end Papers.arxiv_2106_04682
