/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Abate, "Multipoint Julia theorems",
   arXiv:2101.03559, https://arxiv.org/abs/2101.03559, DOI: https://doi.org/10.4171/rlm/950.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03559.BlaschkeFactorization
public import Papers.arxiv_2101_03559.ClassicalJulia

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Papers.arxiv_2101_03559.BlaschkeDecomp

/-!
# Multipoint Boundary-1 Herglotz–Cayley Inequality and Blaschke Rigidity

Formalizes the Cayley transform real-part identities and inverse Cayley map, finite boundary
dilation and exact partial-fraction Cayley decomposition for finite Blaschke products, and the
master multipoint boundary-`1` Herglotz–Cayley inequality and Blaschke-degree rigidity theorem for
holomorphic self-maps of `Metric.ball (0 : ℂ) 1`, proved under standard Lean axioms.

## Main declarations

* `re_one_add_div_one_sub`, `re_one_add_div_one_sub_pos`,
  `re_sphere_add_div_sub`, `re_sphere_add_div_sub_of_ne`,
  `re_sphere_add_div_sub_of_mem_sphere`,
  `re_sphere_add_div_sub_pos`, `invCayley_mem_ball`,
  `differentiableOn_invCayley`, `one_sub_invCayley_ne_zero`,
  `one_add_div_one_sub_invCayley`:
  Cayley transform real-part identities and holomorphic inverse Cayley map from the open right
  half-plane into `Metric.ball (0 : ℂ) 1`.
* `boundaryDilation_lt_top_of_isBlaschkeOfDegree`,
  `deriv_blaschkeProduct_eq_mul_boundaryDilationVal`,
  `re_cayley_eq_sum_of_isBlaschkeOfDegree`,
  `cayley_norm_eq_sum_of_isBlaschkeOfDegree`:
  finiteness of boundary dilation for positive-degree Blaschke products and the exact Cayley
  partial-fraction identity for finite Blaschke products taking nontangential limit `1` at `n`
  distinct boundary points.
* `re_cayley_ge_sum_of_boundary_one`,
  `cayley_norm_ge_sum_of_boundary_one`,
  `cayley_eq_exists_iff_isBlaschkeOfDegree`,
  `cayley_eq_forall_iff_isBlaschkeOfDegree`,
  `re_cayley_eq_exists_iff_isBlaschkeOfDegree`,
  `re_cayley_eq_forall_iff_isBlaschkeOfDegree`:
  master multipoint boundary-`1` Herglotz–Cayley inequality and pointwise/global equality rigidity
  characterizing `IsBlaschkeOfDegree g n`.

## Source correspondence

Corresponds to the multipoint boundary-`1` Herglotz–Cayley inequality and Blaschke-degree rigidity
arguments of Marco Abate, *Multipoint Julia theorems* (`arXiv:2101.03559`,
`main.tex`):

* `\label{eq:1.CPu}` and `\label{eq:2.CPzqua}` (inequality and induction):
  `re_cayley_ge_sum_of_boundary_one`,
  `cayley_norm_ge_sum_of_boundary_one`.
* Equality rigidity and converse finite-Blaschke partial-fraction identity in `\label{th:1.CPtrue}`
  and `\label{th:2.CPgenz}`: `re_cayley_eq_sum_of_isBlaschkeOfDegree`,
  `cayley_norm_eq_sum_of_isBlaschkeOfDegree`,
  `cayley_eq_exists_iff_isBlaschkeOfDegree`,
  `cayley_eq_forall_iff_isBlaschkeOfDegree`,
  `re_cayley_eq_exists_iff_isBlaschkeOfDegree`,
  `re_cayley_eq_forall_iff_isBlaschkeOfDegree`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2101_03559

open Complex Filter Metric Set
open scoped ComplexConjugate Topology

/-! ### Section 1: Cayley Real-Part Identities and Inverse Cayley Map -/

section CayleyIdentities

private lemma sub_ne_zero_of_sphere_ball {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : σ - z ≠ 0 := fun h0 ↦ by
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h2 : ‖σ‖ = 1 := mem_sphere_zero_iff_norm.mp hσ
  rw [sub_eq_zero.mp h0] at h2; linarith

private lemma one_sub_ne_zero_of_ball {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) : 1 - w ≠ 0 :=
  sub_ne_zero_of_sphere_ball (mem_sphere_zero_iff_norm.mpr norm_one) hw

/-- For `σ ∈ sphere (0 : ℂ) 1` and `z ≠ σ`, the real part of `(σ + z) / (σ - z)` equals
`(1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2`. -/
theorem re_sphere_add_div_sub_of_ne {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hne : z ≠ σ) :
    ((σ + z) / (σ - z)).re = (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 := by
  have hσz : σ - z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hmul : (σ + z) * starRingEnd ℂ (σ - z) =
      (σ * starRingEnd ℂ σ - z * starRingEnd ℂ z) +
        (z * starRingEnd ℂ σ - starRingEnd ℂ (z * starRingEnd ℂ σ)) := by
    simp only [map_sub, map_mul, starRingEnd_self_apply]; ring
  have hre : ((σ + z) * starRingEnd ℂ (σ - z)).re = 1 - ‖z‖ ^ 2 := by
    rw [hmul, Complex.add_re, Complex.sub_re, Complex.mul_conj', Complex.mul_conj',
      Complex.sub_re, Complex.conj_re, sub_self, add_zero, mem_sphere_zero_iff_norm.mp hσ]
    norm_cast; norm_num
  have hdiv : (σ + z) / (σ - z) =
      ((σ + z) * starRingEnd ℂ (σ - z)) / ((‖σ - z‖ ^ 2 : ℝ) : ℂ) := by
    rw [← mul_div_mul_right _ _ ((map_ne_zero (starRingEnd ℂ)).mpr hσz), Complex.mul_conj']
    norm_cast
  rw [hdiv, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, hre, div_eq_mul_inv]

/-- For `σ ∈ sphere (0 : ℂ) 1` and `z ∈ ball (0 : ℂ) 1`, the real part of `(σ + z) / (σ - z)`
equals `(1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2`. -/
theorem re_sphere_add_div_sub {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ((σ + z) / (σ - z)).re = (1 - ‖z‖ ^ 2) / ‖σ - z‖ ^ 2 :=
  re_sphere_add_div_sub_of_ne hσ fun h ↦
    (sub_ne_zero_of_sphere_ball hσ hz) (sub_eq_zero.mpr h.symm)

/-- For distinct boundary points `σ, ζ ∈ sphere (0 : ℂ) 1`, `((σ + ζ) / (σ - ζ)).re = 0`. -/
theorem re_sphere_add_div_sub_of_mem_sphere {σ ζ : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hne : ζ ≠ σ) : ((σ + ζ) / (σ - ζ)).re = 0 := by
  rw [re_sphere_add_div_sub_of_ne hσ hne, mem_sphere_zero_iff_norm.mp hζ, one_pow, sub_self,
    zero_div]

/-- For `σ ∈ sphere (0 : ℂ) 1` and `z ∈ ball (0 : ℂ) 1`, `0 < ((σ + z) / (σ - z)).re`. -/
theorem re_sphere_add_div_sub_pos {σ z : ℂ} (hσ : σ ∈ sphere (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < ((σ + z) / (σ - z)).re := by
  rw [re_sphere_add_div_sub hσ hz]
  exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero_of_sphere_ball hσ hz)) 2)

/-- For `w : ℂ` with `1 - w ≠ 0`, `((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2`. -/
theorem re_one_add_div_one_sub {w : ℂ} (hw : 1 - w ≠ 0) :
    ((1 + w) / (1 - w)).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 :=
  re_sphere_add_div_sub_of_ne (mem_sphere_zero_iff_norm.mpr norm_one) (sub_ne_zero.mp hw).symm

/-- For `w ∈ ball (0 : ℂ) 1`, `0 < ((1 + w) / (1 - w)).re`. -/
theorem re_one_add_div_one_sub_pos {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    0 < ((1 + w) / (1 - w)).re :=
  re_sphere_add_div_sub_pos (mem_sphere_zero_iff_norm.mpr norm_one) hw

private lemma add_one_ne_zero_of_re_pos {W : ℂ} (hW : 0 < W.re) : W + 1 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0; simp only [Complex.add_re, Complex.one_re, Complex.zero_re]
    at hre; linarith

/-- The inverse Cayley map sends `{W : ℂ | 0 < W.re}` into `Metric.ball (0 : ℂ) 1`. -/
theorem invCayley_mem_ball {W : ℂ} (hW : 0 < W.re) : (W - 1) / (W + 1) ∈ ball (0 : ℂ) 1 := by
  have hsq : ‖W - 1‖ ^ 2 < ‖W + 1‖ ^ 2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re,
      Complex.one_re, Complex.sub_im, Complex.one_im, Complex.add_re, Complex.add_im,
      sub_zero, add_zero]; nlinarith
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (add_one_ne_zero_of_re_pos hW))]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The inverse Cayley map `W ↦ (W - 1) / (W + 1)` is complex differentiable on
`{W : ℂ | 0 < W.re}`. -/
theorem differentiableOn_invCayley :
    DifferentiableOn ℂ (fun W : ℂ ↦ (W - 1) / (W + 1)) {W : ℂ | 0 < W.re} :=
  (differentiableOn_id.sub (differentiableOn_const 1)).div
    (differentiableOn_id.add (differentiableOn_const 1)) (fun _ hW ↦ add_one_ne_zero_of_re_pos hW)

/-- For `0 < W.re`, the denominator `1 - (W - 1) / (W + 1)` is nonzero. -/
theorem one_sub_invCayley_ne_zero {W : ℂ} (hW : 0 < W.re) : 1 - (W - 1) / (W + 1) ≠ 0 :=
  one_sub_ne_zero_of_ball (invCayley_mem_ball hW)

/-- The forward Cayley map inverts `W ↦ (W - 1) / (W + 1)` on `{W : ℂ | 0 < W.re}`. -/
theorem one_add_div_one_sub_invCayley {W : ℂ} (hW : 0 < W.re) :
    (1 + (W - 1) / (W + 1)) / (1 - (W - 1) / (W + 1)) = W := by
  field_simp [add_one_ne_zero_of_re_pos hW]; ring

end CayleyIdentities

/-! ### Section 2: Boundary Dilation and Partial-Fraction Identity for Finite Blaschke Products -/

section BlaschkePartialFraction

private lemma hasNontangentialLimit_div_of_differentiableAt {f : ℂ → ℂ} {ζ : ℂ}
    (hζ : ζ ∈ sphere (0 : ℂ) 1) (hf : DifferentiableAt ℂ f ζ) :
    Complex.HasNontangentialLimit (fun z ↦ (f ζ - f z) / (ζ - z)) ζ (deriv f ζ) := by
  rw [Complex.hasNontangentialLimit_iff]; intro M _
  have hne_of_stolz : ∀ z ∈ Complex.stolzRegion ζ M, z ≠ ζ := fun z hz hEq ↦ by
    have h1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (Complex.stolzRegion_subset_ball ζ M hz)
    have h2 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    linarith [hEq ▸ h2]
  refine ((hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).mono_left
    (nhdsWithin_mono ζ hne_of_stolz)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hne := hne_of_stolz z hz
  rw [slope_def_field]; field_simp [sub_ne_zero.mpr hne.symm, sub_ne_zero.mpr hne]; ring

/-- For any finite Blaschke product `Complex.blaschkeProduct u A` (`A ≠ 0`) and boundary point
`ζ ∈ sphere (0 : ℂ) 1`, its boundary dilation at `ζ` is finite and
`deriv (Complex.blaschkeProduct u A) ζ = Complex.blaschkeProduct u A ζ * conj ζ *`
`boundaryDilationVal (Complex.blaschkeProduct u A) ζ`. -/
theorem deriv_blaschkeProduct_eq_mul_boundaryDilationVal (u : Circle) {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hAne : A ≠ 0)
    {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation (Complex.blaschkeProduct u A) ζ < ⊤ ∧
      deriv (Complex.blaschkeProduct u A) ζ =
        Complex.blaschkeProduct u A ζ * starRingEnd ℂ ζ *
          (boundaryDilationVal (Complex.blaschkeProduct u A) ζ : ℂ) := by
  let B₀ : ℂ → ℂ := Complex.blaschkeProduct u A
  have hB₀_at : DifferentiableAt ℂ B₀ ζ :=
    Complex.differentiableAt_blaschkeProduct_of_mem_closedBall u hA (sphere_subset_closedBall hζ)
  obtain ⟨hpair_lt, hbd_eq, hL_eq, _, _⟩ :=
    julia_wolff_caratheodory_of_hasNontangentialLimit_div
      (Complex.differentiableOn_blaschkeProduct_ball u hA)
      (Complex.mapsTo_blaschkeProduct_ball u hA hAne)
      hζ (Complex.mapsTo_blaschkeProduct_sphere u hA hζ)
      (hasNontangentialLimit_div_of_differentiableAt hζ hB₀_at)
  exact ⟨hbd_eq ▸ hpair_lt, hL_eq⟩

/-- Every finite Blaschke product of positive degree `1 ≤ d` has finite boundary dilation at every
point of `Metric.sphere (0 : ℂ) 1`. -/
theorem boundaryDilation_lt_top_of_isBlaschkeOfDegree {B : ℂ → ℂ} {d : ℕ}
    (hB : IsBlaschkeOfDegree B d) (hd : 1 ≤ d) {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    boundaryDilation B ζ < ⊤ := by
  obtain ⟨u, A, hA, hcard, hBeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hB
  have hAne : A ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hcard; omega
  rw [boundaryDilation_congr hBeq ζ]
  exact (deriv_blaschkeProduct_eq_mul_boundaryDilationVal u hA hAne hζ).1

private lemma eq_C_mul_prod_sub_X_of_roots {n : ℕ} {σ : Fin n → ℂ}
    (hσ_inj : Function.Injective σ) {R : Polynomial ℂ} (hR_deg : R.natDegree ≤ n)
    (hR_root : ∀ j : Fin n, R.eval (σ j) = 0) :
    ∃ a : ℂ, R = Polynomial.C a * ∏ j : Fin n, (Polynomial.C (σ j) - Polynomial.X) := by
  classical
  by_cases hR0 : R = 0
  · exact ⟨0, by simp [hR0]⟩
  · have hdvd : ∀ T : Finset (Fin n), (∀ j ∈ T, R.eval (σ j) = 0) →
        ∃ K : Polynomial ℂ, R = (∏ j ∈ T, (Polynomial.X - Polynomial.C (σ j))) * K := by
      intro T; induction T using Finset.induction_on with
      | empty => intro _; exact ⟨R, by simp⟩
      | @insert k s hks ih =>
        intro hT
        obtain ⟨K, hK⟩ := ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)
        have hprod_ne : (∏ j ∈ s, (σ k - σ j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (fun heq ↦ hks (hσ_inj heq ▸ hj))
        have hKk : K.eval (σ k) = 0 := by
          have hev := congrArg (Polynomial.eval (σ k)) hK
          rw [hT k (Finset.mem_insert_self k s), Polynomial.eval_mul, Polynomial.eval_prod] at hev
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev
          exact (mul_eq_zero.mp hev.symm).resolve_left hprod_ne
        obtain ⟨K', hK'⟩ := Polynomial.dvd_iff_isRoot.mpr hKk
        exact ⟨K', by rw [Finset.prod_insert hks, hK, hK']; ring⟩
    obtain ⟨K, hK⟩ := hdvd Finset.univ fun j _ ↦ hR_root j
    let M : Polynomial ℂ := ∏ j : Fin n, (Polynomial.X - Polynomial.C (σ j))
    have hM_monic : M.Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (σ j)
    have hK_ne : K ≠ 0 := fun h0 ↦ hR0 (by rw [hK, h0, mul_zero])
    have hM_deg : M.natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (σ j)]; simp
    have hmul_deg := Polynomial.natDegree_mul hM_monic.ne_zero hK_ne
    rw [← hK, hM_deg] at hmul_deg
    have hKC : K = Polynomial.C (K.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hML : M = (-1 : Polynomial ℂ) ^ n * ∏ j : Fin n, (Polynomial.C (σ j) - Polynomial.X) := by
      rw [show M = ∏ j : Fin n, (-(Polynomial.C (σ j) - Polynomial.X)) from
        Finset.prod_congr rfl fun j _ ↦ by ring,
        Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
    let a : ℂ := (-1 : ℂ) ^ n * K.coeff 0
    refine ⟨a, ?_⟩
    change R = M * K at hK
    rw [hK, hML]; conv_lhs => rw [hKC]
    simp only [a, Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]; ring

private lemma deriv_prod_C_sub_X_eval {n : ℕ} (σ : Fin n → ℂ) (k : Fin n) :
    (∏ j : Fin n, (Polynomial.C (σ j) - Polynomial.X)).derivative.eval (σ k) =
      -∏ i ∈ Finset.univ.erase k, (σ i - σ k) := by
  rw [(Finset.mul_prod_erase Finset.univ (fun j ↦ Polynomial.C (σ j) - Polynomial.X)
      (Finset.mem_univ k)).symm, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_C, Polynomial.derivative_X, zero_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul, add_zero,
    Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, neg_one_mul]

private lemma exists_mem_sphere_notMem_range {n : ℕ} (σ : Fin n → ℂ) :
    ∃ ζ ∈ sphere (0 : ℂ) 1, ∀ j : Fin n, ζ ≠ σ j := by
  let s : ℕ → ℂ := fun k ↦ (1 + (k : ℂ) * Complex.I) / (1 - (k : ℂ) * Complex.I)
  have hs_den : ∀ k : ℕ, 1 - (k : ℂ) * Complex.I ≠ 0 := fun k h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hs_inj : Function.Injective s := fun k₁ k₂ heq ↦ by
    have hmul := (div_eq_div_iff (hs_den k₁) (hs_den k₂)).mp heq
    have hlin : 2 * ((k₁ : ℂ) - (k₂ : ℂ)) * Complex.I = 0 := by linear_combination hmul
    exact Nat.cast_injective (sub_eq_zero.mp ((mul_eq_zero.mp
      ((mul_eq_zero.mp hlin).resolve_right Complex.I_ne_zero)).resolve_left (by norm_num)))
  obtain ⟨ζ, ⟨k, rfl⟩, hnot⟩ :=
    ((Set.infinite_range_of_injective hs_inj).sdiff (Set.finite_range σ)).nonempty
  refine ⟨s k, ?_, fun j heq ↦ hnot ⟨j, heq.symm⟩⟩
  rw [mem_sphere_zero_iff_norm]
  have hconj : starRingEnd ℂ (1 - (k : ℂ) * Complex.I) = 1 + (k : ℂ) * Complex.I := by
    simp [sub_eq_add_neg]
  dsimp only [s]
  rw [norm_div, ← hconj, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (hs_den k))]

private lemma deriv_div_eq_of_eq_of_ne_zero {P Q : Polynomial ℂ} {ζ : ℂ}
    (hQ : Q.eval ζ ≠ 0) (hPQ : P.eval ζ = Q.eval ζ) :
    deriv (fun z ↦ P.eval z / Q.eval z) ζ =
      (P.derivative.eval ζ - Q.derivative.eval ζ) / Q.eval ζ := by
  have hdiv : HasDerivAt (fun z ↦ P.eval z / Q.eval z)
      ((P.derivative.eval ζ * Q.eval ζ - P.eval ζ * Q.derivative.eval ζ) / (Q.eval ζ) ^ 2) ζ :=
    (P.hasDerivAt ζ).div (Q.hasDerivAt ζ) hQ
  rw [hdiv.deriv, hPQ]
  field_simp [hQ]

private lemma blaschke_num_den_sub_factor {u : Circle} {A : Multiset ℂ}
    (hA : Complex.IsUnitDiscBlaschkeZeros A) (hAne : A ≠ 0) {σ : Fin A.card → ℂ}
    (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hB₀_lim : ∀ j, Complex.blaschkeProduct u A (σ j) = 1) :
    (∀ j, (blaschkeNum u A).eval (σ j) = (blaschkeDen A).eval (σ j)) ∧
      ∃ c : ℂ, c ≠ 0 ∧
        blaschkeDen A - blaschkeNum u A =
          Polynomial.C c * ∏ j : Fin A.card, (Polynomial.C (σ j) - Polynomial.X) ∧
        ∀ k : Fin A.card, c * ∏ i ∈ Finset.univ.erase k, (σ i - σ k) =
          (blaschkeDen A).eval (σ k) * starRingEnd ℂ (σ k) *
            (boundaryDilationVal (Complex.blaschkeProduct u A) (σ k) : ℂ) := by
  let B₀ : ℂ → ℂ := Complex.blaschkeProduct u A
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  have hB₀_eq : ∀ z, B₀ z = P.eval z / Q.eval z := blaschkeProduct_eq_div u A
  have hPQ_σ : ∀ j, P.eval (σ j) = Q.eval (σ j) := fun j ↦
    (div_eq_one_iff_eq (blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall (hσ_mem j)))).mp
      ((hB₀_eq (σ j)).symm.trans (hB₀_lim j))
  have hQP_ne0 : Q - P ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    simp only [Polynomial.eval_sub, Polynomial.eval_zero, sub_eq_zero] at hev
    have hB₀0 : B₀ 0 = 1 := by
      rw [hB₀_eq 0, ← hev, div_self (blaschkeDen_eval_ne_zero hA (mem_closedBall_self zero_le_one))]
    have hmem := Complex.mapsTo_blaschkeProduct_ball u hA hAne (mem_ball_self one_pos)
    change B₀ 0 ∈ ball (0 : ℂ) 1 at hmem
    rw [hB₀0, mem_ball_zero_iff, norm_one] at hmem
    exact lt_irrefl 1 hmem
  have hQP_deg : (Q - P).natDegree ≤ A.card := (Polynomial.natDegree_sub_le Q P).trans
    (max_le (Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeDen_le A))
      (Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeNum_le u A)))
  obtain ⟨c, hQP_eq⟩ := eq_C_mul_prod_sub_X_of_roots hσ_inj hQP_deg fun j ↦ by simp [hPQ_σ j]
  have hc_ne : c ≠ 0 := fun hc0 ↦ hQP_ne0 (by rw [hQP_eq, hc0, map_zero, zero_mul])
  refine ⟨hPQ_σ, c, hc_ne, hQP_eq, fun k ↦ ?_⟩
  have hL_eval := congrArg (Polynomial.eval (σ k)) (congrArg Polynomial.derivative hQP_eq)
  simp only [Polynomial.derivative_sub, Polynomial.derivative_C_mul, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_C] at hL_eval
  rw [deriv_prod_C_sub_X_eval σ k] at hL_eval
  have hQσ : Q.eval (σ k) ≠ 0 := blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall (hσ_mem k))
  have hd1 : deriv B₀ (σ k) =
      (P.derivative.eval (σ k) - Q.derivative.eval (σ k)) / Q.eval (σ k) := by
    simpa [B₀, funext hB₀_eq] using deriv_div_eq_of_eq_of_ne_zero hQσ (hPQ_σ k)
  have hd2 := (deriv_blaschkeProduct_eq_mul_boundaryDilationVal u hA hAne (hσ_mem k)).2
  change deriv B₀ (σ k) =
      Complex.blaschkeProduct u A (σ k) * starRingEnd ℂ (σ k) *
        (boundaryDilationVal (Complex.blaschkeProduct u A) (σ k) : ℂ) at hd2
  rw [hB₀_lim k, one_mul] at hd2
  have hdiff_eq : P.derivative.eval (σ k) - Q.derivative.eval (σ k) =
      Q.eval (σ k) * (starRingEnd ℂ (σ k) * (boundaryDilationVal B₀ (σ k) : ℂ)) :=
    ((div_eq_iff hQσ).mp (hd1.symm.trans hd2)).trans (mul_comm _ _)
  linear_combination hL_eval + hdiff_eq

private lemma blaschke_cayley_partial_fraction_identity {g : ℂ → ℂ} {n : ℕ}
    (hg_B : IsBlaschkeOfDegree g n) (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    ∃ lam : ℂ, lam.re = 0 ∧ ∀ z ∈ ball (0 : ℂ) 1,
      1 - g z ≠ 0 ∧ (1 + g z) / (1 - g z) =
        (∑ j : Fin n, (((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) *
          ((σ j + z) / (σ j - z))) + lam := by
  have hn : 1 ≤ n := (isBlaschkeOfDegree_pos_iff_mapsTo_ball hg_B).mp hmaps
  obtain ⟨u, A, hA, rfl, hgeq⟩ := isBlaschkeOfDegree_iff_exists_blaschkeProduct.mp hg_B
  have hAne : A ≠ 0 := by intro h0; rw [h0, Multiset.card_zero] at hn; omega
  let B₀ : ℂ → ℂ := Complex.blaschkeProduct u A
  let P : Polynomial ℂ := blaschkeNum u A
  let Q : Polynomial ℂ := blaschkeDen A
  have hB₀_eq : ∀ z, B₀ z = P.eval z / Q.eval z := blaschkeProduct_eq_div u A
  have hB₀_lim : ∀ j, B₀ (σ j) = 1 := fun j ↦
    (hasNontangentialLimit_of_isClosedDiscBlaschke
      (isClosedDiscBlaschke_blaschkeProduct u hA) hgeq.symm (hσ_mem j)).1.unique
      (mem_sphere_zero_iff_norm.mp (hσ_mem j)) (hlim j)
  obtain ⟨hPQ_σ, c, hc_ne, hQP_eq, hderiv_rel⟩ :=
    blaschke_num_den_sub_factor hA hAne hσ_inj hσ_mem hB₀_lim
  let L : Polynomial ℂ := ∏ j : Fin A.card, (Polynomial.C (σ j) - Polynomial.X)
  have hβ_eq : ∀ j, boundaryDilationVal B₀ (σ j) = boundaryDilationVal g (σ j) := fun j ↦
    boundaryDilationVal_congr hgeq.symm (σ j)
  have hβ_pos : ∀ j, 0 < boundaryDilationVal g (σ j) := fun j ↦ by
    rw [← hβ_eq j]
    exact boundaryDilationVal_pos (Complex.differentiableOn_blaschkeProduct_ball u hA)
      (Complex.mapsTo_blaschkeProduct_ball u hA hAne) (hσ_mem j)
      (deriv_blaschkeProduct_eq_mul_boundaryDilationVal u hA hAne (hσ_mem j)).1
  let U : Polynomial ℂ := Q + P
  let V : Polynomial ℂ := Polynomial.C c *
    ∑ j : Fin A.card, Polynomial.C (((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) *
      (Polynomial.C (σ j) + Polynomial.X) *
      ∏ i ∈ Finset.univ.erase j, (Polynomial.C (σ i) - Polynomial.X)
  have hUV_roots : ∀ k : Fin A.card, (U - V).eval (σ k) = 0 := fun k ↦ by
    have hU_eval : U.eval (σ k) = 2 * Q.eval (σ k) := by
      dsimp only [U]; rw [Polynomial.eval_add, show P.eval (σ k) = Q.eval (σ k) from hPQ_σ k]; ring
    have hV_eval : V.eval (σ k) = 2 * Q.eval (σ k) := by
      dsimp only [V]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ by
        simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_prod, Polynomial.eval_sub]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
          (sub_self (σ k)), mul_zero]) (fun hnot ↦ absurd (Finset.mem_univ k) hnot)]
      simp only [Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub]
      have hmul : c * ((((boundaryDilationVal g (σ k))⁻¹ : ℝ) : ℂ) * (σ k + σ k) *
          ∏ i ∈ Finset.univ.erase k, (σ i - σ k)) =
          (((boundaryDilationVal g (σ k))⁻¹ : ℝ) : ℂ) * (2 * σ k) *
            (c * ∏ i ∈ Finset.univ.erase k, (σ i - σ k)) := by ring
      rw [hmul, hderiv_rel k, hβ_eq k]
      have hconj : σ k * starRingEnd ℂ (σ k) = 1 := by
        rw [Complex.mul_conj', mem_sphere_zero_iff_norm.mp (hσ_mem k)]; norm_num
      have hβ_ne : (boundaryDilationVal g (σ k) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hβ_pos k).ne'
      rw [show (((boundaryDilationVal g (σ k))⁻¹ : ℝ) : ℂ) * (2 * σ k) *
            (Q.eval (σ k) * starRingEnd ℂ (σ k) * (boundaryDilationVal g (σ k) : ℂ)) =
          2 * Q.eval (σ k) * (σ k * starRingEnd ℂ (σ k)) *
            ((((boundaryDilationVal g (σ k))⁻¹ : ℝ) : ℂ) * (boundaryDilationVal g (σ k) : ℂ)) by
          ring, hconj, Complex.ofReal_inv, inv_mul_cancel₀ hβ_ne, mul_one, mul_one]
    simp only [Polynomial.eval_sub, hU_eval, hV_eval, sub_self]
  have hV_deg : V.natDegree ≤ A.card := by
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    have hd1 : (Polynomial.C (((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) *
        (Polynomial.C (σ j) + Polynomial.X)).natDegree ≤ 1 := Polynomial.natDegree_mul_le.trans
      (by
        rw [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_add_le _ _).trans (by simp))
    have hd2 : (∏ i ∈ Finset.univ.erase j,
        (Polynomial.C (σ i) - Polynomial.X)).natDegree ≤ A.card - 1 :=
      (Polynomial.natDegree_prod_le (Finset.univ.erase j)
        fun i ↦ Polynomial.C (σ i) - Polynomial.X).trans
        ((Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ (Polynomial.natDegree_sub_le _ _).trans
          (by simp)).trans_eq (by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]))
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hUV_deg : (U - V).natDegree ≤ A.card :=
    (Polynomial.natDegree_sub_le U V).trans (max_le ((Polynomial.natDegree_add_le Q P).trans
      (max_le (Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeDen_le A))
        (Polynomial.natDegree_le_iff_degree_le.mpr (degree_blaschkeNum_le u A)))) hV_deg)
  obtain ⟨a', hUV_eq⟩ := eq_C_mul_prod_sub_X_of_roots hσ_inj hUV_deg hUV_roots
  let lam : ℂ := a' / c
  have hU_rel : U = V + Polynomial.C lam * (Q - P) := by
    have hlam : Polynomial.C lam * Polynomial.C c = Polynomial.C a' := by
      rw [← Polynomial.C_mul, div_mul_cancel₀ _ hc_ne]
    have hQP_L' : Q - P = Polynomial.C c * L := hQP_eq
    linear_combination hUV_eq - L * hlam - Polynomial.C lam * hQP_L'
  have hrat_eq : ∀ z : ℂ, Q.eval z ≠ 0 → (∀ j : Fin A.card, σ j - z ≠ 0) →
      1 - B₀ z ≠ 0 ∧ (1 + B₀ z) / (1 - B₀ z) =
        (∑ j : Fin A.card, (((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) *
          ((σ j + z) / (σ j - z))) + lam := by
    intro z hQz hσz
    have hQPz : (Q - P).eval z ≠ 0 := by
      rw [hQP_eq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      exact mul_ne_zero hc_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using hσz j)
    have h1Bz : 1 - B₀ z ≠ 0 := fun h0 ↦ hQPz (by
      rw [hB₀_eq z] at h0; simp [(div_eq_one_iff_eq hQz).mp (sub_eq_zero.mp h0).symm])
    refine ⟨h1Bz, ?_⟩
    have hU_div : U.eval z / (Q - P).eval z = (1 + B₀ z) / (1 - B₀ z) := by
      simp only [U, Polynomial.eval_add, Polynomial.eval_sub]; rw [hB₀_eq z]; field_simp [hQz, h1Bz]
    have hV_div : V.eval z / (Q - P).eval z = ∑ j : Fin A.card,
        (((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) * ((σ j + z) / (σ j - z)) := by
      rw [show Q - P = Polynomial.C c * L from hQP_eq, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_C, mul_div_mul_left _ _ hc_ne,
        Polynomial.eval_finsetSum, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← div_eq_mul_inv]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub, L]
      rw [(Finset.mul_prod_erase Finset.univ (fun i ↦ σ i - z) (Finset.mem_univ j)).symm]
      field_simp [hσz j, Finset.prod_ne_zero_iff.mpr fun i _ ↦ hσz i]
    have hrel_z := congrArg (fun p : Polynomial ℂ ↦ p.eval z / (Q - P).eval z) hU_rel
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, add_div] at hrel_z
    rwa [mul_div_cancel_right₀ _ hQPz, hU_div, hV_div] at hrel_z
  obtain ⟨ζ, hζ_sph, hζ_ne⟩ := exists_mem_sphere_notMem_range σ
  obtain ⟨h1Bζ, hζ_eq⟩ := hrat_eq ζ (blaschkeDen_eval_ne_zero hA (sphere_subset_closedBall hζ_sph))
    fun j ↦ sub_ne_zero.mpr (hζ_ne j).symm
  have hlam_re : lam.re = 0 := by
    have hre := congrArg Complex.re hζ_eq
    rw [re_one_add_div_one_sub h1Bζ, Complex.norm_blaschkeProduct_eq_one u hA hζ_sph, one_pow,
      sub_self, zero_div, Complex.add_re, Complex.re_sum] at hre
    have hsum0 : (∑ j : Fin A.card, ((((boundaryDilationVal g (σ j))⁻¹ : ℝ) : ℂ) *
        ((σ j + ζ) / (σ j - ζ))).re) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [Complex.re_ofReal_mul, re_sphere_add_div_sub_of_mem_sphere (hσ_mem j) hζ_sph (hζ_ne j),
        mul_zero]
    rw [hsum0, zero_add] at hre; exact hre.symm
  refine ⟨lam, hlam_re, fun z hz ↦ ?_⟩
  obtain ⟨h1Bz, hzeq⟩ := hrat_eq z (blaschkeDen_eval_ne_zero hA (ball_subset_closedBall hz))
    fun j ↦ sub_ne_zero_of_sphere_ball (hσ_mem j) hz
  dsimp only [B₀] at h1Bz hzeq; rw [← hgeq hz] at h1Bz hzeq; exact ⟨h1Bz, hzeq⟩

/-- **Converse Cayley partial-fraction identity (real-part form)**: for a finite Blaschke product
`g` of degree `n` mapping `ball (0 : ℂ) 1` into itself and taking nontangential limit `1` at `n`
distinct points `σ j ∈ sphere (0 : ℂ) 1`,
`((1 + g z) / (1 - g z)).re = ∑ j, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re`
for all `z ∈ ball (0 : ℂ) 1`. -/
theorem re_cayley_eq_sum_of_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg_B : IsBlaschkeOfDegree g n) (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ((1 + g z) / (1 - g z)).re =
        ∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re := by
  obtain ⟨lam, hlam_re, hrel⟩ :=
    blaschke_cayley_partial_fraction_identity hg_B hmaps hσ_inj hσ_mem hlim
  intro z hz
  have hre := congrArg Complex.re (hrel z hz).2
  rw [Complex.add_re, hlam_re, add_zero, Complex.re_sum] at hre
  exact hre.trans (Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _)

/-- **Converse Cayley partial-fraction identity (norm-squared form)**: for a finite Blaschke
product `g` of degree `n` mapping `ball (0 : ℂ) 1` into itself and taking nontangential limit `1`
at `n` distinct points `σ j ∈ sphere (0 : ℂ) 1`, `(1 - ‖g z‖ ^ 2) / ‖1 - g z‖ ^ 2` equals
`∑ j, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2)` for `z ∈ ball 0 1`. -/
theorem cayley_norm_eq_sum_of_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg_B : IsBlaschkeOfDegree g n) (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖g z‖ ^ 2) / ‖1 - g z‖ ^ 2 =
        ∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2) := by
  intro z hz
  have hre := re_cayley_eq_sum_of_isBlaschkeOfDegree hg_B hmaps hσ_inj hσ_mem hlim z hz
  rw [re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz))] at hre
  exact hre.trans (Finset.sum_congr rfl fun j _ ↦ by rw [re_sphere_add_div_sub (hσ_mem j) hz])

end BlaschkePartialFraction

/-! ### Section 3: Master Multipoint Boundary-1 Cayley Inequality and Rigidity -/

section MultipointCayleyInequality

private lemma cayley_one_point_ineq_and_rigidity {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ₀ : ℂ} (hσ₀ : σ₀ ∈ sphere (0 : ℂ) 1) (hβ₀ : boundaryDilation g σ₀ < ⊤)
    (hlim₀ : Complex.HasNontangentialLimit g σ₀ 1) :
    (∀ z ∈ ball (0 : ℂ) 1,
      (boundaryDilationVal g σ₀)⁻¹ * ((σ₀ + z) / (σ₀ - z)).re ≤ ((1 + g z) / (1 - g z)).re) ∧
    ((∃ z₀ ∈ ball (0 : ℂ) 1,
      (boundaryDilationVal g σ₀)⁻¹ * ((σ₀ + z₀) / (σ₀ - z₀)).re = ((1 + g z₀) / (1 - g z₀)).re) →
      IsBlaschkeOfDegree g 1) := by
  have hval_eq : nontangentialVal g σ₀ = 1 :=
    nontangentialVal_eq_of_hasNontangentialLimit hσ₀ hlim₀
  have hj := julia_ineq_nontangentialVal hg hmaps hσ₀ hβ₀
  rw [hval_eq] at hj
  constructor
  · intro z hz
    rw [re_sphere_add_div_sub hσ₀ hz, re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz))]
    have hpos_lhs : 0 < ‖1 - g z‖ ^ 2 / (1 - ‖g z‖ ^ 2) :=
      div_pos (pow_pos (norm_pos_iff.mpr (one_sub_ne_zero_of_ball (hmaps hz))) 2)
        (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hz)))
    simpa [inv_div, mul_inv, mul_comm, mul_left_comm, mul_assoc] using inv_anti₀ hpos_lhs (hj z hz)
  · rintro ⟨z₀, hz₀, heq⟩
    rw [re_sphere_add_div_sub hσ₀ hz₀, re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz₀))]
      at heq
    have hinv := congrArg Inv.inv heq
    simp only [inv_div, mul_inv, inv_inv] at hinv
    have hj_eq : ‖nontangentialVal g σ₀ - g z₀‖ ^ 2 / (1 - ‖g z₀‖ ^ 2) =
        boundaryDilationVal g σ₀ * (‖σ₀ - z₀‖ ^ 2 / (1 - ‖z₀‖ ^ 2)) := by
      rw [hval_eq]; linarith [hinv]
    have hbij := (julia_eq_iff_bijOn hg hmaps hσ₀ hβ₀).mp
      ((julia_eq_at_one_iff_forall hg hmaps hσ₀ hβ₀).mp ⟨z₀, hz₀, hj_eq⟩)
    exact isBlaschkeOfDegree_one_iff_isDiscAut.mpr (isDiscAut_iff.mpr ⟨hg, hbij⟩)

private lemma cayley_remainder_boundary_data {k : ℕ} {g : ℂ → ℂ} (S W h : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin (k + 2) → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1)
    (hS_def : ∀ z, S z = ∑ j : Fin (k + 1),
      (((boundaryDilationVal g (σ (Fin.castSucc j)))⁻¹ : ℝ) : ℂ) *
        ((σ (Fin.castSucc j) + z) / (σ (Fin.castSucc j) - z)))
    (hW_def : ∀ z, W z = (1 + g z) / (1 - g z) - S z)
    (hh_def : ∀ z, h z = (W z - 1) / (W z + 1))
    (hstrict : ∀ z ∈ ball (0 : ℂ) 1,
      ∑ j : Fin (k + 1), (boundaryDilationVal g (σ (Fin.castSucc j)))⁻¹ *
        ((σ (Fin.castSucc j) + z) / (σ (Fin.castSucc j) - z)).re < ((1 + g z) / (1 - g z)).re) :
    DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) ∧
      boundaryDilation h (σ (Fin.last (k + 1))) < ⊤ ∧
      boundaryDilationVal h (σ (Fin.last (k + 1))) =
        boundaryDilationVal g (σ (Fin.last (k + 1))) ∧
      Complex.HasNontangentialLimit h (σ (Fin.last (k + 1))) 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, 1 - h z ≠ 0 ∧ (1 + h z) / (1 - h z) = W z) ∧
      (∀ z : ℂ, (S z).re = ∑ j : Fin (k + 1),
        (boundaryDilationVal g (σ (Fin.castSucc j)))⁻¹ *
          ((σ (Fin.castSucc j) + z) / (σ (Fin.castSucc j) - z)).re) := by
  have hS_re : ∀ z : ℂ, (S z).re = ∑ j : Fin (k + 1),
      (boundaryDilationVal g (σ (Fin.castSucc j)))⁻¹ *
        ((σ (Fin.castSucc j) + z) / (σ (Fin.castSucc j) - z)).re := fun z ↦ by
    rw [hS_def z, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.re_ofReal_mul _ _
  have hW_re : ∀ z ∈ ball (0 : ℂ) 1, 0 < (W z).re := fun z hz ↦ by
    rw [hW_def z, Complex.sub_re, hS_re z, sub_pos]; exact hstrict z hz
  have hS_diff : DifferentiableOn ℂ S (ball (0 : ℂ) 1) := by
    rw [funext hS_def]
    exact DifferentiableOn.fun_sum fun j _ ↦ DifferentiableOn.mul (differentiableOn_const _)
      (((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id)
        fun z hz ↦ sub_ne_zero_of_sphere_ball (hσ_mem (Fin.castSucc j)) hz)
  have hW_diff : DifferentiableOn ℂ W (ball (0 : ℂ) 1) := by
    rw [funext hW_def]
    exact (((differentiableOn_const 1).add hg).div ((differentiableOn_const 1).sub hg)
      (fun z hz ↦ one_sub_ne_zero_of_ball (hmaps hz))).sub hS_diff
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) 1) := by
    rw [funext hh_def]; exact differentiableOn_invCayley.comp hW_diff fun z hz ↦ hW_re z hz
  have hh_maps : MapsTo h (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
    rw [hh_def z]; exact invCayley_mem_ball (hW_re z hz)
  let σlast : ℂ := σ (Fin.last (k + 1))
  have hσlast : σlast ∈ sphere (0 : ℂ) 1 := hσ_mem (Fin.last (k + 1))
  have hσlast_ne0 : σlast ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hσlast]; exact one_ne_zero)
  have hpair_last : boundaryDilationPair g σlast 1 < ⊤ := by
    obtain ⟨_, _, heq_pair⟩ :=
      hasNontangentialLimit_nontangentialVal hg hmaps hσlast (hβ (Fin.last (k + 1)))
    rw [nontangentialVal_eq_of_hasNontangentialLimit hσlast (hlim (Fin.last (k + 1)))] at heq_pair
    exact heq_pair ▸ hβ (Fin.last (k + 1))
  have hlim_quot := (julia_wolff_caratheodory_of_lt_top hg hmaps hσlast
    (mem_sphere_zero_iff_norm.mpr norm_one) hpair_last).2.2.1
  rw [one_mul] at hlim_quot
  have hS_cont : ContinuousAt S σlast := by
    rw [funext hS_def]
    exact (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_const _).mul (((differentiableAt_const _).add differentiableAt_id).div
        ((differentiableAt_const _).sub differentiableAt_id)
        (sub_ne_zero.mpr fun heq ↦ Fin.castSucc_ne_last j (hσ_inj heq)))).continuousAt
  have hL_ne0 : starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ) ≠ 0 :=
    mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr hσlast_ne0)
      (Complex.ofReal_ne_zero.mpr (boundaryDilationVal_pos hg hmaps hσlast
        (hβ (Fin.last (k + 1)))).ne')
  have hh_lim_div : Complex.HasNontangentialLimit (fun z ↦ (1 - h z) / (σlast - z)) σlast
      (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ)) := by
    rw [Complex.hasNontangentialLimit_iff]; intro M hM
    have h1 := ((Complex.hasNontangentialLimit_iff.mp hlim_quot M hM).inv₀ hL_ne0).congr
      fun _ ↦ inv_div _ _
    have h2 : Tendsto (fun z ↦ 1 + g z) (𝓝[Complex.stolzRegion σlast M] σlast) (𝓝 2) := by
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℂ))).add
        (Complex.hasNontangentialLimit_iff.mp (hlim (Fin.last (k + 1))) M hM)
    have hc1 : ContinuousAt (fun z : ℂ ↦ σlast - z) σlast := continuousAt_const.sub continuousAt_id
    have hc2 : ContinuousAt (fun z : ℂ ↦ 1 - S z) σlast := continuousAt_const.sub hS_cont
    have h34 : Tendsto (fun z : ℂ ↦ (σlast - z) * (1 - S z))
        (𝓝[Complex.stolzRegion σlast M] σlast) (𝓝 0) := by
      simpa using (hc1.tendsto.mono_left nhdsWithin_le_nhds).mul
        (hc2.tendsto.mono_left nhdsWithin_le_nhds)
    have hden_lim : Tendsto (fun z : ℂ ↦
          ((σlast - z) / (1 - g z)) * (1 + g z) + (σlast - z) * (1 - S z))
        (𝓝[Complex.stolzRegion σlast M] σlast)
        (𝓝 (2 / (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ)))) := by
      rw [show (2 / (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ))) =
        (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ))⁻¹ * 2 + 0 by ring]
      exact (h1.mul h2).add h34
    have hlim_res : Tendsto (fun z : ℂ ↦
          2 / (((σlast - z) / (1 - g z)) * (1 + g z) + (σlast - z) * (1 - S z)))
        (𝓝[Complex.stolzRegion σlast M] σlast)
        (𝓝 (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ))) := by
      have hdiv := (tendsto_const_nhds (x := (2 : ℂ))).div hden_lim
        (div_ne_zero (by norm_num) hL_ne0)
      rwa [show (2 : ℂ) / (2 / (starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ))) =
        starRingEnd ℂ σlast * (boundaryDilationVal g σlast : ℂ) by field_simp [hL_ne0]] at hdiv
    refine hlim_res.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz_ball := Complex.stolzRegion_subset_ball σlast M hz
    have h1gz := one_sub_ne_zero_of_ball (hmaps hz_ball)
    have hW1 := add_one_ne_zero_of_re_pos (hW_re z hz_ball)
    have hσz := sub_ne_zero_of_sphere_ball hσlast hz_ball
    rw [show 1 - h z = 2 / (W z + 1) by rw [hh_def z]; field_simp [hW1]; ring,
      show ((σlast - z) / (1 - g z)) * (1 + g z) + (σlast - z) * (1 - S z) =
        (σlast - z) * (W z + 1) by rw [hW_def z]; field_simp [h1gz]; ring]
    field_simp [hW1, hσz]
  obtain ⟨hpair_h, hbd_h, hL_h, hlim_h, _⟩ :=
    julia_wolff_caratheodory_of_hasNontangentialLimit_div hh_diff hh_maps hσlast
      (mem_sphere_zero_iff_norm.mpr norm_one) hh_lim_div
  have hβ_h_eq : boundaryDilationVal h σlast = boundaryDilationVal g σlast :=
    Complex.ofReal_injective (mul_left_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr hσlast_ne0)
      (by simpa [one_mul] using hL_h)).symm
  exact ⟨hh_diff, hh_maps, hbd_h ▸ hpair_h, hβ_h_eq, hlim_h,
    fun z hz ↦ by
      rw [hh_def z]
      exact ⟨one_sub_invCayley_ne_zero (hW_re z hz), one_add_div_one_sub_invCayley (hW_re z hz)⟩,
    hS_re⟩

private lemma cayley_ineq_and_rigidity_succ :
    ∀ k : ℕ, ∀ {g : ℂ → ℂ},
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) →
      MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) →
      ∀ {σ : Fin (k + 1) → ℂ},
        Function.Injective σ → (∀ j, σ j ∈ sphere (0 : ℂ) 1) →
        (∀ j, boundaryDilation g (σ j) < ⊤) →
        (∀ j, Complex.HasNontangentialLimit g (σ j) 1) →
        (∀ z ∈ ball (0 : ℂ) 1,
          ∑ j : Fin (k + 1), (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re ≤
            ((1 + g z) / (1 - g z)).re) ∧
        ((∃ z₀ ∈ ball (0 : ℂ) 1,
          (∑ j : Fin (k + 1), (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z₀) / (σ j - z₀)).re) =
            ((1 + g z₀) / (1 - g z₀)).re) → IsBlaschkeOfDegree g (k + 1))
  | 0, g, hg, hmaps, σ, _, hσ_mem, hβ, hlim => by
    obtain ⟨hineq, hrig⟩ := cayley_one_point_ineq_and_rigidity hg hmaps (hσ_mem 0) (hβ 0) (hlim 0)
    exact ⟨fun z hz ↦ by simpa using hineq z hz,
      fun ⟨z₀, hz₀, heq⟩ ↦ hrig ⟨z₀, hz₀, by simpa using heq⟩⟩
  | k + 1, g, hg, hmaps, σ, hσ_inj, hσ_mem, hβ, hlim => by
    classical
    let σ' : Fin (k + 1) → ℂ := σ ∘ Fin.castSucc
    have hσ'_inj : Function.Injective σ' := hσ_inj.comp (Fin.castSucc_injective (k + 1))
    obtain ⟨ih_ineq, ih_rig⟩ := cayley_ineq_and_rigidity_succ k hg hmaps hσ'_inj
      (fun j ↦ hσ_mem (Fin.castSucc j)) (fun j ↦ hβ (Fin.castSucc j))
      (fun j ↦ hlim (Fin.castSucc j))
    have hnot_eq : ¬ EqOn g (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := fun h1 ↦ by
      have h0 : g 0 ∈ ball (0 : ℂ) 1 := hmaps (mem_ball_self one_pos)
      rw [h1 (mem_ball_self one_pos), mem_ball_zero_iff, norm_one] at h0; exact lt_irrefl 1 h0
    have hstrict : ∀ z ∈ ball (0 : ℂ) 1,
        ∑ j : Fin (k + 1), (boundaryDilationVal g (σ' j))⁻¹ * ((σ' j + z) / (σ' j - z)).re <
          ((1 + g z) / (1 - g z)).re := fun z hz ↦ (ih_ineq z hz).lt_of_ne fun heq ↦ by
      have hcard := card_boundary_fiber_one_le_of_isBlaschkeOfDegree (ih_rig ⟨z, hz, heq⟩) hnot_eq
        (Finset.univ.image σ) fun ζ hζ ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hζ; exact ⟨hσ_mem j, hlim j⟩
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    let S : ℂ → ℂ := fun z ↦ ∑ j : Fin (k + 1),
      (((boundaryDilationVal g (σ (Fin.castSucc j)))⁻¹ : ℝ) : ℂ) *
        ((σ (Fin.castSucc j) + z) / (σ (Fin.castSucc j) - z))
    let W : ℂ → ℂ := fun z ↦ (1 + g z) / (1 - g z) - S z
    let h : ℂ → ℂ := fun z ↦ (W z - 1) / (W z + 1)
    let σlast : ℂ := σ (Fin.last (k + 1))
    obtain ⟨hh_diff, hh_maps, hβ_h_lt, hβ_h_eq, hlim_h, hW_eq, hS_re⟩ :=
      cayley_remainder_boundary_data S W h hg hmaps hσ_inj hσ_mem hβ hlim
        (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hstrict
    obtain ⟨hineq_h, hrig_h⟩ :=
      cayley_one_point_ineq_and_rigidity hh_diff hh_maps (hσ_mem (Fin.last (k + 1))) hβ_h_lt hlim_h
    refine ⟨fun z hz ↦ ?_, fun ⟨z₀, hz₀, heq⟩ ↦ ?_⟩
    · have h1 := hineq_h z hz
      rw [hβ_h_eq, (hW_eq z hz).2] at h1; dsimp only [W] at h1
      rw [Complex.sub_re, hS_re z, le_sub_iff_add_le'] at h1
      rw [Fin.sum_univ_castSucc]; simpa [add_comm] using h1
    · have h1 : (boundaryDilationVal h σlast)⁻¹ * ((σlast + z₀) / (σlast - z₀)).re =
          ((1 + h z₀) / (1 - h z₀)).re := by
        rw [hβ_h_eq, (hW_eq z₀ hz₀).2]; dsimp only [W]
        rw [Fin.sum_univ_castSucc] at heq; rw [Complex.sub_re, hS_re z₀]; dsimp only [σlast]
        linarith
      have hh_deg1 : IsBlaschkeOfDegree h 1 := hrig_h ⟨z₀, hz₀, h1⟩
      have hh_not1 : ¬ EqOn h (fun _ ↦ (1 : ℂ)) (ball (0 : ℂ) 1) := fun h1' ↦ by
        have h0 : h 0 ∈ ball (0 : ℂ) 1 := hh_maps (mem_ball_self one_pos)
        rw [h1' (mem_ball_self one_pos), mem_ball_zero_iff, norm_one] at h0; exact lt_irrefl 1 h0
      let T : Finset (Fin (k + 1)) :=
        Finset.univ.filter fun j ↦ Complex.HasNontangentialLimit h (σ' j) 1
      have hh_sum_rel : ∀ z ∈ ball (0 : ℂ) 1, 1 - g z ≠ 0 ∧ (1 + g z) / (1 - g z) =
          (∑ j : Fin (k + 1), (((boundaryDilationVal g (σ' j))⁻¹ : ℝ) : ℂ) *
            ((σ' j + z) / (σ' j - z))) + (1 + h z) / (1 - h z) := fun z hz ↦
        ⟨one_sub_ne_zero_of_ball (hmaps hz),
          by rw [(hW_eq z hz).2]; dsimp only [W, S]; simp only [σ', Function.comp_apply]; ring⟩
      have ha_pos : ∀ j : Fin (k + 1), 0 < (boundaryDilationVal g (σ' j))⁻¹ := fun j ↦
        inv_pos.mpr (boundaryDilationVal_pos hg hmaps (hσ_mem (Fin.castSucc j))
          (hβ (Fin.castSucc j)))
      obtain ⟨_, hg_deg⟩ := isBlaschkeOfDegree_cayley_sum_sub (by omega : 1 ≤ k + 1)
        (fun j ↦ hσ_mem (Fin.castSucc j)) hσ'_inj ha_pos hh_deg1 hh_not1 hh_sum_rel T
        fun j ↦ by simp [T, σ']
      have hcard_le : k + 2 ≤ k + 1 + 1 - T.card := by
        have hfib := card_boundary_fiber_one_le_of_isBlaschkeOfDegree hg_deg hnot_eq
          (Finset.univ.image σ) fun ζ hζ ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hζ; exact ⟨hσ_mem j, hlim j⟩
        rwa [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_fin] at hfib
      rwa [show k + 1 + 1 - T.card = k + 2 by omega] at hg_deg

private lemma re_cayley_sum_eq_norm_sum {g : ℂ → ℂ} {n : ℕ} {σ : Fin n → ℂ}
    (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re) =
      ∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2) :=
  Finset.sum_congr rfl fun j _ ↦ by rw [re_sphere_add_div_sub (hσ_mem j) hz]

/-- **Master multipoint boundary-`1` Herglotz–Cayley inequality (real-part form)**: if `g` is a
holomorphic self-map of `ball (0 : ℂ) 1` with finite boundary dilation and nontangential limit `1`
at `n` distinct points `σ j ∈ sphere (0 : ℂ) 1`, then for every `z ∈ ball (0 : ℂ) 1`,
`∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re ≤`
`((1 + g z) / (1 - g z)).re`. -/
theorem re_cayley_ge_sum_of_boundary_one {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re ≤
        ((1 + g z) / (1 - g z)).re := by
  intro z hz
  rcases n with _ | k
  · simp [(re_one_add_div_one_sub_pos (hmaps hz)).le]
  · exact (cayley_ineq_and_rigidity_succ k hg hmaps hσ_inj hσ_mem hβ hlim).1 z hz

/-- **Master multipoint boundary-`1` Herglotz–Cayley inequality (norm-squared form)**: if `g` is
a holomorphic self-map of `ball (0 : ℂ) 1` with finite boundary dilation and nontangential limit
`1` at `n` distinct points `σ j ∈ sphere (0 : ℂ) 1`, then for every `z ∈ ball (0 : ℂ) 1`,
`∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2) ≤`
`(1 - ‖g z‖ ^ 2) / ‖1 - g z‖ ^ 2`. -/
theorem cayley_norm_ge_sum_of_boundary_one {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    ∀ z ∈ ball (0 : ℂ) 1,
      ∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2) ≤
        (1 - ‖g z‖ ^ 2) / ‖1 - g z‖ ^ 2 := by
  intro z hz
  have hineq := re_cayley_ge_sum_of_boundary_one hg hmaps hσ_inj hσ_mem hβ hlim z hz
  rw [re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz)),
    re_cayley_sum_eq_norm_sum hσ_mem hz] at hineq
  exact hineq

/-- **Pointwise equality rigidity for the multipoint Cayley inequality (norm-squared form)**:
equality holds at some `z₀ ∈ ball (0 : ℂ) 1` iff `g` is a finite Blaschke product of degree `n`. -/
theorem cayley_eq_exists_iff_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    (∃ z₀ ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z₀‖ ^ 2) / ‖σ j - z₀‖ ^ 2)) =
        (1 - ‖g z₀‖ ^ 2) / ‖1 - g z₀‖ ^ 2) ↔
      IsBlaschkeOfDegree g n := by
  rcases n with _ | k
  · constructor
    · rintro ⟨z₀, hz₀, heq⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty] at heq
      have hpos : 0 < (1 - ‖g z₀‖ ^ 2) / ‖1 - g z₀‖ ^ 2 := by
        rw [← re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz₀))]
        exact re_one_add_div_one_sub_pos (hmaps hz₀)
      linarith
    · intro hB0; have hle := (isBlaschkeOfDegree_pos_iff_mapsTo_ball hB0).mp hmaps; omega
  · constructor
    · rintro ⟨z₀, hz₀, heq⟩
      rw [← re_cayley_sum_eq_norm_sum hσ_mem hz₀,
        ← re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz₀))] at heq
      exact (cayley_ineq_and_rigidity_succ k hg hmaps hσ_inj hσ_mem hβ hlim).2 ⟨z₀, hz₀, heq⟩
    · intro hB
      exact ⟨0, mem_ball_self one_pos, (cayley_norm_eq_sum_of_isBlaschkeOfDegree hB hmaps
        hσ_inj hσ_mem hlim 0 (mem_ball_self one_pos)).symm⟩

/-- **Global equality rigidity for the multipoint Cayley inequality (norm-squared form)**: equality
holds on `ball (0 : ℂ) 1` iff `g` is a finite Blaschke product of degree `n`. -/
theorem cayley_eq_forall_iff_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    (∀ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((1 - ‖z‖ ^ 2) / ‖σ j - z‖ ^ 2)) =
        (1 - ‖g z‖ ^ 2) / ‖1 - g z‖ ^ 2) ↔
      IsBlaschkeOfDegree g n := by
  constructor
  · exact fun hforall ↦ (cayley_eq_exists_iff_isBlaschkeOfDegree hg hmaps hσ_inj hσ_mem hβ
      hlim).mp ⟨0, mem_ball_self one_pos, hforall 0 (mem_ball_self one_pos)⟩
  · intro hB z hz
    rcases n with _ | k
    · have hle := (isBlaschkeOfDegree_pos_iff_mapsTo_ball hB).mp hmaps; omega
    · exact (cayley_norm_eq_sum_of_isBlaschkeOfDegree hB hmaps hσ_inj hσ_mem hlim z hz).symm

/-- **Pointwise equality rigidity for the multipoint Cayley inequality (real-part form)**:
equality holds at some `z₀ ∈ ball (0 : ℂ) 1` iff `g` is a finite Blaschke product of degree `n`. -/
theorem re_cayley_eq_exists_iff_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    (∃ z₀ ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z₀) / (σ j - z₀)).re) =
        ((1 + g z₀) / (1 - g z₀)).re) ↔
      IsBlaschkeOfDegree g n := by
  rw [← cayley_eq_exists_iff_isBlaschkeOfDegree hg hmaps hσ_inj hσ_mem hβ hlim]
  constructor <;> rintro ⟨z₀, hz₀, heq⟩ <;> refine ⟨z₀, hz₀, ?_⟩
  · rwa [← re_cayley_sum_eq_norm_sum hσ_mem hz₀,
      ← re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz₀))]
  · rwa [re_cayley_sum_eq_norm_sum hσ_mem hz₀,
      re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz₀))]

/-- **Global equality rigidity for the multipoint Cayley inequality (real-part form)**: equality
holds on `ball (0 : ℂ) 1` iff `g` is a finite Blaschke product of degree `n`. -/
theorem re_cayley_eq_forall_iff_isBlaschkeOfDegree {g : ℂ → ℂ} {n : ℕ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {σ : Fin n → ℂ} (hσ_inj : Function.Injective σ) (hσ_mem : ∀ j, σ j ∈ sphere (0 : ℂ) 1)
    (hβ : ∀ j, boundaryDilation g (σ j) < ⊤)
    (hlim : ∀ j, Complex.HasNontangentialLimit g (σ j) 1) :
    (∀ z ∈ ball (0 : ℂ) 1,
      (∑ j : Fin n, (boundaryDilationVal g (σ j))⁻¹ * ((σ j + z) / (σ j - z)).re) =
        ((1 + g z) / (1 - g z)).re) ↔
      IsBlaschkeOfDegree g n := by
  rw [← cayley_eq_forall_iff_isBlaschkeOfDegree hg hmaps hσ_inj hσ_mem hβ hlim]
  constructor <;> intro hforall z hz <;> have h := hforall z hz
  · rwa [← re_cayley_sum_eq_norm_sum hσ_mem hz,
      ← re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz))]
  · rwa [re_cayley_sum_eq_norm_sum hσ_mem hz,
      re_one_add_div_one_sub (one_sub_ne_zero_of_ball (hmaps hz))]

end MultipointCayleyInequality

end Papers.arxiv_2101_03559
