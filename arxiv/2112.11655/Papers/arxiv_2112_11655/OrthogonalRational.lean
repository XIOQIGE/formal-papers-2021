module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yun Gao, Sui-Chung Ng, "On the rank of Hermitian polynomials and the SOS Conjecture",
arXiv:2112.11655 (v1), https://arxiv.org/abs/2112.11655 (published in Int. Math. Res. Not. IMRN,
https://doi.org/10.1093/imrn/rnac145). Original paper copyright (c) 2021-2022 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Geometry.Complex.SubspaceHyperplaneRestriction
public import PaperLib.LinearAlgebra.SesquilinearForm.IndefiniteHermitian

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Orthogonal Rational Maps Between Complex Projective Spaces and Gap Phenomenon

This module formalizes Section 2 of Yun Gao and Sui-Chung Ng, *"On the rank of Hermitian
polynomials and the SOS Conjecture"* (`arXiv:2112.11655`,
`main.tex`), establishing the theory of orthogonal rational maps
between complex projective spaces equipped with possibly indefinite or degenerate Hermitian forms
and the resulting hyperplane-containment gap theorem:

1. **Algebraic rational maps (`Papers.arxiv_2112_11655.RationalMap`)**:
   a genuine algebraic carrier `Papers.arxiv_2112_11655.RationalMap n N` consisting of a non-trivial
   `(N + 1)`-tuple of homogeneous polynomials in `ℂ[X_0, ..., X_n]` of a common degree `deg`,
   together with its vector evaluation `evalVec`, Zariski-open dense connected domain of
   definition `dom ⊆ ℙ^n(ℂ)`, holomorphic map `toFun` on `dom`, projective span invariants
   `spanFinrank` and `spanProjDim`, and the hyperplane containment equivalence
   `image_subset_hyperplane_iff` relating containment in a projective hyperplane to linear
   dependence of the defining polynomials.
2. **Orthogonal rational maps (`Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`)**:
   orthogonality preservation with respect to arbitrary complex sesquilinear forms `(B₁, B₂)`
   (specializing to the canonical signature `(r, s, t)` and `(p, q, 0)` Hermitian forms
   `canonicalHermitianForm` via `LinearMap.indefiniteHermitianForm`), together with the induced
   subspace-orthogonality transport `span_image_le_hermitianOrthogonal`.
3. **Generic `m`-plane span dimension (`Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim`)**:
   the generic projective span dimension $D_m$ of $F(M \cap \mathrm{dom}(F))$ over
   $\mathrm{GL}_{n+1}(\mathbb{C})$-parametrized $m$-planes `glSubspace n m g`, with openness and
   density of the achieving locus in all of $\mathrm{GL}_{n+1}(\mathbb{C})$ and the descending
   Macaulay staircase lower bounds `genericSpanProjDim_ge_macaulayStaircase`.
4. **Orthogonal generic-subspace dimension bound (`genericSpanProjDim_add_le`)**:
   existence of $B_1$-orthogonal generic $(m_1, m_2)$-planes in $\mathrm{GL}_{n+1}(\mathbb{C})$
   for any signature $(r, s, t)$ whenever $m_1 + m_2 + 2 \le r + s$, proved by a two-step
   continuous Gram-matrix orthogonal projection argument, yielding $D_{m_1} + D_{m_2} \le N - 1$.
5. **Gap theorem for orthogonal rational maps (`image_subset_hyperplane_of_isOrthogonal`)**:
   for an orthogonal rational map $F : \mathbb{P}^n \dashrightarrow \mathbb{P}^N$ between Hermitian
   forms of signatures $(r, s, t)$ and $(p, q, 0)$ with
   $(a + 1)(n + t + 1) \le N \le (a + 2)(n - a - t) - 2$, the image $F(\mathrm{dom}(F))$ lies
   in a projective hyperplane (equivalently, the defining polynomials are linearly dependent),
   together with an explicit degenerate-source (`t = 1`) non-vacuity witness `gap_thm_witness`.

Note that `LinearMap.indefiniteHermitianForm` is conjugate-linear in its first argument and
$\mathbb{C}$-linear in its second argument; since Hermitian forms are reflexive, the projective
orthogonality relation `Projectivization.IsHermitianOrtho` agrees identically with the convention
of `main.tex`.

## Main declarations

* `Papers.arxiv_2112_11655.RationalMap`, `Papers.arxiv_2112_11655.RationalMap.ext`,
  `Papers.arxiv_2112_11655.RationalMap.evalVec`,
  `Papers.arxiv_2112_11655.RationalMap.evalVec_smul`,
  `Papers.arxiv_2112_11655.RationalMap.contDiff_evalVec`,
  `Papers.arxiv_2112_11655.RationalMap.dom`, `Papers.arxiv_2112_11655.RationalMap.mk_mem_dom_iff`,
  `Papers.arxiv_2112_11655.RationalMap.isOpen_dom`, `Papers.arxiv_2112_11655.RationalMap.dense_dom`,
  `Papers.arxiv_2112_11655.RationalMap.nonempty_dom`,
  `Papers.arxiv_2112_11655.RationalMap.isPreconnected_dom`,
  `Papers.arxiv_2112_11655.RationalMap.toFun`, `Papers.arxiv_2112_11655.RationalMap.toFun_mk`,
  `Papers.arxiv_2112_11655.RationalMap.contMDiffOn_toFun`,
  `Papers.arxiv_2112_11655.RationalMap.mdifferentiableOn_toFun`,
  `Papers.arxiv_2112_11655.RationalMap.spanFinrank`,
  `Papers.arxiv_2112_11655.RationalMap.spanProjDim`,
  `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_iff`,
  `Papers.arxiv_2112_11655.RationalMap.spanFinrank_eq_of_linearIndependent`,
  `Papers.arxiv_2112_11655.RationalMap.spanProjDim_eq_of_linearIndependent`.
* `Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm`,
  `Papers.arxiv_2112_11655.RationalMap.hasHermitianSignature_canonicalHermitianForm`,
  `Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`,
  `Papers.arxiv_2112_11655.RationalMap.isOrthogonal_of_evalVec`,
  `Papers.arxiv_2112_11655.RationalMap.span_image_le_hermitianOrthogonal`.
* `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim`,
  `Papers.arxiv_2112_11655.RationalMap.isOpen_glSubspace_inter_dom_nonempty`,
  `Papers.arxiv_2112_11655.RationalMap.dense_glSubspace_inter_dom_nonempty`,
  `Papers.arxiv_2112_11655.RationalMap.isOpen_and_dense_genericSpanProjDim`,
  `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_ge_macaulayStaircase`.
* `Papers.arxiv_2112_11655.exists_orthogonal_glSubspace_of_isOpen_dense`,
  `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_two_le`,
  `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_le`.
* `Papers.arxiv_2112_11655.RationalMap.degenerateGap_param_bounds`,
  `Papers.arxiv_2112_11655.RationalMap.degenerateGap_comb_lower_bound`,
  `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal`,
  `Papers.arxiv_2112_11655.RationalMap.not_linearIndependent_of_isOrthogonal`,
  `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal_canonical`,
  `Papers.arxiv_2112_11655.RationalMap.gap_thm_witness`.

## Source correspondence

* `main.tex`, Section 2 (lines 160–396):
  * Definition 2.2 (`\label{orthogonal rational map}`):
    `Papers.arxiv_2112_11655.RationalMap`, `Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`,
    `Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm`.
  * Proposition 2.4 (`\label{contradict}`):
    `Papers.arxiv_2112_11655.exists_orthogonal_glSubspace_of_isOpen_dense`,
    `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_two_le`,
    `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_add_le`.
  * Proposition 2.6 (`\label{dim prop}`):
    `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim_ge_macaulayStaircase` (built directly on
    `Projectivization.glSubspace_spanProjDim_ge_isOpen_and_dense`).
  * Theorem 2.7 (`\label{gap thm}`):
    `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal`,
    `Papers.arxiv_2112_11655.RationalMap.not_linearIndependent_of_isOrthogonal`,
    `Papers.arxiv_2112_11655.RationalMap.image_subset_hyperplane_of_isOrthogonal_canonical`,
    with degenerate-source witness `Papers.arxiv_2112_11655.RationalMap.gap_thm_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2112_11655

open Projectivization

open Filter Metric MvPolynomial Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups

/-! ### 1. Algebraic rational maps between complex projective spaces -/

/-- An algebraic **rational map** `ℙ^n(ℂ) ⇢ ℙ^N(ℂ)` defined by a non-trivial `(N + 1)`-tuple of
homogeneous complex polynomials of a common degree `deg` in `n + 1` variables. -/
structure RationalMap (n N : ℕ) where
  /-- Common degree of the homogeneous defining polynomials. -/
  deg : ℕ
  /-- `(N + 1)`-tuple of homogeneous polynomials defining the map in homogeneous coordinates. -/
  polys : Fin (N + 1) → MvPolynomial (Fin (n + 1)) ℂ
  /-- Every component polynomial is homogeneous of degree `deg`. -/
  homogeneous : ∀ i, (polys i).IsHomogeneous deg
  /-- At least one component polynomial is nonzero, ensuring a dense open domain of definition. -/
  ne_zero : ∃ i, polys i ≠ 0

/-- Two algebraic rational maps are equal if and only if they have the same defining
polynomials in every coordinate. -/
@[ext] theorem RationalMap.ext {n N : ℕ} {F G : RationalMap n N}
    (h : ∀ i, F.polys i = G.polys i) : F = G := by
  obtain ⟨i, hi⟩ := F.ne_zero
  obtain ⟨s, hs⟩ := MvPolynomial.exists_coeff_ne_zero hi
  have hdeg : F.deg = G.deg := (F.homogeneous i hs).symm.trans (G.homogeneous i (h i ▸ hs))
  have hpolys : F.polys = G.polys := funext h
  cases F; cases G; congr

namespace RationalMap

section BasicAPI

variable {n N : ℕ} (F : RationalMap n N)

/-- Evaluation of the homogeneous defining polynomials of `F` on `Fin (n + 1) → ℂ`. -/
def evalVec (v : Fin (n + 1) → ℂ) : Fin (N + 1) → ℂ :=
  fun i ↦ MvPolynomial.eval v (F.polys i)

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.evalVec`. -/
theorem evalVec_def (v : Fin (n + 1) → ℂ) :
    F.evalVec v = fun i ↦ MvPolynomial.eval v (F.polys i) := rfl

/-- Componentwise evaluation of `Papers.arxiv_2112_11655.RationalMap.evalVec`. -/
@[simp, grind =] theorem evalVec_apply (v : Fin (n + 1) → ℂ) (i : Fin (N + 1)) :
    F.evalVec v i = MvPolynomial.eval v (F.polys i) := rfl

private lemma eval_smul_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin (n + 1)) ℂ}
    (hp : p.IsHomogeneous d) (c : ℂ) (v : Fin (n + 1) → ℂ) :
    MvPolynomial.eval (c • v) p = c ^ d * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have h := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  have hprod : ∏ i ∈ m.support, ((c • v) i) ^ m i = c ^ d * ∏ i ∈ m.support, (v i) ^ m i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Homogeneity scaling law `F.evalVec (c • v) = (c ^ F.deg) • F.evalVec v`. -/
theorem evalVec_smul (c : ℂ) (v : Fin (n + 1) → ℂ) :
    F.evalVec (c • v) = (c ^ F.deg) • F.evalVec v := by
  ext i; exact eval_smul_of_isHomogeneous (F.homogeneous i) c v

private lemma contDiff_mvPolynomial_eval (p : MvPolynomial (Fin (n + 1)) ℂ) :
    ContDiff ℂ ω (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const (c := a)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp =>
    simpa using hp.mul (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + 1) ↦ ℂ) j).contDiff

/-- The homogeneous polynomial evaluation map `F.evalVec` is complex-analytic (`ContDiff ℂ ω`). -/
theorem contDiff_evalVec : ContDiff ℂ ω F.evalVec :=
  contDiff_pi.mpr fun i ↦ contDiff_mvPolynomial_eval (F.polys i)

/-- The homogeneous polynomial evaluation map `F.evalVec` is continuous. -/
theorem continuous_evalVec : Continuous F.evalVec :=
  F.contDiff_evalVec.continuous

/-- The Zariski-open domain of definition of `F` in `ℙ ℂ (Fin (n + 1) → ℂ)`, consisting of all
lines `[v]` where `F.evalVec v ≠ 0`. -/
def dom : Set (ℙ ℂ (Fin (n + 1) → ℂ)) :=
  {p | F.evalVec p.rep ≠ 0}

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.dom`. -/
theorem dom_def : F.dom = {p | F.evalVec p.rep ≠ 0} := rfl

/-- Membership characterization for `Papers.arxiv_2112_11655.RationalMap.dom`. -/
theorem mem_dom_iff {p : ℙ ℂ (Fin (n + 1) → ℂ)} :
    p ∈ F.dom ↔ F.evalVec p.rep ≠ 0 := Iff.rfl

/-- Membership of `Projectivization.mk ℂ v hv` in `F.dom` is equivalent to `F.evalVec v ≠ 0`. -/
@[simp, grind =] theorem mk_mem_dom_iff {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ F.dom ↔ F.evalVec v ≠ 0 := by
  rw [mem_dom_iff]
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
  rw [← hc, Units.smul_def, F.evalVec_smul, smul_ne_zero_iff]
  exact and_iff_right (pow_ne_zero F.deg c.ne_zero)

/-- The domain of definition `F.dom` is open in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem isOpen_dom : IsOpen F.dom := by
  rw [← isQuotientMap_mk'.isOpen_preimage]
  have hpre : mk' ℂ ⁻¹' F.dom = (F.evalVec ∘ Subtype.val) ⁻¹' ({0}ᶜ : Set (Fin (N + 1) → ℂ)) := by
    ext ⟨v, hv⟩
    simp [mk'_eq_mk]
  rw [hpre]
  exact isOpen_compl_singleton.preimage (F.continuous_evalVec.comp continuous_subtype_val)

private lemma infinite_metricBall_complex (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    (Metric.ball z ε).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun k : ℕ ↦ z + (((ε / ((k : ℝ) + 2)) : ℝ) : ℂ)) ?_ fun k ↦ ?_
  · intro k₁ k₂ h
    have h1 : (ε / ((k₁ : ℝ) + 2) : ℝ) = ε / ((k₂ : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel h)
    have hk₁ : (0 : ℝ) < (k₁ : ℝ) + 2 := by positivity
    have hk₂ : (0 : ℝ) < (k₂ : ℝ) + 2 := by positivity
    have h2 : (k₁ : ℝ) + 2 = (k₂ : ℝ) + 2 := by
      have := (div_eq_div_iff hk₁.ne' hk₂.ne').mp h1
      nlinarith
    exact_mod_cast (show (k₁ : ℝ) = (k₂ : ℝ) by linarith)
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact div_lt_self hε hk

/-- The affine nonvanishing locus `{v : Fin (n + 1) → ℂ | F.evalVec v ≠ 0}` is dense in
`Fin (n + 1) → ℂ`. -/
theorem dense_setOf_evalVec_ne_zero : Dense {v : Fin (n + 1) → ℂ | F.evalVec v ≠ 0} := by
  obtain ⟨i₀, hi₀⟩ := F.ne_zero
  rw [Metric.dense_iff]
  intro v₀ ε hε
  have hpi : Metric.ball v₀ ε = Set.pi Set.univ (fun k : Fin (n + 1) ↦ Metric.ball (v₀ k) ε) := by
    ext v; simp [Metric.mem_ball, dist_pi_lt_iff hε]
  by_contra hnone
  apply hi₀
  refine MvPolynomial.funext_set (s := fun k : Fin (n + 1) ↦ Metric.ball (v₀ k) ε)
    (fun k ↦ infinite_metricBall_complex (v₀ k) hε) fun v hv ↦ ?_
  rw [map_zero]
  by_contra hne
  exact hnone ⟨v, hpi.symm ▸ hv, fun h0 ↦ hne (congrFun h0 i₀)⟩

/-- The domain of definition `F.dom` is dense in `ℙ ℂ (Fin (n + 1) → ℂ)`. -/
theorem dense_dom : Dense F.dom := by
  rw [dense_iff_inter_open]
  intro W hW ⟨p₀, hp₀W⟩
  let W_lift : Set (Fin (n + 1) → ℂ) := {v | ∃ hv : v ≠ 0, Projectivization.mk ℂ v hv ∈ W}
  have hW_lift_open : IsOpen W_lift := by
    have h1 : IsOpen (Subtype.val ''
        ((mk' ℂ : {v : Fin (n + 1) → ℂ // v ≠ 0} → _) ⁻¹' W)) :=
      isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isOpenMap _
        (hW.preimage (continuous_mk' (K := ℂ)))
    convert h1 using 1; ext v; simp [W_lift, mk'_eq_mk]
  have hW_lift_ne : W_lift.Nonempty := ⟨p₀.rep, p₀.rep_ne_zero, p₀.mk_rep.symm ▸ hp₀W⟩
  obtain ⟨v, ⟨hv, hvW⟩, hvF⟩ := F.dense_setOf_evalVec_ne_zero.inter_open_nonempty
    W_lift hW_lift_open hW_lift_ne
  exact ⟨Projectivization.mk ℂ v hv, hvW, (F.mk_mem_dom_iff hv).mpr hvF⟩

/-- The domain of definition `F.dom` is nonempty. -/
theorem nonempty_dom : F.dom.Nonempty := by
  have : Nonempty (ℙ ℂ (Fin (n + 1) → ℂ)) :=
    ⟨Projectivization.mk ℂ (Pi.single 0 1) (fun h0 ↦ by simpa using congrFun h0 0)⟩
  exact F.dense_dom.nonempty

private lemma exists_line_poly (p : MvPolynomial (Fin (n + 1)) ℂ) (u v : Fin (n + 1) → ℂ) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = MvPolynomial.eval ((1 - t) • u + t • v) p := by
  let q : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C
      (fun k ↦ Polynomial.C (u k) + Polynomial.X * Polynomial.C (v k - u k)) p
  refine ⟨q, fun t ↦ ?_⟩
  have hring : Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C
      (fun k ↦ Polynomial.C (u k) + Polynomial.X * Polynomial.C (v k - u k)) p) =
      MvPolynomial.eval₂ (RingHom.id ℂ) ((1 - t) • u + t • v) p := by
    rw [MvPolynomial.hom_eval₂]
    congr 1
    · ext c; simp
    · funext k; simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]; ring
  simpa only [q, Polynomial.coe_evalRingHom, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    using hring

/-- The domain of definition `F.dom` is preconnected (the complement of a proper algebraic
hypersurface in complex projective space is connected). -/
theorem isPreconnected_dom : IsPreconnected F.dom := by
  obtain ⟨p₁, hp₁⟩ := F.nonempty_dom
  have hsub : F.dom ⊆ connectedComponentIn F.dom p₁ := by
    intro p₂ hp₂
    by_cases h12 : p₁ = p₂
    · exact h12 ▸ mem_connectedComponentIn hp₁
    · set u : Fin (n + 1) → ℂ := p₁.rep
      set v : Fin (n + 1) → ℂ := p₂.rep
      let γ : ℂ → Fin (n + 1) → ℂ := fun t ↦ (1 - t) • u + t • v
      have hγ_ne : ∀ t : ℂ, γ t ≠ 0 := by
        intro t ht
        by_cases ht1 : 1 - t = 0
        · have ht_eq : t = 1 := sub_eq_zero.mp ht1 |>.symm
          exact p₂.rep_ne_zero (by simpa [γ, ht_eq, v] using ht)
        · have ht0 : t ≠ 0 := fun h0 ↦ p₁.rep_ne_zero (by simpa [γ, h0, u] using ht)
          have hscale : (-(t / (1 - t))) • v = u := by
            have h1 : (1 - t) • u = -(t • v) := eq_neg_of_add_eq_zero_left ht
            have h2 := congrArg ((1 - t)⁻¹ • ·) h1
            rw [inv_smul_smul₀ ht1, smul_neg, smul_smul] at h2
            simpa [div_eq_inv_mul, neg_smul] using h2.symm
          have hunit : (-(t / (1 - t))) ≠ 0 := neg_ne_zero.mpr (div_ne_zero ht0 ht1)
          have hmk : Projectivization.mk ℂ u p₁.rep_ne_zero =
              Projectivization.mk ℂ v p₂.rep_ne_zero :=
            (mk_eq_mk_iff ℂ u v p₁.rep_ne_zero p₂.rep_ne_zero).mpr
              ⟨Units.mk0 _ hunit, by simpa [Units.smul_def] using hscale⟩
          exact h12 (by simpa [u, v] using hmk)
      obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hp₁
      obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hp₂
      obtain ⟨q₁, hq₁⟩ := exists_line_poly (F.polys i₁) u v
      obtain ⟨q₂, hq₂⟩ := exists_line_poly (F.polys i₂) u v
      have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ hi₁ <| by
        have h := hq₁ 0; simp [h0, u] at h; exact h.symm
      let S : Set ℂ := {t : ℂ | q₁.eval t = 0 ∧ q₂.eval t = 0}
      have hS_cnt : S.Countable :=
        ((Polynomial.finite_setOfPred_isRoot hq₁_ne).subset fun _ (ht : _ ∈ S) ↦ ht.1).countable
      have hSc_conn : IsConnected Sᶜ :=
        hS_cnt.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
      let ψ : ℂ → ℙ ℂ (Fin (n + 1) → ℂ) := fun t ↦ Projectivization.mk ℂ (γ t) (hγ_ne t)
      have hψ_cont : Continuous ψ := continuous_mk
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)) hγ_ne
      have h0_mem : (0 : ℂ) ∈ Sᶜ := fun h0 ↦ hi₁ <| by
        have h := hq₁ 0; simp [h0.1, u] at h; exact h.symm
      have h1_mem : (1 : ℂ) ∈ Sᶜ := fun h1 ↦ hi₂ <| by
        have h := hq₂ 1; simp [h1.2, v] at h; exact h.symm
      have hψ0 : ψ 0 = p₁ := by
        have hγ0 : γ 0 = u := by simp [γ]
        simpa [ψ, u] using
          (show Projectivization.mk ℂ (γ 0) (hγ_ne 0) =
            Projectivization.mk ℂ u p₁.rep_ne_zero by congr 1)
      have hψ1 : ψ 1 = p₂ := by
        have hγ1 : γ 1 = v := by simp [γ]
        simpa [ψ, v] using
          (show Projectivization.mk ℂ (γ 1) (hγ_ne 1) =
            Projectivization.mk ℂ v p₂.rep_ne_zero by congr 1)
      have hψ_sub : ψ '' Sᶜ ⊆ F.dom := by
        rintro _ ⟨t, ht, rfl⟩
        rw [F.mk_mem_dom_iff (hγ_ne t)]
        intro hzero
        exact ht ⟨(hq₁ t).trans (congrFun hzero i₁), (hq₂ t).trans (congrFun hzero i₂)⟩
      exact (hSc_conn.isPreconnected.image ψ hψ_cont.continuousOn).subset_connectedComponentIn
        ⟨0, h0_mem, hψ0⟩ hψ_sub ⟨1, h1_mem, hψ1⟩
  have hcomp_eq : connectedComponentIn F.dom p₁ = F.dom :=
    Set.Subset.antisymm (connectedComponentIn_subset F.dom p₁) hsub
  rw [← hcomp_eq]
  exact isPreconnected_connectedComponentIn

/-- The projective map `ℙ ℂ (Fin (n + 1) → ℂ) → ℙ ℂ (Fin (N + 1) → ℂ)` induced by `F` on `F.dom`
(taking a fixed fallback value outside `F.dom`). -/
noncomputable def toFun (p : ℙ ℂ (Fin (n + 1) → ℂ)) : ℙ ℂ (Fin (N + 1) → ℂ) :=
  if h : F.evalVec p.rep ≠ 0 then Projectivization.mk ℂ (F.evalVec p.rep) h
  else Projectivization.mk ℂ (Pi.single 0 1) (fun h0 ↦ by simpa using congrFun h0 0)

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.toFun`. -/
theorem toFun_def (p : ℙ ℂ (Fin (n + 1) → ℂ)) :
    F.toFun p =
      if h : F.evalVec p.rep ≠ 0 then Projectivization.mk ℂ (F.evalVec p.rep) h
      else Projectivization.mk ℂ (Pi.single 0 1) (fun h0 ↦ by simpa using congrFun h0 0) := rfl

/-- Evaluation of `F.toFun` on a homogeneous representative `Projectivization.mk ℂ v hv` in
`F.dom`. -/
@[simp, grind =] theorem toFun_mk {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) (hFv : F.evalVec v ≠ 0) :
    F.toFun (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (F.evalVec v) hFv := by
  have hrep : F.evalVec (Projectivization.mk ℂ v hv).rep ≠ 0 := (F.mk_mem_dom_iff hv).mpr hFv
  rw [toFun_def, dite_eq_left hrep]
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ v hv
  refine (mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨c ^ F.deg, ?_⟩
  rw [← hc, Units.smul_def, Units.smul_def, Units.val_pow_eq_pow_val, F.evalVec_smul]

/-- The rational map `F.toFun` is complex-analytic (`ContMDiffOn ... ω`) on `F.dom`. -/
theorem contMDiffOn_toFun :
    ContMDiffOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) ω F.toFun F.dom :=
  contMDiffOn_of_contDiffOn F.isOpen_dom F.contDiff_evalVec.contDiffOn
    (fun _ hv hvs ↦ (F.mk_mem_dom_iff hv).mp hvs)
    (fun _ hv hvs ↦ F.toFun_mk hv ((F.mk_mem_dom_iff hv).mp hvs))

/-- The rational map `F.toFun` is holomorphic (`MDifferentiableOn`) on `F.dom`. -/
theorem mdifferentiableOn_toFun :
    MDifferentiableOn 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin N → ℂ) F.toFun F.dom :=
  F.contMDiffOn_toFun.mdifferentiableOn (by simp)

/-- The rational map `F.toFun` is continuous on `F.dom`. -/
theorem continuousOn_toFun : ContinuousOn F.toFun F.dom :=
  F.mdifferentiableOn_toFun.continuousOn

/-- Linear dimension of the linear span of `F.toFun '' F.dom` in `ℂ^{N+1}`. -/
noncomputable def spanFinrank : ℕ :=
  Projectivization.spanFinrank (F.toFun '' F.dom)

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.spanFinrank`. -/
theorem spanFinrank_def : F.spanFinrank = Projectivization.spanFinrank (F.toFun '' F.dom) := rfl

/-- Projective dimension of the projective linear span of `F.toFun '' F.dom` in `ℙ^N(ℂ)`. -/
noncomputable def spanProjDim : ℕ :=
  Projectivization.spanProjDim (F.toFun '' F.dom)

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.spanProjDim`. -/
theorem spanProjDim_def : F.spanProjDim = Projectivization.spanProjDim (F.toFun '' F.dom) := rfl

/-- The image `F.toFun '' F.dom` lies in a projective hyperplane of `ℙ^N(ℂ)` if and only if the
defining polynomials `F.polys` are linearly dependent over `ℂ`. -/
theorem image_subset_hyperplane_iff :
    (∃ H : Projectivization.Subspace ℂ (Fin (N + 1) → ℂ),
        Module.finrank ℂ H.submodule = N ∧ F.toFun '' F.dom ⊆ (H : Set _)) ↔
      ¬ LinearIndependent ℂ F.polys := by
  constructor
  · rintro ⟨H, hHdim, hHsub⟩ hli
    have hsum := Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator H
    rw [Module.finrank_fin_fun] at hsum
    have hpos : 0 < Module.finrank ℂ H.dualAnnihilator.submodule := by omega
    obtain ⟨φ, hφH, hφ0⟩ := _root_.Submodule.exists_mem_ne_zero_of_ne_bot
      (show H.dualAnnihilator.submodule ≠ ⊥ from fun hb ↦ by rw [hb, finrank_bot] at hpos; omega)
    let c : Fin (N + 1) → ℂ := fun i ↦ φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hφ0
      refine LinearMap.ext fun w ↦ ?_
      have hw_sum : w = ∑ i : Fin (N + 1), w i • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hw_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_eq_mul, show φ (Pi.single i 1) = 0 from congrFun hc0 i, mul_zero]
    let P : MvPolynomial (Fin (n + 1)) ℂ := ∑ i : Fin (N + 1), c i • F.polys i
    have hP_eval : ∀ v : Fin (n + 1) → ℂ, MvPolynomial.eval v P = φ (F.evalVec v) := fun v ↦ by
      have hw : F.evalVec v = ∑ i : Fin (N + 1), F.evalVec v i • Pi.single i (1 : ℂ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum]
      simp only [P, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C,
        map_smul, smul_eq_mul, evalVec_apply, mul_comm]
    have hP_zero_on : ∀ v : Fin (n + 1) → ℂ, v ≠ 0 → F.evalVec v ≠ 0 →
        MvPolynomial.eval v P = 0 := by
      intro v hv hFv
      rw [hP_eval v]
      have hmem : F.toFun (Projectivization.mk ℂ v hv) ∈ H :=
        hHsub ⟨Projectivization.mk ℂ v hv, (F.mk_mem_dom_iff hv).mpr hFv, rfl⟩
      rw [F.toFun_mk hv hFv] at hmem
      have hsubm : F.evalVec v ∈ H.submodule :=
        (Projectivization.Subspace.mem_submodule_iff H hFv).mpr hmem
      rw [Projectivization.Subspace.submodule_dualAnnihilator] at hφH
      exact (_root_.Submodule.mem_dualAnnihilator φ).mp hφH (F.evalVec v) hsubm
    have hdense_both : Dense {v : Fin (n + 1) → ℂ | v ≠ 0 ∧ F.evalVec v ≠ 0} := by
      have hne_dense : Dense ({0}ᶜ : Set (Fin (n + 1) → ℂ)) := by
        rw [Metric.dense_iff]; intro v₀ ε hε
        by_cases hv0 : v₀ = 0
        · refine ⟨((ε / 2 : ℝ) : ℂ) • Pi.single 0 1, ?_, fun h0 ↦ ?_⟩
          · rw [Metric.mem_ball, hv0, dist_zero_right, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg (by positivity)]
            have hnorm1 : ‖(Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ)‖ = 1 := by
              rw [Pi.norm_def]
              have hle : Finset.univ.sup (fun i : Fin (n + 1) ↦ ‖(Pi.single 0 (1 : ℂ) :
                  Fin (n + 1) → ℂ) i‖₊) = 1 := by
                refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
                · by_cases hi : i = 0 <;> simp [hi]
                · exact le_trans (by simp) (Finset.le_sup (Finset.mem_univ (0 : Fin (n + 1))))
              exact_mod_cast hle
            rw [hnorm1, mul_one]; linarith
          · have := congrFun h0 0
            simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply,
              Complex.ofReal_eq_zero] at this
            linarith
        · exact ⟨v₀, Metric.mem_ball_self hε, hv0⟩
      have hopen_F : IsOpen {v : Fin (n + 1) → ℂ | F.evalVec v ≠ 0} :=
        isOpen_compl_singleton.preimage F.continuous_evalVec
      exact hne_dense.inter_of_isOpen_right F.dense_setOf_evalVec_ne_zero hopen_F
    have hP_eval_all : ∀ v : Fin (n + 1) → ℂ, MvPolynomial.eval v P = 0 := by
      have hcont : Continuous (fun v : Fin (n + 1) → ℂ ↦ MvPolynomial.eval v P) :=
        (contDiff_mvPolynomial_eval P).continuous
      have hclosed : IsClosed {v : Fin (n + 1) → ℂ | MvPolynomial.eval v P = 0} :=
        isClosed_singleton.preimage hcont
      have hsub_cl : {v : Fin (n + 1) → ℂ | v ≠ 0 ∧ F.evalVec v ≠ 0} ⊆
          {v : Fin (n + 1) → ℂ | MvPolynomial.eval v P = 0} :=
        fun v ⟨hv, hFv⟩ ↦ hP_zero_on v hv hFv
      have huniv : {v : Fin (n + 1) → ℂ | MvPolynomial.eval v P = 0} = Set.univ :=
        Set.eq_univ_of_subset (closure_minimal hsub_cl hclosed) hdense_both.closure_eq
      intro v; exact Set.eq_univ_iff_forall.mp huniv v
    have hP0 : P = 0 := MvPolynomial.funext fun v ↦ by rw [hP_eval_all v, map_zero]
    exact hc_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hP0 i)
  · intro hnotli
    rw [Fintype.linearIndependent_iff] at hnotli
    push Not at hnotli
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := hnotli
    have hc_ne : c ≠ 0 := fun h0 ↦ hi₀ (congrFun h0 i₀)
    refine ⟨hyperplane c, finrank_submodule_hyperplane hc_ne, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    have hp' : F.evalVec p.rep ≠ 0 := hp
    rw [F.toFun_def, dite_eq_left hp', SetLike.mem_coe, mem_hyperplane_iff]
    have heval := congrArg (MvPolynomial.eval p.rep) hc_sum
    simpa [map_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C,
      evalVec_apply] using heval

/-- When `F.polys` are linearly independent over `ℂ`, `F.spanFinrank = N + 1`. -/
theorem spanFinrank_eq_of_linearIndependent (hli : LinearIndependent ℂ F.polys) :
    F.spanFinrank = N + 1 := by
  have hle : F.spanFinrank ≤ N + 1 := by
    rw [RationalMap.spanFinrank_def]
    simpa [Module.finrank_fin_fun] using spanFinrank_le_finrank (F.toFun '' F.dom)
  have hge : N + 1 ≤ F.spanFinrank :=
    spanFinrank_gt_of_not_subset_hyperplane fun h ↦ F.image_subset_hyperplane_iff.mp h hli
  omega

/-- When `F.polys` are linearly independent over `ℂ`, `F.spanProjDim = N`. -/
theorem spanProjDim_eq_of_linearIndependent (hli : LinearIndependent ℂ F.polys) :
    F.spanProjDim = N := by
  have hfin := F.spanFinrank_eq_of_linearIndependent hli
  rw [RationalMap.spanProjDim_def, Projectivization.spanProjDim_def, projDim_def,
    ← Projectivization.spanFinrank_def, ← F.spanFinrank_def, hfin]
  omega

end BasicAPI

/-! ### 2. Orthogonal rational maps (Definition 2.2) -/

section Orthogonality

/-- Canonical complex Hermitian form of signature `(r, s, t)` on `Fin (n + 1) → ℂ`, transported
from `LinearMap.indefiniteHermitianForm r s t` along `h : r + s + t = n + 1`. -/
def canonicalHermitianForm {n : ℕ} (r s t : ℕ) (h : r + s + t = n + 1) :
    (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ :=
  ((LinearMap.indefiniteHermitianForm r s t).comp
      (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h)).toLinearMap).compl₂
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h)).toLinearMap

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm`. -/
theorem canonicalHermitianForm_def {n : ℕ} (r s t : ℕ) (h : r + s + t = n + 1) :
    canonicalHermitianForm r s t h =
      ((LinearMap.indefiniteHermitianForm r s t).comp
          (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h)).toLinearMap).compl₂
        (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h)).toLinearMap := rfl

/-- Explicit coordinate formula for `Papers.arxiv_2112_11655.RationalMap.canonicalHermitianForm`. -/
@[simp, grind =] theorem canonicalHermitianForm_apply {n : ℕ} (r s t : ℕ) (h : r + s + t = n + 1)
    (z w : Fin (n + 1) → ℂ) :
    canonicalHermitianForm r s t h z w =
      ∑ i : Fin (n + 1),
        (if i.val < r then (1 : ℂ) else if i.val < r + s then -1 else 0) * star (z i) * w i := by
  rw [canonicalHermitianForm_def]
  change LinearMap.indefiniteHermitianForm r s t (z ∘ finCongr h) (w ∘ finCongr h) = _
  rw [LinearMap.indefiniteHermitianForm_apply]
  refine Fintype.sum_equiv (finCongr h) _ _ fun i ↦ ?_
  simp

/-- `canonicalHermitianForm r s t h` has Hermitian signature `(r, s, t)`. -/
theorem hasHermitianSignature_canonicalHermitianForm {n : ℕ} (r s t : ℕ) (h : r + s + t = n + 1) :
    (canonicalHermitianForm r s t h).HasHermitianSignature r s t :=
  (LinearMap.hasHermitianSignature_compl₁₂_equiv_iff
    (LinearEquiv.funCongrLeft ℂ ℂ (finCongr h)) r s t).mpr
    (LinearMap.hasHermitianSignature_indefiniteHermitianForm r s t)

/-- A rational map `F : RationalMap n N` is **orthogonal** with respect to complex sesquilinear
forms `(B₁, B₂)` if `F.toFun z` and `F.toFun w` are `B₂`-orthogonal whenever `z, w ∈ F.dom` are
`B₁`-orthogonal. -/
def IsOrthogonal {n N : ℕ}
    (B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ)
    (F : RationalMap n N) : Prop :=
  ∀ z ∈ F.dom, ∀ w ∈ F.dom, IsHermitianOrtho B₁ z w → IsHermitianOrtho B₂ (F.toFun z) (F.toFun w)

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`. -/
theorem isOrthogonal_def {n N : ℕ}
    (B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ)
    (F : RationalMap n N) :
    F.IsOrthogonal B₁ B₂ =
      ∀ z ∈ F.dom, ∀ w ∈ F.dom,
        IsHermitianOrtho B₁ z w → IsHermitianOrtho B₂ (F.toFun z) (F.toFun w) := rfl

/-- Characterization of `Papers.arxiv_2112_11655.RationalMap.IsOrthogonal`. -/
@[simp, grind =] theorem isOrthogonal_iff {n N : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    {F : RationalMap n N} :
    F.IsOrthogonal B₁ B₂ ↔
      ∀ z ∈ F.dom, ∀ w ∈ F.dom,
        IsHermitianOrtho B₁ z w → IsHermitianOrtho B₂ (F.toFun z) (F.toFun w) := Iff.rfl

/-- Vector-level criterion for `F.IsOrthogonal B₁ B₂`: if `B₁ u v = 0` implies
`B₂ (F.evalVec u) (F.evalVec v) = 0` for all `u, v : Fin (n + 1) → ℂ`, then `F` is orthogonal
with respect to `(B₁, B₂)`. -/
theorem isOrthogonal_of_evalVec {n N : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    {F : RationalMap n N}
    (h : ∀ u v : Fin (n + 1) → ℂ, B₁ u v = 0 → B₂ (F.evalVec u) (F.evalVec v) = 0) :
    F.IsOrthogonal B₁ B₂ := by
  intro z hz w hw hzw
  induction z using Projectivization.ind with | h u hu =>
  induction w using Projectivization.ind with | h v hv =>
  have hFu : F.evalVec u ≠ 0 := (F.mk_mem_dom_iff hu).mp hz
  have hFv : F.evalVec v ≠ 0 := (F.mk_mem_dom_iff hv).mp hw
  rw [F.toFun_mk hu hFu, F.toFun_mk hv hFv, isHermitianOrtho_mk_iff]
  exact h u v ((isHermitianOrtho_mk_iff B₁ hu hv).mp hzw)

/-- An orthogonal rational map sends `B₁`-orthogonal projective subspaces to `B₂`-orthogonal
projective linear spans. -/
theorem span_image_le_hermitianOrthogonal {n N : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    {F : RationalMap n N} (hF : F.IsOrthogonal B₁ B₂)
    {M₁ M₂ : Projectivization.Subspace ℂ (Fin (n + 1) → ℂ)}
    (horth : M₁ ≤ hermitianOrthogonal B₁ M₂) :
    Projectivization.Subspace.span (F.toFun '' ((M₁ : Set _) ∩ F.dom)) ≤
      hermitianOrthogonal B₂
        (Projectivization.Subspace.span (F.toFun '' ((M₂ : Set _) ∩ F.dom))) := by
  rw [Projectivization.Subspace.span_le_subspace_iff]
  rintro _ ⟨q, ⟨hqM₁, hqdom⟩, rfl⟩
  rw [SetLike.mem_coe, mem_hermitianOrthogonal_iff]
  intro y hy
  induction y using Projectivization.ind with | h u hu =>
  rw [isHermitianOrtho_def]
  have hu_mem : u ∈ _root_.Submodule.span ℂ
      (Projectivization.rep '' (F.toFun '' ((M₂ : Set _) ∩ F.dom))) := by
    simpa [Projectivization.Subspace.submodule_span_eq_span_rep] using
      (Projectivization.Subspace.mem_submodule_iff _ hu).mpr hy
  have hrep_orth :
      ∀ w ∈ _root_.Submodule.span ℂ
        (Projectivization.rep '' (F.toFun '' ((M₂ : Set _) ∩ F.dom))),
        B₂ w (F.toFun q).rep = 0 := by
    intro w hw
    refine _root_.Submodule.span_induction ?_ (by simp)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by simp [map_add, hx₁, hx₂])
      (fun c x _ hx ↦ by simp [map_smulₛₗ, hx]) hw
    rintro _ ⟨_, ⟨p, ⟨hpM₂, hpdom⟩, rfl⟩, rfl⟩
    exact hF p hpdom q hqdom ((mem_hermitianOrthogonal_iff B₁).mp (horth hqM₁) p hpM₂)
  obtain ⟨c, hc⟩ := exists_smul_eq_mk_rep ℂ u hu
  rw [← hc, Units.smul_def, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
    hrep_orth u hu_mem, mul_zero]

end Orthogonality

/-! ### 3. Generic subspace span dimension and Macaulay staircase descent -/

section GenericSpan

private noncomputable def mkGL {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (hA : A.det ≠ 0) :
    GL (Fin k) ℂ :=
  ⟨A, A⁻¹, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA),
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)⟩

private lemma continuous_matrix_inv_on {α : Type*} [TopologicalSpace α] {k : ℕ}
    {s : Set α} {f : α → Matrix (Fin k) (Fin k) ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ (f x)⁻¹) {x ∈ s | (f x).det ≠ 0} := by
  have hcongr : Set.EqOn (fun x ↦ (f x)⁻¹) (fun x ↦ ((f x).det)⁻¹ • (f x).adjugate)
      {x ∈ s | (f x).det ≠ 0} := fun x _ ↦ by
    dsimp only; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have hdet : ContinuousOn (fun x ↦ (f x).det) {x ∈ s | (f x).det ≠ 0} :=
    continuous_id.matrix_det.comp_continuousOn (hf.mono fun _ hx ↦ hx.1)
  have hadj : ContinuousOn (fun x ↦ (f x).adjugate) {x ∈ s | (f x).det ≠ 0} :=
    continuous_id.matrix_adjugate.comp_continuousOn (hf.mono fun _ hx ↦ hx.1)
  exact ((hdet.inv₀ fun _ hx ↦ hx.2).smul hadj).congr hcongr

private lemma isOpen_setOf_mkGL_mem {α : Type*} [TopologicalSpace α] {k : ℕ}
    {s : Set α} (hs : IsOpen s) {f : α → Matrix (Fin k) (Fin k) ℂ} (hf : ContinuousOn f s)
    {W : Set (GL (Fin k) ℂ)} (hW : IsOpen W) :
    IsOpen {x ∈ s | ∃ h : (f x).det ≠ 0, mkGL (f x) h ∈ W} := by
  let Ω : Set α := {x ∈ s | (f x).det ≠ 0}
  have hΩ_open : IsOpen Ω :=
    (continuous_id.matrix_det.comp_continuousOn hf).isOpen_inter_preimage hs isOpen_ne
  let φ : Ω → GL (Fin k) ℂ := fun x ↦ mkGL (f x.1) x.2.2
  have hφ_cont : Continuous φ := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact (hf.mono fun _ (hx : _ ∈ Ω) ↦ hx.1).comp_continuous continuous_subtype_val fun x ↦ x.2
    · exact (continuous_matrix_inv_on hf).comp_continuous continuous_subtype_val fun x ↦ x.2
  have h1 : IsOpen (Subtype.val '' (φ ⁻¹' W)) :=
    hΩ_open.isOpenEmbedding_subtypeVal.isOpenMap _ (hW.preimage hφ_cont)
  convert h1 using 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, Set.mem_ofPred_eq, Ω, φ]
  exact ⟨fun ⟨hx, hdet, hmem⟩ ↦ ⟨x, ⟨hx, hdet⟩, hmem, rfl⟩,
    fun ⟨_, ⟨hx, hdet⟩, hmem, heq⟩ ↦ heq ▸ ⟨hx, hdet, hmem⟩⟩

variable {n N : ℕ} (F : RationalMap n N)

/-- The **generic `m`-plane span projective dimension** of a rational map `F : RationalMap n N`:
the largest projective dimension `d` achieved by `F.toFun '' ((glSubspace n m g : Set _) ∩ F.dom)`
on a dense locus of `GL`-frames meeting `F.dom`. -/
noncomputable def genericSpanProjDim (m : ℕ) : ℕ :=
  sSup {d : ℕ | Dense {g : {g : GL (Fin (n + 1)) ℂ |
      ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
    d ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))}}

/-- Definitional unfolding of `Papers.arxiv_2112_11655.RationalMap.genericSpanProjDim`. -/
theorem genericSpanProjDim_def (m : ℕ) :
    F.genericSpanProjDim m =
      sSup {d : ℕ | Dense {g : {g : GL (Fin (n + 1)) ℂ |
          ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
        d ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))}} :=
  rfl

/-- The locus of frames `g : GL (Fin (n + 1)) ℂ` whose `m`-plane meets `F.dom` is open in
`GL (Fin (n + 1)) ℂ`. -/
theorem isOpen_glSubspace_inter_dom_nonempty (m : ℕ) :
    IsOpen {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} :=
  isOpen_glSubspace_inter_nonempty F.isOpen_dom

/-- The locus of frames `g : GL (Fin (n + 1)) ℂ` whose `m`-plane meets `F.dom` is dense in
`GL (Fin (n + 1)) ℂ`. -/
theorem dense_glSubspace_inter_dom_nonempty (m : ℕ) :
    Dense {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} := by
  rw [dense_iff_inter_open]
  intro W hW ⟨g₀, hg₀W⟩
  let M : (Fin (n + 1) → ℂ) → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    fun v ↦ Matrix.of fun i j ↦ if j = 0 then v i else g₀.1 i j
  have hM_cont : Continuous M := continuous_matrix fun i j ↦ by
    by_cases hj : j = 0
    · simpa [M, hj] using continuous_apply i
    · simpa [M, hj] using continuous_const
  let v₀ : Fin (n + 1) → ℂ := fun i ↦ g₀.1 i 0
  have hMv₀ : M v₀ = g₀.1 := by
    ext i j; simp only [M, Matrix.of_apply, v₀]; split_ifs with hj <;> [rw [hj]; rfl]
  have hdet₀ : (M v₀).det ≠ 0 := by
    rw [hMv₀]; exact (Matrix.isUnit_iff_isUnit_det _).mp g₀.isUnit |>.ne_zero
  let Uv : Set (Fin (n + 1) → ℂ) :=
    {v ∈ Set.univ | ∃ h : (M v).det ≠ 0, mkGL (M v) h ∈ W}
  have hUv_open : IsOpen Uv := isOpen_setOf_mkGL_mem isOpen_univ hM_cont.continuousOn hW
  have hv₀_mem : v₀ ∈ Uv := ⟨trivial, hdet₀, by
    have : mkGL (M v₀) hdet₀ = g₀ := Units.ext (by simpa [mkGL] using hMv₀)
    rwa [this]⟩
  obtain ⟨v, ⟨_, hdet, hgW⟩, hvF⟩ :=
    F.dense_setOf_evalVec_ne_zero.inter_open_nonempty Uv hUv_open ⟨v₀, hv₀_mem⟩
  let g : GL (Fin (n + 1)) ℂ := mkGL (M v) hdet
  have hcol0 : g.1.mulVec (Pi.single 0 1) = v := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, g, mkGL, M, Matrix.of_apply]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 : g.1.mulVec (Pi.single 0 1) = g.1.mulVec 0 := by rw [hcol0, hv0, Matrix.mulVec_zero]
    have := Matrix.mulVec_injective_of_isUnit g.isUnit h0
    simpa using congrFun this 0
  have hp_mem : Projectivization.mk ℂ v hv_ne ∈ glSubspace n m g := by
    have hge : g.1.mulVec (Pi.single 0 (1 : ℂ)) ≠ 0 := hcol0.symm ▸ hv_ne
    rw [show Projectivization.mk ℂ v hv_ne =
        Projectivization.mk ℂ (g.1.mulVec (Pi.single 0 (1 : ℂ))) hge by
          congr 1; exact hcol0.symm,
      mk_mulVec_mem_glSubspace_iff g hge]
    intro j hj
    have hj0 : j ≠ 0 := fun h0 ↦ by rw [h0] at hj; simp at hj
    simp [hj0]
  exact ⟨g, hgW, Projectivization.mk ℂ v hv_ne, hp_mem, (F.mk_mem_dom_iff hv_ne).mpr hvF⟩

private lemma bddAbove_genericSpanProjDim_set (m : ℕ) :
    BddAbove {d : ℕ | Dense {g : {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
      d ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))}} := by
  refine ⟨N, fun d hd ↦ ?_⟩
  have : Nonempty {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} :=
    let ⟨g, hg⟩ := (F.dense_glSubspace_inter_dom_nonempty m).nonempty; ⟨⟨g, hg⟩⟩
  obtain ⟨g, hg⟩ := hd.nonempty
  have hle := spanFinrank_le_finrank (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))
  rw [Module.finrank_fin_fun] at hle
  have hg' : d ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom)) :=
    hg
  rw [Projectivization.spanProjDim_def, projDim_def, ← Projectivization.spanFinrank_def] at hg'
  omega

/-- The locus of frames `g : GL (Fin (n + 1)) ℂ` whose `m`-plane meets `F.dom` and achieves
`F.genericSpanProjDim m` is both open and dense in all of `GL (Fin (n + 1)) ℂ`. -/
theorem isOpen_and_dense_genericSpanProjDim (m : ℕ) :
    IsOpen {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty ∧
        F.genericSpanProjDim m ≤
          Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g : Set _) ∩ F.dom))} ∧
      Dense {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty ∧
        F.genericSpanProjDim m ≤
          Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g : Set _) ∩ F.dom))} := by
  have h0 : 0 ∈ {d : ℕ | Dense {g : {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
      d ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))}} := by
    change Dense _
    rw [show {g : {g : GL (Fin (n + 1)) ℂ | ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
        0 ≤ Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))} =
      Set.univ from Set.eq_univ_iff_forall.mpr fun _ ↦ Nat.zero_le _]
    exact dense_univ
  have hdense_sub : Dense {g : {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty} |
      F.genericSpanProjDim m ≤
        Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g.1 : Set _) ∩ F.dom))} :=
    Nat.sSup_mem ⟨0, h0⟩ (F.bddAbove_genericSpanProjDim_set m)
  refine ⟨?_, ?_⟩
  · rw [show {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty ∧
        F.genericSpanProjDim m ≤
          Projectivization.spanProjDim (F.toFun '' ((glSubspace n m g : Set _) ∩ F.dom))} =
      {g : GL (Fin (n + 1)) ℂ |
        ((glSubspace n m g : Set _) ∩ F.dom).Nonempty ∧
        F.genericSpanProjDim m + 1 ≤
          Projectivization.spanFinrank (F.toFun '' ((glSubspace n m g : Set _) ∩ F.dom))} by
      ext g; simp only [Set.mem_ofPred_eq, and_congr_right_iff]
      intro hg; exact le_spanProjDim_iff (hg.image F.toFun) _]
    exact isOpen_glSubspace_spanFinrank_ge F.isOpen_dom F.continuousOn_toFun
      (F.genericSpanProjDim m + 1)
  · rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨g₀, hg₀W, hg₀E⟩ :=
      (F.dense_glSubspace_inter_dom_nonempty m).inter_open_nonempty W hW hWne
    obtain ⟨⟨g, hgE⟩, hgW, hgD⟩ := hdense_sub.inter_open_nonempty
      (Subtype.val ⁻¹' W) (hW.preimage continuous_subtype_val) ⟨⟨g₀, hg₀E⟩, hg₀W⟩
    exact ⟨g, hgW, hgE, hgD⟩

/-- Descending Macaulay staircase lower bounds on `F.genericSpanProjDim m` when
`Nat.macaulayStaircase n a b ≤ F.spanProjDim` (`a + b + 1 ≤ n`). -/
theorem genericSpanProjDim_ge_macaulayStaircase {a b : ℕ} (hab : a + b + 1 ≤ n)
    (hspan : Nat.macaulayStaircase n a b ≤ F.spanProjDim) :
    (∀ m, a + b + 1 ≤ m → m ≤ n - 1 → Nat.macaulayStaircase m a b ≤ F.genericSpanProjDim m) ∧
      (∀ m, a + 1 ≤ m → m ≤ a + b →
        Nat.macaulayStaircase m a (m - a - 1) ≤ F.genericSpanProjDim m) := by
  have hdesc := glSubspace_spanProjDim_ge_isOpen_and_dense hab F.isOpen_dom F.isPreconnected_dom
    F.mdifferentiableOn_toFun hspan
  refine ⟨fun m h1 h2 ↦ ?_, fun m h1 h2 ↦ ?_⟩
  · have hdense := (hdesc m (Or.inl ⟨h1, h2⟩)).2
    dsimp only at hdense
    rw [ite_eq_left h1] at hdense
    exact le_csSup (F.bddAbove_genericSpanProjDim_set m) hdense
  · have hdense := (hdesc m (Or.inr ⟨h1, h2⟩)).2
    dsimp only at hdense
    rw [ite_eq_right (show ¬ a + b + 1 ≤ m by omega)] at hdense
    exact le_csSup (F.bddAbove_genericSpanProjDim_set m) hdense

end GenericSpan

end RationalMap

/-! ### 4. Orthogonal generic frames and Proposition 2.4 -/

section OrthogonalFrames

private lemma continuous_sesq_apply {n : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    {α : Type*} [TopologicalSpace α] {u v : α → Fin (n + 1) → ℂ}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ B (u x) (v x)) := by
  have hexp : (fun x ↦ B (u x) (v x)) = fun x ↦
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        star (u x i) * v x j * B (Pi.single i 1) (Pi.single j 1) := by
    ext x
    have hu' : u x = ∑ i : Fin (n + 1), u x i • Pi.single i (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hv' : v x = ∑ j : Fin (n + 1), v x j • Pi.single j (1 : ℂ) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hu', hv']
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, starRingEnd_apply]
    ring
  rw [hexp]
  refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
  exact ((continuous_star.comp ((continuous_apply i).comp hu)).mul
    ((continuous_apply j).comp hv)).mul continuous_const

private def glCol {n m : ℕ} (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) (j : Fin (m + 1)) :
    Fin (n + 1) → ℂ :=
  fun i ↦ g.1 i ⟨j.val, by omega⟩

private lemma continuous_glCol {n m : ℕ} (hm : m ≤ n) (j : Fin (m + 1)) :
    Continuous (fun g : GL (Fin (n + 1)) ℂ ↦ glCol hm g j) :=
  continuous_pi fun i ↦
    (continuous_apply (⟨j.val, by omega⟩ : Fin (n + 1))).comp
      (Matrix.GeneralLinearGroup.continuous_apply (fun g : GL (Fin (n + 1)) ℂ ↦ g) continuous_id i)

private def glGram {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j ↦ B (glCol hm g i) (glCol hm g j)

private lemma continuous_glGram {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ) (hm : m ≤ n) :
    Continuous (glGram B hm) :=
  continuous_matrix fun i j ↦
    continuous_sesq_apply B (continuous_glCol hm i) (continuous_glCol hm j)

private noncomputable def glOrthoProj {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  v - ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
    ((glGram B hm g)⁻¹ i j * B (glCol hm g j) v) • glCol hm g i

private lemma continuousOn_glOrthoProj {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm : m ≤ n) (v : Fin (n + 1) → ℂ) :
    ContinuousOn (fun g ↦ glOrthoProj B hm g v)
      {g : GL (Fin (n + 1)) ℂ | (glGram B hm g).det ≠ 0} := by
  let Ω : Set (GL (Fin (n + 1)) ℂ) := {g | (glGram B hm g).det ≠ 0}
  have hinv : ContinuousOn (fun g ↦ (glGram B hm g)⁻¹) Ω := by
    simpa [Ω] using RationalMap.continuous_matrix_inv_on (s := Set.univ)
      (continuous_glGram B hm).continuousOn
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun i _ ↦
    continuousOn_finsetSum _ fun j _ ↦ ?_)
  have hentry : ContinuousOn (fun g ↦ (glGram B hm g)⁻¹ i j) Ω :=
    ((continuous_apply j).comp (continuous_apply i (A := fun _ : Fin (m + 1) ↦ Fin (m + 1) → ℂ)))
      |>.comp_continuousOn hinv
  have hBv : ContinuousOn (fun g ↦ B (glCol hm g j) v) Ω :=
    (continuous_sesq_apply B (continuous_glCol hm j) continuous_const).continuousOn
  exact (hentry.mul hBv).smul (continuous_glCol hm i).continuousOn

private lemma glOrthoProj_ortho {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm : m ≤ n) {g : GL (Fin (n + 1)) ℂ} (hg : (glGram B hm g).det ≠ 0)
    (v : Fin (n + 1) → ℂ) (k : Fin (m + 1)) :
    B (glCol hm g k) (glOrthoProj B hm g v) = 0 := by
  simp only [glOrthoProj, map_sub, map_sum, map_smul, smul_eq_mul]
  have hsum : ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      ((glGram B hm g)⁻¹ i j * B (glCol hm g j) v) * B (glCol hm g k) (glCol hm g i) =
      B (glCol hm g k) v := by
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (m + 1),
        ∑ i : Fin (m + 1),
          ((glGram B hm g)⁻¹ i j * B (glCol hm g j) v) * B (glCol hm g k) (glCol hm g i) =
        (glGram B hm g * (glGram B hm g)⁻¹) k j * B (glCol hm g j) v := fun j ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [glGram, Matrix.of_apply]; ring
    simp_rw [hinner, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), Matrix.one_apply,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [hsum, sub_self]

private lemma glOrthoProj_eq_self {n m : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) {v : Fin (n + 1) → ℂ}
    (hv : ∀ j : Fin (m + 1), B (glCol hm g j) v = 0) :
    glOrthoProj B hm g v = v := by
  simp [glOrthoProj, hv]

private noncomputable def glProjMat {n m₁ : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm₁ : m₁ ≤ n) (m₂ : ℕ) (h : GL (Fin (n + 1)) ℂ) (g : GL (Fin (n + 1)) ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j ↦
    if j.val ≤ m₂ then glOrthoProj B hm₁ g (fun r ↦ h.1 r j) i else h.1 i j

private lemma continuousOn_glProjMat {n m₁ m₂ : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm₁ : m₁ ≤ n) (h : GL (Fin (n + 1)) ℂ) :
    ContinuousOn (glProjMat B hm₁ m₂ h)
      {g : GL (Fin (n + 1)) ℂ | (glGram B hm₁ g).det ≠ 0} := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  by_cases hj : j.val ≤ m₂
  · have hc : ContinuousOn (fun g ↦ glOrthoProj B hm₁ g (fun r ↦ h.1 r j) i)
        {g : GL (Fin (n + 1)) ℂ | (glGram B hm₁ g).det ≠ 0} :=
      (continuous_apply i).comp_continuousOn (continuousOn_glOrthoProj B hm₁ (fun r ↦ h.1 r j))
    simpa [glProjMat, hj] using hc
  · simpa [glProjMat, hj] using continuousOn_const

private lemma glProjMat_eq_self {n m₁ m₂ : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (h g : GL (Fin (n + 1)) ℂ)
    (horth : ∀ (k : Fin (m₁ + 1)) (l : Fin (m₂ + 1)), B (glCol hm₁ g k) (glCol hm₂ h l) = 0) :
    glProjMat B hm₁ m₂ h g = h.1 := by
  ext i j
  simp only [glProjMat, Matrix.of_apply]
  split_ifs with hj
  · have hfix := glOrthoProj_eq_self B hm₁ g (v := fun r ↦ h.1 r j) fun k ↦
      horth k ⟨j.val, Nat.lt_succ_of_le hj⟩
    exact congrFun hfix i
  · rfl

private lemma glSubspace_le_hermitianOrthogonal_of_col {n m₁ m₂ : ℕ}
    (B : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ)
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) (g₁ g₂ : GL (Fin (n + 1)) ℂ)
    (horth : ∀ (k : Fin (m₁ + 1)) (l : Fin (m₂ + 1)), B (glCol hm₁ g₁ k) (glCol hm₂ g₂ l) = 0) :
    glSubspace n m₂ g₂ ≤ hermitianOrthogonal B (glSubspace n m₁ g₁) := by
  rw [← Projectivization.Subspace.submodule.map_rel_iff, submodule_hermitianOrthogonal]
  have hcol_eq {m : ℕ} (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) (i : Fin (n + 1)) (hi : i.val ≤ m) :
      g.1.mulVec (Pi.single i 1) = glCol hm g ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, glCol]
  have hsub_span {m : ℕ} (hm : m ≤ n) (g : GL (Fin (n + 1)) ℂ) :
      (glSubspace n m g).submodule = _root_.Submodule.span ℂ (Set.range (glCol hm g)) := by
    rw [submodule_glSubspace, _root_.Submodule.map_span]
    congr 1; ext w; constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_le hi⟩, (hcol_eq hm g i hi).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨Pi.single ⟨j.val, by omega⟩ 1, ⟨⟨j.val, by omega⟩, by dsimp; omega, rfl⟩, ?_⟩
      simpa using hcol_eq hm g ⟨j.val, by omega⟩ (by dsimp; omega)
  rw [hsub_span hm₂ g₂, _root_.Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  rw [SetLike.mem_coe, _root_.Submodule.mem_orthogonalBilin, hsub_span hm₁ g₁]
  intro u hu
  refine _root_.Submodule.span_induction ?_ (by simp)
    (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
    (fun c x _ hx ↦ by simp [map_smulₛₗ, hx]) hu
  rintro _ ⟨k, rfl⟩
  exact horth k l

private lemma exists_initial_ortho_glFrames {n r s t m₁ m₂ : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hm : m₁ + m₂ + 2 ≤ r + s)
    (hm₁ : m₁ ≤ n) (hm₂ : m₂ ≤ n) :
    ∃ g₁_0 g₂_0 : GL (Fin (n + 1)) ℂ,
      (glGram B₁ hm₁ g₁_0).det ≠ 0 ∧ (glGram B₁ hm₂ g₂_0).det ≠ 0 ∧
      ∀ (k : Fin (m₁ + 1)) (l : Fin (m₂ + 1)), B₁ (glCol hm₁ g₁_0 k) (glCol hm₂ g₂_0 l) = 0 := by
  have hn : r + s + t = n + 1 := by
    have hfin := hB₁.finrank_eq; rw [Module.finrank_fin_fun] at hfin; omega
  have hm₁_lt : m₁ + 1 < n + 1 := by omega
  obtain ⟨e, he⟩ := hB₁
  let mkFrame (τ : Fin (r + s + t) ≃ Fin (n + 1)) : GL (Fin (n + 1)) ℂ :=
    let f := (LinearEquiv.funCongrLeft ℂ ℂ τ).trans e
    ⟨LinearMap.toMatrix' f.toLinearMap, LinearMap.toMatrix' f.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, f.symm_trans_self]
         exact LinearMap.toMatrix'_id,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, f.self_trans_symm]
         exact LinearMap.toMatrix'_id⟩
  have hcol (τ : Fin (r + s + t) ≃ Fin (n + 1)) {m : ℕ} (hm' : m ≤ n) (j : Fin (m + 1)) :
      glCol hm' (mkFrame τ) j =
        e (Pi.single (τ.symm (Fin.castLE (Nat.succ_le_succ hm') j)) 1) := by
    let j' : Fin (n + 1) := Fin.castLE (Nat.succ_le_succ hm') j
    have hmul : (mkFrame τ).1.mulVec (Pi.single j' 1) =
        ((LinearEquiv.funCongrLeft ℂ ℂ τ).trans e) (Pi.single j' 1) :=
      LinearMap.toMatrix'_mulVec _ _
    have hcol_eq : glCol hm' (mkFrame τ) j = (mkFrame τ).1.mulVec (Pi.single j' 1) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, glCol, j']
      rfl
    rw [hcol_eq, hmul]; change e (Pi.single j' (1 : ℂ) ∘ τ) = _
    congr 1; ext k; simp [Function.comp_apply, Pi.single_apply, Equiv.eq_symm_apply, j']
  have hgram {m : ℕ} (hm' : m ≤ n) (τ : Fin (r + s + t) ≃ Fin (n + 1))
      (hbd : ∀ j : Fin (m + 1), (τ.symm (Fin.castLE (Nat.succ_le_succ hm') j)).val < r + s) :
      (glGram B₁ hm' (mkFrame τ)).det ≠ 0 := by
    have hdiag : glGram B₁ hm' (mkFrame τ) = Matrix.diagonal fun j : Fin (m + 1) ↦
        if (τ.symm (Fin.castLE (Nat.succ_le_succ hm') j)).val < r then (1 : ℂ) else -1 := by
      ext i j
      simp only [glGram, Matrix.of_apply, Matrix.diagonal_apply, hcol, he,
        LinearMap.indefiniteHermitianForm_single_single]
      by_cases hij : i = j
      · subst hij; simp [hbd i]
      · have hne : τ.symm (Fin.castLE (Nat.succ_le_succ hm') i) ≠
            τ.symm (Fin.castLE (Nat.succ_le_succ hm') j) := fun h ↦
          hij (Fin.castLE_injective _ (τ.symm.injective h))
        simp [hij, hne]
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
      split_ifs; exacts [one_ne_zero, neg_ne_zero.mpr one_ne_zero]
  let τ₁ : Fin (r + s + t) ≃ Fin (n + 1) := finCongr hn
  have hτ₁_val (x : Fin (n + 1)) : (τ₁.symm x).val = x.val := Fin.val_cast hn.symm x
  let σ : Equiv.Perm (Fin (n + 1)) := Equiv.addRight ⟨m₁ + 1, hm₁_lt⟩
  let τ₂ : Fin (r + s + t) ≃ Fin (n + 1) := τ₁.trans σ.symm
  have hτ₂_val (l : Fin (m₂ + 1)) :
      (τ₂.symm (Fin.castLE (Nat.succ_le_succ hm₂) l)).val = l.val + m₁ + 1 := by
    let l' : Fin (n + 1) := Fin.castLE (Nat.succ_le_succ hm₂) l
    have h1 : (σ l').val = (l.val + (m₁ + 1)) % (n + 1) := Fin.val_add l' ⟨m₁ + 1, hm₁_lt⟩
    rw [show τ₂.symm l' = τ₁.symm (σ l') from rfl, hτ₁_val, h1,
      Nat.mod_eq_of_lt (by linarith [l.isLt])]
    linarith
  refine ⟨mkFrame τ₁, mkFrame τ₂,
    hgram hm₁ τ₁ (fun k ↦ by rw [hτ₁_val, Fin.val_castLE]; linarith [k.isLt]),
    hgram hm₂ τ₂ (fun l ↦ by rw [hτ₂_val l]; linarith [l.isLt]), fun k l ↦ ?_⟩
  rw [hcol τ₁ hm₁ k, hcol τ₂ hm₂ l, he, LinearMap.indefiniteHermitianForm_single_single]
  have hne : τ₁.symm (Fin.castLE (Nat.succ_le_succ hm₁) k) ≠
      τ₂.symm (Fin.castLE (Nat.succ_le_succ hm₂) l) := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hτ₁_val, Fin.val_castLE, hτ₂_val l] at hv; linarith [k.isLt]
  simp [hne]

/-- **Existence of orthogonal generic frames**: for any Hermitian form `B₁` of signature `(r, s, t)`
on `Fin (n + 1) → ℂ`, integers `m₁, m₂` with `m₁ + m₂ + 2 ≤ r + s`, an open dense set
`V₁ ⊆ GL (Fin (n + 1)) ℂ`, and a dense set `V₂ ⊆ GL (Fin (n + 1)) ℂ`, there exist `g₁ ∈ V₁` and
`g₂ ∈ V₂` such that `glSubspace n m₁ g₁ ≤ hermitianOrthogonal B₁ (glSubspace n m₂ g₂)`. -/
theorem exists_orthogonal_glSubspace_of_isOpen_dense {n r s t m₁ m₂ : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hm : m₁ + m₂ + 2 ≤ r + s)
    {V₁ V₂ : Set (GL (Fin (n + 1)) ℂ)} (hV₁o : IsOpen V₁) (hV₁d : Dense V₁)
    (hV₂d : Dense V₂) :
    ∃ g₁ ∈ V₁, ∃ g₂ ∈ V₂,
      glSubspace n m₁ g₁ ≤ hermitianOrthogonal B₁ (glSubspace n m₂ g₂) := by
  have hn : r + s + t = n + 1 := by
    have hfin := hB₁.finrank_eq; rw [Module.finrank_fin_fun] at hfin; omega
  have hm₁ : m₁ ≤ n := by omega
  have hm₂ : m₂ ≤ n := by omega
  have hB₁_refl : B₁.IsRefl := hB₁.isRefl
  obtain ⟨g₁_0, g₂_0, hg₁0_gram, hg₂0_gram, h0_orth⟩ :=
    exists_initial_ortho_glFrames hB₁ hm hm₁ hm₂
  let Ω₁ : Set (GL (Fin (n + 1)) ℂ) := {g | (glGram B₁ hm₁ g).det ≠ 0}
  let Ω₂ : Set (GL (Fin (n + 1)) ℂ) := {g | (glGram B₁ hm₂ g).det ≠ 0}
  have hΩ₁_open : IsOpen Ω₁ :=
    isOpen_ne.preimage (continuous_id.matrix_det.comp (continuous_glGram B₁ hm₁))
  have hΩ₂_open : IsOpen Ω₂ :=
    isOpen_ne.preimage (continuous_id.matrix_det.comp (continuous_glGram B₁ hm₂))
  let U₁ : Set (GL (Fin (n + 1)) ℂ) :=
    {g₁ ∈ Ω₁ | ∃ h : (glProjMat B₁ hm₁ m₂ g₂_0 g₁).det ≠ 0,
      RationalMap.mkGL (glProjMat B₁ hm₁ m₂ g₂_0 g₁) h ∈ Ω₂}
  have hU₁_open : IsOpen U₁ :=
    RationalMap.isOpen_setOf_mkGL_mem hΩ₁_open (continuousOn_glProjMat B₁ hm₁ g₂_0) hΩ₂_open
  have hg₁0_U₁ : g₁_0 ∈ U₁ := by
    refine ⟨hg₁0_gram, ?_⟩
    have hfix : glProjMat B₁ hm₁ m₂ g₂_0 g₁_0 = g₂_0.1 :=
      glProjMat_eq_self B₁ hm₁ hm₂ g₂_0 g₁_0 h0_orth
    have hdet : (glProjMat B₁ hm₁ m₂ g₂_0 g₁_0).det ≠ 0 := by
      rw [hfix]; exact (Matrix.isUnit_iff_isUnit_det _).mp g₂_0.isUnit |>.ne_zero
    refine ⟨hdet, ?_⟩
    have hmk : RationalMap.mkGL (glProjMat B₁ hm₁ m₂ g₂_0 g₁_0) hdet = g₂_0 :=
      Units.ext (by simpa [RationalMap.mkGL] using hfix)
    rwa [hmk]
  obtain ⟨g₁_1, ⟨hg₁1_Ω₁, hdet₁, hg₂1_Ω₂⟩, hg₁1_V₁⟩ :=
    hV₁d.inter_open_nonempty U₁ hU₁_open ⟨g₁_0, hg₁0_U₁⟩
  let g₂_1 : GL (Fin (n + 1)) ℂ := RationalMap.mkGL (glProjMat B₁ hm₁ m₂ g₂_0 g₁_1) hdet₁
  have h1_orth : ∀ (l : Fin (m₂ + 1)) (k : Fin (m₁ + 1)),
      B₁ (glCol hm₂ g₂_1 l) (glCol hm₁ g₁_1 k) = 0 := fun l k ↦ by
    apply hB₁_refl.eq_zero
    have hcol : glCol hm₂ g₂_1 l =
        glOrthoProj B₁ hm₁ g₁_1 (fun r ↦ g₂_0.1 r ⟨l.val, by omega⟩) := by
      ext i
      simp [glCol, g₂_1, RationalMap.mkGL, glProjMat, show l.val ≤ m₂ by omega]
    rw [hcol]
    exact glOrthoProj_ortho B₁ hm₁ hg₁1_Ω₁ _ k
  let U₂ : Set (GL (Fin (n + 1)) ℂ) :=
    {g₂ ∈ Ω₂ | ∃ h : (glProjMat B₁ hm₂ m₁ g₁_1 g₂).det ≠ 0,
      RationalMap.mkGL (glProjMat B₁ hm₂ m₁ g₁_1 g₂) h ∈ V₁}
  have hU₂_open : IsOpen U₂ :=
    RationalMap.isOpen_setOf_mkGL_mem hΩ₂_open (continuousOn_glProjMat B₁ hm₂ g₁_1) hV₁o
  have hg₂1_U₂ : g₂_1 ∈ U₂ := by
    refine ⟨hg₂1_Ω₂, ?_⟩
    have hfix : glProjMat B₁ hm₂ m₁ g₁_1 g₂_1 = g₁_1.1 :=
      glProjMat_eq_self B₁ hm₂ hm₁ g₁_1 g₂_1 h1_orth
    have hdet : (glProjMat B₁ hm₂ m₁ g₁_1 g₂_1).det ≠ 0 := by
      rw [hfix]; exact (Matrix.isUnit_iff_isUnit_det _).mp g₁_1.isUnit |>.ne_zero
    refine ⟨hdet, ?_⟩
    have hmk : RationalMap.mkGL (glProjMat B₁ hm₂ m₁ g₁_1 g₂_1) hdet = g₁_1 :=
      Units.ext (by simpa [RationalMap.mkGL] using hfix)
    rwa [hmk]
  obtain ⟨g₂_2, ⟨hg₂2_Ω₂, hdet₂, hg₁2_V₁⟩, hg₂2_V₂⟩ :=
    hV₂d.inter_open_nonempty U₂ hU₂_open ⟨g₂_1, hg₂1_U₂⟩
  let g₁_2 : GL (Fin (n + 1)) ℂ := RationalMap.mkGL (glProjMat B₁ hm₂ m₁ g₁_1 g₂_2) hdet₂
  refine ⟨g₁_2, hg₁2_V₁, g₂_2, hg₂2_V₂,
    glSubspace_le_hermitianOrthogonal_of_col B₁ hm₂ hm₁ g₂_2 g₁_2 fun l k ↦ ?_⟩
  have hcol : glCol hm₁ g₁_2 k =
      glOrthoProj B₁ hm₂ g₂_2 (fun r ↦ g₁_1.1 r ⟨k.val, by omega⟩) := by
    ext i
    simp [glCol, g₁_2, RationalMap.mkGL, glProjMat, show k.val ≤ m₁ by omega]
  rw [hcol]
  exact glOrthoProj_ortho B₁ hm₂ hg₂2_Ω₂ _ l

namespace RationalMap

/-- **Orthogonal generic-subspace span bound (linear form)**: for an orthogonal rational map
`F : RationalMap n N` with respect to Hermitian forms `(B₁, B₂)` of signatures `(r, s, t)` and
`(p, q, 0)`, and integers `m₁, m₂` with `m₁ + m₂ + 2 ≤ r + s`, the generic projective span
dimensions satisfy `F.genericSpanProjDim m₁ + F.genericSpanProjDim m₂ + 2 ≤ N + 1`. -/
theorem genericSpanProjDim_add_two_le {n N r s t p q m₁ m₂ : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hB₂ : B₂.HasHermitianSignature p q 0)
    (F : RationalMap n N) (hF : F.IsOrthogonal B₁ B₂)
    (hm : m₁ + m₂ + 2 ≤ r + s) :
    F.genericSpanProjDim m₁ + F.genericSpanProjDim m₂ + 2 ≤ N + 1 := by
  obtain ⟨hV₁o, hV₁d⟩ := F.isOpen_and_dense_genericSpanProjDim m₁
  obtain ⟨_, hV₂d⟩ := F.isOpen_and_dense_genericSpanProjDim m₂
  obtain ⟨g₁, ⟨hg₁_ne, hg₁_dim⟩, g₂, ⟨hg₂_ne, hg₂_dim⟩, horth⟩ :=
    exists_orthogonal_glSubspace_of_isOpen_dense hB₁ hm hV₁o hV₁d hV₂d
  have hsub := span_image_le_hermitianOrthogonal hF horth
  have hmono : Projectivization.spanFinrank (F.toFun '' ((glSubspace n m₁ g₁ : Set _) ∩ F.dom)) ≤
      Module.finrank ℂ
        (hermitianOrthogonal B₂
          (Projectivization.Subspace.span
            (F.toFun '' ((glSubspace n m₂ g₂ : Set _) ∩ F.dom)))).submodule := by
    rw [Projectivization.spanFinrank_def]
    exact _root_.Submodule.finrank_mono (Projectivization.Subspace.submodule.monotone hsub)
  have hsum := finrank_submodule_add_finrank_hermitianOrthogonal
    (hB₂.nondegenerate_iff.mpr rfl)
    (Projectivization.Subspace.span (F.toFun '' ((glSubspace n m₂ g₂ : Set _) ∩ F.dom)))
  rw [Module.finrank_fin_fun] at hsum
  have h1 : F.genericSpanProjDim m₁ + 1 ≤
      Projectivization.spanFinrank (F.toFun '' ((glSubspace n m₁ g₁ : Set _) ∩ F.dom)) :=
    (le_spanProjDim_iff (hg₁_ne.image F.toFun) _).mp hg₁_dim
  have h2 : F.genericSpanProjDim m₂ + 1 ≤
      Projectivization.spanFinrank (F.toFun '' ((glSubspace n m₂ g₂ : Set _) ∩ F.dom)) :=
    (le_spanProjDim_iff (hg₂_ne.image F.toFun) _).mp hg₂_dim
  rw [Projectivization.spanFinrank_def] at h2
  omega

/-- **Orthogonal generic-subspace span bound**: for an orthogonal rational map
`F : RationalMap n N` with respect to Hermitian forms `(B₁, B₂)` of signatures `(r, s, t)` and
`(p, q, 0)`, and integers `m₁, m₂` with `m₁ + m₂ + 2 ≤ r + s`, the generic projective span
dimensions satisfy `F.genericSpanProjDim m₁ + F.genericSpanProjDim m₂ ≤ N - 1`. -/
theorem genericSpanProjDim_add_le {n N r s t p q m₁ m₂ : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hB₂ : B₂.HasHermitianSignature p q 0)
    (F : RationalMap n N) (hF : F.IsOrthogonal B₁ B₂)
    (hm : m₁ + m₂ + 2 ≤ r + s) :
    F.genericSpanProjDim m₁ + F.genericSpanProjDim m₂ ≤ N - 1 := by
  have := F.genericSpanProjDim_add_two_le hB₁ hB₂ hF hm; omega

end RationalMap

end OrthogonalFrames

/-! ### 5. Gap theorem for orthogonal rational maps (Theorem 2.7) and witness -/

namespace RationalMap

section GapTheorem

/-- Parameter bounds extracted from the degenerate gap interval
`(a + 1) * (n + t + 1) ≤ N ≤ (a + 2) * (n - a - t) - 2`: establishes `a + t + 1 ≤ n`,
`N + (a + 2) * (a + t) + 2 ≤ (a + 2) * n`, `a ^ 2 + 3 * a + 3 + 2 * a * t + 3 * t ≤ n`,
and writes `N = Nat.macaulayStaircase n a b` with `a + b + 1 ≤ n` and
`(a + 1) * (a + 2 * t) ≤ 2 * b`. -/
theorem degenerateGap_param_bounds {a n t N : ℕ}
    (hlo : (a + 1) * (n + t + 1) ≤ N) (hhi : N ≤ (a + 2) * (n - a - t) - 2) :
    a + t + 1 ≤ n ∧
      N + (a + 2) * (a + t) + 2 ≤ (a + 2) * n ∧
      a ^ 2 + 3 * a + 3 + 2 * a * t + 3 * t ≤ n ∧
      ∃ b : ℕ, N = Nat.macaulayStaircase n a b ∧ a + b + 1 ≤ n ∧
        (a + 1) * (a + 2 * t) ≤ 2 * b := by
  have hN1 : 1 ≤ N := by nlinarith
  have hnat : a + t + 1 ≤ n := by
    by_contra hlt
    have hzero : n - a - t = 0 := by omega
    rw [hzero, mul_zero] at hhi; omega
  have hhi' : N + (a + 2) * (a + t) + 2 ≤ (a + 2) * n := by
    have hmul : 2 ≤ (a + 2) * (n - a - t) := by
      have : 1 ≤ n - a - t := by omega
      nlinarith
    have hsub : n - a - t = n - (a + t) := by omega
    rw [hsub] at hhi hmul
    zify [show a + t ≤ n by omega, hmul] at hhi ⊢
    nlinarith
  have hn_ge : a ^ 2 + 3 * a + 3 + 2 * a * t + 3 * t ≤ n := by nlinarith
  have han : a ≤ n := by omega
  have h2m0 : 2 * Nat.macaulayStaircase n a 0 = (a + 1) * (2 * n + 2 - a) :=
    Nat.two_mul_macaulayStaircase han 0
  have h2lo : 2 * Nat.macaulayStaircase n a 0 + (a + 1) * (a + 2 * t) ≤ 2 * N := by
    zify [show a ≤ 2 * n + 2 by omega] at h2m0 ⊢
    nlinarith
  have hm0_le : Nat.macaulayStaircase n a 0 ≤ N := by omega
  let b : ℕ := N - Nat.macaulayStaircase n a 0
  have hN_eq : N = Nat.macaulayStaircase n a b := by
    rw [Nat.macaulayStaircase_eq_zero_b_add]; omega
  have hb_lo : (a + 1) * (a + 2 * t) ≤ 2 * b := by omega
  have h2N : 2 * N = (a + 1) * (2 * n + 2 - a) + 2 * b := by
    rw [hN_eq]; exact Nat.two_mul_macaulayStaircase han b
  have hab : a + b + 1 ≤ n := by
    zify [show a ≤ 2 * n + 2 by omega] at h2N hhi' ⊢
    nlinarith
  exact ⟨hnat, hhi', hn_ge, b, hN_eq, hab, hb_lo⟩

/-- Combinatorial lower bound driving the gap contradiction: for `r + s + t = n + 1` and
`(a + 1) * (n + t + 1) ≤ N ≤ (a + 2) * (n - a - t) - 2`, any sequence `D : ℕ → ℕ` satisfying the
Macaulay staircase lower bounds for `N = Nat.macaulayStaircase n a b` achieves `N ≤ D n₁ + D n₂`
at the balanced orthogonal split `(n₁, n₂)` with `n₁ + n₂ + 2 = r + s`. -/
theorem degenerateGap_comb_lower_bound {a n r s t N : ℕ}
    (hrs : r + s + t = n + 1) (hlo : (a + 1) * (n + t + 1) ≤ N)
    (hhi : N ≤ (a + 2) * (n - a - t) - 2) {b : ℕ}
    (hN_eq : N = Nat.macaulayStaircase n a b)
    (hb_lo : (a + 1) * (a + 2 * t) ≤ 2 * b) {D : ℕ → ℕ}
    (htop : ∀ m, a + b + 1 ≤ m → m ≤ n - 1 → Nat.macaulayStaircase m a b ≤ D m)
    (hbot : ∀ m, a + 1 ≤ m → m ≤ a + b → Nat.macaulayStaircase m a (m - a - 1) ≤ D m) :
    ∃ n₁ n₂ : ℕ, n₁ + n₂ + 2 = r + s ∧ N ≤ D n₁ + D n₂ := by
  obtain ⟨_, hhi', hn_ge, _, _, _, _⟩ := degenerateGap_param_bounds hlo hhi
  have hrs4 : 4 ≤ r + s := by nlinarith
  let n₁ : ℕ := (r + s) / 2 - 1
  let n₂ : ℕ := if (r + s) % 2 = 0 then n₁ else n₁ + 1
  have hsum_rs : n₁ + n₂ + 2 = r + s := by
    dsimp only [n₁, n₂]; split_ifs <;> omega
  have hsum_n : n₁ + n₂ + t + 1 = n := by omega
  have hn₁_ge : a + 1 ≤ n₁ := by
    have h2n₁ : a ^ 2 + 3 * a + 1 + 2 * a * t + 2 * t ≤ 2 * n₁ := by
      have : n₁ + n₂ ≤ 2 * n₁ + 1 := by dsimp only [n₂]; split_ifs <;> omega
      omega
    have : 2 * a + 1 ≤ 2 * n₁ := by nlinarith
    omega
  have hn₁_le_n₂ : n₁ ≤ n₂ := by dsimp only [n₂]; split_ifs <;> omega
  have hn₂_le : n₂ ≤ n - 1 := by omega
  refine ⟨n₁, n₂, hsum_rs, ?_⟩
  by_cases hcase : a + b + 1 ≤ n₁
  · have hD₁ : Nat.macaulayStaircase n₁ a b ≤ D n₁ := htop n₁ hcase (by omega)
    have hD₂ : Nat.macaulayStaircase n₂ a b ≤ D n₂ := htop n₂ (by omega) hn₂_le
    have h2₁ := Nat.two_mul_macaulayStaircase (show a ≤ n₁ by omega) b
    have h2₂ := Nat.two_mul_macaulayStaircase (show a ≤ n₂ by omega) b
    have h2n := Nat.two_mul_macaulayStaircase (show a ≤ n by omega) b
    have h2ge : 2 * N ≤ 2 * (D n₁ + D n₂) := by
      rw [hN_eq]
      have h1 : 2 * Nat.macaulayStaircase n a b ≤
          2 * Nat.macaulayStaircase n₁ a b + 2 * Nat.macaulayStaircase n₂ a b := by
        rw [h2₁, h2₂, h2n]
        zify [show a ≤ 2 * n₁ + 2 by omega, show a ≤ 2 * n₂ + 2 by omega,
          show a ≤ 2 * n + 2 by omega] at hsum_n hb_lo ⊢
        nlinarith
      omega
    omega
  · have hD₁ : Nat.macaulayStaircase n₁ a (n₁ - a - 1) ≤ D n₁ := hbot n₁ hn₁_ge (by omega)
    have hD₂ : Nat.macaulayStaircase n₂ a (n₂ - a - 1) ≤ D n₂ := by
      by_cases hn₂_ab : n₂ ≤ a + b
      · exact hbot n₂ (by omega) hn₂_ab
      · have hn₂_eq : n₂ = a + b + 1 := by dsimp only [n₂] at *; split_ifs at * <;> omega
        have h1 := htop n₂ (by omega) hn₂_le
        simpa [show n₂ - a - 1 = b by omega] using h1
    have h2₁ := Nat.two_mul_macaulayStaircase_sub hn₁_ge
    have h2₂ := Nat.two_mul_macaulayStaircase_sub (show a + 1 ≤ n₂ by omega)
    have h2ge : 2 * N ≤ 2 * (D n₁ + D n₂) := by
      have ha₁ : a ^ 2 + a ≤ 2 * (a + 2) * n₁ := by
        calc a ^ 2 + a = a * (a + 1) := by ring
          _ ≤ (2 * (a + 2)) * n₁ := Nat.mul_le_mul (by omega) hn₁_ge
          _ = 2 * (a + 2) * n₁ := by ring
      have ha₂ : a ^ 2 + a ≤ 2 * (a + 2) * n₂ := by
        calc a ^ 2 + a = a * (a + 1) := by ring
          _ ≤ (2 * (a + 2)) * n₂ := Nat.mul_le_mul (by omega) (by omega)
          _ = 2 * (a + 2) * n₂ := by ring
      have h1 : 2 * N ≤ 2 * Nat.macaulayStaircase n₁ a (n₁ - a - 1) +
          2 * Nat.macaulayStaircase n₂ a (n₂ - a - 1) := by
        rw [h2₁, h2₂]
        have heq : 2 * (a + 2) * n₁ - (a ^ 2 + a) + (2 * (a + 2) * n₂ - (a ^ 2 + a)) +
            2 * (a + 2) * (a + t) + 4 = 2 * ((a + 2) * n) := by
          zify [ha₁, ha₂]
          have hsn : (n : ℤ) = n₁ + n₂ + t + 1 := by exact_mod_cast hsum_n.symm
          rw [hsn]; ring
        have h2hi' : 2 * N + 2 * (a + 2) * (a + t) + 4 ≤ 2 * ((a + 2) * n) := by
          have := Nat.mul_le_mul_left 2 hhi'
          linarith
        omega
      omega
    omega

/-- **Gap theorem for orthogonal rational maps**: if `F : RationalMap n N` is orthogonal with
respect to complex Hermitian forms `(B₁, B₂)` of signatures `(r, s, t)` and `(p, q, 0)`, and there
exists `a : ℕ` with `(a + 1) * (n + t + 1) ≤ N ≤ (a + 2) * (n - a - t) - 2`, then `F.toFun '' F.dom`
is contained in a projective hyperplane of `ℙ^N(ℂ)`. -/
theorem image_subset_hyperplane_of_isOrthogonal {n N r s t p q a : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hB₂ : B₂.HasHermitianSignature p q 0)
    (F : RationalMap n N) (hF : F.IsOrthogonal B₁ B₂)
    (hlo : (a + 1) * (n + t + 1) ≤ N) (hhi : N ≤ (a + 2) * (n - a - t) - 2) :
    ∃ H : Projectivization.Subspace ℂ (Fin (N + 1) → ℂ),
      Module.finrank ℂ H.submodule = N ∧ F.toFun '' F.dom ⊆ (H : Set _) := by
  by_contra hno
  have hspan_fin : N + 1 ≤ F.spanFinrank := spanFinrank_gt_of_not_subset_hyperplane hno
  have hspan_proj : N ≤ F.spanProjDim :=
    (le_spanProjDim_iff (F.nonempty_dom.image F.toFun) N).mpr hspan_fin
  have hrs : r + s + t = n + 1 := by
    have hfin := hB₁.finrank_eq
    rw [Module.finrank_fin_fun] at hfin; omega
  obtain ⟨_, _, _, b, hN_eq, hab, hb_lo⟩ := degenerateGap_param_bounds hlo hhi
  obtain ⟨htop, hbot⟩ := F.genericSpanProjDim_ge_macaulayStaircase hab (hN_eq ▸ hspan_proj)
  obtain ⟨n₁, n₂, hsum, hge⟩ :=
    degenerateGap_comb_lower_bound hrs hlo hhi hN_eq hb_lo htop hbot
  have hle := F.genericSpanProjDim_add_two_le hB₁ hB₂ hF (le_of_eq hsum)
  omega

/-- Linear-dependence formulation of the gap theorem: under the hypotheses of
`image_subset_hyperplane_of_isOrthogonal`, the homogeneous defining polynomials `F.polys` are
linearly dependent over `ℂ`. -/
theorem not_linearIndependent_of_isOrthogonal {n N r s t p q a : ℕ}
    {B₁ : (Fin (n + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (n + 1) → ℂ) →ₗ[ℂ] ℂ}
    {B₂ : (Fin (N + 1) → ℂ) →ₛₗ[starRingEnd ℂ] (Fin (N + 1) → ℂ) →ₗ[ℂ] ℂ}
    (hB₁ : B₁.HasHermitianSignature r s t) (hB₂ : B₂.HasHermitianSignature p q 0)
    (F : RationalMap n N) (hF : F.IsOrthogonal B₁ B₂)
    (hlo : (a + 1) * (n + t + 1) ≤ N) (hhi : N ≤ (a + 2) * (n - a - t) - 2) :
    ¬ LinearIndependent ℂ F.polys :=
  F.image_subset_hyperplane_iff.mp (F.image_subset_hyperplane_of_isOrthogonal hB₁ hB₂ hF hlo hhi)

/-- Specialization of the gap theorem directly to the canonical Hermitian forms
`canonicalHermitianForm r s t h₁` and `canonicalHermitianForm p q 0 (by omega)`. -/
theorem image_subset_hyperplane_of_isOrthogonal_canonical {n N r s t p q a : ℕ}
    (h₁ : r + s + t = n + 1) (h₂ : p + q = N + 1)
    (F : RationalMap n N)
    (hF : F.IsOrthogonal (canonicalHermitianForm r s t h₁)
      (canonicalHermitianForm p q 0 (by omega)))
    (hlo : (a + 1) * (n + t + 1) ≤ N) (hhi : N ≤ (a + 2) * (n - a - t) - 2) :
    ∃ H : Projectivization.Subspace ℂ (Fin (N + 1) → ℂ),
      Module.finrank ℂ H.submodule = N ∧ F.toFun '' F.dom ⊆ (H : Set _) :=
  F.image_subset_hyperplane_of_isOrthogonal
    (hasHermitianSignature_canonicalHermitianForm r s t h₁)
    (hasHermitianSignature_canonicalHermitianForm p q 0 (by omega)) hF hlo hhi

/-- **Degenerate-source non-vacuity witness**: for `a = 0`, `n = 6`, `N = 8`, `r = 6`, `s = 0`,
`t = 1`, `p = 9`, `q = 0`, the degree-1 rational projection
`[z₀ : ⋯ : z₆] ↦ [z₀ : ⋯ : z₅ : 0 : 0 : 0]` from `ℙ⁶(ℂ)` to `ℙ⁸(ℂ)` has nonempty indeterminacy
locus (`F.dom ≠ Set.univ`), is orthogonal with respect to the degenerate source form of signature
`(6, 0, 1)` and the Euclidean target form of signature `(9, 0, 0)`, satisfies the gap inequalities
`(0 + 1) * (6 + 1 + 1) ≤ 8 ≤ (0 + 2) * (6 - 0 - 1) - 2`, and has image contained in a projective
hyperplane. -/
theorem gap_thm_witness :
    ∃ F : RationalMap 6 8,
      F.dom ≠ Set.univ ∧
      F.IsOrthogonal (LinearMap.indefiniteHermitianForm 6 0 1)
        (LinearMap.indefiniteHermitianForm 9 0 0) ∧
      (0 + 1) * (6 + 1 + 1) ≤ 8 ∧
      8 ≤ (0 + 2) * (6 - 0 - 1) - 2 ∧
      ∃ H : Projectivization.Subspace ℂ (Fin 9 → ℂ),
        Module.finrank ℂ H.submodule = 8 ∧ F.toFun '' F.dom ⊆ (H : Set _) := by
  let F : RationalMap 6 8 :=
    { deg := 1
      polys := fun i ↦ if h : i.val < 6 then MvPolynomial.X ⟨i.val, by omega⟩ else 0
      homogeneous := fun i ↦ by
        split_ifs with h
        · exact MvPolynomial.isHomogeneous_X ℂ _
        · exact MvPolynomial.isHomogeneous_zero (Fin 7) ℂ 1
      ne_zero := ⟨0, by simp⟩ }
  have hF_orth : F.IsOrthogonal (LinearMap.indefiniteHermitianForm 6 0 1)
      (LinearMap.indefiniteHermitianForm 9 0 0) := by
    refine isOrthogonal_of_evalVec fun u v huv ↦ ?_
    rw [LinearMap.indefiniteHermitianForm_apply] at huv ⊢
    have hsum : ∑ i : Fin 9,
        (if i.val < 9 then (1 : ℂ) else if i.val < 9 + 0 then -1 else 0) *
          star (F.evalVec u i) * F.evalVec v i =
        ∑ i : Fin 7,
          (if i.val < 6 then (1 : ℂ) else if i.val < 6 + 0 then -1 else 0) *
            star (u i) * v i := by
      simp only [evalVec_apply, F]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, show ¬ (8 < 6) by omega, show ¬ (7 < 6) by omega,
        ↓reduceDIte, map_zero, star_zero, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < 6
      · simp [hi, show i.val < 9 by omega]
      · simp [hi, show i.val < 9 by omega]
    exact hsum.trans huv
  have hdom_ne : F.dom ≠ Set.univ := by
    intro huniv
    let p : ℙ ℂ (Fin 7 → ℂ) :=
      Projectivization.mk ℂ (Pi.single 6 1) (fun h0 ↦ by simpa using congrFun h0 6)
    have hp : p ∈ F.dom := huniv.symm ▸ Set.mem_univ p
    have hne : F.evalVec (Pi.single 6 1) ≠ 0 := (F.mk_mem_dom_iff _).mp hp
    apply hne; ext i
    simp only [evalVec_apply, F, Pi.zero_apply]
    split_ifs with hi
    · rw [MvPolynomial.eval_X, Pi.single_eq_of_ne (fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega)]
    · exact map_zero _
  exact ⟨F, hdom_ne, hF_orth, by omega, by omega,
    F.image_subset_hyperplane_of_isOrthogonal (a := 0)
      (LinearMap.hasHermitianSignature_indefiniteHermitianForm 6 0 1)
      (LinearMap.hasHermitianSignature_indefiniteHermitianForm 9 0 0)
      hF_orth (by omega) (by omega)⟩

end GapTheorem

end RationalMap

end Papers.arxiv_2112_11655
