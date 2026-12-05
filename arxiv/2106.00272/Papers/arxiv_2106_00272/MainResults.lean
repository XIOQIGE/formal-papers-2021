module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna R. Gharibyan, Hakop A. Hakopian, "On
   polynomial solutions of PDE", arXiv:2106.00272v1, https://arxiv.org/abs/2106.00272. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Papers.arxiv_2106_00272.Defs

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Solvability and Solution-Space Dimension for Constant-Coefficient Polynomial PDEs

Formalizes the main results of Anna R. Gharibyan and Hakop A. Hakopian, *On polynomial solutions of
PDE* (`arXiv:2106.00272v1`):

1. **Homogeneous PDE solvability and affine solution dimension (`proposition_3_2`,
   `proposition_2_3`; Propositions 3.2 and 2.3)**: For nonzero `p ∈ \overline{Π}_n^{(k)}`
   and `q ∈ \overline{Π}_m^{(k)}`, `p(D) f = q` admits a homogeneous solution
   `f ∈ \overline{Π}_{n+m}^{(k)}`, and the affine solution space in `\overline{Π}_{n+m}^{(k)}`
   has dimension `Nat.choose (n + m + k - 1) (k - 1) - Nat.choose (m + k - 1) (k - 1)` (which
   simplifies to `n` in the bivariate case `k = 2`).
2. **Main polynomial solvability theorem (`theorem_3_1`, `theorem_2_1`; Theorems 3.1 and 2.1)**:
   If the origin `O = (0, ..., 0)` is an `s`-fold zero of `p` and `q ∈ Π_m^{(k)}`, then
   `p(D) f = q` has a polynomial solution `f ∈ Π_{m+s}^{(k)}`.
3. **Homogeneous solution-space dimension (`theorem_1_5`; Theorem 1.5)**: If `O = (0, 0)` is
   an `s`-fold zero of a bivariate polynomial `p`, the kernel of `p(D)` in `Π_k` has dimension
   `D_k = ∑_{i=0}^k min(i + 1, s)`, which equals `(k + 1)(k + 2) / 2` for `k < s` and
   `s(2k - s + 3) / 2` for `k ≥ s`.
4. **Inhomogeneous affine solution space and basis representation (`corollary_2_2`; Corollary 2.2)
   and counterexample (`corollary_2_2_counterexample`)**: For `q ∈ Π_m`, `O` an `s`-fold zero of
   `p`, and `k ≥ m + s`, the solutions of `p(D) f = q` in `Π_k` form a nonempty affine subspace of
   dimension `s(2k - s + 3) / 2` (repairing the off-by-`s` formula `s(2k - s + 1) / 2` in
   Corollary 2.2 of the preprint, as verified by `corollary_2_2_counterexample`; see `README.md`).

## Main declarations

* `solutionAffineSubspace`: the affine subspace `{x : V | L x = y}` for a linear map `L`.
* `proposition_3_2`, `proposition_2_3`: solvability and solution-space dimension for homogeneous
  `p` and `q` (Propositions 3.2 and 2.3).
* `theorem_3_1`, `theorem_2_1`: existence of a solution in `Π_{m+s}^{(k)}` and `Π_{m+s}`
  (Theorems 3.1 and 2.1).
* `theorem_1_5`: exact dimension `D_k = ∑_{i=0}^k min(i + 1, s)` of homogeneous solutions in `Π_k`
  (Theorem 1.5).
* `corollary_2_2`: nonempty affine solution space of dimension `s(2k - s + 3) / 2` and parametric
  representation in `Π_k` for `k ≥ m + s` (Corollary 2.2, repaired).
* `corollary_2_2_counterexample`: concrete bivariate counterexample `p(x, y) = x`, `q = 0`, `s = 1`,
  `m = 0`, `k = 1` where the solution-space dimension is `2 ≠ 1 * (2 * 1 - 1 + 1) / 2`.
* `main_results_non_vacuous`: non-degenerate witness verifying the joint hypotheses on
  `p(x, y) = x^2 + y^2 + x^3` and `q(x, y) = x + 1`.

## Source correspondence

* Section 1, lines 118–123: `theorem_1_5` (Theorem 1.5).
* Section 2, lines 129–199 and 224–265: `theorem_2_1` (Theorem 2.1),
  `corollary_2_2` (Corollary 2.2), `proposition_2_3` (Proposition 2.3).
* Section 3, lines 283–340: `theorem_3_1` (Theorem 3.1), `proposition_3_2` (Proposition 3.2).
-/

public section

namespace Papers.arxiv_2106_00272

open MvPolynomial

section AffineLinearFibers

variable {K V W : Type*} [Ring K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The affine subspace `{x : V | L x = y}` of solutions to a linear equation `L x = y`. -/
def solutionAffineSubspace (L : V →ₗ[K] W) (y : W) : AffineSubspace K V where
  carrier := {x : V | L x = y}
  smul_vsub_vadd_mem' c x₁ x₂ x₃ hx₁ hx₂ hx₃ := by
    change L (c • (x₁ - x₂) + x₃) = y
    rw [map_add, map_smul, map_sub, hx₁, hx₂, hx₃, sub_self, smul_zero, zero_add]

@[simp]
theorem mem_solutionAffineSubspace {L : V →ₗ[K] W} {y : W} {x : V} :
    x ∈ solutionAffineSubspace L y ↔ L x = y :=
  Iff.rfl

theorem solutionAffineSubspace_eq_mk' {L : V →ₗ[K] W} {y : W} {x₀ : V} (hx₀ : L x₀ = y) :
    solutionAffineSubspace L y = AffineSubspace.mk' x₀ (LinearMap.ker L) := by
  ext x
  simp [AffineSubspace.mem_mk', LinearMap.mem_ker, sub_eq_zero, hx₀]

theorem direction_solutionAffineSubspace {L : V →ₗ[K] W} {y : W} {x₀ : V} (hx₀ : L x₀ = y) :
    (solutionAffineSubspace L y).direction = LinearMap.ker L := by
  rw [solutionAffineSubspace_eq_mk' hx₀, AffineSubspace.direction_mk']

end AffineLinearFibers

section HomogeneousSolvability

/-- Restriction of `p(D)` to a linear map `\overline{Π}_{n+m}^{(k)} →ₗ[R] \overline{Π}_m^{(k)}`
when `p ∈ \overline{Π}_n^{(k)}`. -/
noncomputable def diffOpHomogeneousMap {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {n : ℕ} (hp : p ∈ MvPolynomial.homogeneousSubmodule σ R n) (m : ℕ) :
    MvPolynomial.homogeneousSubmodule σ R (n + m) →ₗ[R]
      MvPolynomial.homogeneousSubmodule σ R m where
  toFun f :=
    ⟨MvPolynomial.diffOp p f.1, by
      have hhom := MvPolynomial.isHomogeneous_diffOp hp f.2 (Nat.le_add_right n m)
      rwa [Nat.add_sub_cancel_left] at hhom⟩
  map_add' f g := Subtype.ext (map_add (MvPolynomial.diffOp p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (MvPolynomial.diffOp p) c f.1)

/-- For nonzero `p ∈ \overline{Π}_n^{(k)}` over a field of characteristic zero, the homogeneous
differential operator `diffOpHomogeneousMap hp m` is surjective onto `\overline{Π}_m^{(k)}`. -/
theorem diffOpHomogeneousMap_surjective {σ K : Type*} [Finite σ] [Field K] [CharZero K]
    {p : MvPolynomial σ K} {n : ℕ} (hp : p ∈ MvPolynomial.homogeneousSubmodule σ K n)
    (hp_ne : p ≠ 0) (m : ℕ) :
    Function.Surjective (diffOpHomogeneousMap hp m) := by
  classical
  intro q
  suffices hmem : q ∈ LinearMap.range (diffOpHomogeneousMap hp m) by
    rcases hmem with ⟨f, hf⟩
    exact ⟨f, hf⟩
  refine
    MvPolynomial.mem_of_forall_diffOp_eq_zero (LinearMap.range (diffOpHomogeneousMap hp m)) q ?_
  intro g hg hg_ann
  have hgp_hom : (g * p).IsHomogeneous (m + n) := hg.mul hp
  have hgp_zero : g * p = 0 := by
    ext β
    by_cases hβ : β.degree = m + n
    · have hβ' : β.degree = n + m := by omega
      let f₀ : MvPolynomial.homogeneousSubmodule σ K (n + m) :=
        ⟨MvPolynomial.monomial β (1 : K), MvPolynomial.isHomogeneous_monomial (1 : K) hβ'⟩
      have hw : diffOpHomogeneousMap hp m f₀ ∈ LinearMap.range (diffOpHomogeneousMap hp m) :=
        ⟨f₀, rfl⟩
      have h0 : MvPolynomial.diffOp g (diffOpHomogeneousMap hp m f₀).1 = 0 := hg_ann _ hw
      change MvPolynomial.diffOp g
        (MvPolynomial.diffOp p (MvPolynomial.monomial β (1 : K))) = 0 at h0
      rw [← mul_apply_eq_comp, ← MvPolynomial.diffOp_mul,
        MvPolynomial.diffOp_eq_C_fischerBilin hgp_hom
          (MvPolynomial.isHomogeneous_monomial (1 : K) hβ),
        MvPolynomial.C_eq_zero, MvPolynomial.fischerBilin_comm, MvPolynomial.fischerBilin_def,
        MvPolynomial.support_monomial, ite_eq_right (one_ne_zero (α := K)),
        Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl, mul_one,
        mul_eq_zero] at h0
      rcases h0 with hfac | hcoeff
      · exact absurd hfac (Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero β))
      · exact hcoeff
    · exact hgp_hom.coeff_eq_zero hβ
  have hg_zero : g = 0 := by
    rcases mul_eq_zero.mp hgp_zero with rfl | rfl
    · rfl
    · exact absurd rfl hp_ne
  rw [hg_zero, map_zero, LinearMap.zero_apply]

/-- Assume `p ∈ \overline{Π}_n^{(k)}` (`p ≠ 0`) and `q ∈ \overline{Π}_m^{(k)}` in
`k = Fintype.card σ ≥ 1` variables over a field `K` of characteristic zero. Then `p(D) f = q`
has a solution `f ∈ \overline{Π}_{n+m}^{(k)}`, and the solutions in `\overline{Π}_{n+m}^{(k)}`
form a nonempty affine subspace of dimension
`Nat.choose (n + m + k - 1) (k - 1) - Nat.choose (m + k - 1) (k - 1)`. -/
theorem proposition_3_2 {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    (hk : 1 ≤ Fintype.card σ)
    {p q : MvPolynomial σ K} {n m : ℕ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule σ K n) (hp_ne : p ≠ 0)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule σ K m) :
    (∃ f ∈ MvPolynomial.homogeneousSubmodule σ K (n + m), MvPolynomial.diffOp p f = q) ∧
      ((solutionAffineSubspace (diffOpHomogeneousMap hp m) ⟨q, hq⟩ :
        Set (MvPolynomial.homogeneousSubmodule σ K (n + m))).Nonempty) ∧
      Module.finrank K
        (solutionAffineSubspace (diffOpHomogeneousMap hp m) ⟨q, hq⟩).direction =
          Nat.choose (n + m + Fintype.card σ - 1) (Fintype.card σ - 1) -
            Nat.choose (m + Fintype.card σ - 1) (Fintype.card σ - 1) := by
  obtain ⟨f₀, hf₀⟩ := diffOpHomogeneousMap_surjective hp hp_ne m ⟨q, hq⟩
  refine ⟨⟨f₀.1, f₀.2, congrArg Subtype.val hf₀⟩, ⟨f₀, hf₀⟩, ?_⟩
  rw [direction_solutionAffineSubspace hf₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker (diffOpHomogeneousMap hp m)
  rw [LinearMap.range_eq_top.mpr (diffOpHomogeneousMap_surjective hp hp_ne m),
    finrank_top] at hrk
  rw [finrank_homogeneousSubmodule_pos_card σ K hk m,
    finrank_homogeneousSubmodule_pos_card σ K hk (n + m)] at hrk
  omega

/-- Assume `p ∈ \overline{Π}_n` (`p ≠ 0`) and `q ∈ \overline{Π}_m` are bivariate homogeneous
polynomials over a field `K` of characteristic zero. Then `p(D) f = q` has a solution
`f ∈ \overline{Π}_{n+m}`, and the solutions in `\overline{Π}_{n+m}` form a nonempty affine
subspace of dimension `n`. -/
theorem proposition_2_3 {K : Type*} [Field K] [CharZero K]
    {p q : MvPolynomial (Fin 2) K} {n m : ℕ}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K n) (hp_ne : p ≠ 0)
    (hq : q ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K m) :
    (∃ f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K (n + m), MvPolynomial.diffOp p f = q) ∧
      ((solutionAffineSubspace (diffOpHomogeneousMap hp m) ⟨q, hq⟩ :
        Set (MvPolynomial.homogeneousSubmodule (Fin 2) K (n + m))).Nonempty) ∧
      Module.finrank K
        (solutionAffineSubspace (diffOpHomogeneousMap hp m) ⟨q, hq⟩).direction = n := by
  have hk : 1 ≤ Fintype.card (Fin 2) := by simp
  obtain ⟨hex, hne, hdim⟩ := proposition_3_2 hk hp hp_ne hq
  refine ⟨hex, hne, ?_⟩
  rw [hdim]
  simp only [Fintype.card_fin]
  have h1 : n + m + 2 - 1 = n + m + 1 := by omega
  have h2 : m + 2 - 1 = m + 1 := by omega
  have h3 : 2 - 1 = 1 := rfl
  rw [h1, h2, h3, Nat.choose_one_right, Nat.choose_one_right]
  omega

end HomogeneousSolvability

section MainSolvability

/-- Assume `q ∈ Π_m^{(k)}` and the origin `O = (0, ..., 0)` is an `s`-fold zero of
`p ∈ Π^{(k)}` over a field `K` of characteristic zero. Then the PDE `p(D) f = q` has a polynomial
solution `f ∈ Π_{m+s}^{(k)}`. -/
theorem theorem_3_1 {σ K : Type*} [Finite σ] [Field K] [CharZero K]
    {p q : MvPolynomial σ K} {m s : ℕ}
    (hp : HasZeroOrderAtOrigin p s)
    (hq : q ∈ MvPolynomial.restrictTotalDegree σ K m) :
    ∃ f ∈ MvPolynomial.restrictTotalDegree σ K (m + s), MvPolynomial.diffOp p f = q := by
  induction m generalizing q with
  | zero =>
    have hq_deg : q.totalDegree = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.mem_restrictTotalDegree σ 0 q).mp hq)
    have hq_hom : q.IsHomogeneous 0 := by
      rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hq_deg]
      exact MvPolynomial.isHomogeneous_C σ (q.coeff 0)
    have hps_hom : (MvPolynomial.homogeneousComponent s p).IsHomogeneous s :=
      MvPolynomial.homogeneousComponent_isHomogeneous s p
    obtain ⟨fhat, hfhat_eq⟩ :=
      diffOpHomogeneousMap_surjective hps_hom hp.2 0 ⟨q, hq_hom⟩
    refine ⟨fhat.1, ?_, ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree, zero_add]
      exact fhat.2.totalDegree_le.trans (by omega)
    · have hsum_p : MvPolynomial.diffOp p fhat.1 =
          ∑ d ∈ Finset.range (p.totalDegree + 1),
            MvPolynomial.diffOp (MvPolynomial.homogeneousComponent d p) fhat.1 := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum, LinearMap.sum_apply]
      rw [hsum_p, Finset.sum_eq_single s]
      · exact congrArg Subtype.val hfhat_eq
      · intro d _ hds
        by_cases hlt : d < s
        · rw [hp.1 d hlt, map_zero, LinearMap.zero_apply]
        · exact MvPolynomial.diffOp_eq_zero_of_lt
            (MvPolynomial.homogeneousComponent_isHomogeneous d p) fhat.2 (by omega)
      · intro hnotmem
        exfalso
        rw [Finset.mem_range, not_lt] at hnotmem
        have hle := hp.le_totalDegree
        omega
  | succ m ih =>
    have hq_deg : q.totalDegree ≤ m + 1 :=
      (MvPolynomial.mem_restrictTotalDegree σ (m + 1) q).mp hq
    have hps_hom : (MvPolynomial.homogeneousComponent s p).IsHomogeneous s :=
      MvPolynomial.homogeneousComponent_isHomogeneous s p
    let q_top : MvPolynomial.homogeneousSubmodule σ K (m + 1) :=
      ⟨MvPolynomial.homogeneousComponent (m + 1) q,
        MvPolynomial.homogeneousComponent_isHomogeneous (m + 1) q⟩
    obtain ⟨fhat, hfhat_eq⟩ := diffOpHomogeneousMap_surjective hps_hom hp.2 (m + 1) q_top
    have hfhat_deg : fhat.1.totalDegree ≤ m + 1 + s :=
      fhat.2.totalDegree_le.trans (by omega)
    have hfhat_mem : fhat.1 ∈ MvPolynomial.restrictTotalDegree σ K (m + 1 + s) :=
      (MvPolynomial.mem_restrictTotalDegree σ (m + 1 + s) fhat.1).mpr hfhat_deg
    let r : MvPolynomial σ K := q - MvPolynomial.diffOp p fhat.1
    have hr_deg : r.totalDegree ≤ m := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      change d.degree ≤ m
      by_contra hlt
      push Not at hlt
      have hcomp_zero : MvPolynomial.homogeneousComponent d.degree r = 0 := by
        simp only [r, map_sub]
        by_cases heq : d.degree = m + 1
        · rw [heq, homogeneousComponent_diffOp_of_hasZeroOrderAtOrigin hp hfhat_mem]
          have hfhat_hom_shift : fhat.1.IsHomogeneous (m + 1 + s) :=
            Nat.add_comm s (m + 1) ▸ fhat.2
          have hfhat_val :
              MvPolynomial.diffOp (MvPolynomial.homogeneousComponent s p) fhat.1 =
                MvPolynomial.homogeneousComponent (m + 1) q :=
            congrArg Subtype.val hfhat_eq
          rw [MvPolynomial.homogeneousComponent_eq_self hfhat_hom_shift, hfhat_val, sub_self]
        · have hd_gt : m + 1 < d.degree := by omega
          rw [MvPolynomial.homogeneousComponent_eq_zero d.degree q (by omega),
            MvPolynomial.homogeneousComponent_eq_zero d.degree (MvPolynomial.diffOp p fhat.1) ?_,
            sub_zero]
          have hbound := diffOp_totalDegree_le_of_hasZeroOrderAtOrigin (f := fhat.1) hp
          omega
      have hcoeff := congr_arg (fun g ↦ g.coeff d) hcomp_zero
      simp only [MvPolynomial.coeff_homogeneousComponent, ↓reduceIte,
        AddMonoidAlgebra.coeff_zero] at hcoeff
      exact MvPolynomial.mem_support_iff.mp hd hcoeff
    obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := ih ((MvPolynomial.mem_restrictTotalDegree σ m r).mpr hr_deg)
    refine ⟨g₀ + fhat.1, ?_, ?_⟩
    · rw [MvPolynomial.mem_restrictTotalDegree]
      have hg₀_deg : g₀.totalDegree ≤ m + s :=
        (MvPolynomial.mem_restrictTotalDegree σ (m + s) g₀).mp hg₀_mem
      exact (MvPolynomial.totalDegree_add g₀ fhat.1).trans (max_le (by omega) hfhat_deg)
    · rw [map_add, hg₀_eq]
      simp [r]

/-- Assume `q ∈ Π_m` and the origin `O = (0, 0)` is an `s`-fold zero of `p ∈ Π` over a field `K`
of characteristic zero. Then the PDE `p(D) f = q` has a polynomial solution `f ∈ Π_{m+s}`. -/
theorem theorem_2_1 {K : Type*} [Field K] [CharZero K]
    {p q : MvPolynomial (Fin 2) K} {m s : ℕ}
    (hp : HasZeroOrderAtOrigin p s)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K m) :
    ∃ f ∈ MvPolynomial.restrictTotalDegree (Fin 2) K (m + s), MvPolynomial.diffOp p f = q :=
  theorem_3_1 hp hq

end MainSolvability

section SolutionDimensionAndCorollary

/-- Restriction of `p(D)` to a linear map `Π_k^{(d)} →ₗ[R] Π_{k - s}^{(d)}` when the origin `O`
is an `s`-fold zero of `p`. -/
noncomputable def diffOpRestrictTotalDegreeMap {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {s : ℕ} (hp : HasZeroOrderAtOrigin p s) (k : ℕ) :
    MvPolynomial.restrictTotalDegree σ R k →ₗ[R]
      MvPolynomial.restrictTotalDegree σ R (k - s) where
  toFun f :=
    ⟨MvPolynomial.diffOp p f.1, by
      rw [MvPolynomial.mem_restrictTotalDegree]
      have hdeg := diffOp_totalDegree_le_of_hasZeroOrderAtOrigin (f := f.1) hp
      have hf : f.1.totalDegree ≤ k := (MvPolynomial.mem_restrictTotalDegree σ k f.1).mp f.2
      omega⟩
  map_add' f g := Subtype.ext (map_add (MvPolynomial.diffOp p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (MvPolynomial.diffOp p) c f.1)

/-- Multivariate dimension formula for the homogeneous solution space
`{f ∈ Π_k^{(d)} | p(D) f = 0}` when `O` is an `s`-fold zero of `p`. -/
theorem finrank_ker_diffOpRestrictTotalDegreeMap {σ K : Type*} [Fintype σ] [Field K] [CharZero K]
    {p : MvPolynomial σ K} {s : ℕ} (hp : HasZeroOrderAtOrigin p s) (k : ℕ) :
    Module.finrank K (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k)) =
      if k < s then Nat.choose (k + Fintype.card σ) (Fintype.card σ)
      else Nat.choose (k + Fintype.card σ) (Fintype.card σ) -
        Nat.choose (k - s + Fintype.card σ) (Fintype.card σ) := by
  split_ifs with hlt
  · have hzero : diffOpRestrictTotalDegreeMap hp k = 0 := by
      refine LinearMap.ext fun f ↦ Subtype.ext ?_
      have hf : f.1.totalDegree < s :=
        lt_of_le_of_lt ((MvPolynomial.mem_restrictTotalDegree σ k f.1).mp f.2) hlt
      exact diffOp_eq_zero_of_hasZeroOrderAtOrigin_of_totalDegree_lt hp hf
    rw [hzero, LinearMap.ker_zero, finrank_top, TauCeti.finrank_restrictTotalDegree]
  · have hsurj : Function.Surjective (diffOpRestrictTotalDegreeMap hp k) := by
      rintro ⟨q, hq⟩
      obtain ⟨f, hf_mem, hf_eq⟩ := theorem_3_1 hp hq
      have hf_mem' : f ∈ MvPolynomial.restrictTotalDegree σ K k := by
        have hks : k - s + s = k := Nat.sub_add_cancel (by omega)
        rwa [hks] at hf_mem
      exact ⟨⟨f, hf_mem'⟩, Subtype.ext hf_eq⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (diffOpRestrictTotalDegreeMap hp k)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top,
      TauCeti.finrank_restrictTotalDegree, TauCeti.finrank_restrictTotalDegree] at hrk
    omega

private theorem two_mul_sum_min_succ_eq (k s : ℕ) :
    2 * (∑ i ∈ Finset.range (k + 1), min (i + 1) s) =
      if k < s then (k + 1) * (k + 2) else s * (2 * k - s + 3) := by
  induction k with
  | zero =>
    cases s with
    | zero => simp
    | succ s => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    by_cases hlt : k < s
    · rw [ite_eq_left hlt]
      by_cases hlt' : k + 1 < s
      · rw [ite_eq_left hlt', min_eq_left (by omega)]
        ring
      · rw [ite_eq_right hlt', min_eq_right (by omega)]
        have hs : s = k + 1 := by omega
        subst hs
        have hsub : 2 * (k + 1) - (k + 1) + 3 = k + 4 := by omega
        rw [hsub]
        ring
    · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ k + 1 < s), min_eq_right (by omega)]
      have hsub1 : 2 * (k + 1) - s + 3 = (2 * k - s + 3) + 2 := by omega
      rw [hsub1]
      ring

private theorem two_mul_choose_add_two (n : ℕ) :
    2 * Nat.choose (n + 2) 2 = (n + 1) * (n + 2) := by
  rw [Nat.choose_two_right]
  have hsub : n + 2 - 1 = n + 1 := by omega
  rw [hsub]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have h1 : (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
    rw [mul_comm (m + m + 1) (m + m + 2)]
    omega
  · have h1 : (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((m + 1) * (2 * m + 3)) := by ring
    rw [mul_comm (2 * m + 1 + 1) (2 * m + 1 + 2)]
    omega

/-- Closed-form evaluation of the partial sum `D_k = ∑_{i=0}^k min(i + 1, s)`. -/
theorem sum_min_succ_eq (k s : ℕ) :
    (∑ i ∈ Finset.range (k + 1), min (i + 1) s) =
      if k < s then (k + 1) * (k + 2) / 2 else s * (2 * k - s + 3) / 2 := by
  have h2 := two_mul_sum_min_succ_eq k s
  split_ifs at h2 with hlt
  · rw [ite_eq_left hlt]
    omega
  · rw [ite_eq_right hlt]
    omega

/-- Suppose that the origin `O = (0, 0)` is an `s`-fold zero of a bivariate polynomial `p`.
Then the homogeneous PDE `p(D) f = 0` has `D_k = ∑_{i=0}^k min(i + 1, s)` linearly independent
solutions in `Π_k` (equal to `(k + 1)(k + 2) / 2` for `k < s` and `s(2k - s + 3) / 2` for
`k ≥ s`). -/
theorem theorem_1_5 {K : Type*} [Field K] [CharZero K]
    {p : MvPolynomial (Fin 2) K} {s : ℕ} (hp : HasZeroOrderAtOrigin p s) (k : ℕ) :
    Module.finrank K (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k)) =
      ∑ i ∈ Finset.range (k + 1), min (i + 1) s := by
  suffices h2 : 2 * Module.finrank K (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k)) =
      2 * ∑ i ∈ Finset.range (k + 1), min (i + 1) s by
    omega
  rw [finrank_ker_diffOpRestrictTotalDegreeMap hp k, two_mul_sum_min_succ_eq]
  simp only [Fintype.card_fin]
  split_ifs with hlt
  · exact two_mul_choose_add_two k
  · have h2ks : 2 * k - s + 3 = (k - s) + k + 3 := by omega
    have hquad : (k + 1) * (k + 2) = (k - s + 1) * (k - s + 2) + s * ((k - s) + k + 3) := by
      zify [show s ≤ k by omega]
      ring
    rw [Nat.mul_sub, two_mul_choose_add_two k, two_mul_choose_add_two (k - s), h2ks, hquad,
      Nat.add_sub_cancel_left]

/-- Assume the origin `O = (0, 0)` is an `s`-fold zero of `p`, `q ∈ Π_m`, and `k ≥ m + s`. Then:
1. `q ∈ Π_{k - s}` and the solutions of `p(D) f = q` belonging to `Π_k` form a nonempty affine
   subspace of dimension `σ = s(2k - s + 3) / 2`.
2. There exist a particular solution `f₀ ∈ Π_{m+s}` and a linearly independent family of `σ`
   homogeneous solutions `f_hom : Fin σ → Π_k` (`p(D) (f_hom i) = 0`) such that every solution
   `f ∈ Π_k` of `p(D) f = q` has the form `f = f₀ + ∑ i, c i • f_hom i`. -/
theorem corollary_2_2 {K : Type*} [Field K] [CharZero K]
    {p q : MvPolynomial (Fin 2) K} {m s k : ℕ}
    (hp : HasZeroOrderAtOrigin p s)
    (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K m)
    (hk : m + s ≤ k) :
    ∃ (hq' : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K (k - s)),
      ((solutionAffineSubspace (diffOpRestrictTotalDegreeMap hp k) ⟨q, hq'⟩ :
        Set (MvPolynomial.restrictTotalDegree (Fin 2) K k)).Nonempty) ∧
      Module.finrank K
        (solutionAffineSubspace (diffOpRestrictTotalDegreeMap hp k) ⟨q, hq'⟩).direction =
          s * (2 * k - s + 3) / 2 ∧
      ∃ (f₀ : MvPolynomial.restrictTotalDegree (Fin 2) K (m + s))
        (f_hom : Fin (s * (2 * k - s + 3) / 2) → MvPolynomial.restrictTotalDegree (Fin 2) K k),
        MvPolynomial.diffOp p f₀.1 = q ∧
        LinearIndependent K f_hom ∧
        (∀ i, MvPolynomial.diffOp p (f_hom i).1 = 0) ∧
        ∀ f ∈ MvPolynomial.restrictTotalDegree (Fin 2) K k,
          MvPolynomial.diffOp p f = q →
            ∃ c : Fin (s * (2 * k - s + 3) / 2) → K,
              f = f₀.1 + ∑ i, c i • (f_hom i).1 := by
  have hq_deg : q.totalDegree ≤ m := (MvPolynomial.mem_restrictTotalDegree (Fin 2) m q).mp hq
  have hq' : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) K (k - s) :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) (k - s) q).mpr (by omega)
  obtain ⟨f₀_poly, hf₀_mem, hf₀_eq⟩ := theorem_2_1 hp hq
  have hf₀_deg : f₀_poly.totalDegree ≤ m + s :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 2) (m + s) f₀_poly).mp hf₀_mem
  let f₀_k : MvPolynomial.restrictTotalDegree (Fin 2) K k :=
    ⟨f₀_poly, (MvPolynomial.mem_restrictTotalDegree (Fin 2) k f₀_poly).mpr (by omega)⟩
  have hf₀_map : diffOpRestrictTotalDegreeMap hp k f₀_k = ⟨q, hq'⟩ := Subtype.ext hf₀_eq
  have hdim : Module.finrank K (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k)) =
      s * (2 * k - s + 3) / 2 := by
    rw [theorem_1_5 hp k, sum_min_succ_eq, ite_eq_right (by omega)]
  let b : Module.Basis (Fin (s * (2 * k - s + 3) / 2)) K
      (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k)) :=
    (Module.finBasis K (LinearMap.ker (diffOpRestrictTotalDegreeMap hp k))).reindex
      (finCongr hdim)
  refine ⟨hq', ⟨f₀_k, hf₀_map⟩, ?_, ⟨f₀_poly, hf₀_mem⟩, fun i ↦ (b i).1, hf₀_eq, ?_, ?_, ?_⟩
  · rw [direction_solutionAffineSubspace hf₀_map, hdim]
  · exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  · intro i
    exact congrArg Subtype.val ((LinearMap.mem_ker).mp (b i).2)
  · intro f hf_mem hf_eq
    let diff : LinearMap.ker (diffOpRestrictTotalDegreeMap hp k) :=
      ⟨⟨f, hf_mem⟩ - f₀_k, by
        rw [LinearMap.mem_ker, map_sub, hf₀_map, sub_eq_zero]
        exact Subtype.ext hf_eq⟩
    refine ⟨fun i ↦ b.repr diff i, ?_⟩
    have hrepr := b.sum_repr diff
    have hval := congrArg (fun u : LinearMap.ker (diffOpRestrictTotalDegreeMap hp k) ↦ u.1.1) hrepr
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    change (∑ i, b.repr diff i • (b i).1.1) = f - f₀_poly at hval
    exact eq_add_of_sub_eq' hval.symm

/-- For `p(x, y) = x` (`s = 1`), `q(x, y) = 0` (`m = 0`), and `k = 1 ≥ m + s` over `ℚ`, the
affine space of solutions to `∂f/∂x = 0` in `Π_1 = span{1, x, y}` has dimension `2`, which
strictly exceeds the printed formula `s(2k - s + 1) / 2 = 1` in Corollary 2.2 (line 143 of
`main.tex`). -/
theorem corollary_2_2_counterexample :
    let p : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let q : MvPolynomial (Fin 2) ℚ := 0
    ∃ (hp : HasZeroOrderAtOrigin p 1)
      (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℚ (1 - 1)),
      Module.finrank ℚ
        (solutionAffineSubspace (diffOpRestrictTotalDegreeMap hp 1) ⟨q, hq⟩).direction = 2 ∧
      Module.finrank ℚ
        (solutionAffineSubspace (diffOpRestrictTotalDegreeMap hp 1) ⟨q, hq⟩).direction ≠
          1 * (2 * 1 - 1 + 1) / 2 := by
  intro p q
  have hp : HasZeroOrderAtOrigin p 1 := by
    refine HasZeroOrderAtOrigin.of_isHomogeneous (MvPolynomial.isHomogeneous_X ℚ 0) ?_
    exact MvPolynomial.X_ne_zero 0
  have hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℚ (1 - 1) := zero_mem _
  obtain ⟨_, _, hdim, _⟩ := corollary_2_2 (m := 0) (s := 1) (k := 1) hp (zero_mem _) (by omega)
  refine ⟨hp, hq, hdim, ?_⟩
  rw [hdim]
  decide

/-- Non-degenerate intended-domain witness satisfying the joint hypotheses of `theorem_3_1`,
`theorem_2_1`, `theorem_1_5`, `corollary_2_2`, and `proposition_3_2`: for
`p(x, y) = x^2 + y^2 + x^3` (non-homogeneous with `2`-fold zero at the origin) and
`q(x, y) = x + 1 ∈ Π_1` over `ℚ`, all hypotheses hold and the solution space in `Π_3` is a
nonempty affine subspace of dimension `2 * (2 * 3 - 2 + 3) / 2 = 7`. -/
theorem main_results_non_vacuous :
    let p : MvPolynomial (Fin 2) ℚ :=
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ 3
    let q : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + 1
    HasZeroOrderAtOrigin p 2 ∧
      q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℚ 1 ∧
      ∃ f ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℚ 3, MvPolynomial.diffOp p f = q := by
  intro p q
  have hp_ord : HasZeroOrderAtOrigin p 2 := by
    have hX02 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 2
    have hX12 : ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (1 : Fin 2)).pow 2
    have hX03 : ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ 3).IsHomogeneous 3 := by
      simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2)).pow 3
    have hcomp : ∀ k : ℕ, MvPolynomial.homogeneousComponent k p =
        (if k = 2 then MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 else 0) +
        (if k = 3 then MvPolynomial.X 0 ^ 3 else 0) := by
      intro k
      simp only [p, map_add, MvPolynomial.homogeneousComponent_of_mem (hX02.add hX12),
        MvPolynomial.homogeneousComponent_of_mem hX03]
    refine ⟨fun k hk ↦ ?_, ?_⟩
    · rw [hcomp k, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    · rw [hcomp 2, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      intro hzero
      have hc := congr_arg (fun r : MvPolynomial (Fin 2) ℚ ↦ r.coeff (Finsupp.single 0 2)) hzero
      have hne : (Finsupp.single (1 : Fin 2) 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
        intro heq
        have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        simp at h0
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, hne] at hc
  have hq_mem : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℚ 1 := by
    rw [MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [MvPolynomial.totalDegree_X]
    · simp
  exact ⟨hp_ord, hq_mem, theorem_2_1 (m := 1) (s := 2) hp_ord hq_mem⟩

end SolutionDimensionAndCorollary

end Papers.arxiv_2106_00272
