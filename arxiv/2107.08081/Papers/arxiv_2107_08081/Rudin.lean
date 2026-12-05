module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_08081.SphereMonomials

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Rudin's Theorem on Homogeneous Polynomial Maps and Unitary Irreducibility (§1.5)

This file formalizes the second half of §1.5 of Mustapha Raïs's preprint
*Discriminants et sommes de carrés* (`arXiv:2107.08081v1`), building on
`Papers.arxiv_2107_08081.SphereMonomials`:

1. **Rudin's Theorem** (`rudin_card_eq`, `rudin_empty_of_ne`, `mem_rudinClass_iff_orthonormal`,
   `rudinClass_nonempty_of_eq`, `finrank_homogeneousSubmodule_complex_eq_choose`): the class
   $W(k, n, p)$ of linearly independent complex homogeneous degree-$k$ polynomial tuples
   $(g_1, \dots, g_p)$ with $(\sum_i |z_i|^2)^k = \sum_j |g_j(z)|^2$ is empty when
   $p \ne N = \dim P(k, n) = \binom{n+k-1}{k}$, and for $p = N$ consists precisely of those tuples
   for which $(\sqrt{N} g_1, \dots, \sqrt{N} g_N)$ is an orthonormal basis of $P(k, n)$ in
   $L^2(\Sigma)$.
2. **Monomial decompositions** on $\mathbb{C}^n$ (`norm_sq_sum_pow_eq_sum_monomial`) and on
   $\mathbb{R}^n$ (`real_norm_sq_sum_pow_eq_sum_monomial`).
3. **Irreducibility of the natural $U(n)$-action on $P(k, n)$**
   (`unitary_irreducible_homogeneousSubmodule`).

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_08081

open MeasureTheory Metric Set BigOperators
open scoped ComplexOrder InnerProductSpace Matrix

private lemma coeff_sub_eq {σ R : Type*} [CommRing R] (p q : MvPolynomial σ R) (s : σ →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := by
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]

section RudinTheorem

/-- Rudin's class $W(k, n, p)$ (§1.5): tuples `g : Fin p → P(k, n)` of linearly independent
complex homogeneous polynomials of degree $k$ in $n$ variables satisfying
`(\sum_{i=1}^n |z_i|^2)^k = \sum_{j=1}^p |g_j(z)|^2` for all $z \in \mathbb{C}^n$. -/
def RudinClass (k n p : ℕ) :
    Set (Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
  {g | LinearIndependent ℂ g ∧
    ∀ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) ^ k = ∑ j : Fin p, ‖MvPolynomial.eval z (g j).1‖ ^ 2}

theorem mem_rudinClass_iff {k n p : ℕ}
    {g : Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k} :
    g ∈ RudinClass k n p ↔
      LinearIndependent ℂ g ∧
      ∀ z : Fin n → ℂ,
        (∑ i : Fin n, ‖z i‖ ^ 2) ^ k = ∑ j : Fin p, ‖MvPolynomial.eval z (g j).1‖ ^ 2 :=
  Iff.rfl

/-- Exact dimension formula for `P(k, n)` over `ℂ`: `dim P(k, n) = (n + k - 1).choose k`. -/
theorem finrank_homogeneousSubmodule_complex_eq_choose (n k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) =
      (n + k - 1).choose k := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]

private lemma finrank_homogeneousSubmodule_complex_pos {n k : ℕ} (hn : 1 ≤ n) :
    0 < Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) := by
  rw [finrank_homogeneousSubmodule_complex_eq_choose]
  exact Nat.choose_pos (by omega)

/-- A polynomial in `ℂ[u₁,…,uₙ, v₁,…,vₙ]` vanishing on `{(conj z, z) : z ∈ ℂⁿ}` is zero. -/
private lemma mvPoly_eq_zero_of_eval_conj_self {n : ℕ}
    (Q : MvPolynomial (Fin n ⊕ Fin n) ℂ)
    (hQ : ∀ z : Fin n → ℂ, MvPolynomial.eval (Sum.elim (star z) z) Q = 0) : Q = 0 := by
  let φ : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval (Sum.elim
      (fun i ↦ MvPolynomial.X (Sum.inl i) - MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i))
      (fun i ↦ MvPolynomial.X (Sum.inl i) + MvPolynomial.C Complex.I * MvPolynomial.X (Sum.inr i)))
  let ψ : MvPolynomial (Fin n ⊕ Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.aeval (Sum.elim
      (fun i ↦ MvPolynomial.C (2⁻¹ : ℂ) *
        (MvPolynomial.X (Sum.inl i) + MvPolynomial.X (Sum.inr i)))
      (fun i ↦ MvPolynomial.C ((2 * Complex.I)⁻¹ : ℂ) *
        (MvPolynomial.X (Sum.inr i) - MvPolynomial.X (Sum.inl i))))
  have hψφ : ψ.comp φ = AlgHom.id ℂ _ := by
    refine MvPolynomial.algHom_ext fun idx ↦ ?_
    have hI2 : (Complex.I : ℂ) * (2 * Complex.I)⁻¹ = (2⁻¹ : ℂ) := by
      field_simp [Complex.I_ne_zero]
    have h2inv : (MvPolynomial.C (2⁻¹ : ℂ) : MvPolynomial (Fin n ⊕ Fin n) ℂ) +
        MvPolynomial.C (2⁻¹ : ℂ) = 1 := by
      rw [← map_add]; norm_num
    rcases idx with i | i
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X, Sum.elim_inl,
        map_sub, map_mul]
      rw [show ψ (MvPolynomial.C Complex.I) = MvPolynomial.C Complex.I from ψ.commutes Complex.I]
      simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [← mul_assoc, ← map_mul, hI2]
      linear_combination MvPolynomial.X (Sum.inl i) * h2inv
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, MvPolynomial.aeval_X, Sum.elim_inr,
        map_add, map_mul]
      rw [show ψ (MvPolynomial.C Complex.I) = MvPolynomial.C Complex.I from ψ.commutes Complex.I]
      simp only [ψ, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr]
      rw [← mul_assoc, ← map_mul, hI2]
      linear_combination MvPolynomial.X (Sum.inr i) * h2inv
  have hφQ_real (x : Fin n ⊕ Fin n → ℝ) :
      MvPolynomial.eval (fun idx ↦ (x idx : ℂ)) (φ Q) = 0 := by
    let z : Fin n → ℂ := fun i ↦ (x (Sum.inl i) : ℂ) + Complex.I * (x (Sum.inr i) : ℂ)
    have heval : MvPolynomial.eval (fun idx ↦ (x idx : ℂ)) (φ Q) =
        MvPolynomial.eval (Sum.elim (star z) z) Q := by
      change ((MvPolynomial.aeval (fun idx ↦ (x idx : ℂ))).comp φ) Q =
        MvPolynomial.aeval (Sum.elim (star z) z) Q
      congr 1
      refine MvPolynomial.algHom_ext fun idx ↦ ?_
      rcases idx with i | i
      · simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, Sum.elim_inl, map_sub, map_mul,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, z, Pi.star_apply,
          Complex.star_def, map_add, Complex.conj_ofReal, Complex.conj_I]
        ring
      · simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X, Sum.elim_inr, map_add, map_mul,
          MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply, z]
    rw [heval, hQ z]
  have hreal_zero (P : MvPolynomial (Fin n ⊕ Fin n) ℂ)
      (hP : ∀ x : Fin n ⊕ Fin n → ℝ, MvPolynomial.eval (fun idx ↦ (x idx : ℂ)) P = 0) : P = 0 := by
    let Pre : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).re
    let Pim : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
      ∑ m ∈ P.support, MvPolynomial.monomial m (P.coeff m).im
    have hdecomp (x : Fin n ⊕ Fin n → ℝ) :
        MvPolynomial.eval (fun idx ↦ (x idx : ℂ)) P =
          (MvPolynomial.eval x Pre : ℂ) + Complex.I * (MvPolynomial.eval x Pim : ℂ) := by
      conv_lhs => rw [P.as_sum]
      simp only [Pre, Pim, map_sum, MvPolynomial.eval_monomial, Complex.ofReal_sum,
        Complex.ofReal_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hprod : (m.prod fun idx e ↦ (x idx : ℂ) ^ e) =
          ((m.prod fun idx e ↦ x idx ^ e : ℝ) : ℂ) := by
        simp only [Finsupp.prod, Complex.ofReal_prod, Complex.ofReal_pow]
      rw [hprod]
      calc P.coeff m * ↑(m.prod fun idx e ↦ x idx ^ e)
          = ((P.coeff m).re + (P.coeff m).im * Complex.I) *
              ↑(m.prod fun idx e ↦ x idx ^ e) := by rw [Complex.re_add_im]
        _ = ↑(P.coeff m).re * ↑(m.prod fun idx e ↦ x idx ^ e) +
              Complex.I * (↑(P.coeff m).im * ↑(m.prod fun idx e ↦ x idx ^ e)) := by ring
    have hPre0 : Pre = 0 := MvPolynomial.funext fun x ↦ by
      have := congrArg Complex.re ((hdecomp x).symm.trans (hP x)); simpa using this
    have hPim0 : Pim = 0 := MvPolynomial.funext fun x ↦ by
      have := congrArg Complex.im ((hdecomp x).symm.trans (hP x)); simpa using this
    ext m
    have hcre : (P.coeff m).re = 0 := by
      have h1 := congrArg (fun q : MvPolynomial (Fin n ⊕ Fin n) ℝ ↦ q.coeff m) hPre0
      simp only [Pre, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero] at h1
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
          (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; exact h1
      · rw [MvPolynomial.notMem_support_iff.mp hm, Complex.zero_re]
    have hcim : (P.coeff m).im = 0 := by
      have h1 := congrArg (fun q : MvPolynomial (Fin n ⊕ Fin n) ℝ ↦ q.coeff m) hPim0
      simp only [Pim, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
        AddMonoidAlgebra.coeff_zero] at h1
      by_cases hm : m ∈ P.support
      · rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hne)
          (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1; exact h1
      · rw [MvPolynomial.notMem_support_iff.mp hm, Complex.zero_im]
    exact Complex.ext hcre hcim
  have hQ0 : ψ (φ Q) = 0 := by rw [hreal_zero (φ Q) hφQ_real, map_zero]
  simpa [← AlgHom.comp_apply, hψφ] using hQ0

private lemma coeff_rename_inl_mul_rename_inr {n : ℕ}
    (r s : MvPolynomial (Fin n) ℂ) (α β : Fin n →₀ ℕ) :
    (MvPolynomial.rename Sum.inl r * MvPolynomial.rename Sum.inr s).coeff
      (Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β) =
      r.coeff α * s.coeff β := by
  have hmap_inl_inl (u : Fin n →₀ ℕ) (i : Fin n) :
      (Finsupp.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) u) (Sum.inl i) = u i := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    by_cases hi : i ∈ u.support
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (fun h ↦ absurd hi h)]
      simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        simp [hki]]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  have hmap_inl_inr (u : Fin n →₀ ℕ) (i : Fin n) :
      (Finsupp.mapDomain (Sum.inl : Fin n → Fin n ⊕ Fin n) u) (Sum.inr i) = 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hmap_inr_inr (u : Fin n →₀ ℕ) (i : Fin n) :
      (Finsupp.mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) u) (Sum.inr i) = u i := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    by_cases hi : i ∈ u.support
    · rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [Ne.symm hki]) (fun h ↦ absurd hi h)]
      simp
    · rw [Finset.sum_eq_zero fun k hk ↦ by
        have hki : k ≠ i := fun h ↦ hi (h ▸ hk)
        simp [hki]]
      exact (Finsupp.notMem_support_iff.mp hi).symm
  have hmap_inr_inl (u : Fin n →₀ ℕ) (i : Fin n) :
      (Finsupp.mapDomain (Sum.inr : Fin n → Fin n ⊕ Fin n) u) (Sum.inl i) = 0 := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp
  have hzero_inr (a : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) (hi : a (Sum.inr i) ≠ 0) :
      (MvPolynomial.rename Sum.inl r).coeff a = 0 := by
    rw [r.as_sum, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hval := congrArg (fun f : Fin n ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i)) heq
    rw [hmap_inl_inr] at hval
    exact absurd hval.symm hi
  have hzero_inl (b : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) (hi : b (Sum.inl i) ≠ 0) :
      (MvPolynomial.rename Sum.inr s).coeff b = 0 := by
    rw [s.as_sum, map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro heq
    have hval := congrArg (fun f : Fin n ⊕ Fin n →₀ ℕ ↦ f (Sum.inl i)) heq
    rw [hmap_inr_inl] at hval
    exact absurd hval.symm hi
  rw [MvPolynomial.coeff_mul,
    Finset.sum_eq_single (Finsupp.mapDomain Sum.inl α, Finsupp.mapDomain Sum.inr β)]
  · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
      MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha_inr : ∃ i : Fin n, a (Sum.inr i) ≠ 0
    · obtain ⟨i, hi⟩ := ha_inr; rw [hzero_inr a i hi, zero_mul]
    · by_cases hb_inl : ∃ i : Fin n, b (Sum.inl i) ≠ 0
      · obtain ⟨i, hi⟩ := hb_inl; rw [hzero_inl b i hi, mul_zero]
      · exfalso
        push Not at ha_inr hb_inl
        apply hne
        refine Prod.ext (Finsupp.ext fun idx ↦ ?_) (Finsupp.ext fun idx ↦ ?_)
        · dsimp only
          rcases idx with i | i
          · have h1 := congrArg (fun f : Fin n ⊕ Fin n →₀ ℕ ↦ f (Sum.inl i)) hab
            simp only [Finsupp.coe_add, Pi.add_apply, hb_inl i, add_zero,
              hmap_inl_inl, hmap_inr_inl] at h1
            rw [hmap_inl_inl, h1]
          · rw [ha_inr i, hmap_inl_inr]
        · dsimp only
          rcases idx with i | i
          · rw [hb_inl i, hmap_inr_inl]
          · have h1 := congrArg (fun f : Fin n ⊕ Fin n →₀ ℕ ↦ f (Sum.inr i)) hab
            simp only [Finsupp.coe_add, Pi.add_apply, ha_inr i, zero_add,
              hmap_inr_inr, hmap_inl_inr] at h1
            rw [hmap_inr_inr, h1]
  · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)

/-- Coefficient extraction from a Hermitian norm-squared identity on `ℂⁿ`. -/
private lemma coeff_hermitian_eq_of_sum_norm_sq_eq {n k p : ℕ}
    (g : Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)
    (w : HomogIdx n k → ℝ)
    (h : ∀ z : Fin n → ℂ,
      ∑ j : Fin p, ‖MvPolynomial.eval z (g j).1‖ ^ 2 =
        ∑ α : HomogIdx n k,
          w α * ‖MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))‖ ^ 2) :
    ∀ α β : HomogIdx n k,
      ∑ j : Fin p, starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 =
        if α = β then (w α : ℂ) else 0 := by
  let inlMap : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.rename Sum.inl
  let inrMap : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    MvPolynomial.rename Sum.inr
  let Q : MvPolynomial (Fin n ⊕ Fin n) ℂ :=
    (∑ j : Fin p, inlMap (MvPolynomial.map (starRingEnd ℂ) (g j).1) * inrMap (g j).1) -
    (∑ α : HomogIdx n k, MvPolynomial.C (w α : ℂ) *
      inlMap (MvPolynomial.monomial α.1 1) * inrMap (MvPolynomial.monomial α.1 1))
  have hQ0 : Q = 0 := mvPoly_eq_zero_of_eval_conj_self Q fun z ↦ by
    have heval_conj (r : MvPolynomial (Fin n) ℂ) :
        MvPolynomial.eval (star z) (MvPolynomial.map (starRingEnd ℂ) r) =
          starRingEnd ℂ (MvPolynomial.eval z r) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      conv_rhs => rw [MvPolynomial.eval_eq']
      simp [map_sum, map_mul, map_prod, map_pow]
    simp only [Q, map_sub, map_sum, map_mul, MvPolynomial.eval_C, inlMap, inrMap,
      MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl, Sum.elim_inr, heval_conj]
    have hlhs : ∑ j : Fin p,
        starRingEnd ℂ (MvPolynomial.eval z (g j).1) * MvPolynomial.eval z (g j).1 =
        ((∑ j : Fin p, ‖MvPolynomial.eval z (g j).1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_pow]
      exact Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' _
    have hrhs : ∑ α : HomogIdx n k,
        (w α : ℂ) * MvPolynomial.eval (star z) (MvPolynomial.monomial α.1 (1 : ℂ)) *
          MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ)) =
        ((∑ α : HomogIdx n k,
          w α * ‖MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hstar : MvPolynomial.eval (star z) (MvPolynomial.monomial α.1 (1 : ℂ)) =
          starRingEnd ℂ (MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))) := by
        simpa [MvPolynomial.map_monomial] using heval_conj (MvPolynomial.monomial α.1 (1 : ℂ))
      rw [hstar, mul_assoc, Complex.conj_mul']
    rw [hlhs, hrhs, h z, sub_self]
  intro α β
  let m : Fin n ⊕ Fin n →₀ ℕ := Finsupp.mapDomain Sum.inl α.1 + Finsupp.mapDomain Sum.inr β.1
  have hQm : Q.coeff m = 0 := by rw [hQ0]; rfl
  have hQsub : Q.coeff m =
      (∑ j : Fin p,
        (inlMap (MvPolynomial.map (starRingEnd ℂ) (g j).1) * inrMap (g j).1).coeff m) -
      (∑ γ : HomogIdx n k,
        (MvPolynomial.C (w γ : ℂ) * inlMap (MvPolynomial.monomial γ.1 1) *
          inrMap (MvPolynomial.monomial γ.1 1)).coeff m) := by
    rw [show Q = _ from rfl, coeff_sub_eq, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  rw [hQsub] at hQm
  have hlhs_m : ∑ j : Fin p,
      (inlMap (MvPolynomial.map (starRingEnd ℂ) (g j).1) * inrMap (g j).1).coeff m =
      ∑ j : Fin p, starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_map]
  have hrhs_m : ∑ γ : HomogIdx n k,
      (MvPolynomial.C (w γ : ℂ) * inlMap (MvPolynomial.monomial γ.1 1) *
        inrMap (MvPolynomial.monomial γ.1 1)).coeff m =
      if α = β then (w α : ℂ) else 0 := by
    have hterm (γ : HomogIdx n k) :
        (MvPolynomial.C (w γ : ℂ) * inlMap (MvPolynomial.monomial γ.1 1) *
          inrMap (MvPolynomial.monomial γ.1 1)).coeff m =
        (w γ : ℂ) * ((if γ = α then 1 else 0) * (if γ = β then 1 else 0)) := by
      rw [mul_assoc, MvPolynomial.coeff_C_mul, coeff_rename_inl_mul_rename_inr,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      simp [Subtype.ext_iff]
    simp_rw [hterm]
    by_cases hαβ : α = β
    · subst hαβ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single α]
      · simp
      · intro γ _ hγα; simp [hγα]
      · exact fun h ↦ absurd (Finset.mem_univ α) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
      refine Finset.sum_eq_zero fun γ _ ↦ ?_
      by_cases hγα : γ = α
      · subst hγα; simp [hαβ]
      · simp [hγα]
  rw [hlhs_m, hrhs_m] at hQm
  exact sub_eq_zero.mp hQm

/-- Exact multinomial expansion of `(∑ i, ‖z i‖^2)^k` in terms of `c_α^2 / N`. -/
theorem norm_sq_sum_pow_eq_sum_monomial {n k : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) :
    (∑ i : Fin n, ‖z i‖ ^ 2) ^ k =
      ((Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) : ℝ))⁻¹ *
        ∑ α : HomogIdx n k,
          monomialSphereNormConst n k α ^ 2 *
            ‖MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))‖ ^ 2 := by
  set N := Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) with hN_def
  have hN_eq : N = (n + k - 1).choose k := finrank_homogeneousSubmodule_complex_eq_choose n k
  have hN_fac : (N : ℝ) * (k.factorial * (n - 1).factorial : ℝ) = ((n - 1 + k).factorial : ℝ) := by
    have hnat : N * (k.factorial * (n - 1).factorial) = (n - 1 + k).factorial := by
      rw [hN_eq, show n + k - 1 = n - 1 + k by omega]
      have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 + k by omega)
      rw [show n - 1 + k - k = n - 1 by omega] at hch
      simpa [mul_assoc] using hch
    exact_mod_cast hnat
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (hN_def ▸ finrank_homogeneousSubmodule_complex_pos hn)
  have hcoeff (α : HomogIdx n k) :
      (N : ℝ)⁻¹ * monomialSphereNormConst n k α ^ 2 =
        (Nat.multinomial Finset.univ (fun i : Fin n ↦ α.1 i) : ℝ) := by
    rw [monomialSphereNormConst_sq]
    have hmspec : (∏ i : Fin n, (α.1 i).factorial : ℝ) *
        (Nat.multinomial Finset.univ (fun i : Fin n ↦ α.1 i) : ℝ) = (k.factorial : ℝ) := by
      have hnat := Nat.multinomial_spec Finset.univ (fun i : Fin n ↦ α.1 i)
      have hsum : ∑ i : Fin n, α.1 i = k := by simpa [Finsupp.degree_eq_sum] using α.2
      rw [hsum] at hnat; exact_mod_cast hnat
    have hprod_ne : (∏ i : Fin n, ((α.1 i).factorial : ℝ)) ≠ 0 := by positivity
    have hnfac_ne : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast; rw [← hN_fac]; field_simp [hN_pos.ne', hprod_ne, hnfac_ne]; linarith [hmspec]
  rw [Finset.mul_sum]
  have hrhs_eq : ∑ α : HomogIdx n k,
      (N : ℝ)⁻¹ * (monomialSphereNormConst n k α ^ 2 *
        ‖MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))‖ ^ 2) =
      ∑ α : HomogIdx n k,
        (Nat.multinomial Finset.univ (fun i : Fin n ↦ α.1 i) : ℝ) *
          ∏ i : Fin n, (‖z i‖ ^ 2) ^ α.1 i := by
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← mul_assoc, hcoeff α]; congr 1
    rw [MvPolynomial.eval_monomial, one_mul,
      Finsupp.prod_of_support_subset α.1 (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
      norm_prod, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm 2]
  rw [hrhs_eq, Finset.sum_pow_eq_sum_piAntidiag]
  refine Finset.sum_bij (fun f hf ↦ ⟨Finsupp.equivFunOnFinite.symm f, by
      rw [Finset.mem_piAntidiag] at hf; simpa [Finsupp.degree_eq_sum] using hf.1⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun f₁ _ f₂ _ heq ↦ Finsupp.equivFunOnFinite.symm.injective (congrArg Subtype.val heq))
    (fun α _ ↦ ⟨fun i ↦ α.1 i, Finset.mem_piAntidiag.mpr ⟨by
        simpa [Finsupp.degree_eq_sum] using α.2, fun i _ ↦ Finset.mem_univ i⟩,
      Subtype.ext (by ext i; rfl)⟩)
    (fun _ _ ↦ rfl)

/-- Real specialization (§1.5):
`(1 / N) * ∑_{|α|=k} c_α² * (x^α)² = (∑ x_i²)^k` for all `x ∈ ℝⁿ`. -/
theorem real_norm_sq_sum_pow_eq_sum_monomial {n k : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    (∑ i : Fin n, x i ^ 2) ^ k =
      ((Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) : ℝ))⁻¹ *
        ∑ α : HomogIdx n k,
          monomialSphereNormConst n k α ^ 2 *
            (MvPolynomial.eval x (MvPolynomial.monomial α.1 (1 : ℝ))) ^ 2 := by
  have h := norm_sq_sum_pow_eq_sum_monomial (k := k) hn (fun i ↦ (x i : ℂ))
  have hlhs : ∑ i : Fin n, ‖(x i : ℂ)‖ ^ 2 = ∑ i : Fin n, x i ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs] at h; rw [h]; congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_; congr 1
  have heval : MvPolynomial.eval (fun i ↦ (x i : ℂ)) (MvPolynomial.monomial α.1 (1 : ℂ)) =
      ((MvPolynomial.eval x (MvPolynomial.monomial α.1 (1 : ℝ)) : ℝ) : ℂ) := by
    simp only [MvPolynomial.eval_monomial, one_mul, Finsupp.prod, Complex.ofReal_prod,
      Complex.ofReal_pow]
  rw [heval, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Rudin's Theorem (dimension / emptiness part, §1.5)**:
If `g ∈ RudinClass k n p` (for `1 ≤ n`), then `p = N = dim P(k, n)`. -/
theorem rudin_card_eq {k n p : ℕ} (hn : 1 ≤ n)
    {g : Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k}
    (hg : g ∈ RudinClass k n p) :
    p = Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) := by
  set N := Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) with hN_def
  have hle : p ≤ N := by
    calc p = Fintype.card (Fin p) := (Fintype.card_fin p).symm
      _ = Module.finrank ℂ (Submodule.span ℂ (Set.range g)) := (finrank_span_eq_card hg.1).symm
      _ ≤ N := Submodule.finrank_le _
  have hcard_idx : Fintype.card (HomogIdx n k) = N := card_homogIdx n k
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (hN_def ▸ finrank_homogeneousSubmodule_complex_pos hn)
  let w : HomogIdx n k → ℝ := fun α ↦ (N : ℝ)⁻¹ * monomialSphereNormConst n k α ^ 2
  have hsum (z : Fin n → ℂ) :
      ∑ j : Fin p, ‖MvPolynomial.eval z (g j).1‖ ^ 2 =
        ∑ α : HomogIdx n k,
          w α * ‖MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))‖ ^ 2 := by
    rw [← hg.2 z, norm_sq_sum_pow_eq_sum_monomial hn z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [w, hN_def, mul_assoc]
  have hherm := coeff_hermitian_eq_of_sum_norm_sq_eq g w hsum
  let M : Matrix (Fin p) (HomogIdx n k) ℂ :=
    Matrix.of fun j α ↦ ((Real.sqrt (w α) : ℝ) : ℂ)⁻¹ * (g j).1.coeff α.1
  have hMHM : Mᴴ * M = 1 := by
    ext α β
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hprod : ∑ j : Fin p, Mᴴ α j * M j β =
        (((Real.sqrt (w α) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (w β) : ℝ) : ℂ)⁻¹) *
          ∑ j : Fin p, starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Matrix.conjTranspose_apply, M, Matrix.of_apply, star_mul, star_inv₀,
        Complex.star_def, Complex.conj_ofReal]
      ring
    rw [hprod, hherm α β]
    by_cases hαβ : α = β
    · subst hαβ
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hwpos : 0 < w α :=
        mul_pos (inv_pos.mpr hN_pos) (sq_pos_of_pos (monomialSphereNormConst_pos n k α))
      have hsq : ((Real.sqrt (w α) : ℝ) : ℂ) * ((Real.sqrt (w α) : ℝ) : ℂ) = (w α : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hwpos.le]
      have hne : ((Real.sqrt (w α) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hwpos).ne'
      rw [← hsq]; field_simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ, ite_eq_right_iff.mpr fun h ↦ absurd h hαβ,
        mul_zero]
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    intro u v huv
    have h1 := congrArg (Matrix.mulVecLin Mᴴ) huv
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMHM] using h1
  have hge : N ≤ p := by
    have hfr := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi, hcard_idx] using hfr
  omega

/-- **Rudin's Theorem (emptiness for `p ≠ N`, §1.5)**:
`RudinClass k n p = ∅` whenever `1 ≤ n` and `p ≠ dim P(k, n)`. -/
theorem rudin_empty_of_ne {k n p : ℕ} (hn : 1 ≤ n)
    (hne : p ≠ Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) :
    RudinClass k n p = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ hg ↦ hne (rudin_card_eq hn hg)

/-- **Rudin's Theorem (orthonormal basis characterization, §1.5)**:
For `1 ≤ n` and `N = dim P(k, n)`, a tuple `g : Fin N → P(k, n)` belongs to `RudinClass k n N`
if and only if `(fun j ↦ (Real.sqrt N : ℂ) • g j)` is orthonormal for `sphereL2Inner`
(and hence an orthonormal basis of `P(k, n)`). -/
theorem mem_rudinClass_iff_orthonormal {k n : ℕ} (hn : 1 ≤ n)
    (g : Fin (Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) →
      MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :
    g ∈ RudinClass k n (Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) ↔
      IsSphereOrthonormal
        (fun j ↦ ((Real.sqrt (Module.finrank ℂ
          (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) : ℝ) : ℂ) • g j) := by
  let N := Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)
  have hN_def : N = Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) := rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (finrank_homogeneousSubmodule_complex_pos hn)
  have hcard_eq : Fintype.card (Fin N) = Fintype.card (HomogIdx n k) := by
    rw [Fintype.card_fin, card_homogIdx]
  let e : Fin N ≃ HomogIdx n k := Fintype.equivOfCardEq hcard_eq
  let U : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j i ↦
    (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ) * (g j).1.coeff (e i).1
  have hU_mul_Uh (j₁ j₂ : Fin N) :
      (U * Uᴴ) j₁ j₂ =
        sphereL2Inner (((Real.sqrt N : ℝ) : ℂ) • g j₂) (((Real.sqrt N : ℝ) : ℂ) • g j₁) := by
    rw [sphereL2Inner_smul_left, sphereL2Inner_smul_right, sphereL2Inner_eq_sum_coeff hn,
      Matrix.mul_apply, ← e.sum_comp]
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsq : (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ) *
        (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ) =
        (N : ℂ) * ((((n - 1).factorial * ∏ r : Fin n, ((e i).1 r).factorial : ℕ) : ℂ) /
          ((n - 1 + k).factorial : ℂ)) := by
      rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt hN_pos.le,
        monomialSphereNormConst_sq]
      have h1 : (((n - 1).factorial * ∏ r : Fin n, ((e i).1 r).factorial : ℕ) : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (Nat.mul_pos (Nat.factorial_pos _)
          (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _)))
      have h2 : ((n - 1 + k).factorial : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h1, h2]
    have hsqrt_sq : ((Real.sqrt N : ℝ) : ℂ) * ((Real.sqrt N : ℝ) : ℂ) = (N : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN_pos.le, Complex.ofReal_natCast]
    calc (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ) *
          (g j₁).1.coeff (e i).1 *
          (starRingEnd ℂ ((g j₂).1.coeff (e i).1) *
            (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ))
        = ((((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ) *
            (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i) : ℝ) : ℂ)) *
          (starRingEnd ℂ ((g j₂).1.coeff (e i).1) * (g j₁).1.coeff (e i).1) := by ring
      _ = ((N : ℂ) * ((((n - 1).factorial * ∏ r : Fin n, ((e i).1 r).factorial : ℕ) : ℂ) /
            ((n - 1 + k).factorial : ℂ))) *
          (starRingEnd ℂ ((g j₂).1.coeff (e i).1) * (g j₁).1.coeff (e i).1) := by rw [hsq]
      _ = ((Real.sqrt N : ℝ) : ℂ) * (((Real.sqrt N : ℝ) : ℂ) *
          (starRingEnd ℂ ((g j₂).1.coeff (e i).1) * (g j₁).1.coeff (e i).1 *
            ((((n - 1).factorial * ∏ r : Fin n, ((e i).1 r).factorial : ℕ) : ℂ) /
              ((n - 1 + k).factorial : ℂ)))) := by
          linear_combination -(starRingEnd ℂ ((g j₂).1.coeff (e i).1) * (g j₁).1.coeff (e i).1 *
            ((((n - 1).factorial * ∏ r : Fin n, ((e i).1 r).factorial : ℕ) : ℂ) /
              ((n - 1 + k).factorial : ℂ))) * hsqrt_sq
  let w : HomogIdx n k → ℝ := fun α ↦ (N : ℝ)⁻¹ * monomialSphereNormConst n k α ^ 2
  have hUhU_entry (i₁ i₂ : Fin N) :
      (Uᴴ * U) i₁ i₂ =
        ((((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i₁) : ℝ) : ℂ) *
          (((Real.sqrt N : ℝ) / monomialSphereNormConst n k (e i₂) : ℝ) : ℂ)) *
        ∑ j : Fin N, starRingEnd ℂ ((g j).1.coeff (e i₁).1) * (g j).1.coeff (e i₂).1 := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, U, Matrix.of_apply, star_mul, Complex.star_def,
      Complex.conj_ofReal]
    ring
  have hcoeff_iff : Uᴴ * U = 1 ↔
      ∀ α β : HomogIdx n k, ∑ j : Fin N, starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 =
        if α = β then (w α : ℂ) else 0 := by
    constructor
    · intro hU α β
      have hEntry := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M (e.symm α) (e.symm β)) hU
      rw [hUhU_entry, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply] at hEntry
      have hca : (monomialSphereNormConst n k α : ℂ) ≠ 0 := by
        exact_mod_cast (monomialSphereNormConst_pos n k α).ne'
      have hcb : (monomialSphereNormConst n k β : ℂ) ≠ 0 := by
        exact_mod_cast (monomialSphereNormConst_pos n k β).ne'
      have hsqN : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hN_pos).ne'
      have hfac_ne :
          (((Real.sqrt N : ℝ) / monomialSphereNormConst n k α : ℝ) : ℂ) *
            (((Real.sqrt N : ℝ) / monomialSphereNormConst n k β : ℝ) : ℂ) ≠ 0 := by
        push_cast; exact mul_ne_zero (div_ne_zero hsqN hca) (div_ne_zero hsqN hcb)
      by_cases hαβ : α = β
      · subst hαβ
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hEntry ⊢
        have hsq : (((Real.sqrt N : ℝ) / monomialSphereNormConst n k α : ℝ) : ℂ) *
            (((Real.sqrt N : ℝ) / monomialSphereNormConst n k α : ℝ) : ℂ) = ((w α : ℝ) : ℂ)⁻¹ := by
          rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt hN_pos.le]
          simp only [w, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow,
            Complex.ofReal_div]
          field_simp [hca, show (N : ℂ) ≠ 0 by exact_mod_cast hN_pos.ne']
        rw [hsq] at hEntry
        have hw_ne : (w α : ℂ) ≠ 0 := by
          have : 0 < w α :=
            mul_pos (inv_pos.mpr hN_pos) (sq_pos_of_pos (monomialSphereNormConst_pos n k α))
          exact_mod_cast this.ne'
        simpa [← mul_assoc, mul_inv_cancel₀ hw_ne] using congrArg (fun x : ℂ ↦ (w α : ℂ) * x) hEntry
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (e.symm.injective h) hαβ] at hEntry
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hαβ]
        exact (mul_eq_zero.mp hEntry).resolve_left hfac_ne
    · intro hαβ
      ext i₁ i₂
      rw [hUhU_entry, hαβ (e i₁) (e i₂), Matrix.one_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hca : (monomialSphereNormConst n k (e i₁) : ℂ) ≠ 0 := by
          exact_mod_cast (monomialSphereNormConst_pos n k (e i₁)).ne'
        rw [← Complex.ofReal_mul, ← sq, div_pow, Real.sq_sqrt hN_pos.le]
        simp only [w, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv,
          Complex.ofReal_pow]
        field_simp [hca, show (N : ℂ) ≠ 0 by exact_mod_cast hN_pos.ne']
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (e.injective h) hi,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero]
  have hUh_mul_U_iff : Uᴴ * U = 1 ↔
      ∀ z : Fin n → ℂ, (∑ i : Fin n, ‖z i‖ ^ 2) ^ k =
        ∑ j : Fin N, ‖MvPolynomial.eval z (g j).1‖ ^ 2 := by
    rw [hcoeff_iff]
    constructor
    · intro hαβ z
      rw [norm_sq_sum_pow_eq_sum_monomial hn z, Finset.mul_sum]
      have hlhs (j : Fin N) :
          ((‖MvPolynomial.eval z (g j).1‖ ^ 2 : ℝ) : ℂ) =
          ∑ α : HomogIdx n k, ∑ β : HomogIdx n k,
            starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 *
            (starRingEnd ℂ (MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))) *
              MvPolynomial.eval z (MvPolynomial.monomial β.1 (1 : ℂ))) := by
        have heval_g : MvPolynomial.eval z (g j).1 =
            ∑ α : HomogIdx n k, (g j).1.coeff α.1 *
              MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ)) := by
          let b := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℂ) k
          have hdecomp : g j = ∑ α : HomogIdx n k, (g j).1.coeff α.1 • b α := by
            conv_lhs => rw [← b.sum_repr (g j)]
            exact Finset.sum_congr rfl fun α _ ↦ by rw [TauCeti.homogeneousMonomialBasis_repr_apply]
          have hval := congrArg (fun q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k ↦
            MvPolynomial.eval z q.1) hdecomp
          simpa [b, map_sum, smul_eq_mul, TauCeti.coe_homogeneousMonomialBasis] using hval
        rw [Complex.ofReal_pow, ← Complex.conj_mul', heval_g, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [map_mul]; ring
      apply Complex.ofReal_injective
      simp only [Complex.ofReal_sum]
      simp_rw [hlhs]
      rw [Finset.sum_comm]
      have hswap : ∑ α : HomogIdx n k, ∑ j : Fin N, ∑ β : HomogIdx n k,
          starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1 *
          (starRingEnd ℂ (MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))) *
            MvPolynomial.eval z (MvPolynomial.monomial β.1 (1 : ℂ))) =
          ∑ α : HomogIdx n k, ∑ β : HomogIdx n k,
            (∑ j : Fin N, starRingEnd ℂ ((g j).1.coeff α.1) * (g j).1.coeff β.1) *
            (starRingEnd ℂ (MvPolynomial.eval z (MvPolynomial.monomial α.1 (1 : ℂ))) *
              MvPolynomial.eval z (MvPolynomial.monomial β.1 (1 : ℂ))) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun β _ ↦ (Finset.sum_mul ..).symm
      rw [hswap]; symm
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_eq_single α]
      · rw [hαβ α α, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Complex.conj_mul']
        simp only [w, hN_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]; ring
      · intro β _ hβα; rw [hαβ α β, ite_eq_right_iff.mpr fun h ↦ absurd h hβα.symm, zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ α) h
    · intro hsum
      refine coeff_hermitian_eq_of_sum_norm_sq_eq g w fun z ↦ ?_
      rw [← hsum z, norm_sq_sum_pow_eq_sum_monomial hn z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      simp only [w, hN_def, mul_assoc]
  have hOrtho_iff : IsSphereOrthonormal (fun j ↦ ((Real.sqrt N : ℝ) : ℂ) • g j) ↔ U * Uᴴ = 1 := by
    rw [isSphereOrthonormal_iff]
    constructor
    · intro horth
      ext j₁ j₂
      rw [hU_mul_Uh, Matrix.one_apply]
      by_cases h : j₁ = j₂
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd h h', (horth j₂ j₁).1 h.symm]
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' h, (horth j₂ j₁).2 (Ne.symm h)]
    · intro hUU j₁ j₂
      have hEntry := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M j₂ j₁) hUU
      rw [hU_mul_Uh, Matrix.one_apply] at hEntry
      exact ⟨fun h ↦ by simpa [h] using hEntry, fun h ↦ by simpa [Ne.symm h] using hEntry⟩
  change g ∈ RudinClass k n N ↔ IsSphereOrthonormal (fun j ↦ ((Real.sqrt N : ℝ) : ℂ) • g j)
  rw [mem_rudinClass_iff, hOrtho_iff, ← hUh_mul_U_iff]
  constructor
  · rintro ⟨_, hUhU⟩; exact mul_eq_one_comm.mp hUhU
  · intro hUUh
    refine ⟨?_, mul_eq_one_comm.mp hUUh⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : sphereL2Inner (((Real.sqrt N : ℝ) : ℂ) • g i) (∑ j : Fin N, c j • g j) = 0 := by
      rw [hc]; simp [sphereL2Inner_def]
    rw [sphereL2Inner_sum_right] at hval
    have horth := (isSphereOrthonormal_iff _).mp (hOrtho_iff.mpr hUUh)
    have hsqN : ((Real.sqrt N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN_pos).ne'
    have hterm (j : Fin N) :
        sphereL2Inner (((Real.sqrt N : ℝ) : ℂ) • g i) (c j • g j) =
          if i = j then c j / ((Real.sqrt N : ℝ) : ℂ) else 0 := by
      by_cases hij : i = j
      · have h1 := (horth i j).1 hij
        rw [sphereL2Inner_smul_right] at h1 ⊢
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ← mul_one (c j / ((Real.sqrt N : ℝ) : ℂ)),
          ← h1]
        field_simp [hsqN]
      · have h0 := (horth i j).2 hij
        rw [sphereL2Inner_smul_right] at h0 ⊢
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
          (mul_eq_zero.mp h0).resolve_left hsqN, mul_zero]
    simp_rw [hterm] at hval
    rw [Finset.sum_eq_single i] at hval
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hval
      exact (div_eq_zero_iff.mp hval).resolve_right hsqN
    · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hji
    · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Explicit witness that the monomial tuple `(1/√N * c_α z^α)_{|α|=k}` belongs to
`RudinClass k n N` (reindexed by `Fin N`). -/
theorem rudinClass_nonempty_of_eq {k n : ℕ} (hn : 1 ≤ n) :
    (RudinClass k n
      (Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k))).Nonempty := by
  set N := Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) with hN_def
  have hcard_eq : Fintype.card (Fin N) = Fintype.card (HomogIdx n k) := by
    rw [Fintype.card_fin, card_homogIdx, hN_def]
  let e : Fin N ≃ HomogIdx n k := Fintype.equivOfCardEq hcard_eq
  have hN_pos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (hN_def ▸ finrank_homogeneousSubmodule_complex_pos hn)
  let g : Fin N → MvPolynomial.homogeneousSubmodule (Fin n) ℂ k := fun j ↦
    (((Real.sqrt N : ℝ)⁻¹ * monomialSphereNormConst n k (e j) : ℝ) : ℂ) •
      TauCeti.homogeneousMonomialBasis (R := ℂ) k (e j)
  refine ⟨g, (mem_rudinClass_iff_orthonormal hn g).mpr ?_⟩
  have hscale : (fun j ↦ ((Real.sqrt N : ℝ) : ℂ) • g j) =
      fun j ↦ (monomialSphereNormConst n k (e j) : ℂ) •
        TauCeti.homogeneousMonomialBasis (R := ℂ) k (e j) := by
    ext j
    simp only [g, smul_smul, ← Complex.ofReal_mul]
    rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN_pos).ne', one_mul]
  rw [hscale, isSphereOrthonormal_iff]
  intro i j
  have h := (isSphereOrthonormal_iff _).mp (isSphereOrthonormal_normalizedMonomials (k := k) hn)
    (e i) (e j)
  exact ⟨fun hij ↦ h.1 (congrArg e hij), fun hij ↦ h.2 (fun heq ↦ hij (e.injective heq))⟩

end RudinTheorem

section UnitaryIrreducibility

private noncomputable def cayleyUnit (t : ℝ) : ℂ :=
  (1 + (t : ℂ) * Complex.I) / (1 - (t : ℂ) * Complex.I)

private lemma one_sub_mul_I_ne_zero (t : ℝ) : 1 - (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma one_add_mul_I_ne_zero (t : ℝ) : 1 + (t : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

private lemma cayleyUnit_mul_star (t : ℝ) : cayleyUnit t * star (cayleyUnit t) = 1 := by
  have h1 := one_sub_mul_I_ne_zero t
  have h2 := one_add_mul_I_ne_zero t
  have hs : star (cayleyUnit t) = (1 - (t : ℂ) * Complex.I) / (1 + (t : ℂ) * Complex.I) := by
    simp [cayleyUnit, sub_eq_add_neg]
  rw [hs, cayleyUnit]
  field_simp [h1, h2]

private lemma cayleyUnit_injective : Function.Injective cayleyUnit := by
  intro t₁ t₂ h
  dsimp only [cayleyUnit] at h
  rw [div_eq_div_iff (one_sub_mul_I_ne_zero t₁) (one_sub_mul_I_ne_zero t₂)] at h
  have him := congrArg Complex.im h
  simp at him
  linarith

private def kroneckerWeight (B : ℕ) {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, f i * B ^ (i : ℕ)

private lemma kroneckerWeight_lt {B : ℕ} (hB : 0 < B) :
    ∀ {n : ℕ} (f : Fin n → ℕ), (∀ i, f i < B) → kroneckerWeight B f < B ^ n
  | 0, _, _ => by simp [kroneckerWeight]
  | m + 1, f, hf => by
    dsimp only [kroneckerWeight]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
    have hsub : ∑ x : Fin m, f x.succ * B ^ ((x : ℕ) + 1) =
        B * kroneckerWeight B (fun x ↦ f x.succ) := by
      rw [kroneckerWeight, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']; ring
    rw [hsub]
    have ih_lt := kroneckerWeight_lt hB (fun x ↦ f x.succ) (fun x ↦ hf x.succ)
    have hf0 := hf 0
    rw [pow_succ']
    nlinarith

private lemma kroneckerWeight_inj {B : ℕ} (hB : 0 < B) :
    ∀ {n : ℕ} {f g : Fin n → ℕ}, (∀ i, f i < B) → (∀ i, g i < B) →
      kroneckerWeight B f = kroneckerWeight B g → f = g
  | 0, f, g, _, _, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, f, g, hf, hg, heq => by
    dsimp only [kroneckerWeight] at heq
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at heq
    have hsub (u : Fin (m + 1) → ℕ) :
        ∑ x : Fin m, u x.succ * B ^ ((x : ℕ) + 1) =
          kroneckerWeight B (fun x ↦ u x.succ) * B := by
      rw [kroneckerWeight, Finset.sum_mul]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ]; ring
    rw [hsub f, hsub g] at heq
    have hmod := congrArg (· % B) heq
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
    have htail : kroneckerWeight B (fun x ↦ f x.succ) =
        kroneckerWeight B (fun x ↦ g x.succ) := by
      have hmul : kroneckerWeight B (fun x ↦ f x.succ) * B =
          kroneckerWeight B (fun x ↦ g x.succ) * B := by omega
      exact Nat.eq_of_mul_eq_mul_right hB hmul
    have hsucc := kroneckerWeight_inj hB (fun x ↦ hf x.succ) (fun x ↦ hg x.succ) htail
    ext i
    exact Fin.cases hmod (fun j ↦ congrFun hsucc j) i

private noncomputable def diagCayley {n : ℕ} (B : ℕ) (t : ℝ) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨Matrix.diagonal (fun i : Fin n ↦ (cayleyUnit t) ^ (B ^ (i : ℕ))), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext r s
    rw [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single r]
      · rw [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq,
          star_pow, ← mul_pow, cayleyUnit_mul_star, one_pow]
      · intro m _ hmr
        rw [Matrix.diagonal_apply_ne _ (Ne.symm hmr), zero_mul]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrs]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      by_cases hrm : r = m
      · subst hrm
        rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ (Ne.symm hrs),
          star_zero, mul_zero]
      · rw [Matrix.diagonal_apply_ne _ hrm, zero_mul]⟩

private lemma homogIdx_apply_lt {n k : ℕ} (α : HomogIdx n k) (i : Fin n) :
    α.1 i < k + 1 := by
  by_cases hi : i ∈ α.1.support
  · have hle : α.1 i ≤ ∑ j ∈ α.1.support, α.1 j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
    have hdeg : ∑ j ∈ α.1.support, α.1 j = k := α.2
    omega
  · rw [Finsupp.notMem_support_iff.mp hi]
    omega

/-- Any `U(n)`-invariant submodule containing `p` contains every monomial basis element whose
coefficient in `p` is nonzero. -/
private lemma monomial_mem_of_coeff_ne_zero {n k : ℕ}
    (U_sub : Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k))
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ)
      (p : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k),
      p ∈ U_sub →
      (⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) p.1,
        p.2.linearSubst _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ∈ U_sub)
    {p : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k} (hp : p ∈ U_sub)
    {α : HomogIdx n k} (hcoeff : p.1.coeff α.1 ≠ 0) :
    TauCeti.homogeneousMonomialBasis (R := ℂ) k α ∈ U_sub := by
  let B := k + 1
  have hB : 0 < B := Nat.succ_pos k
  let M := B ^ n
  let wt : HomogIdx n k → Fin M := fun β ↦
    ⟨kroneckerWeight B (fun i ↦ β.1 i), kroneckerWeight_lt hB _ (homogIdx_apply_lt β)⟩
  have hwt_inj : Function.Injective wt := fun β₁ β₂ h ↦ by
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrFun (kroneckerWeight_inj hB (homogIdx_apply_lt β₁) (homogIdx_apply_lt β₂)
      (Fin.mk.inj h)) i
  let b := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℂ) k
  let act (t : ℝ) : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k :=
    ⟨MvPolynomial.linearSubst (diagCayley (n := n) B t : Matrix (Fin n) (Fin n) ℂ) p.1,
      p.2.linearSubst _⟩
  have hact_mem (t : ℝ) : act t ∈ U_sub := hinv (diagCayley B t) p hp
  have hact_eq (t : ℝ) : act t = ∑ β : HomogIdx n k,
      (p.1.coeff β.1 * (cayleyUnit t) ^ (wt β : ℕ)) • b β := by
    have hp_decomp : p = ∑ β : HomogIdx n k, p.1.coeff β.1 • b β := by
      conv_lhs => rw [← b.sum_repr p]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [TauCeti.homogeneousMonomialBasis_repr_apply]
    have hlin (β : HomogIdx n k) :
        (⟨MvPolynomial.linearSubst (diagCayley (n := n) B t : Matrix (Fin n) (Fin n) ℂ) (b β).1,
          (b β).2.linearSubst _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) =
          (cayleyUnit t) ^ (wt β : ℕ) • b β := by
      apply Subtype.ext
      simp only [b, SetLike.val_smul, TauCeti.coe_homogeneousMonomialBasis, diagCayley]
      rw [MvPolynomial.linearSubst_diagonal_monomial]
      have hprod : (β.1.prod fun i m ↦ ((cayleyUnit t) ^ (B ^ (i : ℕ))) ^ m) =
          (cayleyUnit t) ^ (wt β : ℕ) := by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hexp : ∀ i : Fin n,
            ((cayleyUnit t) ^ (B ^ (i : ℕ))) ^ (β.1 i) =
              (cayleyUnit t) ^ (β.1 i * B ^ (i : ℕ)) := fun i ↦ by
          rw [← pow_mul, mul_comm]
        simp_rw [hexp]
        rw [Finset.prod_pow_eq_pow_sum]
        rfl
      rw [hprod]
    apply Subtype.ext
    have hp_val : p.1 = ∑ β : HomogIdx n k, p.1.coeff β.1 • (b β).1 := by
      calc p.1 = (∑ β : HomogIdx n k, p.1.coeff β.1 • b β).1 := congrArg Subtype.val hp_decomp
        _ = ∑ β : HomogIdx n k, p.1.coeff β.1 • (b β).1 := by
            simp only [Submodule.coe_sum, SetLike.val_smul]
    change MvPolynomial.linearSubst (diagCayley (n := n) B t : Matrix (Fin n) (Fin n) ℂ) p.1 =
      (∑ β : HomogIdx n k, (p.1.coeff β.1 * (cayleyUnit t) ^ (wt β : ℕ)) • b β).1
    conv_lhs => rw [hp_val, map_sum]
    simp only [Submodule.coe_sum, SetLike.val_smul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    rw [map_smul, show MvPolynomial.linearSubst _ (b β).1 =
      ((cayleyUnit t) ^ (wt β : ℕ) • b β).1 from congrArg Subtype.val (hlin β),
      SetLike.val_smul, smul_smul]
  let v : Fin M → ℂ := fun r ↦ cayleyUnit (r : ℝ)
  let Vmat : Matrix (Fin M) (Fin M) ℂ := Matrix.vandermonde v
  have hv_inj : Function.Injective v := fun r₁ r₂ h ↦ by
    have hr := cayleyUnit_injective h
    exact Fin.ext (Nat.cast_injective hr)
  have hdet_ne : Vmat.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    exact sub_ne_zero.mpr fun heq ↦ (Finset.mem_Ioi.mp hj).ne' (hv_inj heq)
  let _ : Invertible Vmat.det := invertibleOfNonzero hdet_ne
  let Vinv : Matrix (Fin M) (Fin M) ℂ := Vmat⁻¹
  have hinv_mul : Vinv * Vmat = 1 := Matrix.nonsing_inv_mul Vmat (isUnit_iff_ne_zero.mpr hdet_ne)
  have hslice_mem : p.1.coeff α.1 • b α ∈ U_sub := by
    have hcomb : p.1.coeff α.1 • b α = ∑ r : Fin M, Vinv (wt α) r • act (r : ℝ) := by
      simp_rw [hact_eq, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      have hterm (β : HomogIdx n k) :
          (∑ r : Fin M, (Vinv (wt α) r * (p.1.coeff β.1 * (v r) ^ (wt β : ℕ))) • b β) =
            ((Vinv * Vmat) (wt α) (wt β)) • (p.1.coeff β.1 • b β) := by
        rw [smul_smul, ← Finset.sum_smul, Matrix.mul_apply, Finset.sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun r _ ↦ by dsimp [Vmat]; ring
      simp_rw [show ∀ r : Fin M, cayleyUnit (r : ℝ) = v r from fun _ ↦ rfl, hterm, hinv_mul,
        Matrix.one_apply]
      rw [Finset.sum_eq_single α]
      · simp
      · intro β _ hne
        have hwne : wt α ≠ wt β := fun h ↦ hne (hwt_inj h).symm
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hwne, zero_smul]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hcomb]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (hact_mem (r : ℝ))
  have hsmul := Submodule.smul_mem U_sub (p.1.coeff α.1)⁻¹ hslice_mem
  rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsmul

private noncomputable def hadamard2Mat {n : ℕ} (i₀ i : Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  Matrix.of fun r s ↦
    if r = i₀ ∧ s = i₀ then c
    else if r = i₀ ∧ s = i then c
    else if r = i ∧ s = i₀ then c
    else if r = i ∧ s = i then -c
    else if r = s then 1 else 0

private noncomputable def hadamard2Unitary {n : ℕ} {i₀ i : Fin n} (h0i : i₀ ≠ i) :
    Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨hadamard2Mat i₀ i, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hsymm : (hadamard2Mat i₀ i)ᴴ = hadamard2Mat i₀ i := by
      ext r s
      by_cases hr0 : r = i₀ <;> by_cases hri : r = i <;>
        by_cases hs0 : s = i₀ <;> by_cases hsi : s = i <;>
        simp_all [hadamard2Mat, Matrix.conjTranspose_apply, Ne.symm]
      by_cases hrs : r = s
      · subst hrs; rfl
      · simp [hrs, Ne.symm hrs]
    rw [hsymm]
    have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) +
        (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) = 1 := by
      norm_cast
      rw [← two_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num), mul_inv_cancel₀ two_ne_zero]
    ext r s
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hr : r = i₀ ∨ r = i
    · have hsub : ∑ m : Fin n, hadamard2Mat i₀ i r m * hadamard2Mat i₀ i m s =
          ∑ m ∈ ({i₀, i} : Finset (Fin n)), hadamard2Mat i₀ i r m * hadamard2Mat i₀ i m s := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        rcases hr with hr0 | hri
        · rw [hr0]; simp [hadamard2Mat, hm.1, hm.2, Ne.symm hm.1]
        · rw [hri]; simp [hadamard2Mat, hm.1, hm.2, Ne.symm hm.2, h0i.symm]
      rw [hsub, Finset.sum_pair h0i]
      rcases hr with hr0 | hri
      · rw [hr0]
        by_cases hs0 : s = i₀
        · rw [hs0]; simp [hadamard2Mat, h0i, h0i.symm, hc2]
        · by_cases hsi : s = i
          · rw [hsi]; simp [hadamard2Mat, h0i, h0i.symm]
          · simp [hadamard2Mat, h0i, h0i.symm, hs0, hsi, Ne.symm hs0, Ne.symm hsi]
      · rw [hri]
        by_cases hs0 : s = i₀
        · rw [hs0]; simp [hadamard2Mat, h0i, h0i.symm]
        · by_cases hsi : s = i
          · rw [hsi]; simp [hadamard2Mat, h0i, h0i.symm, hc2]
          · simp [hadamard2Mat, h0i, h0i.symm, hs0, hsi, Ne.symm hs0, Ne.symm hsi]
    · push Not at hr
      rw [Finset.sum_eq_single r]
      · by_cases hrs : r = s
        · rw [hrs]; simp [hadamard2Mat, hrs ▸ hr.1, hrs ▸ hr.2]
        · by_cases hs0 : s = i₀ <;> by_cases hsi : s = i <;>
            simp_all [hadamard2Mat, hr.1, hr.2]
      · intro m _ hmr
        by_cases hm0 : m = i₀ <;> by_cases hmi : m = i <;>
          simp_all [hadamard2Mat, hr.1, hr.2, Ne.symm hmr]
      · exact fun h ↦ absurd (Finset.mem_univ r) h⟩

private lemma coeff_aeval_killVar {n : ℕ} (i : Fin n) (q : MvPolynomial (Fin n) ℂ)
    {γ : Fin n →₀ ℕ} (hγ : γ i = 0) :
    (MvPolynomial.aeval (fun r : Fin n ↦ if r = i then 0 else MvPolynomial.X r) q).coeff γ =
      q.coeff γ := by
  induction q using MvPolynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, ih₁, ih₂]
  | monomial s a =>
    rw [MvPolynomial.aeval_monomial]
    by_cases hsi : s i = 0
    · have hprod : (s.prod fun r m ↦ (if r = i then (0 : MvPolynomial (Fin n) ℂ)
          else MvPolynomial.X r) ^ m) = MvPolynomial.monomial s 1 := by
        rw [← MvPolynomial.aeval_X_left_apply (MvPolynomial.monomial s (1 : ℂ)),
          MvPolynomial.aeval_monomial, map_one, one_mul]
        refine Finsupp.prod_congr fun r hr ↦ ?_
        have hri : r ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hr (h ▸ hsi)
        simp [hri]
      rw [hprod, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    · have hprod : (s.prod fun r m ↦ (if r = i then (0 : MvPolynomial (Fin n) ℂ)
          else MvPolynomial.X r) ^ m) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_
        simp [zero_pow hsi]
      have hne : s ≠ γ := fun h ↦ hsi (h ▸ hγ)
      rw [hprod, mul_zero]
      simp [hne]

private lemma single_zero_mem_of_ne_bot {n k : ℕ} (hn : 1 ≤ n)
    (U_sub : Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) (hU : U_sub ≠ ⊥)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ)
      (p : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k),
      p ∈ U_sub →
      (⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) p.1,
        p.2.linearSubst _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ∈ U_sub) :
    let i₀ : Fin n := ⟨0, hn⟩
    TauCeti.homogeneousMonomialBasis (R := ℂ) k ⟨Finsupp.single i₀ k, by simp⟩ ∈ U_sub := by
  classical
  intro i₀
  let b := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℂ) k
  obtain ⟨p, hp_mem, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  have hex_α : ∃ α : HomogIdx n k, p.1.coeff α.1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hp_ne
    rw [← b.sum_repr p]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [TauCeti.homogeneousMonomialBasis_repr_apply, hall α, zero_smul]
  obtain ⟨α₀, hα₀_coeff⟩ := hex_α
  have hα₀_mem : b α₀ ∈ U_sub := monomial_mem_of_coeff_ne_zero U_sub hinv hp_mem hα₀_coeff
  suffices hstep : ∀ c : ℕ, ∀ α : HomogIdx n k, (α.1.support.erase i₀).card = c →
      b α ∈ U_sub → b ⟨Finsupp.single i₀ k, by simp⟩ ∈ U_sub from
    hstep _ α₀ rfl hα₀_mem
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro α hcard hα_mem
    by_cases hemp : (α.1.support.erase i₀).Nonempty
    · obtain ⟨i, hi_mem⟩ := hemp
      have hi_ne : i ≠ i₀ := (Finset.mem_erase.mp hi_mem).1
      have h0i : i₀ ≠ i := hi_ne.symm
      let fIdx : Fin n → Fin n := fun r ↦ if r = i then i₀ else r
      let c₀ : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      have hc₀_ne : c₀ ≠ 0 := by
        dsimp only [c₀]
        exact_mod_cast inv_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
      let fVal : Fin n → ℂ := fun r ↦ if r = i₀ ∨ r = i then c₀ else 1
      have hfVal_ne (r : Fin n) : fVal r ≠ 0 := by
        dsimp only [fVal]
        split_ifs <;> [exact hc₀_ne; exact one_ne_zero]
      let φ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
        (MvPolynomial.aeval (fun r : Fin n ↦ if r = i then 0 else MvPolynomial.X r)).comp
          (MvPolynomial.linearSubst (hadamard2Mat i₀ i))
      have hφ_X (r : Fin n) :
          φ (MvPolynomial.X r) = MvPolynomial.monomial (Finsupp.single (fIdx r) 1) (fVal r) := by
        simp only [φ, AlgHom.comp_apply, MvPolynomial.linearSubst_X, map_sum, map_mul,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X]
        by_cases hr0 : r = i₀
        · rw [hr0, Finset.sum_eq_single i₀]
          · simp [hadamard2Mat, fIdx, fVal, c₀, h0i, MvPolynomial.X, MvPolynomial.C_mul_monomial]
          · intro s _ hs0
            by_cases hsi : s = i
            · simp [hsi]
            · simp [hadamard2Mat, hs0, hsi, Ne.symm hs0]
          · exact fun h ↦ absurd (Finset.mem_univ i₀) h
        · by_cases hri : r = i
          · rw [hri, Finset.sum_eq_single i₀]
            · simp [hadamard2Mat, fIdx, fVal, c₀, h0i.symm, h0i, MvPolynomial.X,
                MvPolynomial.C_mul_monomial]
            · intro s _ hs0
              by_cases hsi : s = i
              · simp [hsi]
              · simp [hadamard2Mat, hs0, hsi, Ne.symm hsi, h0i.symm]
            · exact fun h ↦ absurd (Finset.mem_univ i₀) h
          · rw [Finset.sum_eq_single r]
            · simp [hadamard2Mat, fIdx, fVal, hr0, hri, MvPolynomial.X]
            · intro s _ hsr
              by_cases hs0 : s = i₀ <;> by_cases hsi : s = i <;>
                simp_all [hadamard2Mat, Ne.symm hsr]
            · exact fun h ↦ absurd (Finset.mem_univ r) h
      have hφ_mon : ∀ s : Fin n →₀ ℕ,
          ∃ w : ℂ, w ≠ 0 ∧ φ (MvPolynomial.monomial s 1) =
            MvPolynomial.monomial (s.mapDomain fIdx) w := by
        intro s
        refine Finsupp.induction s ?_ ?_
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (MvPolynomial.monomial (0 : Fin n →₀ ℕ) (1 : ℂ)) = 1 := rfl
          rw [h1, map_one, Finsupp.mapDomain_zero]
          rfl
        · intro r m s' _ hm ⟨w, hw_ne, hws'⟩
          have hmul : MvPolynomial.monomial (Finsupp.single r m + s') (1 : ℂ) =
              MvPolynomial.X r ^ m * MvPolynomial.monomial s' 1 := by
            rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
          refine ⟨fVal r ^ m * w, mul_ne_zero (pow_ne_zero m (hfVal_ne r)) hw_ne, ?_⟩
          rw [hmul, map_mul, map_pow, hφ_X r, hws', MvPolynomial.monomial_pow,
            Finsupp.smul_single', mul_one, MvPolynomial.monomial_mul_monomial,
            Finsupp.mapDomain_add, Finsupp.mapDomain_single]
      obtain ⟨w, hw_ne, hw_eq⟩ := hφ_mon α.1
      let α'raw : Fin n →₀ ℕ := α.1.mapDomain fIdx
      have hα'_deg : α'raw.degree = k := by
        have hsum : α'raw.degree = α.1.degree := by
          change α'raw.sum (fun _ m ↦ m) = α.1.sum (fun _ m ↦ m)
          exact Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
        exact hsum.trans α.2
      let α' : HomogIdx n k := ⟨α'raw, hα'_deg⟩
      have hα'_i : α'raw i = 0 := by
        refine Finsupp.mapDomain_of_notMem_range α.1 i fun ⟨r, hr⟩ ↦ ?_
        dsimp only [fIdx] at hr
        split_ifs at hr with hri
        · exact h0i hr
        · exact hri hr
      have hact_mem : (⟨MvPolynomial.linearSubst (hadamard2Mat i₀ i) (b α).1,
          (b α).2.linearSubst _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ∈ U_sub :=
        hinv (hadamard2Unitary h0i) (b α) hα_mem
      have hcoeff_ne :
          (MvPolynomial.linearSubst (hadamard2Mat i₀ i) (b α).1).coeff α'.1 ≠ 0 := by
        rw [← coeff_aeval_killVar i _ hα'_i]
        simp only [b, TauCeti.coe_homogeneousMonomialBasis]
        change (φ (MvPolynomial.monomial α.1 1)).coeff α'raw ≠ 0
        rw [hw_eq, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact hw_ne
      have hα'_mem : b α' ∈ U_sub :=
        monomial_mem_of_coeff_ne_zero U_sub hinv hact_mem hcoeff_ne
      have hsub_supp : α'raw.support.erase i₀ ⊆ (α.1.support.erase i₀).erase i := by
        intro r hr
        obtain ⟨hr0, hr_supp⟩ := Finset.mem_erase.mp hr
        have hri : r ≠ i := fun h ↦ Finsupp.mem_support_iff.mp hr_supp (h ▸ hα'_i)
        have hmap := Finsupp.mapDomain_support hr_supp
        rw [Finset.mem_image] at hmap
        obtain ⟨s, hs_supp, hsf⟩ := hmap
        have hsr : s = r := by
          dsimp only [fIdx] at hsf
          split_ifs at hsf with hsi
          · exact absurd hsf.symm hr0
          · exact hsf
        subst hsr
        exact Finset.mem_erase.mpr ⟨hri, Finset.mem_erase.mpr ⟨hr0, hs_supp⟩⟩
      have hlt : (α'raw.support.erase i₀).card < c := by
        rw [← hcard]
        exact lt_of_le_of_lt (Finset.card_le_card hsub_supp)
          (Finset.card_erase_lt_of_mem hi_mem)
      exact ih _ hlt α' rfl hα'_mem
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hα_eq : α = ⟨Finsupp.single i₀ k, by simp⟩ := by
        apply Subtype.ext
        have hsupp_sub : α.1.support ⊆ {i₀} := fun r hr ↦ by
          by_contra hr0
          have hmem : r ∈ α.1.support.erase i₀ :=
            Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp hr0, hr⟩
          rw [hemp] at hmem
          exact Finset.notMem_empty r hmem
        have hdeg : α.1 i₀ = k := by
          have h1 : ∑ j ∈ α.1.support, α.1 j = ∑ j ∈ ({i₀} : Finset (Fin n)), α.1 j :=
            Finset.sum_subset hsupp_sub fun j _ hj ↦ Finsupp.notMem_support_iff.mp hj
          rw [Finset.sum_singleton] at h1
          exact h1.symm.trans α.2
        ext r
        by_cases hr0 : r = i₀
        · rw [hr0]; simp [hdeg]
        · dsimp only
          rw [Finsupp.single_eq_of_ne hr0]
          by_contra hne
          exact hr0 (Finset.mem_singleton.mp (hsupp_sub (Finsupp.mem_support_iff.mpr hne)))
      rwa [← hα_eq]

/-- **§1.5 (`main.tex:377`)**: for `1 ≤ n`, the natural representation of the unitary group `U(n)`
on the space `homogeneousSubmodule (Fin n) ℂ k` of complex homogeneous polynomials of degree `k` is
irreducible: every nonzero `U(n)`-invariant `ℂ`-submodule equals `⊤`. -/
theorem unitary_irreducible_homogeneousSubmodule {n k : ℕ} (hn : 1 ≤ n)
    (V : Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k)) (hV : V ≠ ⊥)
    (hinv : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ)
      (p : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k),
      p ∈ V →
      (⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) p.1,
        p.2.linearSubst _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ∈ V) :
    V = ⊤ := by
  let W : Submodule ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
    { carrier := {q | ∀ p ∈ V, sphereL2Inner p q = 0}
      zero_mem' := fun p _ ↦ by simp [sphereL2Inner_def]
      add_mem' := fun {q₁ q₂} h₁ h₂ p hp ↦ by
        rw [sphereL2Inner_add_right, h₁ p hp, h₂ p hp, add_zero]
      smul_mem' := fun c {q} hq p hp ↦ by
        rw [sphereL2Inner_smul_right, hq p hp, mul_zero] }
  have hW_inv : ∀ (U : Matrix.unitaryGroup (Fin n) ℂ)
      (q : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k),
      q ∈ W →
      (⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) q.1,
        q.2.linearSubst _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) ∈ W := by
    intro U q hq p hp
    let p_inv : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k :=
      ⟨MvPolynomial.linearSubst ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) p.1, p.2.linearSubst _⟩
    have hp_inv_mem : p_inv ∈ V := hinv U⁻¹ p hp
    have hp_eq : (⟨MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ) p_inv.1,
        p_inv.2.linearSubst _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) = p := by
      apply Subtype.ext
      change MvPolynomial.linearSubst (U : Matrix (Fin n) (Fin n) ℂ)
        (MvPolynomial.linearSubst ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) p.1) = p.1
      rw [← MvPolynomial.linearSubst_mul_apply]
      have hmul : ((U⁻¹ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
          (U : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        exact congrArg Subtype.val (inv_mul_cancel U)
      rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
    rw [← hp_eq, sphereL2Inner_linearSubst_unitary U p_inv q]
    exact hq p_inv hp_inv_mem
  have hW_bot : W = ⊥ := by
    by_contra hW_ne
    let p₀ := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℂ) k
      ⟨Finsupp.single ⟨0, hn⟩ k, by simp⟩
    have hp₀_V : p₀ ∈ V := single_zero_mem_of_ne_bot hn V hV hinv
    have hp₀_W : p₀ ∈ W := single_zero_mem_of_ne_bot hn W hW_ne hW_inv
    have h0 : sphereL2Inner p₀ p₀ = 0 := hp₀_W p₀ hp₀_V
    have hp₀_eq : p₀ = 0 := (sphereL2Inner_self_eq_zero_iff hn p₀).mp h0
    have hc : p₀.1.coeff (Finsupp.single ⟨0, hn⟩ k) = 0 := by rw [hp₀_eq]; rfl
    simp [p₀, TauCeti.coe_homogeneousMonomialBasis] at hc
  by_contra hV_ne_top
  have hlt : Module.finrank ℂ V <
      Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin n) ℂ k) :=
    Submodule.finrank_lt hV_ne_top
  let m := Module.finrank ℂ V
  let bv : Module.Basis (Fin m) ℂ V := Module.finBasis ℂ V
  let L : MvPolynomial.homogeneousSubmodule (Fin n) ℂ k →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun q j ↦ sphereL2Inner (bv j).1 q
      map_add' := fun q₁ q₂ ↦ funext fun j ↦ sphereL2Inner_add_right _ _ _
      map_smul' := fun c q ↦ funext fun j ↦ sphereL2Inner_smul_right _ _ _ }
  have hrk := LinearMap.finrank_range_add_finrank_ker L
  have hrange_le : Module.finrank ℂ (LinearMap.range L) ≤ m := by
    have htop := Submodule.finrank_le (LinearMap.range L)
    simpa [Module.finrank_pi, Fintype.card_fin] using htop
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker L) := by omega
  have hker_ne_bot : LinearMap.ker L ≠ ⊥ := fun h ↦ by
    rw [h, finrank_bot] at hker_pos; omega
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne_bot
  have hq_W : q ∈ W := by
    intro p hp
    have hp_sum : (⟨p, hp⟩ : V) = ∑ j : Fin m, bv.repr ⟨p, hp⟩ j • bv j :=
      (bv.sum_repr ⟨p, hp⟩).symm
    have hp_val : p = ∑ j : Fin m, bv.repr ⟨p, hp⟩ j • (bv j).1 := by
      calc p = (⟨p, hp⟩ : V).1 := rfl
        _ = (∑ j : Fin m, bv.repr ⟨p, hp⟩ j • bv j).1 := congrArg Subtype.val hp_sum
        _ = ∑ j : Fin m, bv.repr ⟨p, hp⟩ j • (bv j).1 := by
            simp only [Submodule.coe_sum, SetLike.val_smul]
    rw [hp_val, sphereL2Inner_sum_left]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [sphereL2Inner_smul_left, show sphereL2Inner (bv j).1 q = L q j from rfl,
      congrFun (LinearMap.mem_ker.mp hq_ker) j, Pi.zero_apply, mul_zero]
  rw [hW_bot] at hq_W
  exact hq_ne hq_W

end UnitaryIrreducibility

end Papers.arxiv_2107_08081
