module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Reflection
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Real Rudin Class, $SO(n)$-Invariant Subspaces, and Harmonic Polynomials (§1.5 Remarks (a)–(c))

This file formalizes Remarks (a), (b), and (c) of §1.5 of Mustapha Raïs's preprint
*Discriminants et Sommes de carrés* (arXiv:2107.08081v1):

1. The real class $W_{\mathbb{R}}(k, n, p)$ of linearly independent real homogeneous polynomials
   $f_1, \dots, f_p$ of degree $k$ in $n$ variables satisfying
   $(x_1^2 + \cdots + x_n^2)^k = \sum_{j=1}^p f_j(x)^2$.
2. **Remark (a)**: multiplying by $x_1^2 + \cdots + x_n^2$ maps $W_{\mathbb{R}}(k, n, p)$ into
   $W_{\mathbb{R}}(k + 2, n, p)$, so nonemptiness of $W_{\mathbb{R}}(k, n, p)$ implies
   nonemptiness of $W_{\mathbb{R}}(k + 2, n, p)$.
3. **Remark (b)**: given any nonzero $SO(n)$-invariant subspace $V \subseteq P_{\mathbb{R}}(k, n)$
   equipped with an $SO(n)$-invariant real inner product and an orthonormal basis
   $\varphi_1, \dots, \varphi_q$, the reproducing kernel
   $\mathcal{K}(x, y) = \sum_{j=1}^q \varphi_j(x) \varphi_j(y)$ is $SO(n)$-invariant, its diagonal
   satisfies $\mathcal{K}(x, x) = c (x_1^2 + \cdots + x_n^2)^k$ for some $c > 0$, and therefore
   $W_{\mathbb{R}}(k, n, q)$ is nonempty.
4. Instantiation of Remark (b) on the space $H(k, n)$ of real harmonic homogeneous polynomials of
   degree $k$ in $n$ variables using the $L^2(S^{n-1})$ inner product on the unit sphere, together
   with the exact factorial dimension formulas for $P(k, n)$ and $H(k, n)$.
5. **Remark (c)** (`norm_sq_fin_two_pow_odd`, `norm_sq_fin_two_pow_even`,
   `realRudinClass_fin_two_odd_nonempty`, `realRudinClass_fin_two_even_nonempty`): the explicit
   decompositions $(x_0^2 + x_1^2)^{2m+1} = (x_0 (x_0^2 + x_1^2)^m)^2 + (x_1 (x_0^2 + x_1^2)^m)^2$
   and $(x_0^2 + x_1^2)^{2m} = ((x_0^2 + x_1^2)^m)^2$, showing nonemptiness of
   $W_{\mathbb{R}}(2m+1, 2, 2)$ and $W_{\mathbb{R}}(2m, 2, 1)$.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_08081

open MeasureTheory Metric Set BigOperators
open scoped InnerProductSpace Matrix

section RealRudinClass

/-- The real Rudin class $W_{\mathbb{R}}(k, n, p)$ (§1.5): tuples `f : Fin p → P_ℝ(k, n)` of
linearly independent real homogeneous polynomials of degree $k$ in $n$ variables satisfying
`(∑ i, x i ^ 2)^k = ∑ j, (eval x (f j)) ^ 2` for all $x \in \mathbb{R}^n$. -/
def RealRudinClass (k n p : ℕ) :
    Set (Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :=
  {f | LinearIndependent ℝ f ∧
    ∀ x : Fin n → ℝ, (∑ i : Fin n, x i ^ 2) ^ k = ∑ j : Fin p, (MvPolynomial.eval x (f j).1) ^ 2}

theorem mem_realRudinClass_iff {k n p : ℕ}
    {f : Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℝ k} :
    f ∈ RealRudinClass k n p ↔
      LinearIndependent ℝ f ∧
      ∀ x : Fin n → ℝ,
        (∑ i : Fin n, x i ^ 2) ^ k = ∑ j : Fin p, (MvPolynomial.eval x (f j).1) ^ 2 :=
  Iff.rfl

/-- **§1.5 Remark (a)**: for `1 ≤ n`, if `RealRudinClass k n p` is nonempty, then so is
`RealRudinClass (k + 2) n p` (obtained by multiplying each polynomial by `∑ i, X_i^2`). -/
theorem realRudinClass_add_two_nonempty {k n p : ℕ} (hn : 1 ≤ n)
    (h : (RealRudinClass k n p).Nonempty) :
    (RealRudinClass (k + 2) n p).Nonempty := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨f, hli, hsum⟩ := h
  let r2 : MvPolynomial (Fin n) ℝ := MvPolynomial.normSq (Fin n) ℝ
  have hr2_ne : r2 ≠ 0 := MvPolynomial.normSq_ne_zero (Fin n) ℝ
  have hr2_hom : r2.IsHomogeneous 2 := MvPolynomial.isHomogeneous_normSq (Fin n) ℝ
  let g : Fin p → MvPolynomial.homogeneousSubmodule (Fin n) ℝ (k + 2) := fun j ↦
    ⟨r2 * (f j).1, by simpa [add_comm] using hr2_hom.mul (f j).2⟩
  refine ⟨g, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : r2 * ∑ j : Fin p, c j • (f j).1 = 0 := by
      rw [Finset.mul_sum]
      have hval := congrArg Subtype.val hc
      simpa [g, Submodule.coe_sum, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, mul_left_comm]
        using hval
    have hzero : ∑ j : Fin p, c j • f j = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum, SetLike.val_smul] using (mul_eq_zero.mp hmul).resolve_left hr2_ne
    exact Fintype.linearIndependent_iff.mp hli c hzero
  · intro x
    have hr2_eval : MvPolynomial.eval x r2 = ∑ i : Fin n, x i ^ 2 :=
      MvPolynomial.eval_normSq (Fin n) ℝ x
    calc (∑ i : Fin n, x i ^ 2) ^ (k + 2)
        = (∑ i : Fin n, x i ^ 2) ^ 2 * (∑ i : Fin n, x i ^ 2) ^ k := by ring
      _ = (∑ i : Fin n, x i ^ 2) ^ 2 * ∑ j : Fin p, (MvPolynomial.eval x (f j).1) ^ 2 := by
          rw [hsum x]
      _ = ∑ j : Fin p, ((∑ i : Fin n, x i ^ 2) * MvPolynomial.eval x (f j).1) ^ 2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin p, (MvPolynomial.eval x (g j).1) ^ 2 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [g, hr2_eval]

end RealRudinClass

section ReproducingKernel

/-- Transitivity of `SO(n)` on unit vectors of `ℝ^n` for `2 ≤ n`: for any unit vectors `u, w`,
there exists `g ∈ SO(n)` with `g *ᵥ u = w`. -/
private lemma exists_specialOrthogonal_mulVec_eq {n : ℕ} (hn : 2 ≤ n)
    {u w : Fin n → ℝ} (hu : dotProduct u u = 1) (hw : dotProduct w w = 1) :
    ∃ g : Matrix.specialOrthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ u = w := by
  by_cases huw : u + w = 0
  · -- `w = -u`: pick a unit vector `v` orthogonal to `u` (using `2 ≤ n`) and compose reflections
    -- across `u` and `v`.
    have hw_eq : w = -u := eq_neg_of_add_eq_zero_right huw
    have hu_ne : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      intro h0
      have h1 : dotProduct u u = 0 := by
        have h0' : u = 0 := by ext j; simpa using congrFun (congrArg WithLp.ofLp h0) j
        simp [h0']
      linarith
    have hdim_orth : 1 ≤ Module.finrank ℝ (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)))ᗮ := by
      have hadd := Submodule.finrank_add_finrank_orthogonal
        (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)))
      have hspan : Module.finrank ℝ (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))) = 1 :=
        finrank_span_singleton hu_ne
      rw [finrank_euclideanSpace_fin, hspan] at hadd
      omega
    have hnt : Nontrivial (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)))ᗮ :=
      Module.nontrivial_of_finrank_pos
        (by omega : 0 < Module.finrank ℝ (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)))ᗮ)
    obtain ⟨⟨v_euc, hv_mem⟩, hv_ne⟩ :=
      exists_ne (0 : (ℝ ∙ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n)))ᗮ)
    have hv_euc_ne : v_euc ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    let v : Fin n → ℝ := (‖v_euc‖⁻¹ • v_euc).ofLp
    have hv_norm : dotProduct v v = 1 := by
      have hnv : ‖‖v_euc‖⁻¹ • v_euc‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_euc_ne)]
      have hsq : ‖‖v_euc‖⁻¹ • v_euc‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 :=
        EuclideanSpace.real_norm_sq_eq _
      rw [hnv, one_pow] at hsq
      simpa [dotProduct, sq] using hsq.symm
    have hvu : dotProduct v u = 0 := by
      have horth : ⟪WithLp.toLp 2 u, v_euc⟫_ℝ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hv_mem
      have hinner : ⟪WithLp.toLp 2 u, ‖v_euc‖⁻¹ • v_euc⟫_ℝ = 0 := by
        rw [inner_smul_right, horth, mul_zero]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hinner
      exact hinner
    refine ⟨TauCeti.reflectionPair v u 2 2 (by rw [hv_norm, mul_one]) (by rw [hu, mul_one]), ?_⟩
    rw [TauCeti.coe_reflectionPair, ← Matrix.mulVec_mulVec, TauCeti.reflectionMatrix_mulVec,
      TauCeti.reflectionMatrix_mulVec, hu, mul_one]
    have hsub : u - (2 : ℝ) • u = -u := by
      ext i; simp; ring
    rw [hsub, dotProduct_neg, hvu, neg_zero, mul_zero, zero_smul, sub_zero, hw_eq]
  · -- `u + w ≠ 0`: `TauCeti.reflectionMatrix_add_mulVec_reflectionMatrix_mulVec` directly!
    have hpos : 0 < dotProduct (u + w) (u + w) := by
      have hne_i : ∃ i : Fin n, (u + w) i ≠ 0 := by
        by_contra hall; push Not at hall; exact huw (funext hall)
      obtain ⟨i, hi⟩ := hne_i
      have hsum : dotProduct (u + w) (u + w) = ∑ j : Fin n, (u + w) j ^ 2 := by
        simp [dotProduct, sq]
      rw [hsum]
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hne0 : dotProduct (u + w) (u + w) ≠ 0 := hpos.ne'
    refine ⟨TauCeti.reflectionPair (u + w) u (2 / dotProduct (u + w) (u + w)) 2
      (div_mul_cancel₀ 2 hne0) (by rw [hu, mul_one]), ?_⟩
    rw [TauCeti.coe_reflectionPair, ← Matrix.mulVec_mulVec]
    exact TauCeti.reflectionMatrix_add_mulVec_reflectionMatrix_mulVec hu hw hne0

/-- An `SO(n)`-invariant continuous real function `F` that is homogeneous of even degree `2k`
is a constant multiple of `(∑ i, x i ^ 2) ^ k`. -/
theorem exists_const_mul_sum_sq_pow_of_so_invariant {n k : ℕ} (hn : 1 ≤ n)
    {F : (Fin n → ℝ) → ℝ}
    (hSO : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x : Fin n → ℝ),
      F ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x) = F x)
    (hhom : ∀ (t : ℝ) (x : Fin n → ℝ), F (t • x) = t ^ (2 * k) * F x) :
    ∃ c : ℝ, ∀ x : Fin n → ℝ, F x = c * (∑ i : Fin n, x i ^ 2) ^ k := by
  let e0 : Fin n → ℝ := Pi.single ⟨0, hn⟩ 1
  have he0_norm : dotProduct e0 e0 = 1 := by
    simp [e0, dotProduct, Pi.single_apply]
  refine ⟨F e0, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    have h0 := hhom 0 0
    simp only [zero_smul] at h0
    by_cases hk : k = 0
    · subst hk
      have hsum : (∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2) ^ 0 = 1 := by simp
      rw [hsum, mul_one]
      -- At `k = 0`, `F 0 = F (0 • e0) = 0^0 * F e0 = F e0`.
      simpa using hhom 0 e0
    · have hpow0 : (0 : ℝ) ^ (2 * k) = 0 := zero_pow (by omega)
      rw [hpow0, zero_mul] at h0
      have hsum0 : (∑ i : Fin n, (0 : Fin n → ℝ) i ^ 2) ^ k = 0 := by simp [hk]
      rw [h0, hsum0, mul_zero]
  · set r : ℝ := Real.sqrt (∑ i : Fin n, x i ^ 2)
    have hsum_pos : 0 < ∑ i : Fin n, x i ^ 2 := by
      have hne_i : ∃ i : Fin n, x i ≠ 0 := by
        by_contra hall; push Not at hall; exact hx (funext hall)
      obtain ⟨i, hi⟩ := hne_i
      exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hsum_pos
    let u : Fin n → ℝ := r⁻¹ • x
    have hu_norm : dotProduct u u = 1 := by
      have h1 : dotProduct u u = r⁻¹ ^ 2 * ∑ i : Fin n, x i ^ 2 := by
        simp only [u, dotProduct, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, inv_pow, Real.sq_sqrt hsum_pos.le, inv_mul_cancel₀ hsum_pos.ne']
    have hx_eq : x = r • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hFu : F u = F e0 := by
      by_cases hn2 : 2 ≤ n
      · obtain ⟨g, hg⟩ := exists_specialOrthogonal_mulVec_eq hn2 he0_norm hu_norm
        rw [← hg, hSO g e0]
      · have hn1 : n = 1 := by omega
        subst hn1
        have hu0 : u 0 ^ 2 = 1 := by simpa [dotProduct, sq] using hu_norm
        have hpm : u = e0 ∨ u = (-1 : ℝ) • e0 := by
          rcases sq_eq_one_iff.mp hu0 with h1 | hm1
          · left; ext i; fin_cases i; simp [e0, h1]
          · right; ext i; fin_cases i; simp [e0, hm1]
        rcases hpm with h1 | hm1
        · rw [h1]
        · rw [hm1, hhom (-1) e0, pow_mul, neg_one_sq, one_pow, one_mul]
    calc F x = F (r • u) := by rw [hx_eq]
      _ = r ^ (2 * k) * F u := hhom r u
      _ = F e0 * (r ^ 2) ^ k := by rw [hFu, pow_mul]; ring
      _ = F e0 * (∑ i : Fin n, x i ^ 2) ^ k := by rw [Real.sq_sqrt hsum_pos.le]

/-- Reproducing kernel `K(x, y) = ∑ j, φ_j(x) * φ_j(y)` associated to a family of real
homogeneous polynomials `φ : Fin q → P_ℝ(k, n)` (§1.5 Remark (b)). -/
noncomputable def reproducingKernel {n k q : ℕ}
    (φ : Fin q → MvPolynomial.homogeneousSubmodule (Fin n) ℝ k)
    (x y : Fin n → ℝ) : ℝ :=
  ∑ j : Fin q, MvPolynomial.eval x (φ j).1 * MvPolynomial.eval y (φ j).1

theorem reproducingKernel_apply {n k q : ℕ}
    (φ : Fin q → MvPolynomial.homogeneousSubmodule (Fin n) ℝ k)
    (x y : Fin n → ℝ) :
    reproducingKernel φ x y =
      ∑ j : Fin q, MvPolynomial.eval x (φ j).1 * MvPolynomial.eval y (φ j).1 := by rfl

/-- **§1.5 Remark (b) (abstract form)**: Let `1 ≤ n`, let `V` be a nonzero `SO(n)`-invariant
subspace of `P_ℝ(k, n)` equipped with an `SO(n)`-invariant real inner product `core`, and let
`φ : Module.Basis (Fin q) ℝ V` be a `core`-orthonormal basis of `V` (so `q = dim V`). Then:
1. The reproducing kernel `K(x, y) = ∑ j, φ_j(x) φ_j(y)` is `SO(n)`-invariant:
   `K(g *ᵥ x, g *ᵥ y) = K(x, y)` for all `g ∈ SO(n)`.
2. There exists `c > 0` such that `K(x, x) = c * (∑ i, x i ^ 2) ^ k` for all `x ∈ ℝⁿ`.
3. `RealRudinClass k n q` is nonempty. -/
theorem remark_b_reproducingKernel_and_realRudinClass {n k q : ℕ} (hn : 1 ≤ n)
    (V : Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k))
    (hV_ne : V ≠ ⊥)
    (hV_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (p : V),
      (⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
        p.1.2.linearSubst _⟩ : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) ∈ V)
    (core : InnerProductSpace.Core ℝ V)
    (hinner_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (p r : V),
      core.inner
        (⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
          p.1.2.linearSubst _⟩, hV_inv g p⟩ : V)
        (⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) r.1.1,
          r.1.2.linearSubst _⟩, hV_inv g r⟩ : V) = core.inner p r)
    (φ : Module.Basis (Fin q) ℝ V)
    (hφ_orth : ∀ i j : Fin q, core.inner (φ i) (φ j) = if i = j then 1 else 0) :
    (∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x y : Fin n → ℝ),
      reproducingKernel (fun j ↦ (φ j).1) ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)
        ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
      reproducingKernel (fun j ↦ (φ j).1) x y) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      reproducingKernel (fun j ↦ (φ j).1) x x = c * (∑ i : Fin n, x i ^ 2) ^ k) ∧
    (RealRudinClass k n q).Nonempty := by
  let T (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) : V →ₗ[ℝ] V :=
    { toFun := fun p ↦ ⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
        p.1.2.linearSubst _⟩, hV_inv g p⟩
      map_add' := fun p r ↦ Subtype.ext <| Subtype.ext <| map_add _ p.1.1 r.1.1
      map_smul' := fun c p ↦ Subtype.ext <| Subtype.ext <| by simp [MvPolynomial.smul_eq_C_mul] }
  have hinner_add_right (u v w : V) : core.inner u (v + w) = core.inner u v + core.inner u w := by
    have hsymm (a b : V) : core.inner a b = core.inner b a := by
      simpa using core.conj_inner_symm b a
    rw [hsymm u (v + w), core.add_left, hsymm v u, hsymm w u]
  have hinner_smul_right (u v : V) (c : ℝ) : core.inner u (c • v) = c * core.inner u v := by
    have hsymm (a b : V) : core.inner a b = core.inner b a := by
      simpa using core.conj_inner_symm b a
    rw [hsymm u (c • v), core.smul_left, starRingEnd_apply, star_trivial, hsymm v u]
  let innerBilin : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ core.inner u v
          map_add' := hinner_add_right u
          map_smul' := fun c v ↦ by simp [hinner_smul_right] }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ core.add_left u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by simp [core.smul_left] }
  have hK_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (x y : Fin n → ℝ),
      reproducingKernel (fun j ↦ (φ j).1) ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)
        ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
      reproducingKernel (fun j ↦ (φ j).1) x y := by
    intro g x y
    let ψ : Fin q → V := fun j ↦ T g (φ j)
    have hstep1 : reproducingKernel (fun j ↦ (φ j).1) ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x)
        ((g : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) =
        ∑ j : Fin q, MvPolynomial.eval x (ψ j).1.1 * MvPolynomial.eval y (ψ j).1.1 := by
      rw [reproducingKernel_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hψj : (ψ j).1.1 =
          MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) (φ j).1.1 := rfl
      rw [hψj, MvPolynomial.eval_linearSubst, MvPolynomial.eval_linearSubst]
    rw [hstep1, reproducingKernel_apply]
    let M : Matrix (Fin q) (Fin q) ℝ := Matrix.of fun i j ↦ φ.repr (ψ j) i
    have hM_orth : Mᵀ * M = 1 := by
      ext j₁ j₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hψ_orth : innerBilin (ψ j₁) (ψ j₂) = if j₁ = j₂ then 1 else 0 :=
        (hinner_inv g (φ j₁) (φ j₂)).trans (hφ_orth j₁ j₂)
      have hterm (i₁ : Fin q) :
          ∑ i₂ : Fin q, φ.repr (ψ j₁) i₁ * (φ.repr (ψ j₂) i₂ * innerBilin (φ i₁) (φ i₂)) =
            M i₁ j₁ * M i₁ j₂ := by
        rw [Finset.sum_eq_single i₁]
        · change φ.repr (ψ j₁) i₁ * (φ.repr (ψ j₂) i₁ * core.inner (φ i₁) (φ i₁)) = _
          rw [hφ_orth i₁ i₁, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]
          rfl
        · intro i₂ _ hi₂
          change φ.repr (ψ j₁) i₁ * (φ.repr (ψ j₂) i₂ * core.inner (φ i₁) (φ i₂)) = 0
          rw [hφ_orth i₁ i₂, ite_eq_right_iff.mpr fun h ↦ absurd h hi₂.symm, mul_zero, mul_zero]
        · exact fun h ↦ absurd (Finset.mem_univ i₁) h
      have hrhs : innerBilin (ψ j₁) (ψ j₂) = ∑ i₁ : Fin q, M i₁ j₁ * M i₁ j₂ := by
        conv_lhs => rw [← φ.sum_repr (ψ j₁)]
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
        conv_lhs => rw [← φ.sum_repr (ψ j₂)]
        simp only [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul]
        rw [← hterm i₁]
        exact Finset.sum_congr rfl fun i₂ _ ↦ mul_left_comm _ _ _
      rw [← hψ_orth, hrhs]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hMMt : M * Mᵀ = 1 := mul_eq_one_comm.mp hM_orth
    let Lx : V →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ MvPolynomial.eval x p.1.1
        map_add' := fun p r ↦ map_add _ _ _
        map_smul' := fun c p ↦ by simp [MvPolynomial.smul_eq_C_mul] }
    let Ly : V →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ MvPolynomial.eval y p.1.1
        map_add' := fun p r ↦ map_add _ _ _
        map_smul' := fun c p ↦ by simp [MvPolynomial.smul_eq_C_mul] }
    change ∑ j : Fin q, Lx (ψ j) * Ly (ψ j) = ∑ i : Fin q, Lx (φ i) * Ly (φ i)
    have hL (L : V →ₗ[ℝ] ℝ) (j : Fin q) : L (ψ j) = ∑ i : Fin q, M i j * L (φ i) := by
      conv_lhs => rw [← φ.sum_repr (ψ j)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]; rfl
    simp_rw [hL Lx, hL Ly, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i₁]
    · have horth : ∑ j : Fin q, M i₁ j * M i₁ j = 1 := by
        have h1 := congrArg (fun A : Matrix (Fin q) (Fin q) ℝ ↦ A i₁ i₁) hMMt
        simpa [Matrix.mul_apply] using h1
      calc ∑ j : Fin q, M i₁ j * Lx (φ i₁) * (M i₁ j * Ly (φ i₁))
          = (∑ j : Fin q, M i₁ j * M i₁ j) * (Lx (φ i₁) * Ly (φ i₁)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = Lx (φ i₁) * Ly (φ i₁) := by rw [horth, one_mul]
    · intro i₂ _ hi₂
      have horth : ∑ j : Fin q, M i₁ j * M i₂ j = 0 := by
        have h0 := congrArg (fun A : Matrix (Fin q) (Fin q) ℝ ↦ A i₁ i₂) hMMt
        simpa [Matrix.mul_apply, Ne.symm hi₂] using h0
      calc ∑ j : Fin q, M i₁ j * Lx (φ i₁) * (M i₂ j * Ly (φ i₂))
          = (∑ j : Fin q, M i₁ j * M i₂ j) * (Lx (φ i₁) * Ly (φ i₂)) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [horth, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ i₁) h
  -- Diagonal `x ↦ K(x, x)` is `SO(n)`-invariant and homogeneous of degree `2k`.
  let Kdiag : (Fin n → ℝ) → ℝ := fun x ↦ reproducingKernel (fun j ↦ (φ j).1) x x
  have hhom : ∀ (t : ℝ) (x : Fin n → ℝ), Kdiag (t • x) = t ^ (2 * k) * Kdiag x := by
    intro t x
    simp only [Kdiag, reproducingKernel_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hev : MvPolynomial.eval (t • x) (φ j).1.1 = t ^ k * MvPolynomial.eval x (φ j).1.1 := by
      simpa [smul_eq_mul] using (φ j).1.2.eval_smul t x
    rw [hev, pow_mul]; ring
  obtain ⟨c, hc⟩ := exists_const_mul_sum_sq_pow_of_so_invariant (k := k) (F := Kdiag) hn
    (fun g x ↦ hK_inv g x x) hhom
  -- Prove `0 < c` using `V ≠ ⊥`!
  have hc_pos : 0 < c := by
    obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_ne
    have hq_pos : 0 < q := by
      by_contra hq0
      have hq : q = 0 := by omega
      subst hq
      have hv_eq : (⟨v, hvV⟩ : V) = 0 := by
        rw [← φ.sum_repr ⟨v, hvV⟩]; simp
      exact hv0 (congrArg Subtype.val hv_eq)
    let j0 : Fin q := ⟨0, hq_pos⟩
    have hφ0_ne : (φ j0).1.1 ≠ 0 := by
      intro h0
      have h1 : φ j0 = 0 := Subtype.ext (Subtype.ext h0)
      have hnorm := hφ_orth j0 j0
      rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hnorm
      have hzero : core.inner 0 0 = 0 := by
        have := core.smul_left 0 0 (0 : ℝ)
        simpa using this
      linarith
    have hex_x : ∃ x : Fin n → ℝ, MvPolynomial.eval x (φ j0).1.1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hφ0_ne ((φ j0).1.2.eq_zero_of_forall_eval_eq_zero hall)
    obtain ⟨x, hx⟩ := hex_x
    have hKx_pos : 0 < Kdiag x := by
      rw [show Kdiag x = reproducingKernel (fun j ↦ (φ j).1) x x from rfl, reproducingKernel_apply]
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _)
        ⟨j0, Finset.mem_univ j0, mul_self_pos.mpr hx⟩
    rw [hc x] at hKx_pos
    have hsum_nonneg : 0 ≤ (∑ i : Fin n, x i ^ 2) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) k
    by_contra hc_le
    push Not at hc_le
    have : c * (∑ i : Fin n, x i ^ 2) ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_le hsum_nonneg
    linarith
  -- Construct the tuple `(fun j ↦ (Real.sqrt c)⁻¹ • (φ j).1)` in `RealRudinClass k n q`.
  refine ⟨hK_inv, ⟨c, hc_pos, hc⟩, ?_⟩
  let f : Fin q → MvPolynomial.homogeneousSubmodule (Fin n) ℝ k :=
    fun j ↦ (Real.sqrt c)⁻¹ • (φ j).1
  refine ⟨f, ?_, ?_⟩
  · have hli_V : LinearIndependent ℝ (fun j : Fin q ↦ φ j) := φ.linearIndependent
    have hli_sub : LinearIndependent ℝ (fun j : Fin q ↦ (φ j).1) :=
      hli_V.map' V.subtype (Submodule.ker_subtype V)
    rw [Fintype.linearIndependent_iff]
    intro a ha j
    have ha' : ∑ i : Fin q, (a i * (Real.sqrt c)⁻¹) • (φ i).1 = 0 := by
      simpa [f, smul_smul] using ha
    have hmul0 := Fintype.linearIndependent_iff.mp hli_sub (fun i ↦ a i * (Real.sqrt c)⁻¹) ha' j
    exact (mul_eq_zero.mp hmul0).resolve_right (inv_ne_zero (Real.sqrt_pos.mpr hc_pos).ne')
  · intro x
    have hsum : ∑ j : Fin q, (MvPolynomial.eval x (f j).1) ^ 2 = c⁻¹ * Kdiag x := by
      dsimp only [Kdiag]
      rw [reproducingKernel_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [f, SetLike.val_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rw [mul_pow, inv_pow, Real.sq_sqrt hc_pos.le, sq]
    rw [hsum, hc x, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]

end ReproducingKernel

section HarmonicSubspace

/-- The $L^2(S^{n-1})$ real inner product on `MvPolynomial.homogeneousSubmodule (Fin n) ℝ k`,
integrated against `uniformSphereMeasure (EuclideanSpace ℝ (Fin n))`. -/
noncomputable def realSphereL2Inner {n k : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) : ℝ :=
  ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp Q.1
    ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))

theorem realSphereL2Inner_def {n k : ℕ}
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :
    realSphereL2Inner P Q =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp Q.1
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [realSphereL2Inner]

private lemma continuous_eval_mvPolynomial_realSphere {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p) := by
  have h1 : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (x : EuclideanSpace ℝ (Fin n)).ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_subtype_val
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (p + q)) =
        fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p +
            MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp q := by ext x; simp
    rw [this]; exact hp.add hq
  | mul_X p i hp =>
    have : (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp (p * MvPolynomial.X i)) =
        fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p *
            (x : EuclideanSpace ℝ (Fin n)).ofLp i := by ext x; simp
    rw [this]; exact hp.mul ((continuous_apply i).comp h1)

private lemma integrable_eval_mul_eval_realSphere {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp p *
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp q)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) :=
  ((continuous_eval_mvPolynomial_realSphere p).mul
    (continuous_eval_mvPolynomial_realSphere q)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- $SO(n)$-invariance of `realSphereL2Inner`. -/
theorem realSphereL2Inner_linearSubst_so {n k : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (P Q : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :
    realSphereL2Inner
      ⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) P.1, P.2.linearSubst _⟩
      ⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) Q.1, Q.2.linearSubst _⟩ =
      realSphereL2Inner P Q := by
  let gO : Matrix.unitaryGroup (Fin n) ℝ := ⟨g.1, g.2.1⟩
  let e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv gO
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    Subtype.map e fun x hx ↦ by simpa using hx
  have hmap : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map f =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
    e.map_uniformSphereMeasure
  have hf_meas : Measurable f := e.continuous.measurable.subtype_map _
  have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp Q.1) :=
    (continuous_eval_mvPolynomial_realSphere P.1).mul (continuous_eval_mvPolynomial_realSphere Q.1)
  have hm := integral_map
    (μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    hf_meas.aemeasurable hcont.aestronglyMeasurable
  rw [hmap] at hm
  rw [realSphereL2Inner_def, realSphereL2Inner_def, hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have hfx : (f x : EuclideanSpace ℝ (Fin n)).ofLp =
      (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ (x : EuclideanSpace ℝ (Fin n)).ofLp := by
    change (e x.1).ofLp = _
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [MvPolynomial.eval_linearSubst, MvPolynomial.eval_linearSubst, hfx]

/-- Positive definiteness of `realSphereL2Inner` for `1 ≤ n`. -/
theorem realSphereL2Inner_self_eq_zero_iff {n k : ℕ} (hn : 1 ≤ n)
    (P : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :
    realSphereL2Inner P P = 0 ↔ P = 0 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  constructor
  · intro h0
    rw [realSphereL2Inner_def] at h0
    have hnn : 0 ≤ fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 :=
      fun x ↦ mul_self_nonneg _
    have hae := (integral_eq_zero_iff_of_nonneg hnn
      (integrable_eval_mul_eval_realSphere P.1 P.1)).mp h0
    have hcont : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
          MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1) :=
      (continuous_eval_mvPolynomial_realSphere P.1).mul
        (continuous_eval_mvPolynomial_realSphere P.1)
    -- `uniformSphereMeasure` has full support `univ`, so an a.e. zero continuous function is 0.
    have hzero_sphere : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        MvPolynomial.eval (x : EuclideanSpace ℝ (Fin n)).ofLp P.1 = 0 := by
      intro x
      by_contra hxne
      have hopen : IsOpen {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
            MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 ≠ 0} :=
        isOpen_ne_fun hcont continuous_const
      have hmem : x ∈ {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
          MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
            MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 ≠ 0} :=
        mul_ne_zero hxne hxne
      have hsupp : x ∈ (TauCeti.Probability.uniformSphereMeasure
          (EuclideanSpace ℝ (Fin n))).support := by
        rw [TauCeti.Probability.support_uniformSphereMeasure]; exact Set.mem_univ x
      have hpos : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))
          {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
            MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 *
              MvPolynomial.eval (y : EuclideanSpace ℝ (Fin n)).ofLp P.1 ≠ 0} ≠ 0 :=
        ((Measure.mem_support_iff_forall x).mp hsupp _ (hopen.mem_nhds hmem)).ne'
      exact hpos (ae_iff.mp hae)
    apply Subtype.ext
    refine P.2.eq_zero_of_forall_eval_eq_zero fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      by_cases hk : k = 0
      · subst hk
        let v0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
        let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨v0, by
            rw [mem_sphere_zero_iff_norm]
            have hsq : ‖v0‖ ^ 2 = 1 := by
              rw [EuclideanSpace.real_norm_sq_eq]; simp [v0, PiLp.single_apply]
            nlinarith [norm_nonneg v0]⟩
        have h0' := P.2.eval_smul (0 : ℝ) (e0 : EuclideanSpace ℝ (Fin n)).ofLp
        simpa [hzero_sphere e0] using h0'
      · have h0' := P.2.eval_smul (0 : ℝ) (0 : Fin n → ℝ)
        simpa [zero_pow hk] using h0'
    · let vx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
      have hvx : vx ≠ 0 := fun h ↦ hx (by simpa [vx] using congrArg WithLp.ofLp h)
      let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        ⟨‖vx‖⁻¹ • vx, by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvx)]⟩
      have hx_eq : x = ‖vx‖ • (u : EuclideanSpace ℝ (Fin n)).ofLp := by
        ext i; simp [u, vx, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hvx)]
      rw [hx_eq]
      have hsc := P.2.eval_smul ‖vx‖ (u : EuclideanSpace ℝ (Fin n)).ofLp
      simpa [hzero_sphere u] using hsc
  · rintro rfl; simp [realSphereL2Inner_def]

/-- The harmonic subspace `H(k, n)` as a submodule of `homogeneousSubmodule (Fin n) ℝ k`. -/
noncomputable def harmonicInHomogeneous (n k : ℕ) :
    Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) :=
  (MvPolynomial.harmonicSubmodule (Fin n) ℝ k).comap
    (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).subtype

theorem mem_harmonicInHomogeneous_iff {n k : ℕ}
    {p : MvPolynomial.homogeneousSubmodule (Fin n) ℝ k} :
    p ∈ harmonicInHomogeneous n k ↔ p.1 ∈ MvPolynomial.harmonicSubmodule (Fin n) ℝ k :=
  Iff.rfl

/-- `harmonicInHomogeneous n k` has the same dimension as `harmonicSubmodule (Fin n) ℝ k`. -/
theorem finrank_harmonicInHomogeneous (n k : ℕ) :
    Module.finrank ℝ (harmonicInHomogeneous n k) =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) := by
  let e : harmonicInHomogeneous n k ≃ₗ[ℝ] MvPolynomial.harmonicSubmodule (Fin n) ℝ k :=
    { toFun := fun p ↦ ⟨p.1.1, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, MvPolynomial.harmonicSubmodule_le_homogeneousSubmodule k p.2⟩, p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq

/-- Exact factorial dimension formula for `P(k, n)` (§1.5 Remark (b)):
for `1 ≤ n`, `dim P(k, n) * (k! * (n - 1)!) = (k + n - 1)!`. -/
theorem finrank_homogeneousSubmodule_mul_factorial {n k : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) *
        (k.factorial * (n - 1).factorial) =
      (k + n - 1).factorial := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    show n + k - 1 = k + n - 1 by omega]
  have hch := Nat.choose_mul_factorial_mul_factorial (show k ≤ k + n - 1 by omega)
  rw [show k + n - 1 - k = n - 1 by omega] at hch
  simpa [mul_assoc] using hch

/-- Exact factorial dimension formula for `H(k, n)` (§1.5 Remark (b)):
for `3 ≤ n`, `dim H(k, n) * ((n - 2)! * k!) = (2 * k + n - 2) * (n + k - 3)!`. -/
theorem finrank_harmonicSubmodule_mul_factorial {n k : ℕ} (hn : 3 ≤ n) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) *
        ((n - 2).factorial * k.factorial) =
      (2 * k + n - 2) * (n + k - 3).factorial := by
  match k with
  | 0 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_zero_right, one_mul, Nat.factorial_zero, mul_one]
    have hfac : (n - 2) * (n - 3).factorial = (n - 2).factorial := by
      have : n - 2 = (n - 3) + 1 := by omega
      conv_rhs => rw [this, Nat.factorial_succ]
      rw [← this]
    simpa [Nat.add_zero] using hfac.symm
  | 1 =>
    rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin,
      Nat.multichoose_one_right, Nat.factorial_one, mul_one]
    have h1 : 2 * 1 + n - 2 = n := by omega
    have h2 : n + 1 - 3 = n - 2 := by omega
    rw [h1, h2]
  | e + 2 =>
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hadd := MvPolynomial.finrank_harmonicSubmodule_add_finrank (σ := Fin n) (K := ℝ) e
    have hP2 := finrank_homogeneousSubmodule_mul_factorial (n := n) (k := e + 2) (by omega)
    have hP0 := finrank_homogeneousSubmodule_mul_factorial (n := n) (k := e) (by omega)
    set H := Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ (e + 2))
    set P2 := Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (e + 2))
    set P0 := Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ e)
    -- Multiply `H + P0 = P2` by `(n - 1)! * (e + 2)!`.
    have hmul : (H + P0) * ((n - 1).factorial * (e + 2).factorial) =
        P2 * ((n - 1).factorial * (e + 2).factorial) := congrArg (· * _) hadd
    have hP2' : P2 * ((n - 1).factorial * (e + 2).factorial) = (e + 2 + n - 1).factorial := by
      simpa [mul_comm (n - 1).factorial] using hP2
    have hP0' : P0 * ((n - 1).factorial * (e + 2).factorial) =
        (e + 2) * (e + 1) * (e + n - 1).factorial := by
      have he2 : (e + 2).factorial = (e + 2) * (e + 1) * e.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      calc P0 * ((n - 1).factorial * (e + 2).factorial)
          = (e + 2) * (e + 1) * (P0 * (e.factorial * (n - 1).factorial)) := by rw [he2]; ring
        _ = (e + 2) * (e + 1) * (e + n - 1).factorial := by rw [hP0]
    have hfac1 : (e + 2 + n - 1).factorial =
        (e + n + 1) * (e + n) * (e + n - 1).factorial := by
      have ha : e + 2 + n - 1 = (e + n) + 1 := by omega
      have hb : e + n = (e + n - 1) + 1 := by omega
      rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
      have : e + n - 1 + 1 = e + n := by omega
      rw [this]; ring
    have hfac_n : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have : n - 1 = (n - 2) + 1 := by omega
      conv_lhs => rw [this, Nat.factorial_succ]
      rw [← this]
    have hsub : H * ((n - 1) * ((n - 2).factorial * (e + 2).factorial)) =
        (n - 1) * (2 * (e + 2) + n - 2) * (e + n - 1).factorial := by
      have h1 : H * ((n - 1).factorial * (e + 2).factorial) +
          (e + 2) * (e + 1) * (e + n - 1).factorial =
          (e + n + 1) * (e + n) * (e + n - 1).factorial := by
        rw [← hP0', ← hfac1, ← hP2', ← add_mul, hmul]
      have h2 : (e + n + 1) * (e + n) =
          (e + 2) * (e + 1) + (n - 1) * (2 * (e + 2) + n - 2) := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega, show 2 ≤ 2 * (e + 2) + n by omega]
        ring
      rw [hfac_n, mul_assoc] at h1
      rw [h2, add_mul] at h1
      have h3 : H * ((n - 1) * ((n - 2).factorial * (e + 2).factorial)) =
          (n - 1) * (2 * (e + 2) + n - 2) * (e + n - 1).factorial := by linarith
      exact h3
    have hcancel : n - 1 ≠ 0 := by omega
    have hfinal : (n - 1) * (H * ((n - 2).factorial * (e + 2).factorial)) =
        (n - 1) * ((2 * (e + 2) + n - 2) * (n + (e + 2) - 3).factorial) := by
      rw [show n + (e + 2) - 3 = e + n - 1 by omega]
      linarith [hsub]
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n - 1) hfinal

/-- **§1.5 Remark (b) instantiated on the harmonic space $H(k, n)$**:
For `1 ≤ n` with `2 ≤ n ∨ k ≤ 1` (ensuring `H(k, n) ≠ ⊥`), the real Rudin class
`RealRudinClass k n (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k))`
is nonempty. -/
theorem realRudinClass_harmonic_nonempty {n k : ℕ} (hn : 1 ≤ n) (hnt : 2 ≤ n ∨ k ≤ 1) :
    (RealRudinClass k n
      (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k))).Nonempty := by
  let V := harmonicInHomogeneous n k
  -- Equip `V` with the `L^2(S^{n-1})` inner product via `InnerProductSpace.ofCore`.
  let core : InnerProductSpace.Core ℝ V :=
    { inner := fun p q ↦ realSphereL2Inner p.1 q.1
      conj_inner_symm := fun p q ↦ by
        simp only [starRingEnd_apply, star_trivial, realSphereL2Inner_def, mul_comm]
      re_inner_nonneg := fun p ↦ by
        simp only [RCLike.re_to_real, realSphereL2Inner_def]
        exact integral_nonneg fun x ↦ mul_self_nonneg _
      definite := fun p hp ↦ Subtype.ext ((realSphereL2Inner_self_eq_zero_iff hn p.1).mp hp)
      add_left := fun p q r ↦ by
        simp only [realSphereL2Inner_def, Submodule.coe_add, map_add, add_mul]
        exact integral_add (integrable_eval_mul_eval_realSphere p.1.1 r.1.1)
          (integrable_eval_mul_eval_realSphere q.1.1 r.1.1)
      smul_left := fun p q c ↦ by
        simp only [realSphereL2Inner_def, SetLike.val_smul, MvPolynomial.smul_eq_C_mul,
          map_mul, MvPolynomial.eval_C, starRingEnd_apply, star_trivial, mul_assoc]
        exact integral_const_mul c _ }
  let _ : NormedAddCommGroup V := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℝ V := InnerProductSpace.ofCore core.toCore
  have hV_dim : Module.finrank ℝ V =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k) :=
    finrank_harmonicInHomogeneous n k
  have hV_ne : V ≠ ⊥ := by
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hpos : 0 < Module.finrank ℝ V := by
      rw [hV_dim]
      rcases hnt with hn2 | hk1
      · by_cases hk1' : k ≤ 1
        · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one hk1', Fintype.card_fin,
            Nat.multichoose_eq]
          exact Nat.choose_pos (by omega)
        · obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
          rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin]
          have hlt : n.multichoose e < n.multichoose (e + 2) := by
            rw [Nat.multichoose_eq, Nat.multichoose_eq]
            have h1 : (n + e - 1).choose e ≤ (n + (e + 1) - 1).choose (e + 1) := by
              rw [show n + (e + 1) - 1 = (n + e - 1) + 1 by omega, Nat.choose_succ_succ]
              exact Nat.le_add_right _ _
            have h2 : (n + (e + 1) - 1).choose (e + 1) < (n + (e + 2) - 1).choose (e + 2) := by
              rw [show n + (e + 2) - 1 = (n + (e + 1) - 1) + 1 by omega, Nat.choose_succ_succ]
              have hpos' : 0 < (n + (e + 1) - 1).choose (e + 2) :=
                Nat.choose_pos (by omega)
              exact Nat.lt_add_of_pos_right hpos'
            exact lt_of_le_of_lt h1 h2
          exact Nat.sub_pos_of_lt hlt
      · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one hk1, Fintype.card_fin,
          Nat.multichoose_eq]
        exact Nat.choose_pos (by omega)
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  have hV_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (p : V),
      (⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
        p.1.2.linearSubst _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) ∈ V := by
    intro g p
    have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp g.2.1
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    exact MvPolynomial.linearSubst_mem_harmonicSubmodule hmul p.2
  have hinner_inv : ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (p r : V),
      core.inner
        (⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
          p.1.2.linearSubst _⟩, hV_inv g p⟩ : V)
        (⟨⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) r.1.1,
          r.1.2.linearSubst _⟩, hV_inv g r⟩ : V) =
        core.inner p r :=
    fun g p r ↦ realSphereL2Inner_linearSubst_so g p.1 r.1
  let φ₀ : OrthonormalBasis
      (Fin (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin n) ℝ k))) ℝ V :=
    (stdOrthonormalBasis ℝ V).reindex (finCongr hV_dim)
  have hφ_orth : ∀ i j, core.inner (φ₀.toBasis i) (φ₀.toBasis j) = if i = j then 1 else 0 := by
    intro i j
    change ⟪φ₀ i, φ₀ j⟫_ℝ = if i = j then 1 else 0
    exact orthonormal_iff_ite.mp φ₀.orthonormal i j
  exact (remark_b_reproducingKernel_and_realRudinClass hn V hV_ne hV_inv core hinner_inv
    φ₀.toBasis hφ_orth).2.2

/-- **§1.5 Remark (b) (`main.tex:422-424`)**: for `2 ≤ n` and `2 ≤ k`, the `SO(n)`-representation
on real homogeneous polynomials `homogeneousSubmodule (Fin n) ℝ k` is reducible: the harmonic
subspace `harmonicInHomogeneous n k` is a proper nonzero `SO(n)`-invariant submodule. -/
theorem exists_proper_so_invariant_submodule_homogeneousSubmodule {n k : ℕ}
    (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ∃ V : Submodule ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k),
      V ≠ ⊥ ∧ V ≠ ⊤ ∧
      ∀ (g : Matrix.specialOrthogonalGroup (Fin n) ℝ) (p : V),
        (⟨MvPolynomial.linearSubst (g : Matrix (Fin n) (Fin n) ℝ) p.1.1,
          p.1.2.linearSubst _⟩ :
          MvPolynomial.homogeneousSubmodule (Fin n) ℝ k) ∈ V := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  refine ⟨harmonicInHomogeneous n (e + 2), ?_, ?_, fun g p ↦ ?_⟩
  · intro hbot
    have h0 : Module.finrank ℝ (harmonicInHomogeneous n (e + 2)) = 0 := by
      rw [hbot, finrank_bot]
    rw [finrank_harmonicInHomogeneous, MvPolynomial.finrank_harmonicSubmodule_add_two,
      Fintype.card_fin] at h0
    have hlt : n.multichoose e < n.multichoose (e + 2) := by
      rw [Nat.multichoose_eq, Nat.multichoose_eq]
      have h1 : (n + e - 1).choose e ≤ (n + (e + 1) - 1).choose (e + 1) := by
        rw [show n + (e + 1) - 1 = (n + e - 1) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      have h2 : (n + (e + 1) - 1).choose (e + 1) < (n + (e + 2) - 1).choose (e + 2) := by
        rw [show n + (e + 2) - 1 = (n + (e + 1) - 1) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
      exact lt_of_le_of_lt h1 h2
    omega
  · intro htop
    have htop_dim : Module.finrank ℝ (harmonicInHomogeneous n (e + 2)) =
        Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ (e + 2)) := by
      rw [htop, finrank_top]
    rw [finrank_harmonicInHomogeneous] at htop_dim
    have hadd := MvPolynomial.finrank_harmonicSubmodule_add_finrank (σ := Fin n) (K := ℝ) e
    have hpos_e : 0 < Module.finrank ℝ (MvPolynomial.homogeneousSubmodule (Fin n) ℝ e) := by
      rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
      exact Nat.choose_pos (by omega)
    omega
  · have hmul : (g : Matrix (Fin n) (Fin n) ℝ) * (g : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
      have hu := Matrix.mem_unitaryGroup_iff.mp g.2.1
      rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hu
    exact MvPolynomial.linearSubst_mem_harmonicSubmodule hmul p.2

end HarmonicSubspace

section RemarkC

/-- **§1.5 Remark (c) (odd power identity)**:
`(x₀² + x₁²)^(2m + 1) = (x₀ (x₀² + x₁²)^m)² + (x₁ (x₀² + x₁²)^m)²`. -/
theorem norm_sq_fin_two_pow_odd (m : ℕ) (x : Fin 2 → ℝ) :
    (x 0 ^ 2 + x 1 ^ 2) ^ (2 * m + 1) =
      (x 0 * (x 0 ^ 2 + x 1 ^ 2) ^ m) ^ 2 + (x 1 * (x 0 ^ 2 + x 1 ^ 2) ^ m) ^ 2 := by
  ring

/-- **§1.5 Remark (c) (even power identity)**:
`(x₀² + x₁²)^(2m) = ((x₀² + x₁²)^m)²`. -/
theorem norm_sq_fin_two_pow_even (m : ℕ) (x : Fin 2 → ℝ) :
    (x 0 ^ 2 + x 1 ^ 2) ^ (2 * m) = ((x 0 ^ 2 + x 1 ^ 2) ^ m) ^ 2 := by
  ring

/-- **§1.5 Remark (c)**: `RealRudinClass (2 * m + 1) 2 2` is nonempty for every `m : ℕ`. -/
theorem realRudinClass_fin_two_odd_nonempty (m : ℕ) :
    (RealRudinClass (2 * m + 1) 2 2).Nonempty := by
  induction m with
  | zero =>
    let f : Fin 2 → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 1 :=
      fun j ↦ ⟨MvPolynomial.X j, MvPolynomial.isHomogeneous_X ℝ j⟩
    refine ⟨f, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 1 ↦
        MvPolynomial.eval (Pi.single j 1) p.1) hc
      simp [f, Pi.single_apply] at h
      fin_cases j <;> simpa using h
    · intro x
      simp [f, Fin.sum_univ_two]
  | succ m ih =>
    simpa [Nat.mul_succ, Nat.add_assoc] using realRudinClass_add_two_nonempty (by omega) ih

/-- **§1.5 Remark (c)**: `RealRudinClass (2 * m) 2 1` is nonempty for every `m : ℕ`. -/
theorem realRudinClass_fin_two_even_nonempty (m : ℕ) :
    (RealRudinClass (2 * m) 2 1).Nonempty := by
  induction m with
  | zero =>
    let f : Fin 1 → MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 0 :=
      fun _ ↦ ⟨1, MvPolynomial.isHomogeneous_one (Fin 2) ℝ⟩
    refine ⟨f, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc j
      fin_cases j
      have h := congrArg (fun p : MvPolynomial.homogeneousSubmodule (Fin 2) ℝ 0 ↦
        MvPolynomial.eval 0 p.1) hc
      simpa [f] using h
    · intro x
      simp [f]
  | succ m ih =>
    simpa [Nat.mul_succ] using realRudinClass_add_two_nonempty (by omega) ih

end RemarkC

end Papers.arxiv_2107_08081
