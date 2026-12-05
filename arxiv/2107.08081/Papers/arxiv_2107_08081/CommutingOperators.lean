module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Orthogonal Block Characteristic Polynomials and Simultaneous Diagonalization (§2.5 Foundations)

This file provides general linear-algebraic and spectral foundations used in the restricted
root-space decomposition (§2.5) and concrete symmetric-pair examples (§2.3, §2.6, §2.9) of
Mustapha Raïs, *Discriminants et sommes de carrés* (`arXiv:2107.08081v1`):

1. Determinant/characteristic-polynomial sign identity `linearMap_det_eq_sign_charpoly_coeff_zero`
   and scalar characteristic polynomial `charpoly_smul_id`.
2. Dimension additivity (`finrank_eq_sum_of_pairwise_orthogonal`) and characteristic-polynomial
   factorization (`charpoly_eq_prod_of_pairwise_orthogonal`,
   `charpoly_eq_prod_pow_of_pairwise_orthogonal_smul`) for orthogonal direct sums of invariant
   subspaces of a finite-dimensional real inner product space.
3. Simultaneous orthogonal weight-space diagonalization
   (`exists_finset_iSup_commutingWeightSpace_eq_top`) of a commuting linear family of symmetric
   operators on a finite-dimensional real inner product space, together with equality up to sign
   `dual_eq_or_eq_neg_of_sq_eq` for real linear forms with identical squares.
4. Openness and density (`isOpen_and_dense_forall_dual_ne_zero`) of the complement of finitely many
   nonzero linear hyperplanes.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_08081

open Matrix Module Polynomial Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Determinant and orthogonal block characteristic-polynomial helpers -/

section DetAndBlockCharpoly

/-- For a linear endomorphism `f` of a finite-dimensional real vector space `M`,
`det f = (-1) ^ finrank ℝ M * f.charpoly.coeff 0`. -/
theorem linearMap_det_eq_sign_charpoly_coeff_zero {M : Type*}
    [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M] (f : M →ₗ[ℝ] M) :
    LinearMap.det f = (-1 : ℝ) ^ Module.finrank ℝ M * f.charpoly.coeff 0 := by
  let b := Module.finBasis ℝ M
  rw [← LinearMap.det_toMatrix b, ← LinearMap.charpoly_toMatrix f b,
    Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]

/-- Characteristic polynomial of a scalar endomorphism `c • id` on `M`. -/
theorem charpoly_smul_id {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (c : ℝ) :
    (c • LinearMap.id : M →ₗ[ℝ] M).charpoly =
      (Polynomial.X - Polynomial.C c) ^ Module.finrank ℝ M := by
  have hsub : (c • LinearMap.id : M →ₗ[ℝ] M) = (0 : Module.End ℝ M) - (-c) • 1 := by
    ext v; simp
  rw [hsub, LinearMap.charpoly_sub_smul, LinearMap.charpoly_zero]
  simp [sub_eq_add_neg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If `U ⊔ V = ⊤` and `U ⊥ V`, any vector orthogonal to `V` lies in `U`. -/
theorem mem_of_sup_eq_top_of_orthogonal (U V : Submodule ℝ E)
    (hsup : U ⊔ V = ⊤) (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0)
    {x : E} (hx : ∀ v ∈ V, ⟪x, v⟫_ℝ = 0) : x ∈ U := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top : x ∈ U ⊔ V)
  have hv0 : ⟪v, v⟫_ℝ = 0 := by
    have h1 := hx v hv
    rwa [inner_add_left, horth u hu v hv, zero_add] at h1
  rw [inner_self_eq_zero.mp hv0, add_zero]
  exact hu

omit [FiniteDimensional ℝ E] in
/-- Two orthogonal submodules of a real inner product space are disjoint, and `↥(U ⊔ V)` is
linearly equivalent to `↥U × ↥V`. -/
noncomputable def orthogonalSupEquivProd (U V : Submodule ℝ E)
    (horth : ∀ u ∈ U, ∀ v ∈ V, ⟪u, v⟫_ℝ = 0) :
    (↥U × ↥V) ≃ₗ[ℝ] ↥(U ⊔ V) :=
  LinearEquiv.ofBijective
    { toFun := fun p ↦ ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
      map_add' := fun p q ↦ Subtype.ext <| by simp [add_add_add_comm]
      map_smul' := fun c p ↦ Subtype.ext <| by simp [smul_add] }
    ⟨fun p q hpq ↦ by
      have hval : p.1.1 + p.2.1 = q.1.1 + q.2.1 := congrArg Subtype.val hpq
      have hsum : (p.1.1 - q.1.1) + (p.2.1 - q.2.1) = 0 := by
        calc (p.1.1 - q.1.1) + (p.2.1 - q.2.1)
            = (p.1.1 + p.2.1) - (q.1.1 + q.2.1) := by abel
          _ = 0 := sub_eq_zero.mpr hval
      have hu : p.1.1 - q.1.1 ∈ U := U.sub_mem p.1.2 q.1.2
      have hv : p.2.1 - q.2.1 ∈ V := V.sub_mem p.2.2 q.2.2
      have h0 : ⟪p.1.1 - q.1.1, p.1.1 - q.1.1⟫_ℝ = 0 := by
        have heq : p.1.1 - q.1.1 = -(p.2.1 - q.2.1) := eq_neg_of_add_eq_zero_left hsum
        calc ⟪p.1.1 - q.1.1, p.1.1 - q.1.1⟫_ℝ
            = ⟪p.1.1 - q.1.1, -(p.2.1 - q.2.1)⟫_ℝ := congrArg (⟪p.1.1 - q.1.1, ·⟫_ℝ) heq
          _ = -⟪p.1.1 - q.1.1, p.2.1 - q.2.1⟫_ℝ := inner_neg_right _ _
          _ = 0 := by rw [horth _ hu _ hv, neg_zero]
      have hu0 : p.1.1 = q.1.1 := sub_eq_zero.mp (inner_self_eq_zero.mp h0)
      have hv0 : p.2.1 = q.2.1 := by
        rw [hu0, sub_self, zero_add] at hsum
        exact sub_eq_zero.mp hsum
      exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0),
     fun z ↦ by
      obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp z.2
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext huv⟩⟩

/-- Dimension additivity for a finite supremum of pairwise orthogonal submodules. -/
theorem finrank_biSup_eq_sum_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ E)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0) :
    Module.finrank ℝ ↥(⨆ i ∈ s, W i) = ∑ i ∈ s, Module.finrank ℝ (W i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs_orth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0 :=
      horth.mono (by simp)
    have ha_orth : ∀ u ∈ W a, ∀ v ∈ (⨆ i ∈ s, W i), ⟪u, v⟫_ℝ = 0 := by
      intro u hu
      have hle : (⨆ i ∈ s, W i) ≤ (ℝ ∙ u)ᗮ := by
        refine iSup₂_le fun i hi y hy ↦ ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact horth (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi)) u hu y hy
      intro v hv
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih hs_orth, ← Module.finrank_prod]
    exact (orthogonalSupEquivProd (W a) (⨆ i ∈ s, W i) ha_orth).symm.finrank_eq

/-- Dimension formula when `E` is the orthogonal direct sum of `(W i)_{i ∈ s}`. -/
theorem finrank_eq_sum_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ E)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hspan : (⨆ i ∈ s, W i) = ⊤) :
    Module.finrank ℝ E = ∑ i ∈ s, Module.finrank ℝ (W i) := by
  rw [← finrank_top, ← hspan, finrank_biSup_eq_sum_of_pairwise_orthogonal s W horth]

/-- Characteristic-polynomial factorization on a finite supremum of `T`-invariant pairwise
orthogonal submodules. -/
theorem charpoly_restrict_biSup_eq_prod {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ E)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (T : E →ₗ[ℝ] E)
    (hT : ∀ i (x : E), x ∈ W i → T x ∈ W i) :
    have hinv : ∀ x ∈ (⨆ i ∈ s, W i), T x ∈ (⨆ i ∈ s, W i) := fun x hx ↦ by
      have hle : (⨆ i ∈ s, W i) ≤ (⨆ i ∈ s, W i).comap T :=
        iSup₂_le fun i hi y hy ↦ le_biSup W hi (hT i y hy)
      exact hle hx
    (T.restrict hinv).charpoly = ∏ i ∈ s, (T.restrict (hT i)).charpoly := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro hinv
    have : Subsingleton ↥(⨆ i ∈ (∅ : Finset ι), W i) := by
      simp only [Finset.notMem_empty, iSup_false, iSup_bot]
      infer_instance
    rw [Finset.prod_empty]
    exact Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _)
      (by rw [LinearMap.charpoly_natDegree, Module.finrank_zero_of_subsingleton])
  | insert a s ha ih =>
    intro hinv
    have hs_orth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0 :=
      horth.mono (by simp)
    have hinv_s : ∀ x ∈ (⨆ i ∈ s, W i), T x ∈ (⨆ i ∈ s, W i) := fun x hx ↦ by
      have hle : (⨆ i ∈ s, W i) ≤ (⨆ i ∈ s, W i).comap T :=
        iSup₂_le fun i hi y hy ↦ le_biSup W hi (hT i y hy)
      exact hle hx
    have ha_orth : ∀ u ∈ W a, ∀ v ∈ (⨆ i ∈ s, W i), ⟪u, v⟫_ℝ = 0 := by
      intro u hu
      have hle : (⨆ i ∈ s, W i) ≤ (ℝ ∙ u)ᗮ := by
        refine iSup₂_le fun i hi y hy ↦ ?_
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact horth (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hi)
          (fun h ↦ ha (h ▸ hi)) u hu y hy
      intro v hv
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)
    let e₀ := orthogonalSupEquivProd (W a) (⨆ i ∈ s, W i) ha_orth
    have heq_sup : (⨆ i ∈ insert a s, W i) = W a ⊔ (⨆ i ∈ s, W i) := Finset.iSup_insert a s W
    let eSup : ↥(W a ⊔ (⨆ i ∈ s, W i)) ≃ₗ[ℝ] ↥(⨆ i ∈ insert a s, W i) :=
      LinearEquiv.ofEq _ _ heq_sup.symm
    let e := e₀.trans eSup
    have hconj : e.conj ((T.restrict (hT a)).prodMap (T.restrict hinv_s)) = T.restrict hinv := by
      apply LinearMap.ext
      intro z
      obtain ⟨p, rfl⟩ := e.surjective z
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      apply Subtype.ext
      change T p.1.1 + T p.2.1 = T (p.1.1 + p.2.1)
      exact (map_add T p.1.1 p.2.1).symm
    have hcp : (T.restrict hinv).charpoly =
        (T.restrict (hT a)).charpoly * (T.restrict hinv_s).charpoly :=
      (congrArg LinearMap.charpoly hconj.symm).trans
        ((LinearEquiv.charpoly_conj e _).trans (LinearMap.charpoly_prodMap _ _))
    rw [hcp, ih hs_orth, Finset.prod_insert ha]

/-- Characteristic-polynomial factorization when `E` is the orthogonal direct sum of `T`-invariant
submodules `(W i)_{i ∈ s}`. -/
theorem charpoly_eq_prod_of_pairwise_orthogonal {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ E)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hspan : (⨆ i ∈ s, W i) = ⊤)
    (T : E →ₗ[ℝ] E)
    (hT : ∀ i (x : E), x ∈ W i → T x ∈ W i) :
    T.charpoly = ∏ i ∈ s, (T.restrict (hT i)).charpoly := by
  have hinv : ∀ x ∈ (⨆ i ∈ s, W i), T x ∈ (⨆ i ∈ s, W i) := fun x _ ↦ by simp [hspan]
  let eTop : ↥(⨆ i ∈ s, W i) ≃ₗ[ℝ] E :=
    (LinearEquiv.ofEq _ _ hspan).trans Submodule.topEquiv
  have hconj : eTop.conj (T.restrict hinv) = T := by
    ext x
    obtain ⟨y, rfl⟩ := eTop.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    rfl
  have hcp : T.charpoly = (T.restrict hinv).charpoly :=
    (congrArg LinearMap.charpoly hconj.symm).trans
      (LinearEquiv.charpoly_conj eTop (T.restrict hinv))
  rw [hcp, charpoly_restrict_biSup_eq_prod s W horth T hT]

/-- Characteristic polynomial of `T` when `E = ⨁_{i ∈ s} W i` orthogonally and
`T|_{W i} = c i • id`. -/
theorem charpoly_eq_prod_pow_of_pairwise_orthogonal_smul {ι : Type*} (s : Finset ι)
    (W : ι → Submodule ℝ E) (c : ι → ℝ)
    (horth : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, ⟪x, y⟫_ℝ = 0)
    (hspan : (⨆ i ∈ s, W i) = ⊤)
    (T : E →ₗ[ℝ] E)
    (hT : ∀ i ∈ s, ∀ x ∈ W i, T x = c i • x) :
    T.charpoly = ∏ i ∈ s, (Polynomial.X - Polynomial.C (c i)) ^ Module.finrank ℝ (W i) := by
  classical
  let W' : ι → Submodule ℝ E := fun i ↦ if i ∈ s then W i else ⊥
  have horth' : (s : Set ι).Pairwise fun i j ↦ ∀ x ∈ W' i, ∀ y ∈ W' j, ⟪x, y⟫_ℝ = 0 := by
    intro i hi j hj hij x hx y hy
    simp only [W', Finset.mem_coe.mp hi, Finset.mem_coe.mp hj, ↓reduceIte] at hx hy
    exact horth hi hj hij x hx y hy
  have hspan' : (⨆ i ∈ s, W' i) = ⊤ := by
    rw [← hspan]
    exact iSup_congr fun i ↦ iSup_congr fun hi ↦ by simp [W', hi]
  have hinv' : ∀ i (x : E), x ∈ W' i → T x ∈ W' i := fun i x hx ↦ by
    by_cases hi : i ∈ s
    · simp only [W', hi, ↓reduceIte] at hx ⊢
      rw [hT i hi x hx]; exact (W i).smul_mem (c i) hx
    · simp only [W', hi, ↓reduceIte, Submodule.mem_bot] at hx ⊢
      rw [hx, map_zero]
  rw [charpoly_eq_prod_of_pairwise_orthogonal s W' horth' hspan' T hinv']
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hWi : W' i = W i := by simp [W', hi]
  have hinv_i : ∀ x ∈ W i, T x ∈ W i := fun x hx ↦ by
    rw [hT i hi x hx]; exact (W i).smul_mem (c i) hx
  have hconj_i : (LinearEquiv.ofEq (W' i) (W i) hWi).conj (T.restrict (hinv' i)) =
      T.restrict hinv_i := by
    ext ⟨x, hx⟩; rfl
  have hcp_i : (T.restrict (hinv' i)).charpoly = (T.restrict hinv_i).charpoly :=
    (LinearEquiv.charpoly_conj (LinearEquiv.ofEq (W' i) (W i) hWi)
      (T.restrict (hinv' i))).symm.trans (congrArg LinearMap.charpoly hconj_i)
  have hscalar : T.restrict hinv_i = c i • LinearMap.id := by
    ext ⟨x, hx⟩; exact hT i hi x hx
  rw [hcp_i, hscalar, charpoly_smul_id]

end DetAndBlockCharpoly

/-! ### Simultaneous diagonalization of commuting symmetric operators (§2.5) -/

section SimultaneousDiagonalization

variable {A V : Type*} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Joint weight space `{v : V | ∀ a : A, π a v = lam a • v}` of a linear family `π` of operators
on `V`. -/
def commutingWeightSpace (π : A →ₗ[ℝ] (V →ₗ[ℝ] V)) (lam : Module.Dual ℝ A) : Submodule ℝ V where
  carrier := {v : V | ∀ a : A, π a v = lam a • v}
  zero_mem' a := by simp
  add_mem' {u v} hu hv a := by
    change π a (u + v) = lam a • (u + v)
    rw [map_add, hu a, hv a, smul_add]
  smul_mem' c {v} hv a := by
    change π a (c • v) = lam a • (c • v)
    rw [map_smul, hv a, smul_comm]

@[grind =]
theorem mem_commutingWeightSpace_iff (π : A →ₗ[ℝ] (V →ₗ[ℝ] V)) (lam : Module.Dual ℝ A) {v : V} :
    v ∈ commutingWeightSpace π lam ↔ ∀ a : A, π a v = lam a • v :=
  Iff.rfl

/-- Distinct weight spaces of a family of symmetric operators are mutually orthogonal. -/
theorem inner_eq_zero_of_mem_commutingWeightSpace {π : A →ₗ[ℝ] (V →ₗ[ℝ] V)}
    (hsymm : ∀ a : A, (π a).IsSymmetric) {lam mu : Module.Dual ℝ A} (hne : lam ≠ mu)
    {u v : V} (hu : u ∈ commutingWeightSpace π lam) (hv : v ∈ commutingWeightSpace π mu) :
    ⟪u, v⟫_ℝ = 0 := by
  have hex : ∃ a : A, lam a ≠ mu a := by
    by_contra hall; push Not at hall; exact hne (LinearMap.ext hall)
  obtain ⟨a, ha⟩ := hex
  have h1 : lam a * ⟪u, v⟫_ℝ = mu a * ⟪u, v⟫_ℝ := by
    calc lam a * ⟪u, v⟫_ℝ = ⟪lam a • u, v⟫_ℝ := (real_inner_smul_left u v (lam a)).symm
      _ = ⟪π a u, v⟫_ℝ := by rw [hu a]
      _ = ⟪u, π a v⟫_ℝ := hsymm a u v
      _ = ⟪u, mu a • v⟫_ℝ := by rw [hv a]
      _ = mu a * ⟪u, v⟫_ℝ := real_inner_smul_right u v (mu a)
  have h2 : (lam a - mu a) * ⟪u, v⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ha)

private lemma simultaneous_diag_aux :
    ∀ n : ℕ, ∀ {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
      Module.finrank ℝ W = n →
      ∀ (π : A →ₗ[ℝ] (W →ₗ[ℝ] W)),
        (∀ a : A, (π a).IsSymmetric) →
        (∀ a b : A, Commute (π a) (π b)) →
        ∃ S : Finset (Module.Dual ℝ A),
          (∀ lam ∈ S, commutingWeightSpace π lam ≠ ⊥) ∧
          (⨆ lam ∈ S, commutingWeightSpace π lam) = ⊤ := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ _ hn π hsymm hcomm
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W := finrank_zero_iff.mp hn
      refine ⟨∅, by simp, eq_top_iff.mpr fun w _ ↦ ?_⟩
      rw [Subsingleton.elim w 0]
      exact zero_mem _
    · have hpos : 0 < Module.finrank ℝ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hpos
      by_cases hscal : ∀ a : A, ∃ c : ℝ, π a = c • LinearMap.id
      · obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
        have hnv : ‖v₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀)
        let lam : Module.Dual ℝ A :=
          { toFun := fun a ↦ ⟪π a v₀, v₀⟫_ℝ / ⟪v₀, v₀⟫_ℝ
            map_add' := fun a b ↦ by simp [inner_add_left, add_div]
            map_smul' := fun c a ↦ by simp [real_inner_smul_left, mul_div_assoc] }
        have hlam_eq : ∀ a : A, π a = lam a • LinearMap.id := fun a ↦ by
          obtain ⟨c, hc⟩ := hscal a
          have hc_val : lam a = c := by
            change ⟪π a v₀, v₀⟫_ℝ / ⟪v₀, v₀⟫_ℝ = c
            rw [hc, LinearMap.smul_apply, LinearMap.id_apply, real_inner_smul_left,
              real_inner_self_eq_norm_sq]
            exact mul_div_cancel_right₀ c hnv
          rw [hc_val, hc]
        have htop : commutingWeightSpace π lam = ⊤ := by
          rw [eq_top_iff]
          intro w _ a
          simpa using LinearMap.congr_fun (hlam_eq a) w
        refine ⟨{lam}, ?_, by simp [htop]⟩
        intro mu hmu
        rw [Finset.mem_singleton.mp hmu, htop]
        exact top_ne_bot
      · push Not at hscal
        obtain ⟨a₀, ha₀⟩ := hscal
        have hex_eig : ∃ μ₀ : ℝ, Module.End.eigenspace (π a₀) μ₀ ≠ ⊥ := by
          by_contra hall
          push Not at hall
          have hbot := (hsymm a₀).orthogonalComplement_iSup_eigenspaces_eq_bot
          simp only [hall, iSup_bot, Submodule.bot_orthogonal_eq_top] at hbot
          exact top_ne_bot hbot
        obtain ⟨μ₀, hE₁_ne_bot⟩ := hex_eig
        set E₁ : Submodule ℝ W := Module.End.eigenspace (π a₀) μ₀
        set E₂ : Submodule ℝ W := E₁ᗮ
        have hE₁_ne_top : E₁ ≠ ⊤ := by
          intro htop
          apply ha₀ μ₀
          ext w
          have hw : w ∈ E₁ := htop ▸ Submodule.mem_top
          exact Module.End.mem_eigenspace_iff.mp hw
        have hadd_dim : Module.finrank ℝ E₁ + Module.finrank ℝ E₂ = n := by
          rw [← hn]; exact Submodule.finrank_add_finrank_orthogonal E₁
        have hdim₁_pos : 0 < Module.finrank ℝ E₁ :=
          Nat.pos_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hE₁_ne_bot)
        have hdim₁_lt : Module.finrank ℝ E₁ < n := by
          rw [← hn]; exact Submodule.finrank_lt hE₁_ne_top
        have hdim₂_lt : Module.finrank ℝ E₂ < n := by omega
        have hinv₁ : ∀ (b : A) (w : W), w ∈ E₁ → π b w ∈ E₁ := fun b w hw ↦ by
          rw [Module.End.mem_eigenspace_iff] at hw ⊢
          calc π a₀ (π b w) = (π a₀ * π b) w := rfl
            _ = (π b * π a₀) w := by rw [hcomm a₀ b]
            _ = π b (π a₀ w) := rfl
            _ = μ₀ • π b w := by rw [hw, map_smul]
        have hinv₂ : ∀ (b : A) (w : W), w ∈ E₂ → π b w ∈ E₂ := fun b w hw ↦ by
          rw [Submodule.mem_orthogonal'] at hw ⊢
          intro u hu
          rw [hsymm b w u]
          exact hw (π b u) (hinv₁ b u hu)
        let π₁ : A →ₗ[ℝ] (E₁ →ₗ[ℝ] E₁) :=
          { toFun := fun b ↦ (π b).restrict (hinv₁ b)
            map_add' := fun b₁ b₂ ↦ by ext ⟨w, _⟩; simp
            map_smul' := fun c b ↦ by ext ⟨w, _⟩; simp }
        let π₂ : A →ₗ[ℝ] (E₂ →ₗ[ℝ] E₂) :=
          { toFun := fun b ↦ (π b).restrict (hinv₂ b)
            map_add' := fun b₁ b₂ ↦ by ext ⟨w, _⟩; simp
            map_smul' := fun c b ↦ by ext ⟨w, _⟩; simp }
        have hsymm₁ : ∀ b : A, (π₁ b).IsSymmetric := fun b u v ↦ hsymm b u.1 v.1
        have hsymm₂ : ∀ b : A, (π₂ b).IsSymmetric := fun b u v ↦ hsymm b u.1 v.1
        have hcomm₁ : ∀ b₁ b₂ : A, Commute (π₁ b₁) (π₁ b₂) := fun b₁ b₂ ↦ by
          ext ⟨w, _⟩
          exact congrFun (congrArg DFunLike.coe (hcomm b₁ b₂)) w
        have hcomm₂ : ∀ b₁ b₂ : A, Commute (π₂ b₁) (π₂ b₂) := fun b₁ b₂ ↦ by
          ext ⟨w, _⟩
          exact congrFun (congrArg DFunLike.coe (hcomm b₁ b₂)) w
        obtain ⟨S₁, _, hS₁_top⟩ := ih _ hdim₁_lt rfl π₁ hsymm₁ hcomm₁
        obtain ⟨S₂, _, hS₂_top⟩ := ih _ hdim₂_lt rfl π₂ hsymm₂ hcomm₂
        let S := (S₁ ∪ S₂).filter fun lam ↦ commutingWeightSpace π lam ≠ ⊥
        refine ⟨S, fun lam hlam ↦ (Finset.mem_filter.mp hlam).2, ?_⟩
        rw [eq_top_iff]
        have hE₁_le : E₁ ≤ ⨆ lam ∈ S, commutingWeightSpace π lam := by
          intro w hw
          have hw_top : (⟨w, hw⟩ : E₁) ∈ ⨆ lam ∈ S₁, commutingWeightSpace π₁ lam := by
            rw [hS₁_top]; exact Submodule.mem_top
          have hmap_le : (⨆ lam ∈ S₁, commutingWeightSpace π₁ lam).map E₁.subtype ≤
              ⨆ lam ∈ S, commutingWeightSpace π lam := by
            rw [Submodule.map_iSup]
            refine iSup_le fun lam ↦ ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hlam ↦ ?_
            rintro _ ⟨u, hu, rfl⟩
            change (u : W) ∈ ⨆ lam ∈ S, commutingWeightSpace π lam
            have hu_mem : (u : W) ∈ commutingWeightSpace π lam := fun b ↦
              congrArg Subtype.val (hu b)
            by_cases hu0 : (u : W) = 0
            · rw [hu0]; exact zero_mem _
            · have hne_bot : commutingWeightSpace π lam ≠ ⊥ :=
                fun hbot ↦ hu0 ((Submodule.eq_bot_iff _).mp hbot u hu_mem)
              exact le_biSup (commutingWeightSpace π)
                (Finset.mem_filter.mpr ⟨Finset.mem_union_left S₂ hlam, hne_bot⟩) hu_mem
          exact hmap_le ⟨⟨w, hw⟩, hw_top, rfl⟩
        have hE₂_le : E₂ ≤ ⨆ lam ∈ S, commutingWeightSpace π lam := by
          intro w hw
          have hw_top : (⟨w, hw⟩ : E₂) ∈ ⨆ lam ∈ S₂, commutingWeightSpace π₂ lam := by
            rw [hS₂_top]; exact Submodule.mem_top
          have hmap_le : (⨆ lam ∈ S₂, commutingWeightSpace π₂ lam).map E₂.subtype ≤
              ⨆ lam ∈ S, commutingWeightSpace π lam := by
            rw [Submodule.map_iSup]
            refine iSup_le fun lam ↦ ?_
            rw [Submodule.map_iSup]
            refine iSup_le fun hlam ↦ ?_
            rintro _ ⟨u, hu, rfl⟩
            change (u : W) ∈ ⨆ lam ∈ S, commutingWeightSpace π lam
            have hu_mem : (u : W) ∈ commutingWeightSpace π lam := fun b ↦
              congrArg Subtype.val (hu b)
            by_cases hu0 : (u : W) = 0
            · rw [hu0]; exact zero_mem _
            · have hne_bot : commutingWeightSpace π lam ≠ ⊥ :=
                fun hbot ↦ hu0 ((Submodule.eq_bot_iff _).mp hbot u hu_mem)
              exact le_biSup (commutingWeightSpace π)
                (Finset.mem_filter.mpr ⟨Finset.mem_union_right S₁ hlam, hne_bot⟩) hu_mem
          exact hmap_le ⟨⟨w, hw⟩, hw_top, rfl⟩
        have hE₁₂_top : E₁ ⊔ E₂ = ⊤ := by
          rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
          intro x hx
          rw [Submodule.mem_orthogonal'] at hx
          have hx₂ : x ∈ E₂ := by
            rw [Submodule.mem_orthogonal']
            exact fun u hu ↦ hx u (Submodule.mem_sup_left hu)
          exact inner_self_eq_zero.mp (hx x (Submodule.mem_sup_right hx₂))
        rw [← hE₁₂_top]
        exact sup_le hE₁_le hE₂_le

/-- **Simultaneous diagonalization**: any commuting linear family of symmetric operators on a
finite-dimensional real inner product space decomposes `V` into finitely many pairwise orthogonal
nonzero joint weight spaces, and that `Finset` contains all nonzero joint weight spaces. -/
theorem exists_finset_iSup_commutingWeightSpace_eq_top [FiniteDimensional ℝ V]
    (π : A →ₗ[ℝ] (V →ₗ[ℝ] V))
    (hsymm : ∀ a : A, (π a).IsSymmetric)
    (hcomm : ∀ a b : A, Commute (π a) (π b)) :
    ∃ S : Finset (Module.Dual ℝ A),
      (∀ lam, lam ∈ S ↔ commutingWeightSpace π lam ≠ ⊥) ∧
      (⨆ lam ∈ S, commutingWeightSpace π lam) = ⊤ := by
  obtain ⟨S, hS_ne, hS_top⟩ := simultaneous_diag_aux (Module.finrank ℝ V) rfl π hsymm hcomm
  refine ⟨S, fun lam ↦ ⟨hS_ne lam, fun hne ↦ ?_⟩, hS_top⟩
  by_contra hnot
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have horth_top : ∀ w ∈ (⨆ mu ∈ S, commutingWeightSpace π mu), ⟪v, w⟫_ℝ = 0 := by
    have hle : (⨆ mu ∈ S, commutingWeightSpace π mu) ≤ (ℝ ∙ v)ᗮ := by
      refine iSup₂_le fun mu hmu w hw ↦ ?_
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      exact inner_eq_zero_of_mem_commutingWeightSpace hsymm
        (fun heq ↦ hnot (by rwa [heq])) hv hw
    intro w hw
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hw)
  have h0 : ⟪v, v⟫_ℝ = 0 := horth_top v (hS_top ▸ Submodule.mem_top)
  exact hv0 (inner_self_eq_zero.mp h0)

/-- Over `ℝ`, two linear functionals with identical squares are equal up to sign. -/
theorem dual_eq_or_eq_neg_of_sq_eq (lam mu : Module.Dual ℝ A)
    (hsq : ∀ a : A, (mu a) ^ 2 = (lam a) ^ 2) :
    mu = lam ∨ mu = -lam := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hne1, hne2⟩ := hnot
  have hex1 : ∃ u : A, mu u ≠ lam u := by
    by_contra hall; push Not at hall; exact hne1 (LinearMap.ext hall)
  have hex2 : ∃ v : A, mu v ≠ -lam v := by
    by_contra hall; push Not at hall
    exact hne2 (LinearMap.ext fun x ↦ hall x)
  obtain ⟨u, hu⟩ := hex1
  obtain ⟨v, hv⟩ := hex2
  have hu_eq : mu u = -lam u := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq u)).resolve_left hu
  have hv_eq : mu v = lam v := (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq v)).resolve_right hv
  have huv := sq_eq_sq_iff_eq_or_eq_neg.mp (hsq (u + v))
  simp only [map_add, hu_eq, hv_eq] at huv
  rcases huv with h1 | h2
  · have hlam_u : lam u = 0 := by linarith
    exact hu (by rw [hu_eq, hlam_u, neg_zero])
  · have hlam_v : lam v = 0 := by linarith
    exact hv (by rw [hv_eq, hlam_v, neg_zero])

end SimultaneousDiagonalization

/-! ### Density of the complement of a finite union of hyperplanes -/

section DenseComplementHyperplanes

/-- In a finite-dimensional real inner product space `A`, the complement of finitely many nonzero
linear hyperplanes `{x : A | ∀ lam ∈ S, lam x ≠ 0}` is open and dense. -/
theorem isOpen_and_dense_forall_dual_ne_zero {A : Type*}
    [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    (S : Finset (Module.Dual ℝ A)) (hS : ∀ lam ∈ S, lam ≠ 0) :
    IsOpen {x : A | ∀ lam ∈ S, lam x ≠ 0} ∧ Dense {x : A | ∀ lam ∈ S, lam x ≠ 0} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have heq : {x : A | ∀ lam ∈ (∅ : Finset (Module.Dual ℝ A)), lam x ≠ 0} = Set.univ := by simp
    rw [heq]
    exact ⟨isOpen_univ, dense_univ⟩
  | insert lam T hlam ih =>
    obtain ⟨hOpenT, hDenseT⟩ := ih (fun mu hmu ↦ hS mu (Finset.mem_insert_of_mem hmu))
    have hlam0 : lam ≠ 0 := hS lam (Finset.mem_insert_self lam T)
    have hcont : Continuous (lam : A → ℝ) := (LinearMap.toContinuousLinearMap lam).continuous
    have hOpen1 : IsOpen {x : A | lam x ≠ 0} := isOpen_ne_fun hcont continuous_const
    have hDense1 : Dense {x : A | lam x ≠ 0} := by
      rw [Metric.dense_iff]
      intro x ε hε
      by_cases hx : lam x ≠ 0
      · exact ⟨x, Metric.mem_ball_self hε, hx⟩
      · push Not at hx
        have hex : ∃ v : A, lam v ≠ 0 := by
          by_contra hall; push Not at hall; exact hlam0 (LinearMap.ext hall)
        obtain ⟨v, hv⟩ := hex
        have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr fun h0 ↦ hv (by rw [h0, map_zero])
        let t : ℝ := ε / (2 * ‖v‖)
        have ht_pos : 0 < t := div_pos hε (mul_pos two_pos hv_norm)
        refine ⟨x + t • v, ?_, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht_pos.le]
          have heq : t * ‖v‖ = ε / 2 := by
            dsimp only [t]; field_simp [hv_norm.ne']
          linarith
        · change lam (x + t • v) ≠ 0
          rw [map_add, hx, zero_add, map_smul, smul_eq_mul]
          exact mul_ne_zero ht_pos.ne' hv
    have hset : {x : A | ∀ mu ∈ insert lam T, mu x ≠ 0} =
        {x : A | lam x ≠ 0} ∩ {x : A | ∀ mu ∈ T, mu x ≠ 0} := by
      ext x; simp
    rw [hset]
    exact ⟨hOpen1.inter hOpenT, hDense1.inter_of_isOpen_left hDenseT hOpen1⟩

end DenseComplementHyperplanes

end Papers.arxiv_2107_08081
