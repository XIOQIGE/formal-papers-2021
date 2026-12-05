module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiwei Guo, Orcun Karaca, Sepide Azhdari,
   Maryam Kamgarpour, Giancarlo Ferrari-Trecate, "Actuator Placement for Structural
   Controllability beyond Strong Connectivity and towards Robustness", arXiv:2104.01850,
   https://arxiv.org/abs/2104.01850. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01850.Basic

import PaperLib.Optimization.Control.Controllability.Hautus
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Necessity Conditions and Polynomial Perturbation for Structural Controllability

This module proves the necessity half of Lin's graphical characterization of structural
controllability (`arXiv:2104.01850`, Section II-B, citing Lin 1974, Theorem 1) together with the
matrix polynomial perturbation lemma used in the sufficiency proof:

1. **Necessity of accessibility (`isAccessible_of_isStructurallyControllable`)**:
   if $(A, B(S))$ is structurally controllable, every state node $v \in V$ is reachable by a
   directed walk from some $s \in S$ in `stateDigraph A`.
2. **Necessity of dilation-freeness (`isDilationFree_of_isStructurallyControllable`)**:
   if $(A, B(S))$ is structurally controllable, `(stateDigraph A, S)` satisfies dilation-freeness,
   proved via the real Popov–Belevitch–Hautus (PBH) eigenvector test at $\lambda = 0$.
3. **Polynomial perturbation lemmas (`exists_small_line_perturbation_isControllable`,
   `exists_small_perturbation_isControllable`,
   `exists_pos_perturbation_isControllable`, and
   `exists_arbitrarily_small_perturbation_of_isStructurallyControllable`)**:
   if $(A_0, B)$ is controllable and $A_1 \in \mathbb{R}^{V \times V}$, then for any $\delta > 0$
   there exists $\varepsilon \in (0, \delta)$ such that $(A_0 + \varepsilon A_1, B)$ is
   controllable; consequently, every structurally controllable pair $(A, B)$ admits an
   arbitrarily small entrywise perturbation $(\hat{A}, \hat{B})$ within $\delta > 0$ that is
   controllable and preserves `SameStructure A B`.

## Main declarations

* `isAccessible_of_isStructurallyControllable`
* `isDilationFree_of_isStructurallyControllable`
* `exists_small_line_perturbation_isControllable`
* `exists_small_perturbation_isControllable`
* `exists_pos_perturbation_isControllable`
* `exists_arbitrarily_small_perturbation_of_isStructurallyControllable`

## Source correspondence

* `root.tex`, Section II-B
  (``): necessity of accessibility and dilation-freeness
  for structural controllability of $(A, B(S))$, and existence of arbitrarily small
  structure-preserving controllable perturbations.

## Formalization Notes

None.
-/

public section

open Finset Function Matrix Polynomial Relation

namespace Papers.arxiv_2104_01850

section Necessity
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Necessity of accessibility for structural controllability: if `(A, B(S))` is structurally
controllable, every node in `V` is reachable from some node in `S` in `stateDigraph A`. -/
theorem isAccessible_of_isStructurallyControllable {A : Matrix V V ℝ} {S : Finset V}
    (h : IsStructurallyControllable A (actuatorMatrix S)) :
    IsAccessible (stateDigraph A) S := by
  rw [isStructurallyControllable_def] at h
  obtain ⟨Ahat, Bhat, hsame, hctrl⟩ := h
  let accSet : Set V := {v : V | ∃ s ∈ S, ReflTransGen (stateDigraph A).Adj s v}
  let W : Submodule ℝ (V → ℝ) :=
    { carrier := {x : V → ℝ | ∀ v : V, v ∉ accSet → x v = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy v hv ↦ by simp [hx v hv, hy v hv]
      smul_mem' := fun c _ hx v hv ↦ by simp [hx v hv] }
  have hB : ∀ j : V, (fun i ↦ Bhat i j) ∈ W := by
    intro j v hv
    by_contra hne
    have hB0 : actuatorMatrix S v j ≠ 0 :=
      fun h0 ↦ hne (((sameStructure_iff.mp hsame).2 v j).mp h0)
    simp only [actuatorMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false] at hB0
    by_cases hvj : v = j
    · subst hvj
      exact hB0 fun _ hvS ↦ hv ⟨v, hvS, ReflTransGen.refl⟩
    · simp [hvj] at hB0
  have hA : ∀ x ∈ W, Ahat *ᵥ x ∈ W := by
    intro x hx v hv
    simp only [mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro u _
    by_cases hA0 : Ahat v u = 0
    · simp [hA0]
    · have hadj : (stateDigraph A).Adj u v :=
        fun h0 ↦ hA0 (((sameStructure_iff.mp hsame).1 v u).mp h0)
      have hu : u ∉ accSet := fun ⟨s, hs, hsu⟩ ↦ hv ⟨s, hs, hsu.tail hadj⟩
      simp [hx u hu]
  have hpowB : ∀ (k : ℕ) (j : V), (fun i ↦ (Ahat ^ k * Bhat) i j) ∈ W := by
    intro k
    induction k with
    | zero => simpa using hB
    | succ k ih =>
      intro j
      have hcol : (fun i ↦ (Ahat ^ (k + 1) * Bhat) i j) =
          Ahat *ᵥ (fun i ↦ (Ahat ^ k * Bhat) i j) := by
        ext i
        rw [pow_succ', Matrix.mul_assoc]
        simp [Matrix.mul_apply, mulVec, dotProduct]
      rw [hcol]
      exact hA _ (ih j)
  have hreach : Matrix.reachableSubmodule Ahat Bhat ≤ W := by
    rw [Matrix.reachableSubmodule_def]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    have hvec : (Ahat ^ k * Bhat).mulVecLin u =
        ∑ j : V, u j • (fun i ↦ (Ahat ^ k * Bhat) i j) := by
      ext i
      simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hvec]
    exact W.sum_mem fun j _ ↦ W.smul_mem _ (hpowB k j)
  rw [Matrix.isControllable_iff] at hctrl
  intro v
  by_contra hv
  have hmem : Pi.single v (1 : ℝ) ∈ W := hreach (hctrl ▸ Submodule.mem_top)
  simpa using hmem v hv

/-- Necessity of dilation-freeness for structural controllability: if `(A, B(S))` is structurally
controllable, `(stateDigraph A, S)` satisfies dilation-freeness. -/
theorem isDilationFree_of_isStructurallyControllable {A : Matrix V V ℝ} {S : Finset V}
    (h : IsStructurallyControllable A (actuatorMatrix S)) :
    IsDilationFree (stateDigraph A) S := by
  classical
  rw [isStructurallyControllable_def] at h
  obtain ⟨Ahat, Bhat, hsame, hctrl⟩ := h
  rw [isDilationFree_iff_card]
  intro U
  by_contra hlt
  push Not at hlt
  let NV : Finset V := stateInNeighbors (stateDigraph A) U
  let NS : Finset V := S ∩ U
  have hcard_lt : NV.card + NS.card < U.card := hlt
  let Φ : (NV → ℝ) × (NS → ℝ) →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun p u ↦
        (∑ w : NV, Ahat u.1 w.1 * p.1 w) +
          if hu : u.1 ∈ NS then Bhat u.1 u.1 * p.2 ⟨u.1, hu⟩ else 0
      map_add' := fun p q ↦ by
        ext u
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        split_ifs <;> ring
      map_smul' := fun c p ↦ by
        ext u
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs
        · simp only [mul_add, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun w _ ↦ by ring
          · ring
        · simp only [add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ by ring }
  have hrange_ne_top : LinearMap.range Φ ≠ ⊤ := by
    intro htop
    have hfin := LinearMap.finrank_range_le Φ
    rw [htop, finrank_top, Module.finrank_pi, Module.finrank_prod, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hfin
    omega
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range Φ)
  have hK_ne_bot : K ≠ ⊥ := by
    intro hbot
    have hsup := hK.sup_eq_top
    rw [hbot, sup_bot_eq] at hsup
    exact hrange_ne_top hsup
  obtain ⟨k, hkK, hk_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK_ne_bot
  obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hk_ne
  let projK : (U → ℝ) →ₗ[ℝ] K := K.projectionOnto (LinearMap.range Φ) hK.symm
  let ψ : (U → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj u₀).comp ((Submodule.subtype K).comp projK)
  have hψ_range : ∀ x ∈ LinearMap.range Φ, ψ x = 0 := by
    intro x hx
    simp [ψ, projK, Submodule.projectionOnto_apply_right hK.symm ⟨x, hx⟩]
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have hk0 : ψ k = 0 := DFunLike.congr_fun h0 k
    simp only [ψ, projK, LinearMap.comp_apply, Submodule.projectionOnto_apply_left hK.symm ⟨k, hkK⟩,
      Submodule.coe_subtype, LinearMap.proj_apply] at hk0
    exact hu₀ hk0
  let v : V → ℂ := fun i ↦ if hi : i ∈ U then algebraMap ℝ ℂ (ψ (Pi.single ⟨i, hi⟩ 1)) else 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hψ_ne
    ext u
    have hvu : v u.1 = 0 := congrFun hv0 u.1
    simp only [v, u.2, ↓reduceDIte, map_eq_zero] at hvu
    simpa using hvu
  have hAv : (Ahatᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (0 : ℂ) • v := by
    ext w
    simp only [mulVec, dotProduct, Matrix.map_apply, transpose_apply, Pi.smul_apply,
      smul_eq_mul, zero_mul]
    by_cases hw : w ∈ NV
    · have h1 : (∑ u : V, algebraMap ℝ ℂ (Ahat u w) * v u) =
          ∑ u : U, algebraMap ℝ ℂ (Ahat u.1 w * ψ (Pi.single u 1)) := by
        rw [← Finset.sum_subset (Finset.subset_univ U)
          (fun u _ hu ↦ by simp [v, hu]), ← Finset.sum_coe_sort U]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        simp [v, u.2, map_mul]
      rw [h1, ← map_sum, map_eq_zero]
      have hlin : (∑ u : U, Ahat u.1 w * ψ (Pi.single u 1)) =
          ψ (Φ (Pi.single ⟨w, hw⟩ 1, 0)) := by
        have hsum_vec : (∑ u : U, Ahat u.1 w • Pi.single u (1 : ℝ)) =
            Φ (Pi.single ⟨w, hw⟩ 1, 0) := by
          ext u
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
            Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply]
          rw [Finset.sum_eq_single u (fun u' _ hu' ↦ ite_eq_right fun h ↦ (hu' h.symm).elim)
                (fun h ↦ (h (Finset.mem_univ u)).elim),
              Finset.sum_eq_single (⟨w, hw⟩ : NV)
                (fun b _ hb ↦ ite_eq_right fun h ↦ (hb h).elim)
                (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp
        rw [← hsum_vec, map_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      rw [hlin]
      exact hψ_range _ ⟨_, rfl⟩
    · apply Finset.sum_eq_zero
      intro u _
      by_cases hu : u ∈ U
      · have hA0 : Ahat u w = 0 := by
          rw [← (sameStructure_iff.mp hsame).1 u w]
          by_contra hne
          exact hw ((mem_stateInNeighbors _ _ _).mpr ⟨u, hu, hne⟩)
        simp [hA0]
      · simp [v, hu]
  have hBv : (Bhatᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    ext j
    simp only [mulVec, dotProduct, Matrix.map_apply, transpose_apply, Pi.zero_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hjU : j ∈ U
      · by_cases hjS : j ∈ S
        · have hjNS : j ∈ NS := Finset.mem_inter.mpr ⟨hjS, hjU⟩
          have hlin : Bhat j j * ψ (Pi.single ⟨j, hjU⟩ 1) =
              ψ (Φ (0, Pi.single ⟨j, hjNS⟩ 1)) := by
            rw [← smul_eq_mul, ← map_smul]
            congr 1
            ext u
            by_cases hju : j = u.1
            · subst hju; simp [Φ, hjNS]
            · have h1 : u ≠ ⟨j, hjU⟩ := fun h ↦ hju (congrArg Subtype.val h).symm
              simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, mul_zero,
                Finset.sum_const_zero, zero_add, Pi.smul_apply, Pi.single_apply,
                smul_eq_mul, mul_ite, mul_one, h1, ↓reduceIte]
              by_cases huNS : u.1 ∈ NS
              · have h2 : (⟨u.1, huNS⟩ : NS) ≠ ⟨j, hjNS⟩ :=
                  fun h ↦ hju (congrArg Subtype.val h).symm
                simp only [huNS, ↓reduceDIte, h2, ↓reduceIte]
              · simp only [huNS, ↓reduceDIte]
          simp only [v, hjU, ↓reduceDIte, ← map_mul, hlin,
            hψ_range _ ⟨_, rfl⟩, map_zero]
        · have hB0 : Bhat j j = 0 := by
            rw [← (sameStructure_iff.mp hsame).2 j j]; simp [actuatorMatrix_apply, hjS]
          simp [hB0]
      · simp [v, hjU]
    · intro u _ huj
      have hB0 : Bhat u j = 0 := by
        rw [← (sameStructure_iff.mp hsame).2 u j]; simp [actuatorMatrix_apply, huj]
      simp [hB0]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  exact Matrix.isControllable_real_iff_pbh.mp hctrl 0 v hv_ne hAv hBv

end Necessity

section Perturbation
variable {V : Type*}

/-- Every nonzero real polynomial admits an arbitrarily small positive non-root `ε ∈ (0, δ)`. -/
private theorem exists_small_not_root_of_ne_zero {p : ℝ[X]} (hp : p ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ eval ε p ≠ 0 := by
  have hinf : ((Set.Ioo (0 : ℝ) δ) \ (p.roots.toFinset : Set ℝ)).Infinite :=
    (Set.Ioo_infinite hδ).sdiff (Finset.finite_toSet _)
  obtain ⟨ε, ⟨hε_pos, hε_lt⟩, hε_not⟩ := hinf.nonempty
  refine ⟨ε, hε_pos, hε_lt, fun hroot ↦ hε_not ?_⟩
  exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hroot))

/-- If an affine matrix pencil `(A₀ + t • A₁, B₀ + t • B₁)` is controllable at some parameter
`t₀ : ℝ`, then for any `δ > 0` it is controllable at some `t ∈ (0, δ)`. -/
theorem exists_small_line_perturbation_isControllable [Fintype V] [DecidableEq V]
    {A₀ B₀ A₁ B₁ : Matrix V V ℝ} {t₀ : ℝ}
    (hctrl : Matrix.IsControllable (A₀ + t₀ • A₁) (B₀ + t₀ • B₁))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ t < δ ∧ Matrix.IsControllable (A₀ + t • A₁) (B₀ + t • B₁) := by
  classical
  let n := Fintype.card V
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card] at hctrl
  let fam : Fin n × V → (V → ℝ) :=
    fun p ↦ ((A₀ + t₀ • A₁) ^ p.1.1) *ᵥ (fun i ↦ (B₀ + t₀ • B₁) i p.2)
  have hreach_span : ∀ (M N : Matrix V V ℝ),
      Matrix.reachableSubmoduleUpTo M N n =
        Submodule.span ℝ (Set.range fun p : Fin n × V ↦ (M ^ p.1.1) *ᵥ (fun i ↦ N i p.2)) := by
    intro M N
    rw [Matrix.reachableSubmoduleUpTo_def]
    apply le_antisymm
    · refine iSup₂_le fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rintro _ ⟨u, rfl⟩
      have hvec : (M ^ k * N).mulVecLin u =
          ∑ j : V, u j • ((M ^ k) *ᵥ (fun i ↦ N i j)) := by
        ext i
        simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hvec]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨k, hkn⟩, j), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨⟨k, j⟩, rfl⟩
      dsimp only
      have hcol : (M ^ k.1) *ᵥ (fun i ↦ N i j) = (M ^ k.1 * N).mulVecLin (Pi.single j 1) := by
        ext i
        simp [mulVec, dotProduct]
      rw [hcol]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo k.2 (Pi.single j 1)
  have hspan : Submodule.span ℝ (Set.range fam) = ⊤ := by
    rw [← hreach_span, hctrl]
  obtain ⟨s, hs_sub, hs_span, hs_lin⟩ := exists_linearIndependent ℝ (Set.range fam)
  have hfin_s : s.Finite := (Set.finite_range fam).subset hs_sub
  have := hfin_s.fintype
  have hcard_s : Fintype.card s = n := by
    have h1 := finrank_span_eq_card hs_lin
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, hspan,
      finrank_top, Module.finrank_pi] at h1
    exact h1.symm
  let e : V ≃ s := (Fintype.equivOfCardEq hcard_s).symm
  choose idx hidx using fun x : s ↦ hs_sub x.2
  let g : V → Fin n × V := fun j ↦ idx (e j)
  let M₀ : Matrix V V ℝ := Matrix.of fun i j ↦ fam (g j) i
  have hM₀_lin : LinearIndependent ℝ (fun j : V ↦ (fun i ↦ M₀ i j)) := by
    have heq : (fun j : V ↦ (fun i ↦ M₀ i j)) = (fun x : s ↦ x.1) ∘ e := by
      ext j i
      simp [M₀, g, hidx]
    rw [heq]
    exact LinearIndependent.comp hs_lin e e.injective
  have hM₀_det : M₀.det ≠ 0 := by
    intro hdet0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    have hsum : ∑ j : V, v j • (fun i ↦ M₀ i j) = 0 := by
      ext i
      have := congrFun hv0 i
      simpa [mulVec, dotProduct, mul_comm] using this
    exact hv_ne (funext fun j ↦ Fintype.linearIndependent_iff.mp hM₀_lin v hsum j)
  let Ap : Matrix V V ℝ[X] := A₀.map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) • A₁.map (C : ℝ →+* ℝ[X])
  let Bp : Matrix V V ℝ[X] := B₀.map (C : ℝ →+* ℝ[X]) + (X : ℝ[X]) • B₁.map (C : ℝ →+* ℝ[X])
  let Mp : Matrix V V ℝ[X] :=
    Matrix.of fun i j ↦ ((Ap ^ (g j).1.1) *ᵥ (fun r ↦ Bp r (g j).2)) i
  have heval_Ap : ∀ t : ℝ, Ap.map (evalRingHom t) = A₀ + t • A₁ := by
    intro t
    ext i j
    simp only [Ap, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X]
  have heval_Bp : ∀ t : ℝ, Bp.map (evalRingHom t) = B₀ + t • B₁ := by
    intro t
    ext i j
    simp only [Bp, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      coe_evalRingHom, eval_add, eval_C, eval_mul, eval_X]
  have heval_Mp : ∀ t : ℝ,
      Mp.map (evalRingHom t) =
        Matrix.of fun i j ↦
          (((A₀ + t • A₁) ^ (g j).1.1) *ᵥ (fun r ↦ (B₀ + t • B₁) r (g j).2)) i := by
    intro t
    ext i j
    have hpow : (Ap ^ (g j).1.1).map (evalRingHom t) = (A₀ + t • A₁) ^ (g j).1.1 := by
      rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, heval_Ap]
    simp only [Mp, Matrix.map_apply, of_apply, mulVec, dotProduct]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [coe_evalRingHom, map_mul]
    have hB_entry : (Bp.map (evalRingHom t)) r (g j).2 = (B₀ + t • B₁) r (g j).2 := by
      rw [heval_Bp]
    have hA_entry : ((Ap ^ (g j).1.1).map (evalRingHom t)) i r =
      ((A₀ + t • A₁) ^ (g j).1.1) i r := by
      rw [hpow]
    exact congrArg₂ (· * ·) hA_entry hB_entry
  have hp_ne : Mp.det ≠ 0 := by
    intro hdet0
    apply hM₀_det
    have hevt₀ : eval t₀ Mp.det = 0 := by simp [hdet0]
    have hdet_map : (Mp.map (evalRingHom t₀)).det = eval t₀ Mp.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    have hMpt₀ : Mp.map (evalRingHom t₀) = M₀ := by
      rw [heval_Mp t₀]
    rw [← hMpt₀, hdet_map, hevt₀]
  obtain ⟨t, ht_pos, ht_lt, ht_not_root⟩ := exists_small_not_root_of_ne_zero hp_ne hδ
  refine ⟨t, ht_pos, ht_lt, ?_⟩
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card]
  let Mt : Matrix V V ℝ := Mp.map (evalRingHom t)
  have hMt_det : Mt.det ≠ 0 := by
    have hdet_map : Mt.det = eval t Mp.det := by
      dsimp only [Mt]
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      rfl
    rwa [hdet_map]
  have hMt_lin : LinearIndependent ℝ (fun j : V ↦ (fun i ↦ Mt i j)) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hMt_det
  have hMt_span : Submodule.span ℝ (Set.range fun j : V ↦ (fun i ↦ Mt i j)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hMt_lin, Module.finrank_pi]
  rw [eq_top_iff, ← hMt_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  rw [hreach_span]
  apply Submodule.subset_span
  refine ⟨⟨(g j).1, (g j).2⟩, ?_⟩
  ext i
  have := congrFun (congrFun (heval_Mp t) i) j
  simpa [Mt] using this.symm

/-- Small perturbation lemma: if `(A₀, B)` is controllable and `A₁` is any matrix, then for every
`δ > 0` there exists `ε ∈ (0, δ)` such that `(A₀ + ε • A₁, B)` is also controllable. -/
theorem exists_small_perturbation_isControllable [Fintype V] [DecidableEq V]
    {A₀ A₁ B : Matrix V V ℝ} (hctrl : Matrix.IsControllable A₀ B)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧ Matrix.IsControllable (A₀ + ε • A₁) B := by
  have hctrl₀ :
      Matrix.IsControllable (A₀ + (0 : ℝ) • A₁) (B + (0 : ℝ) • (0 : Matrix V V ℝ)) := by
    simpa using hctrl
  obtain ⟨ε, hε_pos, hε_lt, hctrl'⟩ :=
    exists_small_line_perturbation_isControllable hctrl₀ hδ
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  simpa using hctrl'

/-- Perturbation lemma: if `(A₀, B)` is controllable and `A₁` is any matrix, then for some
`ε > 0`, `(A₀ + ε • A₁, B)` is also controllable. -/
theorem exists_pos_perturbation_isControllable [Fintype V] [DecidableEq V]
    {A₀ A₁ B : Matrix V V ℝ} (hctrl : Matrix.IsControllable A₀ B) :
    ∃ ε : ℝ, 0 < ε ∧ Matrix.IsControllable (A₀ + ε • A₁) B := by
  obtain ⟨ε, hε_pos, -, hctrl'⟩ := exists_small_perturbation_isControllable hctrl zero_lt_one
  exact ⟨ε, hε_pos, hctrl'⟩

/-- If `(A, B)` is structurally controllable, then for every `δ > 0` there exists a controllable
pair `(Ahat, Bhat)` having the same zero/nonzero entry structure as `(A, B)` and satisfying
`|Ahat i j - A i j| < δ` and `|Bhat i j - B i j| < δ` for all entries `i, j`. -/
theorem exists_arbitrarily_small_perturbation_of_isStructurallyControllable
    [Fintype V] [DecidableEq V] {A B : Matrix V V ℝ}
    (h : IsStructurallyControllable A B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Ahat Bhat : Matrix V V ℝ),
      SameStructure A B Ahat Bhat ∧
      Matrix.IsControllable Ahat Bhat ∧
      (∀ i j, |Ahat i j - A i j| < δ ∧ |Bhat i j - B i j| < δ) := by
  rw [isStructurallyControllable_def] at h
  obtain ⟨A₁, B₁, hsame, hctrl⟩ := h
  obtain ⟨hsameA, hsameB⟩ := sameStructure_iff.mp hsame
  let bAδ : V × V → ℝ := fun p ↦ δ / (|A₁ p.1 p.2 - A p.1 p.2| + 1)
  let bBδ : V × V → ℝ := fun p ↦ δ / (|B₁ p.1 p.2 - B p.1 p.2| + 1)
  let bA0 : V × V → ℝ := fun p ↦
    if A p.1 p.2 = 0 then 1 else |A p.1 p.2| / (|A₁ p.1 p.2 - A p.1 p.2| + 1)
  let bB0 : V × V → ℝ := fun p ↦
    if B p.1 p.2 = 0 then 1 else |B p.1 p.2| / (|B₁ p.1 p.2 - B p.1 p.2| + 1)
  let S_bounds : Finset ℝ :=
    insert 1 (Finset.univ.image bAδ ∪ Finset.univ.image bBδ ∪
      Finset.univ.image bA0 ∪ Finset.univ.image bB0)
  have hS_ne : S_bounds.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hS_pos : ∀ y ∈ S_bounds, 0 < y := by
    intro y hy
    simp only [S_bounds, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and] at hy
    rcases hy with rfl | (((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · exact zero_lt_one
    · exact div_pos hδ (by positivity)
    · exact div_pos hδ (by positivity)
    · dsimp only [bA0]
      split_ifs with h0
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr h0) (by positivity)
    · dsimp only [bB0]
      split_ifs with h0
      · exact zero_lt_one
      · exact div_pos (abs_pos.mpr h0) (by positivity)
  let η : ℝ := S_bounds.min' hS_ne
  have hη_pos : 0 < η := (Finset.lt_min'_iff S_bounds hS_ne).mpr hS_pos
  have hctrl₁ : Matrix.IsControllable (A + (1 : ℝ) • (A₁ - A)) (B + (1 : ℝ) • (B₁ - B)) := by
    simpa using hctrl
  obtain ⟨t, ht_pos, ht_lt, hctrl_t⟩ :=
    exists_small_line_perturbation_isControllable hctrl₁ hη_pos
  let Ahat : Matrix V V ℝ := A + t • (A₁ - A)
  let Bhat : Matrix V V ℝ := B + t • (B₁ - B)
  have hA_diff : ∀ i j, |Ahat i j - A i j| = t * |A₁ i j - A i j| := by
    intro i j
    have heq : Ahat i j - A i j = t * (A₁ i j - A i j) := by
      simp [Ahat]
    rw [heq, abs_mul, abs_of_pos ht_pos]
  have hB_diff : ∀ i j, |Bhat i j - B i j| = t * |B₁ i j - B i j| := by
    intro i j
    have heq : Bhat i j - B i j = t * (B₁ i j - B i j) := by
      simp [Bhat]
    rw [heq, abs_mul, abs_of_pos ht_pos]
  refine ⟨Ahat, Bhat, sameStructure_iff.mpr ⟨?_, ?_⟩, hctrl_t, fun i j ↦ ⟨?_, ?_⟩⟩
  · intro i j
    constructor
    · intro hA0
      have hA₁0 : A₁ i j = 0 := (hsameA i j).mp hA0
      simp [Ahat, hA0, hA₁0]
    · intro hAhat0
      by_contra hAne
      have hle : η ≤ bA0 (i, j) := Finset.min'_le S_bounds _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j))))))
      have hlt_div : t < |A i j| / (|A₁ i j - A i j| + 1) := by
        have hb : bA0 (i, j) = |A i j| / (|A₁ i j - A i j| + 1) := by simp [bA0, hAne]
        exact lt_of_lt_of_le ht_lt (hb ▸ hle)
      have hmul_lt : t * (|A₁ i j - A i j| + 1) < |A i j| :=
        (lt_div_iff₀ (by positivity)).mp hlt_div
      have habs_lt : |Ahat i j - A i j| < |A i j| := by
        rw [hA_diff i j]
        nlinarith
      rw [hAhat0, zero_sub, abs_neg] at habs_lt
      exact lt_irrefl _ habs_lt
  · intro i j
    constructor
    · intro hB0
      have hB₁0 : B₁ i j = 0 := (hsameB i j).mp hB0
      simp [Bhat, hB0, hB₁0]
    · intro hBhat0
      by_contra hBne
      have hle : η ≤ bB0 (i, j) := Finset.min'_le S_bounds _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
      have hlt_div : t < |B i j| / (|B₁ i j - B i j| + 1) := by
        have hb : bB0 (i, j) = |B i j| / (|B₁ i j - B i j| + 1) := by simp [bB0, hBne]
        exact lt_of_lt_of_le ht_lt (hb ▸ hle)
      have hmul_lt : t * (|B₁ i j - B i j| + 1) < |B i j| :=
        (lt_div_iff₀ (by positivity)).mp hlt_div
      have habs_lt : |Bhat i j - B i j| < |B i j| := by
        rw [hB_diff i j]
        nlinarith
      rw [hBhat0, zero_sub, abs_neg] at habs_lt
      exact lt_irrefl _ habs_lt
  · have hle : η ≤ bAδ (i, j) := Finset.min'_le S_bounds _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))))
    have hlt_div : t < δ / (|A₁ i j - A i j| + 1) := lt_of_lt_of_le ht_lt hle
    have hmul_lt : t * (|A₁ i j - A i j| + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp hlt_div
    rw [hA_diff i j]
    nlinarith
  · have hle : η ≤ bBδ (i, j) := Finset.min'_le S_bounds _
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))))
    have hlt_div : t < δ / (|B₁ i j - B i j| + 1) := lt_of_lt_of_le ht_lt hle
    have hmul_lt : t * (|B₁ i j - B i j| + 1) < δ :=
      (lt_div_iff₀ (by positivity)).mp hlt_div
    rw [hB_diff i j]
    nlinarith

end Perturbation

end Papers.arxiv_2104_01850
