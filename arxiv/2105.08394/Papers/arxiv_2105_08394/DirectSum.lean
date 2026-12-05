module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W. T. Gowers, "The slice rank of a direct
   sum", arXiv:2105.08394 (v2), https://arxiv.org/abs/2105.08394. Original paper copyright (c)
   2021 W. T. Gowers, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_08394.Defs
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projection

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Direct-Sum Additivity, Block Upper-Triangularity, and Diagonal Slice Rank (`arXiv:2105.08394v2`)

Section 2, the Section 1 direct-sum and diagonal-tensor consequences, and the Section 4 diagonal
Kronecker multiplicativity corollary of W. T. Gowers, *The slice rank of a direct sum*
(`arXiv:2105.08394v2`): Sawin–Tao duality (`main.tex:175–184`), Gaussian elimination and dual
subspace splitting (`main.tex:191–200`), Theorem `` (`main.tex:210–227`), Theorem
`` and $m$-fold direct sums (`main.tex:130–133, 186–208`), Corollary
`` (`main.tex:231–242`), Tao's Lemma `` (`main.tex:111–122,
133`, both proofs), and diagonal Kronecker multiplicativity (`main.tex:859`).

## Main declarations
* `hasSliceRankAtMost_iff_exists_dual_subspaces`, `sliceRank_le_iff_exists_dual_subspaces`.
* `exists_basis_strictMono_firstNonzero`, `exists_basis_strictAnti_lastNonzero`,
  `dual_subspace_split_option1`, `dual_subspace_split_option2`.
* `sliceRank_add_le_of_multiBlockComp_eq_zero`, `sliceRank_fst_add_snd_le_of_prod`,
  `sliceRank_compl_projections_le`, `sliceRank_sum_le_of_isBlockUpperTriangular`.
* `sliceRank_tensorDirectSum`, `sliceRank_internalDirectSum`, `coordSliceRank_coordDirectSum`,
  `coordSliceRank_coordIndexedDirectSum`.
* `coordSliceRank_of_isDiagonalTensor`, `coordSliceRank_threeTensor_of_diagonal_tao`,
  `coordSliceRank_coordKronecker_of_isDiagonalTensor`.

## Source correspondence
* `main.tex` (`arXiv:2105.08394v2`), lines 111–134, 161–243, 859.

## Formalization Notes
None.
-/

public section
open PiTensorProduct
open scoped TensorProduct
namespace Papers.arxiv_2105_08394

/-! ### 1. Sawin–Tao Duality Lemma (`main.tex:175–184`) -/
section SawinTaoDuality
private lemma hasCoordSliceRankAtMost_of_support_cover {R ι : Type*} [CommSemiring R]
    {X : ι → Type*} : ∀ {r : ℕ} {T : (∀ i, X i) → R} (idx : Fin r → ι) (val : ∀ a, X (idx a)),
      (∀ x, T x ≠ 0 → ∃ a : Fin r, x (idx a) = val a) → HasCoordSliceRankAtMost R X r T
  | 0, T, _, _, hcov => (show T = 0 from funext fun x ↦ by
      by_contra hx; obtain ⟨a, _⟩ := hcov x hx; exact Fin.elim0 a) ▸
      hasCoordSliceRankAtMost_zero_iff.mpr rfl
  | r + 1, T, idx, val, hcov => by
    classical
    let T₁ : (∀ i, X i) → R := fun x ↦ if x (idx 0) = val 0 then 0 else T x
    have ih := hasCoordSliceRankAtMost_of_support_cover (T := T₁) (fun b : Fin r ↦ idx b.succ)
      (fun b ↦ val b.succ) fun x hx ↦ by
        obtain ⟨a, ha⟩ := hcov x fun h ↦ hx (by simp [T₁, h])
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
        · exact (hx (by simp [T₁, ha])).elim
        · exact ⟨b, ha⟩
    let ext0 (z : ∀ j : ({idx 0}ᶜ : Set ι), X j) (m : ι) : X m :=
      if hm : m = idx 0 then hm ▸ val 0 else z ⟨m, hm⟩
    have h1 : HasCoordSliceRankAtMost R X 1
        (fun x ↦ (if x (idx 0) = val 0 then (1 : R) else 0) * T (ext0 fun j ↦ x j.1)) :=
      hasCoordSliceRankAtMost_iff.mpr ⟨fun _ ↦ idx 0, fun _ y ↦ if y = val 0 then 1 else 0,
        fun _ z ↦ T (ext0 z), by ext x; simp⟩
    refine (show T₁ + (fun x ↦ (if x (idx 0) = val 0 then (1 : R) else 0) *
        T (ext0 fun j ↦ x j.1)) = T from funext fun x ↦ ?_) ▸ ih.add h1
    by_cases hx0 : x (idx 0) = val 0
    · have hext : (ext0 fun j ↦ x j.1) = x := funext fun m ↦ by
        by_cases hm : m = idx 0 <;> [subst hm; skip] <;> simp [ext0, *]
      simp [T₁, hx0, hext]
    · simp [T₁, hx0]

/-- Equivalence between vanishing of `PiTensorProduct.dualDistrib` on `⨂[R] i, U i` and vanishing
of `PiTensorProduct.algebraicDualEval` on slotwise elements of `U i`. -/
theorem forall_dualDistrib_map_subtype_eq_zero_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (U : ∀ i, Submodule R (Module.Dual R (V i))) (T : ⨂[R] i, V i) :
    (∀ u : ⨂[R] i, U i,
      PiTensorProduct.dualDistrib (PiTensorProduct.map (fun i ↦ (U i).subtype) u) T = 0) ↔
    (∀ f : ∀ i, Module.Dual R (V i), (∀ i, f i ∈ U i) → algebraicDualEval T f = 0) := by
  refine ⟨fun h f hf ↦ ?_, fun h u ↦ ?_⟩
  · rw [algebraicDualEval_eq_dualDistrib_tprod, show (⨂ₜ[R] i, f i) =
      PiTensorProduct.map (fun i ↦ (U i).subtype) (⨂ₜ[R] i, (⟨f i, hf i⟩ : U i)) by simp]
    exact h _
  · induction u using PiTensorProduct.induction_on with
    | smul_tprod c g =>
      rw [map_smul, map_smul, LinearMap.smul_apply,
        show PiTensorProduct.tprod R g = ⨂ₜ[R] i, g i from rfl, PiTensorProduct.map_tprod]
      simp only [Submodule.coe_subtype, ← algebraicDualEval_eq_dualDistrib_tprod,
        h (fun i ↦ (g i : Module.Dual R (V i))) (fun i ↦ (g i).2), smul_zero]
    | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]

private lemma basis_piTensorProduct_equivFun_eq_algebraicDualEval {K ι : Type*} [Field K]
    [Fintype ι] {V κ : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] [∀ i, Finite (κ i)] [∀ i, DecidableEq (κ i)]
    (bDual : ∀ i, Module.Basis (κ i) K (Module.Dual K (V i))) (T : ⨂[K] i, V i) (m : ∀ i, κ i) :
    (Basis.piTensorProduct
      (fun i ↦ (bDual i).dualBasis.map (Module.evalEquiv K (V i)).symm)).equivFun T m =
      algebraicDualEval T (fun i ↦ bDual i (m i)) := by
  have : ∀ i, Fintype (κ i) := fun i ↦ Fintype.ofFinite (κ i)
  let b (i : ι) := (bDual i).dualBasis.map (Module.evalEquiv K (V i)).symm
  have heval (i : ι) (φ : Module.Dual K (Module.Dual K (V i))) (f : Module.Dual K (V i)) :
      f ((Module.evalEquiv K (V i)).symm φ) = φ f := by
    have h := DFunLike.congr_fun ((Module.evalEquiv K (V i)).apply_symm_apply φ) f
    rwa [Module.evalEquiv_apply, Module.Dual.eval_apply] at h
  have hcoord (i : ι) (x : V i) (a : κ i) : (b i).repr x a = bDual i a x := by
    conv_rhs => rw [← (b i).sum_repr x]
    rw [map_sum]; simp only [map_smul, smul_eq_mul, b, Module.Basis.map_apply, heval,
      Module.Basis.dualBasis_apply_self]
    rw [Finset.sum_eq_single a (fun c _ hca ↦ by simp [hca.symm]) (by simp)]; simp
  change (Basis.piTensorProduct b).equivFun T m = _
  induction T using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, Pi.smul_apply, smul_apply, smul_eq_mul, Module.Basis.equivFun_apply,
      Basis.piTensorProduct_repr_tprod_apply, algebraicDualEval_tprod]
    exact congrArg (c * ·) (Finset.prod_congr rfl fun i _ ↦ hcoord i (v i) (m i))
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, add_apply, hx, hy]

/-- **Sawin–Tao Duality Lemma** (`main.tex:175–184`): over a field `K` and nonempty finite `ι`,
`T : ⨂[K] i, V i` has slice rank at most `r` iff there exist dual subspaces `U i ≤ Dual K (V i)`
of codimension sum `≤ r` whose tensor product annihilates `T`. -/
theorem hasSliceRankAtMost_iff_exists_dual_subspaces {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] {r : ℕ} {T : ⨂[K] i, V i} :
    HasSliceRankAtMost K V r T ↔
      ∃ U : ∀ i, Submodule K (Module.Dual K (V i)),
        (∑ i, Module.finrank K (Module.Dual K (V i) ⧸ U i) ≤ r) ∧
        ∀ u : ⨂[K] i, U i,
          PiTensorProduct.dualDistrib (PiTensorProduct.map (fun i ↦ (U i).subtype) u) T = 0 := by
  classical
  simp_rw [forall_dualDistrib_map_subtype_eq_zero_iff]; constructor
  · intro hT; rcases hasSliceRankAtMost_iff_sum_le.mp hT with ⟨cnt, hcnt, v, w, rfl⟩
    let S (i : ι) : Submodule K (V i) := Submodule.span K (Set.range (v i))
    refine ⟨fun i ↦ (S i).dualAnnihilator, (Finset.sum_le_sum fun i _ ↦ ?_).trans hcnt,
      fun f hf ↦ ?_⟩
    · dsimp only; have hq := Submodule.finrank_quotient_add_finrank (S i).dualAnnihilator
      have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (S i)
      have hd : Module.finrank K (Module.Dual K (V i)) = Module.finrank K (V i) :=
        Subspace.dual_finrank_eq
      let L : (Fin (cnt i) → K) →ₗ[K] V i :=
        ⟨⟨fun c ↦ ∑ j, c j • v i j, fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]⟩,
          fun _ _ ↦ by simp [mul_smul, Finset.smul_sum]⟩
      have hsub : S i ≤ LinearMap.range L := Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦
        ⟨Pi.single j 1, by simp [← hj, L, Pi.single_apply]⟩
      have hS_le := (Submodule.finrank_mono hsub).trans ((LinearMap.finrank_range_le L).trans
        (by simp : Module.finrank K (Fin (cnt i) → K) ≤ cnt i))
      omega
    · rw [map_sum, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_sum, FunLike.coe_sum, Finset.sum_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [algebraicDualEval_eq_dualDistrib_tprod, ← dualDistrib_contraction_apply,
        contraction_tprod, (Submodule.mem_dualAnnihilator (f i)).mp (hf i) (v i j)
          (Submodule.subset_span ⟨j, rfl⟩), zero_smul, map_zero, LinearMap.zero_apply]
  · rintro ⟨U, hcodim, horth⟩; choose W hW using fun i ↦ (U i).exists_isCompl
    have hW_dim (i : ι) : Module.finrank K (W i) = Module.finrank K (Module.Dual K (V i) ⧸ U i) :=
      by
        have hq := Submodule.finrank_quotient_add_finrank (U i)
        have hp := LinearEquiv.finrank_eq (Submodule.prodEquivOfIsCompl (U i) (W i) (hW i))
        rw [Module.finrank_prod] at hp; omega
    let κ (i : ι) := Fin (Module.finrank K (U i)) ⊕ Fin (Module.finrank K (W i))
    let bDual (i : ι) : Module.Basis (κ i) K (Module.Dual K (V i)) :=
      ((Module.finBasis K (U i)).prod (Module.finBasis K (W i))).map
        (Submodule.prodEquivOfIsCompl (U i) (W i) (hW i))
    let b (i : ι) := (bDual i).dualBasis.map (Module.evalEquiv K (V i)).symm
    let F : (∀ i, κ i) → K := (Basis.piTensorProduct b).equivFun T
    have hsupp (m : ∀ i, κ i) (hm : F m ≠ 0) :
        ∃ (i : ι) (c : Fin (Module.finrank K (W i))), m i = Sum.inr c := by
      by_contra hno; push Not at hno
      refine hm ((basis_piTensorProduct_equivFun_eq_algebraicDualEval bDual T m).trans
        (horth _ fun i ↦ ?_))
      rcases hi : m i with a | c <;> [simp [bDual, κ]; exact absurd hi (hno i c)]
    let e : Fin (∑ i, Module.finrank K (W i)) ≃ Σ i : ι, Fin (Module.finrank K (W i)) :=
      (Fintype.equivOfCardEq (by simp)).symm
    have hcov : HasCoordSliceRankAtMost K κ (∑ i, Module.finrank K (W i)) F :=
      hasCoordSliceRankAtMost_of_support_cover (fun a ↦ (e a).1) (fun a ↦ Sum.inr (e a).2)
        fun m hm ↦ let ⟨i, c, hmc⟩ := hsupp m hm
          ⟨e.symm ⟨i, c⟩, by rw [e.apply_symm_apply]; exact hmc⟩
    refine sliceRank_le_iff.mp ?_; rw [← coordSliceRank_basis_piTensorProduct_equivFun b T]
    exact (coordSliceRank_le_iff.mpr hcov).trans
      ((Finset.sum_le_sum fun i _ ↦ (hW_dim i).le).trans hcodim)

/-- Pure-tensor formulation of the Sawin–Tao duality lemma via `algebraicDualEval`. -/
theorem hasSliceRankAtMost_iff_exists_dual_subspaces_tprod {K ι : Type*} [Field K] [Fintype ι]
    [Nonempty ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] {r : ℕ} {T : ⨂[K] i, V i} :
    HasSliceRankAtMost K V r T ↔ ∃ U : ∀ i, Submodule K (Module.Dual K (V i)),
      (∑ i, Module.finrank K (Module.Dual K (V i) ⧸ U i) ≤ r) ∧
      ∀ f : ∀ i, Module.Dual K (V i), (∀ i, f i ∈ U i) → algebraicDualEval T f = 0 := by
  rw [hasSliceRankAtMost_iff_exists_dual_subspaces]
  simp_rw [forall_dualDistrib_map_subtype_eq_zero_iff]

/-- `sliceRank` inequality form of the Sawin–Tao duality lemma (`main.tex:175`). -/
theorem sliceRank_le_iff_exists_dual_subspaces {K ι : Type*} [Field K] [Fintype ι] [Nonempty ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    [∀ i, FiniteDimensional K (V i)] {r : ℕ} {T : ⨂[K] i, V i} :
    sliceRank K V T ≤ r ↔ ∃ U : ∀ i, Submodule K (Module.Dual K (V i)),
      (∑ i, Module.finrank K (Module.Dual K (V i) ⧸ U i) ≤ r) ∧
      ∀ u : ⨂[K] i, U i,
        PiTensorProduct.dualDistrib (PiTensorProduct.map (fun i ↦ (U i).subtype) u) T = 0 :=
  sliceRank_le_iff.trans hasSliceRankAtMost_iff_exists_dual_subspaces
end SawinTaoDuality

/-! ### 2. Gaussian Elimination and Dual Subspace Splitting (`main.tex:191–200`) -/
section DualSubspaceSplitting
private lemma pivotRestrict_surjective_and_basis {K : Type*} [Field K] {n : ℕ}
    (U : Submodule K (Fin n → K)) :
    ∃ P : Finset (Fin n), P.card = Module.finrank K U ∧ (∃ h ∈ U, ∀ p ∈ P, h p = 1) ∧
      ∃ u : P → U, LinearIndependent K u ∧
        ∀ p : P, (u p : Fin n → K) p.1 ≠ 0 ∧ ∀ y < p.1, (u p : Fin n → K) y = 0 := by
  classical
  let P := Finset.univ.filter fun p : Fin n ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0
  let res : U →ₗ[K] (P → K) := ⟨⟨fun f p ↦ f.1 p.1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; by_contra hf_ne
    let S := Finset.univ.filter fun x : Fin n ↦ f.1 x ≠ 0
    have hS : S.Nonempty := by
      by_contra h0; refine hf_ne (Subtype.ext (funext fun x ↦ ?_))
      by_contra hx; exact h0 ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
    let p₀ := S.min' hS; have hp₀_ne : f.1 p₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hp₀_lt (y) (hy : y < p₀) : f.1 y = 0 := by
      by_contra hne; exact not_le.mpr hy (Finset.min'_le S y (Finset.mem_filter.mpr ⟨by simp, hne⟩))
    exact hp₀_ne (congrFun (LinearMap.mem_ker.mp hf)
      ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, f.1, f.2, hp₀_ne, hp₀_lt⟩⟩)
  have hle₁ : Module.finrank K U ≤ P.card :=
    (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
  choose f hfU hf_ne hf_lt using fun p : P ↦ (Finset.mem_filter.mp p.2).2
  let u : P → U := fun p ↦ ⟨f p, hfU p⟩
  have hli : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]; intro c hc; by_contra hnot; push Not at hnot
    let T := Finset.univ.filter fun p : P ↦ c p ≠ 0
    have hT : T.Nonempty := let ⟨p, hp⟩ := hnot; ⟨p, Finset.mem_filter.mpr ⟨by simp, hp⟩⟩
    let p₀ : P := T.min' hT; have hcp₀ : c p₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem T hT)).2
    have heval : (U.subtype (∑ p : P, c p • u p)) p₀.1 = 0 := by rw [hc]; rfl
    have hsingle : (U.subtype (∑ p : P, c p • u p)) p₀.1 = c p₀ * f p₀ p₀.1 := by
      rw [map_sum, Finset.sum_apply]
      simp only [map_smul, Submodule.coe_subtype, Pi.smul_apply, smul_eq_mul, u]
      refine Finset.sum_eq_single p₀ (fun p _ hp ↦ ?_) (by simp)
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · have hcp : c p = 0 := by
          by_contra hne
          exact not_le.mpr hlt (Finset.min'_le T p (Finset.mem_filter.mpr ⟨by simp, hne⟩))
        rw [hcp, zero_mul]
      · rw [hf_lt p p₀.1 hgt, mul_zero]
    exact mul_ne_zero hcp₀ (hf_ne p₀) (hsingle ▸ heval)
  have hcard : P.card = Module.finrank K U :=
    le_antisymm (by simpa using hli.fintype_card_le_finrank) hle₁
  obtain ⟨⟨h, hhU⟩, hh1⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hcard.symm])).mp hinj (fun _ ↦ 1)
  exact ⟨P, hcard, ⟨h, hhU, fun p hp ↦ congrFun hh1 ⟨p, hp⟩⟩, u, hli, fun p ↦ ⟨hf_ne p, hf_lt p⟩⟩

/-- **Gaussian elimination, first option** (`main.tex:193`): `U ≤ (Fin n → K)` admits a basis whose
first nonzero coordinate strictly increases with the basis index. -/
theorem exists_basis_strictMono_firstNonzero {K : Type*} [Field K] {n : ℕ}
    (U : Submodule K (Fin n → K)) :
    ∃ (b : Module.Basis (Fin (Module.finrank K U)) K U) (piv : Fin (Module.finrank K U) → Fin n),
      StrictMono piv ∧ ∀ j, (b j : Fin n → K) (piv j) ≠ 0 ∧ ∀ h < piv j, (b j : Fin n → K) h = 0 :=
  by
    obtain ⟨P, hcard, _, u, hli, hu⟩ := pivotRestrict_surjective_and_basis U
    let iso : Fin (Module.finrank K U) ≃o P := P.orderIsoOfFin hcard
    let b := basisOfLinearIndependentOfCardEqFinrank' (u ∘ iso) (hli.comp iso iso.injective)
      (by simp)
    refine ⟨b, fun j ↦ (iso j).1, fun _ _ hij ↦ iso.strictMono hij, fun j ↦ ?_⟩
    rw [show b j = u (iso j) by simp [b]]; exact hu (iso j)

/-- **Gaussian elimination, second option** (`main.tex:193`): `U ≤ (Fin n → K)` admits a basis whose
last nonzero coordinate strictly decreases with the basis index. -/
theorem exists_basis_strictAnti_lastNonzero {K : Type*} [Field K] {n : ℕ}
    (U : Submodule K (Fin n → K)) :
    ∃ (b : Module.Basis (Fin (Module.finrank K U)) K U) (piv : Fin (Module.finrank K U) → Fin n),
      StrictAnti piv ∧ ∀ j, (b j : Fin n → K) (piv j) ≠ 0 ∧ ∀ h > piv j, (b j : Fin n → K) h = 0 :=
  by
    let revE : (Fin n → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.funCongrLeft K K Fin.revPerm
    let U' := U.map revE.toLinearMap
    let fwdE : U ≃ₗ[K] U' := U.equivMapOfInjective revE.toLinearMap revE.injective
    obtain ⟨b', piv', hpiv', hb'⟩ := exists_basis_strictMono_firstNonzero U'
    have hdim : Module.finrank K U' = Module.finrank K U := LinearEquiv.finrank_eq fwdE.symm
    let b := (b'.reindex (finCongr hdim)).map fwdE.symm
    refine ⟨b, fun j ↦ Fin.rev (piv' (finCongr hdim.symm j)),
      fun _ _ hij ↦ Fin.rev_strictAnti (hpiv' (by simpa using hij)), fun j ↦ ?_⟩
    let j' := finCongr hdim.symm j
    have hcoe (x : Fin n) : (b j : Fin n → K) x = (b' j' : Fin n → K) (Fin.rev x) := by
      have hz : revE (fwdE.symm (b' j') : Fin n → K) = (b' j' : Fin n → K) := by
        change (fwdE (fwdE.symm (b' j')) : Fin n → K) = _; rw [fwdE.apply_symm_apply]
      simpa [b, j', revE, Fin.revPerm] using congrFun hz (Fin.rev x)
    exact ⟨by rw [hcoe, Fin.rev_rev]; exact (hb' j').1,
      fun h hh ↦ by rw [hcoe]; exact (hb' j').2 (Fin.rev h) (Fin.rev_lt_iff.mpr hh)⟩

/-- Restriction of a linear functional on `V₁ × V₂` to the first factor `V₁`. -/
def dualRestrictFst (K V₁ V₂ : Type*) [CommSemiring K] [AddCommMonoid V₁] [Module K V₁]
    [AddCommMonoid V₂] [Module K V₂] : Module.Dual K (V₁ × V₂) →ₗ[K] Module.Dual K V₁ :=
  ⟨⟨fun φ ↦ φ.comp (LinearMap.inl K V₁ V₂), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] theorem dualRestrictFst_apply {K V₁ V₂ : Type*} [CommSemiring K] [AddCommMonoid V₁]
    [Module K V₁] [AddCommMonoid V₂] [Module K V₂] (φ : Module.Dual K (V₁ × V₂)) (v₁ : V₁) :
    dualRestrictFst K V₁ V₂ φ v₁ = φ (v₁, 0) := by rfl

/-- Restriction of a linear functional on `V₁ × V₂` to the second factor `V₂`. -/
def dualRestrictSnd (K V₁ V₂ : Type*) [CommSemiring K] [AddCommMonoid V₁] [Module K V₁]
    [AddCommMonoid V₂] [Module K V₂] : Module.Dual K (V₁ × V₂) →ₗ[K] Module.Dual K V₂ :=
  ⟨⟨fun φ ↦ φ.comp (LinearMap.inr K V₁ V₂), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

@[simp] theorem dualRestrictSnd_apply {K V₁ V₂ : Type*} [CommSemiring K] [AddCommMonoid V₁]
    [Module K V₁] [AddCommMonoid V₂] [Module K V₂] (φ : Module.Dual K (V₁ × V₂)) (v₂ : V₂) :
    dualRestrictSnd K V₁ V₂ φ v₂ = φ (0, v₂) := by rfl

/-- **Dual subspace splitting, Option 1** (`main.tex:195, 199`). -/
theorem dual_subspace_split_option1 {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (U : Submodule K (Module.Dual K (V₁ × V₂))) :
    let res₁ := dualRestrictFst K V₁ V₂; let res₂ := dualRestrictSnd K V₁ V₂
    let U₁ := U.map res₁; let U₂ := (U ⊓ LinearMap.ker res₁).map res₂
    Module.finrank K (Module.Dual K V₁ ⧸ U₁) + Module.finrank K (Module.Dual K V₂ ⧸ U₂) =
        Module.finrank K (Module.Dual K (V₁ × V₂) ⧸ U) ∧
      (∀ w₁ ∈ U₁, ∃ u ∈ U, res₁ u = w₁) ∧ (∀ w₂ ∈ U₂, ∃ u ∈ U, res₁ u = 0 ∧ res₂ u = w₂) := by
  dsimp only; set res₁ := dualRestrictFst K V₁ V₂; set res₂ := dualRestrictSnd K V₁ V₂
  set U₁ := U.map res₁; set K₁ : Submodule K (Module.Dual K (V₁ × V₂)) := U ⊓ LinearMap.ker res₁
  set U₂ := K₁.map res₂; refine ⟨?_, fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
  · let f₁ : U →ₗ[K] Module.Dual K V₁ := res₁.domRestrict U
    have hker_eq : (LinearMap.ker f₁).map U.subtype = K₁ := by
      ext φ; simp only [Submodule.mem_map, LinearMap.mem_ker, f₁, LinearMap.domRestrict_apply,
        Submodule.coe_subtype, K₁, Submodule.mem_inf]
      exact ⟨fun ⟨⟨u, hu⟩, h0, hφ⟩ ↦ ⟨hφ ▸ hu, hφ ▸ h0⟩, fun ⟨hu, h0⟩ ↦ ⟨⟨φ, hu⟩, h0, rfl⟩⟩
    have hker_dim : Module.finrank K (LinearMap.ker f₁) = Module.finrank K K₁ :=
      (LinearEquiv.finrank_eq
        ((LinearMap.ker f₁).equivMapOfInjective U.subtype U.injective_subtype)).trans
        (by rw [hker_eq])
    let f₂ : K₁ →ₗ[K] Module.Dual K V₂ := res₂.domRestrict K₁
    have hf₂_inj : Function.Injective f₂ := fun ⟨φ, _, hφ₁⟩ ⟨ψ, _, hψ₁⟩ hφψ ↦
      Subtype.ext <| LinearMap.ext fun ⟨v₁, v₂⟩ ↦ by
        have h1 : φ (v₁, (0 : V₂)) - ψ (v₁, (0 : V₂)) = 0 := by
          simpa [res₁] using sub_eq_zero.mpr
            ((DFunLike.congr_fun (LinearMap.mem_ker.mp hφ₁) v₁).trans
              (DFunLike.congr_fun (LinearMap.mem_ker.mp hψ₁) v₁).symm)
        have h2 : φ ((0 : V₁), v₂) - ψ ((0 : V₁), v₂) = 0 := by
          simpa [f₂, res₂] using sub_eq_zero.mpr (DFunLike.congr_fun hφψ v₂)
        have hsum : (v₁, v₂) = (v₁, (0 : V₂)) + ((0 : V₁), v₂) :=
          Prod.ext (add_zero v₁).symm (zero_add v₂).symm
        exact sub_eq_zero.mp (by rw [hsum, map_add, map_add]; linear_combination h1 + h2)
    have hU₂_eq : U₂ = LinearMap.range f₂ := by ext; simp [f₂, U₂]
    have hU₂_dim : Module.finrank K U₂ = Module.finrank K K₁ := by
      rw [hU₂_eq, LinearMap.finrank_range_of_inj hf₂_inj]
    have hrn := LinearMap.finrank_range_add_finrank_ker f₁
    rw [show LinearMap.range f₁ = U₁ by ext; simp [f₁, U₁], hker_dim, ← hU₂_dim] at hrn
    have hq₁ := Submodule.finrank_quotient_add_finrank U₁
    have hq₂ := Submodule.finrank_quotient_add_finrank U₂
    have hqU := Submodule.finrank_quotient_add_finrank U
    rw [Subspace.dual_finrank_eq] at hq₁ hq₂ hqU; rw [Module.finrank_prod] at hqU; omega
  · rcases Submodule.mem_map.mp hw₁ with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
  · rcases Submodule.mem_map.mp hw₂ with ⟨u, ⟨hu, hk⟩, rfl⟩
    exact ⟨u, hu, LinearMap.mem_ker.mp hk, rfl⟩

/-- **Dual subspace splitting, Option 2** (`main.tex:197, 199`). -/
theorem dual_subspace_split_option2 {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [FiniteDimensional K V₁] [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (U : Submodule K (Module.Dual K (V₁ × V₂))) :
    let res₁ := dualRestrictFst K V₁ V₂; let res₂ := dualRestrictSnd K V₁ V₂
    let U₁ := (U ⊓ LinearMap.ker res₂).map res₁; let U₂ := U.map res₂
    Module.finrank K (Module.Dual K V₁ ⧸ U₁) + Module.finrank K (Module.Dual K V₂ ⧸ U₂) =
        Module.finrank K (Module.Dual K (V₁ × V₂) ⧸ U) ∧
      (∀ w₁ ∈ U₁, ∃ u ∈ U, res₂ u = 0 ∧ res₁ u = w₁) ∧ (∀ w₂ ∈ U₂, ∃ u ∈ U, res₂ u = w₂) := by
  dsimp only; set res₁ := dualRestrictFst K V₁ V₂; set res₂ := dualRestrictSnd K V₁ V₂
  set U₁ := (U ⊓ LinearMap.ker res₂).map res₁; set U₂ := U.map res₂
  refine ⟨?_, fun w₁ hw₁ ↦ ?_, fun w₂ hw₂ ↦ ?_⟩
  · let swapDual : Module.Dual K (V₁ × V₂) ≃ₗ[K] Module.Dual K (V₂ × V₁) :=
      (LinearEquiv.prodComm K V₂ V₁).dualMap
    let U' : Submodule K (Module.Dual K (V₂ × V₁)) := U.map swapDual.toLinearMap
    obtain ⟨hcodim, _, _⟩ := dual_subspace_split_option1 U'
    have hf1 (u : Module.Dual K (V₁ × V₂)) : dualRestrictFst K V₂ V₁ (swapDual u) = res₂ u :=
      LinearMap.ext fun _ ↦ rfl
    have hf2 (u : Module.Dual K (V₁ × V₂)) : dualRestrictSnd K V₂ V₁ (swapDual u) = res₁ u :=
      LinearMap.ext fun _ ↦ rfl
    have hU₁'_eq : U'.map (dualRestrictFst K V₂ V₁) = U₂ := by
      ext w₂; simp only [U', U₂, Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, (hf1 u).symm.trans h⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨swapDual u, ⟨u, hu, rfl⟩, (hf1 u).trans h⟩⟩
    have hU₂'_eq : (U' ⊓ LinearMap.ker (dualRestrictFst K V₂ V₁)).map (dualRestrictSnd K V₂ V₁) =
        U₁ := by
      ext w₁; simp only [U', U₁, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker,
        LinearEquiv.coe_coe]
      exact ⟨fun ⟨_, ⟨⟨u, hu, rfl⟩, h0⟩, h1⟩ ↦
          ⟨u, ⟨hu, (hf1 u).symm.trans h0⟩, (hf2 u).symm.trans h1⟩,
        fun ⟨u, ⟨hu, h0⟩, h1⟩ ↦
          ⟨swapDual u, ⟨⟨u, hu, rfl⟩, (hf1 u).trans h0⟩, (hf2 u).trans h1⟩⟩
    have hq₁ := Submodule.finrank_quotient_add_finrank U'
    have hq₂ := Submodule.finrank_quotient_add_finrank U
    have hdimU : Module.finrank K U = Module.finrank K U' :=
      LinearEquiv.finrank_eq (U.equivMapOfInjective swapDual.toLinearMap swapDual.injective)
    rw [Subspace.dual_finrank_eq, Module.finrank_prod] at hq₁ hq₂
    rw [hU₁'_eq, hU₂'_eq] at hcodim; omega
  · rcases Submodule.mem_map.mp hw₁ with ⟨u, ⟨hu, hk⟩, rfl⟩
    exact ⟨u, hu, LinearMap.mem_ker.mp hk, rfl⟩
  · rcases Submodule.mem_map.mp hw₂ with ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
end DualSubspaceSplitting

/-! ### 3. Theorem `` — Asymmetric Block-Projection Bound (`main.tex:210–227`) -/
section GeneralBlockBound
private lemma map_map_eq {R ι : Type*} [CommSemiring R] {A B C : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module R (B i)] [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)]
    (g : ∀ i, B i →ₗ[R] C i) (f : ∀ i, A i →ₗ[R] B i) (S : ⨂[R] i, A i) :
    PiTensorProduct.map g (PiTensorProduct.map f S) = PiTensorProduct.map (fun i ↦ g i ∘ₗ f i) S :=
  by
    induction S using PiTensorProduct.induction_on with
    | smul_tprod c v => simp [show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl]
    | add x y hx hy => simp [map_add, hx, hy]
private lemma congr_eq_map {R ι : Type*} [CommSemiring R] {A B : ι → Type*}
    [∀ i, AddCommMonoid (A i)] [∀ i, Module R (A i)] [∀ i, AddCommMonoid (B i)]
    [∀ i, Module R (B i)] (e : ∀ i, A i ≃ₗ[R] B i) (S : ⨂[R] i, A i) :
    PiTensorProduct.congr e S = PiTensorProduct.map (fun i ↦ (e i).toLinearMap) S := by
  induction S using PiTensorProduct.induction_on with
  | smul_tprod c v => simp [show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl]
  | add x y hx hy => simp [map_add, hx, hy]
private lemma map_eq_zero_of_coord_zero {R ι : Type*} [CommSemiring R] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, AddCommMonoid (N i)]
    [∀ i, Module R (N i)] {f : ∀ i, M i →ₗ[R] N i} (i₀ : ι) (hf : f i₀ = 0) (S : ⨂[R] i, M i) :
    PiTensorProduct.map f S = 0 := by
  induction S using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [map_smul, show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl, PiTensorProduct.map_tprod]
    exact smul_eq_zero_of_right c ((PiTensorProduct.tprod R).map_coord_zero i₀ (by simp [hf]))
  | add x y hx hy => simp [map_add, hx, hy]
private lemma finTwo_eq_zero_of_ne_one {x : Fin 2} (h : x ≠ 1) : x = 0 := by
  rcases Fin.eq_zero_or_eq_succ x with h0 | ⟨b, hb⟩ <;> [exact h0; (fin_cases b; exact absurd hb h)]
private lemma eq_zero_and_exists_eq_one_of_not {ι : Type*} {i₀ : ι} {α : ι → Fin 2}
    (hα : ¬ (α i₀ = 1 ∨ ∀ i, α i = 0)) : α i₀ = 0 ∧ ∃ i₁, α i₁ = 1 := by
  refine ⟨finTwo_eq_zero_of_ne_one fun h1 ↦ hα (Or.inl h1), ?_⟩
  by_contra hno1
  exact hα (Or.inr fun i ↦ finTwo_eq_zero_of_ne_one (forall_not_of_not_exists hno1 i))
private lemma algebraicDualEval_eq_sum_multiBlockComp {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [Fintype κ] [DecidableEq κ] {V : ι → κ → Type*} [∀ i c, AddCommMonoid (V i c)]
    [∀ i c, Module R (V i c)] (T : ⨂[R] i, ∀ c : κ, V i c)
    (u : ∀ i, Module.Dual R (∀ c : κ, V i c)) :
    (let _ : DecidableEq ι := Classical.decEq ι; algebraicDualEval T u =
      ∑ α : ι → κ, algebraicDualEval (multiBlockComp (R := R) V α T)
        (fun i ↦ u i ∘ₗ LinearMap.single R (V i) (α i))) := by
  classical
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, smul_apply, smul_eq_mul, ← Finset.mul_sum]; congr 1
    rw [show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl, algebraicDualEval_tprod]
    have hv (i : ι) : u i (v i) = ∑ c : κ, u i (LinearMap.single R (V i) c (v i c)) := by
      conv_lhs => rw [show v i = ∑ c : κ, LinearMap.single R (V i) c (v i c) by
        ext c'; simp [Finset.sum_apply]]
      rw [map_sum]
    simp_rw [hv, Fintype.prod_sum, multiBlockComp_tprod, algebraicDualEval_tprod,
      LinearMap.comp_apply]
  | add x y hx hy => simp only [map_add, add_apply, Finset.sum_add_distrib, hx, hy]
private lemma finTwo_dual_split_at {K : Type*} [Field K] (W : Fin 2 → Type*)
    [∀ c, AddCommGroup (W c)] [∀ c, Module K (W c)] [∀ c, FiniteDimensional K (W c)]
    (U : Submodule K (Module.Dual K (∀ c : Fin 2, W c))) (opt2 : Bool) :
    ∃ (U₀ : Submodule K (Module.Dual K (W 0))) (U₁ : Submodule K (Module.Dual K (W 1))),
      Module.finrank K (Module.Dual K (W 0) ⧸ U₀) + Module.finrank K (Module.Dual K (W 1) ⧸ U₁) =
        Module.finrank K (Module.Dual K (∀ c : Fin 2, W c) ⧸ U) ∧
      (∀ w₀ ∈ U₀, ∃ u ∈ U, u ∘ₗ LinearMap.single K W 0 = w₀ ∧
        (opt2 = true → u ∘ₗ LinearMap.single K W 1 = 0)) ∧
      (∀ w₁ ∈ U₁, ∃ u ∈ U, u ∘ₗ LinearMap.single K W 1 = w₁ ∧
        (opt2 = false → u ∘ₗ LinearMap.single K W 0 = 0)) := by
  let e := finTwoPiLinearEquivProd K W
  let Φ : Module.Dual K (∀ c : Fin 2, W c) ≃ₗ[K] Module.Dual K (W 0 × W 1) := e.symm.dualMap
  let U' : Submodule K (Module.Dual K (W 0 × W 1)) := U.map Φ.toLinearMap
  have h0 (u : Module.Dual K (∀ c : Fin 2, W c)) :
      dualRestrictFst K (W 0) (W 1) (Φ u) = u ∘ₗ LinearMap.single K W 0 :=
    LinearMap.ext fun _ ↦ congrArg u (e.symm_apply_eq.mpr (by simp [e]))
  have h1 (u : Module.Dual K (∀ c : Fin 2, W c)) :
      dualRestrictSnd K (W 0) (W 1) (Φ u) = u ∘ₗ LinearMap.single K W 1 :=
    LinearMap.ext fun _ ↦ congrArg u (e.symm_apply_eq.mpr (by simp [e]))
  have hq₁ := Submodule.finrank_quotient_add_finrank U'
  have hq₂ := Submodule.finrank_quotient_add_finrank U
  have hdimU : Module.finrank K U = Module.finrank K U' :=
    LinearEquiv.finrank_eq (U.equivMapOfInjective Φ.toLinearMap Φ.injective)
  have hdimV : Module.finrank K (∀ c : Fin 2, W c) = Module.finrank K (W 0 × W 1) :=
    LinearEquiv.finrank_eq e
  rw [Subspace.dual_finrank_eq] at hq₁ hq₂
  have hquot : Module.finrank K (Module.Dual K (W 0 × W 1) ⧸ U') =
      Module.finrank K (Module.Dual K (∀ c : Fin 2, W c) ⧸ U) := by omega
  cases opt2
  · obtain ⟨hc, hl₀, hl₁⟩ := dual_subspace_split_option1 U'
    refine ⟨_, _, hc.trans hquot, fun w₀ hw₀ ↦ ?_, fun w₁ hw₁ ↦ ?_⟩
    · rcases hl₀ w₀ hw₀ with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (h0 u).symm, fun h ↦ Bool.noConfusion h⟩
    · rcases hl₁ w₁ hw₁ with ⟨_, ⟨u, hu, rfl⟩, hk, rfl⟩
      exact ⟨u, hu, (h1 u).symm, fun _ ↦ (h0 u).symm.trans hk⟩
  · obtain ⟨hc, hl₀, hl₁⟩ := dual_subspace_split_option2 U'
    refine ⟨_, _, hc.trans hquot, fun w₀ hw₀ ↦ ?_, fun w₁ hw₁ ↦ ?_⟩
    · rcases hl₀ w₀ hw₀ with ⟨_, ⟨u, hu, rfl⟩, hk, rfl⟩
      exact ⟨u, hu, (h0 u).symm, fun _ ↦ (h1 u).symm.trans hk⟩
    · rcases hl₁ w₁ hw₁ with ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, (h1 u).symm, fun h ↦ Bool.noConfusion h⟩

/-- **Theorem (``, `main.tex:210–227`)**: if `2 ≤ Fintype.card ι` and `T^α = 0`
unless `α i₀ = 1` or `∀ i, α i = 0`, then `sliceRank T⁰⁰⋯⁰ + sliceRank T¹¹⋯¹ ≤ sliceRank T`. -/
theorem sliceRank_add_le_of_multiBlockComp_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {V : ι → Fin 2 → Type*} [∀ i c, AddCommGroup (V i c)] [∀ i c, Module K (V i c)]
    [∀ i c, FiniteDimensional K (V i c)] (hι : 2 ≤ Fintype.card ι) (i₀ : ι)
    {T : ⨂[K] i, ∀ c : Fin 2, V i c}
    (hT : ∀ α : ι → Fin 2, ¬ (α i₀ = 1 ∨ ∀ i, α i = 0) → multiBlockComp (R := K) V α T = 0) :
    sliceRank K (fun i ↦ V i 0) (multiBlockComp (R := K) V (fun _ ↦ 0) T) +
      sliceRank K (fun i ↦ V i 1) (multiBlockComp (R := K) V (fun _ ↦ 1) T) ≤
      sliceRank K (fun i ↦ ∀ c : Fin 2, V i c) T := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀
  obtain ⟨U, hcodim, horth⟩ :=
    hasSliceRankAtMost_iff_exists_dual_subspaces_tprod.mp ((sliceRank_le_iff (T := T)).mp le_rfl)
  choose U₀ U₁ hsum_codim hlift₀ hlift₁ using
    fun i ↦ finTwo_dual_split_at (V i) (U i) (decide (i = i₀))
  have horth₀ (w₀ : ∀ i, Module.Dual K (V i 0)) (hw₀ : ∀ i, w₀ i ∈ U₀ i) :
      algebraicDualEval (multiBlockComp (R := K) V (fun _ ↦ 0) T) w₀ = 0 := by
    choose u huU hu0 hu1 using fun i ↦ hlift₀ i (w₀ i) (hw₀ i)
    have hTu := (algebraicDualEval_eq_sum_multiBlockComp T u).symm.trans (horth u huU)
    rw [Finset.sum_eq_single (fun _ ↦ 0)] at hTu
    · simpa only [hu0] using hTu
    · intro α _ hα; by_cases hαi₀ : α i₀ = 1
      · exact (algebraicDualEval (multiBlockComp (R := K) V α T)).map_coord_zero i₀
          (by rw [hαi₀]; exact hu1 i₀ (decide_eq_true rfl))
      · rw [hT α fun h ↦ h.elim hαi₀ (hα ∘ funext), map_zero, zero_apply]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  have horth₁ (w₁ : ∀ i, Module.Dual K (V i 1)) (hw₁ : ∀ i, w₁ i ∈ U₁ i) :
      algebraicDualEval (multiBlockComp (R := K) V (fun _ ↦ 1) T) w₁ = 0 := by
    choose u huU hu1 hu0 using fun i ↦ hlift₁ i (w₁ i) (hw₁ i)
    have hTu := (algebraicDualEval_eq_sum_multiBlockComp T u).symm.trans (horth u huU)
    rw [Finset.sum_eq_single (fun _ ↦ 1)] at hTu
    · simpa only [hu1] using hTu
    · intro α _ hα; by_cases hex0 : ∃ i, i ≠ i₀ ∧ α i = 0
      · rcases hex0 with ⟨i, hi, hαi⟩
        exact (algebraicDualEval (multiBlockComp (R := K) V α T)).map_coord_zero i
          (by rw [hαi]; exact hu0 i (decide_eq_false hi))
      · push Not at hex0
        have hα_other (i : ι) (hi : i ≠ i₀) : α i = 1 := Fin.eq_one_of_ne_zero (α i) (hex0 i hi)
        rw [hT α fun h ↦ ?_, map_zero, zero_apply]
        rcases h with h1 | hall
        · exact hα (funext fun i ↦ if hi : i = i₀ then hi ▸ h1 else hα_other i hi)
        · exact zero_ne_one ((hall i₁).symm.trans (hα_other i₁ hi₁))
    · intro habs; exact absurd (Finset.mem_univ _) habs
  refine (Nat.add_le_add
    (sliceRank_le_iff.mpr (hasSliceRankAtMost_iff_exists_dual_subspaces_tprod.mpr
      ⟨U₀, le_rfl, horth₀⟩))
    (sliceRank_le_iff.mpr (hasSliceRankAtMost_iff_exists_dual_subspaces_tprod.mpr
      ⟨U₁, le_rfl, horth₁⟩))).trans ?_
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ hsum_codim i]; exact hcodim

/-- `Fin d`-specialized version of Theorem `` (`main.tex:224–227`). -/
theorem sliceRank_add_le_of_multiBlockComp_eq_zero_fin {K : Type*} [Field K] {d : ℕ}
    {V : Fin d → Fin 2 → Type*} [∀ i c, AddCommGroup (V i c)] [∀ i c, Module K (V i c)]
    [∀ i c, FiniteDimensional K (V i c)] (hd : 2 ≤ d) {T : ⨂[K] i : Fin d, ∀ c : Fin 2, V i c}
    (hT : ∀ α : Fin d → Fin 2, ¬ (α ⟨d - 1, by omega⟩ = 1 ∨ ∀ i, α i = 0) →
      multiBlockComp (R := K) V α T = 0) :
    sliceRank K (fun i ↦ V i 0) (multiBlockComp (R := K) V (fun _ ↦ 0) T) +
      sliceRank K (fun i ↦ V i 1) (multiBlockComp (R := K) V (fun _ ↦ 1) T) ≤
      sliceRank K (fun i ↦ ∀ c : Fin 2, V i c) T :=
  sliceRank_add_le_of_multiBlockComp_eq_zero (by simpa using hd) ⟨d - 1, by omega⟩ hT

universe u₁ u₂ in
/-- Binary product version of Theorem `` (`main.tex:216–227`). -/
theorem sliceRank_fst_add_snd_le_of_prod {K ι : Type*} [Field K] [Fintype ι]
    {V₁ : ι → Type u₁} {V₂ : ι → Type u₂} [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    [∀ i, FiniteDimensional K (V₁ i)] [∀ i, AddCommGroup (V₂ i)] [∀ i, Module K (V₂ i)]
    [∀ i, FiniteDimensional K (V₂ i)] (hι : 2 ≤ Fintype.card ι) (i₀ : ι)
    {T : ⨂[K] i, (V₁ i × V₂ i)} (hT : ∀ α : ι → Fin 2, ¬ (α i₀ = 1 ∨ ∀ i, α i = 0) →
      PiTensorProduct.map (fun i ↦ if α i = 0 then
        LinearMap.inl K (V₁ i) (V₂ i) ∘ₗ LinearMap.fst K (V₁ i) (V₂ i)
      else LinearMap.inr K (V₁ i) (V₂ i) ∘ₗ LinearMap.snd K (V₁ i) (V₂ i)) T = 0) :
    sliceRank K V₁ (PiTensorProduct.map (fun i ↦ LinearMap.fst K (V₁ i) (V₂ i)) T) +
      sliceRank K V₂ (PiTensorProduct.map (fun i ↦ LinearMap.snd K (V₁ i) (V₂ i)) T) ≤
      sliceRank K (fun i ↦ V₁ i × V₂ i) T := by
  let U₁ (i : ι) : Type (max u₁ u₂) := ULift.{u₂} (V₁ i)
  let U₂ (i : ι) : Type (max u₁ u₂) := ULift.{u₁} (V₂ i)
  let eU₁ (i : ι) : V₁ i ≃ₗ[K] U₁ i := ULift.moduleEquiv.symm
  let eU₂ (i : ι) : V₂ i ≃ₗ[K] U₂ i := ULift.moduleEquiv.symm
  have : ∀ i, FiniteDimensional K (U₁ i) := fun i ↦ LinearEquiv.finiteDimensional (eU₁ i)
  have : ∀ i, FiniteDimensional K (U₂ i) := fun i ↦ LinearEquiv.finiteDimensional (eU₂ i)
  let sub (i : ι) : Fin 2 → Submodule K (U₁ i × U₂ i)
    | ⟨0, _⟩ => LinearMap.range (LinearMap.inl K (U₁ i) (U₂ i))
    | ⟨1, _⟩ => LinearMap.range (LinearMap.inr K (U₁ i) (U₂ i))
  let W (i : ι) (c : Fin 2) : Type (max u₁ u₂) := ↥(sub i c)
  let e₁ (i : ι) : V₁ i ≃ₗ[K] W i 0 := (eU₁ i).trans
    (LinearEquiv.ofInjective (LinearMap.inl K (U₁ i) (U₂ i)) fun _ _ h ↦ (Prod.mk.inj h).1)
  let e₂ (i : ι) : V₂ i ≃ₗ[K] W i 1 := (eU₂ i).trans
    (LinearEquiv.ofInjective (LinearMap.inr K (U₁ i) (U₂ i)) fun _ _ h ↦ (Prod.mk.inj h).2)
  let e (i : ι) : (V₁ i × V₂ i) ≃ₗ[K] ∀ c : Fin 2, W i c :=
    (LinearEquiv.prodCongr (e₁ i) (e₂ i)).trans (finTwoPiLinearEquivProd K (W i)).symm
  let S : ⨂[K] i, ∀ c : Fin 2, W i c := PiTensorProduct.congr e T
  have he (i : ι) (x : V₁ i) (y : V₂ i) : e i (x, y) 0 = e₁ i x ∧ e i (x, y) 1 = e₂ i y := by
    have h := (finTwoPiLinearEquivProd K (W i)).apply_symm_apply (e₁ i x, e₂ i y)
    rw [finTwoPiLinearEquivProd_apply] at h
    exact Prod.mk.inj h
  have hbound := sliceRank_add_le_of_multiBlockComp_eq_zero hι i₀ (T := S) fun α hα ↦ by
    let p (i : ι) : (V₁ i × V₂ i) →ₗ[K] V₁ i × V₂ i :=
      if α i = 0 then LinearMap.inl K (V₁ i) (V₂ i) ∘ₗ LinearMap.fst K (V₁ i) (V₂ i)
      else LinearMap.inr K (V₁ i) (V₂ i) ∘ₗ LinearMap.snd K (V₁ i) (V₂ i)
    have hfp : (fun i ↦ LinearMap.proj (α i) ∘ₗ (e i).toLinearMap) =
        fun i ↦ (LinearMap.proj (α i) ∘ₗ (e i).toLinearMap) ∘ₗ p i := funext fun i ↦
      LinearMap.ext fun ⟨x, y⟩ ↦ by
        rcases Fin.eq_zero_or_eq_succ (α i) with h0 | ⟨b, hb⟩
        · dsimp only [p]; rw [h0]; exact (he i x y).1.trans (he i x 0).1.symm
        · fin_cases b; dsimp only [p]; rw [hb]; exact (he i x y).2.trans (he i 0 y).2.symm
    dsimp only [S]
    rw [multiBlockComp_def, congr_eq_map, map_map_eq, hfp, ← map_map_eq, hT α hα, map_zero]
  have h0 : multiBlockComp (R := K) W (fun _ ↦ 0) S = PiTensorProduct.congr e₁
      (PiTensorProduct.map (fun i ↦ LinearMap.fst K (V₁ i) (V₂ i)) T) := by
    dsimp only [S]; rw [multiBlockComp_def, congr_eq_map, congr_eq_map, map_map_eq, map_map_eq]
    exact congrArg (PiTensorProduct.map · T)
      (funext fun i ↦ LinearMap.ext fun ⟨x, y⟩ ↦ (he i x y).1)
  have h1 : multiBlockComp (R := K) W (fun _ ↦ 1) S = PiTensorProduct.congr e₂
      (PiTensorProduct.map (fun i ↦ LinearMap.snd K (V₁ i) (V₂ i)) T) := by
    dsimp only [S]; rw [multiBlockComp_def, congr_eq_map, congr_eq_map, map_map_eq, map_map_eq]
    exact congrArg (PiTensorProduct.map · T)
      (funext fun i ↦ LinearMap.ext fun ⟨x, y⟩ ↦ (he i x y).2)
  rwa [sliceRank_congr e T, h0, h1, sliceRank_congr e₁, sliceRank_congr e₂] at hbound

/-- Internal direct-sum (`IsCompl`) version of Theorem `` (`main.tex:216–227`). -/
theorem sliceRank_compl_projections_le {K ι : Type*} [Field K] [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    {W₁ W₂ : ∀ i, Submodule K (E i)} (hcompl : ∀ i, IsCompl (W₁ i) (W₂ i))
    (hι : 2 ≤ Fintype.card ι) (i₀ : ι) {T : ⨂[K] i, E i}
    (hT : ∀ α : ι → Fin 2, ¬ (α i₀ = 1 ∨ ∀ i, α i = 0) →
      PiTensorProduct.map (fun i ↦ if α i = 0 then (W₁ i).projection (W₂ i) (hcompl i)
        else (W₂ i).projection (W₁ i) (hcompl i).symm) T = 0) :
    sliceRank K (fun i ↦ ↥(W₁ i))
        (PiTensorProduct.map (fun i ↦ (W₁ i).projectionOnto (W₂ i) (hcompl i)) T) +
      sliceRank K (fun i ↦ ↥(W₂ i))
        (PiTensorProduct.map (fun i ↦ (W₂ i).projectionOnto (W₁ i) (hcompl i).symm) T) ≤
      sliceRank K E T := by
  let e (i : ι) : E i ≃ₗ[K] ↥(W₁ i) × ↥(W₂ i) :=
    (Submodule.prodEquivOfIsCompl (W₁ i) (W₂ i) (hcompl i)).symm
  have hx_decomp (i : ι) (x : E i) : x = ((e i x).1 : E i) + ((e i x).2 : E i) :=
    ((Submodule.prodEquivOfIsCompl (W₁ i) (W₂ i) (hcompl i)).apply_symm_apply x).symm
  have hsnd_eq (i : ι) : LinearMap.snd K ↥(W₁ i) ↥(W₂ i) ∘ₗ (e i).toLinearMap =
      (W₂ i).projectionOnto (W₁ i) (hcompl i).symm := LinearMap.ext fun x ↦ by
    conv_rhs => rw [hx_decomp i x, map_add, Submodule.projectionOnto_apply_right,
      Submodule.projectionOnto_apply_left, zero_add]
    rfl
  have hbound := sliceRank_fst_add_snd_le_of_prod hι i₀ (T := PiTensorProduct.congr e T)
    fun α hα ↦ by
      have hp : (fun i ↦ (if α i = 0 then
            LinearMap.inl K ↥(W₁ i) ↥(W₂ i) ∘ₗ LinearMap.fst K ↥(W₁ i) ↥(W₂ i)
          else LinearMap.inr K ↥(W₁ i) ↥(W₂ i) ∘ₗ LinearMap.snd K ↥(W₁ i) ↥(W₂ i)) ∘ₗ
            (e i).toLinearMap) =
          fun i ↦ (e i).toLinearMap ∘ₗ if α i = 0 then (W₁ i).projection (W₂ i) (hcompl i)
            else (W₂ i).projection (W₁ i) (hcompl i).symm := funext fun i ↦
        LinearMap.ext fun x ↦ by
          by_cases h0 : α i = 0
          · simp only [h0, ↓reduceIte, LinearMap.comp_apply, LinearMap.inl_apply,
              LinearMap.fst_apply, LinearEquiv.coe_coe]
            conv_rhs => rw [hx_decomp i x, map_add, Submodule.projection_apply_left,
              Submodule.projection_apply_right, add_zero]
            exact (Submodule.prodEquivOfIsCompl_symm_apply_left _ _ _ (e i x).1).symm
          · simp only [h0, ↓reduceIte, LinearMap.comp_apply, LinearMap.inr_apply,
              LinearMap.snd_apply, LinearEquiv.coe_coe]
            conv_rhs => rw [hx_decomp i x, map_add, Submodule.projection_apply_right,
              Submodule.projection_apply_left, zero_add]
            exact (Submodule.prodEquivOfIsCompl_symm_apply_right _ _ _ (e i x).2).symm
      rw [congr_eq_map, map_map_eq, hp, ← map_map_eq, hT α hα, map_zero]
  have hfst : PiTensorProduct.map (fun i ↦ LinearMap.fst K ↥(W₁ i) ↥(W₂ i))
      (PiTensorProduct.congr e T) =
      PiTensorProduct.map (fun i ↦ (W₁ i).projectionOnto (W₂ i) (hcompl i)) T := by
    rw [congr_eq_map, map_map_eq]; rfl
  have hsnd : PiTensorProduct.map (fun i ↦ LinearMap.snd K ↥(W₁ i) ↥(W₂ i))
      (PiTensorProduct.congr e T) =
      PiTensorProduct.map (fun i ↦ (W₂ i).projectionOnto (W₁ i) (hcompl i).symm) T := by
    rw [congr_eq_map, map_map_eq, funext hsnd_eq]
  rwa [sliceRank_congr e T, hfst, hsnd] at hbound
end GeneralBlockBound

/-! ### 4. Theorem `` & $m$-fold Direct Sum (`main.tex:130–133, 186–208`) -/
section MainDirectSumTheorem
/-- **Theorem (``, module-theoretic form, `main.tex:186–208`)**: for
`2 ≤ Fintype.card ι` and finite-dimensional `V₁ i` and `V₂ i`,
`sliceRank (T₁ ⊕ T₂) = sliceRank T₁ + sliceRank T₂`. -/
theorem sliceRank_tensorDirectSum {K ι : Type*} [Field K] [Fintype ι] {V₁ : ι → Type*}
    {V₂ : ι → Type*} [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    [∀ i, FiniteDimensional K (V₁ i)] [∀ i, AddCommGroup (V₂ i)] [∀ i, Module K (V₂ i)]
    [∀ i, FiniteDimensional K (V₂ i)] (hι : 2 ≤ Fintype.card ι)
    (T₁ : ⨂[K] i, V₁ i) (T₂ : ⨂[K] i, V₂ i) :
    sliceRank K (fun i ↦ V₁ i × V₂ i) (tensorDirectSum T₁ T₂) =
      sliceRank K V₁ T₁ + sliceRank K V₂ T₂ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine le_antisymm (sliceRank_tensorDirectSum_le T₁ T₂) ?_
  have hle := sliceRank_fst_add_snd_le_of_prod hι i₀ (T := tensorDirectSum T₁ T₂) fun α hα ↦ by
    obtain ⟨hαi₀, i₁, hαi₁⟩ := eq_zero_and_exists_eq_one_of_not hα
    rw [tensorDirectSum_def, map_add, map_map_eq, map_map_eq,
      map_eq_zero_of_coord_zero i₁ (LinearMap.ext fun _ ↦ by simp [hαi₁]) T₁,
      map_eq_zero_of_coord_zero i₀ (LinearMap.ext fun _ ↦ by simp [hαi₀]) T₂, add_zero]
  have hfst : PiTensorProduct.map (fun i ↦ LinearMap.fst K (V₁ i) (V₂ i))
      (tensorDirectSum T₁ T₂) = T₁ := by
    rw [tensorDirectSum_def, map_add, map_map_eq, map_map_eq,
      show (fun i ↦ LinearMap.fst K (V₁ i) (V₂ i) ∘ₗ LinearMap.inl K (V₁ i) (V₂ i)) =
        fun _ ↦ LinearMap.id from rfl, PiTensorProduct.map_id, LinearMap.id_apply,
      map_eq_zero_of_coord_zero i₀ rfl T₂, add_zero]
  have hsnd : PiTensorProduct.map (fun i ↦ LinearMap.snd K (V₁ i) (V₂ i))
      (tensorDirectSum T₁ T₂) = T₂ := by
    rw [tensorDirectSum_def, map_add, map_map_eq, map_map_eq,
      map_eq_zero_of_coord_zero i₀ rfl T₁, zero_add,
      show (fun i ↦ LinearMap.snd K (V₁ i) (V₂ i) ∘ₗ LinearMap.inr K (V₁ i) (V₂ i)) =
        fun _ ↦ LinearMap.id from rfl, PiTensorProduct.map_id, LinearMap.id_apply]
  rwa [hfst, hsnd] at hle

/-- Internal direct-sum (`IsCompl`) version of Theorem `` (`main.tex:187`). -/
theorem sliceRank_internalDirectSum {K ι : Type*} [Field K] [Fintype ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)] [∀ i, FiniteDimensional K (E i)]
    {W₁ W₂ : ∀ i, Submodule K (E i)} (hcompl : ∀ i, IsCompl (W₁ i) (W₂ i))
    (hι : 2 ≤ Fintype.card ι) (T₁ : ⨂[K] i, ↥(W₁ i)) (T₂ : ⨂[K] i, ↥(W₂ i)) :
    sliceRank K E (PiTensorProduct.map (fun i ↦ (W₁ i).subtype) T₁ +
        PiTensorProduct.map (fun i ↦ (W₂ i).subtype) T₂) =
      sliceRank K (fun i ↦ ↥(W₁ i)) T₁ + sliceRank K (fun i ↦ ↥(W₂ i)) T₂ := by
  have heq : PiTensorProduct.congr (fun i ↦ Submodule.prodEquivOfIsCompl (W₁ i) (W₂ i) (hcompl i))
      (tensorDirectSum T₁ T₂) = PiTensorProduct.map (fun i ↦ (W₁ i).subtype) T₁ +
        PiTensorProduct.map (fun i ↦ (W₂ i).subtype) T₂ := by
    rw [tensorDirectSum_def, map_add, congr_eq_map, congr_eq_map, map_map_eq, map_map_eq]
    exact congrArg₂ (· + ·)
      (congrArg (PiTensorProduct.map · T₁)
        (funext fun i ↦ LinearMap.ext fun x ↦ add_zero (x : E i)))
      (congrArg (PiTensorProduct.map · T₂)
        (funext fun i ↦ LinearMap.ext fun x ↦ zero_add (x : E i)))
  rw [← heq, sliceRank_congr, sliceRank_tensorDirectSum hι]

/-- **Theorem (``, coordinate form, `main.tex:130–131`)**: for `2 ≤ Fintype.card ι` and
finite sets `X₁ i` and `X₂ i`, `coordSliceRank (T₁ ⊕ T₂) = coordSliceRank T₁ + coordSliceRank T₂`.
-/
theorem coordSliceRank_coordDirectSum {K ι : Type*} [Field K] [Fintype ι] {X₁ : ι → Type*}
    {X₂ : ι → Type*} [∀ i, Finite (X₁ i)] [∀ i, Finite (X₂ i)] (hι : 2 ≤ Fintype.card ι)
    (T₁ : (∀ i, X₁ i) → K) (T₂ : (∀ i, X₂ i) → K) :
    coordSliceRank K (fun i ↦ X₁ i ⊕ X₂ i) (coordDirectSum T₁ T₂) =
      coordSliceRank K X₁ T₁ + coordSliceRank K X₂ T₂ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : ∀ i, Fintype (X₁ i) := fun i ↦ Fintype.ofFinite (X₁ i)
  have : ∀ i, Fintype (X₂ i) := fun i ↦ Fintype.ofFinite (X₂ i)
  rw [coordSliceRank_coordDirectSum_eq_sliceRank_tensorDirectSum T₁ T₂,
    sliceRank_tensorDirectSum hι, sliceRank_piFunEquiv_symm, sliceRank_piFunEquiv_symm]

private lemma coordSliceRank_comp_equiv {R ι : Type*} [CommSemiring R] {X Y : ι → Type*}
    (e : ∀ i, X i ≃ Y i) (T : (∀ i, Y i) → R) :
    coordSliceRank R X (fun x ↦ T (fun i ↦ e i (x i))) = coordSliceRank R Y T := by
  have hiff (r : ℕ) : HasCoordSliceRankAtMost R X r (fun x ↦ T (fun i ↦ e i (x i))) ↔
      HasCoordSliceRankAtMost R Y r T := by
    rw [hasCoordSliceRankAtMost_iff, hasCoordSliceRankAtMost_iff]
    exact ⟨fun ⟨idx, u, v, h⟩ ↦ ⟨idx, fun a y ↦ u a ((e (idx a)).symm y),
      fun a z ↦ v a (fun j ↦ (e j.1).symm (z j)), funext fun y ↦ by
        simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
          congrFun h (fun i ↦ (e i).symm (y i))⟩,
      fun ⟨idx, u, v, h⟩ ↦ ⟨idx, fun a x ↦ u a (e (idx a) x),
        fun a z ↦ v a (fun j ↦ e j.1 (z j)), by rw [h]⟩⟩
  simp only [coordSliceRank_def, hiff]
private lemma sigma_eta_eq {α : Type*} {β : α → Type*} :
    ∀ (p : Sigma β) {a : α} (h : p.1 = a), p = ⟨a, h ▸ p.2⟩ | ⟨_, _⟩, _, rfl => rfl
private def finSuccSigmaEquiv {m : ℕ} (Z : Fin (m + 1) → Type*) :
    (Z 0 ⊕ Σ q : Fin m, Z q.succ) ≃ Σ q : Fin (m + 1), Z q where
  toFun | Sum.inl z0 => ⟨0, z0⟩ | Sum.inr ⟨q, zq⟩ => ⟨q.succ, zq⟩
  invFun p := Fin.cases (motive := fun q ↦ Z q → Z 0 ⊕ Σ q' : Fin m, Z q'.succ)
    Sum.inl (fun q' zq ↦ Sum.inr ⟨q', zq⟩) p.1 p.2
  left_inv | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
  right_inv := fun ⟨q, _⟩ ↦ by rcases Fin.eq_zero_or_eq_succ q with rfl | ⟨_, rfl⟩ <;> rfl
private lemma coordSliceRank_coordIndexedDirectSum_fin {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) : ∀ (m : ℕ) {X : Fin m → ι → Type*} [∀ q i, Finite (X q i)]
      (T : ∀ q : Fin m, (∀ i, X q i) → K),
      coordSliceRank K (fun i ↦ Σ q : Fin m, X q i) (coordIndexedDirectSum T) =
        ∑ q : Fin m, coordSliceRank K (X q) (T q)
  | 0, _, _, T => by
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    simp [show coordIndexedDirectSum T = 0 from funext fun x ↦ Fin.elim0 (x i₀).1]
  | m + 1, X, _, T => by
    classical
    have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e (i : ι) := finSuccSigmaEquiv (fun q ↦ X q i)
    have hpull : (fun x ↦ coordIndexedDirectSum T (fun i ↦ e i (x i))) =
        coordDirectSum (T 0) (coordIndexedDirectSum (fun q : Fin m ↦ T q.succ)) := by
      ext x; by_cases h₁ : ∃ x₁ : ∀ i, X 0 i, x = fun i ↦ Sum.inl (x₁ i)
      · rcases h₁ with ⟨x₁, rfl⟩
        rw [coordDirectSum_inl]
        exact coordIndexedDirectSum_same T 0 x₁
      · by_cases h₂ : ∃ x₂ : ∀ i, Σ q : Fin m, X q.succ i, x = fun i ↦ Sum.inr (x₂ i)
        · rcases h₂ with ⟨x₂, rfl⟩; rw [coordDirectSum_inr]
          by_cases hsame : ∀ i₁ i₂ : ι, (x₂ i₁).1 = (x₂ i₂).1
          · rw [show x₂ = fun i ↦ ⟨(x₂ i₀).1, (hsame i i₀) ▸ (x₂ i).2⟩ from
              funext fun i ↦ sigma_eta_eq (x₂ i) (hsame i i₀)]
            have he2 : (fun i ↦ e i (Sum.inr ⟨(x₂ i₀).1, (hsame i i₀) ▸ (x₂ i).2⟩)) =
                fun i ↦ ⟨(x₂ i₀).1.succ, (hsame i i₀) ▸ (x₂ i).2⟩ := rfl
            rw [he2, coordIndexedDirectSum_same, coordIndexedDirectSum_same]
          · push Not at hsame; rcases hsame with ⟨i₁, i₂, hne⟩
            rw [coordIndexedDirectSum_of_mixed _ hne]
            exact coordIndexedDirectSum_of_mixed T (i₁ := i₁) (i₂ := i₂)
              (by simp [e, finSuccSigmaEquiv, Fin.succ_inj, hne])
        · have ⟨i₂, hi₂⟩ : ∃ i₂, ∀ a, x i₂ ≠ Sum.inl a := by
            by_contra hc; push Not at hc; choose x₁ hx₁ using hc; exact h₁ ⟨x₁, funext hx₁⟩
          have ⟨i₁, hi₁⟩ : ∃ i₁, ∀ b, x i₁ ≠ Sum.inr b := by
            by_contra hc; push Not at hc; choose x₂ hx₂ using hc; exact h₂ ⟨x₂, funext hx₂⟩
          rcases hx₁ : x i₁ with a | b <;> [skip; exact absurd hx₁ (hi₁ b)]
          rcases hx₂ : x i₂ with a' | b' <;> [exact absurd hx₂ (hi₂ a'); skip]
          rw [coordDirectSum_eq_zero_of_mixed _ _ hx₁ hx₂]
          exact coordIndexedDirectSum_of_mixed T (i₁ := i₁) (i₂ := i₂)
            (by rw [hx₁, hx₂]; simp [e, finSuccSigmaEquiv, (Fin.succ_ne_zero _).symm])
    rw [← coordSliceRank_comp_equiv e, hpull, coordSliceRank_coordDirectSum hι,
      coordSliceRank_coordIndexedDirectSum_fin hι m, Fin.sum_univ_succ]

/-- **Indexed $m$-fold direct-sum slice-rank additivity** (`main.tex:133`). -/
theorem coordSliceRank_coordIndexedDirectSum {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]
    {X : κ → ι → Type*} [∀ q i, Finite (X q i)] (hι : 2 ≤ Fintype.card ι)
    (T : ∀ q : κ, (∀ i, X q i) → K) :
    coordSliceRank K (fun i ↦ Σ q : κ, X q i) (coordIndexedDirectSum T) =
      ∑ q : κ, coordSliceRank K (X q) (T q) := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let eκ : Fin (Fintype.card κ) ≃ κ := (Fintype.equivFin κ).symm
  let eSigma (i : ι) : (Σ a : Fin (Fintype.card κ), X (eκ a) i) ≃ Σ q : κ, X q i :=
    Equiv.sigmaCongrLeft (β := fun q ↦ X q i) eκ
  have hpull : (fun x ↦ coordIndexedDirectSum T (fun i ↦ eSigma i (x i))) =
      coordIndexedDirectSum (fun a ↦ T (eκ a)) := by
    ext x; by_cases hsame : ∀ i₁ i₂ : ι, (x i₁).1 = (x i₂).1
    · rw [show x = fun i ↦ ⟨(x i₀).1, (hsame i i₀) ▸ (x i).2⟩ from
        funext fun i ↦ sigma_eta_eq (x i) (hsame i i₀)]
      have heS : (fun i ↦ eSigma i ⟨(x i₀).1, (hsame i i₀) ▸ (x i).2⟩) =
          fun i ↦ ⟨eκ (x i₀).1, (hsame i i₀) ▸ (x i).2⟩ := funext fun i ↦ rfl
      rw [heS, coordIndexedDirectSum_same, coordIndexedDirectSum_same]
    · push Not at hsame; rcases hsame with ⟨i₁, i₂, hne⟩
      rw [coordIndexedDirectSum_of_mixed _ hne]
      exact coordIndexedDirectSum_of_mixed T (i₁ := i₁) (i₂ := i₂)
        (fun h ↦ hne (eκ.injective (by simpa [eSigma] using h)))
  rw [← coordSliceRank_comp_equiv eSigma, hpull,
    coordSliceRank_coordIndexedDirectSum_fin hι (Fintype.card κ)]
  exact Fintype.sum_equiv eκ _ _ fun _ ↦ rfl
end MainDirectSumTheorem

/-! ### 5. Corollary `` — Block Upper-Triangular Tensors (`main.tex:231–242`) -/
section BlockUpperTriangular
private lemma map_eq_sum_multiBlockComp {R ι κ : Type*} [CommSemiring R] [Fintype ι]
    [DecidableEq ι] [Fintype κ] [DecidableEq κ] {V : ι → κ → Type*}
    [∀ i c, AddCommMonoid (V i c)] [∀ i c, Module R (V i c)] {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, (∀ c : κ, V i c) →ₗ[R] N i) (T : ⨂[R] i, ∀ c : κ, V i c) :
    PiTensorProduct.map f T = ∑ α : ι → κ,
      PiTensorProduct.map (fun i ↦ f i ∘ₗ LinearMap.single R (V i) (α i))
        (multiBlockComp (R := R) V α T) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    simp only [map_smul, ← Finset.smul_sum]; refine congrArg (r • ·) ?_
    have hv : (fun i ↦ f i (v i)) =
        fun i ↦ ∑ c ∈ (Finset.univ : Finset κ), f i (LinearMap.single R (V i) c (v i c)) := by
      ext i; conv_lhs => rw [show v i = ∑ c ∈ (Finset.univ : Finset κ),
        LinearMap.single R (V i) c (v i c) by ext c'; simp [Finset.sum_apply]]
      rw [map_sum]
    have hms := (PiTensorProduct.tprod R (s := N)).map_sum_finset
      (fun i (c : κ) ↦ f i (LinearMap.single R (V i) c (v i c))) (fun _ ↦ Finset.univ)
    rw [← hv] at hms; rw [show PiTensorProduct.tprod R v = ⨂ₜ[R] i, v i from rfl,
      PiTensorProduct.map_tprod]; change PiTensorProduct.tprod R (fun i ↦ f i (v i)) = _
    rw [hms, show (Fintype.piFinset fun _ : ι ↦ (Finset.univ : Finset κ)) = Finset.univ by
      ext α; simp]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [multiBlockComp_tprod, PiTensorProduct.map_tprod]; rfl
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
private def splitProdLinearEquiv (R : Type*) [Semiring R] {k : ℕ} (W : Fin (k + 1) → Type*)
    [∀ c, AddCommMonoid (W c)] [∀ c, Module R (W c)] :
    (∀ c : Fin (k + 1), W c) ≃ₗ[R] (∀ c : Fin k, W c.castSucc) × W (Fin.last k) where
  toFun f := (fun c ↦ f c.castSucc, f (Fin.last k))
  invFun p := Fin.lastCases p.2 p.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := funext fun c ↦ Fin.lastCases Fin.lastCases_last Fin.lastCases_castSucc c
  right_inv _ := Prod.ext (funext Fin.lastCases_castSucc) Fin.lastCases_last

/-- **Corollary (``, `main.tex:231–242`)**: for `2 ≤ d` and any block
upper-triangular tensor `T`, `∑ c, sliceRank T^{cc⋯c} ≤ sliceRank T`. -/
theorem sliceRank_sum_le_of_isBlockUpperTriangular {K : Type*} [Field K] {d k : ℕ}
    {V : Fin d → Fin k → Type*} [∀ i c, AddCommGroup (V i c)] [∀ i c, Module K (V i c)]
    [∀ i c, FiniteDimensional K (V i c)] (hd : 2 ≤ d)
    {T : ⨂[K] i : Fin d, ∀ c : Fin k, V i c} (hT : IsBlockUpperTriangular V T) :
    ∑ c : Fin k, sliceRank K (fun i ↦ V i c) (multiBlockComp (R := K) V (fun _ ↦ c) T) ≤
      sliceRank K (fun i ↦ ∀ c : Fin k, V i c) T := by
  induction k with
  | zero => simp
  | succ k ih =>
    let V₁ (i : Fin d) := ∀ c : Fin k, V i c.castSucc; let V₂ (i : Fin d) := V i (Fin.last k)
    let splitE (i : Fin d) := splitProdLinearEquiv K (V i)
    let S : ⨂[K] i : Fin d, (V₁ i × V₂ i) := PiTensorProduct.congr splitE T
    let i_last : Fin d := ⟨d - 1, by omega⟩
    have hstep := sliceRank_fst_add_snd_le_of_prod (by simpa using hd) i_last (T := S) fun β hβ ↦ by
      obtain ⟨hβ_last, i₁, hβi₁⟩ := eq_zero_and_exists_eq_one_of_not hβ
      dsimp only [S]; rw [congr_eq_map, map_map_eq, map_eq_sum_multiBlockComp]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases hmono : Monotone α
      · rcases Fin.eq_castSucc_or_eq_last (α i₁) with ⟨c₀, hc₀⟩ | hlast
        · exact map_eq_zero_of_coord_zero i₁ (LinearMap.ext fun _ ↦ by
            simp [splitE, splitProdLinearEquiv, hβi₁, hc₀,
              show c₀.castSucc ≠ Fin.last k from Fin.castSucc_ne_last c₀]) _
        · have hα_last : α i_last = Fin.last k := le_antisymm (Fin.le_last _)
            (hlast ▸ hmono (Fin.le_def.mpr (by dsimp [i_last]; have := i₁.2; omega)))
          exact map_eq_zero_of_coord_zero i_last (LinearMap.ext fun _ ↦ Prod.ext
            (funext fun _ ↦ by simp [splitE, splitProdLinearEquiv, hβ_last, hα_last])
            (by simp [hβ_last])) _
      · rw [isBlockUpperTriangular_iff.mp hT α hmono, map_zero]
    have hS1 : PiTensorProduct.map (fun i ↦ LinearMap.snd K (V₁ i) (V₂ i)) S =
        multiBlockComp (R := K) V (fun _ ↦ Fin.last k) T := by
      dsimp only [S]; rw [congr_eq_map, map_map_eq, multiBlockComp_def]; rfl
    let S₀ : ⨂[K] i : Fin d, V₁ i := PiTensorProduct.map (fun i ↦ LinearMap.fst K (V₁ i) (V₂ i)) S
    have hS₀_comp (γ : Fin d → Fin k) :
        multiBlockComp (R := K) (fun i c ↦ V i c.castSucc) γ S₀ =
          multiBlockComp (R := K) V (fun i ↦ (γ i).castSucc) T := by
      dsimp only [S₀, S]
      rw [congr_eq_map, map_map_eq, multiBlockComp_def, map_map_eq, multiBlockComp_def]; rfl
    have hih := ih (T := S₀) (isBlockUpperTriangular_iff.mpr fun γ hγ ↦ by
      rw [hS₀_comp γ]
      exact isBlockUpperTriangular_iff.mp hT (fun i ↦ (γ i).castSucc) fun hm ↦
        hγ fun _ _ hab ↦ Fin.castSucc_le_castSucc_iff.mp (hm hab))
    simp_rw [hS₀_comp] at hih; rw [Fin.sum_univ_castSucc]
    exact (Nat.add_le_add_right hih _).trans (by rwa [← hS1, ← sliceRank_congr splitE T])
end BlockUpperTriangular

/-! ### 6. Tao's Diagonal Tensor Lemma & Kronecker Multiplicativity (`main.tex:111–122, 859`) -/
section DiagonalTensors
/-- Diagonal-entry formulation of Tao's diagonal tensor lemma (`main.tex:111–112, 133`) for general
order `2 ≤ Fintype.card ι`, deduced from `coordSliceRank_coordIndexedDirectSum`. -/
theorem coordSliceRank_of_isDiagonalTensor_eq_card_diag {K ι X : Type*} [Field K] [DecidableEq K]
    [Fintype ι] [Fintype X] {T : (ι → X) → K} (hι : 2 ≤ Fintype.card ι)
    (hdiag : IsDiagonalTensor T) :
    coordSliceRank K (fun _ : ι ↦ X) T =
      (Finset.univ.filter fun a : X ↦ T (fun _ ↦ a) ≠ 0).card := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : X ≃ Σ _ : X, Unit := ⟨fun a ↦ ⟨a, ()⟩, Sigma.fst, fun _ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  let T_blk : ∀ _ : X, (ι → Unit) → K := fun a _ ↦ T (fun _ ↦ a)
  have hpull : T = fun x ↦ coordIndexedDirectSum T_blk (fun i ↦ e (x i)) := by
    ext x; by_cases hall : ∀ i j : ι, x i = x j
    · conv_lhs => rw [show x = fun _ ↦ x i₀ from funext fun i ↦ hall i i₀]
      rw [show (fun i ↦ e (x i)) = fun _ ↦ ⟨x i₀, ()⟩ from funext fun i ↦ by simp [e, hall i i₀],
        coordIndexedDirectSum_same]
    · rw [isDiagonalTensor_def] at hdiag; rw [hdiag x hall]
      push Not at hall; rcases hall with ⟨i₁, i₂, hne⟩
      exact (coordIndexedDirectSum_of_mixed T_blk (i₁ := i₁) (i₂ := i₂) (by simp [e, hne])).symm
  have hunit (a : X) : coordSliceRank K (fun _ : ι ↦ Unit) (T_blk a) =
      if T (fun _ ↦ a) ≠ 0 then 1 else 0 := by
    by_cases ha : T (fun _ ↦ a) = 0
    · simp only [Ne, ha, not_true_eq_false, ↓reduceIte,
        show T_blk a = 0 from funext fun _ ↦ ha, coordSliceRank_zero]
    · simp only [Ne, ha, not_false_eq_true, ↓reduceIte]
      exact le_antisymm
        (by simpa using coordSliceRank_le_card (R := K) (X := fun _ : ι ↦ Unit) i₀ (T_blk a))
        (Nat.pos_of_ne_zero <| coordSliceRank_eq_zero_iff.not.mpr fun h0 ↦
          ha (congrFun h0 (fun _ ↦ ())))
  conv_lhs => rw [hpull, coordSliceRank_comp_equiv (fun _ ↦ e),
    coordSliceRank_coordIndexedDirectSum hι]
  simp_rw [hunit]; exact (Finset.card_filter (fun a : X ↦ T (fun _ ↦ a) ≠ 0) Finset.univ).symm

/-- **Tao's Diagonal Tensor Lemma (``, `main.tex:111–112, 133`)**: if `T : X^ι → K`
vanishes off the main diagonal and `2 ≤ Fintype.card ι`, then `coordSliceRank T` equals the number
of nonzero entries of `T`. -/
theorem coordSliceRank_of_isDiagonalTensor {K ι X : Type*} [Field K] [DecidableEq K] [Fintype ι]
    [DecidableEq ι] [Fintype X] {T : (ι → X) → K} (hι : 2 ≤ Fintype.card ι)
    (hdiag : IsDiagonalTensor T) :
    coordSliceRank K (fun _ : ι ↦ X) T = (Finset.univ.filter fun x : ι → X ↦ T x ≠ 0).card := by
  have ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [coordSliceRank_of_isDiagonalTensor_eq_card_diag hι hdiag]
  refine Finset.card_bij (fun (a : X) _ ↦ fun _ : ι ↦ a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ congrFun h i₀) fun x hx ↦ ?_
  have hTx : T x ≠ 0 := (Finset.mem_filter.mp hx).2
  have hx_const : (fun _ : ι ↦ x i₀) = x := funext fun i ↦ isDiagonalTensor_iff.mp hdiag x hTx i₀ i
  exact ⟨x i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_const.symm ▸ hTx⟩, hx_const⟩

/-- Linear-algebra step in Tao's $d = 3$ proof (`main.tex:116`): for any `a : Fin r → X → K`, there
exists `h : X → K` orthogonal to every `a i` with at most `r` zeros on `X`. -/
theorem exists_orthogonal_card_eq_zero_le {K X : Type*} [Field K] [DecidableEq K] [Fintype X]
    {r : ℕ} (a : Fin r → X → K) :
    ∃ h : X → K, (∀ i : Fin r, ∑ x : X, h x * a i x = 0) ∧
      (Finset.univ.filter fun x : X ↦ h x = 0).card ≤ r := by
  classical
  let n := Fintype.card X; let e : X ≃ Fin n := Fintype.equivFin X
  let Φ : (Fin n → K) →ₗ[K] (Fin r → K) :=
    ⟨⟨fun g i ↦ ∑ j : Fin n, g j * a i (e.symm j),
      fun _ _ ↦ by ext i; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by ext i; simp [mul_assoc, Finset.mul_sum]⟩
  let U := LinearMap.ker Φ; have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [Module.finrank_pi, Fintype.card_fin] at hrn
  have hran : Module.finrank K (LinearMap.range Φ) ≤ r := (Submodule.finrank_le _).trans (by simp)
  obtain ⟨P, hP_card, ⟨g, hgU, hg1⟩, _⟩ := pivotRestrict_surjective_and_basis U
  let h : X → K := fun x ↦ g (e x); refine ⟨h, fun i ↦ ?_, ?_⟩
  · rw [← e.symm.sum_comp (fun x ↦ h x * a i x)]
    have hg0 : Φ g i = 0 := congrFun (LinearMap.mem_ker.mp hgU) i
    simpa [h, Φ] using hg0
  · have hzeros_le : (Finset.univ.filter fun j : Fin n ↦ g j = 0).card ≤ (Finset.univ \ P).card :=
      Finset.card_le_card fun j hj ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, fun hjP ↦
        (one_ne_zero : (1 : K) ≠ 0) ((hg1 j hjP).symm.trans (Finset.mem_filter.mp hj).2)⟩
    have hsdiff : (Finset.univ \ P).card + P.card = n := by
      simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ P)
    have hcard_eq : (Finset.univ.filter fun x : X ↦ h x = 0).card =
        (Finset.univ.filter fun j : Fin n ↦ g j = 0).card :=
      Finset.card_bij (fun x _ ↦ e x)
        (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ hxy ↦ e.injective hxy) fun j hj ↦ ⟨e.symm j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [h] using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩
    change (Finset.univ.filter fun x : X ↦ h x = 0).card ≤ r
    change Module.finrank K (LinearMap.range Φ) + Module.finrank K U = n at hrn; omega

/-- **Tao's explicit $d = 3$ contraction proof of Lemma `` (`main.tex:114–122`)**.
-/
theorem coordSliceRank_threeTensor_of_diagonal_tao {K X : Type*} [Field K] [DecidableEq K]
    [Fintype X] {T : X → X → X → K}
    (hdiag : IsDiagonalTensor (fun p : Fin 3 → X ↦ T (p 0) (p 1) (p 2))) :
    coordSliceRank K (threeSlotFamily X X X) (threeTensorEquiv K X X X T) =
      (Finset.univ.filter fun x : X ↦ T x x x ≠ 0).card := by
  classical
  have : ∀ i, Finite (threeSlotFamily X X X i) := Fin.cases (inferInstance : Finite X)
    (Fin.cases (inferInstance : Finite X) (Fin.cases (inferInstance : Finite X) finZeroElim))
  let S : Finset X := Finset.univ.filter fun x : X ↦ T x x x ≠ 0
  have hT_off (x y z : X) (hne : T x y z ≠ 0) : x = y ∧ y = z := by
    have hall := isDiagonalTensor_iff.mp hdiag ![x, y, z] (by simpa using hne)
    exact ⟨hall 0 1, hall 1 2⟩
  refine le_antisymm ?_ ?_
  · let eS : Fin S.card ≃ S := (Fintype.equivOfCardEq (by simp)).symm
    refine (coordSliceRank_le_iff (T := threeTensorEquiv K X X X T)).mpr
      (hasCoordSliceRankAtMost_of_support_cover (fun _ ↦ (0 : Fin 3)) (fun a ↦ (eS a).1) fun p hp ↦
        ?_)
    rw [threeTensorEquiv_apply] at hp; obtain ⟨h01, h12⟩ := hT_off (p 0) (p 1) (p 2) hp
    let x₀ : X := p 0
    exact ⟨eS.symm ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, by rwa [← h12, ← h01] at hp⟩⟩,
      by rw [eS.apply_symm_apply]⟩
  · obtain ⟨r, s, t, hrst, a, b, c, d, e, f, hdecomp⟩ :=
      hasCoordSliceRankAtMost_threeTensorEquiv_iff.mp
        ((coordSliceRank_le_iff (T := threeTensorEquiv K X X X T)).mp le_rfl)
    obtain ⟨h, horth, hzeros⟩ := exists_orthogonal_card_eq_zero_le a
    let M : Matrix X X K := fun y z ↦ ∑ x : X, h x * T x y z
    have hM_diag : M = Matrix.diagonal (fun y ↦ h y * T y y y) := by
      ext y z; by_cases hyz : y = z
      · subst hyz; simp only [M, Matrix.diagonal_apply_eq]
        refine Finset.sum_eq_single y (fun x _ hxy ↦ ?_) (by simp)
        rw [show T x y y = 0 by by_contra hne; exact hxy (hT_off x y y hne).1, mul_zero]
      · simp only [M, Matrix.diagonal_apply_ne _ hyz]
        exact Finset.sum_eq_zero fun x _ ↦ by
          rw [show T x y z = 0 by by_contra hne; exact hyz (hT_off x y z hne).2, mul_zero]
    have hM_rank_ge : S.card - r ≤ M.rank := by
      rw [hM_diag, Matrix.rank_diagonal]
      let Z := Finset.univ.filter fun y ↦ h y = 0
      let Nz := Finset.univ.filter fun y ↦ h y * T y y y ≠ 0
      have hcard_Nz : Fintype.card {y : X // h y * T y y y ≠ 0} = Nz.card :=
        (Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦
          (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).symm)).trans
          (Fintype.card_coe Nz)
      have hsdiff_le : (S \ Z).card ≤ Nz.card := Finset.card_le_card fun y hy ↦ by
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
          mul_ne_zero (fun h0 ↦ hy.2 ⟨Finset.mem_univ y, h0⟩) hy.1.2⟩
      have hS_le : S.card ≤ (S \ Z).card + Z.card :=
        (Finset.card_le_card (s := S) (t := (S \ Z) ∪ Z) fun y hy ↦ by simp [hy]).trans
          (Finset.card_union_le _ _)
      have hZ_le : Z.card ≤ r := hzeros; rw [hcard_Nz]; omega
    have hM_rank_le : M.rank ≤ s + t := by
      let u (j : Fin s) (z : X) := ∑ x : X, h x * d j x z
      let v (l : Fin t) (y : X) := ∑ x : X, h x * f l x y
      have hM_eq (y z : X) : M y z =
          (∑ j : Fin s, c j y * u j z) + (∑ l : Fin t, v l y * e l z) := by
        dsimp only [M]; simp_rw [hdecomp, mul_add, Finset.sum_add_distrib]
        have h1 : (∑ x : X, h x * ∑ i : Fin r, a i x * b i y z) = 0 := by
          simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
          exact Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, horth i, zero_mul]
        have h2 : (∑ x : X, h x * ∑ j : Fin s, c j y * d j x z) = ∑ j : Fin s, c j y * u j z := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ by
            simp_rw [mul_left_comm (h _) (c j y) (d j _ z), ← Finset.mul_sum]; rfl
        have h3 : (∑ x : X, h x * ∑ l : Fin t, e l z * f l x y) = ∑ l : Fin t, v l y * e l z := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun l _ ↦ by
            simp_rw [mul_left_comm (h _) (e l z) (f l _ y), ← Finset.mul_sum, mul_comm (e l z)]; rfl
        rw [h1, zero_add, h2, h3]
      rw [← hasCoordSliceRankAtMost_matrix_iff]
      let X₂ : Fin 2 → Type _ :=
        Fin.cases (motive := fun _ ↦ Type _) X (Fin.cases (motive := fun _ ↦ Type _) X finZeroElim)
      have h1 : HasCoordSliceRankAtMost K X₂ s (fun p ↦ ∑ j : Fin s, c j (p 0) * u j (p 1)) :=
        hasCoordSliceRankAtMost_iff.mpr ⟨fun _ : Fin s ↦ (0 : Fin 2), c,
          fun j q ↦ u j (q ⟨1, one_ne_zero⟩), rfl⟩
      have h2 : HasCoordSliceRankAtMost K X₂ t (fun p ↦ ∑ l : Fin t, v l (p 0) * e l (p 1)) :=
        hasCoordSliceRankAtMost_iff.mpr ⟨fun _ : Fin t ↦ (1 : Fin 2), e,
          fun l q ↦ v l (q ⟨0, zero_ne_one⟩),
          funext fun p ↦ Finset.sum_congr rfl fun l _ ↦ mul_comm _ _⟩
      exact (funext fun p : ∀ i, X₂ i ↦ hM_eq (p 0) (p 1)) ▸ h1.add h2
    change S.card ≤ coordSliceRank K (threeSlotFamily X X X) (threeTensorEquiv K X X X T); omega

/-- **Kronecker product multiplicativity with a diagonal factor (`main.tex:859`)**: for diagonal
`S : X^ι → K` with `2 ≤ Fintype.card ι`,
`coordSliceRank (S boxtimes T) = coordSliceRank S * coordSliceRank T`. -/
theorem coordSliceRank_coordKronecker_of_isDiagonalTensor {K ι X : Type*} [Field K] [Fintype ι]
    [Finite X] {Y : ι → Type*} [∀ i, Finite (Y i)] {S : (ι → X) → K}
    (hι : 2 ≤ Fintype.card ι) (hS : IsDiagonalTensor S) (T : (∀ i, Y i) → K) :
    coordSliceRank K (fun i ↦ X × Y i) (coordKronecker S T) =
      coordSliceRank K (fun _ : ι ↦ X) S * coordSliceRank K Y T := by
  classical
  have : Fintype X := Fintype.ofFinite X; have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let e (i : ι) : (Σ _ : X, Y i) ≃ X × Y i := Equiv.sigmaEquivProd X (Y i)
  have hpull : (fun p : ∀ i, Σ _ : X, Y i ↦ coordKronecker S T (fun i ↦ e i (p i))) =
      coordIndexedDirectSum (fun a : X ↦ S (fun _ ↦ a) • T) := by
    ext p; by_cases hsame : ∀ i₁ i₂ : ι, (p i₁).1 = (p i₂).1
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      conv_rhs => rw [show p = fun i ↦ ⟨(p i₀).1, (p i).2⟩ from
        funext fun i ↦ Sigma.ext (hsame i i₀) HEq.rfl]
      rw [coordIndexedDirectSum_same, coordKronecker_apply,
        show (fun i ↦ (e i (p i)).1) = fun _ ↦ (p i₀).1 from funext fun i ↦ hsame i i₀]
      rfl
    · push Not at hsame; rcases hsame with ⟨i₁, i₂, hne⟩
      have hS0 : S (fun i ↦ (e i (p i)).1) = 0 := by
        rw [isDiagonalTensor_def] at hS; exact hS _ fun h ↦ hne (h i₁ i₂)
      rw [coordIndexedDirectSum_of_mixed _ hne, coordKronecker_apply, hS0, zero_mul]
  rw [← coordSliceRank_comp_equiv e, hpull, coordSliceRank_coordIndexedDirectSum hι,
    coordSliceRank_of_isDiagonalTensor_eq_card_diag hι hS]
  have hterm (a : X) : coordSliceRank K Y (S (fun _ ↦ a) • T) =
      if S (fun _ ↦ a) ≠ 0 then coordSliceRank K Y T else 0 := by
    by_cases ha : S (fun _ ↦ a) = 0
    · simp [ha]
    · simp only [Ne, ha, not_false_eq_true, ↓reduceIte, coordSliceRank_smul_of_ne_zero ha T]
  simp_rw [hterm]; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
end DiagonalTensors
end Papers.arxiv_2105_08394
