module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gubkin, "On unique tensor rank
   decomposition of 3-tensors", arXiv:2112.13793, https://arxiv.org/abs/2112.13793. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation

import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Condition U, Condition W, and Tripartite Tensor Contractions

This module defines Gubkin's Condition U and Condition W on tripartite product-tensor families
over an arbitrary field `K` (`main.tex`, `arXiv:2112.13793v1`,
Condition U eq. (1), lines 154–174), proves mode-`1` and mode-`2` nonvanishing and Kruskal-rank /
`V 1 ⊗[K] V 2` linear-independence consequences, and develops slot-`0` and slot-`1` contraction
operators and dual-support bounds used in the main uniqueness theorem and its field-dependence
analysis.

## Main declarations

- `Papers.arxiv_2112_13793.IsConditionU`, `Papers.arxiv_2112_13793.isConditionU_def`,
  `Papers.arxiv_2112_13793.isConditionU_iff`: Condition U (eq. (1)).
- `Papers.arxiv_2112_13793.IsConditionW`, `Papers.arxiv_2112_13793.isConditionW_def`,
  `Papers.arxiv_2112_13793.isConditionW_iff`,
  `Papers.arxiv_2112_13793.IsConditionU.isConditionW`: Condition W (dual-functional
  specialization of Condition U).
- `Papers.arxiv_2112_13793.IsConditionW.ne_zero_mode1`,
  `Papers.arxiv_2112_13793.IsConditionW.ne_zero_mode2`,
  `Papers.arxiv_2112_13793.IsConditionW.nonzeroFactors_mode12`,
  `Papers.arxiv_2112_13793.IsConditionU.ne_zero_mode1`,
  `Papers.arxiv_2112_13793.IsConditionU.ne_zero_mode2`,
  `Papers.arxiv_2112_13793.IsConditionU.nonzeroFactors_mode12`: mode-`1` and mode-`2`
  nonvanishing under Condition W (given `x a 0 ≠ 0`) and unconditionally under Condition U.
- `Papers.arxiv_2112_13793.tmulRank_sum_le_finrank_span_left`,
  `Papers.arxiv_2112_13793.tmulRank_sum_le_finrank_span_right`,
  `Papers.arxiv_2112_13793.IsConditionU.linearIndepOn_mode1_of_card_le`,
  `Papers.arxiv_2112_13793.IsConditionU.linearIndepOn_mode2_of_card_le`,
  `Papers.arxiv_2112_13793.IsConditionU.kruskalRank_one_ge`,
  `Papers.arxiv_2112_13793.IsConditionU.kruskalRank_two_ge`,
  `Papers.arxiv_2112_13793.IsConditionU.kruskalRank_one_ge_of_two_le`,
  `Papers.arxiv_2112_13793.IsConditionU.kruskalRank_two_ge_of_two_le`,
  `Papers.arxiv_2112_13793.IsConditionU.linearIndependent_mode12`: binary tensor rank span bounds
  and Kruskal-rank / linear-independence bounds under Condition U.
- `Papers.arxiv_2112_13793.slotOneContractMap`,
  `Papers.arxiv_2112_13793.slotOneContractMap_apply`,
  `Papers.arxiv_2112_13793.contractSlot0`, `Papers.arxiv_2112_13793.contractSlot0_def`,
  `Papers.arxiv_2112_13793.contractSlot0_tprod`, `Papers.arxiv_2112_13793.contractSlot1`,
  `Papers.arxiv_2112_13793.contractSlot1_def`, `Papers.arxiv_2112_13793.contractSlot1_tprod`:
  slot-`0` and slot-`1` contractions of tripartite tensors.
- `Papers.arxiv_2112_13793.tmulRank_comm_eq`,
  `Papers.arxiv_2112_13793.tmulRank_sum_le_ncard_support_coeff`,
  `Papers.arxiv_2112_13793.tprod_finThree_eq_of_slot0_eq_of_tmul_eq`: binary tensor rank
  symmetry, support upper bound, and tripartite pure-tensor equality.
- `Papers.arxiv_2112_13793.IsConditionW.span_range_le_of_tprod_sum_eq`,
  `Papers.arxiv_2112_13793.IsConditionW.dual_support_le_of_tprod_sum_eq`,
  `Papers.arxiv_2112_13793.IsConditionW.card_eq_of_tprod_sum_eq`: mode-`0` span inclusion,
  dual-support inequality, and rank equality via Kruskal's permutation lemma under Condition W.
- `Papers.arxiv_2112_13793.exists_isConditionU_rat`,
  `Papers.arxiv_2112_13793.exists_not_isConditionU_rat`: concrete non-vacuity and non-tautology
  witnesses on `Fin 3 → ℚ`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 1 (Condition U eq. (1), lines 154–161): `IsConditionU`, `isConditionU_def`,
  `isConditionU_iff`.
- Section 1, Remark 2 (lines 172–174): `IsConditionW`, `isConditionW_def`, `isConditionW_iff`,
  `IsConditionU.isConditionW`.
- Section 2, mode-`1`/`2` nonvanishing and Kruskal-rank / `V 1 ⊗ V 2` independence properties
  (lines 265–377): `IsConditionW.ne_zero_mode1`, `IsConditionW.ne_zero_mode2`,
  `IsConditionW.nonzeroFactors_mode12`, `IsConditionU.ne_zero_mode1`,
  `IsConditionU.ne_zero_mode2`, `IsConditionU.nonzeroFactors_mode12`,
  `IsConditionU.linearIndepOn_mode1_of_card_le`, `IsConditionU.linearIndepOn_mode2_of_card_le`,
  `IsConditionU.kruskalRank_one_ge`, `IsConditionU.kruskalRank_two_ge`,
  `IsConditionU.linearIndependent_mode12`.
- Section 2, contraction `Θ(η)` and mode-`0` span/support bounds (eq. (2), lines 274–320):
  `contractSlot0`, `contractSlot1`, `IsConditionW.span_range_le_of_tprod_sum_eq`,
  `IsConditionW.dual_support_le_of_tprod_sum_eq`, `IsConditionW.card_eq_of_tprod_sum_eq`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section ConditionsUW

variable (K : Type*) [Field K] {n : ℕ}
variable (V : Fin 3 → Type*) [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Condition U for a tripartite family `x : Fin n → ∀ j : Fin 3, V j`: for every scalar
coefficient family `α : Fin n → K`, the binary tensor rank of `∑ a, α a • (x a 1 ⊗ₜ[K] x a 2)`
is at least `min ω(α) (n - d₀ + 2)`, where `ω(α) = {a | α a ≠ 0}.ncard` and
`d₀ = Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0))`. -/
def IsConditionU (x : Fin n → ∀ j : Fin 3, V j) : Prop :=
  ∀ α : Fin n → K,
    min {a : Fin n | α a ≠ 0}.ncard
      (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
      TensorProduct.tmulRank K (V 1) (V 2) (∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2))

/-- Condition W for a tripartite family `x : Fin n → ∀ j : Fin 3, V j`: for every linear
functional `η : Module.Dual K (V 0)`, the binary tensor rank of
`∑ a, η (x a 0) • (x a 1 ⊗ₜ[K] x a 2)` is at least `min ω(η ∘ (x · 0)) (n - d₀ + 2)`, where
`d₀ = Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0))`. -/
def IsConditionW (x : Fin n → ∀ j : Fin 3, V j) : Prop :=
  ∀ η : Module.Dual K (V 0),
    min {a : Fin n | η (x a 0) ≠ 0}.ncard
      (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
      TensorProduct.tmulRank K (V 1) (V 2) (∑ a : Fin n, η (x a 0) • (x a 1 ⊗ₜ[K] x a 2))

variable {K V}

/-- Unfolding equation for `IsConditionU`. -/
theorem isConditionU_def (x : Fin n → ∀ j : Fin 3, V j) :
    IsConditionU K V x =
      (∀ α : Fin n → K,
        min {a : Fin n | α a ≠ 0}.ncard
          (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
          TensorProduct.tmulRank K (V 1) (V 2)
            (∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2))) := by
  rfl

@[simp, grind =]
theorem isConditionU_iff {x : Fin n → ∀ j : Fin 3, V j} :
    IsConditionU K V x ↔
      ∀ α : Fin n → K,
        min {a : Fin n | α a ≠ 0}.ncard
          (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
          TensorProduct.tmulRank K (V 1) (V 2)
            (∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2)) := by
  rfl

/-- Unfolding equation for `IsConditionW`. -/
theorem isConditionW_def (x : Fin n → ∀ j : Fin 3, V j) :
    IsConditionW K V x =
      (∀ η : Module.Dual K (V 0),
        min {a : Fin n | η (x a 0) ≠ 0}.ncard
          (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
          TensorProduct.tmulRank K (V 1) (V 2)
            (∑ a : Fin n, η (x a 0) • (x a 1 ⊗ₜ[K] x a 2))) := by
  rfl

@[simp, grind =]
theorem isConditionW_iff {x : Fin n → ∀ j : Fin 3, V j} :
    IsConditionW K V x ↔
      ∀ η : Module.Dual K (V 0),
        min {a : Fin n | η (x a 0) ≠ 0}.ncard
          (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
          TensorProduct.tmulRank K (V 1) (V 2)
            (∑ a : Fin n, η (x a 0) • (x a 1 ⊗ₜ[K] x a 2)) := by
  rfl

/-- `IsConditionU` implies `IsConditionW` by specializing `α` to `fun a ↦ η (x a 0)`. -/
theorem IsConditionU.isConditionW {x : Fin n → ∀ j : Fin 3, V j} (hU : IsConditionU K V x) :
    IsConditionW K V x := by
  exact fun η ↦ hU fun a ↦ η (x a 0)

end ConditionsUW

section ContractionsAndRankHelpers

/-- Binary tensor rank `TensorProduct.tmulRank` is invariant under `TensorProduct.comm`. -/
theorem tmulRank_comm_eq {R M₁ M₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (T : M₁ ⊗[R] M₂) :
    TensorProduct.tmulRank R M₂ M₁ (TensorProduct.comm R M₁ M₂ T) =
      TensorProduct.tmulRank R M₁ M₂ T := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv⟩ :=
      TensorProduct.tmulRank_le_iff.mp (le_refl (TensorProduct.tmulRank R M₁ M₂ T))
    exact TensorProduct.tmulRank_le_iff.mpr
      ⟨v, u, by simpa [map_sum] using congrArg (TensorProduct.comm R M₁ M₂) huv⟩
  · obtain ⟨v, u, hvu⟩ := TensorProduct.tmulRank_le_iff.mp
      (le_refl (TensorProduct.tmulRank R M₂ M₁ (TensorProduct.comm R M₁ M₂ T)))
    exact TensorProduct.tmulRank_le_iff.mpr
      ⟨u, v, (TensorProduct.comm R M₁ M₂).injective (by simpa [map_sum] using hvu)⟩

/-- The binary tensor rank of `∑ b, c b • (u b ⊗ₜ[R] v b)` is at most `{b | c b ≠ 0}.ncard`. -/
theorem tmulRank_sum_le_ncard_support_coeff {R M₁ M₂ : Type*} [CommSemiring R]
    [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]
    {r : ℕ} (c : Fin r → R) (u : Fin r → M₁) (v : Fin r → M₂) :
    TensorProduct.tmulRank R M₁ M₂ (∑ b : Fin r, c b • (u b ⊗ₜ[R] v b)) ≤
      {b : Fin r | c b ≠ 0}.ncard := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun b ↦ c b ≠ 0
  have hS : (S : Set (Fin r)) = {b : Fin r | c b ≠ 0} := by ext b; simp [S]
  rw [← hS, Set.ncard_coe_finset, TensorProduct.tmulRank_le_iff]
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨fun i ↦ c (e i).1 • u (e i).1, fun i ↦ v (e i).1, ?_⟩
  have hsub : ∑ b : Fin r, c b • (u b ⊗ₜ[R] v b) = ∑ b ∈ S, c b • (u b ⊗ₜ[R] v b) := by
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb ↦ ?_).symm
    have h0 : c b = 0 := by
      by_contra hne
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hne⟩)
    simp [h0]
  rw [hsub, ← Finset.sum_coe_sort S, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ ↦ (TensorProduct.smul_tmul' _ _ _).symm

/-- Contraction of slot `0` of a tripartite tensor in `⨂[R] j : Fin 3, V j` against a linear
functional `η : Module.Dual R (V 0)` into `V 1 ⊗[R] V 2`. -/
noncomputable def contractSlot0 {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 0)) : (⨂[R] j : Fin 3, V j) →ₗ[R] V 1 ⊗[R] V 2 :=
  (TensorProduct.lid R (V 1 ⊗[R] V 2)).toLinearMap ∘ₗ
    TensorProduct.map η (finTwoEquiv R (fun i : Fin 2 ↦ V i.succ)).toLinearMap ∘ₗ
    (finConsEquiv R V).symm.toLinearMap

/-- Unfolding equation for `contractSlot0`. -/
theorem contractSlot0_def {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 0)) :
    contractSlot0 η =
      (TensorProduct.lid R (V 1 ⊗[R] V 2)).toLinearMap ∘ₗ
        TensorProduct.map η (finTwoEquiv R (fun i : Fin 2 ↦ V i.succ)).toLinearMap ∘ₗ
        (finConsEquiv R V).symm.toLinearMap := by
  rfl

@[simp]
theorem contractSlot0_tprod {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 0)) (v : ∀ j : Fin 3, V j) :
    contractSlot0 η (⨂ₜ[R] j, v j) = η (v 0) • (v 1 ⊗ₜ[R] v 2) := by
  rw [contractSlot0_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, finConsEquiv_symm_tprod,
    TensorProduct.map_tmul, finTwoEquiv_tprod, TensorProduct.lid_tmul]
  rfl

private lemma fin3_upd0 {V : Fin 3 → Type*} [DecidableEq (Fin 3)] (v : ∀ j, V j) {hj : 0 < 3}
    (z : V ⟨0, hj⟩) :
    Function.update v ⟨0, hj⟩ z 0 = z ∧ Function.update v ⟨0, hj⟩ z 1 = v 1 ∧
      Function.update v ⟨0, hj⟩ z 2 = v 2 :=
  ⟨Function.update_self 0 z v, Function.update_of_ne (by simp) z v,
    Function.update_of_ne (by simp [Fin.ext_iff]) z v⟩

private lemma fin3_upd1 {V : Fin 3 → Type*} [DecidableEq (Fin 3)] (v : ∀ j, V j) {hj : 1 < 3}
    (z : V ⟨1, hj⟩) :
    Function.update v ⟨1, hj⟩ z 0 = v 0 ∧ Function.update v ⟨1, hj⟩ z 1 = z ∧
      Function.update v ⟨1, hj⟩ z 2 = v 2 :=
  ⟨Function.update_of_ne (by simp) z v, Function.update_self 1 z v,
    Function.update_of_ne (by simp [Fin.ext_iff]) z v⟩

private lemma fin3_upd2 {V : Fin 3 → Type*} [DecidableEq (Fin 3)] (v : ∀ j, V j) {hj : 2 < 3}
    (z : V ⟨2, hj⟩) :
    Function.update v ⟨2, hj⟩ z 0 = v 0 ∧ Function.update v ⟨2, hj⟩ z 1 = v 1 ∧
      Function.update v ⟨2, hj⟩ z 2 = z :=
  ⟨Function.update_of_ne (by simp [Fin.ext_iff]) z v,
    Function.update_of_ne (by simp [Fin.ext_iff]) z v, Function.update_self 2 z v⟩

/-- `R`-multilinear map on `∀ j : Fin 3, V j` contracting slot `1` against `η : Module.Dual R (V 1)`
into `V 0 ⊗[R] V 2`. -/
def slotOneContractMap {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 1)) : MultilinearMap (RingHom.id R) V (V 0 ⊗[R] V 2) where
  toFun v := η (v 1) • (v 0 ⊗ₜ[R] v 2)
  map_update_add' v j x y := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · simp only [fin3_upd0 v, TensorProduct.add_tmul, smul_add]
    · simp only [fin3_upd1 v, map_add, add_smul]
    · simp only [fin3_upd2 v, TensorProduct.tmul_add, smul_add]
    · omega
  map_update_smul' v j c x := by
    rcases j with ⟨_ | _ | _ | _, hj⟩
    · simp only [fin3_upd0 v, ← TensorProduct.smul_tmul', smul_smul, mul_comm, RingHom.id_apply]
    · simp only [fin3_upd1 v, map_smul, smul_eq_mul, smul_smul, RingHom.id_apply]
    · simp only [fin3_upd2 v, TensorProduct.tmul_smul, smul_smul, mul_comm, RingHom.id_apply]
    · omega

@[simp, grind =]
theorem slotOneContractMap_apply {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 1)) (v : ∀ j : Fin 3, V j) :
    slotOneContractMap η v = η (v 1) • (v 0 ⊗ₜ[R] v 2) := by
  rfl

/-- Contraction of slot `1` of a tripartite tensor in `⨂[R] j : Fin 3, V j` against a linear
functional `η : Module.Dual R (V 1)` into `V 0 ⊗[R] V 2`. -/
noncomputable def contractSlot1 {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 1)) : (⨂[R] j : Fin 3, V j) →ₗ[R] V 0 ⊗[R] V 2 :=
  lift (slotOneContractMap η)

/-- Unfolding equation for `contractSlot1`. -/
theorem contractSlot1_def {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 1)) :
    contractSlot1 η = lift (slotOneContractMap η) := by
  rfl

@[simp]
theorem contractSlot1_tprod {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    (η : Module.Dual R (V 1)) (v : ∀ j : Fin 3, V j) :
    contractSlot1 η (⨂ₜ[R] j, v j) = η (v 1) • (v 0 ⊗ₜ[R] v 2) := by
  rw [contractSlot1_def, lift.tprod, slotOneContractMap_apply]

/-- Two tripartite pure tensors `⨂ₜ[R] j, u j` and `⨂ₜ[R] j, v j` agree whenever `u 0 = v 0` and
`u 1 ⊗ₜ[R] u 2 = v 1 ⊗ₜ[R] v 2`. -/
theorem tprod_finThree_eq_of_slot0_eq_of_tmul_eq {R : Type*} [CommSemiring R]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module R (V j)]
    {u v : ∀ j : Fin 3, V j} (h0 : u 0 = v 0)
    (h12 : u 1 ⊗ₜ[R] u 2 = v 1 ⊗ₜ[R] v 2) :
    (⨂ₜ[R] j, u j) = ⨂ₜ[R] j, v j := by
  apply (finConsEquiv R V).symm.injective
  apply (LinearEquiv.lTensor (V 0) (finTwoEquiv R (fun i : Fin 2 ↦ V i.succ))).injective
  simp only [finConsEquiv_symm_tprod, LinearEquiv.lTensor_tmul, finTwoEquiv_tprod]
  exact congrArg₂ (· ⊗ₜ[R] ·) h0 h12

end ContractionsAndRankHelpers

section NonvanishingAndKruskalBounds

variable {K : Type*} [Field K] {n : ℕ}
variable {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

private lemma finrank_span_range_le_fin {W : Type*} [AddCommGroup W] [Module K W]
    (u : Fin n → W) :
    Module.finrank K (Submodule.span K (Set.range u)) ≤ n := by
  simpa only [Set.finrank, Fintype.card_fin] using finrank_range_le_card (R := K) u

private lemma exists_dual_eq_one_of_notMem {W : Type*} [AddCommGroup W] [Module K W]
    {U : Submodule K W} {w : W} (hw : w ∉ U) :
    ∃ η : Module.Dual K W, (∀ u ∈ U, η u = 0) ∧ η w = 1 := by
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K
    ((Submodule.Quotient.mk_eq_zero U).not.mpr hw)
  exact ⟨g.comp U.mkQ, fun u hu ↦ by simp [(Submodule.Quotient.mk_eq_zero U).mpr hu],
    by simpa using hg⟩

private lemma exists_dual_eq_one_ncard_support_le {W : Type*} [AddCommGroup W] [Module K W]
    (u : Fin n → W) (a : Fin n) (ha : u a ≠ 0) :
    ∃ η : Module.Dual K W,
      η (u a) = 1 ∧
        {b : Fin n | η (u b) ≠ 0}.ncard ≤
          n - Module.finrank K (Submodule.span K (Set.range u)) + 1 := by
  classical
  let F : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun S ↦ a ∈ S ∧ LinearIndepOn K u (S : Set (Fin n))
  have hmem0 : ({a} : Finset (Fin n)) ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self a, ?_⟩
    rw [Finset.coe_singleton, linearIndepOn_iff']
    intro t g hts hsum i hi
    obtain rfl : i = a := by simpa using hts hi
    obtain rfl : t = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hi, fun z hz ↦ by simpa using hts hz⟩
    exact (smul_eq_zero.mp (by simpa using hsum)).resolve_right ha
  obtain ⟨I, hIF, hmax⟩ := Finset.exists_max_image F Finset.card ⟨{a}, hmem0⟩
  obtain ⟨haI, hliI⟩ := (Finset.mem_filter.mp hIF).2
  have hspan : Submodule.span K (u '' (I : Set (Fin n))) = Submodule.span K (Set.range u) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range u _))
      (Submodule.span_le.mpr ?_)
    rintro _ ⟨b, rfl⟩
    by_contra hnot
    have hbI : b ∉ I := fun hb ↦ hnot (Submodule.subset_span ⟨b, Finset.mem_coe.mpr hb, rfl⟩)
    have hle := hmax (insert b I) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_insert_of_mem haI,
        by rw [Finset.coe_insert]; exact hliI.insert hnot⟩)
    rw [Finset.card_insert_of_notMem hbI] at hle
    omega
  have hIcard : I.card = Module.finrank K (Submodule.span K (Set.range u)) := by
    rw [← hspan, Set.image_eq_range, finrank_span_eq_card hliI.linearIndependent]
    simp
  obtain ⟨φ, hφ⟩ := hliI.linearIndependent.exists_dual_forall_apply_eq_ite
  let η : Module.Dual K W := φ ⟨a, haI⟩
  refine ⟨η, by simpa [η] using hφ ⟨a, haI⟩ ⟨a, haI⟩, ?_⟩
  let S : Finset (Fin n) := Finset.univ.filter fun b ↦ η (u b) ≠ 0
  have hS_sub : S ⊆ (I.erase a)ᶜ := fun b hb ↦ Finset.mem_compl.mpr fun hber ↦ by
    rcases Finset.mem_erase.mp hber with ⟨hba, hbI⟩
    have h0 : φ ⟨a, haI⟩ (u b) = 0 := by
      simpa [show (⟨a, haI⟩ : I) ≠ ⟨b, hbI⟩ from fun h ↦ hba (congrArg Subtype.val h).symm] using
        hφ ⟨a, haI⟩ ⟨b, hbI⟩
    exact (Finset.mem_filter.mp hb).2 h0
  have hS_coe : (S : Set (Fin n)) = {b : Fin n | η (u b) ≠ 0} := by ext b; simp [S]
  rw [← hS_coe, Set.ncard_coe_finset]
  have hIpos : 1 ≤ I.card := Finset.card_pos.mpr ⟨a, haI⟩
  have hIle : I.card ≤ n := by simpa using Finset.card_le_univ I
  have hc : (I.erase a)ᶜ.card = n - I.card + 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem haI]
    omega
  exact (Finset.card_le_card hS_sub).trans (by rw [hc, hIcard])

private lemma IsConditionW.tmul_ne_zero {x : Fin n → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x) {a : Fin n} (ha0 : x a 0 ≠ 0) :
    x a 1 ⊗ₜ[K] x a 2 ≠ 0 := by
  classical
  obtain ⟨η, hηa, hsupp⟩ := exists_dual_eq_one_ncard_support_le (K := K) (fun b ↦ x b 0) a ha0
  intro htmul0
  let S : Finset (Fin n) := Finset.univ.filter fun b ↦ η (x b 0) ≠ 0
  have hS_coe : (S : Set (Fin n)) = {b : Fin n | η (x b 0) ≠ 0} := by ext b; simp [S]
  have hScard_pos : 1 ≤ S.card :=
    Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hηa]⟩⟩
  have hbound := hW η
  rw [← hS_coe, Set.ncard_coe_finset] at hbound hsupp
  let c : Fin n → K := fun b ↦ if b = a then 0 else η (x b 0)
  have hsum_eq : ∑ b : Fin n, η (x b 0) • (x b 1 ⊗ₜ[K] x b 2) =
      ∑ b : Fin n, c b • (x b 1 ⊗ₜ[K] x b 2) := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hba : b = a
    · subst hba; simp [c, htmul0]
    · simp [c, hba]
  have hrank_le : TensorProduct.tmulRank K (V 1) (V 2)
      (∑ b : Fin n, η (x b 0) • (x b 1 ⊗ₜ[K] x b 2)) ≤ S.card - 1 := by
    rw [hsum_eq]
    refine (tmulRank_sum_le_ncard_support_coeff c (fun b ↦ x b 1) (fun b ↦ x b 2)).trans ?_
    have hc_coe : ({b : Fin n | c b ≠ 0} : Set (Fin n)) =
        ((S.erase a : Finset (Fin n)) : Set _) := by
      ext b
      simp [c, S, and_comm]
    rw [hc_coe, Set.ncard_coe_finset, Finset.card_erase_of_mem
      (Finset.mem_filter.mpr ⟨Finset.mem_univ a, by simp [hηa]⟩)]
  omega

/-- Under `IsConditionW K V x`, if `x a 0 ≠ 0`, then `x a 1 ≠ 0`. -/
theorem IsConditionW.ne_zero_mode1 {x : Fin n → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x) {a : Fin n} (ha0 : x a 0 ≠ 0) :
    x a 1 ≠ 0 := fun h1 ↦
  hW.tmul_ne_zero ha0 (by simp [h1])

/-- Under `IsConditionW K V x`, if `x a 0 ≠ 0`, then `x a 2 ≠ 0`. -/
theorem IsConditionW.ne_zero_mode2 {x : Fin n → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x) {a : Fin n} (ha0 : x a 0 ≠ 0) :
    x a 2 ≠ 0 := fun h2 ↦
  hW.tmul_ne_zero ha0 (by simp [h2])

/-- Under `IsConditionW K V x`, if `x a 0 ≠ 0` for all `a`, then every factor tuple `x a` belongs
to `PiTensorProduct.NonzeroFactors V`. -/
theorem IsConditionW.nonzeroFactors_mode12 {x : Fin n → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x) (hx0 : ∀ a, x a 0 ≠ 0) :
    ∀ a, x a ∈ NonzeroFactors V := fun a j ↦ by
  fin_cases j
  · exact hx0 a
  · exact hW.ne_zero_mode1 (hx0 a)
  · exact hW.ne_zero_mode2 (hx0 a)

private lemma IsConditionU.tmul_ne_zero {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) (a : Fin n) :
    x a 1 ⊗ₜ[K] x a 2 ≠ 0 := by
  classical
  intro htmul0
  let α : Fin n → K := Pi.single a (1 : K)
  have hbound := hU α
  have hncard : {b : Fin n | α b ≠ 0}.ncard = 1 := by
    rw [show {b : Fin n | α b ≠ 0} = {a} by ext b; simp [α, Pi.single_apply, eq_comm]]
    simp
  have hd_le := finrank_span_range_le_fin (K := K) (fun b ↦ x b 0)
  have hsum0 : ∑ b : Fin n, α b • (x b 1 ⊗ₜ[K] x b 2) = 0 := by
    rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [α, hba])
      (fun h ↦ False.elim (h (Finset.mem_univ a)))]
    simp [α, htmul0]
  rw [hncard, hsum0, TensorProduct.tmulRank_eq_zero_iff.mpr rfl] at hbound
  omega

/-- Under `IsConditionU K V x`, `x a 1 ≠ 0` for every index `a` (without assuming `x a 0 ≠ 0`). -/
theorem IsConditionU.ne_zero_mode1 {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) (a : Fin n) : x a 1 ≠ 0 := fun h1 ↦
  hU.tmul_ne_zero a (by simp [h1])

/-- Under `IsConditionU K V x`, `x a 2 ≠ 0` for every index `a` (without assuming `x a 0 ≠ 0`). -/
theorem IsConditionU.ne_zero_mode2 {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) (a : Fin n) : x a 2 ≠ 0 := fun h2 ↦
  hU.tmul_ne_zero a (by simp [h2])

/-- Under `IsConditionU K V x`, if `x a 0 ≠ 0` for all `a`, then every factor tuple `x a` belongs
to `PiTensorProduct.NonzeroFactors V`. -/
theorem IsConditionU.nonzeroFactors_mode12 {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) (hx0 : ∀ a, x a 0 ≠ 0) :
    ∀ a, x a ∈ NonzeroFactors V :=
  hU.isConditionW.nonzeroFactors_mode12 hx0

/-- If `α : Fin n → K` is supported inside `S : Finset (Fin n)`, then the binary tensor rank of
`∑ a, α a • (u a ⊗ₜ[K] v a)` is bounded above by the dimension of the span of `v '' S`. -/
theorem tmulRank_sum_le_finrank_span_right {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (u : Fin n → M₁) (v : Fin n → M₂) (α : Fin n → K)
    (S : Finset (Fin n)) (hsupp : ∀ a, α a ≠ 0 → a ∈ S) :
    TensorProduct.tmulRank K M₁ M₂ (∑ a : Fin n, α a • (u a ⊗ₜ[K] v a)) ≤
      Module.finrank K (Submodule.span K (v '' (S : Set (Fin n)))) := by
  let T := ∑ a : Fin n, α a • (u a ⊗ₜ[K] v a)
  rw [TensorProduct.tmulRank_eq_finrank_range_dualEvalLeft]
  let W₂ : Submodule K M₂ := Submodule.span K (v '' (S : Set (Fin n)))
  have : FiniteDimensional K W₂ :=
    FiniteDimensional.span_of_finite K ((Finset.finite_toSet S).image v)
  have hle : LinearMap.range (TensorProduct.dualEvalLeft K M₁ M₂ T) ≤ W₂ := by
    rintro _ ⟨φ, rfl⟩
    have hT : TensorProduct.dualEvalLeft K M₁ M₂ T φ =
        ∑ a : Fin n, (α a * φ (u a)) • v a := by
      simp [T, TensorProduct.dualEvalLeft_def, map_sum, mul_smul]
    rw [hT]
    refine Submodule.sum_mem W₂ fun a _ ↦ ?_
    by_cases hα : α a = 0
    · simp [hα]
    · exact Submodule.smul_mem W₂ _ (Submodule.subset_span ⟨a, hsupp a hα, rfl⟩)
  exact Submodule.finrank_mono hle

/-- If `α : Fin n → K` is supported inside `S : Finset (Fin n)`, then the binary tensor rank of
`∑ a, α a • (u a ⊗ₜ[K] v a)` is bounded above by the dimension of the span of `u '' S`. -/
theorem tmulRank_sum_le_finrank_span_left {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    (u : Fin n → M₁) (v : Fin n → M₂) (α : Fin n → K)
    (S : Finset (Fin n)) (hsupp : ∀ a, α a ≠ 0 → a ∈ S) :
    TensorProduct.tmulRank K M₁ M₂ (∑ a : Fin n, α a • (u a ⊗ₜ[K] v a)) ≤
      Module.finrank K (Submodule.span K (u '' (S : Set (Fin n)))) := by
  rw [← tmulRank_comm_eq]
  have hcomm : TensorProduct.comm K M₁ M₂ (∑ a : Fin n, α a • (u a ⊗ₜ[K] v a)) =
      ∑ a : Fin n, α a • (v a ⊗ₜ[K] u a) := by simp [map_sum]
  rw [hcomm]
  exact tmulRank_sum_le_finrank_span_right v u α S hsupp

/-- Under `IsConditionU K V x`, every subset `S : Finset (Fin n)` of size at most `n - d₀ + 2`
has `K`-linearly independent mode-`1` vectors `x · 1`. -/
theorem IsConditionU.linearIndepOn_mode1_of_card_le {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) {S : Finset (Fin n)}
    (hS : S.card ≤ n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) :
    LinearIndepOn K (fun a ↦ x a 1) (S : Set (Fin n)) := by
  classical
  let α : Fin n → K := fun a ↦ if a ∈ S then 1 else 0
  have hncard : {a : Fin n | α a ≠ 0}.ncard = S.card := by
    rw [show {a : Fin n | α a ≠ 0} = (S : Set (Fin n)) by ext a; simp [α], Set.ncard_coe_finset]
  have hlo := hU α
  rw [hncard, min_eq_left hS] at hlo
  have hhi := tmulRank_sum_le_finrank_span_left (fun a ↦ x a 1) (fun a ↦ x a 2) α S
    fun a hne ↦ by by_contra ha; simp only [α, ha, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  have hle_card :
      Module.finrank K (Submodule.span K ((fun a ↦ x a 1) '' (S : Set (Fin n)))) ≤ S.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hdim_eq :
      Module.finrank K (Submodule.span K ((fun a ↦ x a 1) '' (S : Set (Fin n)))) = S.card :=
    by omega
  rw [Set.image_eq_range] at hdim_eq
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  simpa [Set.finrank] using hdim_eq.symm

/-- Under `IsConditionU K V x`, every subset `S : Finset (Fin n)` of size at most `n - d₀ + 2`
has `K`-linearly independent mode-`2` vectors `x · 2`. -/
theorem IsConditionU.linearIndepOn_mode2_of_card_le {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) {S : Finset (Fin n)}
    (hS : S.card ≤ n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) :
    LinearIndepOn K (fun a ↦ x a 2) (S : Set (Fin n)) := by
  classical
  let α : Fin n → K := fun a ↦ if a ∈ S then 1 else 0
  have hncard : {a : Fin n | α a ≠ 0}.ncard = S.card := by
    rw [show {a : Fin n | α a ≠ 0} = (S : Set (Fin n)) by ext a; simp [α], Set.ncard_coe_finset]
  have hlo := hU α
  rw [hncard, min_eq_left hS] at hlo
  have hhi := tmulRank_sum_le_finrank_span_right (fun a ↦ x a 1) (fun a ↦ x a 2) α S
    fun a hne ↦ by by_contra ha; simp only [α, ha, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  have hle_card :
      Module.finrank K (Submodule.span K ((fun a ↦ x a 2) '' (S : Set (Fin n)))) ≤ S.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have hdim_eq :
      Module.finrank K (Submodule.span K ((fun a ↦ x a 2) '' (S : Set (Fin n)))) = S.card :=
    by omega
  rw [Set.image_eq_range] at hdim_eq
  rw [LinearIndepOn, linearIndependent_iff_card_eq_finrank_span]
  simpa [Set.finrank] using hdim_eq.symm

/-- Under `IsConditionU K V x`, the Kruskal rank in mode `1` is at least `min n (n - d₀ + 2)`. -/
theorem IsConditionU.kruskalRank_one_ge {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) :
    min n (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
      Module.kruskalRank K (fun a ↦ x a 1) := by
  rw [Module.le_kruskalRank_iff]
  exact ⟨by simp,
    fun S hS ↦ hU.linearIndepOn_mode1_of_card_le (hS.le.trans (min_le_right _ _))⟩

/-- Under `IsConditionU K V x`, the Kruskal rank in mode `2` is at least `min n (n - d₀ + 2)`. -/
theorem IsConditionU.kruskalRank_two_ge {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) :
    min n (n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2) ≤
      Module.kruskalRank K (fun a ↦ x a 2) := by
  rw [Module.le_kruskalRank_iff]
  exact ⟨by simp,
    fun S hS ↦ hU.linearIndepOn_mode2_of_card_le (hS.le.trans (min_le_right _ _))⟩

/-- Under `IsConditionU K V x` and `2 ≤ d₀`, the Kruskal rank in mode `1` is at least
`n - d₀ + 2`. -/
theorem IsConditionU.kruskalRank_one_ge_of_two_le {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x)
    (hd : 2 ≤ Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0))) :
    n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 ≤
      Module.kruskalRank K (fun a ↦ x a 1) := by
  have hd_le := finrank_span_range_le_fin (K := K) (fun a ↦ x a 0)
  exact le_trans (by omega) hU.kruskalRank_one_ge

/-- Under `IsConditionU K V x` and `2 ≤ d₀`, the Kruskal rank in mode `2` is at least
`n - d₀ + 2`. -/
theorem IsConditionU.kruskalRank_two_ge_of_two_le {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x)
    (hd : 2 ≤ Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0))) :
    n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 2 ≤
      Module.kruskalRank K (fun a ↦ x a 2) := by
  have hd_le := finrank_span_range_le_fin (K := K) (fun a ↦ x a 0)
  exact le_trans (by omega) hU.kruskalRank_two_ge

/-- Under `IsConditionU K V x`, the family `a ↦ x a 1 ⊗ₜ[K] x a 2` is `K`-linearly independent in
`V 1 ⊗[K] V 2`. -/
theorem IsConditionU.linearIndependent_mode12 {x : Fin n → ∀ j : Fin 3, V j}
    (hU : IsConditionU K V x) :
    LinearIndependent K (fun a : Fin n ↦ x a 1 ⊗ₜ[K] x a 2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro α hsum
  have hd_le := finrank_span_range_le_fin (K := K) (fun a ↦ x a 0)
  have hbound := hU α
  have hncard : {a : Fin n | α a ≠ 0}.ncard = (Finset.univ.filter fun a ↦ α a ≠ 0).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext a
    simp
  rw [hsum, TensorProduct.tmulRank_eq_zero_iff.mpr rfl, hncard] at hbound
  have hcard0 : (Finset.univ.filter fun a ↦ α a ≠ 0).card = 0 := by omega
  have hemp : (Finset.univ.filter fun a ↦ α a ≠ 0) = ∅ := Finset.card_eq_zero.mp hcard0
  intro a
  by_contra hne
  exact Finset.notMem_empty a (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)

end NonvanishingAndKruskalBounds

section ConditionWDecompBounds

variable {K : Type*} [Field K] {n : ℕ}
variable {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

/-- Under `IsConditionW K V x`, if `∑ b, ⨂ₜ[K] j, v b j = ∑ a, ⨂ₜ[K] j, x a j`, then the mode-`0`
span of `x` is contained in the mode-`0` span of `v`. -/
theorem IsConditionW.span_range_le_of_tprod_sum_eq {r : ℕ}
    {x : Fin n → ∀ j : Fin 3, V j} {v : Fin r → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x)
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, v b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j)) :
    Submodule.span K (Set.range fun a ↦ x a 0) ≤ Submodule.span K (Set.range fun b ↦ v b 0) := by
  rw [Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  by_contra hnot
  obtain ⟨η, hη0, hηa⟩ := exists_dual_eq_one_of_notMem hnot
  have hcon := congrArg (contractSlot0 η) hsum
  simp only [map_sum, contractSlot0_tprod] at hcon
  have hzero : ∑ b : Fin r, η (v b 0) • (v b 1 ⊗ₜ[K] v b 2) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by
      rw [hη0 (v b 0) (Submodule.subset_span ⟨b, rfl⟩), zero_smul]
  rw [hzero] at hcon
  have hbound := hW η
  rw [← hcon, TensorProduct.tmulRank_eq_zero_iff.mpr rfl] at hbound
  have hd_le : Module.finrank K (Submodule.span K (Set.range fun i ↦ x i 0)) ≤ n := by
    simpa only [Set.finrank, Fintype.card_fin] using
      finrank_range_le_card (R := K) (fun i : Fin n ↦ x i 0)
  have hncard0 : {i : Fin n | η (x i 0) ≠ 0}.ncard = 0 := by omega
  have hemp : {i : Fin n | η (x i 0) ≠ 0} = ∅ :=
    (Set.ncard_eq_zero (s := {i : Fin n | η (x i 0) ≠ 0})).mp hncard0
  exact Set.eq_empty_iff_forall_notMem.mp hemp a (by simp [hηa])

/-- Under `IsConditionW K V x`, if `∑ b, ⨂ₜ[K] j, v b j = ∑ a, ⨂ₜ[K] j, x a j`, then any dual
functional `η : Module.Dual K (V 0)` whose `v`-support has size at most `n - d₀ + 1` satisfies
`{a | η (x a 0) ≠ 0}.ncard ≤ {b | η (v b 0) ≠ 0}.ncard`. -/
theorem IsConditionW.dual_support_le_of_tprod_sum_eq {r : ℕ}
    {x : Fin n → ∀ j : Fin 3, V j} {v : Fin r → ∀ j : Fin 3, V j}
    (hW : IsConditionW K V x)
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, v b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j))
    (η : Module.Dual K (V 0))
    (hsupp : {b : Fin r | η (v b 0) ≠ 0}.ncard ≤
      n - Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) + 1) :
    {a : Fin n | η (x a 0) ≠ 0}.ncard ≤ {b : Fin r | η (v b 0) ≠ 0}.ncard := by
  have hcon := congrArg (contractSlot0 η) hsum
  simp only [map_sum, contractSlot0_tprod] at hcon
  have hrank_rhs : TensorProduct.tmulRank K (V 1) (V 2)
      (∑ a : Fin n, η (x a 0) • (x a 1 ⊗ₜ[K] x a 2)) ≤
      {b : Fin r | η (v b 0) ≠ 0}.ncard := by
    rw [← hcon]
    exact tmulRank_sum_le_ncard_support_coeff
      (fun b ↦ η (v b 0)) (fun b ↦ v b 1) (fun b ↦ v b 2)
  have hmin := (hW η).trans hrank_rhs
  omega

/-- Under `IsConditionW K V x` with `∀ a, x a 0 ≠ 0`, any decomposition of
`∑ a, ⨂ₜ[K] j, x a j` into `r ≤ n` nonzero pure tensors satisfies `r = n`. -/
theorem IsConditionW.card_eq_of_tprod_sum_eq {r : ℕ} (hr : r ≤ n)
    {x : Fin n → ∀ j : Fin 3, V j} {v : Fin r → ∀ j : Fin 3, V j}
    (hx0 : ∀ a, x a 0 ≠ 0) (hv : ∀ b, v b ∈ NonzeroFactors V)
    (hW : IsConditionW K V x)
    (hsum : ∑ b : Fin r, (⨂ₜ[K] j, v b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j)) :
    r = n :=
  (Module.exists_equiv_mem_span_of_support_le hr hx0 (fun b ↦ hv b 0)
    (hW.dual_support_le_of_tprod_sum_eq hsum)).1

end ConditionWDecompBounds

section Witnesses

/-- Non-vacuity witness on `Fin 3 → ℚ`: the standard basis family `x a j = Pi.single a 1` has
nonzero factors, Kruskal rank at least `2` in mode `0`, and satisfies `IsConditionU`. -/
theorem exists_isConditionU_rat :
    ∃ x : Fin 3 → ∀ _ : Fin 3, (Fin 3 → ℚ),
      (∀ a, x a ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 3 → ℚ)) ∧
      2 ≤ Module.kruskalRank ℚ (fun a ↦ x a 0) ∧
      IsConditionU ℚ (fun _ : Fin 3 ↦ Fin 3 → ℚ) x := by
  let e : Fin 3 → Fin 3 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  let x : Fin 3 → ∀ _ : Fin 3, (Fin 3 → ℚ) := fun a _ ↦ e a
  have he_li : LinearIndependent ℚ e := by
    convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
    ext i j
    simp [e, Pi.basisFun_apply]
  refine ⟨x, fun a _ h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [x, e] using congrFun h a), ?_, ?_⟩
  · have hkr : Module.kruskalRank ℚ (fun a ↦ x a 0) = 3 := by
      simpa using (Module.kruskalRank_eq_card_iff_linearIndependent (K := ℚ)
        (u := fun a ↦ x a 0)).mpr he_li
    omega
  · intro α
    have hsylv := TensorProduct.finrank_span_add_finrank_span_le_card_add_tmulRank
      (K := ℚ) e e α
    dsimp only at hsylv
    set S : Set (Fin 3) := {a : Fin 3 | α a ≠ 0}
    have hdim : Module.finrank ℚ (Submodule.span ℚ (e '' S)) = S.ncard := by
      have hli_sub : LinearIndependent ℚ (fun i : S ↦ e i.1) :=
        he_li.comp (fun i : S ↦ i.1) Subtype.val_injective
      rw [Set.image_eq_range, finrank_span_eq_card hli_sub, Set.ncard_eq_toFinset_card']
      simp [S]
    change min S.ncard _ ≤ TensorProduct.tmulRank ℚ _ _ (∑ a : Fin 3, α a • (e a ⊗ₜ[ℚ] e a))
    rw [hdim] at hsylv
    exact (min_le_left _ _).trans (by omega)

/-- Non-tautology witness on `Fin 3 → ℚ`: a family with nonzero factors and mode-`0` Kruskal rank
at least `2` need not satisfy `IsConditionU`. -/
theorem exists_not_isConditionU_rat :
    ∃ x : Fin 3 → ∀ _ : Fin 3, (Fin 3 → ℚ),
      (∀ a, x a ∈ NonzeroFactors (fun _ : Fin 3 ↦ Fin 3 → ℚ)) ∧
      2 ≤ Module.kruskalRank ℚ (fun a ↦ x a 0) ∧
      ¬ IsConditionU ℚ (fun _ : Fin 3 ↦ Fin 3 → ℚ) x := by
  let e : Fin 3 → Fin 3 → ℚ := fun i ↦ Pi.single i (1 : ℚ)
  let x : Fin 3 → ∀ _ : Fin 3, (Fin 3 → ℚ) := fun a j ↦ if j = 0 then e a else e 0
  have he_li : LinearIndependent ℚ e := by
    convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
    ext i j
    simp [e, Pi.basisFun_apply]
  have hx0_eq : (fun a ↦ x a 0) = e := by ext a i; simp [x]
  have hdim0 : Module.finrank ℚ (Submodule.span ℚ (Set.range fun a ↦ x a 0)) = 3 := by
    rw [hx0_eq, finrank_span_eq_card he_li, Fintype.card_fin]
  refine ⟨x, fun a j ↦ ?_, ?_, fun hU ↦ ?_⟩
  · fin_cases j <;> simp only [x]
    · intro h; exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h a)
    · intro h; exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h 0)
    · intro h; exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [e] using congrFun h 0)
  · have hkr : Module.kruskalRank ℚ (fun a ↦ x a 0) = 3 := by
      rw [hx0_eq]
      simpa using (Module.kruskalRank_eq_card_iff_linearIndependent (K := ℚ) (u := e)).mpr he_li
    omega
  · let α : Fin 3 → ℚ := ![1, -1, 0]
    have hbound := hU α
    have hncard : {a : Fin 3 | α a ≠ 0}.ncard = 2 := by
      have hset : {a : Fin 3 | α a ≠ 0} = ({0, 1} : Finset (Fin 3)) := by
        ext a; fin_cases a <;> norm_num [α]
      rw [hset, Set.ncard_coe_finset]
      decide
    have hsum0 : ∑ a : Fin 3, α a • (x a 1 ⊗ₜ[ℚ] x a 2) = 0 := by
      simp [Fin.sum_univ_three, α, x]
    rw [hncard, hdim0, hsum0, TensorProduct.tmulRank_eq_zero_iff.mpr rfl] at hbound
    omega

end Witnesses

end Papers.arxiv_2112_13793
