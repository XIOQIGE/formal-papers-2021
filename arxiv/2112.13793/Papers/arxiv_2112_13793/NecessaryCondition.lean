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

public import Papers.arxiv_2112_13793.MainTheorem

/-!
# Necessary and Sufficient Uniqueness Criterion When `d₀ = n` (`arXiv:2112.13793`)

This module formalizes the Section 3 `Statement` of Pavel Gubkin, *On unique tensor rank
decomposition of 3-tensors* (`main.tex`, `arXiv:2112.13793v1`,
lines 410–437): when the mode-`0` vectors `x · 0` span an `n`-dimensional subspace (`d₀ = n`, i.e.
are linearly independent), Condition U is both necessary and sufficient for uniqueness of the
tensor rank decomposition of `∑ a, ⨂ₜ[K] j, x a j`.

## Main declarations

- `Papers.arxiv_2112_13793.tmulRank_tmul_eq_one_of_ne_zero`: any pure tensor `u ⊗ₜ[K] v` with
  `u ≠ 0` and `v ≠ 0` has `TensorProduct.tmulRank` equal to `1`.
- `Papers.arxiv_2112_13793.nonzero_and_nonparallel_of_linearIndependent`: linearly independent
  families have nonzero, pairwise non-parallel vectors.
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq`: when
  `d₀ = n`, `IsUniqueTensorRankDecomp` holds if and only if `IsConditionU` holds.
- `Papers.arxiv_2112_13793.tensorRank_and_isUnique_iff_isConditionU_of_finrank_eq`: combined
  `tensorRank = n` and uniqueness equivalence when `d₀ = n`.
- `Papers.arxiv_2112_13793.isUniqueTensorRankDecomp_iff_isConditionU_three_of_finrank_eq`:
  three-space `(X, Y, Z)` specialization when `finrank K (span (range x)) = n`.

## Source correspondence

From `main.tex` (`arXiv:2112.13793v1`):
- Section 3, Statement 4 and proof (lines 410–437):
  `isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq`,
  `tensorRank_and_isUnique_iff_isConditionU_of_finrank_eq`,
  `isUniqueTensorRankDecomp_iff_isConditionU_three_of_finrank_eq`.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13793

open PiTensorProduct

section Helpers

/-- Any pure binary tensor `u ⊗ₜ[K] v` over a field `K` with `u ≠ 0` and `v ≠ 0` has binary
tensor rank `TensorProduct.tmulRank K M₁ M₂ (u ⊗ₜ[K] v) = 1`. -/
theorem tmulRank_tmul_eq_one_of_ne_zero {K M₁ M₂ : Type*} [Field K]
    [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂] [Module K M₂]
    {u : M₁} {v : M₂} (hu : u ≠ 0) (hv : v ≠ 0) :
    TensorProduct.tmulRank K M₁ M₂ (u ⊗ₜ[K] v) = 1 := by
  have hle : TensorProduct.tmulRank K M₁ M₂ (u ⊗ₜ[K] v) ≤ 1 :=
    TensorProduct.tmulRank_le_iff.mpr ⟨fun _ ↦ u, fun _ ↦ v, by simp⟩
  have hne0 : TensorProduct.tmulRank K M₁ M₂ (u ⊗ₜ[K] v) ≠ 0 := by
    intro h0
    rw [TensorProduct.tmulRank_eq_zero_iff] at h0
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hu
    have hev := congrArg (fun T ↦ TensorProduct.dualEvalLeft K M₁ M₂ T φ) h0
    rw [TensorProduct.dualEvalLeft_tmul, hφ, one_smul] at hev
    have hev0 : TensorProduct.dualEvalLeft K M₁ M₂ 0 φ = 0 := by
      rw [TensorProduct.dualEvalLeft_def]
      simp
    exact hv (hev.trans hev0)
  omega

/-- Every `K`-linearly independent family `u : Fin n → V` consists of nonzero, pairwise
non-parallel vectors. -/
theorem nonzero_and_nonparallel_of_linearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} {u : Fin n → V} (hli : LinearIndependent K u) :
    (∀ i, u i ≠ 0) ∧ ∀ i j, i ≠ j → u i ∉ Submodule.span K {u j} := by
  refine ⟨fun i ↦ hli.ne_zero i, fun i j hij hmem ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  let coeff : Fin n → K := fun k ↦ if k = j then c else if k = i then -1 else 0
  have hsum : ∑ k : Fin n, coeff k • u k = 0 := by
    have hsplit : ∑ k : Fin n, coeff k • u k = c • u j + (-1 : K) • u i := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ coeff k • u k) (Finset.mem_univ j)]
      simp only [coeff, ↓reduceIte]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro k hk hki
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [hkj, hki]
      · intro hi_not
        exact False.elim (hi_not (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))
    rw [hsplit, hc, neg_one_smul, add_neg_cancel]
  have hci := Fintype.linearIndependent_iff.mp hli coeff hsum i
  simp only [coeff, hij, ↓reduceIte] at hci
  exact one_ne_zero (neg_eq_zero.mp hci)

private noncomputable def insertSlot0 {K : Type*} [CommSemiring K]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]
    (v₀ : V 0) : V 1 ⊗[K] V 2 →ₗ[K] ⨂[K] j : Fin 3, V j :=
  (finConsEquiv K V).toLinearMap ∘ₗ
    TensorProduct.mk K (V 0) (⨂[K] i : Fin 2, V i.succ) v₀ ∘ₗ
    (finTwoEquiv K (fun i : Fin 2 ↦ V i.succ)).symm.toLinearMap

private lemma insertSlot0_tprod {K : Type*} [CommSemiring K]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]
    (v : ∀ j : Fin 3, V j) :
    insertSlot0 (K := K) (v 0) (v 1 ⊗ₜ[K] v 2) = ⨂ₜ[K] j, v j := by
  have htwo : (finTwoEquiv K (fun i : Fin 2 ↦ V i.succ)).symm (v 1 ⊗ₜ[K] v 2) =
      ⨂ₜ[K] i : Fin 2, v i.succ :=
    (finTwoEquiv K (fun i : Fin 2 ↦ V i.succ)).symm_apply_eq.mpr
      (finTwoEquiv_tprod (fun i ↦ v i.succ)).symm
  have hcons : (finConsEquiv K V).symm (⨂ₜ[K] j, v j) =
      v 0 ⊗ₜ[K] (⨂ₜ[K] i : Fin 2, v i.succ) := by
    rw [finConsEquiv_symm_tprod]
    rfl
  dsimp only [insertSlot0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [htwo, TensorProduct.mk_apply, ← hcons, LinearEquiv.apply_symm_apply]

private lemma insertSlot0_tmul_tuple {K : Type*} [CommSemiring K]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]
    (v₀ : V 0) (v₁ : V 1) (v₂ : V 2) :
    insertSlot0 (K := K) v₀ (v₁ ⊗ₜ[K] v₂) =
      ⨂ₜ[K] j : Fin 3, match j with | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => v₁ | ⟨2, _⟩ => v₂ :=
  insertSlot0_tprod (K := K) (V := V)
    (fun j : Fin 3 ↦ match j with | ⟨0, _⟩ => v₀ | ⟨1, _⟩ => v₁ | ⟨2, _⟩ => v₂)

private lemma insertSlot0_sub_left {K : Type*} [CommRing K]
    {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    (u₀ w₀ : V 0) (T : V 1 ⊗[K] V 2) :
    insertSlot0 (K := K) (V := V) (u₀ - w₀) T =
      insertSlot0 (K := K) (V := V) u₀ T - insertSlot0 (K := K) (V := V) w₀ T := by
  dsimp only [insertSlot0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← map_sub]
  congr 1
  exact TensorProduct.sub_tmul u₀ w₀ _

private lemma insertSlot0_smul_left {K : Type*} [CommSemiring K]
    {V : Fin 3 → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]
    (c : K) (v₀ : V 0) (T : V 1 ⊗[K] V 2) :
    insertSlot0 (K := K) (V := V) (c • v₀) T =
      c • insertSlot0 (K := K) (V := V) v₀ T := by
  dsimp only [insertSlot0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [← map_smul, TensorProduct.mk_apply, TensorProduct.mk_apply, TensorProduct.smul_tmul']

private lemma ne_zero_of_tprod_ne_zero {K : Type*} [CommSemiring K] {ι : Type*}
    {V : ι → Type*} [∀ j, AddCommMonoid (V j)] [∀ j, Module K (V j)]
    {v : ∀ j, V j} (hv : (⨂ₜ[K] j, v j) ≠ 0) (j : ι) : v j ≠ 0 := fun hj ↦ by
  classical
  apply hv
  have hupd : v = Function.update v j 0 := funext fun i ↦ by
    by_cases hi : i = j
    · subst hi; simp [hj]
    · simp [hi]
  exact (congrArg (PiTensorProduct.tprod K) hupd).trans
    ((PiTensorProduct.tprod K).map_update_zero v j)

end Helpers

section Criterion

universe v

private lemma two_le_tmulRank_of_isUnique_of_linearIndependent {K : Type*} [Field K]
    {n : ℕ} {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hli : LinearIndependent K (fun a ↦ x a 0))
    (huniq : IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] j, x a j))
    (α : Fin n → K) (h2 : 2 ≤ {a : Fin n | α a ≠ 0}.ncard) :
    2 ≤ TensorProduct.tmulRank K (V 1) (V 2) (∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2)) := by
  obtain ⟨hx0, hx_np⟩ := nonzero_and_nonparallel_of_linearIndependent hli
  have hx_nz : ∀ a j, x a j ≠ 0 := fun a ↦ by
    have ha := (isUniqueTensorRankDecomp_iff.mp huniq).1 a
    rw [puncturedSegreCone_eq_diff_zero] at ha
    exact ne_zero_of_tprod_ne_zero ha.2
  have hrank : tensorRank K V (∑ a : Fin n, ⨂ₜ[K] j, x a j) = n := by
    simpa using huniq.tensorRank_eq_card
  set S : Set (Fin n) := {a : Fin n | α a ≠ 0}
  by_contra! hlt
  have hle1 : TensorProduct.tmulRank K (V 1) (V 2)
      (∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2)) ≤ 1 := by omega
  obtain ⟨u, v, huv⟩ := TensorProduct.tmulRank_le_iff.mp hle1
  let y : V 1 := u 0
  let z : V 2 := v 0
  have hyz : ∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2) = y ⊗ₜ[K] z := by
    simpa [y, z, Fin.sum_univ_one] using huv.symm
  obtain ⟨a₁, ha₁⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have hex_a₂ : ∃ a₂ : Fin n, a₂ ≠ a₁ ∧ α a₂ ≠ 0 := by
    by_contra! hall
    have hsub : S ⊆ {a₁} := fun a ha ↦ by
      by_contra hne
      exact ha (hall a hne)
    have hle := (Set.ncard_le_ncard hsub (Set.finite_singleton a₁)).trans_eq
      (Set.ncard_singleton a₁)
    omega
  obtain ⟨a₂, ha₂_ne, ha₂⟩ := hex_a₂
  have h_x1_tmul : x a₁ 1 ⊗ₜ[K] x a₁ 2 =
      (α a₁)⁻¹ • (y ⊗ₜ[K] z) -
        ∑ a ∈ Finset.univ.erase a₁, ((α a₁)⁻¹ * α a) • (x a 1 ⊗ₜ[K] x a 2) := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun a : Fin n ↦ α a • (x a 1 ⊗ₜ[K] x a 2)) (Finset.mem_univ a₁)
    rw [hyz] at hsplit
    have h1 : α a₁ • (x a₁ 1 ⊗ₜ[K] x a₁ 2) =
        y ⊗ₜ[K] z - ∑ a ∈ Finset.univ.erase a₁, α a • (x a 1 ⊗ₜ[K] x a 2) :=
      eq_sub_of_add_eq hsplit
    have h2' := congrArg ((α a₁)⁻¹ • ·) h1
    rw [smul_smul, inv_mul_cancel₀ ha₁, one_smul, smul_sub, Finset.smul_sum] at h2'
    refine h2'.trans ?_
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ smul_smul _ _ _
  have h_ins_x1 : insertSlot0 (K := K) (V := V) (x a₁ 0) (x a₁ 1 ⊗ₜ[K] x a₁ 2) =
      ⨂ₜ[K] j, x a₁ j := insertSlot0_tprod (K := K) (x a₁)
  have h_ins_rhs : (⨂ₜ[K] j, x a₁ j) =
      insertSlot0 (K := K) (V := V) ((α a₁)⁻¹ • x a₁ 0) (y ⊗ₜ[K] z) -
        ∑ a ∈ Finset.univ.erase a₁,
          insertSlot0 (K := K) (V := V) (((α a₁)⁻¹ * α a) • x a₁ 0)
            (x a 1 ⊗ₜ[K] x a 2) := by
    rw [← h_ins_x1, h_x1_tmul, map_sub, map_sum, map_smul, ← insertSlot0_smul_left]
    congr 1
    exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, ← insertSlot0_smul_left]
  let w0 : Fin n → V 0 := fun a ↦ x a 0 - ((α a₁)⁻¹ * α a) • x a₁ 0
  have hw0_nz : ∀ a ∈ Finset.univ.erase a₁, w0 a ≠ 0 := fun a ha hzero ↦ by
    have hne : a ≠ a₁ := (Finset.mem_erase.mp ha).1
    apply hx_np a a₁ hne
    exact Submodule.mem_span_singleton.mpr ⟨(α a₁)⁻¹ * α a, (sub_eq_zero.mp hzero).symm⟩
  have h_sum_eq : ∑ a : Fin n, (⨂ₜ[K] j, x a j) =
      insertSlot0 (K := K) (V := V) ((α a₁)⁻¹ • x a₁ 0) (y ⊗ₜ[K] z) +
        ∑ a ∈ Finset.univ.erase a₁,
          ⨂ₜ[K] j : Fin 3,
            match j with | ⟨0, _⟩ => w0 a | ⟨1, _⟩ => x a 1 | ⟨2, _⟩ => x a 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun a : Fin n ↦ ⨂ₜ[K] j, x a j)
      (Finset.mem_univ a₁), h_ins_rhs, sub_add_eq_add_sub, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← insertSlot0_tprod (K := K) (x a), ← insertSlot0_sub_left,
      ← insertSlot0_tmul_tuple (K := K) (V := V)]
  by_cases hyz0 : y ⊗ₜ[K] z = 0
  · rw [hyz0, map_zero, zero_add] at h_sum_eq
    let e : Fin (n - 1) ≃ Finset.univ.erase a₁ :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let f : Fin (n - 1) → ∀ j : Fin 3, V j := fun b j ↦
      match j with
      | ⟨0, _⟩ => w0 (e b).1
      | ⟨1, _⟩ => x (e b).1 1
      | ⟨2, _⟩ => x (e b).1 2
    have hf_sum : ∑ b : Fin (n - 1), (⨂ₜ[K] j, f b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j) := by
      rw [h_sum_eq, ← Finset.sum_coe_sort (Finset.univ.erase a₁), ← e.sum_comp]
    have hle_rank : tensorRank K V (∑ a : Fin n, ⨂ₜ[K] j, x a j) ≤ n - 1 :=
      tensorRank_le_iff.mpr ⟨f, hf_sum⟩
    have hnpos : 0 < n := Fin.pos a₁
    omega
  · have hy0 : y ≠ 0 := fun h ↦ hyz0 (by simp [h])
    have hz0 : z ≠ 0 := fun h ↦ hyz0 (by simp [h])
    let w : Fin n → ∀ j : Fin 3, V j := fun a j ↦
      if a = a₁ then
        match j with | ⟨0, _⟩ => (α a₁)⁻¹ • x a₁ 0 | ⟨1, _⟩ => y | ⟨2, _⟩ => z
      else
        match j with | ⟨0, _⟩ => w0 a | ⟨1, _⟩ => x a 1 | ⟨2, _⟩ => x a 2
    have hw_nz : ∀ a, w a ∈ NonzeroFactors V := fun a j ↦ by
      by_cases ha : a = a₁
      · fin_cases j <;> simp only [w, ha, ↓reduceIte]
        · exact smul_ne_zero (inv_ne_zero ha₁) (hx0 a₁)
        · exact hy0
        · exact hz0
      · have ha_er : a ∈ Finset.univ.erase a₁ := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
        fin_cases j <;> simp only [w, ha, ↓reduceIte]
        · exact hw0_nz a ha_er
        · exact hx_nz a 1
        · exact hx_nz a 2
    have hw_sum : ∑ b : Fin n, (⨂ₜ[K] j, w b j) = ∑ a : Fin n, (⨂ₜ[K] j, x a j) := by
      rw [h_sum_eq, ← Finset.add_sum_erase Finset.univ (fun b : Fin n ↦ ⨂ₜ[K] j, w b j)
        (Finset.mem_univ a₁)]
      congr 1
      · have hwa1 : (⨂ₜ[K] j, w a₁ j) =
            insertSlot0 (K := K) (V := V) ((α a₁)⁻¹ • x a₁ 0) (y ⊗ₜ[K] z) := by
          rw [insertSlot0_tmul_tuple (K := K) (V := V)]
          congr 1
          ext j
          fin_cases j <;> simp [w]
        exact hwa1
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hne : a ≠ a₁ := (Finset.mem_erase.mp ha).1
        congr 1
        ext j
        fin_cases j <;> simp [w, hne]
    obtain ⟨σ, hσ⟩ := (isUniqueTensorRankDecomp_iff.mp huniq).2 n
      (fun b ↦ ⨂ₜ[K] j, w b j) (by simp)
      (fun b ↦ mem_puncturedSegreCone_iff.mpr ⟨w b, hw_nz b, rfl⟩) hw_sum
    have hsegre := (tprod_eq_tprod_iff_segreScaleEquiv (hw_nz a₂)).mp (hσ a₂)
    rcases hsegre with ⟨μ, _, hμ⟩
    have hμ0 : w a₂ 0 = μ 0 • x (σ a₂) 0 := hμ 0
    have hw_a2_0 : w a₂ 0 = x a₂ 0 - ((α a₁)⁻¹ * α a₂) • x a₁ 0 := by
      simp [w, w0, ha₂_ne]
    rw [hw_a2_0] at hμ0
    classical
    let coeff : Fin n → K :=
      Pi.single a₂ (1 : K) - Pi.single a₁ ((α a₁)⁻¹ * α a₂) - Pi.single (σ a₂) (μ 0)
    have hlin : ∑ k : Fin n, coeff k • x k 0 = 0 := by
      simp only [coeff, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply,
        ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_smul]
      rw [← hμ0, sub_self]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli coeff hlin
    by_cases hσ_eq : σ a₂ = a₁
    · have hc2 := hcoeff0 a₂
      simp only [coeff, Pi.sub_apply, Pi.single_apply, ↓reduceIte, ha₂_ne, hσ_eq,
        sub_zero] at hc2
      exact one_ne_zero hc2
    · have hc1 := hcoeff0 a₁
      simp only [coeff, Pi.sub_apply, Pi.single_apply, ha₂_ne.symm, ↓reduceIte,
        Ne.symm hσ_eq, zero_sub, sub_zero, neg_eq_zero, mul_eq_zero, inv_eq_zero] at hc1
      exact hc1.elim ha₁ ha₂

/-- If the mode-`0` factors `x · 0` span an `n`-dimensional subspace (`d₀ = n`), then
`∑ a, ⨂ₜ[K] j, x a j` has a unique tensor rank decomposition if and only if `x` satisfies
`IsConditionU`. -/
theorem isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq {K : Type*} [Field K]
    {n : ℕ} {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hd : Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) = n) :
    IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] j, x a j) ↔ IsConditionU K V x := by
  have hli : LinearIndependent K (fun a ↦ x a 0) :=
    linearIndependent_iff_card_eq_finrank_span.mpr (by simpa [Set.finrank] using hd.symm)
  obtain ⟨hx0, hx_np⟩ := nonzero_and_nonparallel_of_linearIndependent hli
  refine ⟨fun huniq ↦ ?_, fun hU ↦ isUniqueTensorRankDecomp_of_isConditionU hx0 hx_np hU⟩
  rw [isConditionU_iff]
  have hx_nz : ∀ a j, x a j ≠ 0 := fun a ↦ by
    have ha := (isUniqueTensorRankDecomp_iff.mp huniq).1 a
    rw [puncturedSegreCone_eq_diff_zero] at ha
    exact ne_zero_of_tprod_ne_zero ha.2
  intro α
  rw [hd, Nat.sub_self, zero_add]
  let S : Set (Fin n) := {a : Fin n | α a ≠ 0}
  by_cases h0 : S.ncard = 0
  · rw [h0, min_eq_left (Nat.zero_le 2)]
    exact Nat.zero_le _
  · by_cases h1 : S.ncard = 1
    · rw [h1, min_eq_left (by omega : 1 ≤ 2)]
      obtain ⟨a₀, ha₀_mem⟩ := Set.nonempty_of_ncard_ne_zero h0
      have hS_eq : S = {a₀} := by
        rcases Set.ncard_eq_one.mp h1 with ⟨a, ha⟩
        have hmem : a₀ ∈ ({a} : Set (Fin n)) := ha ▸ ha₀_mem
        rw [Set.mem_singleton_iff.mp hmem]
        exact ha
      have hsum : ∑ a : Fin n, α a • (x a 1 ⊗ₜ[K] x a 2) =
          (α a₀ • x a₀ 1) ⊗ₜ[K] x a₀ 2 := by
        rw [Finset.sum_eq_single a₀]
        · exact (TensorProduct.smul_tmul' (α a₀) (x a₀ 1) (x a₀ 2)).symm
        · intro b _ hba
          have hb_not : b ∉ S := by rw [hS_eq]; exact hba
          have hαb : α b = 0 := not_not.mp hb_not
          simp [hαb]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ a₀))
      rw [hsum, tmulRank_tmul_eq_one_of_ne_zero (smul_ne_zero ha₀_mem (hx_nz a₀ 1)) (hx_nz a₀ 2)]
    · have h2 : 2 ≤ S.ncard := by omega
      rw [min_eq_right h2]
      exact two_le_tmulRank_of_isUnique_of_linearIndependent hli huniq α h2

/-- Combined rank-and-uniqueness equivalence when `d₀ = n`: `tensorRank = n` and
`IsUniqueTensorRankDecomp` hold together if and only if `x` satisfies `IsConditionU`. -/
theorem tensorRank_and_isUnique_iff_isConditionU_of_finrank_eq {K : Type*} [Field K]
    {n : ℕ} {V : Fin 3 → Type*} [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]
    {x : Fin n → ∀ j : Fin 3, V j}
    (hd : Module.finrank K (Submodule.span K (Set.range fun a ↦ x a 0)) = n) :
    (tensorRank K V (∑ a : Fin n, ⨂ₜ[K] j, x a j) = n ∧
      IsUniqueTensorRankDecomp K (fun a ↦ ⨂ₜ[K] j, x a j)) ↔ IsConditionU K V x := by
  rw [← isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq hd]
  exact ⟨fun h ↦ h.2, fun huniq ↦ ⟨by simpa using huniq.tensorRank_eq_card, huniq⟩⟩

/-- Three-space specialization of `isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq` when
`Module.finrank K (Submodule.span K (Set.range x)) = n`. -/
theorem isUniqueTensorRankDecomp_iff_isConditionU_three_of_finrank_eq {K : Type*} [Field K]
    {n : ℕ} {X Y Z : Type v} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {x : Fin n → X} {y : Fin n → Y} {z : Fin n → Z}
    (hd : Module.finrank K (Submodule.span K (Set.range x)) = n) :
    IsUniqueTensorRankDecomp K (V := triFamily X Y Z)
      (fun i ↦ ⨂ₜ[K] j, triTuple (x i) (y i) (z i) j) ↔
      ∀ α : Fin n → K,
        min {a : Fin n | α a ≠ 0}.ncard 2 ≤
          TensorProduct.tmulRank K Y Z (∑ a : Fin n, α a • (y a ⊗ₜ[K] z a)) := by
  have hiff := isUniqueTensorRankDecomp_iff_isConditionU_of_finrank_eq (K := K)
    (V := triFamily X Y Z) (x := fun i ↦ triTuple (x i) (y i) (z i)) hd
  rw [hiff, isConditionU_iff]
  change (∀ α : Fin n → K,
    min {a : Fin n | α a ≠ 0}.ncard (n - Module.finrank K (Submodule.span K (Set.range x)) + 2) ≤
      TensorProduct.tmulRank K Y Z (∑ a : Fin n, α a • (y a ⊗ₜ[K] z a))) ↔ _
  rw [hd, Nat.sub_self, zero_add]

end Criterion

end Papers.arxiv_2112_13793
