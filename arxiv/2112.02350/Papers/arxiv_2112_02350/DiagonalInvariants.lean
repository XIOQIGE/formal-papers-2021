module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Invertibility properties
   of operator matrices on Hilbert spaces", arXiv:2112.02350, https://arxiv.org/abs/2112.02350,
   DOI: https://doi.org/10.1007/s43036-023-00268-8. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Papers.arxiv_2112_02350.Defs

/-!
# Diagonal Operator Matrices, Conjugation Invariants, and Finite-Index Helpers

This module provides shared building blocks used across Section 2 of Nikola Sarajlija,
*Invertibility properties of operator matrices on Hilbert spaces* (`arXiv:2112.02350`), valid
for arbitrary (not necessarily separable) complex Hilbert spaces (Remarks `\label{VAZISVUDA}` and
`\label{VAZISVUDA2}`):

1. **Conjugation and binary product invariants (`conj_invariants`, `prodMap_invariants`)** and the
   top-row $L^2$ direct-sum splitting `piLpConsEquiv` together with `tailEntries` and `topRowMap`.
2. **Diagonal $A = 0$ operator matrices (`upperTriangularOp D (zeroEntries H)`)**:
   exact additivity of `nullity` and `deficiency`, preservation of closed range,
   `IsUpperSemiFredholm`, `IsLowerSemiFredholm`, `IsFredholm`, `IsUpperSemiWeyl`, and
   `IsLowerSemiWeyl`.
3. **Finite-index extrema and `ℕ∞` finiteness helpers** shared across the Fredholm and Weyl
   characterization modules.

## Main declarations

- `Papers.arxiv_2112_02350.conj_invariants`, `Papers.arxiv_2112_02350.prodMap_invariants`
- `Papers.arxiv_2112_02350.piLpConsEquiv`, `Papers.arxiv_2112_02350.tailEntries`,
  `Papers.arxiv_2112_02350.topRowMap`,
  `Papers.arxiv_2112_02350.piLpConsEquiv_upperTriangularOp_symm`
- `Papers.arxiv_2112_02350.nullity_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.deficiency_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isClosed_range_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isUpperSemiFredholm_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isLowerSemiFredholm_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isFredholm_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isUpperSemiWeyl_upperTriangularOp_zero`,
  `Papers.arxiv_2112_02350.isLowerSemiWeyl_upperTriangularOp_zero`
- `Papers.arxiv_2112_02350.exists_min_fin`, `Papers.arxiv_2112_02350.exists_max_fin`,
  `Papers.arxiv_2112_02350.fin_eq_zero_of_val_eq_zero`,
  `Papers.arxiv_2112_02350.fin_eq_zero_of_not_pos`,
  `Papers.arxiv_2112_02350.fin_eq_last_of_not_lt`, `Papers.arxiv_2112_02350.cast_pred_fin`,
  `Papers.arxiv_2112_02350.finset_sum_enat_lt_top_iff`
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule Topology
open scoped ENNReal InnerProductSpace

noncomputable section

universe u

/-! ### 1. Binary Product Operator Invariants and Top-Row `PiLp 2` Splitting -/

section ProdMapAndConsSplit

/-- Invariance of `nullity`, `deficiency`, closed range, semi-Fredholmness, Fredholmness,
`extendedIndex`, and `index` under topological linear conjugation `e : X ≃L[ℂ] Y`. -/
theorem conj_invariants {X Y : Type u}
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : X ≃L[ℂ] Y) {T : X →L[ℂ] X} {S : Y →L[ℂ] Y}
    (h : ∀ x : X, e (T x) = S (e x)) :
    T.nullity = S.nullity ∧
      T.deficiency = S.deficiency ∧
      (IsClosed (T.range : Set X) ↔ IsClosed (S.range : Set Y)) ∧
      (T.IsUpperSemiFredholm ↔ S.IsUpperSemiFredholm) ∧
      (T.IsLowerSemiFredholm ↔ S.IsLowerSemiFredholm) ∧
      (T.IsFredholm ↔ S.IsFredholm) ∧
      (T.extendedIndex = S.extendedIndex) ∧
      (T.IsFredholm → T.index = S.index) := by
  have heq : S = ((e : X →L[ℂ] Y).comp T).comp (e.symm : Y →L[ℂ] X) := by
    ext y
    simpa using (h (e.symm y)).symm
  have hnul : T.nullity = S.nullity := by
    rw [heq, nullity_comp_equiv, nullity_equiv_comp]
  have hdef : T.deficiency = S.deficiency := by
    rw [heq, deficiency_comp_equiv, deficiency_equiv_comp]
  have hcl : IsClosed (T.range : Set X) ↔ IsClosed (S.range : Set Y) := by
    refine ⟨fun hT ↦ ?_, fun hS ↦ ?_⟩
    · have hr : (S.range : Set Y) = (e.symm : Y → X) ⁻¹' (T.range : Set X) := by
        ext y
        simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range, coe_coe, heq, comp_apply,
          ContinuousLinearEquiv.coe_coe]
        exact ⟨fun ⟨z, hz⟩ ↦ ⟨e.symm z, e.injective (by simpa using hz)⟩,
          fun ⟨x, hx⟩ ↦ ⟨e x, by simp [hx]⟩⟩
      rw [hr]
      exact hT.preimage e.symm.continuous
    · have hr : (T.range : Set X) = (e : X → Y) ⁻¹' (S.range : Set Y) := by
        ext x
        simp only [Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_range, coe_coe]
        exact ⟨fun ⟨z, hz⟩ ↦ ⟨e z, by rw [← h z, hz]⟩,
          fun ⟨w, hw⟩ ↦ ⟨e.symm w, e.injective (by rw [h, e.apply_symm_apply, hw])⟩⟩
      rw [hr]
      exact hS.preimage e.continuous
  have hup : T.IsUpperSemiFredholm ↔ S.IsUpperSemiFredholm :=
    ⟨fun hT ↦ heq ▸ (hT.equiv_comp e).comp_equiv e.symm, fun hS ↦ by
      have hT_eq : T = ((e.symm : Y →L[ℂ] X).comp S).comp (e : X →L[ℂ] Y) := by
        ext x; exact e.injective (by simp [h x])
      exact hT_eq ▸ (hS.equiv_comp e.symm).comp_equiv e⟩
  have hlow : T.IsLowerSemiFredholm ↔ S.IsLowerSemiFredholm :=
    ⟨fun hT ↦ heq ▸ (hT.equiv_comp e).comp_equiv e.symm, fun hS ↦ by
      have hT_eq : T = ((e.symm : Y →L[ℂ] X).comp S).comp (e : X →L[ℂ] Y) := by
        ext x; exact e.injective (by simp [h x])
      exact hT_eq ▸ (hS.equiv_comp e.symm).comp_equiv e⟩
  have hfred : T.IsFredholm ↔ S.IsFredholm := by
    rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm,
      isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm, hup, hlow]
  have hext : T.extendedIndex = S.extendedIndex := by
    rw [heq, extendedIndex_comp_equiv, extendedIndex_equiv_comp]
  have hidx (hTf : T.IsFredholm) : T.index = S.index := by
    have hSf : S.IsFredholm := hfred.mp hTf
    have h1 := hext
    rw [extendedIndex_of_isFredholm hTf, extendedIndex_of_isFredholm hSf] at h1
    exact_mod_cast h1
  exact ⟨hnul, hdef, hcl, hup, hlow, hfred, hext, hidx⟩

/-- Additivity and stability of `nullity`, `deficiency`, closed range, semi-Fredholmness,
Fredholmness, and `index` for the binary Cartesian product operator `S₁.prodMap S₂`. -/
theorem prodMap_invariants {X₁ X₂ : Type u}
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    (S₁ : X₁ →L[ℂ] X₁) (S₂ : X₂ →L[ℂ] X₂) :
    (S₁.prodMap S₂).nullity = S₁.nullity + S₂.nullity ∧
      (S₁.prodMap S₂).deficiency = S₁.deficiency + S₂.deficiency ∧
      (IsClosed ((S₁.prodMap S₂).range : Set (X₁ × X₂)) ↔
        IsClosed (S₁.range : Set X₁) ∧ IsClosed (S₂.range : Set X₂)) ∧
      ((S₁.prodMap S₂).IsUpperSemiFredholm ↔
        S₁.IsUpperSemiFredholm ∧ S₂.IsUpperSemiFredholm) ∧
      ((S₁.prodMap S₂).IsLowerSemiFredholm ↔
        S₁.IsLowerSemiFredholm ∧ S₂.IsLowerSemiFredholm) ∧
      ((S₁.prodMap S₂).IsFredholm ↔ S₁.IsFredholm ∧ S₂.IsFredholm) ∧
      (S₁.IsFredholm → S₂.IsFredholm → (S₁.prodMap S₂).index = S₁.index + S₂.index) := by
  let P := S₁.prodMap S₂
  let eK : P.ker ≃ₗ[ℂ] S₁.ker × S₂.ker :=
    { toFun := fun x ↦
        (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun p ↦ ⟨(p.1.1, p.2.1), Prod.ext p.1.2 p.2.2⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun p ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }
  have hrange_mem (y : X₁ × X₂) : y ∈ P.range ↔ y.1 ∈ S₁.range ∧ y.2 ∈ S₂.range := by
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x.1, congrArg Prod.fst hx⟩, ⟨x.2, congrArg Prod.snd hx⟩⟩,
      fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ ⟨(x₁, x₂), Prod.ext hx₁ hx₂⟩⟩
  let qMap : (X₁ × X₂) →ₗ[ℂ] (X₁ ⧸ S₁.range) × (X₂ ⧸ S₂.range) :=
    (S₁.range.mkQ.comp (LinearMap.fst ℂ X₁ X₂)).prod (S₂.range.mkQ.comp (LinearMap.snd ℂ X₁ X₂))
  have hle : P.range ≤ LinearMap.ker qMap := fun y hy ↦ by
    rcases (hrange_mem y).mp hy with ⟨hy₁, hy₂⟩
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr hy₁)
      ((Submodule.Quotient.mk_eq_zero _).mpr hy₂)
  let fQ := P.range.liftQ qMap hle
  let eC : ((X₁ × X₂) ⧸ P.range) ≃ₗ[ℂ] (X₁ ⧸ S₁.range) × (X₂ ⧸ S₂.range) :=
    LinearEquiv.ofBijective fQ
      ⟨fun a b hab ↦ by
        obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective P.range a
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective P.range b
        rw [← sub_eq_zero, ← map_sub, ← Submodule.Quotient.mk_sub] at hab
        have h1 : (y₁ - y₂).1 ∈ S₁.range :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hab)
        have h2 : (y₁ - y₂).2 ∈ S₂.range :=
          (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hab)
        have hmem : y₁ - y₂ ∈ P.range := (hrange_mem _).mpr ⟨h1, h2⟩
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        exact hmem,
      fun ⟨q₁, q₂⟩ ↦ by
        obtain ⟨y₁, rfl⟩ := Submodule.Quotient.mk_surjective S₁.range q₁
        obtain ⟨y₂, rfl⟩ := Submodule.Quotient.mk_surjective S₂.range q₂
        exact ⟨Submodule.Quotient.mk (y₁, y₂), rfl⟩⟩
  have hnul : P.nullity = S₁.nullity + S₂.nullity := by
    rw [nullity_def, nullity_def, nullity_def, LinearMap.nullity_def, LinearMap.nullity_def,
      LinearMap.nullity_def, eK.rank_eq, rank_prod, map_add]
    simp only [Cardinal.lift_id]
  have hdef : P.deficiency = S₁.deficiency + S₂.deficiency := by
    rw [deficiency_def, deficiency_def, deficiency_def, LinearMap.deficiency_def,
      LinearMap.deficiency_def, LinearMap.deficiency_def, eC.rank_eq, rank_prod, map_add]
    simp only [Cardinal.lift_id]
  have hclosed : IsClosed (P.range : Set (X₁ × X₂)) ↔
      IsClosed (S₁.range : Set X₁) ∧ IsClosed (S₂.range : Set X₂) := by
    refine ⟨fun hcl ↦ ⟨?_, ?_⟩, fun ⟨hcl₁, hcl₂⟩ ↦ ?_⟩
    · have h1 : (S₁.range : Set X₁) = (fun x₁ : X₁ ↦ (x₁, (0 : X₂))) ⁻¹' (P.range : Set _) := by
        ext x₁
        simp [hrange_mem, zero_mem]
      rw [h1]
      exact hcl.preimage (continuous_id.prodMk continuous_const)
    · have h2 : (S₂.range : Set X₂) = (fun x₂ : X₂ ↦ ((0 : X₁), x₂)) ⁻¹' (P.range : Set _) := by
        ext x₂
        simp [hrange_mem, zero_mem]
      rw [h2]
      exact hcl.preimage (continuous_const.prodMk continuous_id)
    · have hprod : (P.range : Set (X₁ × X₂)) = (S₁.range : Set X₁) ×ˢ (S₂.range : Set X₂) := by
        ext y
        exact hrange_mem y
      rw [hprod]
      exact hcl₁.prod hcl₂
  have hker_fd : FiniteDimensional ℂ P.ker ↔
      FiniteDimensional ℂ S₁.ker ∧ FiniteDimensional ℂ S₂.ker := by
    rw [← nullity_lt_top_iff P, ← nullity_lt_top_iff S₁, ← nullity_lt_top_iff S₂, hnul,
      ENat.add_lt_top]
  have hcoker_fd : P.range.CoFG ↔ S₁.range.CoFG ∧ S₂.range.CoFG := by
    rw [← deficiency_lt_top_iff P, ← deficiency_lt_top_iff S₁, ← deficiency_lt_top_iff S₂, hdef,
      ENat.add_lt_top]
  have hup : P.IsUpperSemiFredholm ↔ S₁.IsUpperSemiFredholm ∧ S₂.IsUpperSemiFredholm := by
    rw [isUpperSemiFredholm_iff_isClosed_range_and_finite_ker P,
      isUpperSemiFredholm_iff_isClosed_range_and_finite_ker S₁,
      isUpperSemiFredholm_iff_isClosed_range_and_finite_ker S₂, hclosed, hker_fd]
    exact ⟨fun ⟨⟨c1, c2⟩, k1, k2⟩ ↦ ⟨⟨c1, k1⟩, ⟨c2, k2⟩⟩,
      fun ⟨⟨c1, k1⟩, ⟨c2, k2⟩⟩ ↦ ⟨⟨c1, c2⟩, k1, k2⟩⟩
  let ew := WithLp.prodContinuousLinearEquiv 2 ℂ X₁ X₂
  let P_lp : WithLp 2 (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂) :=
    (ew.symm : (X₁ × X₂) →L[ℂ] WithLp 2 (X₁ × X₂)).comp
      (P.comp (ew : WithLp 2 (X₁ × X₂) →L[ℂ] (X₁ × X₂)))
  have hc_lp := conj_invariants ew (T := P_lp) (S := P) fun _ ↦ ew.apply_symm_apply _
  have hlow : P.IsLowerSemiFredholm ↔ S₁.IsLowerSemiFredholm ∧ S₂.IsLowerSemiFredholm := by
    rw [← hc_lp.2.2.2.2.1, isLowerSemiFredholm_iff_cofg_range P_lp,
      ← deficiency_lt_top_iff P_lp, hc_lp.2.1, deficiency_lt_top_iff P,
      isLowerSemiFredholm_iff_cofg_range S₁, isLowerSemiFredholm_iff_cofg_range S₂, hcoker_fd]
  have hfred : P.IsFredholm ↔ S₁.IsFredholm ∧ S₂.IsFredholm := by
    rw [isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm P,
      isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm S₁,
      isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm S₂, hup, hlow]
    exact ⟨fun ⟨⟨u1, u2⟩, l1, l2⟩ ↦ ⟨⟨u1, l1⟩, ⟨u2, l2⟩⟩,
      fun ⟨⟨u1, l1⟩, ⟨u2, l2⟩⟩ ↦ ⟨⟨u1, u2⟩, l1, l2⟩⟩
  have hidx (h1 : S₁.IsFredholm) (h2 : S₂.IsFredholm) : P.index = S₁.index + S₂.index := by
    have := h1.isUpperSemiFredholm.finite_ker
    have := h2.isUpperSemiFredholm.finite_ker
    have : FiniteDimensional ℂ (X₁ ⧸ S₁.range) := h1.hasClosedFiniteCoker.finite_coker
    have : FiniteDimensional ℂ (X₂ ⧸ S₂.range) := h2.hasClosedFiniteCoker.finite_coker
    rw [index_eq_finrank_sub P, index_eq_finrank_sub S₁, index_eq_finrank_sub S₂, eK.finrank_eq,
      eC.finrank_eq, Module.finrank_prod, Module.finrank_prod]
    omega
  exact ⟨hnul, hdef, hclosed, hup, hlow, hfred, hidx⟩

/-- Continuous linear equivalence splitting off the `0`-th summand of `PiLp 2 H`. -/
def piLpConsEquiv {m : ℕ} (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] :
    PiLp 2 H ≃L[ℂ] H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ) :=
  let fwd : PiLp 2 H →L[ℂ] H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ) :=
    (PiLp.proj (p := 2) (β := H) 0).prod
      ((PiLp.continuousLinearEquiv 2 ℂ (fun i : Fin m ↦ H i.succ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin m ↦ PiLp.proj (p := 2) (β := H) i.succ))
  let bwd : H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ) →L[ℂ] PiLp 2 H :=
    (PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.fst ℂ _ _)
        (fun i : Fin m ↦
          (PiLp.proj (p := 2) (β := fun j : Fin m ↦ H j.succ) i).comp
            (ContinuousLinearMap.snd ℂ _ _))))
  ContinuousLinearEquiv.equivOfInverse fwd bwd
    (fun x ↦ PiLp.ext fun i ↦ by cases i using Fin.cases <;> rfl)
    (fun p ↦ Prod.ext rfl (PiLp.ext fun _ ↦ rfl))

/-- First coordinate of `piLpConsEquiv H x`. -/
@[simp]
theorem piLpConsEquiv_apply_fst {m : ℕ} (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] (x : PiLp 2 H) :
    (piLpConsEquiv H x).1 = x 0 := by
  unfold piLpConsEquiv
  rfl

/-- Second coordinate of `piLpConsEquiv H x` at `i : Fin m`. -/
@[simp]
theorem piLpConsEquiv_apply_snd {m : ℕ} (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] (x : PiLp 2 H) (i : Fin m) :
    (piLpConsEquiv H x).2 i = x i.succ := by
  unfold piLpConsEquiv
  rfl

/-- Zero coordinate of `(piLpConsEquiv H).symm p`. -/
@[simp]
theorem piLpConsEquiv_symm_zero {m : ℕ} (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (p : H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ)) :
    (piLpConsEquiv H).symm p 0 = p.1 := by
  unfold piLpConsEquiv
  rfl

/-- Successor coordinate of `(piLpConsEquiv H).symm p`. -/
@[simp]
theorem piLpConsEquiv_symm_succ {m : ℕ} (H : Fin (m + 1) → Type u)
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (p : H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ)) (i : Fin m) :
    (piLpConsEquiv H).symm p i.succ = p.2 i := by
  unfold piLpConsEquiv
  rfl

/-- Restriction of strictly upper-triangular entries `A` to indices `i.succ < j.succ`. -/
def tailEntries {m : ℕ} {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (A : UpperTriangularEntries H) :
    UpperTriangularEntries (fun i : Fin m ↦ H i.succ) :=
  fun i j hij ↦ A i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)

/-- Evaluation of `tailEntries` at `(i, j)`. -/
@[simp]
theorem tailEntries_apply {m : ℕ} {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (A : UpperTriangularEntries H) (i j : Fin m) (hij : i < j) :
    tailEntries A i j hij = A i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) := by
  unfold tailEntries
  rfl

/-- Top-row coupling operator `PiLp 2 (fun i : Fin m ↦ H i.succ) →L[ℂ] H 0` induced by `A`. -/
def topRowMap {m : ℕ} {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (A : UpperTriangularEntries H) :
    PiLp 2 (fun i : Fin m ↦ H i.succ) →L[ℂ] H 0 :=
  ∑ j : Fin m,
    (A 0 j.succ (Fin.succ_pos j)).comp
      (PiLp.proj (p := 2) (β := fun i : Fin m ↦ H i.succ) j)

/-- Evaluation of `topRowMap A` on a vector `y`. -/
@[simp]
theorem topRowMap_apply {m : ℕ} {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (A : UpperTriangularEntries H) (y : PiLp 2 (fun i : Fin m ↦ H i.succ)) :
    topRowMap A y = ∑ j : Fin m, A 0 j.succ (Fin.succ_pos j) (y j) := by
  unfold topRowMap
  rw [sum_apply]
  rfl

/-- Action of `upperTriangularOp D A` under conjugation by `piLpConsEquiv H`. -/
theorem piLpConsEquiv_upperTriangularOp_symm {m : ℕ} {H : Fin (m + 1) → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (D : ∀ i : Fin (m + 1), H i →L[ℂ] H i) (A : UpperTriangularEntries H)
    (p : H 0 × PiLp 2 (fun i : Fin m ↦ H i.succ)) :
    piLpConsEquiv H (upperTriangularOp D A ((piLpConsEquiv H).symm p)) =
      (D 0 p.1 + topRowMap A p.2,
        upperTriangularOp (fun i : Fin m ↦ D i.succ) (tailEntries A) p.2) := by
  refine Prod.ext ?_ (PiLp.ext fun i ↦ ?_)
  · rw [piLpConsEquiv_apply_fst, upperTriangularOp_apply, piLpConsEquiv_symm_zero,
      Fin.sum_univ_succ]
    simp only [lt_irrefl, ↓reduceDIte, zero_add, Fin.succ_pos, piLpConsEquiv_symm_succ,
      topRowMap_apply]
  · rw [piLpConsEquiv_apply_snd, upperTriangularOp_apply, upperTriangularOp_apply,
      piLpConsEquiv_symm_succ, Fin.sum_univ_succ]
    have hnot : ¬ i.succ < 0 := Fin.not_lt_zero i.succ
    simp only [hnot, ↓reduceDIte, zero_add]
    refine congrArg (D i.succ (p.2 i) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    by_cases hij : i < j
    · have hs : i.succ < j.succ := Fin.succ_lt_succ_iff.mpr hij
      simp [hij, hs, tailEntries_apply, piLpConsEquiv_symm_succ]
    · have hs : ¬ i.succ < j.succ := fun h ↦ hij (Fin.succ_lt_succ_iff.mp h)
      simp [hij, hs]

end ProdMapAndConsSplit

/-! ### 2. Diagonal $A = 0$ Operator Matrices (`upperTriangularOp D (zeroEntries H)`) -/

section DiagonalMatrix

private theorem upperTriangularOp_zero_invariants :
    ∀ (n : ℕ) {H : Fin n → Type u}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
      (D : ∀ i : Fin n, H i →L[ℂ] H i),
      (upperTriangularOp D (zeroEntries H)).nullity = ∑ i : Fin n, (D i).nullity ∧
        (upperTriangularOp D (zeroEntries H)).deficiency = ∑ i : Fin n, (D i).deficiency ∧
        ((∀ i, IsClosed ((D i).range : Set (H i))) →
          IsClosed ((upperTriangularOp D (zeroEntries H)).range : Set (PiLp 2 H))) ∧
        ((∀ i, (D i).IsUpperSemiFredholm) →
          (upperTriangularOp D (zeroEntries H)).IsUpperSemiFredholm) ∧
        ((∀ i, (D i).IsLowerSemiFredholm) →
          (upperTriangularOp D (zeroEntries H)).IsLowerSemiFredholm) ∧
        ((∀ i, (D i).IsFredholm) → (upperTriangularOp D (zeroEntries H)).IsFredholm)
  | 0, H, _, _, _, D => by
      have huniq : Subsingleton (PiLp 2 H) := inferInstance
      have hker0 : (upperTriangularOp D (zeroEntries H)).ker = ⊥ := Subsingleton.elim _ _
      have hran : (upperTriangularOp D (zeroEntries H)).range = ⊤ := Subsingleton.elim _ _
      have hnul0 : (upperTriangularOp D (zeroEntries H)).nullity = 0 :=
        ((upperTriangularOp D (zeroEntries H)).nullity_eq_zero_iff).mpr hker0
      have hdef0 : (upperTriangularOp D (zeroEntries H)).deficiency = 0 :=
        ((upperTriangularOp D (zeroEntries H)).deficiency_eq_zero_iff).mpr hran
      refine ⟨by simp [hnul0], by simp [hdef0],
        fun _ ↦ isClosed_discrete _,
        fun _ ↦ .of_isClosed_range_of_finite_ker _ (isClosed_discrete _) inferInstance,
        fun _ ↦
          (isLowerSemiFredholm_iff_cofg_range (upperTriangularOp D (zeroEntries H))).mpr
            inferInstance,
        fun _ ↦ .of_finite_ker_coker _ inferInstance inferInstance⟩
  | m + 1, H, _, _, _, D => by
      have ih := upperTriangularOp_zero_invariants m (fun i : Fin m ↦ D i.succ)
      have htail : tailEntries (zeroEntries H) = zeroEntries (fun i : Fin m ↦ H i.succ) := by
        funext i j hij; simp
      have htop : topRowMap (zeroEntries H) = 0 := by
        ext; simp
      let e := piLpConsEquiv H
      let S := (D 0).prodMap
        (upperTriangularOp (fun i : Fin m ↦ D i.succ) (zeroEntries (fun i : Fin m ↦ H i.succ)))
      have hconj : ∀ x : PiLp 2 H, e (upperTriangularOp D (zeroEntries H) x) = S (e x) := fun x ↦ by
        have h1 := piLpConsEquiv_upperTriangularOp_symm D (zeroEntries H) (e x)
        rw [e.symm_apply_apply, htail, htop, zero_apply, add_zero] at h1
        exact Prod.ext (congrArg Prod.fst h1) (congrArg Prod.snd h1)
      have hc := conj_invariants e hconj
      have hp := prodMap_invariants (D 0)
        (upperTriangularOp (fun i : Fin m ↦ D i.succ) (zeroEntries (fun i : Fin m ↦ H i.succ)))
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hc.1, hp.1, ih.1, Fin.sum_univ_succ]
      · rw [hc.2.1, hp.2.1, ih.2.1, Fin.sum_univ_succ]
      · intro hcl
        exact hc.2.2.1.mpr (hp.2.2.1.mpr ⟨hcl 0, ih.2.2.1 fun i ↦ hcl i.succ⟩)
      · intro hup
        exact hc.2.2.2.1.mpr (hp.2.2.2.1.mpr ⟨hup 0, ih.2.2.2.1 fun i ↦ hup i.succ⟩)
      · intro hlow
        exact hc.2.2.2.2.1.mpr (hp.2.2.2.2.1.mpr ⟨hlow 0, ih.2.2.2.2.1 fun i ↦ hlow i.succ⟩)
      · intro hfred
        exact hc.2.2.2.2.2.1.mpr (hp.2.2.2.2.2.1.mpr ⟨hfred 0, ih.2.2.2.2.2 fun i ↦ hfred i.succ⟩)

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- Additivity of nullity for the diagonal operator matrix `upperTriangularOp D (zeroEntries H)`. -/
theorem nullity_upperTriangularOp_zero (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (upperTriangularOp D (zeroEntries H)).nullity = ∑ i : Fin n, (D i).nullity :=
  (upperTriangularOp_zero_invariants n D).1

/-- Additivity of deficiency for the diagonal operator matrix
`upperTriangularOp D (zeroEntries H)`. -/
theorem deficiency_upperTriangularOp_zero (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (upperTriangularOp D (zeroEntries H)).deficiency = ∑ i : Fin n, (D i).deficiency :=
  (upperTriangularOp_zero_invariants n D).2.1

/-- Closed range of `upperTriangularOp D (zeroEntries H)` when every diagonal entry has closed
range. -/
theorem isClosed_range_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i))) :
    IsClosed ((upperTriangularOp D (zeroEntries H)).range : Set (PiLp 2 H)) :=
  (upperTriangularOp_zero_invariants n D).2.2.1 hclosed

/-- `upperTriangularOp D (zeroEntries H)` is upper semi-Fredholm when every `D i` is upper
semi-Fredholm. -/
theorem isUpperSemiFredholm_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hup : ∀ i, (D i).IsUpperSemiFredholm) :
    (upperTriangularOp D (zeroEntries H)).IsUpperSemiFredholm :=
  (upperTriangularOp_zero_invariants n D).2.2.2.1 hup

/-- `upperTriangularOp D (zeroEntries H)` is lower semi-Fredholm when every `D i` is lower
semi-Fredholm. -/
theorem isLowerSemiFredholm_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hlow : ∀ i, (D i).IsLowerSemiFredholm) :
    (upperTriangularOp D (zeroEntries H)).IsLowerSemiFredholm :=
  (upperTriangularOp_zero_invariants n D).2.2.2.2.1 hlow

/-- `upperTriangularOp D (zeroEntries H)` is Fredholm when every `D i` is Fredholm. -/
theorem isFredholm_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hfred : ∀ i, (D i).IsFredholm) :
    (upperTriangularOp D (zeroEntries H)).IsFredholm :=
  (upperTriangularOp_zero_invariants n D).2.2.2.2.2 hfred

/-- `upperTriangularOp D (zeroEntries H)` is upper semi-Weyl when every `D i` is upper
semi-Fredholm and `∑ i, (D i).nullity ≤ ∑ i, (D i).deficiency`. -/
theorem isUpperSemiWeyl_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hup : ∀ i, (D i).IsUpperSemiFredholm)
    (hle : (∑ i : Fin n, (D i).nullity) ≤ ∑ i : Fin n, (D i).deficiency) :
    (upperTriangularOp D (zeroEntries H)).IsUpperSemiWeyl := by
  rw [isUpperSemiWeyl_iff_nullity_le_deficiency, nullity_upperTriangularOp_zero,
    deficiency_upperTriangularOp_zero]
  exact ⟨isUpperSemiFredholm_upperTriangularOp_zero hup, hle⟩

/-- `upperTriangularOp D (zeroEntries H)` is lower semi-Weyl when every `D i` is lower
semi-Fredholm and `∑ i, (D i).deficiency ≤ ∑ i, (D i).nullity`. -/
theorem isLowerSemiWeyl_upperTriangularOp_zero {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hlow : ∀ i, (D i).IsLowerSemiFredholm)
    (hle : (∑ i : Fin n, (D i).deficiency) ≤ ∑ i : Fin n, (D i).nullity) :
    (upperTriangularOp D (zeroEntries H)).IsLowerSemiWeyl := by
  rw [isLowerSemiWeyl_iff_deficiency_le_nullity, nullity_upperTriangularOp_zero,
    deficiency_upperTriangularOp_zero]
  exact ⟨isLowerSemiFredholm_upperTriangularOp_zero hlow, hle⟩

end DiagonalMatrix

/-! ### 3. Shared Finite-Index Extrema and `ℕ∞` Finiteness Helpers -/

section FinHelpers

/-- Every nonempty predicate on `Fin n` attains a minimum index. -/
theorem exists_min_fin {n : ℕ} {P : Fin n → Prop}
    (h : ∃ j : Fin n, P j) :
    ∃ j₀ : Fin n, P j₀ ∧ ∀ r : Fin n, r < j₀ → ¬ P r := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  have hne : S.Nonempty := by
    rcases h with ⟨j, hj⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  refine ⟨S.min' hne, (Finset.mem_filter.mp (Finset.min'_mem S hne)).2, fun r hr hPr ↦ ?_⟩
  exact not_le_of_gt hr (Finset.min'_le S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hPr⟩))

/-- Every nonempty predicate on `Fin n` attains a maximum index. -/
theorem exists_max_fin {n : ℕ} {P : Fin n → Prop}
    (h : ∃ k : Fin n, P k) :
    ∃ k₀ : Fin n, P k₀ ∧ ∀ r : Fin n, k₀ < r → ¬ P r := by
  classical
  let S : Finset (Fin n) := Finset.univ.filter P
  have hne : S.Nonempty := by
    rcases h with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  refine ⟨S.max' hne, (Finset.mem_filter.mp (Finset.max'_mem S hne)).2, fun r hr hPr ↦ ?_⟩
  exact not_le_of_gt hr (Finset.le_max' S r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hPr⟩))

/-- If `2 ≤ n` and `s.val = 0`, then `s = ⟨0, by omega⟩`. -/
theorem fin_eq_zero_of_val_eq_zero {n : ℕ} (hn : 2 ≤ n) {s : Fin n} (hs : s.val = 0) :
    s = ⟨0, by omega⟩ :=
  Fin.ext hs

/-- If `2 ≤ n` and `¬ 0 < s.val`, then `s = ⟨0, by omega⟩`. -/
theorem fin_eq_zero_of_not_pos {n : ℕ} (hn : 2 ≤ n) {s : Fin n} (hs : ¬ 0 < s.val) :
    s = ⟨0, by omega⟩ :=
  Fin.ext (by change s.val = 0; omega)

/-- If `2 ≤ n` and `¬ s.val + 1 < n`, then `s = ⟨n - 1, by omega⟩`. -/
theorem fin_eq_last_of_not_lt {n : ℕ} (hn : 2 ≤ n) {s : Fin n} (hs : ¬ s.val + 1 < n) :
    s = ⟨n - 1, by omega⟩ :=
  Fin.ext (by change s.val = n - 1; have := s.isLt; omega)

/-- Transporting a predicate along an equality `a = b` in `Fin n`. -/
theorem cast_pred_fin {n : ℕ} (P : Fin n → Prop) {a b : Fin n} (h : a = b) (hb : P b) :
    P a := by
  subst h
  exact hb

/-- A finite sum in `ℕ∞` is strictly less than `⊤` iff every summand is strictly less than `⊤`. -/
theorem finset_sum_enat_lt_top_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ∞) :
    (∑ i ∈ s, f i) < ⊤ ↔ ∀ i ∈ s, f i < ⊤ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, ENat.add_lt_top, ih, Finset.forall_mem_insert]

end FinHelpers

end

end Papers.arxiv_2112_02350
