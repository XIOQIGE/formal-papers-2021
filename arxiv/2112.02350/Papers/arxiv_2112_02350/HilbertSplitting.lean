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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2112_02350.Defs
public import Papers.arxiv_2112_02350.HilbertBlocks

/-!
# Orthogonal Kernel-Range Intertwining and Separable Hilbert Block Completions

Orthogonal kernel-to-corange intertwining (`\label{MATRICA}`–`\label{MATRICA3}`), Fredholm and
semi-Fredholm invariant transfer for `liftKerToCorangeOp`, and the single-row and interval
upper-triangular completion theorems for Section 2 of Nikola Sarajlija, *Invertibility
properties of operator
matrices on Hilbert spaces* (`arXiv:2112.02350`).

## Main declarations

- `Papers.arxiv_2112_02350.rangeOrthogonalSplitEquiv_liftKerToCorangeOp_symm`,
  `Papers.arxiv_2112_02350.rangeOrthogonalSplitEquiv_liftKerToCorangeOp`
- `Papers.arxiv_2112_02350.nullity_liftKerToCorangeOp`,
  `Papers.arxiv_2112_02350.deficiency_liftKerToCorangeOp`,
  `Papers.arxiv_2112_02350.isClosed_range_liftKerToCorangeOp_iff`,
  `Papers.arxiv_2112_02350.isUpperSemiFredholm_liftKerToCorangeOp_iff`,
  `Papers.arxiv_2112_02350.isLowerSemiFredholm_liftKerToCorangeOp_iff`,
  `Papers.arxiv_2112_02350.isFredholm_liftKerToCorangeOp_iff`,
  `Papers.arxiv_2112_02350.index_liftKerToCorangeOp`,
  `Papers.arxiv_2112_02350.extendedIndex_liftKerToCorangeOp`
- `Papers.arxiv_2112_02350.exists_single_row_completion_upperSemiFredholm`,
  `Papers.arxiv_2112_02350.exists_interval_completion_isFredholm`
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

universe u

section OrthogonalKerRangeDiag

variable {n : ℕ} {H : Fin n → Type u}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]

/-- Orthogonal `ker`/`range` intertwining: under `kerOrthogonalSplitEquiv D` on the domain and
`rangeOrthogonalSplitEquiv D hclosed` on the codomain, `liftKerToCorangeOp D W` acts as the
block-diagonal product `(diagRangeEquiv D hclosed, kerToCorangeOp D W)`. -/
theorem rangeOrthogonalSplitEquiv_liftKerToCorangeOp_symm (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ))
    (p : WithLp 2 (PiLp 2 (fun i ↦ ((D i).ker)ᗮ) × PiLp 2 (fun i ↦ (D i).ker))) :
    rangeOrthogonalSplitEquiv D hclosed
        (liftKerToCorangeOp D W ((kerOrthogonalSplitEquiv D).symm p)) =
      WithLp.toLp 2 (diagRangeEquiv D hclosed p.fst, kerToCorangeOp D W p.snd) := by
  refine (rangeOrthogonalSplitEquiv D hclosed).symm.injective ?_
  rw [LinearIsometryEquiv.symm_apply_apply]
  refine PiLp.ext fun i ↦ ?_
  have hker0 : D i (p.snd i : H i) = 0 := (p.snd i).2
  rw [liftKerToCorangeOp_apply, kerOrthogonalSplitEquiv_symm_apply, map_add,
    hker0, add_zero, rangeOrthogonalSplitEquiv_symm_apply]
  simp_rw [kerOrthogonalSplitEquiv_symm_apply]
  change D i (p.fst i : H i) +
      (∑ j : Fin n, if hij : i < j then
        liftKerToCorangeEntry D W i j hij ((p.fst j : H j) + (p.snd j : H j)) else 0) =
    (diagRangeEquiv D hclosed p.fst i : H i) + (kerToCorangeOp D W p.snd i : H i)
  rw [diagRangeEquiv_apply, ContinuousLinearMap.orthogonalKerEquivRange_apply, kerToCorangeOp_apply,
    Submodule.coe_sum]
  refine congrArg (D i (p.fst i : H i) + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hij
  · rw [map_add, liftKerToCorangeEntry_apply_orthogonal_ker, zero_add,
      liftKerToCorangeEntry_apply_ker]
  · rfl

/-- Pointwise intertwining formula evaluating `rangeOrthogonalSplitEquiv D hclosed
(liftKerToCorangeOp D W x)` in terms of `diagRangeEquiv D hclosed` and `kerToCorangeOp D W`. -/
theorem rangeOrthogonalSplitEquiv_liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) (x : PiLp 2 H) :
    rangeOrthogonalSplitEquiv D hclosed (liftKerToCorangeOp D W x) =
      WithLp.toLp 2 (diagRangeEquiv D hclosed (kerOrthogonalSplitEquiv D x).fst,
        kerToCorangeOp D W (kerOrthogonalSplitEquiv D x).snd) := by
  simpa using rangeOrthogonalSplitEquiv_liftKerToCorangeOp_symm D hclosed W
    (kerOrthogonalSplitEquiv D x)

private lemma liftKerToCorangeOp_invariants (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).nullity = (kerToCorangeOp D W).nullity ∧
      (liftKerToCorangeOp D W).deficiency = (kerToCorangeOp D W).deficiency ∧
      (IsClosed ((liftKerToCorangeOp D W).range : Set (PiLp 2 H)) ↔
        IsClosed ((kerToCorangeOp D W).range : Set (PiLp 2 (fun i ↦ ((D i).range)ᗮ)))) ∧
      ((liftKerToCorangeOp D W).IsUpperSemiFredholm ↔ (kerToCorangeOp D W).IsUpperSemiFredholm) ∧
      ((liftKerToCorangeOp D W).IsLowerSemiFredholm ↔ (kerToCorangeOp D W).IsLowerSemiFredholm) ∧
      ((liftKerToCorangeOp D W).IsFredholm ↔ (kerToCorangeOp D W).IsFredholm) ∧
      (liftKerToCorangeOp D W).index = (kerToCorangeOp D W).index ∧
      (liftKerToCorangeOp D W).extendedIndex = (kerToCorangeOp D W).extendedIndex := by
  let : ∀ i, CompleteSpace (D i).ker := fun i ↦ (D i).isClosed_ker.completeSpace_coe
  let : ∀ i, CompleteSpace (D i).range := fun i ↦ (hclosed i).completeSpace_coe
  let φ := (kerOrthogonalSplitEquiv D).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ
      (PiLp 2 (fun i ↦ ((D i).ker)ᗮ)) (PiLp 2 (fun i ↦ (D i).ker)))
  let ψ := (rangeOrthogonalSplitEquiv D hclosed).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ
      (PiLp 2 (fun i ↦ (D i).range)) (PiLp 2 (fun i ↦ ((D i).range)ᗮ)))
  refine conj_equiv_prodMap_invariants φ ψ (diagRangeEquiv D hclosed) (kerToCorangeOp D W)
    fun x ↦ ?_
  change WithLp.ofLp (rangeOrthogonalSplitEquiv D hclosed (liftKerToCorangeOp D W x)) = _
  rw [rangeOrthogonalSplitEquiv_liftKerToCorangeOp]
  rfl

/-- `liftKerToCorangeOp D W` has the same nullity as `kerToCorangeOp D W`. -/
theorem nullity_liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).nullity = (kerToCorangeOp D W).nullity :=
  (liftKerToCorangeOp_invariants D hclosed W).1

/-- `liftKerToCorangeOp D W` has the same deficiency as `kerToCorangeOp D W`. -/
theorem deficiency_liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).deficiency = (kerToCorangeOp D W).deficiency :=
  (liftKerToCorangeOp_invariants D hclosed W).2.1

/-- `liftKerToCorangeOp D W` has closed range if and only if `kerToCorangeOp D W` does. -/
theorem isClosed_range_liftKerToCorangeOp_iff (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    IsClosed ((liftKerToCorangeOp D W).range : Set (PiLp 2 H)) ↔
      IsClosed ((kerToCorangeOp D W).range : Set (PiLp 2 (fun i ↦ ((D i).range)ᗮ))) :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.1

/-- `liftKerToCorangeOp D W` is upper semi-Fredholm if and only if `kerToCorangeOp D W` is. -/
theorem isUpperSemiFredholm_liftKerToCorangeOp_iff (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).IsUpperSemiFredholm ↔ (kerToCorangeOp D W).IsUpperSemiFredholm :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.2.1

/-- `liftKerToCorangeOp D W` is lower semi-Fredholm if and only if `kerToCorangeOp D W` is. -/
theorem isLowerSemiFredholm_liftKerToCorangeOp_iff (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).IsLowerSemiFredholm ↔ (kerToCorangeOp D W).IsLowerSemiFredholm :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.2.2.1

/-- `liftKerToCorangeOp D W` is Fredholm if and only if `kerToCorangeOp D W` is. -/
theorem isFredholm_liftKerToCorangeOp_iff (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).IsFredholm ↔ (kerToCorangeOp D W).IsFredholm :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.2.2.2.1

/-- `liftKerToCorangeOp D W` has the same integer Fredholm index as `kerToCorangeOp D W`. -/
theorem index_liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).index = (kerToCorangeOp D W).index :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.2.2.2.2.1

/-- `liftKerToCorangeOp D W` has the same extended Fredholm index as `kerToCorangeOp D W`. -/
theorem extendedIndex_liftKerToCorangeOp (D : ∀ i, H i →L[ℂ] H i)
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    (W : ∀ i j : Fin n, i < j → ((D j).ker →L[ℂ] ((D i).range)ᗮ)) :
    (liftKerToCorangeOp D W).extendedIndex = (kerToCorangeOp D W).extendedIndex :=
  (liftKerToCorangeOp_invariants D hclosed W).2.2.2.2.2.2.2

end OrthogonalKerRangeDiag

/-! ### 4. Single-Row and Interval Upper-Triangular Completion Theorems -/

section CompletionTheorems

private def piLpSplitEquiv {ι : Type*} [Fintype ι] (G : ι → Type u)
    [∀ i, SeminormedAddCommGroup (G i)] [∀ i, Module ℂ (G i)]
    (P : ι → Prop) [DecidablePred P] :
    PiLp 2 G ≃ₗᵢ[ℂ]
      WithLp 2 (PiLp 2 (fun i : {i : ι // P i} ↦ G i.1) ×
        PiLp 2 (fun i : {i : ι // ¬ P i} ↦ G i.1)) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ x i.1), WithLp.toLp 2 (fun i ↦ x i.1))
      map_add' := fun x y ↦ by
        rw [← (WithLp.ofLp_injective 2).eq_iff]
        ext <;> rfl
      map_smul' := fun c x ↦ by
        rw [← (WithLp.ofLp_injective 2).eq_iff]
        ext <;> rfl
      invFun := fun p ↦ WithLp.toLp 2 (fun i ↦ if h : P i then p.fst ⟨i, h⟩ else p.snd ⟨i, h⟩)
      left_inv := fun x ↦ PiLp.ext fun i ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun p ↦ by
        rw [← WithLp.toLp_ofLp 2 p]
        refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
        · exact PiLp.ext fun ⟨i, hi⟩ ↦ by simp [hi]
        · exact PiLp.ext fun ⟨i, hi⟩ ↦ by simp [hi] }
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.toLp 2 (fun i : {i : ι // P i} ↦ x i.1) :
        PiLp 2 (fun i : {i : ι // P i} ↦ G i.1))‖ ^ 2 +
      ‖(WithLp.toLp 2 (fun i : {i : ι // ¬ P i} ↦ x i.1) :
        PiLp 2 (fun i : {i : ι // ¬ P i} ↦ G i.1))‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ 2)

private def piLpSingleCLM {ι : Type*} [DecidableEq ι] (G : ι → Type u)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (i : ι) :
    G i →L[ℂ] PiLp 2 G :=
  (PiLp.continuousLinearEquiv 2 ℂ G).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single (R := ℂ) (φ := G) i)

private lemma piLpSingleCLM_apply {ι : Type*} [DecidableEq ι] (G : ι → Type u)
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)] (i : ι) (x : G i) :
    piLpSingleCLM G i x = PiLp.single 2 i x := rfl

private lemma piLp_fintype_sum_apply {α ι : Type*} [Fintype α] (G : ι → Type u)
    [∀ i, NormedAddCommGroup (G i)] (f : α → PiLp 2 G) (i : ι) :
    (∑ a : α, f a) i = ∑ a : α, f a i := by
  change ((∑ a : α, f a).ofLp) i = ∑ a : α, (f a).ofLp i
  rw [WithLp.ofLp_sum, Finset.sum_apply]

private lemma separableSpace_submodule {E : Type u}
    [NormedAddCommGroup E] [Module ℂ E] [SeparableSpace E] (S : Submodule ℂ E) :
    SeparableSpace S := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have : SecondCountableTopology S := inferInstance
  exact SecondCountableTopology.to_separableSpace

private lemma finiteDimensional_orthogonal_range_iff {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (hclosed : IsClosed (T.range : Set E)) :
    FiniteDimensional ℂ (T.range)ᗮ ↔ T.deficiency < ⊤ := by
  let : CompleteSpace T.range := hclosed.completeSpace_coe
  rw [T.deficiency_lt_top_iff]
  exact ⟨fun h ↦ by
      have := h; exact T.range.quotientEquivOrthogonal.symm.toLinearEquiv.finiteDimensional,
    fun h ↦ by have := h; exact T.range.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional⟩

/-- **Single-row upper semi-Fredholm completion**: if every `D i` has closed range,
`(D j).deficiency = ⊤`, and `(D s).nullity < ⊤` for all `s ≤ j`, then there exist strictly
upper-triangular entries `A p q hpq : H q →L[ℂ] H p` such that the corresponding upper-triangular
operator `T` on `PiLp 2 H` is upper semi-Fredholm with `T.deficiency = ⊤` and
`T.extendedIndex = ⊥`. -/
theorem exists_single_row_completion_upperSemiFredholm
    {n : ℕ} {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i, H i →L[ℂ] H i}
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    {j : Fin n} (hdef : (D j).deficiency = ⊤)
    (hnul : ∀ s : Fin n, s ≤ j → (D s).nullity < ⊤) :
    ∃ A : ∀ p q : Fin n, p < q → (H q →L[ℂ] H p),
      ∀ T : PiLp 2 H →L[ℂ] PiLp 2 H,
        (∀ (x : PiLp 2 H) (p : Fin n),
          T x p = D p (x p) + ∑ q : Fin n, if hpq : p < q then A p q hpq (x q) else 0) →
        T.IsUpperSemiFredholm ∧ T.deficiency = ⊤ ∧ T.extendedIndex = ⊥ := by
  let : ∀ i, CompleteSpace (D i).ker := fun i ↦ (D i).isClosed_ker.completeSpace_coe
  have : ∀ i, SeparableSpace (D i).ker := fun i ↦ separableSpace_submodule (D i).ker
  have : ∀ i, SecondCountableTopology (D i).ker :=
    fun i ↦ UniformSpace.secondCountable_of_separable (D i).ker
  let U := PiLp 2 (fun q : {q : Fin n // j < q} ↦ (D q.1).ker)
  have : SeparableSpace U := TopologicalSpace.SecondCountableTopology.to_separableSpace
  let V := ((D j).range)ᗮ
  have : SeparableSpace V := separableSpace_submodule ((D j).range)ᗮ
  have hV_inf : ¬ FiniteDimensional ℂ V := by
    rw [finiteDimensional_orthogonal_range_iff (D j) (hclosed j), hdef]
    exact lt_irrefl ⊤
  obtain ⟨J, hJ_ker, hJ_closed, hJ_not_cofg, -⟩ := exists_isometry_closed_range_not_cofg U hV_inf
  let W : ∀ p q : Fin n, p < q → ((D q).ker →L[ℂ] ((D p).range)ᗮ) := fun p q hpq ↦
    if hp : p = j then
      hp ▸ J.comp (piLpSingleCLM (fun r : {r : Fin n // j < r} ↦ (D r.1).ker) ⟨q, hp ▸ hpq⟩)
    else 0
  refine ⟨fun p q hpq ↦ liftKerToCorangeEntry D W p q hpq, fun T hT ↦ ?_⟩
  rw [eq_liftKerToCorangeOp hT]
  let S := kerToCorangeOp D W
  have hSj (v : PiLp 2 (fun i ↦ (D i).ker)) :
      S v j = J (WithLp.toLp 2 (fun r : {r : Fin n // j < r} ↦ v r.1)) := by
    have hu : (WithLp.toLp 2 (fun r : {r : Fin n // j < r} ↦ v r.1) : U) =
        ∑ q : Fin n, if hjq : j < q then
          piLpSingleCLM (fun r : {r : Fin n // j < r} ↦ (D r.1).ker) ⟨q, hjq⟩ (v q) else 0 := by
      refine PiLp.ext fun ⟨r, hr⟩ ↦ ?_
      rw [piLp_fintype_sum_apply, Fintype.sum_eq_single r]
      · simp [hr, piLpSingleCLM_apply]
      · intro q hqr
        split_ifs with hjq
        · have hne : (⟨q, hjq⟩ : {r : Fin n // j < r}) ≠ ⟨r, hr⟩ :=
            fun h ↦ hqr (congrArg Subtype.val h)
          simp [piLpSingleCLM_apply, Pi.single_eq_of_ne hne.symm]
        · rfl
    rw [hu, map_sum]
    simp only [S, kerToCorangeOp_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs with hjq
    · simp [W]
    · simp
  have hSne (v : PiLp 2 (fun i ↦ (D i).ker)) {p : Fin n} (hp : p ≠ j) : S v p = 0 := by
    simp [S, kerToCorangeOp_apply, W, hp]
  have hS_ker_fin : FiniteDimensional ℂ S.ker := by
    have : ∀ s : {s : Fin n // s ≤ j}, FiniteDimensional ℂ (D s.1).ker :=
      fun s ↦ ((D s.1).nullity_lt_top_iff).mp (hnul s.1 s.2)
    let res : S.ker →ₗ[ℂ] (∀ s : {s : Fin n // s ≤ j}, (D s.1).ker) :=
      { toFun := fun v s ↦ v.1 s.1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine FiniteDimensional.of_injective res fun v₁ v₂ hv ↦ Subtype.ext <| PiLp.ext fun q ↦ ?_
    by_cases hqj : q ≤ j
    · exact congrFun hv ⟨q, hqj⟩
    · have hjq : j < q := not_le.mp hqj
      have hsub_ker : S (v₁.1 - v₂.1) = 0 := S.ker.sub_mem v₁.2 v₂.2
      have h0 : J (WithLp.toLp 2 (fun r : {r : Fin n // j < r} ↦ (v₁.1 - v₂.1) r.1)) = 0 := by
        rw [← hSj (v₁.1 - v₂.1), hsub_ker]
        rfl
      have hmem : WithLp.toLp 2 (fun r : {r : Fin n // j < r} ↦ (v₁.1 - v₂.1) r.1) ∈
          LinearMap.ker (J : U →ₗ[ℂ] V) := h0
      rw [hJ_ker, Submodule.mem_bot] at hmem
      have hq0 := congrArg (fun u : U ↦ u ⟨q, hjq⟩) hmem
      exact sub_eq_zero.mp hq0
  have hS_range : (S.range : Set (PiLp 2 (fun i ↦ ((D i).range)ᗮ))) =
      {y | y j ∈ J.range ∧ ∀ p : Fin n, p ≠ j → y p = 0} := by
    ext y
    refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨⟨u, hu⟩, hy0⟩ ↦ ?_⟩
    · rw [← hv]
      exact ⟨⟨WithLp.toLp 2 (fun r ↦ v r.1), (hSj v).symm⟩, fun p hp ↦ hSne v hp⟩
    · refine ⟨WithLp.toLp 2 (fun q ↦ if hjq : j < q then u ⟨q, hjq⟩ else 0), PiLp.ext fun p ↦ ?_⟩
      change S (WithLp.toLp 2 (fun q ↦ if hjq : j < q then u ⟨q, hjq⟩ else 0)) p = y p
      by_cases hp : p = j
      · subst hp
        rw [hSj]
        have hu_eq : (WithLp.toLp 2 (fun r : {r : Fin n // p < r} ↦
            (WithLp.toLp 2 (fun q ↦ if hjq : p < q then u ⟨q, hjq⟩ else 0) :
              PiLp 2 (fun i ↦ (D i).ker)) r.1) : U) = u :=
          PiLp.ext fun ⟨r, hr⟩ ↦ by simp [hr]
        rw [hu_eq]
        exact hu
      · rw [hSne _ hp, hy0 p hp]
  have hS_closed : IsClosed (S.range : Set (PiLp 2 (fun i ↦ ((D i).range)ᗮ))) := by
    rw [hS_range]
    have h1 : IsClosed {y : PiLp 2 (fun i ↦ ((D i).range)ᗮ) | y j ∈ (J.range : Set V)} :=
      hJ_closed.preimage ((PiLp.proj (p := 2) (β := fun i ↦ ((D i).range)ᗮ) j :
        PiLp 2 (fun i ↦ ((D i).range)ᗮ) →L[ℂ] _)).continuous
    have h2 : IsClosed {y : PiLp 2 (fun i ↦ ((D i).range)ᗮ) | ∀ p : Fin n, p ≠ j → y p = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦
        isClosed_eq ((PiLp.proj (p := 2) (β := fun i ↦ ((D i).range)ᗮ) p :
          PiLp 2 (fun i ↦ ((D i).range)ᗮ) →L[ℂ] _)).continuous continuous_const
    exact h1.inter h2
  have hS_not_cofg : ¬ S.range.CoFG := fun hcofg ↦ by
    have : FiniteDimensional ℂ (PiLp 2 (fun i ↦ ((D i).range)ᗮ) ⧸ S.range) := hcofg
    let pj : PiLp 2 (fun i ↦ ((D i).range)ᗮ) →ₗ[ℂ] V :=
      (PiLp.proj (p := 2) (β := fun i ↦ ((D i).range)ᗮ) j).toLinearMap
    have hle : S.range ≤ LinearMap.ker (J.range.mkQ.comp pj) := by
      rintro y ⟨v, rfl⟩
      simp [pj, hSj]
    let qbar := S.range.liftQ (J.range.mkQ.comp pj) hle
    have hsurj : Function.Surjective qbar := fun z ↦ by
      obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective J.range z
      exact ⟨Submodule.Quotient.mk (PiLp.single 2 j y₀), by simp [qbar, pj]⟩
    exact hJ_not_cofg (Module.Finite.of_surjective qbar hsurj)
  have hS_up : S.IsUpperSemiFredholm :=
    .of_isClosed_range_of_finite_ker S hS_closed hS_ker_fin
  refine ⟨(isUpperSemiFredholm_liftKerToCorangeOp_iff D hclosed W).mpr hS_up,
    (deficiency_liftKerToCorangeOp D hclosed W).trans ((S.deficiency_eq_top_iff).mpr hS_not_cofg),
    (extendedIndex_liftKerToCorangeOp D hclosed W).trans
      ((S.extendedIndex_eq_bot_iff).mpr ⟨hS_ker_fin, hS_not_cofg⟩)⟩

/-- **Interval Fredholm completion**: if every `D i` has closed range and indices `j < k` satisfy
`(D j).deficiency = ⊤`, `(D j).nullity < ⊤`, `(D k).nullity = ⊤`, `(D k).deficiency < ⊤`, and
`(D s).nullity < ⊤ ∧ (D s).deficiency < ⊤` for all `s < j` and all `s > k`, then there exist
strictly upper-triangular entries `A p q hpq : H q →L[ℂ] H p` such that the corresponding
upper-triangular operator `T` on `PiLp 2 H` is Fredholm. -/
theorem exists_interval_completion_isFredholm
    {n : ℕ} {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i, H i →L[ℂ] H i}
    (hclosed : ∀ i, IsClosed ((D i).range : Set (H i)))
    {j k : Fin n} (hjk : j < k)
    (hdef_j : (D j).deficiency = ⊤) (hnul_j : (D j).nullity < ⊤)
    (hnul_k : (D k).nullity = ⊤) (hdef_k : (D k).deficiency < ⊤)
    (hbefore : ∀ s : Fin n, s < j → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤)
    (hafter : ∀ s : Fin n, k < s → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤) :
    ∃ A : ∀ p q : Fin n, p < q → (H q →L[ℂ] H p),
      ∀ T : PiLp 2 H →L[ℂ] PiLp 2 H,
        (∀ (x : PiLp 2 H) (p : Fin n),
          T x p = D p (x p) + ∑ q : Fin n, if hpq : p < q then A p q hpq (x q) else 0) →
        T.IsFredholm := by
  let : ∀ i, CompleteSpace (D i).ker := fun i ↦ (D i).isClosed_ker.completeSpace_coe
  have : ∀ i, SeparableSpace (D i).ker := fun i ↦ separableSpace_submodule (D i).ker
  have : ∀ i, SeparableSpace ((D i).range)ᗮ := fun i ↦ separableSpace_submodule ((D i).range)ᗮ
  have : ∀ i, SecondCountableTopology (D i).ker :=
    fun i ↦ UniformSpace.secondCountable_of_separable (D i).ker
  have : ∀ i, SecondCountableTopology ((D i).range)ᗮ :=
    fun i ↦ UniformSpace.secondCountable_of_separable ((D i).range)ᗮ
  let U_mid := PiLp 2 (fun q : {q : Fin n // j < q ∧ q < k} ↦ (D q.1).ker)
  let V_mid := PiLp 2 (fun p : {p : Fin n // j < p ∧ p < k} ↦ ((D p.1).range)ᗮ)
  have : SeparableSpace U_mid := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have : SeparableSpace V_mid := TopologicalSpace.SecondCountableTopology.to_separableSpace
  have hU_inf : ¬ FiniteDimensional ℂ (D k).ker := (D k).nullity_eq_top_iff.mp hnul_k
  have hV_inf : ¬ FiniteDimensional ℂ ((D j).range)ᗮ := by
    rw [finiteDimensional_orthogonal_range_iff (D j) (hclosed j), hdef_j]
    exact lt_irrefl ⊤
  obtain ⟨R₁, R₂, C₂, e_iso, he_iso⟩ :=
    exists_row_col_continuousLinearEquiv U_mid V_mid hU_inf hV_inf
  let W : ∀ p q : Fin n, p < q → ((D q).ker →L[ℂ] ((D p).range)ᗮ) := fun p q hpq ↦
    if hp : p = j then
      hp ▸ (if hqk : q < k then
        R₁.comp (piLpSingleCLM (fun r : {r : Fin n // j < r ∧ r < k} ↦ (D r.1).ker)
          ⟨q, hp ▸ hpq, hqk⟩)
      else if hqe : q = k then
        hqe ▸ R₂
      else 0)
    else if hpm : j < p ∧ p < k then
      if hqe : q = k then
        hqe ▸ (PiLp.proj (p := 2) (β := fun r : {r : Fin n // j < r ∧ r < k} ↦ ((D r.1).range)ᗮ)
          ⟨p, hpm⟩).comp C₂
      else 0
    else 0
  refine ⟨fun p q hpq ↦ liftKerToCorangeEntry D W p q hpq, fun T hT ↦ ?_⟩
  rw [eq_liftKerToCorangeOp hT, isFredholm_liftKerToCorangeOp_iff D hclosed W]
  let S := kerToCorangeOp D W
  let Pdom : Fin n → Prop := fun q ↦ j < q ∧ q ≤ k
  let Pcod : Fin n → Prop := fun p ↦ j ≤ p ∧ p < k
  let U_act := PiLp 2 (fun q : {q : Fin n // Pdom q} ↦ (D q.1).ker)
  let U_fin := PiLp 2 (fun q : {q : Fin n // ¬ Pdom q} ↦ (D q.1).ker)
  let V_act := PiLp 2 (fun p : {p : Fin n // Pcod p} ↦ ((D p.1).range)ᗮ)
  let V_fin := PiLp 2 (fun p : {p : Fin n // ¬ Pcod p} ↦ ((D p.1).range)ᗮ)
  let qk : {q : {q : Fin n // Pdom q} // ¬ q.1 < k} := ⟨⟨k, hjk, le_rfl⟩, lt_irrefl k⟩
  have hqk_eq (q : {q : {q : Fin n // Pdom q} // ¬ q.1 < k}) : q = qk := by
    ext; exact le_antisymm q.1.2.2 (not_lt.mp q.2)
  let pj : {p : {p : Fin n // Pcod p} // ¬ j < p.1} := ⟨⟨j, le_rfl, hjk⟩, lt_irrefl j⟩
  have hpj_eq (p : {p : {p : Fin n // Pcod p} // ¬ j < p.1}) : p = pj := by
    ext; exact le_antisymm (not_lt.mp p.2) p.1.2.1
  let eU_equiv : {q : {q : Fin n // Pdom q} // q.1 < k} ≃ {r : Fin n // j < r ∧ r < k} :=
    { toFun := fun q ↦ ⟨q.1.1, q.1.2.1, q.2⟩
      invFun := fun r ↦ ⟨⟨r.1, r.2.1, r.2.2.le⟩, r.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eV_equiv : {p : {p : Fin n // Pcod p} // j < p.1} ≃ {r : Fin n // j < r ∧ r < k} :=
    { toFun := fun p ↦ ⟨p.1.1, p.2, p.1.2.2⟩
      invFun := fun r ↦ ⟨⟨r.1, r.2.1.le, r.2.2⟩, r.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eU_mid_li : PiLp 2 (fun q : {q : {q : Fin n // Pdom q} // q.1 < k} ↦ (D q.1.1).ker) ≃ₗᵢ[ℂ]
      U_mid :=
    { toLinearEquiv :=
        { toFun := fun x ↦ WithLp.toLp 2 (fun r ↦ x (eU_equiv.symm r))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ WithLp.toLp 2 (fun q ↦ y (eU_equiv q))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        exact Fintype.sum_equiv eU_equiv.symm _ _ fun _ ↦ rfl }
  let eV_mid_li :
      PiLp 2 (fun p : {p : {p : Fin n // Pcod p} // j < p.1} ↦ ((D p.1.1).range)ᗮ) ≃ₗᵢ[ℂ]
        V_mid :=
    { toLinearEquiv :=
        { toFun := fun x ↦ WithLp.toLp 2 (fun r ↦ x (eV_equiv.symm r))
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun y ↦ WithLp.toLp 2 (fun p ↦ y (eV_equiv p))
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        exact Fintype.sum_equiv eV_equiv.symm _ _ fun _ ↦ rfl }
  let castKer : ∀ {a b : Fin n}, a = b → (D b).ker → (D a).ker := fun h z ↦ h ▸ z
  let castCorange : ∀ {a b : Fin n}, a = b → ((D b).range)ᗮ → ((D a).range)ᗮ := fun h z ↦ h ▸ z
  let eU_end_li :
      PiLp 2 (fun q : {q : {q : Fin n // Pdom q} // ¬ q.1 < k} ↦ (D q.1.1).ker) ≃ₗᵢ[ℂ]
        (D k).ker :=
    { toLinearEquiv :=
        { toFun := fun x ↦ x qk
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun z ↦
            WithLp.toLp 2 (fun q ↦ castKer (congrArg (fun t ↦ t.1.1) (hqk_eq q)) z)
          left_inv := fun x ↦ PiLp.ext fun q ↦ by cases hqk_eq q; rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          Fintype.sum_eq_single qk fun q hq ↦ absurd (hqk_eq q) hq]
        rfl }
  let eV_start_li :
      PiLp 2 (fun p : {p : {p : Fin n // Pcod p} // ¬ j < p.1} ↦ ((D p.1.1).range)ᗮ) ≃ₗᵢ[ℂ]
        ((D j).range)ᗮ :=
    { toLinearEquiv :=
        { toFun := fun x ↦ x pj
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun z ↦
            WithLp.toLp 2 (fun p ↦ castCorange (congrArg (fun t ↦ t.1.1) (hpj_eq p)) z)
          left_inv := fun x ↦ PiLp.ext fun p ↦ by cases hpj_eq p; rfl
          right_inv := fun _ ↦ rfl }
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          Fintype.sum_eq_single pj fun p hp ↦ absurd (hpj_eq p) hp]
        rfl }
  let αU : U_act ≃L[ℂ] WithLp 2 (U_mid × (D k).ker) :=
    (piLpSplitEquiv (fun q : {q : Fin n // Pdom q} ↦ (D q.1).ker) (fun q ↦ q.1 < k)
      ).toContinuousLinearEquiv.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).trans
        ((eU_mid_li.toContinuousLinearEquiv.prodCongr eU_end_li.toContinuousLinearEquiv).trans
          (WithLp.prodContinuousLinearEquiv 2 ℂ U_mid (D k).ker).symm))
  let αV : V_act ≃L[ℂ] WithLp 2 (((D j).range)ᗮ × V_mid) :=
    (piLpSplitEquiv (fun p : {p : Fin n // Pcod p} ↦ ((D p.1).range)ᗮ) (fun p ↦ j < p.1)
      ).toContinuousLinearEquiv.trans
      ((WithLp.prodContinuousLinearEquiv 2 ℂ _ _).trans
        ((ContinuousLinearEquiv.prodComm ℂ _ _).trans
          ((eV_start_li.toContinuousLinearEquiv.prodCongr eV_mid_li.toContinuousLinearEquiv).trans
            (WithLp.prodContinuousLinearEquiv 2 ℂ ((D j).range)ᗮ V_mid).symm)))
  let e₁ : U_act ≃L[ℂ] V_act := αU.trans (e_iso.toContinuousLinearEquiv.trans αV.symm)
  let φ := (piLpSplitEquiv (fun q ↦ (D q).ker) Pdom).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ U_act U_fin)
  let ψ := (piLpSplitEquiv (fun p ↦ ((D p).range)ᗮ) Pcod).toContinuousLinearEquiv.trans
    (WithLp.prodContinuousLinearEquiv 2 ℂ V_act V_fin)
  have hSj (v : PiLp 2 (fun q ↦ (D q).ker)) :
      S v j = R₁ (WithLp.toLp 2 (fun r : {r : Fin n // j < r ∧ r < k} ↦ v r.1)) + R₂ (v k) := by
    have hu : (WithLp.toLp 2 (fun r : {r : Fin n // j < r ∧ r < k} ↦ v r.1) : U_mid) =
        ∑ q : Fin n, if h : j < q ∧ q < k then
          piLpSingleCLM (fun r : {r : Fin n // j < r ∧ r < k} ↦ (D r.1).ker) ⟨q, h⟩ (v q)
        else 0 := by
      refine PiLp.ext fun ⟨r, hr⟩ ↦ ?_
      rw [piLp_fintype_sum_apply, Fintype.sum_eq_single r]
      · simp [hr, piLpSingleCLM_apply]
      · intro q hqr
        split_ifs with h
        · have hne : (⟨q, h⟩ : {r : Fin n // j < r ∧ r < k}) ≠ ⟨r, hr⟩ :=
            fun he ↦ hqr (congrArg Subtype.val he)
          simp [piLpSingleCLM_apply, Pi.single_eq_of_ne hne.symm]
        · rfl
    rw [hu, map_sum]
    have hk_sum : R₂ (v k) =
        ∑ q : Fin n, if hqe : q = k then (hqe ▸ R₂) (v q) else 0 := by
      rw [Fintype.sum_eq_single k (fun q hq ↦ by simp [hq])]
      simp
    rw [hk_sum, ← Finset.sum_add_distrib]
    simp only [S, kerToCorangeOp_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hjq : j < q
    · by_cases hqk' : q < k
      · have hne : q ≠ k := hqk'.ne
        simp [hjq, hqk', hne, W]
      · by_cases hqe : q = k
        · subst hqe
          simp [hjk, W]
        · simp [hjq, hqk', hqe, W]
    · have hne : q ≠ k := fun hqe ↦ hjq (hqe ▸ hjk)
      simp [hjq, hne]
  have hSm (v : PiLp 2 (fun q ↦ (D q).ker)) {p : Fin n} (hpm : j < p ∧ p < k) :
      S v p = C₂ (v k) ⟨p, hpm⟩ := by
    simp only [S, kerToCorangeOp_apply]
    rw [Fintype.sum_eq_single k]
    · have hne : p ≠ j := hpm.1.ne'
      simp [hpm.2, W, hne, hpm]
    · intro q hqk'
      split_ifs with hpq
      · have hne : p ≠ j := hpm.1.ne'
        simp [W, hne, hpm, hqk']
      · rfl
  have hSout (v : PiLp 2 (fun q ↦ (D q).ker)) {p : Fin n} (hp : ¬ Pcod p) :
      S v p = 0 := by
    have hpj : p ≠ j := fun h ↦ hp ⟨h.ge, h.trans_lt hjk⟩
    have hpm : ¬ (j < p ∧ p < k) := fun h ↦ hp ⟨h.1.le, h.2⟩
    simp [S, kerToCorangeOp_apply, W, hpj, hpm]
  have hintertwine (v : PiLp 2 (fun q ↦ (D q).ker)) :
      ψ (S v) = (e₁ (φ v).1, (0 : U_fin →L[ℂ] V_fin) (φ v).2) := by
    refine Prod.ext ?_ (PiLp.ext fun ⟨p, hp⟩ ↦ hSout v hp)
    refine αV.injective ?_
    have he1 : αV (e₁ (φ v).1) = e_iso (αU (φ v).1) := by simp [e₁]
    rw [he1, he_iso]
    have hfst : (αU (φ v).1).fst =
        WithLp.toLp 2 (fun r : {r : Fin n // j < r ∧ r < k} ↦ v r.1) := rfl
    have hsnd : (αU (φ v).1).snd = v k := rfl
    rw [hfst, hsnd]
    refine (WithLp.prodContinuousLinearEquiv 2 ℂ ((D j).range)ᗮ V_mid).injective ?_
    refine Prod.ext ?_ (PiLp.ext fun ⟨p, hp⟩ ↦ ?_)
    · exact hSj v
    · exact hSm v hp
  have hU_fin_fd : FiniteDimensional ℂ U_fin := by
    have : ∀ q : {q : Fin n // ¬ Pdom q}, FiniteDimensional ℂ (D q.1).ker := fun ⟨q, hq⟩ ↦ by
      rw [← (D q).nullity_lt_top_iff]
      rcases lt_trichotomy q j with hlt | rfl | hgt
      · exact (hbefore q hlt).1
      · exact hnul_j
      · exact (hafter q (not_le.mp fun hle ↦ hq ⟨hgt, hle⟩)).1
    infer_instance
  have hV_fin_fd : FiniteDimensional ℂ V_fin := by
    have : ∀ p : {p : Fin n // ¬ Pcod p}, FiniteDimensional ℂ ((D p.1).range)ᗮ := fun ⟨p, hp⟩ ↦ by
      rw [finiteDimensional_orthogonal_range_iff (D p) (hclosed p)]
      rcases lt_or_ge p j with hlt | hge
      · exact (hbefore p hlt).2
      · have hkp : k ≤ p := not_lt.mp fun hlt ↦ hp ⟨hge, hlt⟩
        rcases eq_or_lt_of_le hkp with rfl | hgt
        · exact hdef_k
        · exact (hafter p hgt).2
    infer_instance
  have hzero_fred : (0 : U_fin →L[ℂ] V_fin).IsFredholm :=
    .of_finite_ker_coker _ inferInstance inferInstance
  exact (conj_equiv_prodMap_invariants φ ψ e₁ (0 : U_fin →L[ℂ] V_fin) hintertwine).2.2.2.2.2.1.mpr
    hzero_fred

end CompletionTheorems

end

end Papers.arxiv_2112_02350
