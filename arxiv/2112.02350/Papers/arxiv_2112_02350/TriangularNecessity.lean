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

public import Papers.arxiv_2112_02350.Preliminaries
public import Papers.arxiv_2112_02350.DiagonalInvariants

import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Upper-Triangular Fredholm and Semi-Weyl Necessity Engine

This module establishes the inductive block-shear necessity engine for upper-triangular operator
matrices $T_n^d(A)$ on arbitrary (not necessarily separable) complex Hilbert spaces
$\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n$ (`arXiv:2112.02350`, Section 2, Remarks
`\label{VAZISVUDA}` and `\label{VAZISVUDA2}`), building on the conjugation/diagonal invariants in
`Papers.arxiv_2112_02350.DiagonalInvariants` and the Section 1 preliminaries in
`Papers.arxiv_2112_02350.Preliminaries`:

- **Master upper semi-Fredholm necessity (`master_upperSemiFredholm_necessity`)**: by induction on
  $n$ via $2 \times 2$ block right-shear reduction modulo a finite-rank (hence compact) corange
  projection, if
  `upperTriangularOp D A` is upper semi-Fredholm on `PiLp 2 H`, then either every diagonal entry
  `D s` is upper semi-Fredholm (and when every `(D s).deficiency < ⊤`, `upperTriangularOp D A` is
  Fredholm with `index = ∑ s, (D s).index`), or there exists a minimal index `j` with
  `j.val + 1 < n` such that `(D j).deficiency = ⊤`, `(D j).IsUpperSemiFredholm`, and
  `(D s).IsFredholm` for all `s < j`.
- **Master lower semi-Fredholm necessity (`master_lowerSemiFredholm_necessity`)**: obtained by
  unitary coordinate-reversal adjoint duality from `master_upperSemiFredholm_necessity`.
- **Semi-Weyl index-sum inequalities (`sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl`,
  `sum_deficiency_le_sum_nullity_of_isLowerSemiWeyl`)**.

## Main declarations

- `Papers.arxiv_2112_02350.master_upperSemiFredholm_necessity`
- `Papers.arxiv_2112_02350.sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl`
- `Papers.arxiv_2112_02350.master_lowerSemiFredholm_necessity`
- `Papers.arxiv_2112_02350.sum_deficiency_le_sum_nullity_of_isLowerSemiWeyl`

## Source correspondence

`main.tex` (`arXiv:2112.02350`, Section 2):
- Block diagonalization necessity reductions: `master_upperSemiFredholm_necessity`,
  `master_lowerSemiFredholm_necessity`.
- Separability-free necessity remarks:
  all theorems in this module hold for arbitrary (not necessarily separable) complex Hilbert
  spaces.

## Formalization notes

See `Papers/arxiv_2112_02350/README.md` (`## Formalization Notes`) for the Section 1
deficiency-notation clarification (`main.tex:52` vs. `\label{KATOZATVOREN}`).
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule Topology
open scoped ENNReal InnerProductSpace

noncomputable section

universe u

/-! ### Block Shear Compact-Perturbation Reduction and Master Necessity Theorems -/

section MasterNecessity

private lemma blockShear_upperSemiFredholm_tail {X₁ X₂ : Type u}
    [NormedAddCommGroup X₁] [InnerProductSpace ℂ X₁] [CompleteSpace X₁]
    [NormedAddCommGroup X₂] [InnerProductSpace ℂ X₂] [CompleteSpace X₂]
    {D₀ : X₁ →L[ℂ] X₁} (B : X₂ →L[ℂ] X₁) {T' : X₂ →L[ℂ] X₂}
    (hdef₀ : D₀.deficiency < ⊤)
    (hM_up : ((D₀.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
        B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
      (T'.comp (ContinuousLinearMap.snd ℂ X₁ X₂))).IsUpperSemiFredholm) :
    D₀.IsFredholm ∧ T'.IsUpperSemiFredholm ∧
      (T'.IsFredholm →
        ((D₀.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
            B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
          (T'.comp (ContinuousLinearMap.snd ℂ X₁ X₂))).IsFredholm ∧
        ((D₀.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
            B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
          (T'.comp (ContinuousLinearMap.snd ℂ X₁ X₂))).index = D₀.index + T'.index) := by
  let M : (X₁ × X₂) →L[ℂ] (X₁ × X₂) :=
    (D₀.comp (ContinuousLinearMap.fst ℂ X₁ X₂) +
      B.comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
        (T'.comp (ContinuousLinearMap.snd ℂ X₁ X₂))
  have hcl₀ : IsClosed (D₀.range : Set X₁) := isClosed_range_of_deficiency_lt_top hdef₀
  let : CompleteSpace D₀.range := hcl₀.completeSpace_coe
  have : FiniteDimensional ℂ (X₁ ⧸ D₀.range) := (D₀.deficiency_lt_top_iff).mp hdef₀
  have hfd_orth : FiniteDimensional ℂ (D₀.range)ᗮ :=
    D₀.range.quotientEquivOrthogonal.toLinearEquiv.finiteDimensional
  let e₀ := D₀.orthogonalKerEquivRange hcl₀
  let R₀ : X₁ →L[ℂ] X₁ :=
    (D₀.ker)ᗮ.subtypeL.comp (e₀.symm.toContinuousLinearMap.comp D₀.range.orthogonalProjectionOnto)
  have hD₀_R₀ (y : X₁) : D₀ (R₀ y) = (D₀.range.orthogonalProjectionOnto y : X₁) := by
    have h1 : D₀ (R₀ y) =
        (D₀.orthogonalKerEquivRange hcl₀ (e₀.symm (D₀.range.orthogonalProjectionOnto y)) : X₁) := by
      rw [ContinuousLinearMap.orthogonalKerEquivRange_apply]
      rfl
    rw [h1]
    exact congrArg Subtype.val (e₀.apply_symm_apply (D₀.range.orthogonalProjectionOnto y))
  have horth_sum (y : X₁) :
      y - D₀ (R₀ y) = ((D₀.range)ᗮ.orthogonalProjectionOnto y : X₁) := by
    rw [hD₀_R₀, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_orthogonal_val]
  let V : (X₁ × X₂) ≃L[ℂ] (X₁ × X₂) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℂ X₁ X₂ -
          (R₀.comp B).comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
        (ContinuousLinearMap.snd ℂ X₁ X₂))
      ((ContinuousLinearMap.fst ℂ X₁ X₂ +
          (R₀.comp B).comp (ContinuousLinearMap.snd ℂ X₁ X₂)).prod
        (ContinuousLinearMap.snd ℂ X₁ X₂))
      (fun p ↦ Prod.ext (sub_add_cancel _ _) rfl)
      (fun p ↦ Prod.ext (add_sub_cancel_right _ _) rfl)
  let L₂ : (D₀.range)ᗮ →L[ℂ] (X₁ × X₂) :=
    (ContinuousLinearMap.inl ℂ X₁ X₂).comp (D₀.range)ᗮ.subtypeL
  let L₁ : (X₁ × X₂) →L[ℂ] (D₀.range)ᗮ :=
    (D₀.range)ᗮ.orthogonalProjectionOnto.comp (B.comp (ContinuousLinearMap.snd ℂ X₁ X₂))
  let K : (X₁ × X₂) →L[ℂ] (X₁ × X₂) := L₂.comp L₁
  have hK_fin : (K : (X₁ × X₂) →ₗ[ℂ] (X₁ × X₂)).HasFiniteRange := by
    have hle : LinearMap.range (K : (X₁ × X₂) →ₗ[ℂ] (X₁ × X₂)) ≤
        LinearMap.range (L₂ : (D₀.range)ᗮ →ₗ[ℂ] (X₁ × X₂)) :=
      LinearMap.range_comp_le_range _ _
    have : FiniteDimensional ℂ (LinearMap.range (L₂ : (D₀.range)ᗮ →ₗ[ℂ] (X₁ × X₂))) :=
      LinearMap.finiteDimensional_range _
    exact LinearMap.hasFiniteRange_iff_range.mpr
      ((Submodule.fg_iff_finiteDimensional _).mpr (Submodule.finiteDimensional_of_le hle))
  have hK_comp : IsCompactOperator K := LinearMap.HasFiniteRange.isCompactOperator hK_fin
  have hMV : M.comp (V : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) = D₀.prodMap T' + K := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · change D₀ (p.1 - R₀ (B p.2)) + B p.2 =
        D₀ p.1 + ((D₀.range)ᗮ.orthogonalProjectionOnto (B p.2) : X₁)
      rw [map_sub, ← horth_sum (B p.2)]
      abel
    · change T' p.2 = T' p.2 + 0
      simp
  have hMV_up : (D₀.prodMap T' + K).IsUpperSemiFredholm := by
    rw [← hMV]
    exact hM_up.comp_equiv V
  have hdiag_up : (D₀.prodMap T').IsUpperSemiFredholm := by
    have heq : D₀.prodMap T' = (D₀.prodMap T' + K) + (-K) := by abel
    rw [heq]
    exact hMV_up.add_of_isCompactOperator hK_comp.neg
  have hp := prodMap_invariants D₀ T'
  rcases hp.2.2.2.1.mp hdiag_up with ⟨hD₀_up, hT'_up⟩
  have hD₀_fred : D₀.IsFredholm :=
    (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm D₀).mpr
      ⟨hD₀_up, (isLowerSemiFredholm_iff_cofg_range D₀).mpr ((D₀.deficiency_lt_top_iff).mp hdef₀)⟩
  refine ⟨hD₀_fred, hT'_up, fun hT'_fred ↦ ?_⟩
  have hdiag_fred : (D₀.prodMap T').IsFredholm := hp.2.2.2.2.2.1.mpr ⟨hD₀_fred, hT'_fred⟩
  have hMV_fred : (D₀.prodMap T' + K).IsFredholm :=
    hdiag_fred.add_of_isCompactOperator hK_comp
  have hM_eq : M = (D₀.prodMap T' + K).comp (V.symm : (X₁ × X₂) →L[ℂ] (X₁ × X₂)) := by
    rw [← hMV]
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change M p = M (V (V.symm p))
    rw [V.apply_symm_apply]
  have hM_fred : M.IsFredholm := by
    rw [hM_eq]
    rcases (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mp hMV_fred with
      ⟨h1, h2⟩
    exact (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mpr
      ⟨h1.comp_equiv V.symm, h2.comp_equiv V.symm⟩
  have hext : M.extendedIndex = (D₀.prodMap T').extendedIndex := by
    rw [hM_eq, extendedIndex_comp_equiv,
      extendedIndex_add_of_isUpperSemiFredholm_of_isCompactOperator hdiag_up hK_comp]
  rw [extendedIndex_of_isFredholm hM_fred, extendedIndex_of_isFredholm hdiag_fred,
    hp.2.2.2.2.2.2 hD₀_fred hT'_fred] at hext
  exact ⟨hM_fred, by exact_mod_cast hext⟩

/-- **Master upper semi-Fredholm necessity theorem**: for any $n \ge 1$ and any family of complex
Hilbert spaces `H : Fin n → Type u` (without assuming separability), if
`(upperTriangularOp D A).IsUpperSemiFredholm`, then either:
- every diagonal entry `D s` is upper semi-Fredholm, and whenever every `(D s).deficiency < ⊤`,
  `upperTriangularOp D A` is Fredholm with `(upperTriangularOp D A).index = ∑ s, (D s).index`; or
- there exists an index `j : Fin n` with `j.val + 1 < n` such that `(D j).deficiency = ⊤`,
  `(D j).IsUpperSemiFredholm`, and `(D s).IsFredholm` for every `s < j`. -/
theorem master_upperSemiFredholm_necessity :
    ∀ {n : ℕ} [NeZero n] {H : Fin n → Type u}
      [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
      {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H},
      (upperTriangularOp D A).IsUpperSemiFredholm →
        ((∀ s : Fin n, (D s).IsUpperSemiFredholm) ∧
          ((∀ s : Fin n, (D s).deficiency < ⊤) →
            (upperTriangularOp D A).IsFredholm ∧
              (upperTriangularOp D A).index = ∑ s : Fin n, (D s).index)) ∨
        (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧ (D j).IsUpperSemiFredholm ∧
          ∀ s : Fin n, s < j → (D s).IsFredholm)
  | 0, h0, _, _, _, _, _, _, _ => False.elim (h0.out rfl)
  | 1, _, H, _, _, _, D, A, hup => by
      left
      let e1 : PiLp 2 H ≃L[ℂ] H 0 :=
        ContinuousLinearEquiv.equivOfInverse
          (PiLp.proj (p := 2) (β := H) 0)
          ((PiLp.continuousLinearEquiv 2 ℂ H).symm.toContinuousLinearMap.comp
            (ContinuousLinearMap.pi (Fin.cases (ContinuousLinearMap.id ℂ (H 0))
              fun i : Fin 0 ↦ i.elim0)))
          (fun x ↦ PiLp.ext fun i ↦ by
            cases i using Fin.cases with | zero => rfl | succ j => exact j.elim0)
          (fun _ ↦ rfl)
      have hconj : ∀ x : PiLp 2 H, e1 (upperTriangularOp D A x) = D 0 (e1 x) := fun x ↦ by
        change upperTriangularOp D A x 0 = D 0 (x 0)
        rw [upperTriangularOp_apply, Fin.sum_univ_one]
        simp
      have hc := conj_invariants e1 hconj
      have hD0_up : (D 0).IsUpperSemiFredholm := hc.2.2.2.1.mp hup
      refine ⟨fun s ↦ by fin_cases s; exact hD0_up, fun hdef ↦ ?_⟩
      have hD0_fred : (D 0).IsFredholm :=
        (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm (D 0)).mpr
          ⟨hD0_up, (isLowerSemiFredholm_iff_cofg_range (D 0)).mpr
            (((D 0).deficiency_lt_top_iff).mp (hdef 0))⟩
      have hT_fred : (upperTriangularOp D A).IsFredholm := hc.2.2.2.2.2.1.mpr hD0_fred
      refine ⟨hT_fred, ?_⟩
      rw [hc.2.2.2.2.2.2.2 hT_fred, Fin.sum_univ_one]
  | m + 2, _, H, _, _, _, D, A, hup => by
      by_cases hdef0 : (D 0).deficiency = ⊤
      · right
        have hD0_up : (D 0).IsUpperSemiFredholm :=
          upperSemiFredholm_topLeft_of_upperTriangularOp hup
        exact ⟨0, Nat.one_lt_succ_succ m, hdef0, hD0_up,
          fun s hs ↦ False.elim (Fin.not_lt_zero s hs)⟩
      · have hdef0_lt : (D 0).deficiency < ⊤ := lt_top_iff_ne_top.mpr hdef0
        let e := piLpConsEquiv H
        let T' := upperTriangularOp (fun i : Fin (m + 1) ↦ D i.succ) (tailEntries A)
        let M : (H 0 × PiLp 2 (fun i : Fin (m + 1) ↦ H i.succ)) →L[ℂ]
            (H 0 × PiLp 2 (fun i : Fin (m + 1) ↦ H i.succ)) :=
          ((D 0).comp (ContinuousLinearMap.fst ℂ _ _) +
            (topRowMap A).comp (ContinuousLinearMap.snd ℂ _ _)).prod
              (T'.comp (ContinuousLinearMap.snd ℂ _ _))
        have hconj : ∀ x : PiLp 2 H, e (upperTriangularOp D A x) = M (e x) := fun x ↦ by
          have h1 := piLpConsEquiv_upperTriangularOp_symm D A (e x)
          rw [e.symm_apply_apply] at h1
          exact h1
        have hc := conj_invariants e hconj
        have hM_up : M.IsUpperSemiFredholm := hc.2.2.2.1.mp hup
        rcases blockShear_upperSemiFredholm_tail (topRowMap A) hdef0_lt hM_up with
          ⟨hD0_fred, hT'_up, hM_fred_idx⟩
        rcases master_upperSemiFredholm_necessity (n := m + 1) hT'_up with
          ⟨hT'_all_up, hT'_all_fred⟩ | ⟨r, hr_lt, hr_def, hr_up, hr_before⟩
        · left
          refine ⟨Fin.cases hD0_fred.isUpperSemiFredholm hT'_all_up, fun hdef_all ↦ ?_⟩
          rcases hT'_all_fred (fun i ↦ hdef_all i.succ) with ⟨hT'_fred, hT'_idx⟩
          rcases hM_fred_idx hT'_fred with ⟨hM_fred, hM_idx⟩
          have hT_fred : (upperTriangularOp D A).IsFredholm := hc.2.2.2.2.2.1.mpr hM_fred
          refine ⟨hT_fred, ?_⟩
          rw [hc.2.2.2.2.2.2.2 hT_fred, hM_idx, hT'_idx,
            Fin.sum_univ_succ (f := fun s : Fin (m + 2) ↦ (D s).index)]
        · right
          refine ⟨r.succ, by simp [Fin.val_succ]; omega, hr_def, hr_up, ?_⟩
          intro s hs
          cases s using Fin.cases with
          | zero => exact hD0_fred
          | succ r' => exact hr_before r' (Fin.succ_lt_succ_iff.mp hs)

/-- If `(upperTriangularOp D A).IsUpperSemiWeyl` and every `D s` is upper semi-Fredholm, then
`∑ s, (D s).nullity ≤ ∑ s, (D s).deficiency`. -/
theorem sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl
    {n : ℕ} [NeZero n] {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hw : (upperTriangularOp D A).IsUpperSemiWeyl)
    (hup : ∀ s : Fin n, (D s).IsUpperSemiFredholm) :
    (∑ s : Fin n, (D s).nullity) ≤ ∑ s : Fin n, (D s).deficiency := by
  by_cases hdef_all : ∀ s : Fin n, (D s).deficiency < ⊤
  · rcases master_upperSemiFredholm_necessity hw.isUpperSemiFredholm with
      ⟨_, hfred_idx⟩ | ⟨j, _, hj_top, _, _⟩
    · rcases hfred_idx hdef_all with ⟨hT_fred, hT_idx⟩
      have hex_le : (upperTriangularOp D A).extendedIndex ≤ 0 := hw.extendedIndex_le_zero
      rw [extendedIndex_of_isFredholm hT_fred] at hex_le
      have hidx_le : (upperTriangularOp D A).index ≤ 0 := by exact_mod_cast hex_le
      rw [hT_idx] at hidx_le
      have hsum_idx :
          (∑ s : Fin n, (D s).index) =
            (∑ s : Fin n, (Module.finrank ℂ (D s).ker : ℤ)) -
              ∑ s : Fin n, (Module.finrank ℂ (H s ⧸ (D s).range) : ℤ) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ index_eq_finrank_sub (D s)
      rw [hsum_idx, sub_nonpos] at hidx_le
      have hnat_le :
          (∑ s : Fin n, Module.finrank ℂ (D s).ker) ≤
            ∑ s : Fin n, Module.finrank ℂ (H s ⧸ (D s).range) := by
        exact_mod_cast hidx_le
      have hnul_eq :
          (∑ s : Fin n, (D s).nullity) =
            ((∑ s : Fin n, Module.finrank ℂ (D s).ker : ℕ) : ℕ∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hlt : (D s).nullity < ⊤ := ((D s).nullity_lt_top_iff).mpr (hup s).finite_ker
        rw [← ENat.natCast_toNat hlt.ne, nullity_def, LinearMap.toNat_nullity_eq_finrank]
      have hdef_eq :
          (∑ s : Fin n, (D s).deficiency) =
            ((∑ s : Fin n, Module.finrank ℂ (H s ⧸ (D s).range) : ℕ) : ℕ∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← ENat.natCast_toNat (hdef_all s).ne, deficiency_def,
          LinearMap.toNat_deficiency_eq_finrank]
      rw [hnul_eq, hdef_eq]
      exact_mod_cast hnat_le
    · exact False.elim ((hdef_all j).ne hj_top)
  · push Not at hdef_all
    rcases hdef_all with ⟨s₀, hs₀⟩
    have htop : (D s₀).deficiency = ⊤ := top_unique hs₀
    have hsum_top : (∑ s : Fin n, (D s).deficiency) = ⊤ :=
      top_unique (htop ▸ Finset.single_le_sum (f := fun s : Fin n ↦ (D s).deficiency)
        (fun _ _ ↦ zero_le) (Finset.mem_univ s₀))
    rw [hsum_top]
    exact le_top

/-- **Master lower semi-Fredholm necessity theorem** (by unitary coordinate-reversal adjoint
duality from `master_upperSemiFredholm_necessity`): for any $n \ge 1$ and any family of complex
Hilbert spaces `H : Fin n → Type u` (without assuming separability), if
`(upperTriangularOp D A).IsLowerSemiFredholm`, then either:
- every diagonal entry `D s` is lower semi-Fredholm; or
- there exists an index `k : Fin n` with `0 < k.val` such that `(D k).nullity = ⊤`,
  `(D k).IsLowerSemiFredholm`, and `(D s).IsFredholm` for every `k < s`. -/
theorem master_lowerSemiFredholm_necessity
    {n : ℕ} [NeZero n] {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hlow : (upperTriangularOp D A).IsLowerSemiFredholm) :
    (∀ s : Fin n, (D s).IsLowerSemiFredholm) ∨
      (∃ k : Fin n, 0 < k.val ∧ (D k).nullity = ⊤ ∧ (D k).IsLowerSemiFredholm ∧
        ∀ s : Fin n, k < s → (D s).IsFredholm) := by
  have hadj_up : (adjoint (upperTriangularOp D A)).IsUpperSemiFredholm :=
    (isUpperSemiFredholm_adjoint_iff _).mpr hlow
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  have hrev_eq :
      upperTriangularOp (fun i ↦ adjoint (D i.rev)) (revUpperTriangularEntries A) =
        ((e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)).comp
          (adjoint (upperTriangularOp D A))).comp
          (e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H) := by
    rw [upperTriangularOp_adjoint_conj D A]
    refine DFunLike.ext _ _ fun x ↦ PiLp.ext fun i ↦ ?_
    simp [e]
  have hrev_up :
      (upperTriangularOp (fun i ↦ adjoint (D i.rev))
        (revUpperTriangularEntries A)).IsUpperSemiFredholm := by
    rw [hrev_eq]
    exact (hadj_up.equiv_comp e).comp_equiv e.symm
  rcases master_upperSemiFredholm_necessity hrev_up with
    ⟨hall_up, _⟩ | ⟨j, hj_lt, hj_def, hj_up, hj_before⟩
  · left
    intro s
    have hs_up : (adjoint (D s.rev.rev)).IsUpperSemiFredholm := hall_up s.rev
    rw [Fin.rev_rev] at hs_up
    exact (isUpperSemiFredholm_adjoint_iff (D s)).mp hs_up
  · right
    let k := j.rev
    have hk_pos : 0 < k.val := by
      simp [k, Fin.val_rev]
      omega
    have hk_low : (D k).IsLowerSemiFredholm := (isUpperSemiFredholm_adjoint_iff (D k)).mp hj_up
    have hk_cl : IsClosed ((D k).range : Set (H k)) :=
      isClosed_range_of_deficiency_lt_top ((D k).deficiency_lt_top_iff.mpr
        ((isLowerSemiFredholm_iff_cofg_range (D k)).mp hk_low))
    have hk_nul : (D k).nullity = ⊤ :=
      (nullity_eq_deficiency_adjoint_of_isClosed_range hk_cl).trans hj_def
    refine ⟨k, hk_pos, hk_nul, hk_low, fun s hks ↦ ?_⟩
    have hsj : s.rev < j := by
      simpa [k] using Fin.rev_lt_rev.mpr hks
    have hadj_fred : (adjoint (D s.rev.rev)).IsFredholm := hj_before s.rev hsj
    rw [Fin.rev_rev] at hadj_fred
    rcases (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mp hadj_fred with
      ⟨h1, h2⟩
    exact (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm (D s)).mpr
      ⟨(isLowerSemiFredholm_adjoint_iff (D s)).mp h2,
       (isUpperSemiFredholm_adjoint_iff (D s)).mp h1⟩

/-- If `(upperTriangularOp D A).IsLowerSemiWeyl` and every `D s` is lower semi-Fredholm, then
`∑ s, (D s).deficiency ≤ ∑ s, (D s).nullity`. -/
theorem sum_deficiency_le_sum_nullity_of_isLowerSemiWeyl
    {n : ℕ} [NeZero n] {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {A : UpperTriangularEntries H}
    (hw : (upperTriangularOp D A).IsLowerSemiWeyl)
    (hlow : ∀ s : Fin n, (D s).IsLowerSemiFredholm) :
    (∑ s : Fin n, (D s).deficiency) ≤ ∑ s : Fin n, (D s).nullity := by
  have hadj_w : (adjoint (upperTriangularOp D A)).IsUpperSemiWeyl :=
    (isUpperSemiWeyl_adjoint_iff _).mpr hw
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  have hrev_eq :
      upperTriangularOp (fun i ↦ adjoint (D i.rev)) (revUpperTriangularEntries A) =
        ((e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)).comp
          (adjoint (upperTriangularOp D A))).comp
          (e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H) := by
    rw [upperTriangularOp_adjoint_conj D A]
    refine DFunLike.ext _ _ fun x ↦ PiLp.ext fun i ↦ ?_
    simp [e]
  have hrev_w :
      (upperTriangularOp (fun i ↦ adjoint (D i.rev))
        (revUpperTriangularEntries A)).IsUpperSemiWeyl := by
    rw [hrev_eq]
    exact (hadj_w.equiv_comp e).comp_equiv e.symm
  have hrev_up : ∀ r : Fin n, (adjoint (D r.rev)).IsUpperSemiFredholm := fun r ↦
    (isUpperSemiFredholm_adjoint_iff (D r.rev)).mpr (hlow r.rev)
  have hle := sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl hrev_w hrev_up
  have hcl : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦
    isClosed_range_of_deficiency_lt_top ((D s).deficiency_lt_top_iff.mpr
      ((isLowerSemiFredholm_iff_cofg_range (D s)).mp (hlow s)))
  let revE : Fin n ≃ Fin n :=
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
  have hsum1 :
      (∑ r : Fin n, (adjoint (D r.rev)).nullity) = ∑ s : Fin n, (D s).deficiency := by
    rw [← Equiv.sum_comp revE (fun s ↦ (D s).deficiency)]
    exact Finset.sum_congr rfl fun r _ ↦
      (deficiency_eq_nullity_adjoint_of_isClosed_range (hcl r.rev)).symm
  have hsum2 :
      (∑ r : Fin n, (adjoint (D r.rev)).deficiency) = ∑ s : Fin n, (D s).nullity := by
    rw [← Equiv.sum_comp revE (fun s ↦ (D s).nullity)]
    exact Finset.sum_congr rfl fun r _ ↦
      (nullity_eq_deficiency_adjoint_of_isClosed_range (hcl r.rev)).symm
  rwa [hsum1, hsum2] at hle

end MasterNecessity

end

end Papers.arxiv_2112_02350
