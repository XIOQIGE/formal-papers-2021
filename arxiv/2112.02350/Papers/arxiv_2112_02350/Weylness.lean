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
import Papers.arxiv_2112_02350.Preliminaries
import Papers.arxiv_2112_02350.DiagonalInvariants
import Papers.arxiv_2112_02350.TriangularNecessity
import Papers.arxiv_2112_02350.UpperSemiWeyl

/-!
# Lower Semi-Weyl Completions and Perturbation Spectra of $T_n^d(A)$

This module formalizes the lower semi-Weyl half of Section 2 (*Weylness of $T_n^d(A)$*) of Nikola
Sarajlija, *Invertibility properties of operator matrices on Hilbert spaces* (`arXiv:2112.02350`):

- Theorem 2.9: `exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient`,
  `lowerSemiWeyl_necessity_of_exists_upperTriangularOp` (without `SeparableSpace`), and
  `lowerSemiWeyl_completion_implications`.
- Corollary 2.12 (`\label{POSLEDICA3}`, corrected version of Wu–Huang 2020, Theorem 2.6):
  `iInter_lowerSemiWeylSpectrum_enclosure`.
- Theorem 2.14 (`\label{DESNIVEJLn=2}`, corrected version of Zhang–Wu 2012, Theorem 2.6):
  `exists_upperTriangularOp2_isLowerSemiWeyl_of_sufficient`,
  `lowerSemiWeyl2_necessity_of_exists_upperTriangularOp2`, and
  `lowerSemiWeyl2_completion_implications`.
- Corollary 2.15 (`\label{POSLEDICA4}`, corrected version of Zhang–Wu 2012, Corollary 2.8):
  `iInter_lowerSemiWeylSpectrum_upperTriangularOp2_enclosure`.
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

universe u

/-! ### 1. Lower Semi-Weylness of $T_n^d(A)$ (`DESNIVEJL`, `POSLEDICA3`) -/

section LowerSemiWeylGeneral

/-- **Theorem 2.9 (`\label{DESNIVEJL}`, `(i) ⇒ (ii)`)**: sufficient conditions on
$D_1, \dots, D_n$ ($n \ge 2$) on separable complex Hilbert spaces for the existence of a lower
semi-Weyl completion $T_n^d(A) \in \Phi_-^+(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$,
proved by Hilbert-space adjoint duality from Theorem 2.1. -/
theorem exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hlast : (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm)
    (hb : ((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∧
        (∑ s : Fin n, (D s).deficiency) ≤ ∑ s : Fin n, (D s).nullity) ∨
      (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
        (∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤) ∧
        (∀ s : Fin n, s.val + 1 < n → IsClosed ((D s).range : Set (H s))))) :
    ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiWeyl := by
  have : NeZero n := ⟨by omega⟩
  let D' : ∀ i : Fin n, H i.rev →L[ℂ] H i.rev := fun i ↦ adjoint (D i.rev)
  have h0_rev : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  have hD'0 : (D' ⟨0, by omega⟩).IsUpperSemiFredholm := by
    have htr : ∀ {a b : Fin n}, a = b →
        ((adjoint (D b)).IsUpperSemiFredholm → (adjoint (D a)).IsUpperSemiFredholm) := by
      rintro a _ rfl; exact id
    exact htr h0_rev ((isUpperSemiFredholm_adjoint_iff (D ⟨n - 1, by omega⟩)).mpr hlast)
  have hcl_last : IsClosed ((D ⟨n - 1, by omega⟩).range : Set (H ⟨n - 1, by omega⟩)) :=
    isClosed_range_of_deficiency_lt_top (((D ⟨n - 1, by omega⟩).deficiency_lt_top_iff).mpr
      ((isLowerSemiFredholm_iff_cofg_range (D ⟨n - 1, by omega⟩)).mp hlast))
  have hb' :
      ((∀ r : Fin n, 0 < r.val → (D' r).IsUpperSemiFredholm) ∧
        (∑ r : Fin n, (D' r).nullity) ≤ ∑ r : Fin n, (D' r).deficiency) ∨
      (∃ r₀ : Fin n, r₀.val + 1 < n ∧ (D' r₀).deficiency = ⊤ ∧
        (∀ r : Fin n, 0 < r.val → r ≤ r₀ → (D' r).nullity < ⊤) ∧
        (∀ r : Fin n, 0 < r.val → IsClosed ((D' r).range : Set (H r.rev)))) := by
    rcases hb with ⟨hlow_lt, hsum_le⟩ | ⟨j, hj_pos, hj_nul, hdef_ge, hcl_lt⟩
    · left
      have hall_low : ∀ s : Fin n, (D s).IsLowerSemiFredholm := fun s ↦ by
        by_cases hs : s.val + 1 < n
        · exact hlow_lt s hs
        · exact cast_pred_fin (fun t ↦ (D t).IsLowerSemiFredholm)
            (fin_eq_last_of_not_lt hn hs) hlast
      have hall_cl : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦
        isClosed_range_of_deficiency_lt_top (((D s).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range (D s)).mp (hall_low s)))
      let revE : Fin n ≃ Fin n :=
        { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }
      have hsum1 : (∑ r : Fin n, (D' r).nullity) = ∑ s : Fin n, (D s).deficiency := by
        rw [← Equiv.sum_comp revE (fun s ↦ (D s).deficiency)]
        exact Finset.sum_congr rfl fun r _ ↦
          (deficiency_eq_nullity_adjoint_of_isClosed_range (hall_cl r.rev)).symm
      have hsum2 : (∑ r : Fin n, (D' r).deficiency) = ∑ s : Fin n, (D s).nullity := by
        rw [← Equiv.sum_comp revE (fun s ↦ (D s).nullity)]
        exact Finset.sum_congr rfl fun r _ ↦
          (nullity_eq_deficiency_adjoint_of_isClosed_range (hall_cl r.rev)).symm
      exact ⟨fun r _ ↦ (isUpperSemiFredholm_adjoint_iff _).mpr (hall_low r.rev),
        by rw [hsum1, hsum2]; exact hsum_le⟩
    · right
      have hall_cl : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦ by
        by_cases hs : s.val + 1 < n
        · exact hcl_lt s hs
        · exact cast_pred_fin (fun t ↦ IsClosed ((D t).range : Set (H t)))
            (fin_eq_last_of_not_lt hn hs) hcl_last
      let r₀ := j.rev
      have hr₀_lt : r₀.val + 1 < n := by simp [r₀, Fin.val_rev]; omega
      have hr₀_def : (D' r₀).deficiency = ⊤ := by
        dsimp [D', r₀]
        rw [Fin.rev_rev, ← nullity_eq_deficiency_adjoint_of_isClosed_range (hall_cl j)]
        exact hj_nul
      refine ⟨r₀, hr₀_lt, hr₀_def, fun r hr_pos hrr₀ ↦ ?_, fun r _ ↦
        (isClosed_range_iff_isClosed_range_adjoint (D r.rev)).mp (hall_cl r.rev)⟩
      dsimp [D']
      rw [← deficiency_eq_nullity_adjoint_of_isClosed_range (hall_cl r.rev)]
      have hjr : j ≤ r.rev := by
        have := Fin.rev_le_rev.mpr hrr₀
        simpa [r₀] using this
      have hr_lt : r.rev.val + 1 < n := by simp [Fin.val_rev]; omega
      exact hdef_ge r.rev hjr hr_lt
  obtain ⟨B, hBw⟩ := exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient hn hD'0 hb'
  let A : UpperTriangularEntries H := unrevUpperTriangularEntries B
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  have hadj_eq :
      adjoint (upperTriangularOp D A) =
        ((e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H).comp
          (upperTriangularOp D' B)).comp
          (e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)) := by
    have hconj := upperTriangularOp_adjoint_conj D A
    rw [revUpperTriangularEntries_unrev] at hconj
    have hcomp :
        ((e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H).comp
          (e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev))).comp
          (adjoint (upperTriangularOp D A)) =
        (e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H).comp
          ((upperTriangularOp D' B).comp
            (e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev))) := by
      rw [ContinuousLinearMap.comp_assoc, hconj]
    refine DFunLike.ext _ _ fun y ↦ ?_
    simpa [e] using DFunLike.congr_fun hcomp y
  have hadj_w : (adjoint (upperTriangularOp D A)).IsUpperSemiWeyl := by
    rw [hadj_eq]
    exact (hBw.equiv_comp e.symm).comp_equiv e
  exact ⟨A, (isUpperSemiWeyl_adjoint_iff _).mp hadj_w⟩

/-- **Theorem 2.9 (`\label{DESNIVEJL}`, `(ii) ⇒ (iii)`)**: necessary conditions on
$D_1, \dots, D_n$ ($n \ge 2$) for the existence of a lower semi-Weyl completion
$T_n^d(A) \in \Phi_-^+(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$, valid without assuming
separability of $\mathcal{H}_1, \dots, \mathcal{H}_n$. -/
theorem lowerSemiWeyl_necessity_of_exists_upperTriangularOp
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hex : ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiWeyl) :
    (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
      (((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∧
          (∑ s : Fin n, (D s).deficiency) ≤ ∑ s : Fin n, (D s).nullity) ∨
        (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
          ∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤)) := by
  have : NeZero n := ⟨by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  rcases hex with ⟨A, hw⟩
  rcases master_lowerSemiFredholm_necessity hw.isLowerSemiFredholm with
    hall_low | ⟨j, hj_pos, hj_nul, hj_low, hj_after⟩
  · exact ⟨hall_low ilast,
      Or.inl ⟨fun s _ ↦ hall_low s, sum_deficiency_le_sum_nullity_of_isLowerSemiWeyl hw hall_low⟩⟩
  · have hjl : j ≤ ilast := by change j.val ≤ n - 1; have := j.isLt; omega
    have hlast : (D ilast).IsLowerSemiFredholm := by
      rcases eq_or_lt_of_le hjl with hjeq | hlt
      · cases hjeq; exact hj_low
      · exact (hj_after _ hlt).isLowerSemiFredholm
    refine ⟨hlast, Or.inr ⟨j, hj_pos, hj_nul, fun s hjs _ ↦ ?_⟩⟩
    rcases eq_or_lt_of_le hjs with hjeq | hlt
    · subst hjeq
      exact ((D j).deficiency_lt_top_iff).mpr
        ((isLowerSemiFredholm_iff_cofg_range (D j)).mp hj_low)
    · exact ((D s).deficiency_lt_top_iff).mpr
        ((isLowerSemiFredholm_iff_cofg_range (D s)).mp (hj_after s hlt).isLowerSemiFredholm)

/-- **Theorem 2.9 (`\label{DESNIVEJL}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: full implication chain
characterizing lower semi-Weyl completions of $T_n^d(A)$ on separable complex Hilbert spaces. -/
theorem lowerSemiWeyl_completion_implications
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (((D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
        (((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∧
            (∑ s : Fin n, (D s).deficiency) ≤ ∑ s : Fin n, (D s).nullity) ∨
          (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
            (∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤) ∧
            (∀ s : Fin n, s.val + 1 < n → IsClosed ((D s).range : Set (H s)))))) →
      (∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiWeyl)) ∧
    ((∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiWeyl) →
      ((D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
        (((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∧
            (∑ s : Fin n, (D s).deficiency) ≤ ∑ s : Fin n, (D s).nullity) ∨
          (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
            ∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤)))) :=
  ⟨fun ⟨hl, hb⟩ ↦ exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient hn hl hb,
   lowerSemiWeyl_necessity_of_exists_upperTriangularOp hn⟩

/-- **Corollary 2.12 (`\label{POSLEDICA3}`, corrected version of Wu–Huang 2020, Theorem 2.6)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_n} \sigma_{sw}(T_n^d(A))$ ($n \ge 2$). -/
theorem iInter_lowerSemiWeylSpectrum_enclosure
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (k < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ∪
        {μ : ℂ | (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).nullity) <
          ∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).deficiency} ⊆
      ⋂ A : UpperTriangularEntries H, lowerSemiWeylSpectrum ℂ (upperTriangularOp D A)) ∧
    ((⋂ A : UpperTriangularEntries H, lowerSemiWeylSpectrum ℂ (upperTriangularOp D A)) ⊆
      lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (k < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ∪
        {μ : ℂ | (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).nullity) <
          ∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).deficiency} ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))})) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A hAw ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp_sub_smul_one] at hAw
    rcases lowerSemiWeyl_necessity_of_exists_upperTriangularOp hn ⟨A, hAw⟩ with ⟨hl, hb⟩
    rcases hμ with (hμn | hμΔ) | hμlast
    · exact hμn hl
    · rw [Set.mem_iUnion₂] at hμΔ
      rcases hμΔ with ⟨k, hk_lt, hk_def, hk_sum⟩
      rcases hb with ⟨hlow_lt, _⟩ | ⟨j, _, hj_nul, hdef_ge⟩
      · exact (((D k - μ • 1).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range _).mp (hlow_lt k hk_lt))).ne hk_def
      · by_cases hjk : j ≤ k
        · exact (hdef_ge k hjk hk_lt).ne hk_def
        · have hkj : k < j := not_le.mp hjk
          have hall := (finset_sum_enat_lt_top_iff _ _).mp hk_sum
          exact (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)).ne hj_nul
    · rcases hb with ⟨_, hle⟩ | ⟨j, _, hj_nul, _⟩
      · exact not_lt_of_ge hle hμlast
      · have htop : (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).nullity) = ⊤ := by
          by_contra hne
          exact ((finset_sum_enat_lt_top_iff _ _).mp (lt_top_iff_ne_top.mpr hne) j
            (Finset.mem_univ j)).ne hj_nul
        rw [Set.mem_ofPred_eq, htop] at hμlast
        exact not_top_lt hμlast
  · by_contra hnot
    let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
    have hlast : (Dμ ⟨n - 1, by omega⟩).IsLowerSemiFredholm := by
      by_contra hln
      exact hnot (Or.inl (Or.inl (Or.inl hln)))
    have hnot_Δ (k : Fin n) (hk : k.val + 1 < n) :
        ¬ ((Dμ k).deficiency = ⊤ ∧
          (∑ s ∈ Finset.univ.filter (k < ·), (Dμ s).nullity) < ⊤) := fun h ↦
      hnot (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h⟩))))
    have hnot_last : ¬ ((∑ s : Fin n, (Dμ s).nullity) < ∑ s : Fin n, (Dμ s).deficiency) :=
      fun h ↦ hnot (Or.inl (Or.inr h))
    have hcl_lt (k : Fin n) (hk : k.val + 1 < n) : IsClosed ((Dμ k).range : Set (H k)) := by
      by_contra hnc
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hnc⟩))
    classical
    have hb :
        ((∀ s : Fin n, s.val + 1 < n → (Dμ s).IsLowerSemiFredholm) ∧
          (∑ s : Fin n, (Dμ s).deficiency) ≤ ∑ s : Fin n, (Dμ s).nullity) ∨
        (∃ j : Fin n, 0 < j.val ∧ (Dμ j).nullity = ⊤ ∧
          (∀ s : Fin n, j ≤ s → s.val + 1 < n → (Dμ s).deficiency < ⊤) ∧
          (∀ s : Fin n, s.val + 1 < n → IsClosed ((Dμ s).range : Set (H s)))) := by
      by_cases hex : ∃ j : Fin n, 0 < j.val ∧ (Dμ j).nullity = ⊤
      · right
        obtain ⟨j₀, ⟨hj₀_pos, hj₀_nul⟩, hj₀_max⟩ := exists_max_fin hex
        refine ⟨j₀, hj₀_pos, hj₀_nul, fun s hjs hs_lt ↦ ?_, hcl_lt⟩
        have hsum_lt : (∑ r ∈ Finset.univ.filter (s < ·), (Dμ r).nullity) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hsr : s < r := (Finset.mem_filter.mp hr).2
          have hjr : j₀ < r := lt_of_le_of_lt hjs hsr
          have hr_pos : 0 < r.val := by omega
          exact lt_top_iff_ne_top.mpr fun htop ↦ hj₀_max r hjr ⟨hr_pos, htop⟩
        exact lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ s hs_lt ⟨htop, hsum_lt⟩
      · left
        push Not at hex
        refine ⟨fun k hk_lt ↦ ?_, not_lt.mp hnot_last⟩
        have hsum_lt : (∑ r ∈ Finset.univ.filter (k < ·), (Dμ r).nullity) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hkr : k < r := (Finset.mem_filter.mp hr).2
          exact lt_top_iff_ne_top.mpr (hex r (by omega))
        have hdef_lt : (Dμ k).deficiency < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ k hk_lt ⟨htop, hsum_lt⟩
        exact (isLowerSemiFredholm_iff_cofg_range (Dμ k)).mpr
          (((Dμ k).deficiency_lt_top_iff).mp hdef_lt)
    obtain ⟨A, hAw⟩ := exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient hn hlast hb
    have hmem := Set.mem_iInter.mp hμ A
    rw [mem_lowerSemiWeylSpectrum_iff, upperTriangularOp_sub_smul_one] at hmem
    exact hmem hAw

end LowerSemiWeylGeneral

/-! ### 2. $n = 2$ Specialization for Lower Semi-Weylness (`DESNIVEJLn=2`, `POSLEDICA4`) -/

section LowerSemiWeylTwo

/-- **Theorem 2.14 (`\label{DESNIVEJLn=2}`, `(i) ⇒ (ii)`)**: corrected $2 \times 2$ sufficiency
criterion for lower semi-Weyl completion (Zhang–Wu 2012, Theorem 2.6). -/
theorem exists_upperTriangularOp2_isLowerSemiWeyl_of_sufficient
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (h2 : D₂.IsLowerSemiFredholm)
    (hb : (D₁.IsLowerSemiFredholm ∧ D₁.deficiency + D₂.deficiency ≤ D₁.nullity + D₂.nullity) ∨
      (D₂.nullity = ⊤ ∧ IsClosed (D₁.range : Set H₁))) :
    ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiWeyl := by
  rw [exists_upperTriangularOp2_isLowerSemiWeyl_iff]
  refine exists_upperTriangularOp_isLowerSemiWeyl_of_sufficient (le_refl 2) h2 ?_
  rcases hb with ⟨hD₁, hle⟩ | ⟨hnul₂, hcl₁⟩
  · left
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · fin_cases s
      · exact hD₁
      · simp at hs
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      exact hle
  · right
    refine ⟨1, by decide, hnul₂, fun s h1s hs_lt ↦ by omega, fun s hs ↦ ?_⟩
    fin_cases s
    · exact hcl₁
    · simp at hs

/-- **Theorem 2.14 (`\label{DESNIVEJLn=2}`, `(ii) ⇒ (iii)`)**: $2 \times 2$ necessity criterion
for lower semi-Weyl completion (valid without separability). -/
theorem lowerSemiWeyl2_necessity_of_exists_upperTriangularOp2
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (hex : ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiWeyl) :
    D₂.IsLowerSemiFredholm ∧
      ((D₁.IsLowerSemiFredholm ∧ D₁.deficiency + D₂.deficiency ≤ D₁.nullity + D₂.nullity) ∨
        D₂.nullity = ⊤) := by
  rw [exists_upperTriangularOp2_isLowerSemiWeyl_iff] at hex
  rcases lowerSemiWeyl_necessity_of_exists_upperTriangularOp (le_refl 2) hex with ⟨h2, hb⟩
  refine ⟨h2, ?_⟩
  rcases hb with ⟨hlow, hle⟩ | ⟨j, hj_pos, hj_nul, _⟩
  · left
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
    exact ⟨hlow 0 (by decide), hle⟩
  · right
    fin_cases j
    · simp at hj_pos
    · exact hj_nul

/-- **Theorem 2.14 (`\label{DESNIVEJLn=2}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: corrected
$2 \times 2$ lower semi-Weyl completion theorem. -/
theorem lowerSemiWeyl2_completion_implications
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    ((D₂.IsLowerSemiFredholm ∧
        ((D₁.IsLowerSemiFredholm ∧ D₁.deficiency + D₂.deficiency ≤ D₁.nullity + D₂.nullity) ∨
          (D₂.nullity = ⊤ ∧ IsClosed (D₁.range : Set H₁)))) →
      (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiWeyl)) ∧
    ((∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiWeyl) →
      (D₂.IsLowerSemiFredholm ∧
        ((D₁.IsLowerSemiFredholm ∧ D₁.deficiency + D₂.deficiency ≤ D₁.nullity + D₂.nullity) ∨
          D₂.nullity = ⊤))) :=
  ⟨fun ⟨h2, hb⟩ ↦ exists_upperTriangularOp2_isLowerSemiWeyl_of_sufficient h2 hb,
   lowerSemiWeyl2_necessity_of_exists_upperTriangularOp2⟩

/-- **Corollary 2.15 (`\label{POSLEDICA4}`, corrected version of Zhang–Wu 2012, Corollary 2.8)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_2} \sigma_{sw}(T_2^d(A))$. -/
theorem iInter_lowerSemiWeylSpectrum_upperTriangularOp2_enclosure
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (lowerSemiFredholmSpectrum ℂ D₂ ∪
        {μ : ℂ | (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
          (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤} ∪
        {μ : ℂ |
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity <
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency} ⊆
      ⋂ A₁₂ : H₂ →L[ℂ] H₁, lowerSemiWeylSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ∧
    ((⋂ A₁₂ : H₂ →L[ℂ] H₁, lowerSemiWeylSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ⊆
      lowerSemiFredholmSpectrum ℂ D₂ ∪
        {μ : ℂ | (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
          (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤} ∪
        {μ : ℂ |
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity <
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency} ∪
        {μ : ℂ | ¬ IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁)}) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A₁₂ hAw ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp2_sub_smul_one] at hAw
    rcases lowerSemiWeyl2_necessity_of_exists_upperTriangularOp2 ⟨A₁₂, hAw⟩ with ⟨h2, hb⟩
    rcases hμ with (hμ2 | ⟨h1_def, h2_nul⟩) | hlt
    · exact hμ2 h2
    · rcases hb with ⟨h1_low, _⟩ | h2_top
      · exact (((D₁ - μ • 1).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range _).mp h1_low)).ne h1_def
      · exact h2_nul.ne h2_top
    · rcases hb with ⟨_, hle⟩ | h2_top
      · exact not_lt_of_ge hle hlt
      · rw [Set.mem_ofPred_eq, h2_top, add_top] at hlt
        exact not_top_lt hlt
  · by_contra hnot
    have h2 : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).IsLowerSemiFredholm := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl h)))
    have hcl₁ : IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁) := by
      by_contra h; exact hnot (Or.inr h)
    have hb :
        ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).IsLowerSemiFredholm ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency ≤
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity) ∨
        ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
          IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁)) := by
      by_cases hnul₂ : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤
      · exact Or.inr ⟨hnul₂, hcl₁⟩
      · left
        have hnul₂_lt : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤ := lt_top_iff_ne_top.mpr hnul₂
        have hdef₁_lt : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot (Or.inl (Or.inl (Or.inr ⟨htop, hnul₂_lt⟩)))
        have hle :
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency ≤
              (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity :=
          not_lt.mp fun hlt ↦ hnot (Or.inl (Or.inr hlt))
        exact ⟨(isLowerSemiFredholm_iff_cofg_range _).mpr
          (((D₁ - μ • 1).deficiency_lt_top_iff).mp hdef₁_lt), hle⟩
    obtain ⟨A₁₂, hAw⟩ := exists_upperTriangularOp2_isLowerSemiWeyl_of_sufficient h2 hb
    have hmem := Set.mem_iInter.mp hμ A₁₂
    rw [mem_lowerSemiWeylSpectrum_iff, upperTriangularOp2_sub_smul_one] at hmem
    exact hmem hAw

end LowerSemiWeylTwo

end Papers.arxiv_2112_02350
