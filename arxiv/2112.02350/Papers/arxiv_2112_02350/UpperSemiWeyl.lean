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
import Papers.arxiv_2112_02350.HilbertSplitting
import Papers.arxiv_2112_02350.TriangularNecessity

/-!
# Upper Semi-Weyl Completions and Perturbation Spectra of $T_n^d(A)$

This module formalizes the upper semi-Weyl half of Section 2 (*Weylness of $T_n^d(A)$*) of Nikola
Sarajlija, *Invertibility properties of operator matrices on Hilbert spaces* (`arXiv:2112.02350`):

- Theorem 2.1 & Remark 2.4:
  `exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient`,
  `upperSemiWeyl_necessity_of_exists_upperTriangularOp` (without `SeparableSpace`),
  and `upperSemiWeyl_completion_implications`.
- Corollary 2.5 (`\label{POSLEDICA}`, corrected version of Wu–Huang, *Acta Math. Sin.* 2020,
  Theorem 2.5): `iInter_upperSemiWeylSpectrum_enclosure`.
- Theorem 2.7 (`\label{LEVIVEJLn=2}`, corrected version of Zhang–Wu, *J. Math. Anal. Appl.* 2012,
  Theorem 2.5): `exists_upperTriangularOp2_isUpperSemiWeyl_of_sufficient`,
  `upperSemiWeyl2_necessity_of_exists_upperTriangularOp2`, and
  `upperSemiWeyl2_completion_implications`.
- Corollary 2.8 (`\label{POSLEDICA2}`, corrected version of Zhang–Wu 2012, Corollary 2.7):
  `iInter_upperSemiWeylSpectrum_upperTriangularOp2_enclosure`.
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

universe u

/-! ### 1. Upper Semi-Weylness of $T_n^d(A)$ (`LEVIVEJL`, `VAZISVUDA`, `POSLEDICA`) -/

section UpperSemiWeylGeneral

/-- **Theorem 2.1 (`\label{LEVIVEJL}`, `(i) ⇒ (ii)`)**: sufficient conditions on
$D_1, \dots, D_n$ ($n \ge 2$) on separable complex Hilbert spaces for the existence of an upper
semi-Weyl completion $T_n^d(A) \in \Phi_+^-(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$. -/
theorem exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (h0 : (D ⟨0, by omega⟩).IsUpperSemiFredholm)
    (hb : ((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∧
        (∑ s : Fin n, (D s).nullity) ≤ ∑ s : Fin n, (D s).deficiency) ∨
      (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
        (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
        (∀ s : Fin n, 0 < s.val → IsClosed ((D s).range : Set (H s))))) :
    ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiWeyl := by
  have : NeZero n := ⟨by omega⟩
  have h0' : (D 0).IsUpperSemiFredholm := h0
  rcases hb with ⟨hup_pos, hsum_le⟩ | ⟨j, _, hj_def, hnul_pos, hcl_pos⟩
  · have hall_up : ∀ s : Fin n, (D s).IsUpperSemiFredholm := fun s ↦ by
      by_cases hs : s = 0
      · subst hs; exact h0'
      · exact hup_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs))
    exact ⟨zeroEntries H, isUpperSemiWeyl_upperTriangularOp_zero hall_up hsum_le⟩
  · have hcl_all : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦ by
      by_cases hs : s = 0
      · subst hs; exact h0'.isClosed_range
      · exact hcl_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs))
    have hnul_le : ∀ s : Fin n, s ≤ j → (D s).nullity < ⊤ := fun s hsj ↦ by
      by_cases hs : s = 0
      · subst hs; exact ((D 0).nullity_lt_top_iff).mpr h0'.finite_ker
      · exact hnul_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs)) hsj
    obtain ⟨A, hA⟩ := exists_single_row_completion_upperSemiFredholm hcl_all hj_def hnul_le
    obtain ⟨hT_up, _, hT_ext⟩ := hA (upperTriangularOp D A) (upperTriangularOp_apply D A)
    exact ⟨A, (isUpperSemiWeyl_iff _).mpr ⟨hT_up, hT_ext ▸ bot_le⟩⟩

/-- **Theorem 2.1 (`\label{LEVIVEJL}`, `(ii) ⇒ (iii)`) & Remark 2.4**:
necessary conditions on $D_1, \dots, D_n$ ($n \ge 2$) for the existence of an upper semi-Weyl
completion $T_n^d(A) \in \Phi_+^-(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$, valid
without assuming separability of $\mathcal{H}_1, \dots, \mathcal{H}_n$. -/
theorem upperSemiWeyl_necessity_of_exists_upperTriangularOp
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hex : ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiWeyl) :
    (D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
      (((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∧
          (∑ s : Fin n, (D s).nullity) ≤ ∑ s : Fin n, (D s).deficiency) ∨
        (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
          ∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤)) := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨A, hw⟩
  have h0 : (D 0).IsUpperSemiFredholm :=
    upperSemiFredholm_topLeft_of_upperTriangularOp hw.isUpperSemiFredholm
  refine ⟨h0, ?_⟩
  rcases master_upperSemiFredholm_necessity hw.isUpperSemiFredholm with
    ⟨hall_up, _⟩ | ⟨j, hj_lt, hj_def, hj_up, hj_before⟩
  · left
    exact ⟨fun s _ ↦ hall_up s, sum_nullity_le_sum_deficiency_of_isUpperSemiWeyl hw hall_up⟩
  · right
    refine ⟨j, hj_lt, hj_def, fun s _ hsj ↦ ?_⟩
    rcases eq_or_lt_of_le hsj with rfl | hlt
    · exact ((D s).nullity_lt_top_iff).mpr hj_up.finite_ker
    · exact ((D s).nullity_lt_top_iff).mpr (hj_before s hlt).isUpperSemiFredholm.finite_ker

/-- **Theorem 2.1 (`\label{LEVIVEJL}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: full implication chain
characterizing upper semi-Weyl completions of $T_n^d(A)$ on separable complex Hilbert spaces. -/
theorem upperSemiWeyl_completion_implications
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
        (((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∧
            (∑ s : Fin n, (D s).nullity) ≤ ∑ s : Fin n, (D s).deficiency) ∨
          (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
            (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
            (∀ s : Fin n, 0 < s.val → IsClosed ((D s).range : Set (H s)))))) →
      (∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiWeyl)) ∧
    ((∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiWeyl) →
      ((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
        (((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∧
            (∑ s : Fin n, (D s).nullity) ≤ ∑ s : Fin n, (D s).deficiency) ∨
          (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
            ∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤)))) :=
  ⟨fun ⟨h0, hb⟩ ↦ exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient hn h0 hb,
   upperSemiWeyl_necessity_of_exists_upperTriangularOp hn⟩

/-- **Corollary 2.5 (`\label{POSLEDICA}`, corrected version of Wu–Huang 2020, Theorem 2.5)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_n} \sigma_{aw}(T_n^d(A))$ ($n \ge 2$). -/
theorem iInter_upperSemiWeylSpectrum_enclosure
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < k),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤}) ∪
        {μ : ℂ | (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) <
          ∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).nullity} ⊆
      ⋂ A : UpperTriangularEntries H, upperSemiWeylSpectrum ℂ (upperTriangularOp D A)) ∧
    ((⋂ A : UpperTriangularEntries H, upperSemiWeylSpectrum ℂ (upperTriangularOp D A)) ⊆
      upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < k),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤}) ∪
        {μ : ℂ | (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) <
          ∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).nullity} ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))})) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A hAw ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp_sub_smul_one] at hAw
    rcases upperSemiWeyl_necessity_of_exists_upperTriangularOp hn ⟨A, hAw⟩ with ⟨h0, hb⟩
    rcases hμ with (hμ0 | hμΔ) | hμlast
    · exact hμ0 h0
    · rw [Set.mem_iUnion₂] at hμΔ
      rcases hμΔ with ⟨k, hk_pos, hk_nul, hk_sum⟩
      rcases hb with ⟨hup_pos, _⟩ | ⟨j, _, hj_def, hnul_le⟩
      · exact (((D k - μ • 1).nullity_lt_top_iff).mpr (hup_pos k hk_pos).finite_ker).ne hk_nul
      · by_cases hkj : k ≤ j
        · exact (hnul_le k hk_pos hkj).ne hk_nul
        · have hjk : j < k := not_le.mp hkj
          have hall := (finset_sum_enat_lt_top_iff _ _).mp hk_sum
          exact (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)).ne hj_def
    · rcases hb with ⟨_, hle⟩ | ⟨j, _, hj_def, _⟩
      · exact not_lt_of_ge hle hμlast
      · have htop : (∑ s : Fin n, (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) = ⊤ := by
          by_contra hne
          exact ((finset_sum_enat_lt_top_iff _ _).mp (lt_top_iff_ne_top.mpr hne) j
            (Finset.mem_univ j)).ne hj_def
        rw [Set.mem_ofPred_eq, htop] at hμlast
        exact not_top_lt hμlast
  · by_contra hnot
    let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
    have h0 : (Dμ ⟨0, by omega⟩).IsUpperSemiFredholm := by
      by_contra h0n
      exact hnot (Or.inl (Or.inl (Or.inl h0n)))
    have hnot_Δ (k : Fin n) (hk : 0 < k.val) :
        ¬ ((Dμ k).nullity = ⊤ ∧
          (∑ s ∈ Finset.univ.filter (· < k), (Dμ s).deficiency) < ⊤) := fun h ↦
      hnot (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h⟩))))
    have hnot_last : ¬ ((∑ s : Fin n, (Dμ s).deficiency) < ∑ s : Fin n, (Dμ s).nullity) :=
      fun h ↦ hnot (Or.inl (Or.inr h))
    have hcl_pos (k : Fin n) (hk : 0 < k.val) : IsClosed ((Dμ k).range : Set (H k)) := by
      by_contra hnc
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hnc⟩))
    classical
    have hb :
        ((∀ s : Fin n, 0 < s.val → (Dμ s).IsUpperSemiFredholm) ∧
          (∑ s : Fin n, (Dμ s).nullity) ≤ ∑ s : Fin n, (Dμ s).deficiency) ∨
        (∃ j : Fin n, j.val + 1 < n ∧ (Dμ j).deficiency = ⊤ ∧
          (∀ s : Fin n, 0 < s.val → s ≤ j → (Dμ s).nullity < ⊤) ∧
          (∀ s : Fin n, 0 < s.val → IsClosed ((Dμ s).range : Set (H s)))) := by
      by_cases hex : ∃ j : Fin n, j.val + 1 < n ∧ (Dμ j).deficiency = ⊤
      · right
        obtain ⟨j₀, ⟨hj₀_lt, hj₀_def⟩, hj₀_min⟩ := exists_min_fin hex
        refine ⟨j₀, hj₀_lt, hj₀_def, fun s hs_pos hsj ↦ ?_, hcl_pos⟩
        have hsum_lt : (∑ r ∈ Finset.univ.filter (· < s), (Dμ r).deficiency) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hrs : r < s := (Finset.mem_filter.mp hr).2
          have hrj : r < j₀ := lt_of_lt_of_le hrs hsj
          have hr_lt_n : r.val + 1 < n := by omega
          exact lt_top_iff_ne_top.mpr fun htop ↦ hj₀_min r hrj ⟨hr_lt_n, htop⟩
        exact lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ s hs_pos ⟨htop, hsum_lt⟩
      · left
        push Not at hex
        refine ⟨fun k hk_pos ↦ ?_, not_lt.mp hnot_last⟩
        have hsum_lt : (∑ r ∈ Finset.univ.filter (· < k), (Dμ r).deficiency) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hrk : r < k := (Finset.mem_filter.mp hr).2
          exact lt_top_iff_ne_top.mpr (hex r (by omega))
        have hnul_lt : (Dμ k).nullity < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ k hk_pos ⟨htop, hsum_lt⟩
        exact .of_isClosed_range_of_finite_ker (Dμ k) (hcl_pos k hk_pos)
          (((Dμ k).nullity_lt_top_iff).mp hnul_lt)
    obtain ⟨A, hAw⟩ := exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient hn h0 hb
    have hmem := Set.mem_iInter.mp hμ A
    rw [mem_upperSemiWeylSpectrum_iff, upperTriangularOp_sub_smul_one] at hmem
    exact hmem hAw

end UpperSemiWeylGeneral

/-! ### 2. $n = 2$ Specialization for Upper Semi-Weylness (`LEVIVEJLn=2`, `POSLEDICA2`) -/

section UpperSemiWeylTwo

/-- **Theorem 2.7 (`\label{LEVIVEJLn=2}`, `(i) ⇒ (ii)`)**: corrected $2 \times 2$ sufficiency
criterion for upper semi-Weyl completion (Zhang–Wu 2012, Theorem 2.5). -/
theorem exists_upperTriangularOp2_isUpperSemiWeyl_of_sufficient
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (h1 : D₁.IsUpperSemiFredholm)
    (hb : (D₂.IsUpperSemiFredholm ∧ D₁.nullity + D₂.nullity ≤ D₁.deficiency + D₂.deficiency) ∨
      (D₁.deficiency = ⊤ ∧ IsClosed (D₂.range : Set H₂))) :
    ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl := by
  rw [exists_upperTriangularOp2_isUpperSemiWeyl_iff]
  refine exists_upperTriangularOp_isUpperSemiWeyl_of_sufficient (le_refl 2) h1 ?_
  rcases hb with ⟨hD₂, hle⟩ | ⟨hdef₁, hcl₂⟩
  · left
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · fin_cases s
      · simp at hs
      · exact hD₂
    · rw [Fin.sum_univ_two, Fin.sum_univ_two]
      exact hle
  · right
    refine ⟨0, by decide, hdef₁, fun s hs hs0 ↦ by omega, fun s hs ↦ ?_⟩
    fin_cases s
    · simp at hs
    · exact hcl₂

/-- **Theorem 2.7 (`\label{LEVIVEJLn=2}`, `(ii) ⇒ (iii)`)**: $2 \times 2$ necessity criterion for
upper semi-Weyl completion (valid without separability). -/
theorem upperSemiWeyl2_necessity_of_exists_upperTriangularOp2
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (hex : ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl) :
    D₁.IsUpperSemiFredholm ∧
      ((D₂.IsUpperSemiFredholm ∧ D₁.nullity + D₂.nullity ≤ D₁.deficiency + D₂.deficiency) ∨
        D₁.deficiency = ⊤) := by
  rw [exists_upperTriangularOp2_isUpperSemiWeyl_iff] at hex
  rcases upperSemiWeyl_necessity_of_exists_upperTriangularOp (le_refl 2) hex with ⟨h1, hb⟩
  refine ⟨h1, ?_⟩
  rcases hb with ⟨hup, hle⟩ | ⟨j, hj_lt, hj_def, _⟩
  · left
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hle
    exact ⟨hup 1 (by decide), hle⟩
  · right
    fin_cases j
    · exact hj_def
    · simp at hj_lt

/-- **Theorem 2.7 (`\label{LEVIVEJLn=2}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: corrected $2 \times 2$
upper semi-Weyl completion theorem. -/
theorem upperSemiWeyl2_completion_implications
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    ((D₁.IsUpperSemiFredholm ∧
        ((D₂.IsUpperSemiFredholm ∧ D₁.nullity + D₂.nullity ≤ D₁.deficiency + D₂.deficiency) ∨
          (D₁.deficiency = ⊤ ∧ IsClosed (D₂.range : Set H₂)))) →
      (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl)) ∧
    ((∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl) →
      (D₁.IsUpperSemiFredholm ∧
        ((D₂.IsUpperSemiFredholm ∧ D₁.nullity + D₂.nullity ≤ D₁.deficiency + D₂.deficiency) ∨
          D₁.deficiency = ⊤))) :=
  ⟨fun ⟨h1, hb⟩ ↦ exists_upperTriangularOp2_isUpperSemiWeyl_of_sufficient h1 hb,
   upperSemiWeyl2_necessity_of_exists_upperTriangularOp2⟩

/-- **Corollary 2.8 (`\label{POSLEDICA2}`, corrected version of Zhang–Wu 2012, Corollary 2.7)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_2} \sigma_{aw}(T_2^d(A))$. -/
theorem iInter_upperSemiWeylSpectrum_upperTriangularOp2_enclosure
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (upperSemiFredholmSpectrum ℂ D₁ ∪
        {μ : ℂ | (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤} ∪
        {μ : ℂ |
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency <
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity} ⊆
      ⋂ A₁₂ : H₂ →L[ℂ] H₁, upperSemiWeylSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ∧
    ((⋂ A₁₂ : H₂ →L[ℂ] H₁, upperSemiWeylSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ⊆
      upperSemiFredholmSpectrum ℂ D₁ ∪
        {μ : ℂ | (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤} ∪
        {μ : ℂ |
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency <
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity} ∪
        {μ : ℂ | ¬ IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂)}) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A₁₂ hAw ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp2_sub_smul_one] at hAw
    rcases upperSemiWeyl2_necessity_of_exists_upperTriangularOp2 ⟨A₁₂, hAw⟩ with ⟨h1, hb⟩
    rcases hμ with (hμ1 | ⟨h2_nul, h1_def⟩) | hlt
    · exact hμ1 h1
    · rcases hb with ⟨h2_up, _⟩ | h1_top
      · exact (((D₂ - μ • 1).nullity_lt_top_iff).mpr h2_up.finite_ker).ne h2_nul
      · exact h1_def.ne h1_top
    · rcases hb with ⟨_, hle⟩ | h1_top
      · exact not_lt_of_ge hle hlt
      · rw [Set.mem_ofPred_eq, h1_top, top_add] at hlt
        exact not_top_lt hlt
  · by_contra hnot
    have h1 : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).IsUpperSemiFredholm := by
      by_contra h; exact hnot (Or.inl (Or.inl (Or.inl h)))
    have hcl₂ : IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂) := by
      by_contra h; exact hnot (Or.inr h)
    have hb :
        ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).IsUpperSemiFredholm ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity ≤
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency) ∨
        ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
          IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂)) := by
      by_cases hdef₁ : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤
      · exact Or.inr ⟨hdef₁, hcl₂⟩
      · left
        have hdef₁_lt : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤ := lt_top_iff_ne_top.mpr hdef₁
        have hnul₂_lt : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot (Or.inl (Or.inl (Or.inr ⟨htop, hdef₁_lt⟩)))
        have hle : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).nullity + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity ≤
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency + (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).deficiency :=
          not_lt.mp fun hlt ↦ hnot (Or.inl (Or.inr hlt))
        exact ⟨.of_isClosed_range_of_finite_ker _ hcl₂
          (((D₂ - μ • 1).nullity_lt_top_iff).mp hnul₂_lt), hle⟩
    obtain ⟨A₁₂, hAw⟩ := exists_upperTriangularOp2_isUpperSemiWeyl_of_sufficient h1 hb
    have hmem := Set.mem_iInter.mp hμ A₁₂
    rw [mem_upperSemiWeylSpectrum_iff, upperTriangularOp2_sub_smul_one] at hmem
    exact hmem hAw

end UpperSemiWeylTwo

end Papers.arxiv_2112_02350
