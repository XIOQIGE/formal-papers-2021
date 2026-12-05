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

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Fredholm.SemiFredholm
public import PaperLib.Analysis.Fredholm.SemiWeylSpectra
public import Papers.arxiv_2112_02350.Defs

import Papers.arxiv_2112_02350.Preliminaries
import Papers.arxiv_2112_02350.DiagonalInvariants
import Papers.arxiv_2112_02350.HilbertSplitting
import Papers.arxiv_2112_02350.TriangularNecessity

/-!
# Semi-Fredholm Completions and Perturbation Spectra of $T_n^d(A)$

This module formalizes the upper and lower semi-Fredholm completion results in Subsection 2.1
(*Fredholmness of $T_n^d(A)$*) of Nikola Sarajlija, *Invertibility properties of operator matrices
on Hilbert spaces* (`arXiv:2112.02350`):

- **Theorem 2.16 & Remark 2.19**:
  `exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient`,
  `upperSemiFredholm_necessity_of_exists_upperTriangularOp` (without `SeparableSpace`),
  `upperSemiFredholm_completion_implications`.
- **Corollary 2.20 (`\label{POSLEDICA5}`, corrected Wu–Huang 2020, Theorem 1)**:
  `iInter_upperSemiFredholmSpectrum_enclosure`.
- **Theorem 2.22 (`\label{LEVIFREDHOLMn=2}`, corrected Zhang–Wu 2012, Theorem 2.10) &
  Corollary 2.23 (`\label{POSLEDICA6}`, corrected Zhang–Wu 2012, Corollary 2.12)**:
  `exists_upperTriangularOp2_isUpperSemiFredholm_of_sufficient`,
  `upperSemiFredholm2_necessity_of_exists_upperTriangularOp2`,
  `upperSemiFredholm2_completion_implications`,
  `iInter_upperSemiFredholmSpectrum_upperTriangularOp2_enclosure`.
- **Theorem 2.24 & Corollary 2.27 (`\label{POSLEDICA7}`, corrected
  Wu–Huang 2020, Theorem 2)**:
  `exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient`,
  `lowerSemiFredholm_necessity_of_exists_upperTriangularOp` (without `SeparableSpace`),
  `lowerSemiFredholm_completion_implications`, `iInter_lowerSemiFredholmSpectrum_enclosure`.
- **Theorem 2.29 (`\label{DESNIFREDHOLMn=2}`, corrected Zhang–Wu 2012, Theorem 2.11) &
  Corollary 2.30 (`\label{POSLEDICA8}`, corrected Zhang–Wu 2012, Corollary 2.13)**:
  `exists_upperTriangularOp2_isLowerSemiFredholm_of_sufficient`,
  `lowerSemiFredholm2_necessity_of_exists_upperTriangularOp2`,
  `lowerSemiFredholm2_completion_implications`,
  `iInter_lowerSemiFredholmSpectrum_upperTriangularOp2_enclosure`.

## Formalization notes

See `Papers/arxiv_2112_02350/README.md` (`## Formalization Notes`) for the Section 1
deficiency-notation clarification (`main.tex:52` vs. `\label{KATOZATVOREN}`).
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

universe u

/-! ### 1. Upper Semi-Fredholmness of $T_n^d(A)$ (`LEVIFREDHOLM`, `POSLEDICA5`, `n=2`) -/

section UpperSemiFredholmSection

/-- **Theorem 2.16 (`\label{LEVIFREDHOLM}`, `(i) ⇒ (ii)`)**: sufficient conditions for the
existence of an upper semi-Fredholm completion $T_n^d(A) \in \Phi_+$ ($n \ge 2$). -/
theorem exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (h0 : (D ⟨0, by omega⟩).IsUpperSemiFredholm)
    (hb : (∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∨
      (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
        (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
        (∀ s : Fin n, 0 < s.val → IsClosed ((D s).range : Set (H s))))) :
    ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiFredholm := by
  have : NeZero n := ⟨by omega⟩
  have h0' : (D 0).IsUpperSemiFredholm := h0
  rcases hb with hup_pos | ⟨j, _, hj_def, hnul_pos, hcl_pos⟩
  · refine ⟨zeroEntries H, isUpperSemiFredholm_upperTriangularOp_zero fun s ↦ ?_⟩
    by_cases hs : s = 0
    · subst hs; exact h0'
    · exact hup_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs))
  · have hcl_all : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦ by
      by_cases hs : s = 0
      · subst hs; exact h0'.isClosed_range
      · exact hcl_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs))
    have hnul_le : ∀ s : Fin n, s ≤ j → (D s).nullity < ⊤ := fun s hsj ↦ by
      by_cases hs : s = 0
      · subst hs; exact ((D 0).nullity_lt_top_iff).mpr h0'.finite_ker
      · exact hnul_pos s (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hs)) hsj
    obtain ⟨A, hA⟩ := exists_single_row_completion_upperSemiFredholm hcl_all hj_def hnul_le
    exact ⟨A, (hA (upperTriangularOp D A) (upperTriangularOp_apply D A)).1⟩

/-- **Theorem 2.16 (`\label{LEVIFREDHOLM}`, `(ii) ⇒ (iii)`) & Remark 2.19**: necessary
conditions for the existence of an upper semi-Fredholm
completion $T_n^d(A) \in \Phi_+$ ($n \ge 2$), valid without assuming separability. -/
theorem upperSemiFredholm_necessity_of_exists_upperTriangularOp
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hex : ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiFredholm) :
    (D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
      ((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∨
        (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
          ∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤)) := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨A, hup⟩
  refine ⟨upperSemiFredholm_topLeft_of_upperTriangularOp hup, ?_⟩
  rcases master_upperSemiFredholm_necessity hup with
    ⟨hall_up, _⟩ | ⟨j, hj_lt, hj_def, hj_up, hj_before⟩
  · exact Or.inl fun s _ ↦ hall_up s
  · refine Or.inr ⟨j, hj_lt, hj_def, fun s _ hsj ↦ ?_⟩
    rcases eq_or_lt_of_le hsj with rfl | hlt
    · exact ((D s).nullity_lt_top_iff).mpr hj_up.finite_ker
    · exact ((D s).nullity_lt_top_iff).mpr (hj_before s hlt).isUpperSemiFredholm.finite_ker

/-- **Theorem 2.16 (`\label{LEVIFREDHOLM}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: full implication
chain characterizing upper semi-Fredholm completions of $T_n^d(A)$. -/
theorem upperSemiFredholm_completion_implications
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
        ((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∨
          (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
            (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
            (∀ s : Fin n, 0 < s.val → IsClosed ((D s).range : Set (H s)))))) →
      (∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiFredholm)) ∧
    ((∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsUpperSemiFredholm) →
      ((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧
        ((∀ s : Fin n, 0 < s.val → (D s).IsUpperSemiFredholm) ∨
          (∃ j : Fin n, j.val + 1 < n ∧ (D j).deficiency = ⊤ ∧
            ∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤)))) :=
  ⟨fun ⟨h0, hb⟩ ↦ exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient hn h0 hb,
   upperSemiFredholm_necessity_of_exists_upperTriangularOp hn⟩

/-- **Corollary 2.20 (`\label{POSLEDICA5}`, corrected version of Wu–Huang 2020, Theorem 1)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_n} \sigma_{\mathrm{SF}+}(T_n^d(A))$. -/
theorem iInter_upperSemiFredholmSpectrum_enclosure
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < k),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤}) ⊆
      ⋂ A : UpperTriangularEntries H, upperSemiFredholmSpectrum ℂ (upperTriangularOp D A)) ∧
    ((⋂ A : UpperTriangularEntries H, upperSemiFredholmSpectrum ℂ (upperTriangularOp D A)) ⊆
      upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < k),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤}) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))})) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A hA ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp_sub_smul_one] at hA
    rcases upperSemiFredholm_necessity_of_exists_upperTriangularOp hn ⟨A, hA⟩ with ⟨h0, hb⟩
    rcases hμ with hμ0 | hμΔ
    · exact hμ0 h0
    · rw [Set.mem_iUnion₂] at hμΔ
      rcases hμΔ with ⟨k, hk_pos, hk_nul, hk_sum⟩
      rcases hb with hup_pos | ⟨j, _, hj_def, hnul_le⟩
      · exact (((D k - μ • 1).nullity_lt_top_iff).mpr (hup_pos k hk_pos).finite_ker).ne hk_nul
      · by_cases hkj : k ≤ j
        · exact (hnul_le k hk_pos hkj).ne hk_nul
        · have hjk : j < k := not_le.mp hkj
          have hall := (finset_sum_enat_lt_top_iff _ _).mp hk_sum
          exact (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk⟩)).ne hj_def
  · by_contra hnot
    let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
    have h0 : (Dμ ⟨0, by omega⟩).IsUpperSemiFredholm := by
      by_contra h0n; exact hnot (Or.inl (Or.inl h0n))
    have hnot_Δ (k : Fin n) (hk : 0 < k.val) :
        ¬ ((Dμ k).nullity = ⊤ ∧
          (∑ s ∈ Finset.univ.filter (· < k), (Dμ s).deficiency) < ⊤) := fun h ↦
      hnot (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h⟩)))
    have hcl_pos (k : Fin n) (hk : 0 < k.val) : IsClosed ((Dμ k).range : Set (H k)) := by
      by_contra hnc; exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hnc⟩))
    classical
    have hb :
        (∀ s : Fin n, 0 < s.val → (Dμ s).IsUpperSemiFredholm) ∨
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
          exact lt_top_iff_ne_top.mpr fun htop ↦ hj₀_min r hrj ⟨by omega, htop⟩
        exact lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ s hs_pos ⟨htop, hsum_lt⟩
      · left
        push Not at hex
        intro k hk_pos
        have hsum_lt : (∑ r ∈ Finset.univ.filter (· < k), (Dμ r).deficiency) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hrk : r < k := (Finset.mem_filter.mp hr).2
          exact lt_top_iff_ne_top.mpr (hex r (by omega))
        have hnul_lt : (Dμ k).nullity < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ k hk_pos ⟨htop, hsum_lt⟩
        exact .of_isClosed_range_of_finite_ker (Dμ k) (hcl_pos k hk_pos)
          (((Dμ k).nullity_lt_top_iff).mp hnul_lt)
    obtain ⟨A, hA⟩ := exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient hn h0 hb
    have hmem := Set.mem_iInter.mp hμ A
    rw [mem_upperSemiFredholmSpectrum_iff, upperTriangularOp_sub_smul_one] at hmem
    exact hmem hA

/-- **Theorem 2.22 (`\label{LEVIFREDHOLMn=2}`, `(i) ⇒ (ii)`)**: corrected $2 \times 2$ sufficiency
criterion for upper semi-Fredholm completion (Zhang–Wu 2012, Theorem 2.10). -/
theorem exists_upperTriangularOp2_isUpperSemiFredholm_of_sufficient
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (h1 : D₁.IsUpperSemiFredholm)
    (hb : D₂.IsUpperSemiFredholm ∨ (D₁.deficiency = ⊤ ∧ IsClosed (D₂.range : Set H₂))) :
    ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm := by
  rw [exists_upperTriangularOp2_isUpperSemiFredholm_iff]
  refine exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient (le_refl 2) h1 ?_
  rcases hb with hD₂ | ⟨hdef₁, hcl₂⟩
  · left
    intro s hs; fin_cases s
    · simp at hs
    · exact hD₂
  · right
    refine ⟨0, by decide, hdef₁, fun s hs hs0 ↦ by omega, fun s hs ↦ ?_⟩
    fin_cases s
    · simp at hs
    · exact hcl₂

/-- **Theorem 2.22 (`\label{LEVIFREDHOLMn=2}`, `(ii) ⇒ (iii)`)**: $2 \times 2$ necessity criterion
for upper semi-Fredholm completion (valid without separability). -/
theorem upperSemiFredholm2_necessity_of_exists_upperTriangularOp2
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (hex : ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm) :
    D₁.IsUpperSemiFredholm ∧ (D₂.IsUpperSemiFredholm ∨ D₁.deficiency = ⊤) := by
  rw [exists_upperTriangularOp2_isUpperSemiFredholm_iff] at hex
  rcases upperSemiFredholm_necessity_of_exists_upperTriangularOp (le_refl 2) hex with ⟨h1, hb⟩
  refine ⟨h1, ?_⟩
  rcases hb with hup | ⟨j, hj_lt, hj_def, _⟩
  · exact Or.inl (hup 1 (by decide))
  · right
    fin_cases j
    · exact hj_def
    · simp at hj_lt

/-- **Theorem 2.22 (`\label{LEVIFREDHOLMn=2}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: corrected
$2 \times 2$ upper semi-Fredholm completion theorem. -/
theorem upperSemiFredholm2_completion_implications
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    ((D₁.IsUpperSemiFredholm ∧
        (D₂.IsUpperSemiFredholm ∨ (D₁.deficiency = ⊤ ∧ IsClosed (D₂.range : Set H₂)))) →
      (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm)) ∧
    ((∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm) →
      (D₁.IsUpperSemiFredholm ∧ (D₂.IsUpperSemiFredholm ∨ D₁.deficiency = ⊤))) :=
  ⟨fun ⟨h1, hb⟩ ↦ exists_upperTriangularOp2_isUpperSemiFredholm_of_sufficient h1 hb,
   upperSemiFredholm2_necessity_of_exists_upperTriangularOp2⟩

/-- **Corollary 2.23 (`\label{POSLEDICA6}`, corrected version of Zhang–Wu 2012, Corollary 2.12)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_2} \sigma_{\mathrm{SF}+}(T_2^d(A))$. -/
theorem iInter_upperSemiFredholmSpectrum_upperTriangularOp2_enclosure
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (upperSemiFredholmSpectrum ℂ D₁ ∪
        {μ : ℂ | (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤} ⊆
      ⋂ A₁₂ : H₂ →L[ℂ] H₁, upperSemiFredholmSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ∧
    ((⋂ A₁₂ : H₂ →L[ℂ] H₁, upperSemiFredholmSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ⊆
      upperSemiFredholmSpectrum ℂ D₁ ∪
        {μ : ℂ | (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
          (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤} ∪
        {μ : ℂ | ¬ IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂)}) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A₁₂ hA ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp2_sub_smul_one] at hA
    rcases upperSemiFredholm2_necessity_of_exists_upperTriangularOp2 ⟨A₁₂, hA⟩ with ⟨h1, hb⟩
    rcases hμ with hμ1 | ⟨h2_nul, h1_def⟩
    · exact hμ1 h1
    · rcases hb with h2_up | h1_top
      · exact (((D₂ - μ • 1).nullity_lt_top_iff).mpr h2_up.finite_ker).ne h2_nul
      · exact h1_def.ne h1_top
  · by_contra hnot
    have h1 : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).IsUpperSemiFredholm := by
      by_contra h; exact hnot (Or.inl (Or.inl h))
    have hcl₂ : IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂) := by
      by_contra h; exact hnot (Or.inr h)
    have hb :
        (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).IsUpperSemiFredholm ∨
          ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
            IsClosed ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).range : Set H₂)) := by
      by_cases hdef₁ : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤
      · exact Or.inr ⟨hdef₁, hcl₂⟩
      · left
        have hdef₁_lt : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤ := lt_top_iff_ne_top.mpr hdef₁
        have hnul₂_lt : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot (Or.inl (Or.inr ⟨htop, hdef₁_lt⟩))
        exact .of_isClosed_range_of_finite_ker _ hcl₂
          (((D₂ - μ • 1).nullity_lt_top_iff).mp hnul₂_lt)
    obtain ⟨A₁₂, hA⟩ := exists_upperTriangularOp2_isUpperSemiFredholm_of_sufficient h1 hb
    have hmem := Set.mem_iInter.mp hμ A₁₂
    rw [mem_upperSemiFredholmSpectrum_iff, upperTriangularOp2_sub_smul_one] at hmem
    exact hmem hA

end UpperSemiFredholmSection

/-! ### 2. Lower Semi-Fredholmness of $T_n^d(A)$ (`DESNIFREDHOLM`, `POSLEDICA7`, `n=2`) -/

section LowerSemiFredholmSection

/-- **Theorem 2.24 (`\label{DESNIFREDHOLM}`, `(i) ⇒ (ii)`)**: sufficient conditions for the
existence of a lower semi-Fredholm completion $T_n^d(A) \in \Phi_-$ ($n \ge 2$). -/
theorem exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hlast : (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm)
    (hb : (∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∨
      (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
        (∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤) ∧
        (∀ s : Fin n, s.val + 1 < n → IsClosed ((D s).range : Set (H s))))) :
    ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiFredholm := by
  have : NeZero n := ⟨by omega⟩
  let D' : ∀ i : Fin n, H i.rev →L[ℂ] H i.rev := fun i ↦ adjoint (D i.rev)
  have h0_rev : (⟨0, by omega⟩ : Fin n).rev = ⟨n - 1, by omega⟩ := by ext; simp [Fin.val_rev]
  have hD'0 : (D' ⟨0, by omega⟩).IsUpperSemiFredholm := by
    have htr : ∀ {a b : Fin n}, a = b →
        (adjoint (D b)).IsUpperSemiFredholm → (adjoint (D a)).IsUpperSemiFredholm := by
      rintro a _ rfl; exact id
    exact htr h0_rev ((isUpperSemiFredholm_adjoint_iff (D ⟨n - 1, by omega⟩)).mpr hlast)
  have hcl_last : IsClosed ((D ⟨n - 1, by omega⟩).range : Set (H ⟨n - 1, by omega⟩)) :=
    isClosed_range_of_deficiency_lt_top (((D ⟨n - 1, by omega⟩).deficiency_lt_top_iff).mpr
      ((isLowerSemiFredholm_iff_cofg_range (D ⟨n - 1, by omega⟩)).mp hlast))
  have hb' :
      (∀ r : Fin n, 0 < r.val → (D' r).IsUpperSemiFredholm) ∨
      (∃ r₀ : Fin n, r₀.val + 1 < n ∧ (D' r₀).deficiency = ⊤ ∧
        (∀ r : Fin n, 0 < r.val → r ≤ r₀ → (D' r).nullity < ⊤) ∧
        (∀ r : Fin n, 0 < r.val → IsClosed ((D' r).range : Set (H r.rev)))) := by
    rcases hb with hlow_lt | ⟨j, hj_pos, hj_nul, hdef_ge, hcl_lt⟩
    · exact Or.inl fun r _ ↦
        (isUpperSemiFredholm_adjoint_iff _).mpr (hlow_lt r.rev (by simp [Fin.val_rev]; omega))
    · right
      have hall_cl : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦ by
        by_cases hs : s.val + 1 < n
        · exact hcl_lt s hs
        · exact cast_pred_fin (fun t ↦ IsClosed ((D t).range : Set (H t)))
            (fin_eq_last_of_not_lt hn hs) hcl_last
      let r₀ := j.rev
      have hr₀_def : (D' r₀).deficiency = ⊤ := by
        dsimp [D', r₀]
        rw [Fin.rev_rev, ← nullity_eq_deficiency_adjoint_of_isClosed_range (hall_cl j)]
        exact hj_nul
      refine ⟨r₀, by simp [r₀, Fin.val_rev]; omega, hr₀_def, fun r _ hrr₀ ↦ ?_, fun r _ ↦
        (isClosed_range_iff_isClosed_range_adjoint (D r.rev)).mp (hall_cl r.rev)⟩
      dsimp [D']
      rw [← deficiency_eq_nullity_adjoint_of_isClosed_range (hall_cl r.rev)]
      have hjr : j ≤ r.rev := by simpa [r₀] using Fin.rev_le_rev.mpr hrr₀
      exact hdef_ge r.rev hjr (by simp [Fin.val_rev]; omega)
  obtain ⟨B, hBup⟩ := exists_upperTriangularOp_isUpperSemiFredholm_of_sufficient hn hD'0 hb'
  let A : UpperTriangularEntries H := unrevUpperTriangularEntries B
  let e := (revPiLpEquiv H).symm.toContinuousLinearEquiv
  have hadj_eq :
      adjoint (upperTriangularOp D A) =
        ((e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H).comp
          (upperTriangularOp D' B)).comp
          (e : PiLp 2 H →L[ℂ] PiLp 2 (fun i : Fin n ↦ H i.rev)) := by
    have hconj := upperTriangularOp_adjoint_conj D A
    rw [revUpperTriangularEntries_unrev] at hconj
    have hcomp := congrArg ((e.symm : PiLp 2 (fun i : Fin n ↦ H i.rev) →L[ℂ] PiLp 2 H).comp) hconj
    rw [← ContinuousLinearMap.comp_assoc] at hcomp
    refine DFunLike.ext _ _ fun y ↦ ?_
    simpa [e] using DFunLike.congr_fun hcomp y
  have hadj_up : (adjoint (upperTriangularOp D A)).IsUpperSemiFredholm := by
    rw [hadj_eq]
    exact (hBup.equiv_comp e.symm).comp_equiv e
  exact ⟨A, (isUpperSemiFredholm_adjoint_iff _).mp hadj_up⟩

/-- **Theorem 2.24 (`\label{DESNIFREDHOLM}`, `(ii) ⇒ (iii)`)**: necessary conditions for the
existence of a lower semi-Fredholm completion $T_n^d(A) \in \Phi_-$ ($n \ge 2$), valid without
assuming separability. -/
theorem lowerSemiFredholm_necessity_of_exists_upperTriangularOp
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hex : ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiFredholm) :
    (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
      ((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∨
        (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
          ∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤)) := by
  have : NeZero n := ⟨by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  rcases hex with ⟨A, hlow⟩
  rcases master_lowerSemiFredholm_necessity hlow with
    hall_low | ⟨j, hj_pos, hj_nul, hj_low, hj_after⟩
  · exact ⟨hall_low ilast, Or.inl fun s _ ↦ hall_low s⟩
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

/-- **Theorem 2.24 (`\label{DESNIFREDHOLM}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: full implication
chain characterizing lower semi-Fredholm completions of $T_n^d(A)$. -/
theorem lowerSemiFredholm_completion_implications
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (((D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
        ((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∨
          (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
            (∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤) ∧
            (∀ s : Fin n, s.val + 1 < n → IsClosed ((D s).range : Set (H s)))))) →
      (∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiFredholm)) ∧
    ((∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsLowerSemiFredholm) →
      ((D ⟨n - 1, by omega⟩).IsLowerSemiFredholm ∧
        ((∀ s : Fin n, s.val + 1 < n → (D s).IsLowerSemiFredholm) ∨
          (∃ j : Fin n, 0 < j.val ∧ (D j).nullity = ⊤ ∧
            ∀ s : Fin n, j ≤ s → s.val + 1 < n → (D s).deficiency < ⊤)))) :=
  ⟨fun ⟨hl, hb⟩ ↦ exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient hn hl hb,
   lowerSemiFredholm_necessity_of_exists_upperTriangularOp hn⟩

/-- **Corollary 2.27 (`\label{POSLEDICA7}`, corrected version of Wu–Huang 2020, Theorem 2)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_n} \sigma_{\mathrm{SF}-}(T_n^d(A))$. -/
theorem iInter_lowerSemiFredholmSpectrum_enclosure
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (k < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ⊆
      ⋂ A : UpperTriangularEntries H, lowerSemiFredholmSpectrum ℂ (upperTriangularOp D A)) ∧
    ((⋂ A : UpperTriangularEntries H, lowerSemiFredholmSpectrum ℂ (upperTriangularOp D A)) ⊆
      lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (k < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ∪
        (⋃ (k : Fin n) (_ : k.val + 1 < n),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))})) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A hA ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp_sub_smul_one] at hA
    rcases lowerSemiFredholm_necessity_of_exists_upperTriangularOp hn ⟨A, hA⟩ with ⟨hl, hb⟩
    rcases hμ with hμn | hμΔ
    · exact hμn hl
    · rw [Set.mem_iUnion₂] at hμΔ
      rcases hμΔ with ⟨k, hk_lt, hk_def, hk_sum⟩
      rcases hb with hlow_lt | ⟨j, _, hj_nul, hdef_ge⟩
      · exact (((D k - μ • 1).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range _).mp (hlow_lt k hk_lt))).ne hk_def
      · by_cases hjk : j ≤ k
        · exact (hdef_ge k hjk hk_lt).ne hk_def
        · have hkj : k < j := not_le.mp hjk
          have hall := (finset_sum_enat_lt_top_iff _ _).mp hk_sum
          exact (hall j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)).ne hj_nul
  · by_contra hnot
    let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
    have hlast : (Dμ ⟨n - 1, by omega⟩).IsLowerSemiFredholm := by
      by_contra hln; exact hnot (Or.inl (Or.inl hln))
    have hnot_Δ (k : Fin n) (hk : k.val + 1 < n) :
        ¬ ((Dμ k).deficiency = ⊤ ∧
          (∑ s ∈ Finset.univ.filter (k < ·), (Dμ s).nullity) < ⊤) := fun h ↦
      hnot (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, h⟩)))
    have hcl_lt (k : Fin n) (hk : k.val + 1 < n) : IsClosed ((Dμ k).range : Set (H k)) := by
      by_contra hnc; exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hk, hnc⟩))
    classical
    have hb :
        (∀ s : Fin n, s.val + 1 < n → (Dμ s).IsLowerSemiFredholm) ∨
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
          exact lt_top_iff_ne_top.mpr fun htop ↦ hj₀_max r hjr ⟨by omega, htop⟩
        exact lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ s hs_lt ⟨htop, hsum_lt⟩
      · left
        push Not at hex
        intro k hk_lt
        have hsum_lt : (∑ r ∈ Finset.univ.filter (k < ·), (Dμ r).nullity) < ⊤ := by
          rw [finset_sum_enat_lt_top_iff]
          intro r hr
          have hkr : k < r := (Finset.mem_filter.mp hr).2
          exact lt_top_iff_ne_top.mpr (hex r (by omega))
        have hdef_lt : (Dμ k).deficiency < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot_Δ k hk_lt ⟨htop, hsum_lt⟩
        exact (isLowerSemiFredholm_iff_cofg_range (Dμ k)).mpr
          (((Dμ k).deficiency_lt_top_iff).mp hdef_lt)
    obtain ⟨A, hA⟩ := exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient hn hlast hb
    have hmem := Set.mem_iInter.mp hμ A
    rw [mem_lowerSemiFredholmSpectrum_iff, upperTriangularOp_sub_smul_one] at hmem
    exact hmem hA

/-- **Theorem 2.29 (`\label{DESNIFREDHOLMn=2}`, `(i) ⇒ (ii)`)**: corrected $2 \times 2$ sufficiency
criterion for lower semi-Fredholm completion (Zhang–Wu 2012, Theorem 2.11). -/
theorem exists_upperTriangularOp2_isLowerSemiFredholm_of_sufficient
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (h2 : D₂.IsLowerSemiFredholm)
    (hb : D₁.IsLowerSemiFredholm ∨ (D₂.nullity = ⊤ ∧ IsClosed (D₁.range : Set H₁))) :
    ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiFredholm := by
  rw [exists_upperTriangularOp2_isLowerSemiFredholm_iff]
  refine exists_upperTriangularOp_isLowerSemiFredholm_of_sufficient (le_refl 2) h2 ?_
  rcases hb with hD₁ | ⟨hnul₂, hcl₁⟩
  · left
    intro s hs; fin_cases s
    · exact hD₁
    · simp at hs
  · right
    refine ⟨1, by decide, hnul₂, fun s h1s hs_lt ↦ by omega, fun s hs ↦ ?_⟩
    fin_cases s
    · exact hcl₁
    · simp at hs

/-- **Theorem 2.29 (`\label{DESNIFREDHOLMn=2}`, `(ii) ⇒ (iii)`)**: $2 \times 2$ necessity criterion
for lower semi-Fredholm completion (valid without separability). -/
theorem lowerSemiFredholm2_necessity_of_exists_upperTriangularOp2
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {D₁ : H₁ →L[ℂ] H₁} {D₂ : H₂ →L[ℂ] H₂}
    (hex : ∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiFredholm) :
    D₂.IsLowerSemiFredholm ∧ (D₁.IsLowerSemiFredholm ∨ D₂.nullity = ⊤) := by
  rw [exists_upperTriangularOp2_isLowerSemiFredholm_iff] at hex
  rcases lowerSemiFredholm_necessity_of_exists_upperTriangularOp (le_refl 2) hex with ⟨h2, hb⟩
  refine ⟨h2, ?_⟩
  rcases hb with hlow | ⟨j, hj_pos, hj_nul, _⟩
  · exact Or.inl (hlow 0 (by decide))
  · right
    fin_cases j
    · simp at hj_pos
    · exact hj_nul

/-- **Theorem 2.29 (`\label{DESNIFREDHOLMn=2}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: corrected
$2 \times 2$ lower semi-Fredholm completion theorem. -/
theorem lowerSemiFredholm2_completion_implications
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    ((D₂.IsLowerSemiFredholm ∧
        (D₁.IsLowerSemiFredholm ∨ (D₂.nullity = ⊤ ∧ IsClosed (D₁.range : Set H₁)))) →
      (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiFredholm)) ∧
    ((∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsLowerSemiFredholm) →
      (D₂.IsLowerSemiFredholm ∧ (D₁.IsLowerSemiFredholm ∨ D₂.nullity = ⊤))) :=
  ⟨fun ⟨h2, hb⟩ ↦ exists_upperTriangularOp2_isLowerSemiFredholm_of_sufficient h2 hb,
   lowerSemiFredholm2_necessity_of_exists_upperTriangularOp2⟩

/-- **Corollary 2.30 (`\label{POSLEDICA8}`, corrected version of Zhang–Wu 2012, Corollary 2.13)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_2} \sigma_{\mathrm{SF}-}(T_2^d(A))$. -/
theorem iInter_lowerSemiFredholmSpectrum_upperTriangularOp2_enclosure
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (lowerSemiFredholmSpectrum ℂ D₂ ∪
        {μ : ℂ | (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
          (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤} ⊆
      ⋂ A₁₂ : H₂ →L[ℂ] H₁, lowerSemiFredholmSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ∧
    ((⋂ A₁₂ : H₂ →L[ℂ] H₁, lowerSemiFredholmSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) ⊆
      lowerSemiFredholmSpectrum ℂ D₂ ∪
        {μ : ℂ | (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
          (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤} ∪
        {μ : ℂ | ¬ IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁)}) := by
  refine ⟨fun μ hμ ↦ Set.mem_iInter.mpr fun A₁₂ hA ↦ ?_, fun μ hμ ↦ ?_⟩
  · rw [upperTriangularOp2_sub_smul_one] at hA
    rcases lowerSemiFredholm2_necessity_of_exists_upperTriangularOp2 ⟨A₁₂, hA⟩ with ⟨h2, hb⟩
    rcases hμ with hμ2 | ⟨h1_def, h2_nul⟩
    · exact hμ2 h2
    · rcases hb with h1_low | h2_top
      · exact (((D₁ - μ • 1).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range _).mp h1_low)).ne h1_def
      · exact h2_nul.ne h2_top
  · by_contra hnot
    have h2 : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).IsLowerSemiFredholm := by
      by_contra h; exact hnot (Or.inl (Or.inl h))
    have hcl₁ : IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁) := by
      by_contra h; exact hnot (Or.inr h)
    have hb :
        (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).IsLowerSemiFredholm ∨
          ((D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
            IsClosed ((D₁ - μ • (1 : H₁ →L[ℂ] H₁)).range : Set H₁)) := by
      by_cases hnul₂ : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤
      · exact Or.inr ⟨hnul₂, hcl₁⟩
      · left
        have hnul₂_lt : (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤ := lt_top_iff_ne_top.mpr hnul₂
        have hdef₁_lt : (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤ :=
          lt_top_iff_ne_top.mpr fun htop ↦ hnot (Or.inl (Or.inr ⟨htop, hnul₂_lt⟩))
        exact (isLowerSemiFredholm_iff_cofg_range _).mpr
          (((D₁ - μ • 1).deficiency_lt_top_iff).mp hdef₁_lt)
    obtain ⟨A₁₂, hA⟩ := exists_upperTriangularOp2_isLowerSemiFredholm_of_sufficient h2 hb
    have hmem := Set.mem_iInter.mp hμ A₁₂
    rw [mem_lowerSemiFredholmSpectrum_iff, upperTriangularOp2_sub_smul_one] at hmem
    exact hmem hA

end LowerSemiFredholmSection

end Papers.arxiv_2112_02350
