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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2112_02350.Defs

import PaperLib.Analysis.Fredholm.SemiFredholmPath
import Papers.arxiv_2112_02350.DiagonalInvariants
import Papers.arxiv_2112_02350.HilbertBlocks
import Papers.arxiv_2112_02350.HilbertSplitting
import Papers.arxiv_2112_02350.Preliminaries
import Papers.arxiv_2112_02350.TriangularNecessity
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Fredholm Completions, Essential Spectra, and Concrete Witnesses for $T_n^d(A)$

This module formalizes the semi-Fredholm, essential, and semi-Weyl resolvent complements and
spectral compactness/nonemptiness results in Section 1 (*Preliminaries*), the Fredholm completion
and essential perturbation spectrum results in Subsection 2.1 (*Fredholmness of $T_n^d(A)$*) of
Nikola Sarajlija, *Invertibility properties of operator matrices on Hilbert spaces*
(`arXiv:2112.02350`), and concrete separable Hilbert-space witnesses:

1. **Resolvent complements (`main.tex:79`)**: `upperSemiFredholmResolvent`,
   `lowerSemiFredholmResolvent`, `essentialResolvent`, `upperSemiWeylResolvent`, and
   `lowerSemiWeylResolvent`.
2. **Compactness and nonemptiness of spectra (`main.tex:78`)**:
   `isCompact_upperSemiFredholmSpectrum`, `isCompact_lowerSemiFredholmSpectrum`,
   `isCompact_upperSemiWeylSpectrum`, `isCompact_lowerSemiWeylSpectrum`,
   `isCompact_essentialSpectrum_paper`, `upperSemiFredholmSpectrum_nonempty`,
   `lowerSemiFredholmSpectrum_nonempty`, `upperSemiWeylSpectrum_nonempty`,
   `lowerSemiWeylSpectrum_nonempty`, and `essentialSpectrum_nonempty_paper`.
3. **Fredholm completions and essential perturbation spectra ($n \ge 2$ and exact $n = 2$)**:
   - Theorem 2.31: `exists_upperTriangularOp_isFredholm_of_sufficient`,
     `fredholm_necessity_of_exists_upperTriangularOp` (without `SeparableSpace`), and
     `fredholm_completion_implications`.
   - Corollary 2.34 (`\label{POSLEDICA9}`, corrected Wu–Huang, *Ann. Funct. Anal.* 2020,
     Theorem 3): `iInter_essentialSpectrum_enclosure`.
   - Theorem 2.36: `exists_upperTriangularOp2_isFredholm_iff_conditions`.
   - Corollary 2.37: `iInter_essentialSpectrum_upperTriangularOp2_eq`.
4. **Concrete infinite-dimensional separable Hilbert witnesses**:
   - `exists_fredholm_completion_lpDoubleShift` ($2 \times 2$ witness for `\label{FREDHOLMn=2}`).
   - `exists_interval_fredholm_completion_witness` ($3 \times 3$ interval witness for
     `\label{FREDHOLM}`).
   - `exists_upperSemiWeyl_completion_nonUpperSemiFredholm_witness` ($3 \times 3$ single-row
     upper semi-Weyl completion witness for `\label{LEVIVEJL}`).
   - `exists_nonclosed_range_counterexample_zhang` (counterexample to omitting closed range of
     $D_2$ in Zhang–Wu 2012, Theorem 2.5, `main.tex:311`).
-/

public section

namespace Papers.arxiv_2112_02350

open ContinuousLinearMap Module Submodule TopologicalSpace
open scoped ENNReal InnerProductSpace

noncomputable section

universe u

/-! ### 1. Semi-Fredholm, Essential, and Semi-Weyl Resolvent Complements (`main.tex:79`) -/

section ResolventComplements

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The **upper semi-Fredholm resolvent set** $\rho_{\mathrm{SF}+}(T) :=
\mathbb{C} \setminus \sigma_{\mathrm{SF}+}(T)$ (`main.tex:79`). -/
abbrev upperSemiFredholmResolvent (T : E →L[ℂ] E) : Set ℂ :=
  (upperSemiFredholmSpectrum ℂ T)ᶜ

/-- The **lower semi-Fredholm resolvent set** $\rho_{\mathrm{SF}-}(T) :=
\mathbb{C} \setminus \sigma_{\mathrm{SF}-}(T)$ (`main.tex:79`). -/
abbrev lowerSemiFredholmResolvent (T : E →L[ℂ] E) : Set ℂ :=
  (lowerSemiFredholmSpectrum ℂ T)ᶜ

/-- The **essential resolvent set** $\rho_e(T) :=
\mathbb{C} \setminus \sigma_e(T)$ (`main.tex:79`). -/
abbrev essentialResolvent (T : E →L[ℂ] E) : Set ℂ :=
  (essentialSpectrum ℂ T)ᶜ

/-- The **upper semi-Weyl resolvent set** $\rho_{\mathrm{aw}}(T) :=
\mathbb{C} \setminus \sigma_{\mathrm{aw}}(T)$ (`main.tex:79`). -/
abbrev upperSemiWeylResolvent (T : E →L[ℂ] E) : Set ℂ :=
  (upperSemiWeylSpectrum ℂ T)ᶜ

/-- The **lower semi-Weyl resolvent set** $\rho_{\mathrm{sw}}(T) :=
\mathbb{C} \setminus \sigma_{\mathrm{sw}}(T)$ (`main.tex:79`). -/
abbrev lowerSemiWeylResolvent (T : E →L[ℂ] E) : Set ℂ :=
  (lowerSemiWeylSpectrum ℂ T)ᶜ

end ResolventComplements

/-! ### 2. Compactness and Nonemptiness of Semi-Fredholm, Essential, and Semi-Weyl Spectra
(`main.tex:78`) -/

section SpectralCompactnessNonemptiness

variable {H : Type u} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

private lemma exists_pos_norm_sub_lt_isLowerSemiFredholm_banach {T : H →L[ℂ] H}
    (hT : T.IsLowerSemiFredholm) :
    ∃ ε > 0, ∀ B : H →L[ℂ] H, ‖B - T‖ < ε →
      B.IsLowerSemiFredholm ∧ B.extendedIndex = T.extendedIndex := by
  obtain ⟨ε₁, hε₁, hball₁⟩ := hT.hasClosedFiniteCoker.exists_pos_norm_sub_lt
  obtain ⟨M, hM⟩ := hT.closedComplemented_ker.exists_isTopCompl
  have : FiniteDimensional ℂ (H ⧸ T.range) := hT.finite_coker
  obtain ⟨W, hW⟩ := T.range.exists_isCompl
  have : FiniteDimensional ℂ W := (Submodule.quotientEquivOfIsCompl _ _ hW).finiteDimensional
  have : CompleteSpace M := hM.isClosed'.completeSpace_coe
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  let A₀ : M × W →L[ℂ] H := (T.comp M.subtypeL).coprod W.subtypeL
  have hA₀_ker : A₀.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro ⟨⟨m, hm⟩, ⟨w, hw⟩⟩ h0
    have hTw : T m + w = 0 := h0
    have hw0 : w = 0 := Submodule.disjoint_def.mp hW.disjoint w
      (eq_neg_of_add_eq_zero_right hTw ▸ T.range.neg_mem ⟨m, rfl⟩) hw
    have hm0 : m = 0 :=
      Submodule.disjoint_def.mp hM.isCompl.disjoint m (by simpa [hw0] using hTw) hm
    ext <;> simp [hm0, hw0]
  have hA₀_range : A₀.range = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    rcases Submodule.mem_sup.mp (hW.sup_eq_top ▸ trivial : y ∈ T.range ⊔ W) with
      ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩
    rcases Submodule.mem_sup.mp (hM.isCompl.sup_eq_top ▸ trivial : x ∈ T.ker ⊔ M) with
      ⟨k, hk, m, hm, rfl⟩
    exact ⟨(⟨m, hm⟩, ⟨w, hw⟩), by
      change T m + w = T (k + m) + w; rw [map_add, show T k = 0 from hk, zero_add]⟩
  let e₀ : (M × W) ≃L[ℂ] H := ContinuousLinearEquiv.ofBijective A₀ hA₀_ker hA₀_range
  let ε₂ : ℝ := (‖(e₀.symm : H →L[ℂ] M × W)‖ + 1)⁻¹
  refine ⟨min ε₁ ε₂, lt_min hε₁ (by positivity), fun B hB ↦ ?_⟩
  obtain ⟨hBcoker, _, hBidx⟩ := hball₁ B (hB.trans_le (min_le_left _ _))
  let A_B : M × W →L[ℂ] H := (B.comp M.subtypeL).coprod W.subtypeL
  have hnorm_diff : ‖A₀ - A_B‖ ≤ ‖B - T‖ := opNorm_le_bound _ (norm_nonneg _) fun p ↦ by
    rw [sub_apply]
    change ‖(T (p.1 : H) + (p.2 : H)) - (B (p.1 : H) + (p.2 : H))‖ ≤ ‖B - T‖ * ‖p‖
    rw [add_sub_add_right_eq_sub,
      show T (p.1 : H) - B (p.1 : H) = -(B - T) (p.1 : H) by simp, norm_neg]
    exact ((B - T).le_opNorm (p.1 : H)).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hlt1 : ‖(1 : M × W →L[ℂ] M × W) - (e₀.symm : H →L[ℂ] M × W).comp A_B‖ < 1 := by
    have hcomp_id : (e₀.symm : H →L[ℂ] M × W).comp A₀ = 1 :=
      DFunLike.ext _ _ fun p ↦ e₀.symm_apply_apply p
    rw [show (1 : M × W →L[ℂ] M × W) - (e₀.symm : H →L[ℂ] M × W).comp A_B =
      (e₀.symm : H →L[ℂ] M × W).comp (A₀ - A_B) by
      rw [← hcomp_id]; exact DFunLike.ext _ _ fun p ↦ by simp]
    calc ‖(e₀.symm : H →L[ℂ] M × W).comp (A₀ - A_B)‖
        ≤ ‖(e₀.symm : H →L[ℂ] M × W)‖ * ‖A₀ - A_B‖ := opNorm_comp_le _ _
      _ ≤ ‖(e₀.symm : H →L[ℂ] M × W)‖ * ‖B - T‖ :=
          mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg _)
      _ ≤ ‖(e₀.symm : H →L[ℂ] M × W)‖ * ε₂ :=
          mul_le_mul_of_nonneg_left (hB.trans_le (min_le_right _ _)).le (norm_nonneg _)
      _ < 1 := by dsimp [ε₂]; rw [← div_eq_mul_inv, div_lt_one (by positivity)]; linarith
  let u := Units.oneSub ((1 : M × W →L[ℂ] M × W) - (e₀.symm : H →L[ℂ] M × W).comp A_B) hlt1
  let invB : H →L[ℂ] M × W := (↑u⁻¹ : M × W →L[ℂ] M × W).comp (e₀.symm : H →L[ℂ] M × W)
  have hu : (↑u : M × W →L[ℂ] M × W) = (e₀.symm : H →L[ℂ] M × W).comp A_B := by simp [u]
  have hinv_left (p : M × W) : invB (A_B p) = p := by
    have hm := u.inv_mul; rw [hu, ContinuousLinearMap.mul_def] at hm
    exact DFunLike.congr_fun hm p
  let P : H →L[ℂ] H := M.subtypeL.comp ((ContinuousLinearMap.fst ℂ M W).comp (invB.comp B))
  have hPm (m : M) : P (m : H) = (m : H) := by
    have hBm : A_B (m, 0) = B (m : H) := by change B (m : H) + 0 = B (m : H); simp
    change ((ContinuousLinearMap.fst ℂ M W (invB (B (m : H))) : M) : H) = m
    rw [← hBm, hinv_left]; rfl
  have hP_ker_sub (x : H) : x - P x ∈ P.ker := by
    change P (x - P x) = 0; rw [map_sub]
    let m : M := ContinuousLinearMap.fst ℂ M W (invB (B x))
    change P x - P (m : H) = 0; rw [hPm m]; change (m : H) - (m : H) = 0; simp
  let K₀ : Submodule ℂ P.ker := B.ker.comap P.ker.subtype
  let q : P.ker →ₗ[ℂ] W :=
    ((ContinuousLinearMap.snd ℂ M W).comp (invB.comp B)).toLinearMap.comp P.ker.subtype
  have hq_ker : LinearMap.ker q = K₀ := by
    ext ⟨y, hy⟩
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, K₀, Submodule.mem_comap, q]
    exact ⟨fun hs ↦ by
        have hinv0 : invB (B y) = 0 := Prod.ext (Subtype.ext hy) (hs : (invB (B y)).2 = 0)
        have hmul' :
            ((e₀.symm : H →L[ℂ] M × W).comp A_B).comp (↑u⁻¹ : M × W →L[ℂ] M × W) = 1 := by
          rw [← hu, ← ContinuousLinearMap.mul_def]
          exact u.mul_inv
        have h1 : (e₀.symm : H →L[ℂ] M × W).comp A_B (invB (B y)) = e₀.symm (B y) :=
          DFunLike.congr_fun hmul' (e₀.symm (B y))
        rw [hinv0, map_zero] at h1
        exact e₀.symm.injective (h1.symm.trans (map_zero e₀.symm).symm),
      fun hb ↦ by change B y = 0 at hb; simp [hb]⟩
  have : FiniteDimensional ℂ (P.ker ⧸ K₀) :=
    hq_ker ▸ Module.Finite.equiv (LinearMap.quotKerEquivRange q).symm
  obtain ⟨F₀, hF₀⟩ := K₀.exists_isCompl
  obtain ⟨f₀, hf₀⟩ := (hF₀.isTopCompl_of_finiteDimensional_quotient
    (B.isClosed_ker.preimage P.ker.subtypeL.continuous)).closedComplemented
  let π_ker : H →L[ℂ] P.ker := (1 - P).codRestrict P.ker hP_ker_sub
  let ιK : K₀ →L[ℂ] B.ker := (P.ker.subtypeL.comp K₀.subtypeL).codRestrict B.ker fun z ↦ z.2
  have hB_cc : B.ker.ClosedComplemented := ⟨ιK.comp (f₀.comp π_ker), fun k ↦ by
    have hPk : P (k : H) = 0 := by
      change ((M.subtypeL (ContinuousLinearMap.fst ℂ M W (invB (B (k : H))))) : H) = 0
      simp [show B (k : H) = 0 from k.2]
    let k₀ : K₀ := ⟨⟨k, hPk⟩, k.2⟩
    have hπ : π_ker (k : H) = (k₀ : P.ker) :=
      Subtype.ext (by change (k : H) - P (k : H) = k; rw [hPk, sub_zero])
    change ιK (f₀ (π_ker (k : H))) = k; rw [hπ, hf₀ k₀]; rfl⟩
  exact ⟨⟨hBcoker.isStrictMap, hBcoker.isClosed_range, hBcoker.finite_coker, hB_cc⟩, hBidx⟩

omit [CompleteSpace H] in
private lemma isCompact_spec_of_isOpen (T : H →L[ℂ] H)
    {P : (H →L[ℂ] H) → Prop} (hopen : IsOpen {B : H →L[ℂ] H | P B})
    {K : Set ℂ} (hK : IsCompact K) (hsub : {μ : ℂ | ¬ P (T - μ • (1 : H →L[ℂ] H))} ⊆ K) :
    IsCompact {μ : ℂ | ¬ P (T - μ • (1 : H →L[ℂ] H))} :=
  hK.of_isClosed_subset (hopen.isClosed_compl.preimage (by fun_prop)) hsub

private lemma exists_isInvertible_sub_smul_one (T : H →L[ℂ] H) :
    ∃ μ₀ : ℂ, (T - μ₀ • (1 : H →L[ℂ] H)).IsInvertible := by
  let μ₀ : ℂ := ((‖T‖ + 1 : ℝ) : ℂ)
  refine ⟨μ₀, by_contra fun hnot ↦ ?_⟩
  rw [← mem_spectrum_iff_not_isInvertible] at hnot
  have hle := spectrum.subset_closedBall_norm_mul T hnot
  simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ‖T‖ + 1), μ₀] at hle
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg T]

/-- $\sigma_{\mathrm{SF}+}(T)$ is a compact subset of $\mathbb{C}$ (`main.tex:78`). -/
theorem isCompact_upperSemiFredholmSpectrum (T : H →L[ℂ] H) :
    IsCompact (upperSemiFredholmSpectrum ℂ T) := by
  rw [upperSemiFredholmSpectrum_def]
  exact isCompact_spec_of_isOpen T isOpen_setOf_isUpperSemiFredholm (isCompact_essentialSpectrum T)
    (by
      rw [← upperSemiFredholmSpectrum_def,
        essentialSpectrum_eq_upperSemiFredholmSpectrum_union_lowerSemiFredholmSpectrum]
      exact Set.subset_union_left)

/-- $\sigma_{\mathrm{SF}-}(T)$ is a compact subset of $\mathbb{C}$ (`main.tex:78`). -/
theorem isCompact_lowerSemiFredholmSpectrum (T : H →L[ℂ] H) :
    IsCompact (lowerSemiFredholmSpectrum ℂ T) := by
  have hopen : IsOpen {B : H →L[ℂ] H | B.IsLowerSemiFredholm} := Metric.isOpen_iff.mpr fun _ hT ↦
    let ⟨ε, hε, hb⟩ := exists_pos_norm_sub_lt_isLowerSemiFredholm_banach hT
    ⟨ε, hε, fun B hB ↦ (hb B (by simpa [dist_eq_norm] using hB)).1⟩
  rw [lowerSemiFredholmSpectrum_def]
  exact isCompact_spec_of_isOpen T hopen (isCompact_essentialSpectrum T) (by
    rw [← lowerSemiFredholmSpectrum_def,
      essentialSpectrum_eq_upperSemiFredholmSpectrum_union_lowerSemiFredholmSpectrum]
    exact Set.subset_union_right)

/-- $\sigma_{\mathrm{aw}}(T)$ is a compact subset of $\mathbb{C}$ (`main.tex:78`). -/
theorem isCompact_upperSemiWeylSpectrum (T : H →L[ℂ] H) :
    IsCompact (upperSemiWeylSpectrum ℂ T) := by
  have hopen : IsOpen {B : H →L[ℂ] H | B.IsUpperSemiWeyl} := Metric.isOpen_iff.mpr fun B hB ↦
    let ⟨ε, hε, hb⟩ := hB.isUpperSemiFredholm.exists_pos_norm_sub_lt
    ⟨ε, hε, fun B' hB' ↦ let ⟨hu, _, he⟩ := hb B' (by simpa [dist_eq_norm] using hB')
      (isUpperSemiWeyl_iff B').mpr ⟨hu, he.symm ▸ ((isUpperSemiWeyl_iff B).mp hB).2⟩⟩
  rw [upperSemiWeylSpectrum_def]
  exact isCompact_spec_of_isOpen T hopen (isCompact_weylSpectrum T) (by
    rw [← upperSemiWeylSpectrum_def,
      weylSpectrum_eq_upperSemiWeylSpectrum_union_lowerSemiWeylSpectrum]
    exact Set.subset_union_left)

/-- $\sigma_{\mathrm{sw}}(T)$ is a compact subset of $\mathbb{C}$ (`main.tex:78`). -/
theorem isCompact_lowerSemiWeylSpectrum (T : H →L[ℂ] H) :
    IsCompact (lowerSemiWeylSpectrum ℂ T) := by
  have hopen : IsOpen {B : H →L[ℂ] H | B.IsLowerSemiWeyl} := Metric.isOpen_iff.mpr fun B hB ↦
    let ⟨ε, hε, hb⟩ := exists_pos_norm_sub_lt_isLowerSemiFredholm_banach hB.isLowerSemiFredholm
    ⟨ε, hε, fun B' hB' ↦ let ⟨hl, he⟩ := hb B' (by simpa [dist_eq_norm] using hB')
      (isLowerSemiWeyl_iff B').mpr ⟨hl, he.symm ▸ ((isLowerSemiWeyl_iff B).mp hB).2⟩⟩
  rw [lowerSemiWeylSpectrum_def]
  exact isCompact_spec_of_isOpen T hopen (isCompact_weylSpectrum T) (by
    rw [← lowerSemiWeylSpectrum_def,
      weylSpectrum_eq_upperSemiWeylSpectrum_union_lowerSemiWeylSpectrum]
    exact Set.subset_union_right)

/-- $\sigma_e(T)$ is a compact subset of $\mathbb{C}$ (`main.tex:78`). -/
theorem isCompact_essentialSpectrum_paper (T : H →L[ℂ] H) :
    IsCompact (essentialSpectrum ℂ T) := ContinuousLinearMap.isCompact_essentialSpectrum T

/-- On an infinite-dimensional complex Banach space, $\sigma_{\mathrm{SF}+}(T)$ is nonempty
(`main.tex:78`). -/
theorem upperSemiFredholmSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (upperSemiFredholmSpectrum ℂ T).Nonempty := by
  by_contra hnot
  have hall : ∀ μ ∈ (Set.univ : Set ℂ), (T - μ • (1 : H →L[ℂ] H)).IsUpperSemiFredholm :=
    fun μ _ ↦ by_contra fun hmem ↦ hnot ⟨μ, hmem⟩
  obtain ⟨μ₀, hinv⟩ := exists_isInvertible_sub_smul_one T
  obtain ⟨μ, hμ⟩ := ContinuousLinearMap.essentialSpectrum_nonempty hH T
  exact (mem_essentialSpectrum_iff.mp hμ)
    ((by fun_prop : ContinuousOn (fun μ : ℂ ↦ T - μ • (1 : H →L[ℂ] H)) Set.univ
      ).isFredholm_and_index_zero_of_isUpperSemiFredholm_of_isInvertible hall
      PreconnectedSpace.isPreconnected_univ (Set.mem_univ μ₀) hinv (Set.mem_univ μ)).1

/-- On an infinite-dimensional complex Banach space, $\sigma_{\mathrm{SF}-}(T)$ is nonempty
(`main.tex:78`). -/
theorem lowerSemiFredholmSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (lowerSemiFredholmSpectrum ℂ T).Nonempty := by
  by_contra hnot
  have hall : ∀ μ ∈ (Set.univ : Set ℂ), (T - μ • (1 : H →L[ℂ] H)).HasClosedFiniteCoker :=
    fun μ _ ↦ by_contra fun hcoker ↦ hnot ⟨μ, fun hlow ↦ hcoker hlow.hasClosedFiniteCoker⟩
  obtain ⟨μ₀, hinv⟩ := exists_isInvertible_sub_smul_one T
  obtain ⟨μ, hμ⟩ := ContinuousLinearMap.essentialSpectrum_nonempty hH T
  exact (mem_essentialSpectrum_iff.mp hμ)
    ((by fun_prop : ContinuousOn (fun μ : ℂ ↦ T - μ • (1 : H →L[ℂ] H)) Set.univ
      ).isFredholm_and_index_eq_of_hasClosedFiniteCoker_of_isPreconnected hall
      PreconnectedSpace.isPreconnected_univ (Set.mem_univ μ₀) hinv.isFredholm (Set.mem_univ μ)).1

/-- On an infinite-dimensional complex Banach space, $\sigma_{\mathrm{aw}}(T)$ is nonempty
(`main.tex:78`). -/
theorem upperSemiWeylSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (upperSemiWeylSpectrum ℂ T).Nonempty :=
  (upperSemiFredholmSpectrum_nonempty hH T).mono
    (upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum T)

/-- On an infinite-dimensional complex Banach space, $\sigma_{\mathrm{sw}}(T)$ is nonempty
(`main.tex:78`). -/
theorem lowerSemiWeylSpectrum_nonempty (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (lowerSemiWeylSpectrum ℂ T).Nonempty :=
  (lowerSemiFredholmSpectrum_nonempty hH T).mono
    (lowerSemiFredholmSpectrum_subset_lowerSemiWeylSpectrum T)

/-- On an infinite-dimensional complex Banach space, $\sigma_e(T)$ is nonempty (`main.tex:78`). -/
theorem essentialSpectrum_nonempty_paper (hH : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    (essentialSpectrum ℂ T).Nonempty := ContinuousLinearMap.essentialSpectrum_nonempty hH T

end SpectralCompactnessNonemptiness

/-! ### 3. Fredholmness of $T_n^d(A)$ and Exact $n = 2$ Results (`FREDHOLM`..`POSLEDICA10`) -/

section FredholmSection

/-- **Theorem 2.31 (`\label{FREDHOLM}`, `(i) ⇒ (ii)`)**: sufficient conditions for the existence
of a Fredholm completion $T_n^d(A) \in \Phi(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$
($n \ge 2$). -/
theorem exists_upperTriangularOp_isFredholm_of_sufficient
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (ha : (D ⟨0, by omega⟩).IsUpperSemiFredholm ∧ (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm)
    (hb : ((∀ j : Fin n, 0 < j.val → (D j).IsUpperSemiFredholm) ∧
        (∀ k : Fin n, k.val + 1 < n → (D k).IsLowerSemiFredholm)) ∨
      (∃ j k : Fin n, j.val + 1 < n ∧ 0 < k.val ∧ j < k ∧
        (D j).deficiency = ⊤ ∧ (D j).nullity < ⊤ ∧
        (D k).nullity = ⊤ ∧ (D k).deficiency < ⊤ ∧
        (∀ s : Fin n, s < j → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤) ∧
        (∀ s : Fin n, k < s → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤) ∧
        (∀ s : Fin n, 0 < s.val → s.val + 1 < n → IsClosed ((D s).range : Set (H s))))) :
    ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsFredholm := by
  have : NeZero n := ⟨by omega⟩
  rcases ha with ⟨h0_up, hlast_low⟩
  rcases hb with ⟨hup_pos, hlow_lt⟩ |
    ⟨j, k, _, _, hjk, hj_def, hj_nul, hk_nul, hk_def, hbefore, hafter, hcl_mid⟩
  · refine ⟨zeroEntries H, isFredholm_upperTriangularOp_zero fun s ↦ ?_⟩
    have hs_up : (D s).IsUpperSemiFredholm := by
      by_cases hs : s.val = 0
      · exact cast_pred_fin (fun t ↦ (D t).IsUpperSemiFredholm)
          (fin_eq_zero_of_val_eq_zero hn hs) h0_up
      · exact hup_pos s (Nat.pos_of_ne_zero hs)
    have hs_low : (D s).IsLowerSemiFredholm := by
      by_cases hs : s.val + 1 < n
      · exact hlow_lt s hs
      · exact cast_pred_fin (fun t ↦ (D t).IsLowerSemiFredholm)
          (fin_eq_last_of_not_lt hn hs) hlast_low
    exact (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm (D s)).mpr ⟨hs_up, hs_low⟩
  · have hcl_all : ∀ s : Fin n, IsClosed ((D s).range : Set (H s)) := fun s ↦ by
      by_cases hs0 : s.val = 0
      · exact cast_pred_fin (fun t ↦ IsClosed ((D t).range : Set (H t)))
          (fin_eq_zero_of_val_eq_zero hn hs0) h0_up.isClosed_range
      · by_cases hsn : s.val + 1 < n
        · exact hcl_mid s (Nat.pos_of_ne_zero hs0) hsn
        · exact cast_pred_fin (fun t ↦ IsClosed ((D t).range : Set (H t)))
            (fin_eq_last_of_not_lt hn hsn)
            (isClosed_range_of_deficiency_lt_top
              (((D ⟨n - 1, by omega⟩).deficiency_lt_top_iff).mpr
                ((isLowerSemiFredholm_iff_cofg_range (D ⟨n - 1, by omega⟩)).mp hlast_low)))
    obtain ⟨A, hA⟩ := exists_interval_completion_isFredholm hcl_all hjk hj_def hj_nul hk_nul
      hk_def hbefore hafter
    exact ⟨A, hA (upperTriangularOp D A) (upperTriangularOp_apply D A)⟩

/-- **Theorem 2.31 (`\label{FREDHOLM}`, `(ii) ⇒ (iii)`)**: necessary conditions for the existence
of a Fredholm completion $T_n^d(A) \in \Phi(\mathcal{H}_1 \oplus \cdots \oplus \mathcal{H}_n)$
($n \ge 2$), valid without assuming separability. -/
theorem fredholm_necessity_of_exists_upperTriangularOp
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i}
    (hex : ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsFredholm) :
    ((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧ (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm) ∧
      (((∀ j : Fin n, 0 < j.val → (D j).IsUpperSemiFredholm) ∧
          (∀ k : Fin n, k.val + 1 < n → (D k).IsLowerSemiFredholm)) ∨
        (∃ j k : Fin n, j.val + 1 < n ∧ 0 < k.val ∧ j < k ∧
          (D j).deficiency = ⊤ ∧ (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
          (D k).nullity = ⊤ ∧ (∀ s : Fin n, k ≤ s → s.val + 1 < n → (D s).deficiency < ⊤))) := by
  have : NeZero n := ⟨by omega⟩
  let ilast : Fin n := ⟨n - 1, by omega⟩
  rcases hex with ⟨A, hfred⟩
  rcases (isFredholm_iff_isUpperSemiFredholm_and_isLowerSemiFredholm _).mp hfred with ⟨hup, hlow⟩
  have h0_up : (D ⟨0, by omega⟩).IsUpperSemiFredholm :=
    upperSemiFredholm_topLeft_of_upperTriangularOp hup
  rcases master_lowerSemiFredholm_necessity hlow with
    hall_low | ⟨k, hk_pos, hk_nul, hk_low, hk_after⟩
  · refine ⟨⟨h0_up, hall_low ilast⟩, ?_⟩
    rcases master_upperSemiFredholm_necessity hup with
      ⟨hall_up, _⟩ | ⟨j, hj_lt, hj_def, _, _⟩
    · exact Or.inl ⟨fun s _ ↦ hall_up s, fun s _ ↦ hall_low s⟩
    · exact False.elim ((((D j).deficiency_lt_top_iff).mpr
        ((isLowerSemiFredholm_iff_cofg_range (D j)).mp (hall_low j))).ne hj_def)
  · have hkl : k ≤ ilast := by change k.val ≤ n - 1; have := k.isLt; omega
    have hlast_low : (D ilast).IsLowerSemiFredholm := by
      rcases eq_or_lt_of_le hkl with hkeq | hlt
      · cases hkeq; exact hk_low
      · exact (hk_after _ hlt).isLowerSemiFredholm
    have hdef_ge_k : ∀ s : Fin n, k ≤ s → s.val + 1 < n → (D s).deficiency < ⊤ := fun s hks _ ↦ by
      rcases eq_or_lt_of_le hks with rfl | hlt
      · exact ((D k).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range (D k)).mp hk_low)
      · exact ((D s).deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range (D s)).mp (hk_after s hlt).isLowerSemiFredholm)
    refine ⟨⟨h0_up, hlast_low⟩, ?_⟩
    rcases master_upperSemiFredholm_necessity hup with
      ⟨hall_up, _⟩ | ⟨j, hj_lt, hj_def, hj_up, hj_before⟩
    · exact False.elim ((((D k).nullity_lt_top_iff).mpr (hall_up k).finite_ker).ne hk_nul)
    · have hnul_le_j : ∀ s : Fin n, s ≤ j → (D s).nullity < ⊤ := fun s hsj ↦ by
        rcases eq_or_lt_of_le hsj with rfl | hlt
        · exact ((D s).nullity_lt_top_iff).mpr hj_up.finite_ker
        · exact ((D s).nullity_lt_top_iff).mpr (hj_before s hlt).isUpperSemiFredholm.finite_ker
      have hjk : j < k := by
        by_contra hnot_lt
        exact (hnul_le_j k (not_lt.mp hnot_lt)).ne hk_nul
      exact Or.inr ⟨j, k, hj_lt, hk_pos, hjk, hj_def, fun s _ hsj ↦ hnul_le_j s hsj,
        hk_nul, hdef_ge_k⟩

/-- **Theorem 2.31 (`\label{FREDHOLM}`, combined `(i) ⇒ (ii) ⇒ (iii)`)**: full implication chain
characterizing Fredholm completions of $T_n^d(A)$. -/
theorem fredholm_completion_implications
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    ((((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧ (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm) ∧
        (((∀ j : Fin n, 0 < j.val → (D j).IsUpperSemiFredholm) ∧
            (∀ k : Fin n, k.val + 1 < n → (D k).IsLowerSemiFredholm)) ∨
          (∃ j k : Fin n, j.val + 1 < n ∧ 0 < k.val ∧ j < k ∧
            (D j).deficiency = ⊤ ∧ (D j).nullity < ⊤ ∧
            (D k).nullity = ⊤ ∧ (D k).deficiency < ⊤ ∧
            (∀ s : Fin n, s < j → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤) ∧
            (∀ s : Fin n, k < s → (D s).nullity < ⊤ ∧ (D s).deficiency < ⊤) ∧
            (∀ s : Fin n, 0 < s.val → s.val + 1 < n → IsClosed ((D s).range : Set (H s)))))) →
      (∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsFredholm)) ∧
    ((∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsFredholm) →
      (((D ⟨0, by omega⟩).IsUpperSemiFredholm ∧ (D ⟨n - 1, by omega⟩).IsLowerSemiFredholm) ∧
        (((∀ j : Fin n, 0 < j.val → (D j).IsUpperSemiFredholm) ∧
            (∀ k : Fin n, k.val + 1 < n → (D k).IsLowerSemiFredholm)) ∨
          (∃ j k : Fin n, j.val + 1 < n ∧ 0 < k.val ∧ j < k ∧
            (D j).deficiency = ⊤ ∧ (∀ s : Fin n, 0 < s.val → s ≤ j → (D s).nullity < ⊤) ∧
            (D k).nullity = ⊤ ∧ (∀ s : Fin n, k ≤ s → s.val + 1 < n → (D s).deficiency < ⊤))))) :=
  ⟨fun ⟨ha, hb⟩ ↦ exists_upperTriangularOp_isFredholm_of_sufficient hn ha hb,
   fredholm_necessity_of_exists_upperTriangularOp hn⟩

private lemma not_isFredholm_of_nullity_top_sum_lt
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {k : Fin n} (hk : 0 < k.val)
    (hk_nul : (D k).nullity = ⊤) (hk_sum : (∑ s ∈ Finset.univ.filter (· < k), (D s).deficiency) < ⊤)
    (A : UpperTriangularEntries H) : ¬ (upperTriangularOp D A).IsFredholm := fun hA ↦ by
  rcases (fredholm_necessity_of_exists_upperTriangularOp hn ⟨A, hA⟩).2 with
    ⟨hup, _⟩ | ⟨j, _, _, _, _, hj_def, hnul_le, _, _⟩
  · exact (((D k).nullity_lt_top_iff).mpr (hup k hk).finite_ker).ne hk_nul
  · by_cases hkj : k ≤ j
    · exact (hnul_le k hk hkj).ne hk_nul
    · exact ((finset_sum_enat_lt_top_iff _ _).mp hk_sum j
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hkj⟩)).ne hj_def

private lemma not_isFredholm_of_deficiency_top_sum_lt
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    {D : ∀ i : Fin n, H i →L[ℂ] H i} {k : Fin n} (hk : k.val + 1 < n)
    (hk_def : (D k).deficiency = ⊤) (hk_sum : (∑ s ∈ Finset.univ.filter (k < ·), (D s).nullity) < ⊤)
    (A : UpperTriangularEntries H) : ¬ (upperTriangularOp D A).IsFredholm := fun hA ↦ by
  rcases (fredholm_necessity_of_exists_upperTriangularOp hn ⟨A, hA⟩).2 with
    ⟨_, hlow⟩ | ⟨_, k', _, _, _, _, _, hk'_nul, hdef_ge⟩
  · exact (((D k).deficiency_lt_top_iff).mpr
      ((isLowerSemiFredholm_iff_cofg_range _).mp (hlow k hk))).ne hk_def
  · by_cases hkk' : k' ≤ k
    · exact (hdef_ge k hkk' hk).ne hk_def
    · exact ((finset_sum_enat_lt_top_iff _ _).mp hk_sum k'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k', not_le.mp hkk'⟩)).ne hk'_nul

private lemma essentialSpectrum_enclosure_left
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] [∀ i, CompleteSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          ({μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (· < k),
                (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
            {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (k < ·),
                (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤})) ∪
        ({μ : ℂ | (D ⟨n - 1, by omega⟩ - μ • 1).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < (⟨n - 1, by omega⟩ : Fin n)),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
          {μ : ℂ | (D ⟨0, by omega⟩ - μ • 1).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter ((⟨0, by omega⟩ : Fin n) < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ⊆
      ⋂ A : UpperTriangularEntries H, essentialSpectrum ℂ (upperTriangularOp D A) := by
  intro μ hμ
  refine Set.mem_iInter.mpr fun A ↦ ?_
  rw [mem_essentialSpectrum_iff, upperTriangularOp_sub_smul_one]
  let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
  intro hA
  rcases fredholm_necessity_of_exists_upperTriangularOp hn (D := Dμ) ⟨A, hA⟩ with
    ⟨⟨h0, hlast⟩, _⟩
  rcases hμ with ((hμ0 | hμn) | hmid) | (⟨hn_nul, hn_sum⟩ | ⟨h0_def, h0_sum⟩)
  · exact hμ0 h0
  · exact hμn hlast
  · rw [Set.mem_iUnion₂] at hmid
    rcases hmid with ⟨k, ⟨hk1, hk2⟩, ⟨hk_nul, hk_sum⟩ | ⟨hk_def, hk_sum⟩⟩
    · exact not_isFredholm_of_nullity_top_sum_lt hn (D := Dμ) hk1 hk_nul hk_sum A hA
    · exact not_isFredholm_of_deficiency_top_sum_lt hn (D := Dμ) hk2 hk_def hk_sum A hA
  · exact not_isFredholm_of_nullity_top_sum_lt hn (D := Dμ) (show 0 < n - 1 by omega)
      hn_nul hn_sum A hA
  · exact not_isFredholm_of_deficiency_top_sum_lt hn (D := Dμ) (show 0 + 1 < n by omega)
      h0_def h0_sum A hA

private lemma essentialSpectrum_enclosure_right
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (⋂ A : UpperTriangularEntries H, essentialSpectrum ℂ (upperTriangularOp D A)) ⊆
      upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          ({μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (· < k),
                (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
            {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (k < ·),
                (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤})) ∪
        ({μ : ℂ | (D ⟨n - 1, by omega⟩ - μ • 1).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < (⟨n - 1, by omega⟩ : Fin n)),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
          {μ : ℂ | (D ⟨0, by omega⟩ - μ • 1).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter ((⟨0, by omega⟩ : Fin n) < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))}) := by
  intro μ hμ
  by_contra hnot
  let Dμ : ∀ i : Fin n, H i →L[ℂ] H i := fun i ↦ D i - μ • (1 : H i →L[ℂ] H i)
  have h0_up : (Dμ ⟨0, by omega⟩).IsUpperSemiFredholm := by
    by_contra h; exact hnot (Or.inl (Or.inl (Or.inl (Or.inl h))))
  have hlast_low : (Dμ ⟨n - 1, by omega⟩).IsLowerSemiFredholm := by
    by_contra h; exact hnot (Or.inl (Or.inl (Or.inl (Or.inr h))))
  have hcl_mid (k : Fin n) (hk1 : 0 < k.val) (hk2 : k.val + 1 < n) :
      IsClosed ((Dμ k).range : Set (H k)) := by
    by_contra hnc; exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨k, ⟨hk1, hk2⟩, hnc⟩))
  have hnot_plus (k : Fin n) (hk : 0 < k.val) :
      ¬ ((Dμ k).nullity = ⊤ ∧
        (∑ s ∈ Finset.univ.filter (· < k), (Dμ s).deficiency) < ⊤) := fun hp ↦ by
    by_cases hk_lt : k.val + 1 < n
    · exact hnot (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, ⟨hk, hk_lt⟩, Or.inl hp⟩))))
    · exact hnot (Or.inl (Or.inr (Or.inl
        (cast_pred_fin (fun t ↦ (Dμ t).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < t), (Dμ s).deficiency) < ⊤)
          (fin_eq_last_of_not_lt hn hk_lt).symm hp))))
  have hnot_minus (k : Fin n) (hk : k.val + 1 < n) :
      ¬ ((Dμ k).deficiency = ⊤ ∧
        (∑ s ∈ Finset.univ.filter (k < ·), (Dμ s).nullity) < ⊤) := fun hm ↦ by
    by_cases hk_pos : 0 < k.val
    · exact hnot (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, ⟨hk_pos, hk⟩, Or.inr hm⟩))))
    · exact hnot (Or.inl (Or.inr (Or.inr
        (cast_pred_fin (fun t ↦ (Dμ t).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (t < ·), (Dμ s).nullity) < ⊤)
          (fin_eq_zero_of_not_pos hn hk_pos).symm hm))))
  have h0_nul : (Dμ ⟨0, by omega⟩).nullity < ⊤ :=
    ((Dμ ⟨0, by omega⟩).nullity_lt_top_iff).mpr h0_up.finite_ker
  have hlast_def : (Dμ ⟨n - 1, by omega⟩).deficiency < ⊤ :=
    ((Dμ ⟨n - 1, by omega⟩).deficiency_lt_top_iff).mpr
      ((isLowerSemiFredholm_iff_cofg_range (Dμ ⟨n - 1, by omega⟩)).mp hlast_low)
  classical
  have hb :
      ((∀ j : Fin n, 0 < j.val → (Dμ j).IsUpperSemiFredholm) ∧
        (∀ k : Fin n, k.val + 1 < n → (Dμ k).IsLowerSemiFredholm)) ∨
      (∃ j k : Fin n, j.val + 1 < n ∧ 0 < k.val ∧ j < k ∧
        (Dμ j).deficiency = ⊤ ∧ (Dμ j).nullity < ⊤ ∧
        (Dμ k).nullity = ⊤ ∧ (Dμ k).deficiency < ⊤ ∧
        (∀ s : Fin n, s < j → (Dμ s).nullity < ⊤ ∧ (Dμ s).deficiency < ⊤) ∧
        (∀ s : Fin n, k < s → (Dμ s).nullity < ⊤ ∧ (Dμ s).deficiency < ⊤) ∧
        (∀ s : Fin n, 0 < s.val → s.val + 1 < n → IsClosed ((Dμ s).range : Set (H s)))) := by
    by_cases hex_j : ∃ j : Fin n, j.val + 1 < n ∧ (Dμ j).deficiency = ⊤
    · right
      obtain ⟨j₀, ⟨hj₀_lt, hj₀_def⟩, hj₀_min⟩ := exists_min_fin hex_j
      have hdef_lt_before (s : Fin n) (hs : s < j₀) : (Dμ s).deficiency < ⊤ :=
        lt_top_iff_ne_top.mpr fun htop ↦ hj₀_min s hs ⟨by omega, htop⟩
      have hnul_le_j₀ (s : Fin n) (hs : s ≤ j₀) : (Dμ s).nullity < ⊤ := by
        by_cases hs0 : s.val = 0
        · exact cast_pred_fin (fun t ↦ (Dμ t).nullity < ⊤)
            (fin_eq_zero_of_val_eq_zero hn hs0) h0_nul
        · have hsum_lt : (∑ r ∈ Finset.univ.filter (· < s), (Dμ r).deficiency) < ⊤ :=
            (finset_sum_enat_lt_top_iff _ _).mpr fun r hr ↦
              hdef_lt_before r (lt_of_lt_of_le (Finset.mem_filter.mp hr).2 hs)
          exact lt_top_iff_ne_top.mpr fun htop ↦
            hnot_plus s (Nat.pos_of_ne_zero hs0) ⟨htop, hsum_lt⟩
      have hex_k : ∃ k : Fin n, 0 < k.val ∧ (Dμ k).nullity = ⊤ := by
        by_contra hno_k; push Not at hno_k
        have hsum_after : (∑ r ∈ Finset.univ.filter (j₀ < ·), (Dμ r).nullity) < ⊤ :=
          (finset_sum_enat_lt_top_iff _ _).mpr fun r hr ↦
            lt_top_iff_ne_top.mpr (hno_k r (by have := (Finset.mem_filter.mp hr).2; omega))
        exact hnot_minus j₀ hj₀_lt ⟨hj₀_def, hsum_after⟩
      obtain ⟨k₀, ⟨hk₀_pos, hk₀_nul⟩, hk₀_max⟩ := exists_max_fin hex_k
      have hnul_lt_after (s : Fin n) (hs : k₀ < s) : (Dμ s).nullity < ⊤ :=
        lt_top_iff_ne_top.mpr fun htop ↦ hk₀_max s hs ⟨by omega, htop⟩
      have hdef_ge_k₀ (s : Fin n) (hs : k₀ ≤ s) : (Dμ s).deficiency < ⊤ := by
        by_cases hsn : s.val + 1 < n
        · have hsum_lt : (∑ r ∈ Finset.univ.filter (s < ·), (Dμ r).nullity) < ⊤ :=
            (finset_sum_enat_lt_top_iff _ _).mpr fun r hr ↦
              hnul_lt_after r (lt_of_le_of_lt hs (Finset.mem_filter.mp hr).2)
          exact lt_top_iff_ne_top.mpr fun htop ↦ hnot_minus s hsn ⟨htop, hsum_lt⟩
        · exact cast_pred_fin (fun t ↦ (Dμ t).deficiency < ⊤)
            (fin_eq_last_of_not_lt hn hsn) hlast_def
      have hjk : j₀ < k₀ := by
        by_contra hnot_lt; exact (hnul_le_j₀ k₀ (not_lt.mp hnot_lt)).ne hk₀_nul
      exact ⟨j₀, k₀, hj₀_lt, hk₀_pos, hjk, hj₀_def, hnul_le_j₀ j₀ le_rfl,
        hk₀_nul, hdef_ge_k₀ k₀ le_rfl,
        fun s hs ↦ ⟨hnul_le_j₀ s hs.le, hdef_lt_before s hs⟩,
        fun s hs ↦ ⟨hnul_lt_after s hs, hdef_ge_k₀ s hs.le⟩, hcl_mid⟩
    · left; push Not at hex_j
      have hdef_all (s : Fin n) : (Dμ s).deficiency < ⊤ := by
        by_cases hsn : s.val + 1 < n
        · exact lt_top_iff_ne_top.mpr (hex_j s hsn)
        · exact cast_pred_fin (fun t ↦ (Dμ t).deficiency < ⊤)
            (fin_eq_last_of_not_lt hn hsn) hlast_def
      refine ⟨fun j hj ↦ ?_, fun k _ ↦ (isLowerSemiFredholm_iff_cofg_range (Dμ k)).mpr
        (((Dμ k).deficiency_lt_top_iff).mp (hdef_all k))⟩
      have hsum_lt : (∑ r ∈ Finset.univ.filter (· < j), (Dμ r).deficiency) < ⊤ :=
        (finset_sum_enat_lt_top_iff _ _).mpr fun r _ ↦ hdef_all r
      have hnul_lt : (Dμ j).nullity < ⊤ :=
        lt_top_iff_ne_top.mpr fun htop ↦ hnot_plus j hj ⟨htop, hsum_lt⟩
      exact .of_isClosed_range_of_finite_ker (Dμ j)
        (isClosed_range_of_deficiency_lt_top (hdef_all j)) (((Dμ j).nullity_lt_top_iff).mp hnul_lt)
  obtain ⟨A, hAf⟩ := exists_upperTriangularOp_isFredholm_of_sufficient hn ⟨h0_up, hlast_low⟩ hb
  have hmem := Set.mem_iInter.mp hμ A
  rw [mem_essentialSpectrum_iff, upperTriangularOp_sub_smul_one] at hmem
  exact hmem hAf

/-- **Corollary 2.34 (`\label{POSLEDICA9}`, corrected version of Wu–Huang 2020, Theorem 3)**:
two-sided enclosure for $\bigcap_{A \in \mathcal{B}_n} \sigma_e(T_n^d(A))$ ($n \ge 2$). -/
theorem iInter_essentialSpectrum_enclosure
    {n : ℕ} (hn : 2 ≤ n) {H : Fin n → Type u}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] [∀ i, SeparableSpace (H i)]
    (D : ∀ i : Fin n, H i →L[ℂ] H i) :
    (upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          ({μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (· < k),
                (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
            {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (k < ·),
                (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤})) ∪
        ({μ : ℂ | (D ⟨n - 1, by omega⟩ - μ • 1).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < (⟨n - 1, by omega⟩ : Fin n)),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
          {μ : ℂ | (D ⟨0, by omega⟩ - μ • 1).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter ((⟨0, by omega⟩ : Fin n) < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ⊆
      ⋂ A : UpperTriangularEntries H, essentialSpectrum ℂ (upperTriangularOp D A)) ∧
    ((⋂ A : UpperTriangularEntries H, essentialSpectrum ℂ (upperTriangularOp D A)) ⊆
      upperSemiFredholmSpectrum ℂ (D ⟨0, by omega⟩) ∪
        lowerSemiFredholmSpectrum ℂ (D ⟨n - 1, by omega⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          ({μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).nullity = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (· < k),
                (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
            {μ : ℂ | (D k - μ • (1 : H k →L[ℂ] H k)).deficiency = ⊤ ∧
              (∑ s ∈ Finset.univ.filter (k < ·),
                (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤})) ∪
        ({μ : ℂ | (D ⟨n - 1, by omega⟩ - μ • 1).nullity = ⊤ ∧
            (∑ s ∈ Finset.univ.filter (· < (⟨n - 1, by omega⟩ : Fin n)),
              (D s - μ • (1 : H s →L[ℂ] H s)).deficiency) < ⊤} ∪
          {μ : ℂ | (D ⟨0, by omega⟩ - μ • 1).deficiency = ⊤ ∧
            (∑ s ∈ Finset.univ.filter ((⟨0, by omega⟩ : Fin n) < ·),
              (D s - μ • (1 : H s →L[ℂ] H s)).nullity) < ⊤}) ∪
        (⋃ (k : Fin n) (_ : 0 < k.val ∧ k.val + 1 < n),
          {μ : ℂ | ¬ IsClosed ((D k - μ • (1 : H k →L[ℂ] H k)).range : Set (H k))})) :=
  ⟨essentialSpectrum_enclosure_left hn D, essentialSpectrum_enclosure_right hn D⟩

/-- **Theorem 2.36**: exact necessary and sufficient conditions for the
existence of a Fredholm $2 \times 2$ upper-triangular completion
$T_2^d(A_{12}) \in \Phi(\mathcal{H}_1 \oplus \mathcal{H}_2)$. -/
theorem exists_upperTriangularOp2_isFredholm_iff_conditions
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (∃ A₁₂ : H₂ →L[ℂ] H₁, (upperTriangularOp2 D₁ D₂ A₁₂).IsFredholm) ↔
      (D₁.IsUpperSemiFredholm ∧ D₂.IsLowerSemiFredholm) ∧
        ((D₁.deficiency = ⊤ ∧ D₂.nullity = ⊤) ∨
          (D₂.IsUpperSemiFredholm ∧ D₁.IsLowerSemiFredholm)) := by
  rw [exists_upperTriangularOp2_isFredholm_iff]
  refine ⟨fun hex ↦ ?_, fun ⟨⟨h1_up, h2_low⟩, hb⟩ ↦ ?_⟩
  · rcases fredholm_necessity_of_exists_upperTriangularOp (le_refl 2) hex with
      ⟨⟨h1_up, h2_low⟩, ⟨hup, hlow⟩ | ⟨j, k, hj_lt, hk_pos, _, hj_def, _, hk_nul, _⟩⟩
    · exact ⟨⟨h1_up, h2_low⟩, Or.inr ⟨hup 1 (by decide), hlow 0 (by decide)⟩⟩
    · have hj0 : j = 0 := by fin_cases j <;> [rfl; simp at hj_lt]
      have hk1 : k = 1 := by fin_cases k <;> [simp at hk_pos; rfl]
      subst hj0; subst hk1
      exact ⟨⟨h1_up, h2_low⟩, Or.inl ⟨hj_def, hk_nul⟩⟩
  · refine exists_upperTriangularOp_isFredholm_of_sufficient (le_refl 2) ⟨h1_up, h2_low⟩ ?_
    rcases hb with ⟨h1_def, h2_nul⟩ | ⟨h2_up, h1_low⟩
    · right
      exact ⟨0, 1, by decide, by decide, by decide, h1_def,
        (D₁.nullity_lt_top_iff).mpr h1_up.finite_ker, h2_nul,
        (D₂.deficiency_lt_top_iff).mpr ((isLowerSemiFredholm_iff_cofg_range D₂).mp h2_low),
        fun s hs ↦ False.elim (Fin.not_lt_zero s hs),
        fun s hs ↦ by fin_cases s <;> simp at hs, fun s hs1 hs2 ↦ by omega⟩
    · left
      exact ⟨fun j hj ↦ by fin_cases j <;> [simp at hj; exact h2_up],
        fun k hk ↦ by fin_cases k <;> [exact h1_low; simp at hk]⟩

/-- **Corollary 2.37**: exact description of the essential perturbation
spectrum $\bigcap_{A \in \mathcal{B}_2} \sigma_e(T_2^d(A))$ for $2 \times 2$ operator matrices. -/
theorem iInter_essentialSpectrum_upperTriangularOp2_eq
    {H₁ H₂ : Type u}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [SeparableSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [SeparableSpace H₂]
    (D₁ : H₁ →L[ℂ] H₁) (D₂ : H₂ →L[ℂ] H₂) :
    (⋂ A₁₂ : H₂ →L[ℂ] H₁, essentialSpectrum ℂ (upperTriangularOp2 D₁ D₂ A₁₂)) =
      upperSemiFredholmSpectrum ℂ D₁ ∪ lowerSemiFredholmSpectrum ℂ D₂ ∪
        ({μ : ℂ | (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity = ⊤ ∧
            (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency < ⊤} ∪
          {μ : ℂ | (D₁ - μ • (1 : H₁ →L[ℂ] H₁)).deficiency = ⊤ ∧
            (D₂ - μ • (1 : H₂ →L[ℂ] H₂)).nullity < ⊤}) := by
  ext μ
  rw [Set.mem_iInter]
  simp only [mem_essentialSpectrum_iff, upperTriangularOp2_sub_smul_one]
  rw [← not_exists, exists_upperTriangularOp2_isFredholm_iff_conditions]
  let D₁μ := D₁ - μ • (1 : H₁ →L[ℂ] H₁)
  let D₂μ := D₂ - μ • (1 : H₂ →L[ℂ] H₂)
  change ¬ ((D₁μ.IsUpperSemiFredholm ∧ D₂μ.IsLowerSemiFredholm) ∧
      ((D₁μ.deficiency = ⊤ ∧ D₂μ.nullity = ⊤) ∨
        (D₂μ.IsUpperSemiFredholm ∧ D₁μ.IsLowerSemiFredholm))) ↔
    (¬ D₁μ.IsUpperSemiFredholm ∨ ¬ D₂μ.IsLowerSemiFredholm) ∨
      ((D₂μ.nullity = ⊤ ∧ D₁μ.deficiency < ⊤) ∨ (D₁μ.deficiency = ⊤ ∧ D₂μ.nullity < ⊤))
  refine ⟨fun hnot ↦ ?_, fun hrhs ⟨⟨h1_up, h2_low⟩, hb⟩ ↦ ?_⟩
  · by_cases h1_up : D₁μ.IsUpperSemiFredholm
    · by_cases h2_low : D₂μ.IsLowerSemiFredholm
      · right
        have hcl₂ : IsClosed (D₂μ.range : Set H₂) :=
          isClosed_range_of_deficiency_lt_top ((D₂μ.deficiency_lt_top_iff).mpr
            ((isLowerSemiFredholm_iff_cofg_range D₂μ).mp h2_low))
        by_cases h1_def : D₁μ.deficiency = ⊤
        · by_cases h2_nul : D₂μ.nullity = ⊤
          · exact False.elim (hnot ⟨⟨h1_up, h2_low⟩, Or.inl ⟨h1_def, h2_nul⟩⟩)
          · exact Or.inr ⟨h1_def, lt_top_iff_ne_top.mpr h2_nul⟩
        · have h1_def_lt : D₁μ.deficiency < ⊤ := lt_top_iff_ne_top.mpr h1_def
          have h1_low : D₁μ.IsLowerSemiFredholm :=
            (isLowerSemiFredholm_iff_cofg_range D₁μ).mpr ((D₁μ.deficiency_lt_top_iff).mp h1_def_lt)
          by_cases h2_nul : D₂μ.nullity = ⊤
          · exact Or.inl ⟨h2_nul, h1_def_lt⟩
          · exact False.elim (hnot ⟨⟨h1_up, h2_low⟩, Or.inr ⟨.of_isClosed_range_of_finite_ker D₂μ
              hcl₂ ((D₂μ.nullity_lt_top_iff).mp (lt_top_iff_ne_top.mpr h2_nul)), h1_low⟩⟩)
      · exact Or.inl (Or.inr h2_low)
    · exact Or.inl (Or.inl h1_up)
  · rcases hrhs with (hn1 | hn2) | (⟨h2_nul, h1_lt⟩ | ⟨h1_def, h2_lt⟩)
    · exact hn1 h1_up
    · exact hn2 h2_low
    · rcases hb with ⟨h1_def, _⟩ | ⟨h2_up, _⟩
      · exact h1_lt.ne h1_def
      · exact ((D₂μ.nullity_lt_top_iff).mpr h2_up.finite_ker).ne h2_nul
    · rcases hb with ⟨_, h2_nul⟩ | ⟨_, h1_low⟩
      · exact h2_lt.ne h2_nul
      · exact ((D₁μ.deficiency_lt_top_iff).mpr
          ((isLowerSemiFredholm_iff_cofg_range D₁μ).mp h1_low)).ne h1_def

end FredholmSection

/-! ### 4. Concrete Infinite-Dimensional Separable Hilbert Witnesses -/

section ConcreteWitnesses

/-- Non-degenerate infinite-dimensional separable Hilbert witness instantiating the non-Fredholm
diagonal branch (`\beta(D_1) = \alpha(D_2) = \infty`) of Theorem 2.36 on
$\mathcal{H} = \ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$: `lpDoubleShift` and its adjoint
`adjoint lpDoubleShift` are neither Fredholm individually, yet admit a Fredholm $2 \times 2$
upper-triangular completion `upperTriangularOp2 lpDoubleShift (adjoint lpDoubleShift) A₁₂`. -/
theorem exists_fredholm_completion_lpDoubleShift :
    ¬ lpDoubleShift.IsFredholm ∧
      ¬ (adjoint lpDoubleShift).IsFredholm ∧
      ∃ A₁₂ : lp (fun _ : ℕ × ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ × ℕ ↦ ℂ) 2,
        (upperTriangularOp2 lpDoubleShift (adjoint lpDoubleShift) A₁₂).IsFredholm := by
  have : SeparableSpace (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := lp.separableSpace (by norm_num)
  refine ⟨not_isFredholm_lpDoubleShift, not_isFredholm_adjoint_lpDoubleShift, ?_⟩
  rw [exists_upperTriangularOp2_isFredholm_iff_conditions]
  exact ⟨⟨isUpperSemiFredholm_lpDoubleShift, isLowerSemiFredholm_adjoint_lpDoubleShift⟩,
    Or.inl ⟨deficiency_lpDoubleShift, nullity_adjoint_lpDoubleShift⟩⟩

/-- Non-degenerate $3 \times 3$ interval Fredholm completion witness instantiating the interval
branch (`j = 0 < k = 2`, `D 0 = lpDoubleShift`, `D 1 = 1`, `D 2 = adjoint lpDoubleShift`) of
Theorem 2.31 on $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$. -/
theorem exists_interval_fredholm_completion_witness :
    let H : Fin 3 → Type := fun _ ↦ lp (fun _ : ℕ × ℕ ↦ ℂ) 2
    let D : ∀ i : Fin 3, H i →L[ℂ] H i :=
      Fin.cases lpDoubleShift (Fin.cases 1 (fun _ ↦ adjoint lpDoubleShift))
    ¬ (D 0).IsFredholm ∧
      ¬ (D 2).IsFredholm ∧
      ∃ A : UpperTriangularEntries H, (upperTriangularOp D A).IsFredholm := by
  let H : Fin 3 → Type := fun _ ↦ lp (fun _ : ℕ × ℕ ↦ ℂ) 2
  let D : ∀ i : Fin 3, H i →L[ℂ] H i :=
    Fin.cases lpDoubleShift (Fin.cases 1 (fun _ ↦ adjoint lpDoubleShift))
  have : ∀ i : Fin 3, SeparableSpace (H i) := fun _ ↦ lp.separableSpace (by norm_num)
  refine ⟨not_isFredholm_lpDoubleShift, not_isFredholm_adjoint_lpDoubleShift, ?_⟩
  refine exists_upperTriangularOp_isFredholm_of_sufficient (n := 3) (by decide) ⟨?_, ?_⟩ (Or.inr ?_)
  · change lpDoubleShift.IsUpperSemiFredholm
    exact isUpperSemiFredholm_lpDoubleShift
  · change (adjoint lpDoubleShift).IsLowerSemiFredholm
    exact isLowerSemiFredholm_adjoint_lpDoubleShift
  · refine ⟨0, 2, by decide, by decide, by decide,
      deficiency_lpDoubleShift, nullity_lpDoubleShift.le.trans_lt (by decide),
      nullity_adjoint_lpDoubleShift,
      deficiency_adjoint_lpDoubleShift.le.trans_lt (by decide),
      fun s hs ↦ False.elim (Fin.not_lt_zero s hs),
      fun s hs ↦ absurd hs (not_lt.mpr (Fin.le_last s)),
      fun s hs1 hs2 ↦ ?_⟩
    have hs1' : s = 1 := by omega
    subst hs1'
    change IsClosed ((1 : H 1 →L[ℂ] H 1).range : Set (H 1))
    exact IsFredholm.id.isClosed_range

/-- Non-degenerate $3 \times 3$ single-row upper semi-Weyl completion witness instantiating
Theorem 2.1 on $\ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$ with
`D 0 = lpDoubleShift`, `D 1 = 1`, and `D 2 = 0`: `D 0` is not Fredholm and `D 2 = 0` is not upper
semi-Fredholm, yet there exists a strictly upper-triangular completion `upperTriangularOp D A`
that is both upper semi-Weyl and upper semi-Fredholm. -/
theorem exists_upperSemiWeyl_completion_nonUpperSemiFredholm_witness :
    let H : Fin 3 → Type := fun _ ↦ lp (fun _ : ℕ × ℕ ↦ ℂ) 2
    let D : ∀ i : Fin 3, H i →L[ℂ] H i :=
      Fin.cases lpDoubleShift (Fin.cases (1 : H 1 →L[ℂ] H 1) (fun _ ↦ (0 : H 2 →L[ℂ] H 2)))
    ¬ (D 0).IsFredholm ∧
      ¬ (D 2).IsUpperSemiFredholm ∧
      ∃ A : UpperTriangularEntries H,
        (upperTriangularOp D A).IsUpperSemiWeyl ∧ (upperTriangularOp D A).IsUpperSemiFredholm := by
  let H : Fin 3 → Type := fun _ ↦ lp (fun _ : ℕ × ℕ ↦ ℂ) 2
  let D : ∀ i : Fin 3, H i →L[ℂ] H i :=
    Fin.cases lpDoubleShift (Fin.cases (1 : H 1 →L[ℂ] H 1) (fun _ ↦ (0 : H 2 →L[ℂ] H 2)))
  have hH_inf : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ × ℕ ↦ ℂ) 2) := fun hfin ↦
    ((adjoint lpDoubleShift).nullity_eq_top_iff.mp nullity_adjoint_lpDoubleShift) inferInstance
  have h0_not_up : ¬ (D 2).IsUpperSemiFredholm := fun hup ↦ by
    have hker : FiniteDimensional ℂ (0 : H 2 →L[ℂ] H 2).ker := hup.finite_ker
    have heq : (0 : H 2 →L[ℂ] H 2).ker = ⊤ := LinearMap.ker_zero
    rw [heq] at hker
    exact hH_inf (Submodule.topEquiv (R := ℂ) (M := H 2)).finiteDimensional
  have hclosed : ∀ i : Fin 3, IsClosed ((D i).range : Set (H i)) := fun i ↦ by
    fin_cases i
    · exact isUpperSemiFredholm_lpDoubleShift.isClosed_range
    · exact IsFredholm.id.isClosed_range
    · have hr : ((0 : H 2 →L[ℂ] H 2) : H 2 →ₗ[ℂ] H 2).range = ⊥ := by
        rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
      change IsClosed (((0 : H 2 →L[ℂ] H 2).range : Submodule ℂ (H 2)) : Set (H 2))
      rw [hr]
      exact isClosed_singleton
  have hdef : (D 0).deficiency = ⊤ := deficiency_lpDoubleShift
  have hnul : ∀ s : Fin 3, s ≤ 0 → (D s).nullity < ⊤ := fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs (Fin.zero_le s)
    subst hs0
    change lpDoubleShift.nullity < ⊤
    exact nullity_lpDoubleShift.le.trans_lt (by decide)
  obtain ⟨A, hA⟩ := @exists_single_row_completion_upperSemiFredholm 3 H _ _ _
    (fun _ ↦ lp.separableSpace (by norm_num)) D hclosed 0 hdef hnul
  obtain ⟨hup, _, hext⟩ := hA (upperTriangularOp D A) (upperTriangularOp_apply D A)
  exact ⟨not_isFredholm_lpDoubleShift, h0_not_up, A,
    (isUpperSemiWeyl_iff _).mpr ⟨hup, hext ▸ bot_le⟩, hup⟩

/-- Concrete counterexample demonstrating why closed range of $D_2$ cannot be omitted in
`(ii) ⇒ (i)` of Zhang–Wu 2012, Theorem 2.5 (`main.tex:311`; Theorems `\label{LEVIVEJLn=2}` and
`\label{LEVIFREDHOLMn=2}`): on $H_1 = \ell^2(\mathbb{N} \times \mathbb{N}, \mathbb{C})$ and
$H_2 = \ell^2(\mathbb{N}, \mathbb{C})$, $D_1 = \mathrm{lpDoubleShift}$ is upper semi-Fredholm with
infinite deficiency, $D_2$ has non-closed range, yet there exists an isometric off-diagonal coupling
$A_{12} : H_2 \to H_1$ into $\mathcal{R}(D_1)^\perp$ making $T_2^d(A_{12})$ upper semi-Fredholm
and upper semi-Weyl. -/
theorem exists_nonclosed_range_counterexample_zhang :
    let H₁ := lp (fun _ : ℕ × ℕ ↦ ℂ) 2
    let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
    let D₁ : H₁ →L[ℂ] H₁ := lpDoubleShift
    ∃ (D₂ : H₂ →L[ℂ] H₂) (A₁₂ : H₂ →L[ℂ] H₁),
      D₁.IsUpperSemiFredholm ∧
      D₁.deficiency = ⊤ ∧
      ¬ IsClosed (D₂.range : Set H₂) ∧
      (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiFredholm ∧
      (upperTriangularOp2 D₁ D₂ A₁₂).IsUpperSemiWeyl := by
  let H₁ := lp (fun _ : ℕ × ℕ ↦ ℂ) 2
  let H₂ := lp (fun _ : ℕ ↦ ℂ) 2
  let D₁ : H₁ →L[ℂ] H₁ := lpDoubleShift
  have : SeparableSpace H₁ := lp.separableSpace (by norm_num)
  have : SeparableSpace H₂ := lp.separableSpace (by norm_num)
  have hH₂_inf : ¬ FiniteDimensional ℂ H₂ := fun hfin ↦ by
    have := hfin
    let b : HilbertBasis ℕ ℂ H₂ := HilbertBasis.ofRepr (.refl ℂ _)
    have : Finite ℕ := b.orthonormal.linearIndependent.finite_of_isNoetherian
    exact not_finite ℕ
  obtain ⟨D₂, _, _, hD₂_not_cl⟩ := exists_nullity_adjoint_eq_zero_and_not_isClosed_range hH₂_inf
  have hcl₁ : IsClosed (D₁.range : Set H₁) := isUpperSemiFredholm_lpDoubleShift.isClosed_range
  let : CompleteSpace D₁.range := hcl₁.completeSpace_coe
  have hnot_cofg₁ : ¬ D₁.range.CoFG := (D₁.deficiency_eq_top_iff).mp deficiency_lpDoubleShift
  have horth_inf : ¬ FiniteDimensional ℂ (D₁.range)ᗮ := fun hfd ↦
    hnot_cofg₁ D₁.range.quotientEquivOrthogonal.symm.toLinearEquiv.finiteDimensional
  have : SeparableSpace (D₁.range)ᗮ := by
    have : SecondCountableTopology H₁ := UniformSpace.secondCountable_of_separable H₁
    have : SecondCountableTopology (D₁.range)ᗮ := inferInstance
    exact SecondCountableTopology.to_separableSpace
  obtain ⟨Φ⟩ := nonempty_linearIsometryEquiv_lp_nat horth_inf
  let A₁₂_li : H₂ →ₗᵢ[ℂ] H₁ := (D₁.range)ᗮ.subtypeₗᵢ.comp Φ.symm.toLinearIsometry
  let A₁₂ : H₂ →L[ℂ] H₁ := A₁₂_li.toContinuousLinearMap
  let T := upperTriangularOp2 D₁ D₂ A₁₂
  have hnorm_ge (x : WithLp 2 (H₁ × H₂)) : ‖x‖ ≤ ‖T x‖ := by
    have horth : ⟪D₁ x.fst, A₁₂ x.snd⟫_ℂ = 0 := by
      have hmem : A₁₂ x.snd ∈ (D₁.range)ᗮ := (Φ.symm x.snd).2
      exact (Submodule.mem_orthogonal D₁.range (A₁₂ x.snd)).mp hmem (D₁ x.fst) ⟨x.fst, rfl⟩
    have hsq : ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
      calc ‖x‖ ^ 2
          = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x
        _ = ‖D₁ x.fst‖ ^ 2 + ‖A₁₂_li x.snd‖ ^ 2 := by
            rw [norm_lpDoubleShift_apply x.fst, A₁₂_li.norm_map x.snd]
        _ = ‖D₁ x.fst‖ * ‖D₁ x.fst‖ + ‖A₁₂_li x.snd‖ * ‖A₁₂_li x.snd‖ := by ring
        _ = ‖D₁ x.fst + A₁₂ x.snd‖ * ‖D₁ x.fst + A₁₂ x.snd‖ :=
            (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (D₁ x.fst) (A₁₂ x.snd) horth).symm
        _ = ‖(T x).fst‖ ^ 2 := by rw [upperTriangularOp2_fst_apply]; ring
        _ ≤ ‖(T x).fst‖ ^ 2 + ‖(T x).snd‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
        _ = ‖T x‖ ^ 2 := (WithLp.prod_norm_sq_eq_of_L2 (T x)).symm
    exact (sq_le_sq₀ (norm_nonneg x) (norm_nonneg (T x))).mp hsq
  have hanti : AntilipschitzWith 1 T := AntilipschitzWith.of_le_mul_dist fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub] using hnorm_ge (x - y)
  have hT_closed : IsClosed (T.range : Set (WithLp 2 (H₁ × H₂))) := by
    rw [LinearMap.coe_range]
    exact hanti.isClosed_range T.uniformContinuous
  have hT_ker : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr hanti.injective
  have hT_up : T.IsUpperSemiFredholm :=
    .of_isClosed_range_of_finite_ker T hT_closed (by rw [hT_ker]; infer_instance)
  have hT_nul : T.nullity = 0 := (T.nullity_eq_zero_iff).mpr hT_ker
  have hT_wey : T.IsUpperSemiWeyl :=
    (isUpperSemiWeyl_iff_nullity_le_deficiency T).mpr ⟨hT_up, by simp [hT_nul]⟩
  exact ⟨D₂, A₁₂, isUpperSemiFredholm_lpDoubleShift, deficiency_lpDoubleShift,
    hD₂_not_cl, hT_up, hT_wey⟩

end ConcreteWitnesses

end

end Papers.arxiv_2112_02350
