module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.CountingLemmas

/-!
# RSDFO Well-Aligned Iteration Bound

Formalization of the combined well-aligned iteration bound (``) from
Section 2.3 of Cartis and Roberts, *Scalable Subspace Methods for Derivative-Free Nonlinear
Least-Squares Optimization* (`arXiv:2102.12016`).

## Main declarations

- `card_alignedSet_le`: `#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)` (``).

## Source correspondence

`dfbgn.tex` (``, Section 2.3, lines 617–694):
``.

## Formalization Notes

In `` (`dfbgn.tex` lines 625–641), the additive term `C₂` arises from
applying `` at radius `Δ = γ̄_inc Δ_min(ε)`, so
`C₂ = C₂(γ̄_inc Δ_min(ε))` grows logarithmically as `ε → 0⁺` (`psiConst`).
-/

namespace Papers.arxiv_2102_12016

/-! ### Main Aligned-Iteration Bound -/

section IterationCounting
@[expose] public section

private lemma γmin_mul_deltaMin_le_bounds {P : RSDFOParams} (hP : P.IsAdmissible) {ε : ℝ}
    (hε : 0 ≤ ε) : P.γmin * deltaMin P ε ≤ min P.Δ₀ (P.γinc⁻¹ * P.Δmax) := by
  have hdm_le : P.γmin * deltaMin P ε ≤ deltaMin P ε :=
    mul_le_of_le_one_left (deltaMin_nonneg hP hε) hP.γmin_lt_one.le
  have hinv₁ : P.γincBar⁻¹ ≤ 1 := (inv_le_one₀ hP.γincBar_pos).mpr hP.one_lt_γincBar.le
  have hinv₂ : P.γincBar⁻¹ ≤ P.γinc⁻¹ :=
    (inv_le_inv₀ hP.γincBar_pos hP.γinc_pos).mpr hP.γinc_le_γincBar
  refine le_min ?_ ?_
  · calc P.γmin * deltaMin P ε ≤ P.γincBar⁻¹ * P.Δ₀ :=
          hdm_le.trans (deltaMin_le_inv_γincBar_mul_Δ₀ P ε)
      _ ≤ 1 * P.Δ₀ := mul_le_mul_of_nonneg_right hinv₁ hP.Δ₀_pos.le
      _ = P.Δ₀ := one_mul _
  · calc P.γmin * deltaMin P ε ≤ P.γincBar⁻¹ * P.Δ₀ :=
          hdm_le.trans (deltaMin_le_inv_γincBar_mul_Δ₀ P ε)
      _ ≤ P.γinc⁻¹ * P.Δ₀ := mul_le_mul_of_nonneg_right hinv₂ hP.Δ₀_pos.le
      _ ≤ P.γinc⁻¹ * P.Δmax :=
          mul_le_mul_of_nonneg_left hP.Δ₀_le_Δmax (inv_pos.mpr hP.γinc_pos).le

private lemma card_sdiff_le_split_linear {n p : ℕ} {P : RSDFOParams}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {traj : ℕ → RSDFOState n p} (Δ : ℝ) (K : ℕ)
    (t : Finset ℕ) (ht : verySuccSet P f traj K ⊆ t) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ t).card ≤
      ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ linearSet P f traj K) \
          verySuccSet P f traj K).card +
        ((alignedSet P f traj K ∩ smallDeltaSet traj Δ K ∩ nonLinearSet P f traj K) \
          verySuccSet P f traj K).card := by
  classical
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro k hk
  simp only [Finset.mem_sdiff, Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
    mem_linearSet_iff, mem_nonLinearSet_iff, Finset.mem_union] at hk ⊢
  rcases hk with ⟨⟨⟨hkK, ha⟩, ⟨_, hδ⟩⟩, hnt⟩
  have hnv : k ∉ verySuccSet P f traj K := fun h ↦ hnt (ht h)
  by_cases hl : IsQFullyLinear f (traj k).Q (traj k).x (traj k).Δ P.κef P.κeg (traj k).mHat
  · exact Or.inl ⟨⟨⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩, ⟨hkK, hl⟩⟩, hnv⟩
  · exact Or.inr ⟨⟨⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩, ⟨hkK, hl⟩⟩, hnv⟩

private lemma cast_card_le_add_of_subset_union {α : Type*} {s t₁ t₂ : Finset α}
    (h : ∀ x ∈ s, x ∈ t₁ ∨ x ∈ t₂) : (s.card : ℝ) ≤ (t₁.card : ℝ) + (t₂.card : ℝ) := by
  classical
  exact_mod_cast le_trans (Finset.card_le_card fun x hx ↦ Finset.mem_union.mpr (h x hx))
    (Finset.card_union_le t₁ t₂)

private lemma aligned_inter_smallDelta_card_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad) {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (hβ : P.βF ≤ c2Const P)
    (hC3 : C3Const P < 1 / 2) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ smallDeltaSet traj (deltaMin P ε) K).card : ℝ) ≤
      (1 / (1 - 2 * C3Const P)) * (2 * C3Const P *
          (((unalignedSet P f traj K ∩ smallDeltaSet traj (deltaMin P ε) K) \
            verySuccSet P f traj K).card : ℝ) +
        2 * phiConst P (f x₀) flow (P.γinc⁻¹ * P.γmin * deltaMin P ε) ε + 1) := by
  classical
  set Δm := deltaMin P ε
  have hΔm_pos := deltaMin_pos hP hε
  set Δ'' := P.γinc⁻¹ * P.γmin * Δm
  have hΔ''_pos : 0 < Δ'' := mul_pos (mul_pos (inv_pos.mpr hP.γinc_pos) hP.γmin_pos) hΔm_pos
  have hL6_m := card_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero hP htraj hβ
    (deltaMin_le_deltaStar hP hε.le) hgrad
  have hADC_bound_VS :
      ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ) ≤
        2 * ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ verySuccSet P f traj K).card : ℝ) +
          1 := by
    have h1 := (Finset.card_inter_add_card_sdiff (alignedSet P f traj K ∩ smallDeltaSet traj Δm K)
      (verySuccSet P f traj K)).symm
    have h2 := card_sdiff_le_split_linear Δm K (verySuccSet P f traj K) (fun _ h ↦ h)
    have hL9 := card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le hP htraj Δm K
    have h3 := (Finset.card_inter_add_card_sdiff
      (alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ linearSet P f traj K)
      (verySuccSet P f traj K)).symm
    rw [hL6_m, add_zero] at h3
    rw [hL6_m, zero_add] at h2
    have h4 : (alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ linearSet P f traj K ∩
          verySuccSet P f traj K).card ≤
        (alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ verySuccSet P f traj K).card :=
      Finset.card_le_card fun _ hk ↦ Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hk).1).1, (Finset.mem_inter.mp hk).2⟩
    exact_mod_cast (by omega :
      (alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card ≤
        2 * (alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ verySuccSet P f traj K).card + 1)
  have hVS_split :
      ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K ∩ verySuccSet P f traj K).card : ℝ) ≤
        ((smallDeltaSet traj Δ'' K ∩ verySuccSet P f traj K).card : ℝ) +
          ((alignedSet P f traj K ∩ largeDeltaSet traj Δ'' K ∩ succSet P f traj K).card : ℝ) := by
    refine cast_card_le_add_of_subset_union fun k hk ↦ ?_
    simp only [Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
      mem_verySuccSet_iff, mem_largeDeltaSet_iff, mem_succSet_iff] at hk ⊢
    rcases hk with ⟨⟨⟨hkK, ha⟩, _⟩, ⟨_, hnc, hβs, hρ₂⟩⟩
    by_cases hlt : (traj k).Δ < Δ''
    · exact Or.inl ⟨⟨hkK, hlt⟩, ⟨hkK, hnc, hβs, hρ₂⟩⟩
    · exact Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, not_lt.mp hlt⟩⟩, ⟨hkK, hnc, hβs, Or.inl hρ₂⟩⟩
  have hL8 := card_smallDelta_inter_verySucc_le hP htraj (mul_pos hP.γmin_pos hΔm_pos)
    (γmin_mul_deltaMin_le_bounds hP hε.le) K
  have hL8' : ((smallDeltaSet traj Δ'' K ∩ verySuccSet P f traj K).card : ℝ) ≤
      C3Const P * ((smallDeltaSet traj Δm K \ verySuccSet P f traj K).card : ℝ) := by
    have h1 : P.γinc⁻¹ * (P.γmin * Δm) = Δ'' := by ring
    have h2 : P.γmin⁻¹ * (P.γmin * Δm) = Δm := by field_simp [hP.γmin_pos.ne']
    rwa [h1, h2] at hL8
  have hDC_split : ((smallDeltaSet traj Δm K \ verySuccSet P f traj K).card : ℝ) ≤
      ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ) +
        (((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \
          verySuccSet P f traj K).card : ℝ) := by
    refine cast_card_le_add_of_subset_union fun k hk ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_inter, mem_smallDeltaSet_iff, mem_alignedSet_iff,
      mem_unalignedSet_iff] at hk ⊢
    rcases hk with ⟨⟨hkK, hδ⟩, hnv⟩
    by_cases ha : IsWellAligned P.αQ f (traj k).Q (traj k).x
    · exact Or.inl ⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩
    · exact Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩, hnv⟩
  have hL5_'' := card_aligned_inter_largeDelta_inter_succ_le hP hf htraj hΔ''_pos hε hgrad
  have h1C3 : 0 < 1 - 2 * C3Const P := by linarith
  have hC3_pos := C3Const_pos hP
  rw [one_div_mul_eq_div]
  exact (le_div_iff₀ h1C3).mpr (by nlinarith)

private lemma aligned_inter_largeDelta_card_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad) {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (hβ : P.βF ≤ c2Const P) {ε : ℝ} (hε : 0 < ε)
    {K : ℕ} (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K ∩ largeDeltaSet traj (deltaMin P ε) K).card : ℝ) ≤
      (C1Const P + 2) * phiConst P (f x₀) flow (deltaMin P ε) ε +
        C1Const P *
          ((unalignedSet P f traj K ∩ largeDeltaSet traj (deltaMin P ε) K ∩
            succSet P f traj K).card : ℝ) +
        C2Const P (P.γincBar * deltaMin P ε) +
        ((alignedSet P f traj K ∩ smallDeltaSet traj (deltaMin P ε) K).card : ℝ) + 1 := by
  classical
  set Δm := deltaMin P ε
  have hΔm_pos := deltaMin_pos hP hε
  set Δ' := P.γmax⁻¹ * (P.γincBar * Δm)
  have hΔ'_le : Δ' ≤ deltaStar P ε := by
    calc Δ' = P.γmax⁻¹ * (P.γincBar * Δm) := rfl
      _ ≤ P.γmax⁻¹ * (P.γincBar * (P.γmax * P.γincBar⁻¹ * deltaStar P ε)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (deltaMin_le_γmax_mul_inv_γincBar_mul_deltaStar hP hε.le)
              hP.γincBar_pos.le)
            (inv_pos.mpr hP.γmax_pos).le
      _ = deltaStar P ε := by field_simp [hP.γmax_pos.ne', hP.γincBar_pos.ne']
  have hL5_m := card_aligned_inter_largeDelta_inter_succ_le hP hf htraj hΔm_pos hε hgrad
  have hL6_' := card_aligned_inter_smallDelta_inter_linear_sdiff_verySucc_eq_zero hP htraj hβ
    hΔ'_le hgrad
  have hAD_split1 : ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K).card : ℝ) ≤
      phiConst P (f x₀) flow Δm ε + ((largeDeltaSet traj Δ' K \ succSet P f traj K).card : ℝ) +
        (((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card : ℝ) := by
    have h1 := (Finset.card_inter_add_card_sdiff (alignedSet P f traj K ∩ largeDeltaSet traj Δm K)
      (succSet P f traj K)).symm
    have h2 : ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K) \ succSet P f traj K).card ≤
        (largeDeltaSet traj Δ' K \ succSet P f traj K).card +
          ((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro k hk
      simp only [Finset.mem_sdiff, Finset.mem_inter, mem_alignedSet_iff, mem_largeDeltaSet_iff,
        mem_smallDeltaSet_iff, Finset.mem_union] at hk ⊢
      rcases hk with ⟨⟨⟨hkK, ha⟩, _⟩, hns⟩
      by_cases hδ : Δ' ≤ (traj k).Δ
      · exact Or.inl ⟨⟨hkK, hδ⟩, hns⟩
      · exact Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, not_le.mp hδ⟩⟩, hns⟩
    have hreal : ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K).card : ℝ) ≤
        ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) +
          ((largeDeltaSet traj Δ' K \ succSet P f traj K).card : ℝ) +
          (((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card : ℝ) := by
      exact_mod_cast (by omega :
        (alignedSet P f traj K ∩ largeDeltaSet traj Δm K).card ≤
          (alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card +
            (largeDeltaSet traj Δ' K \ succSet P f traj K).card +
            ((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card)
    linarith
  have hdm_ub : P.γincBar * Δm ≤ P.Δ₀ :=
    (mul_le_mul_of_nonneg_left (deltaMin_le_inv_γincBar_mul_Δ₀ P ε)
      hP.γincBar_pos.le).trans_eq (by field_simp [hP.γincBar_pos.ne'])
  have hL7 := card_largeDelta_sdiff_succ_le hP htraj (mul_pos hP.γincBar_pos hΔm_pos) hdm_ub K
  have hL7' : ((largeDeltaSet traj Δ' K \ succSet P f traj K).card : ℝ) ≤
      C1Const P * ((largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) +
        C2Const P (P.γincBar * Δm) := by
    have hinv : P.γincBar⁻¹ * (P.γincBar * Δm) = Δm := by field_simp [hP.γincBar_pos.ne']
    rwa [hinv] at hL7
  have hD_S_split : ((largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) ≤
      ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) +
        ((unalignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩
          succSet P f traj K).card : ℝ) := by
    refine cast_card_le_add_of_subset_union fun k hk ↦ ?_
    simp only [Finset.mem_inter, mem_largeDeltaSet_iff, mem_succSet_iff, mem_alignedSet_iff,
      mem_unalignedSet_iff] at hk ⊢
    rcases hk with ⟨⟨hkK, hδ⟩, hS⟩
    by_cases ha : IsWellAligned P.αQ f (traj k).Q (traj k).x
    · exact Or.inl ⟨⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩, hS⟩
    · exact Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, hδ⟩⟩, hS⟩
  have hsmall'_sdiff :
      (((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card : ℝ) ≤
        ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ) +
          ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) +
          1 := by
    have h1 := card_sdiff_le_split_linear Δ' K (succSet P f traj K)
      (verySuccSet_subset_succSet P f traj K)
    have hL9' := card_aligned_inter_smallDelta_inter_nonLinear_sdiff_verySucc_le hP htraj Δ' K
    have hlin'_split := (Finset.card_inter_add_card_sdiff
      (alignedSet P f traj K ∩ smallDeltaSet traj Δ' K ∩ linearSet P f traj K)
      (verySuccSet P f traj K)).symm
    rw [hL6_', add_zero] at hlin'_split
    have hlin'_vs : (alignedSet P f traj K ∩ smallDeltaSet traj Δ' K ∩ linearSet P f traj K ∩
          verySuccSet P f traj K).card ≤
        (alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card +
          (alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card := by
      refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
      intro k hk
      simp only [Finset.mem_inter, mem_alignedSet_iff, mem_smallDeltaSet_iff,
        mem_largeDeltaSet_iff, mem_verySuccSet_iff, mem_succSet_iff, Finset.mem_union] at hk ⊢
      rcases hk with ⟨⟨⟨⟨hkK, ha⟩, _⟩, _⟩, ⟨_, hnc, hβs, hρ₂⟩⟩
      by_cases hlt : (traj k).Δ < Δm
      · exact Or.inl ⟨⟨hkK, ha⟩, ⟨hkK, hlt⟩⟩
      · exact Or.inr ⟨⟨⟨hkK, ha⟩, ⟨hkK, not_lt.mp hlt⟩⟩, ⟨hkK, hnc, hβs, Or.inl hρ₂⟩⟩
    exact_mod_cast (by omega :
      ((alignedSet P f traj K ∩ smallDeltaSet traj Δ' K) \ succSet P f traj K).card ≤
        (alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card +
          (alignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card + 1)
  have hC1_prod := mul_le_mul_of_nonneg_left hD_S_split (C1Const_nonneg hP)
  have hC1_phi := mul_le_mul_of_nonneg_left hL5_m (C1Const_nonneg hP)
  linarith

private lemma unaligned_sum_card_le {n p : ℕ} (P : RSDFOParams)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (traj : ℕ → RSDFOState n p) (Δ : ℝ) (K : ℕ) :
    ((unalignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K).card : ℝ) +
        (((unalignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ verySuccSet P f traj K).card :
          ℝ) ≤
      ((K + 1 : ℕ) : ℝ) - ((alignedSet P f traj K).card : ℝ) := by
  have hdisj_un : Disjoint (unalignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K)
      ((unalignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ verySuccSet P f traj K) :=
    Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ Finset.disjoint_left.mp
      (disjoint_largeDeltaSet_smallDeltaSet traj Δ K)
      (Finset.mem_inter.mp (Finset.mem_inter.mp hk1).1).2
      (Finset.mem_inter.mp (Finset.mem_sdiff.mp hk2).1).2
  have hcard_un :
      (unalignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K).card +
          ((unalignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ verySuccSet P f traj K).card ≤
        (unalignedSet P f traj K).card := by
    rw [← Finset.card_union_of_disjoint hdisj_un]
    exact Finset.card_le_card (Finset.union_subset
      (Finset.Subset.trans Finset.inter_subset_left Finset.inter_subset_left)
      (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_left))
  have hpart := card_alignedSet_add_unalignedSet P f traj K
  have hreal :
      ((unalignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K).card : ℝ) +
          (((unalignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ verySuccSet P f traj K).card :
            ℝ) ≤
        (((K + 1) - (alignedSet P f traj K).card : ℕ) : ℝ) := by
    exact_mod_cast (by omega :
      (unalignedSet P f traj K ∩ largeDeltaSet traj Δ K ∩ succSet P f traj K).card +
          ((unalignedSet P f traj K ∩ smallDeltaSet traj Δ K) \ verySuccSet P f traj K).card ≤
        (K + 1) - (alignedSet P f traj K).card)
  have hle_K : (alignedSet P f traj K).card ≤ K + 1 := by omega
  rwa [Nat.cast_sub hle_K] at hreal

/-- **Well-aligned iteration bound (``)**: under `β_F ≤ c₂` and
`(γ_min ^ 2)⁻¹ < γ_inc`, if `ε ≤ ‖∇ f(x_k)‖` for all `k ≤ K`, then
`#(A) ≤ ψ(ε) + (C₄ / (1 + C₄)) (K + 1)`. -/
theorem card_alignedSet_le {n p : ℕ} {P : RSDFOParams} (hP : P.IsAdmissible)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)} {flow Lgrad : ℝ}
    (hf : IsSmoothObjective f x₀ P.Δmax flow Lgrad) {traj : ℕ → RSDFOState n p}
    (htraj : IsRSDFOTrajectory P f x₀ traj) (hβ : P.βF ≤ c2Const P)
    (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {ε : ℝ} (hε : 0 < ε) {K : ℕ}
    (hgrad : ∀ k ≤ K, ε ≤ ‖gradient f (traj k).x‖) :
    ((alignedSet P f traj K).card : ℝ) ≤
      psiConst P (f x₀) flow ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
  have hC3 := C3Const_lt_half hP hγ
  have h1C4 : 0 < 1 + C4Const P := by linarith [C4Const_pos hP]
  set Δm := deltaMin P ε
  set Δ'' := P.γinc⁻¹ * P.γmin * Δm
  have hA_split : ((alignedSet P f traj K).card : ℝ) ≤
      ((alignedSet P f traj K ∩ largeDeltaSet traj Δm K).card : ℝ) +
        ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ) := by
    refine cast_card_le_add_of_subset_union fun k hk ↦ ?_
    simp only [Finset.mem_inter, mem_alignedSet_iff, mem_largeDeltaSet_iff,
      mem_smallDeltaSet_iff] at hk ⊢
    by_cases hδ : Δm ≤ (traj k).Δ
    · exact Or.inl ⟨hk, ⟨hk.1, hδ⟩⟩
    · exact Or.inr ⟨hk, ⟨hk.1, not_le.mp hδ⟩⟩
  have hAD := aligned_inter_largeDelta_card_le hP hf htraj hβ hε hgrad
  have hADC := aligned_inter_smallDelta_card_le hP hf htraj hβ hC3 hε hgrad
  have hAC_sum := unaligned_sum_card_le P f traj Δm K
  have hAC_coeff1 := mul_le_mul_of_nonneg_right (C1Const_le_C4Const P)
    (Nat.cast_nonneg (unalignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card)
  have hAC_coeff2 := mul_le_mul_of_nonneg_right (four_mul_C3Const_div_le_C4Const P)
    (Nat.cast_nonneg
      ((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \ verySuccSet P f traj K).card)
  have h2_ADC : 2 * ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ) ≤
      (4 * C3Const P / (1 - 2 * C3Const P)) *
          (((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \
            verySuccSet P f traj K).card : ℝ) +
        4 * phiConst P (f x₀) flow Δ'' ε / (1 - 2 * C3Const P) + 2 / (1 - 2 * C3Const P) := by
    calc 2 * ((alignedSet P f traj K ∩ smallDeltaSet traj Δm K).card : ℝ)
        ≤ 2 * ((1 / (1 - 2 * C3Const P)) * (2 * C3Const P *
            (((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \
              verySuccSet P f traj K).card : ℝ) + 2 * phiConst P (f x₀) flow Δ'' ε + 1)) := by
          linarith [hADC]
      _ = (4 * C3Const P / (1 - 2 * C3Const P)) *
            (((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \
              verySuccSet P f traj K).card : ℝ) +
          4 * phiConst P (f x₀) flow Δ'' ε / (1 - 2 * C3Const P) +
          2 / (1 - 2 * C3Const P) := by ring
  have hpsi_expand : (1 + C4Const P) * psiConst P (f x₀) flow ε =
      (C1Const P + 2) * phiConst P (f x₀) flow Δm ε +
        4 * phiConst P (f x₀) flow Δ'' ε / (1 - 2 * C3Const P) +
        C2Const P (P.γincBar * Δm) + 2 / (1 - 2 * C3Const P) + 1 := by
    rw [psiConst_def, ← mul_assoc, mul_one_div_cancel h1C4.ne', one_mul]
  have hC4_sum : C4Const P *
        ((unalignedSet P f traj K ∩ largeDeltaSet traj Δm K ∩ succSet P f traj K).card : ℝ) +
      C4Const P *
        (((unalignedSet P f traj K ∩ smallDeltaSet traj Δm K) \
          verySuccSet P f traj K).card : ℝ) ≤
      C4Const P * (((K + 1 : ℕ) : ℝ) - ((alignedSet P f traj K).card : ℝ)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by simpa using hAC_sum) (C4Const_nonneg hP)
  have hcombined : (1 + C4Const P) * ((alignedSet P f traj K).card : ℝ) ≤
      (1 + C4Const P) * psiConst P (f x₀) flow ε + C4Const P * ((K + 1 : ℕ) : ℝ) := by
    linarith [hA_split, hAD, h2_ADC, hAC_coeff1, hAC_coeff2, hC4_sum, hpsi_expand]
  calc ((alignedSet P f traj K).card : ℝ) ≤
        ((1 + C4Const P) * psiConst P (f x₀) flow ε + C4Const P * ((K + 1 : ℕ) : ℝ)) /
          (1 + C4Const P) := (le_div_iff₀ h1C4).mpr (by linarith [hcombined])
    _ = psiConst P (f x₀) flow ε + (C4Const P / (1 + C4Const P)) * ((K + 1 : ℕ) : ℝ) := by
        field_simp [h1C4.ne']

end
end IterationCounting

end Papers.arxiv_2102_12016
