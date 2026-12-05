module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabdolla Akishev, "On exact estimates of
   the order of approximation of functions of several variables in the anisotropic
   Lorentz-Zygmund space", arXiv:2106.07188, https://arxiv.org/abs/2106.07188, DOI:
   https://doi.org/10.62918/hjma.v4i1.51. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07188.HyperbolicCrossBase

/-!
# Hyperbolic-Cross Complement Upper Bounds (Lemma 3)

This module formalizes the repaired hyperbolic-cross complement upper bound (`lemma_three_ennreal`
and `lemma_three`) together with the counterexamples (`not_lemma_three_literal_singleton` and
`not_lemma_three_literal_m_three`) to the literal two-condition admissibility hypothesis from
Section 1, Lemma 3 (pp. 6–11) of Gabdolla Akishev, *"On exact estimates of the order of
approximation of functions of several variables in the anisotropic Lorentz-Zygmund space"*,
`arXiv:2106.07188v2`, under standard Lean axioms.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2106_07188

private theorem lemma_three_real_aux :
    ∀ {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} (_hγ' : ∀ j, 0 < γ' j) (_hγ : ∀ j, γ' j ≤ γ j)
      {θ : Fin (m + 1) → ℝ≥0∞} (_hθ : ∀ j, 0 < θ j) {α : ℝ} (_hα : 0 < α)
      (lam : Fin (m + 1) → ℝ)
      (_hadm : IsAdmissibleExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ lam),
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement t γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-t * α * minRatio γ' γ) *
        (t + 1) ^ setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ lam)
  | 0, γ', γ, hγ', hγ, θ, hθ, α, hα, lam, _hadm => by
    have hmin : minRatio γ' γ = γ 0 / γ' 0 := by
      rw [minRatio_def]
      exact (Finset.inf'_le (fun j : Fin 1 ↦ γ j / γ' j) (Finset.mem_univ 0)).antisymm
        (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j; rfl)
    have hA : activeCoords γ' γ = {0} := by
      ext j
      fin_cases j
      simp [hmin]
    have hexp : setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ lam = lam 0 := by
      rw [setExponent_def]
      have hmin0 : (activeCoords γ' γ).min' (activeCoords_nonempty γ' γ) = 0 := by
        rw [Finset.min'_eq_iff]
        exact ⟨by rw [hA]; simp, fun y hy ↦ by rw [hA, Finset.mem_singleton] at hy; rw [hy]⟩
      have hsub : (activeCoords γ' γ).erase ((activeCoords γ' γ).min'
          (activeCoords_nonempty γ' γ)) = ∅ := by
        rw [hmin0, Finset.erase_eq_empty_iff]
        exact Or.inr hA
      rw [hsub, hA, Finset.sum_singleton, Finset.sum_empty, add_zero]
    obtain ⟨C, hC, htail⟩ := tail_eSeqNorm1D_le (hγ' 0) (lt_of_lt_of_le (hγ' 0) (hγ 0)) hα
      (hθ 0) (lam 0)
    refine ⟨C, hC, fun t ht ↦ ?_⟩
    rw [hmin, hexp]
    have hseq :
        (Set.indicator (hypCrossComplement t γ') fun s : Fin 1 → ℕ ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
            ∏ j, ((s j : ℝ) + 1) ^ lam j)) =
        fun s ↦
          if t ≤ (s 0 : ℝ) * γ' 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (-(s 0 : ℝ) * γ 0 * α) * ((s 0 : ℝ) + 1) ^ lam 0)
          else 0 := by
      ext s
      by_cases h : t ≤ (s 0 : ℝ) * γ' 0
      · have hs : s ∈ hypCrossComplement t γ' := by
          simpa [mem_hypCrossComplement, Fin.sum_univ_one] using h
        rw [Set.indicator_of_mem hs, ite_eq_left h]
        rw [Fin.sum_univ_one, Fin.prod_univ_one]
        congr 2
        ring_nf
      · have hs : s ∉ hypCrossComplement t γ' := by
          simpa [mem_hypCrossComplement, Fin.sum_univ_one] using h
        rw [Set.indicator_of_notMem hs, ite_eq_right h]
    rw [hseq, eMixedSeqNorm_succ]
    have h1d :
        (fun sLast : ℕ ↦ eMixedSeqNorm (Fin.init θ) (fun sInit : Fin 0 → ℕ ↦
          if t ≤ ((Fin.snoc sInit sLast : Fin 1 → ℕ) 0 : ℝ) * γ' 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (-((Fin.snoc sInit sLast : Fin 1 → ℕ) 0 : ℝ) * γ 0 * α) *
              (((Fin.snoc sInit sLast : Fin 1 → ℕ) 0 : ℝ) + 1) ^ lam 0)
          else 0)) =
        fun sLast : ℕ ↦
          if t ≤ (sLast : ℝ) * γ' 0 then
            ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ 0 * α) * ((sLast : ℝ) + 1) ^ lam 0)
          else 0 := by
      ext sLast
      rw [eMixedSeqNorm_fin_zero]
      have h0 : (Fin.snoc Fin.elim0 sLast : Fin 1 → ℕ) 0 = sLast := by
        rw [show (0 : Fin 1) = Fin.last 0 from rfl]
        exact @Fin.snoc_last 0 (fun _ ↦ ℕ) sLast Fin.elim0
      simp [h0]
    have hθlast : θ (Fin.last 0) = θ 0 := rfl
    rw [h1d, hθlast]
    refine (htail t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    exact le_of_eq (by ring_nf)
  | m + 1, γ', γ, hγ', hγ, θ, hθ, α, hα, lam, hadm => by
    let last : Fin (m + 2) := Fin.last (m + 1)
    let γ'₀ : Fin (m + 1) → ℝ := Fin.init γ'
    let γ₀ : Fin (m + 1) → ℝ := Fin.init γ
    let θ₀ : Fin (m + 1) → ℝ≥0∞ := Fin.init θ
    let lam₀ : Fin (m + 1) → ℝ := Fin.init lam
    have hγ'₀ : ∀ j, 0 < γ'₀ j := fun j ↦ hγ' j.castSucc
    have hγ₀ : ∀ j, γ'₀ j ≤ γ₀ j := fun j ↦ hγ j.castSucc
    have hθ₀ : ∀ j, 0 < θ₀ j := fun j ↦ hθ j.castSucc
    let δ₀ : ℝ := minRatio γ'₀ γ₀
    let A₀ := activeCoords γ'₀ γ₀
    have hA₀ : A₀.Nonempty := activeCoords_nonempty γ'₀ γ₀
    let δ : ℝ := minRatio γ' γ
    let A := activeCoords γ' γ
    have hA : A.Nonempty := activeCoords_nonempty γ' γ
    let rLast : ℝ := γ last / γ' last
    have hδ_eq : δ = min δ₀ rLast := by
      refine le_antisymm (le_min ?_ ?_) ?_
      · rw [show δ₀ = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ γ₀ j / γ'₀ j) from rfl,
          Finset.le_inf'_iff]
        intro j _
        exact minRatio_le γ' γ j.castSucc
      · exact minRatio_le γ' γ last
      · rw [show δ = Finset.univ.inf' Finset.univ_nonempty (fun j ↦ γ j / γ' j) from rfl,
          Finset.le_inf'_iff]
        intro j _
        cases j using Fin.lastCases with
        | last => exact min_le_right _ _
        | cast j => exact (min_le_left _ _).trans (minRatio_le γ'₀ γ₀ j)
    have hδ_pos : 0 < δ := by
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ γ j / γ' j)
      rw [show δ = minRatio γ' γ from rfl, minRatio_def, hj]
      exact div_pos (lt_of_lt_of_le (hγ' j) (hγ j)) (hγ' j)
    have hrLast_pos : 0 < rLast := div_pos (lt_of_lt_of_le (hγ' last) (hγ last)) (hγ' last)
    let lam₀' : Fin (m + 1) → ℝ := fun j ↦ max (lam₀ j) 1
    have hadm₀' : IsAdmissibleExponent A₀ hA₀ θ₀ lam₀' := by
      rw [isAdmissibleExponent_iff]
      intro k hk
      have hkA : k ∈ A₀ := Finset.mem_of_mem_erase hk
      have hlam_ge1 : ∀ j, 0 < lam₀' j := fun j ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hmin_mem : A₀.min' hA₀ ∈ A₀.filter (· < k) :=
        Finset.mem_filter.mpr ⟨Finset.min'_mem A₀ hA₀,
          lt_of_le_of_ne (Finset.min'_le A₀ k hkA) (Finset.ne_of_mem_erase hk).symm⟩
      have hpos_sum : 0 < ∑ j ∈ A₀.filter (· < k), lam₀' j :=
        Finset.sum_pos (fun j _ ↦ hlam_ge1 j) ⟨A₀.min' hA₀, hmin_mem⟩
      have hnn_sum : 0 ≤ ∑ j ∈ (A₀.filter (· < k)).erase (A₀.min' hA₀), (θ₀ j)⁻¹.toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hnn_k : 0 ≤ (θ₀ k)⁻¹.toReal := ENNReal.toReal_nonneg
      have hk_pos : 0 < lam₀' k := hlam_ge1 k
      split_ifs
      · exact ⟨by linarith, hk_pos.le⟩
      · exact ⟨by linarith, by linarith⟩
    obtain ⟨C_full₀, hC_full₀, hbd_full₀⟩ := lemma_three_real_aux hγ'₀ hγ₀ hθ₀ hα lam₀' hadm₀'
    have hfull : eMixedSeqNorm θ₀ (fun sInit ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
            ∏ j, ((sInit j : ℝ) + 1) ^ lam₀ j)) ≤
        ENNReal.ofReal C_full₀ := by
      have hdom : ∀ sInit : Fin (m + 1) → ℕ,
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
            ∏ j, ((sInit j : ℝ) + 1) ^ lam₀ j) ≤
          Set.indicator (hypCrossComplement (0 : ℝ) γ'₀) (fun sInit ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
              ∏ j, ((sInit j : ℝ) + 1) ^ lam₀' j)) sInit := by
        intro sInit
        have hmem : sInit ∈ hypCrossComplement (0 : ℝ) γ'₀ := by
          rw [mem_hypCrossComplement]
          exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hγ'₀ j).le
        rw [Set.indicator_of_mem hmem]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
        exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [(Nat.cast_nonneg (sInit j) : (0 : ℝ) ≤ sInit j)]) (le_max_left _ _)
      refine (eMixedSeqNorm_mono hdom).trans ?_
      have h0 := hbd_full₀ 0 le_rfl
      simpa using h0
    obtain ⟨K_split, hK_split, hsplit_unif⟩ := eSeqNorm1D_split_uniform (hθ last)
    obtain ⟨C_tail, hC_tail, htail_last⟩ := tail_eSeqNorm1D_le (hγ' last)
      (lt_of_lt_of_le (hγ' last) (hγ last)) hα (hθ last) (lam last)
    have hsplit_main : ∀ {C_head : ℝ} (_hC_head : 0 < C_head)
        (h_head : ∀ t : ℝ, 0 ≤ t →
          eSeqNorm1D (θ last) (fun sLast ↦
            if sLast < ⌈t / γ' last⌉₊ then
              ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                ((sLast : ℝ) + 1) ^ lam last) *
              eMixedSeqNorm θ₀ (fun sInit ↦
                Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
                  (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                    ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit)
            else 0) ≤
          ENNReal.ofReal (C_head * (2 : ℝ) ^ (-t * α * δ) *
            (t + 1) ^ setExponent A hA θ lam)),
        ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
          eMixedSeqNorm θ (Set.indicator (hypCrossComplement t γ') fun s ↦
            ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
              ∏ j, ((s j : ℝ) + 1) ^ lam j)) ≤
          ENNReal.ofReal (C * (2 : ℝ) ^ (-t * α * δ) *
            (t + 1) ^ setExponent A hA θ lam) := by
      intro C_head hC_head h_head
      have htail_cmp : ∃ M_tail > 0, ∀ t : ℝ, 0 ≤ t →
          C_tail * C_full₀ * (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last ≤
            M_tail * (2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ setExponent A hA θ lam := by
        rcases eq_or_lt_of_le (hδ_eq ▸ min_le_right δ₀ rLast : δ ≤ rLast) with hreq | hrlt
        · have hlam_le_E : lam last ≤ setExponent A hA θ lam := by
            have hlastA : last ∈ A := by
              rw [mem_activeCoords]
              exact hreq.symm
            by_cases hA_eq : A = {last}
            · rw [setExponent_def]
              have hmin_last : A.min' hA = last := by
                rw [Finset.min'_eq_iff]
                exact ⟨by rw [hA_eq]; simp,
                  fun y hy ↦ by rw [hA_eq, Finset.mem_singleton] at hy; rw [hy]⟩
              have hsub : A.erase (A.min' hA) = ∅ := by
                rw [hmin_last, Finset.erase_eq_empty_iff]
                exact Or.inr hA_eq
              have h1 : ∑ j ∈ A, lam j = lam last := by rw [hA_eq, Finset.sum_singleton]
              have h2 : ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal = 0 := by
                rw [hsub, Finset.sum_empty]
              linarith
            · have hmin_lt : A.min' hA < last := by
                have hle : A.min' hA ≤ last := Finset.min'_le A last hlastA
                refine lt_of_le_of_ne hle ?_
                intro heq
                apply hA_eq
                ext x
                simp only [Finset.mem_singleton]
                refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ hlastA⟩
                exact le_antisymm (Fin.le_last x) (heq ▸ Finset.min'_le A x hx)
              have hadm_last := (isAdmissibleExponent_iff _ _ _ _).mp hadm last
                (Finset.mem_erase.mpr ⟨hmin_lt.ne', hlastA⟩)
              have hpref_eq :
                  (∑ j ∈ A.filter (· < last), lam j +
                    ∑ j ∈ (A.filter (· < last)).erase (A.min' hA), (θ j)⁻¹.toReal) =
                  setExponent A hA θ lam - (lam last + (θ last)⁻¹.toReal) := by
                have hsplitA : A = insert last (A.filter (· < last)) := by
                  ext j
                  simp only [Finset.mem_insert, Finset.mem_filter]
                  constructor
                  · intro hj
                    rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hj, hlt⟩
                  · rintro (rfl | ⟨hj, _⟩)
                    · exact hlastA
                    · exact hj
                have hnotmem : last ∉ A.filter (· < last) := by simp [Finset.mem_filter]
                have hsplit_erase : A.erase (A.min' hA) =
                    insert last ((A.filter (· < last)).erase (A.min' hA)) := by
                  ext j
                  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_filter]
                  constructor
                  · rintro ⟨hne, hj⟩
                    rcases eq_or_lt_of_le (Fin.le_last j) with rfl | hlt
                    · exact Or.inl rfl
                    · exact Or.inr ⟨hne, hj, hlt⟩
                  · rintro (rfl | ⟨hne, hj, _⟩)
                    · exact ⟨hmin_lt.ne', hlastA⟩
                    · exact ⟨hne, hj⟩
                have hnotmem_er : last ∉ (A.filter (· < last)).erase (A.min' hA) := by
                  simp [Finset.mem_erase, Finset.mem_filter]
                have hS1 : ∑ j ∈ A, lam j = lam last + ∑ j ∈ A.filter (· < last), lam j := by
                  conv_lhs => rw [hsplitA, Finset.sum_insert hnotmem]
                have hS2 : ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal =
                    (θ last)⁻¹.toReal +
                      ∑ j ∈ (A.filter (· < last)).erase (A.min' hA), (θ j)⁻¹.toReal := by
                  conv_lhs => rw [hsplit_erase, Finset.sum_insert hnotmem_er]
                rw [setExponent_def, hS1, hS2]
                ring
              by_cases htop : θ last = ∞
              · simp only [htop, ↓reduceIte] at hadm_last
                have hθ_nn : 0 ≤ (θ last)⁻¹.toReal := ENNReal.toReal_nonneg
                linarith [hadm_last.1, hpref_eq, hθ_nn]
              · simp only [htop, ↓reduceIte] at hadm_last
                linarith [hadm_last.1, hpref_eq]
          refine ⟨C_tail * C_full₀, mul_pos hC_tail hC_full₀, fun t ht ↦ ?_⟩
          have hpow_le : (t + 1) ^ lam last ≤ (t + 1) ^ setExponent A hA θ lam :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hlam_le_E
          calc C_tail * C_full₀ * (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last
              = C_tail * C_full₀ * (2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ lam last := by
                rw [hreq]; ring_nf
            _ ≤ C_tail * C_full₀ * (2 : ℝ) ^ (-t * α * δ) *
                  (t + 1) ^ setExponent A hA θ lam := by gcongr
        · have hd_pos : 0 < (rLast - δ) * α := mul_pos (sub_pos.mpr hrlt) hα
          obtain ⟨M_d, hM_d, hdecay⟩ := two_rpow_neg_mul_rpow_le hd_pos
            (lam last - setExponent A hA θ lam)
          refine ⟨C_tail * C_full₀ * M_d, by positivity, fun t ht ↦ ?_⟩
          have h1 : (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last =
              ((2 : ℝ) ^ (-((rLast - δ) * α) * t) * (t + 1) ^ (lam last - setExponent A hA θ lam)) *
                ((2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ setExponent A hA θ lam) := by
            have hpow_2 : (2 : ℝ) ^ (-((rLast - δ) * α) * t) * (2 : ℝ) ^ (-t * α * δ) =
                (2 : ℝ) ^ (-t * rLast * α) := by
              rw [← Real.rpow_add two_pos]
              congr 1; ring
            have hpow_t : (t + 1) ^ (lam last - setExponent A hA θ lam) *
                  (t + 1) ^ setExponent A hA θ lam = (t + 1) ^ lam last := by
              rw [← Real.rpow_add (by linarith)]
              congr 1; ring
            calc (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last
                = ((2 : ℝ) ^ (-((rLast - δ) * α) * t) * (2 : ℝ) ^ (-t * α * δ)) *
                    ((t + 1) ^ (lam last - setExponent A hA θ lam) *
                      (t + 1) ^ setExponent A hA θ lam) := by rw [hpow_2, hpow_t]
              _ = _ := by ring
          calc C_tail * C_full₀ * (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last
              = (C_tail * C_full₀) * ((2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last) := by ring
            _ = C_tail * C_full₀ *
                  ((2 : ℝ) ^ (-((rLast - δ) * α) * t) *
                    (t + 1) ^ (lam last - setExponent A hA θ lam)) *
                  ((2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ setExponent A hA θ lam) := by
                  rw [h1]; ring
            _ ≤ C_tail * C_full₀ * M_d *
                  ((2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ setExponent A hA θ lam) := by
                  gcongr
                  exact hdecay t ht
            _ = _ := by ring
      obtain ⟨M_tail, hM_tail, htail_bd⟩ := htail_cmp
      refine ⟨K_split * (C_head + M_tail), by positivity, fun t ht ↦ ?_⟩
      rw [eMixedSeqNorm_succ]
      let N := ⌈t / γ' last⌉₊
      let u : ℕ → ℝ≥0∞ := fun sLast ↦
        if sLast < N then
          ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
            ((sLast : ℝ) + 1) ^ lam last) *
          eMixedSeqNorm θ₀ (fun sInit ↦
            Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
              (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit)
        else 0
      let v : ℕ → ℝ≥0∞ := fun sLast ↦
        if t ≤ (sLast : ℝ) * γ' last then
          ENNReal.ofReal C_full₀ *
            ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ last * α) *
              ((sLast : ℝ) + 1) ^ lam last)
        else 0
      have hpoint : ∀ sLast : ℕ,
          eMixedSeqNorm (Fin.init θ) (fun sInit ↦
            Set.indicator (hypCrossComplement t γ') (fun s ↦
              ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
                ∏ j, ((s j : ℝ) + 1) ^ lam j)) (Fin.snoc sInit sLast)) ≤
          if sLast < N then u sLast else v sLast := fun sLast ↦ by
        by_cases hlt : sLast < N
        · rw [ite_eq_left hlt]
          dsimp [u]
          rw [ite_eq_left hlt, ← eMixedSeqNorm_const_mul]
          refine eMixedSeqNorm_mono fun sInit ↦ ?_
          let s : Fin (m + 2) → ℕ := Fin.snoc sInit sLast
          change Set.indicator (hypCrossComplement t γ') _ s ≤ _
          by_cases hmem : s ∈ hypCrossComplement t γ'
          · have hmem0 : sInit ∈ hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀ := by
              rw [mem_hypCrossComplement] at hmem ⊢
              rw [Fin.sum_univ_castSucc] at hmem
              have hsum0 : ∑ j : Fin (m + 1), (s j.castSucc : ℝ) * γ' j.castSucc =
                  ∑ j : Fin (m + 1), (sInit j : ℝ) * γ'₀ j :=
                Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
              have hlast_eq : (s last : ℝ) * γ' last = (sLast : ℝ) * γ' last := by simp [s, last]
              linarith
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem0,
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
            rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
            have hsum0 : ∑ j : Fin (m + 1), (s j.castSucc : ℝ) * γ j.castSucc =
                ∑ j : Fin (m + 1), (sInit j : ℝ) * γ₀ j :=
              Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
            have hprod0 : ∏ j : Fin (m + 1), ((s j.castSucc : ℝ) + 1) ^ lam j.castSucc =
                ∏ j : Fin (m + 1), ((sInit j : ℝ) + 1) ^ lam₀ j :=
              Finset.prod_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
            have hlast_s : (s last : ℝ) = (sLast : ℝ) := by simp [s, last]
            rw [hsum0, hprod0, hlast_s, mul_add, Real.rpow_add two_pos]
            ring
          · rw [Set.indicator_of_notMem hmem]
            exact zero_le
        · rw [ite_eq_right hlt]
          dsimp [v]
          have hge : t ≤ (sLast : ℝ) * γ' last := by
            have hleN : N ≤ sLast := Nat.le_of_not_lt hlt
            calc t = (t / γ' last) * γ' last := by field_simp [(hγ' last).ne']
              _ ≤ (N : ℝ) * γ' last := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (hγ' last).le
              _ ≤ (sLast : ℝ) * γ' last := mul_le_mul_of_nonneg_right
                    (Nat.cast_le.mpr hleN) (hγ' last).le
          rw [ite_eq_left hge, mul_comm (ENNReal.ofReal C_full₀)]
          calc eMixedSeqNorm (Fin.init θ) _
              ≤ eMixedSeqNorm θ₀ (fun sInit ↦
                  ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ last * α) *
                    ((sLast : ℝ) + 1) ^ lam last) *
                  ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
                    ∏ j, ((sInit j : ℝ) + 1) ^ lam₀ j)) := by
                refine eMixedSeqNorm_mono fun sInit ↦ ?_
                let s : Fin (m + 2) → ℕ := Fin.snoc sInit sLast
                change Set.indicator (hypCrossComplement t γ') _ s ≤ _
                by_cases hmem : s ∈ hypCrossComplement t γ'
                · rw [Set.indicator_of_mem hmem, ← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
                  rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
                  have hsum0 : ∑ j : Fin (m + 1), (s j.castSucc : ℝ) * γ j.castSucc =
                      ∑ j : Fin (m + 1), (sInit j : ℝ) * γ₀ j :=
                    Finset.sum_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
                  have hprod0 : ∏ j : Fin (m + 1), ((s j.castSucc : ℝ) + 1) ^ lam j.castSucc =
                      ∏ j : Fin (m + 1), ((sInit j : ℝ) + 1) ^ lam₀ j :=
                    Finset.prod_congr rfl fun j _ ↦ by dsimp [s]; rw [Fin.snoc_castSucc]; rfl
                  have hlast_s : (s last : ℝ) = (sLast : ℝ) := by simp [s, last]
                  rw [hsum0, hprod0, hlast_s, mul_add, Real.rpow_add two_pos]
                  dsimp [last]
                  ring_nf
                · rw [Set.indicator_of_notMem hmem]
                  exact zero_le
            _ = ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ last * α) *
                    ((sLast : ℝ) + 1) ^ lam last) *
                  eMixedSeqNorm θ₀ (fun sInit ↦
                    ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit j : ℝ) * γ₀ j) *
                      ∏ j, ((sInit j : ℝ) + 1) ^ lam₀ j)) :=
                eMixedSeqNorm_const_mul _ _ _
            _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ last * α) *
                  ((sLast : ℝ) + 1) ^ lam last) * ENNReal.ofReal C_full₀ := by gcongr
      have hu0 : ∀ s, N ≤ s → u s = 0 := fun s hs ↦ by simp [u, not_lt.mpr hs]
      have hv0 : ∀ s, s < N → v s = 0 := fun s hs ↦ by
        have hlt_real : (s : ℝ) * γ' last < t := by
          rwa [Nat.lt_ceil, lt_div_iff₀ (hγ' last)] at hs
        simp [v, not_le.mpr hlt_real]
      have hθlast_eq : θ (Fin.last (m + 1)) = θ last := rfl
      rw [hθlast_eq]
      have hv_bd : eSeqNorm1D (θ last) v ≤
          ENNReal.ofReal (M_tail * (2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ setExponent A hA θ lam) := by
        have hv_eq : v = fun sLast : ℕ ↦ ENNReal.ofReal C_full₀ *
            (if t ≤ (sLast : ℝ) * γ' last then
              ENNReal.ofReal ((2 : ℝ) ^ (-(sLast : ℝ) * γ last * α) *
                ((sLast : ℝ) + 1) ^ lam last)
            else 0) := by
          ext sLast
          dsimp [v]
          split_ifs <;> simp
        rw [hv_eq, eSeqNorm1D_const_mul]
        calc ENNReal.ofReal C_full₀ * eSeqNorm1D (θ last) _
            ≤ ENNReal.ofReal C_full₀ *
                ENNReal.ofReal (C_tail * (2 : ℝ) ^ (-t * rLast * α) * (t + 1) ^ lam last) := by
                gcongr
                exact htail_last t ht
          _ = ENNReal.ofReal (C_tail * C_full₀ * (2 : ℝ) ^ (-t * rLast * α) *
                (t + 1) ^ lam last) := by
                rw [← ENNReal.ofReal_mul hC_full₀.le]
                congr 1; ring
          _ ≤ ENNReal.ofReal (M_tail * (2 : ℝ) ^ (-t * α * δ) *
                (t + 1) ^ setExponent A hA θ lam) := ENNReal.ofReal_le_ofReal (htail_bd t ht)
      calc eSeqNorm1D (θ last) (fun sLast ↦ eMixedSeqNorm (Fin.init θ) _)
          ≤ eSeqNorm1D (θ last) (fun sLast ↦ if sLast < N then u sLast else v sLast) :=
            eSeqNorm1D_mono hpoint
        _ ≤ ENNReal.ofReal K_split * (eSeqNorm1D (θ last) u + eSeqNorm1D (θ last) v) :=
            hsplit_unif u v N hu0 hv0
        _ ≤ ENNReal.ofReal K_split *
              (ENNReal.ofReal (C_head * (2 : ℝ) ^ (-t * α * δ) *
                  (t + 1) ^ setExponent A hA θ lam) +
                ENNReal.ofReal (M_tail * (2 : ℝ) ^ (-t * α * δ) *
                  (t + 1) ^ setExponent A hA θ lam)) := by
              gcongr
              exact h_head t ht
        _ = ENNReal.ofReal (K_split * (C_head + M_tail) * (2 : ℝ) ^ (-t * α * δ) *
              (t + 1) ^ setExponent A hA θ lam) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_mul hK_split.le]
              congr 1; ring
    rcases lt_or_ge rLast δ₀ with hlt | hle
    · have hδ_rLast : δ = rLast := hδ_eq ▸ min_eq_right hlt.le
      have hA_last : A = {last} := by
        ext j
        simp only [A, mem_activeCoords, Finset.mem_singleton]
        constructor
        · intro hj
          cases j using Fin.lastCases with
          | last => rfl
          | cast i =>
            have hle_i : δ₀ ≤ γ₀ i / γ'₀ i := minRatio_le γ'₀ γ₀ i
            have hEq : γ i.castSucc / γ' i.castSucc = γ₀ i / γ'₀ i := rfl
            rw [hEq, show minRatio γ' γ = rLast from hδ_rLast] at hj
            linarith
        · rintro rfl; exact hδ_rLast.symm
      have hmin_last : A.min' hA = last := by
        rw [Finset.min'_eq_iff]
        exact ⟨by rw [hA_last]; simp,
          fun y hy ↦ by rw [hA_last, Finset.mem_singleton] at hy; rw [hy]⟩
      have hsub_last : A.erase (A.min' hA) = ∅ := by
        rw [hmin_last, Finset.erase_eq_empty_iff]
        exact Or.inr hA_last
      have hE_last : setExponent A hA θ lam = lam last := by
        rw [setExponent_def]
        have h1 : ∑ j ∈ A, lam j = lam last := by rw [hA_last, Finset.sum_singleton]
        have h2 : ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal = 0 := by
          rw [hsub_last, Finset.sum_empty]
        linarith
      let E₀' : ℝ := setExponent A₀ hA₀ θ₀ lam₀'
      have hβ_pos : 0 < (δ₀ - rLast) * α := mul_pos (sub_pos.mpr hlt) hα
      obtain ⟨C_g, hC_g, hgrow_bd⟩ := eSeqNorm1D_head_growth_le (hγ' last) hβ_pos (hθ last) E₀'
        (lam last)
      refine hsplit_main (C_head := C_g * C_full₀) (mul_pos hC_g hC_full₀) fun t ht ↦ ?_
      rw [hE_last]
      have hbd := hgrow_bd t (C_full₀ * (2 : ℝ) ^ (-t * α * δ₀)) ht (by positivity)
        (fun sLast ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
            ((sLast : ℝ) + 1) ^ lam last) *
          eMixedSeqNorm θ₀ (fun sInit ↦
            Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
              (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit))
        (fun sLast hs ↦ ?_)
      · refine hbd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
        have h2eq : (2 : ℝ) ^ (-t * α * δ₀) * (2 : ℝ) ^ (t * ((δ₀ - rLast) * α)) =
            (2 : ℝ) ^ (-t * α * δ) := by
          rw [← Real.rpow_add two_pos, hδ_rLast]; congr 1; ring
        calc C_g * (C_full₀ * (2 : ℝ) ^ (-t * α * δ₀)) * (2 : ℝ) ^ (t * ((δ₀ - rLast) * α)) *
              (t + 1) ^ lam last
            = C_g * C_full₀ * ((2 : ℝ) ^ (-t * α * δ₀) * (2 : ℝ) ^ (t * ((δ₀ - rLast) * α))) *
                (t + 1) ^ lam last := by ring
          _ = C_g * C_full₀ * (2 : ℝ) ^ (-t * α * δ) * (t + 1) ^ lam last := by rw [h2eq]
      · have ht'_nn : 0 ≤ t - (sLast : ℝ) * γ' last := by
          rw [Nat.lt_ceil, lt_div_iff₀ (hγ' last)] at hs
          linarith
        have hdom : ∀ sInit : Fin (m + 1) → ℕ,
            Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
              (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit ≤
            Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
              (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀' j)) sInit := fun sInit ↦ by
          by_cases hm : sInit ∈ hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀
          · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
            refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j _ ↦ ?_
            exact Real.rpow_le_rpow_of_exponent_le
              (by linarith [(Nat.cast_nonneg (sInit j) : (0 : ℝ) ≤ sInit j)]) (le_max_left _ _)
          · simp [hm]
        have hin := (eMixedSeqNorm_mono hdom).trans (hbd_full₀ (t - (sLast : ℝ) * γ' last) ht'_nn)
        calc ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                ((sLast : ℝ) + 1) ^ lam last) * eMixedSeqNorm θ₀ _
            ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                  ((sLast : ℝ) + 1) ^ lam last) *
                ENNReal.ofReal (C_full₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                  (t - (sLast : ℝ) * γ' last + 1) ^ E₀') := by gcongr
          _ = ENNReal.ofReal (C_full₀ * (2 : ℝ) ^ (-t * α * δ₀) *
                ((2 : ℝ) ^ ((sLast : ℝ) * γ' last * ((δ₀ - rLast) * α)) *
                  ((sLast : ℝ) + 1) ^ lam last * (t - (sLast : ℝ) * γ' last + 1) ^ E₀')) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                have h2eq : (2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                      (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) =
                    (2 : ℝ) ^ (-t * α * δ₀) *
                      (2 : ℝ) ^ ((sLast : ℝ) * γ' last * ((δ₀ - rLast) * α)) := by
                  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
                  congr 1
                  have hr : γ last = γ' last * rLast := by
                    dsimp [rLast]; field_simp [(hγ' last).ne']
                  rw [hr]; ring
                calc ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) * ((sLast : ℝ) + 1) ^ lam last) *
                      (C_full₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                        (t - (sLast : ℝ) * γ' last + 1) ^ E₀')
                    = C_full₀ * ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                          (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀)) *
                        ((sLast : ℝ) + 1) ^ lam last * (t - (sLast : ℝ) * γ' last + 1) ^ E₀' := by
                        ring
                  _ = _ := by rw [h2eq]; ring
    · have hδ_δ₀ : δ = δ₀ := hδ_eq ▸ min_eq_left hle
      have hA_cast : ∀ j : Fin (m + 1), j.castSucc ∈ A ↔ j ∈ A₀ := fun j ↦ by
        rw [mem_activeCoords, mem_activeCoords,
          show minRatio γ' γ = δ from rfl, show minRatio γ'₀ γ₀ = δ₀ from rfl, hδ_δ₀]
        rfl
      have hmin_eq : A.min' hA = (A₀.min' hA₀).castSucc := by
        apply le_antisymm
        · exact Finset.min'_le A _ ((hA_cast _).mpr (Finset.min'_mem A₀ hA₀))
        · have hm := Finset.min'_mem A hA
          cases hmj : A.min' hA using Fin.lastCases with
          | last =>
            exfalso
            have h1 := Finset.min'_le A (A₀.min' hA₀).castSucc
              ((hA_cast _).mpr (Finset.min'_mem A₀ hA₀))
            rw [hmj] at h1
            exact absurd h1 (not_le_of_gt (Fin.castSucc_lt_last _))
          | cast i =>
            rw [Fin.castSucc_le_castSucc_iff]
            exact Finset.min'_le A₀ i ((hA_cast i).mp (hmj ▸ hm))
      have hadm₀ : IsAdmissibleExponent A₀ hA₀ θ₀ lam₀ := by
        rw [isAdmissibleExponent_iff]
        intro k hk
        have hkA₀ : k ∈ A₀ := Finset.mem_of_mem_erase hk
        have hkne : k ≠ A₀.min' hA₀ := Finset.ne_of_mem_erase hk
        have hkc_mem : k.castSucc ∈ A.erase (A.min' hA) := by
          rw [Finset.mem_erase, hmin_eq]
          exact ⟨fun heq ↦ hkne (Fin.castSucc_injective _ heq), (hA_cast k).mpr hkA₀⟩
        have hk_spec := (isAdmissibleExponent_iff _ _ _ _).mp hadm k.castSucc hkc_mem
        have hfilt_eq : A.filter (· < k.castSucc) = (A₀.filter (· < k)).image Fin.castSucc := by
          ext j
          cases j using Fin.lastCases with
          | last =>
            simp only [Finset.mem_filter, Finset.mem_image, Fin.castSucc_ne_last, and_false,
              exists_false, iff_false, not_and]
            intro _
            exact not_lt_of_ge (Fin.le_last _)
          | cast i =>
            simp only [Finset.mem_filter, Finset.mem_image, hA_cast]
            constructor
            · rintro ⟨hi, hlt⟩
              exact ⟨i, ⟨hi, Fin.castSucc_lt_castSucc_iff.mp hlt⟩, rfl⟩
            · rintro ⟨i', ⟨hi', hlt'⟩, heq⟩
              obtain rfl := Fin.castSucc_injective _ heq
              exact ⟨hi', Fin.castSucc_lt_castSucc_iff.mpr hlt'⟩
        have hfilt_er_eq : (A.filter (· < k.castSucc)).erase (A.min' hA) =
            ((A₀.filter (· < k)).erase (A₀.min' hA₀)).image Fin.castSucc := by
          ext j
          cases j using Fin.lastCases with
          | last =>
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_image, Fin.castSucc_ne_last,
              and_false, exists_false, iff_false, not_and]
            intro _ _ hlt
            exact absurd hlt (not_lt_of_ge (Fin.le_last _))
          | cast i =>
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_image, hmin_eq,
              Fin.castSucc_inj, (Fin.castSucc_injective (m + 1)).ne_iff,
              Fin.castSucc_lt_castSucc_iff, hA_cast]
            constructor
            · rintro ⟨hne, hi, hlt⟩
              exact ⟨i, ⟨hne, hi, hlt⟩, rfl⟩
            · rintro ⟨i', ⟨hne, hi', hlt'⟩, rfl⟩
              exact ⟨hne, hi', hlt'⟩
        rw [hfilt_er_eq, hfilt_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h),
          Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)] at hk_spec
        exact hk_spec
      obtain ⟨C₀, hC₀, hbd₀⟩ := lemma_three_real_aux hγ'₀ hγ₀ hθ₀ hα lam₀ hadm₀
      let E₀ : ℝ := setExponent A₀ hA₀ θ₀ lam₀
      rcases eq_or_lt_of_le hle with hreq | hrgt
      · have hlastA : last ∈ A := by
          rw [mem_activeCoords, show minRatio γ' γ = δ from rfl, hδ_δ₀]
          exact hreq.symm
        have hmin_lt : A.min' hA < last := by rw [hmin_eq]; exact Fin.castSucc_lt_last _
        have hadm_last := (isAdmissibleExponent_iff _ _ _ _).mp hadm last
          (Finset.mem_erase.mpr ⟨hmin_lt.ne', hlastA⟩)
        have hA_eq : A = insert last (A₀.image Fin.castSucc) := by
          ext j
          cases j using Fin.lastCases with
          | last => simp [last, hlastA]
          | cast i => simp [last, hA_cast, Fin.castSucc_ne_last]
        have hnotmem_img : last ∉ A₀.image Fin.castSucc := by
          simp [last, Fin.castSucc_ne_last]
        have hA_er_eq : A.erase (A.min' hA) =
            insert last ((A₀.erase (A₀.min' hA₀)).image Fin.castSucc) := by
          ext j
          cases j using Fin.lastCases with
          | last => simp [last, hmin_lt.ne', hlastA]
          | cast i =>
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_image,
              hmin_eq, Fin.castSucc_inj, (Fin.castSucc_injective (m + 1)).ne_iff, hA_cast]
            constructor
            · rintro ⟨hne, hi⟩
              exact Or.inr ⟨i, ⟨hne, hi⟩, rfl⟩
            · rintro (heq | ⟨i', ⟨hne, hi'⟩, rfl⟩)
              · exact absurd heq (Fin.castSucc_ne_last i)
              · exact ⟨hne, hi'⟩
        have hnotmem_er_img : last ∉ (A₀.erase (A₀.min' hA₀)).image Fin.castSucc := by
          simp [last, Fin.castSucc_ne_last]
        have hE_eq : setExponent A hA θ lam = E₀ + lam last + (θ last)⁻¹.toReal := by
          have hS1 : ∑ j ∈ A, lam j = lam last + ∑ j ∈ A₀, lam₀ j := by
            rw [hA_eq, Finset.sum_insert hnotmem_img,
              Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
            rfl
          have hS2 : ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal =
              (θ last)⁻¹.toReal + ∑ j ∈ A₀.erase (A₀.min' hA₀), (θ₀ j)⁻¹.toReal := by
            rw [hA_er_eq, Finset.sum_insert hnotmem_er_img,
              Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
            rfl
          rw [setExponent_def, hS1, hS2]
          dsimp [E₀]
          rw [setExponent_def]
          ring
        have hcond_last : if θ last = ∞ then 0 ≤ E₀ ∧ 0 ≤ lam last
            else 0 < E₀ + (θ last)⁻¹.toReal ∧ 0 < lam last + (θ last)⁻¹.toReal := by
          have hfilt_eq : A.filter (· < last) = A₀.image Fin.castSucc := by
            ext j
            cases j using Fin.lastCases with
            | last => simp [last]
            | cast i => simp [last, hA_cast, Fin.castSucc_lt_last]
          have hfilt_er_eq : (A.filter (· < last)).erase (A.min' hA) =
              (A₀.erase (A₀.min' hA₀)).image Fin.castSucc := by
            rw [hfilt_eq, hmin_eq]
            ext j
            cases j using Fin.lastCases with
            | last => simp [Fin.castSucc_ne_last]
            | cast i =>
              simp only [Finset.mem_erase, Finset.mem_image, Fin.castSucc_inj,
                (Fin.castSucc_injective (m + 1)).ne_iff]
              constructor
              · rintro ⟨hne, i', hi', rfl⟩
                exact ⟨i', ⟨hne, hi'⟩, rfl⟩
              · rintro ⟨i', ⟨hne, hi'⟩, rfl⟩
                exact ⟨hne, i', hi', rfl⟩
          rw [hfilt_er_eq, hfilt_eq,
            Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h),
            Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)] at hadm_last
          exact hadm_last
        obtain ⟨C_eq, hC_eq, heq_bd⟩ := eSeqNorm1D_head_equal_le (hγ' last) (hθ last) hcond_last
        refine hsplit_main (C_head := C_eq * C₀) (mul_pos hC_eq hC₀) fun t ht ↦ ?_
        rw [hE_eq]
        have hbd := heq_bd t (C₀ * (2 : ℝ) ^ (-t * α * δ)) ht (by positivity)
          (fun sLast ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
              ((sLast : ℝ) + 1) ^ lam last) *
            eMixedSeqNorm θ₀ (fun sInit ↦
              Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
                (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                  ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit))
          (fun sLast hs ↦ ?_)
        · refine hbd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          ring
        · have ht'_nn : 0 ≤ t - (sLast : ℝ) * γ' last := by
            rw [Nat.lt_ceil, lt_div_iff₀ (hγ' last)] at hs
            linarith
          have hin := hbd₀ (t - (sLast : ℝ) * γ' last) ht'_nn
          calc ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                  ((sLast : ℝ) + 1) ^ lam last) * eMixedSeqNorm θ₀ _
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                    ((sLast : ℝ) + 1) ^ lam last) *
                  ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                    (t - (sLast : ℝ) * γ' last + 1) ^ E₀) := by gcongr
            _ = ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-t * α * δ) *
                  (((sLast : ℝ) + 1) ^ lam last * (t - (sLast : ℝ) * γ' last + 1) ^ E₀)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have h2eq : (2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                        (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) =
                      (2 : ℝ) ^ (-t * α * δ) := by
                    rw [← Real.rpow_add two_pos, hδ_δ₀]
                    have hr : γ last = γ' last * δ₀ := by
                      dsimp [rLast] at hreq
                      rw [hreq]
                      field_simp [(hγ' last).ne']
                    rw [hr]
                    congr 1; ring
                  calc ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) * ((sLast : ℝ) + 1) ^ lam last) *
                        (C₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                          (t - (sLast : ℝ) * γ' last + 1) ^ E₀)
                      = C₀ * ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                            (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀)) *
                          (((sLast : ℝ) + 1) ^ lam last *
                            (t - (sLast : ℝ) * γ' last + 1) ^ E₀) := by ring
                    _ = _ := by rw [h2eq]
      · have hlast_nmem : last ∉ A := by
          rw [mem_activeCoords, show minRatio γ' γ = δ from rfl, hδ_δ₀]
          exact hrgt.ne'
        have hA_eq : A = A₀.image Fin.castSucc := by
          ext j
          cases j using Fin.lastCases with
          | last => simp [last, hlast_nmem]
          | cast i => simp [hA_cast]
        have hA_er_eq : A.erase (A.min' hA) = (A₀.erase (A₀.min' hA₀)).image Fin.castSucc := by
          ext j
          cases j using Fin.lastCases with
          | last => simp [last, hlast_nmem, Fin.castSucc_ne_last]
          | cast i =>
            simp only [Finset.mem_erase, Finset.mem_image, hmin_eq, Fin.castSucc_inj,
              (Fin.castSucc_injective (m + 1)).ne_iff, hA_cast]
            constructor
            · rintro ⟨hne, hi⟩
              exact ⟨i, ⟨hne, hi⟩, rfl⟩
            · rintro ⟨i', ⟨hne, hi'⟩, rfl⟩
              exact ⟨hne, hi'⟩
        have hE_eq : setExponent A hA θ lam = E₀ := by
          have hS1 : ∑ j ∈ A, lam j = ∑ j ∈ A₀, lam₀ j := by
            rw [hA_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
            rfl
          have hS2 : ∑ j ∈ A.erase (A.min' hA), (θ j)⁻¹.toReal =
              ∑ j ∈ A₀.erase (A₀.min' hA₀), (θ₀ j)⁻¹.toReal := by
            rw [hA_er_eq, Finset.sum_image (fun a _ b _ h ↦ Fin.castSucc_injective _ h)]
            rfl
          rw [setExponent_def, hS1, hS2]
          rfl
        have hgap : 0 < (rLast - δ₀) * α := mul_pos (sub_pos.mpr hrgt) hα
        obtain ⟨C_dec, hC_dec, hdec_bd⟩ := eSeqNorm1D_head_decay_le (hγ' last) hgap (hθ last)
          E₀ (lam last)
        refine hsplit_main (C_head := C_dec * C₀) (mul_pos hC_dec hC₀) fun t ht ↦ ?_
        rw [hE_eq]
        have hbd := hdec_bd t (C₀ * (2 : ℝ) ^ (-t * α * δ)) ht (by positivity)
          (fun sLast ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
              ((sLast : ℝ) + 1) ^ lam last) *
            eMixedSeqNorm θ₀ (fun sInit ↦
              Set.indicator (hypCrossComplement (t - (sLast : ℝ) * γ' last) γ'₀)
                (fun sInit' ↦ ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (sInit' j : ℝ) * γ₀ j) *
                  ∏ j, ((sInit' j : ℝ) + 1) ^ lam₀ j)) sInit))
          (fun sLast hs ↦ ?_)
        · refine hbd.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          ring
        · have ht'_nn : 0 ≤ t - (sLast : ℝ) * γ' last := by
            rw [Nat.lt_ceil, lt_div_iff₀ (hγ' last)] at hs
            linarith
          have hin := hbd₀ (t - (sLast : ℝ) * γ' last) ht'_nn
          calc ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                  ((sLast : ℝ) + 1) ^ lam last) * eMixedSeqNorm θ₀ _
              ≤ ENNReal.ofReal ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                    ((sLast : ℝ) + 1) ^ lam last) *
                  ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                    (t - (sLast : ℝ) * γ' last + 1) ^ E₀) := by gcongr
            _ = ENNReal.ofReal (C₀ * (2 : ℝ) ^ (-t * α * δ) *
                  ((2 : ℝ) ^ (-(sLast : ℝ) * (γ' last * ((rLast - δ₀) * α))) *
                    ((sLast : ℝ) + 1) ^ lam last *
                    (t - (sLast : ℝ) * γ' last + 1) ^ E₀)) := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  have h2eq : (2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                        (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) =
                      (2 : ℝ) ^ (-t * α * δ) *
                        (2 : ℝ) ^ (-(sLast : ℝ) * (γ' last * ((rLast - δ₀) * α))) := by
                    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, hδ_δ₀]
                    congr 1
                    have hr : γ last = γ' last * rLast := by
                      dsimp [rLast]; field_simp [(hγ' last).ne']
                    rw [hr]; ring
                  calc ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) * ((sLast : ℝ) + 1) ^ lam last) *
                        (C₀ * (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀) *
                          (t - (sLast : ℝ) * γ' last + 1) ^ E₀)
                      = C₀ * ((2 : ℝ) ^ (-α * ((sLast : ℝ) * γ last)) *
                            (2 : ℝ) ^ (-(t - (sLast : ℝ) * γ' last) * α * δ₀)) *
                          ((sLast : ℝ) + 1) ^ lam last *
                          (t - (sLast : ℝ) * γ' last + 1) ^ E₀ := by ring
                    _ = _ := by rw [h2eq]; ring

/-- Repaired `ENNReal` formulation of Lemma 3 (`arXiv:2106.07188v1`, Section 1, pp. 6–11)
for all $m \ge 1$, $0 < \theta_j \le \infty$, $0 < \gamma'_j \le \gamma_j$, $\alpha > 0$, and
admissible exponents `IsAdmissibleExponent`. -/
theorem lemma_three_ennreal {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} (hγ' : ∀ j, 0 < γ' j)
    (hγ : ∀ j, γ' j ≤ γ j) {θ : Fin (m + 1) → ℝ≥0∞} (hθ : ∀ j, 0 < θ j) {α : ℝ} (hα : 0 < α)
    (lam : Fin (m + 1) → ℝ)
    (hadm : IsAdmissibleExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ lam) :
    ∃ C > 0, ∀ n : ℕ,
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * α * minRatio γ' γ) *
        ((n : ℝ) + 1) ^ setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ) θ lam) := by
  obtain ⟨C, hC, hreal⟩ := lemma_three_real_aux hγ' hγ hθ hα lam hadm
  refine ⟨C, hC, fun n ↦ ?_⟩
  simpa [mul_assoc, neg_mul] using hreal (n : ℝ) (Nat.cast_nonneg n)

/-- Real-valued formulation of Lemma 3 (`arXiv:2106.07188v1`, Section 1, pp. 6–11) matching the
paper's `mixedSeqNorm` notation for finite positive exponents $0 < \theta_j < \infty$ and
admissible $\bar{\lambda}$. -/
theorem lemma_three {m : ℕ} {γ' γ : Fin (m + 1) → ℝ} (hγ' : ∀ j, 0 < γ' j)
    (hγ : ∀ j, γ' j ≤ γ j) {θ : Fin (m + 1) → ℝ} (hθ : ∀ j, 0 < θ j) {α : ℝ} (hα : 0 < α)
    (lam : Fin (m + 1) → ℝ)
    (hadm : IsAdmissibleExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ)
      (fun j ↦ ENNReal.ofReal (θ j)) lam) :
    ∃ C > 0, ∀ n : ℕ,
      mixedSeqNorm (fun j ↦ ENNReal.ofReal (θ j)) (fun s ↦
        let _ := Classical.propDecidable (s ∈ hypCrossComplement (n : ℝ) γ')
        if s ∈ hypCrossComplement (n : ℝ) γ' then
          (2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) * ∏ j, ((s j : ℝ) + 1) ^ lam j
        else 0) ≤
      C * (2 : ℝ) ^ (-(n : ℝ) * α * minRatio γ' γ) *
        ((n : ℝ) + 1) ^ setExponent (activeCoords γ' γ) (activeCoords_nonempty γ' γ)
          (fun j ↦ ENNReal.ofReal (θ j)) lam := by
  classical
  have hθ_pos : ∀ j, 0 < ENNReal.ofReal (θ j) := fun j ↦ ENNReal.ofReal_pos.mpr (hθ j)
  obtain ⟨C, hC, hbd⟩ := lemma_three_ennreal hγ' hγ hθ_pos hα lam hadm
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [mixedSeqNorm_def]
  have hnorm : (fun s : Fin (m + 1) → ℕ ↦
      ‖let _ := Classical.propDecidable (s ∈ hypCrossComplement (n : ℝ) γ')
        if s ∈ hypCrossComplement (n : ℝ) γ' then
          (2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) * ∏ j, ((s j : ℝ) + 1) ^ lam j
        else 0‖ₑ) =
      Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-α * ∑ j, (s j : ℝ) * γ j) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j) := by
    ext s
    by_cases hs : s ∈ hypCrossComplement (n : ℝ) γ'
    · rw [ite_eq_left hs, Set.indicator_of_mem hs]
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    · rw [ite_eq_right hs, Set.indicator_of_notMem hs, eNorm_zero]
  rw [hnorm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd n)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Counterexample showing the literal Lemma 3 inequality `(min ... > 0)` fails when `|A| = 1`:
for `m = 1`, `γ' = ![1]`, `γ = ![1]`, `θ = ![2]`, `lam = ![-1]`, `A = {0}`, `j₁ = j' = 0`, the
literal condition reduces to `0 > 0` (`False`) whereas the actual bound holds for all `lam 0 : ℝ`.
-/
theorem not_lemma_three_literal_singleton :
    let γ' : Fin 1 → ℝ := ![1]
    let γ : Fin 1 → ℝ := ![1]
    let θ : Fin 1 → ℝ≥0∞ := ![2]
    let lam : Fin 1 → ℝ := ![-1]
    let A := activeCoords γ' γ
    let hA := activeCoords_nonempty γ' γ
    let j₁ := A.min' hA
    let j' := A.max' hA
    A = {0} ∧
    ¬ (0 < min (∑ j ∈ A.erase j', lam j + ∑ j ∈ A.erase j₁, (θ j)⁻¹.toReal)
        (lam j' + (θ j')⁻¹.toReal)) ∧
    ∃ C > 0, ∀ n : ℕ,
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-(∑ j, (s j : ℝ) * γ j)) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * minRatio γ' γ) *
        ((n : ℝ) + 1) ^ setExponent A hA θ lam) := by
  dsimp only
  have hmin : minRatio (![1] : Fin 1 → ℝ) ![1] = 1 := by
    rw [minRatio_def]
    refine le_antisymm ((Finset.inf'_le (fun j : Fin 1 ↦ (![1] : Fin 1 → ℝ) j / ![1] j)
      (Finset.mem_univ 0)).trans (by simp)) (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j; simp)
  have hA : activeCoords (![1] : Fin 1 → ℝ) ![1] = {0} := by
    ext j
    fin_cases j
    simp [hmin]
  refine ⟨hA, ?_, ?_⟩
  · have hj₁ : (activeCoords (![1] : Fin 1 → ℝ) ![1]).min' (activeCoords_nonempty _ _) = 0 := by
      simp [hA]
    have hj' : (activeCoords (![1] : Fin 1 → ℝ) ![1]).max' (activeCoords_nonempty _ _) = 0 := by
      simp [hA]
    rw [hj₁, hj', hA]
    simp
  · have hA1 : (activeCoords (![1] : Fin 1 → ℝ) ![1]).card = 1 := by rw [hA]; simp
    have hadm := isAdmissibleExponent_of_card_one (hA := activeCoords_nonempty _ _) hA1
      (![2] : Fin 1 → ℝ≥0∞) ![-1]
    obtain ⟨C, hC, hbd⟩ := lemma_three_ennreal (γ' := ![1]) (γ := ![1]) (θ := ![2])
      (fun j ↦ by fin_cases j; exact zero_lt_one) (fun _ ↦ le_rfl)
      (fun j ↦ by fin_cases j; exact two_pos) zero_lt_one ![-1] hadm
    refine ⟨C, hC, fun n ↦ ?_⟩
    simpa using hbd n

/-- Counterexample showing the literal two-condition hypothesis of Lemma 3 in `arXiv:2106.07188v1`
(line 422) is insufficient for `m = 3`: for `γ = γ' = (1, 1, 1)`, `θ = (2, 2, 2)`, and
`λ = (3, -3, 2)`, both literal conditions hold (`0 < min 1 (5/2)`), while the target exponent
is `3 - 3 + 2 + 1 = 3` and the slice `s₁ = 0`, `s₀ + s₂ = n` yields growth `(n + 1)^{5.5}`. -/
theorem not_lemma_three_literal_m_three :
    let γ' : Fin 3 → ℝ := ![1, 1, 1]
    let γ : Fin 3 → ℝ := ![1, 1, 1]
    let θ : Fin 3 → ℝ≥0∞ := ![2, 2, 2]
    let lam : Fin 3 → ℝ := ![3, -3, 2]
    let A := activeCoords γ' γ
    let hA := activeCoords_nonempty γ' γ
    let j₁ := A.min' hA
    let j' := A.max' hA
    (0 < min (∑ j ∈ A.erase j', lam j + ∑ j ∈ A.erase j₁, (θ j)⁻¹.toReal)
        (lam j' + (θ j')⁻¹.toReal)) ∧
    ¬ ∃ C > 0, ∀ n : ℕ,
      eMixedSeqNorm θ (Set.indicator (hypCrossComplement (n : ℝ) γ') fun s ↦
        ENNReal.ofReal ((2 : ℝ) ^ (-(∑ j, (s j : ℝ) * γ j)) *
          ∏ j, ((s j : ℝ) + 1) ^ lam j)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-(n : ℝ) * minRatio γ' γ) *
        ((n : ℝ) + 1) ^ setExponent A hA θ lam) := by
  dsimp only
  have hmin : minRatio (![1, 1, 1] : Fin 3 → ℝ) ![1, 1, 1] = 1 := by
    rw [minRatio_def]
    have hle : ∀ j : Fin 3, (1 : ℝ) ≤ (![1, 1, 1] : Fin 3 → ℝ) j / (![1, 1, 1] : Fin 3 → ℝ) j := by
      intro j; fin_cases j <;> norm_num
    refine le_antisymm ?_
      ((Finset.le_inf'_iff Finset.univ_nonempty
        (fun j : Fin 3 ↦ (![1, 1, 1] : Fin 3 → ℝ) j / ![1, 1, 1] j)).2 fun j _ ↦ hle j)
    exact (Finset.inf'_le (f := fun j : Fin 3 ↦ (![1, 1, 1] : Fin 3 → ℝ) j / ![1, 1, 1] j)
      (Finset.mem_univ 0)).trans (by norm_num)
  have hA : activeCoords (![1, 1, 1] : Fin 3 → ℝ) ![1, 1, 1] = Finset.univ := by
    ext j
    fin_cases j <;> simp [hmin]
  have hj₁ : (activeCoords (![1, 1, 1] : Fin 3 → ℝ) ![1, 1, 1]).min'
      (activeCoords_nonempty _ _) = 0 := by
    rw [Finset.min'_eq_iff]
    refine ⟨by simp [hA], fun y _ ↦ Fin.zero_le y⟩
  have hj' : (activeCoords (![1, 1, 1] : Fin 3 → ℝ) ![1, 1, 1]).max'
      (activeCoords_nonempty _ _) = 2 := by
    rw [Finset.max'_eq_iff]
    refine ⟨by simp [hA], fun y _ ↦ ?_⟩
    fin_cases y <;> decide
  constructor
  · rw [hj₁, hj', hA]
    have hsum1 : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 2, (![3, -3, 2] : Fin 3 → ℝ) j = 0 := by
      have : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
      rw [this]
      norm_num [Fin.sum_univ_two]
    have hsum2 : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0,
        ((![2, 2, 2] : Fin 3 → ℝ≥0∞) j)⁻¹.toReal = 1 := by
      have : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
      rw [this]
      simp [ENNReal.toReal_inv]
      norm_num
    have h3 : (![3, -3, 2] : Fin 3 → ℝ) 2 + ((![2, 2, 2] : Fin 3 → ℝ≥0∞) 2)⁻¹.toReal = 5 / 2 := by
      simp [ENNReal.toReal_inv]
      norm_num
    rw [hsum1, hsum2, h3]
    norm_num
  · rintro ⟨C, hC, hbound⟩
    have hexp : setExponent (activeCoords (![1, 1, 1] : Fin 3 → ℝ) ![1, 1, 1])
        (activeCoords_nonempty _ _) ![2, 2, 2] ![3, -3, 2] = 3 := by
      rw [setExponent_def, hj₁, hA]
      have h1 : ∑ j : Fin 3, (![3, -3, 2] : Fin 3 → ℝ) j = 2 := by
        simp [Fin.sum_univ_three]
      have h2 : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 0,
          ((![2, 2, 2] : Fin 3 → ℝ≥0∞) j)⁻¹.toReal = 1 := by
        have : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
        rw [this]
        simp [ENNReal.toReal_inv]
        norm_num
      rw [h1, h2]
      norm_num
    let n : ℕ := 2 * (⌈64 * C⌉₊ + 1)
    let k : ℕ := n / 2
    let s₀ : Fin 3 → ℕ := ![k, 0, k]
    have hs₀0 : s₀ 0 = k := rfl
    have hs₀1 : s₀ 1 = 0 := rfl
    have hs₀2 : s₀ 2 = k := rfl
    have hsum_eq : ∑ j : Fin 3, (s₀ j : ℝ) * (![1, 1, 1] : Fin 3 → ℝ) j = (n : ℝ) := by
      rw [Fin.sum_univ_three, hs₀0, hs₀1, hs₀2]
      have h10 : (![1, 1, 1] : Fin 3 → ℝ) 0 = 1 := rfl
      have h11 : (![1, 1, 1] : Fin 3 → ℝ) 1 = 1 := rfl
      have h12 : (![1, 1, 1] : Fin 3 → ℝ) 2 = 1 := rfl
      simp only [h10, h11, h12, Nat.cast_zero, mul_one, add_zero]
      have hn : k + k = n := by dsimp [k, n]; omega
      exact_mod_cast hn
    have hs₀_mem : s₀ ∈ hypCrossComplement (n : ℝ) (![1, 1, 1] : Fin 3 → ℝ) := by
      rw [mem_hypCrossComplement, hsum_eq]
    have hpt : ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℝ)) * (((k : ℝ) + 1) ^ (5 : ℝ))) ≤
        eMixedSeqNorm ![2, 2, 2] (Set.indicator (hypCrossComplement (n : ℝ) ![1, 1, 1]) fun s ↦
          ENNReal.ofReal ((2 : ℝ) ^ (-(∑ j, (s j : ℝ) * ![1, 1, 1] j)) *
            ∏ j, ((s j : ℝ) + 1) ^ (![3, -3, 2] : Fin 3 → ℝ) j)) := by
      refine le_trans ?_ (le_eMixedSeqNorm_of_ne_zero
        (fun j ↦ by fin_cases j <;> norm_num) _ s₀)
      rw [Set.indicator_of_mem hs₀_mem, hsum_eq]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      rw [Fin.prod_univ_three, hs₀0, hs₀1, hs₀2]
      have hl0 : (![3, -3, 2] : Fin 3 → ℝ) 0 = 3 := rfl
      have hl1 : (![3, -3, 2] : Fin 3 → ℝ) 1 = -3 := rfl
      have hl2 : (![3, -3, 2] : Fin 3 → ℝ) 2 = 2 := rfl
      rw [hl0, hl1, hl2]
      have h32 : ((k : ℝ) + 1) ^ (3 : ℝ) * ((k : ℝ) + 1) ^ (2 : ℝ) = ((k : ℝ) + 1) ^ (5 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; norm_num
      simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one, h32]
    have hbd_n := hpt.trans (hbound n)
    rw [hmin, hexp, mul_one] at hbd_n
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd_n
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ)) := by positivity
    have hcancel : ((k : ℝ) + 1) ^ (5 : ℝ) ≤ C * ((n : ℝ) + 1) ^ (3 : ℝ) := by
      have hmul : (2 : ℝ) ^ (-(n : ℝ)) * ((k : ℝ) + 1) ^ (5 : ℝ) ≤
          (2 : ℝ) ^ (-(n : ℝ)) * (C * ((n : ℝ) + 1) ^ (3 : ℝ)) :=
        hreal.trans_eq (by ring)
      exact le_of_mul_le_mul_left hmul h2n_pos
    have hn1_le : ((n : ℝ) + 1) ≤ 2 * ((k : ℝ) + 1) := by
      have hn : n = 2 * k := by dsimp [k, n]; omega
      have hcast : (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hn
      linarith
    have hpow3 : ((n : ℝ) + 1) ^ (3 : ℝ) ≤ 8 * ((k : ℝ) + 1) ^ (3 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hn1_le (by norm_num : (0 : ℝ) ≤ 3)
      rw [Real.mul_rpow (by positivity) hk_pos.le] at h1
      have h23 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
      rwa [h23] at h1
    have hpow53 : ((k : ℝ) + 1) ^ (5 : ℝ) = ((k : ℝ) + 1) ^ (2 : ℝ) * ((k : ℝ) + 1) ^ (3 : ℝ) := by
      rw [← Real.rpow_add hk_pos]; norm_num
    have hsq : ((k : ℝ) + 1) ^ (2 : ℝ) ≤ 8 * C := by
      have h1 : ((k : ℝ) + 1) ^ (2 : ℝ) * ((k : ℝ) + 1) ^ (3 : ℝ) ≤
          (8 * C) * ((k : ℝ) + 1) ^ (3 : ℝ) := by
        calc ((k : ℝ) + 1) ^ (2 : ℝ) * ((k : ℝ) + 1) ^ (3 : ℝ)
            = ((k : ℝ) + 1) ^ (5 : ℝ) := hpow53.symm
          _ ≤ C * ((n : ℝ) + 1) ^ (3 : ℝ) := hcancel
          _ ≤ C * (8 * ((k : ℝ) + 1) ^ (3 : ℝ)) := by gcongr
          _ = (8 * C) * ((k : ℝ) + 1) ^ (3 : ℝ) := by ring
      exact (mul_le_mul_iff_left₀ (by positivity)).mp h1
    have hk_ge : 64 * C + 1 ≤ (k : ℝ) := by
      have h1 : k = ⌈64 * C⌉₊ + 1 := by dsimp [k, n]; omega
      have hceil := Nat.le_ceil (64 * C)
      rw [h1]
      push_cast
      linarith
    have hsq_nat : ((k : ℝ) + 1) ^ 2 ≤ 8 * C := by
      rwa [← Real.rpow_natCast ((k : ℝ) + 1) 2]
    have hk1 : 64 * C + 2 ≤ (k : ℝ) + 1 := by linarith
    have h64 : 0 ≤ 64 * C + 2 := by linarith
    have hk2 : (64 * C + 2) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ h64 hk1 2
    have hexp_sq : (64 * C + 2) ^ 2 = 4096 * C ^ 2 + 256 * C + 4 := by ring
    rw [hexp_sq] at hk2
    have hpos : 0 < 4096 * C ^ 2 + 256 * C + 4 - 8 * C := by
      have hrew : 4096 * C ^ 2 + 256 * C + 4 - 8 * C = 4096 * C ^ 2 + 248 * C + 4 := by ring
      rw [hrew]
      positivity
    have hcontr : 4096 * C ^ 2 + 256 * C + 4 ≤ 8 * C := hk2.trans hsq_nat
    exact absurd hcontr (not_le_of_gt (sub_pos.mp hpos))

end Papers.arxiv_2106_07188
