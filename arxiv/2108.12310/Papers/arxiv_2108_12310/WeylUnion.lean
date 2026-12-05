module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola Sarajlija, "Intersections of various
   spectra of operator matrices", arXiv:2108.12310, https://arxiv.org/abs/2108.12310. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12310.WeylPerturbations

/-!
# Union Criteria for Left and Right Weyl Spectra of $T_n^d(A)$ (Subsection 4.1)

This module formalizes Corollaries 4.9 and 4.10 of `arXiv:2108.12310` (Sarajlija, *"Intersections of
various spectra of operator matrices"*):

- `Papers.arxiv_2108_12310.forall_leftWeylSpectrum_upperTriangularOp_eq_iUnion_iff`
  (Corollary 4.9): necessary and sufficient condition $\Delta_1 \cup \Delta_2 = \emptyset$ for
  $\sigma_{lw}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{lw}(D_k)$ for all $A \in \mathcal{B}_n$.
- `Papers.arxiv_2108_12310.forall_rightWeylSpectrum_upperTriangularOp_eq_iUnion_iff`
  (Corollary 4.10): necessary and sufficient condition $\Delta_1 \cup \Delta_2 = \emptyset$ for
  $\sigma_{rw}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{rw}(D_k)$ for all $A \in \mathcal{B}_n$.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

section WeylUnionCriteria

private lemma isLeftWeyl_shiftOp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    IsLeftWeyl (shiftOp T μ) ↔ IsLeftWeyl (T - μ • 1) := by
  have hker : (shiftOp T μ).ker = (T - μ • 1).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h,
      fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h⟩
  have hrange : (shiftOp T μ).range = (T - μ • 1).range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩⟩
  have hnul : (shiftOp T μ).nullity = (T - μ • 1).nullity := by
    simp only [ContinuousLinearMap.nullity_def, LinearMap.nullity_def]
    rw [hker]
  have hdef : (shiftOp T μ).deficiency = (T - μ • 1).deficiency := by
    simp only [ContinuousLinearMap.deficiency_def, LinearMap.deficiency_def]
    rw [hrange]
  rw [isLeftWeyl_iff, isLeftWeyl_iff, isLeftFredholm_shiftOp_iff, hnul, hdef]

private lemma isRightWeyl_shiftOp_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) (μ : ℂ) :
    IsRightWeyl (shiftOp T μ) ↔ IsRightWeyl (T - μ • 1) := by
  have hker : (shiftOp T μ).ker = (T - μ • 1).ker := by
    ext x
    simp only [LinearMap.mem_ker, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h,
      fun h ↦ by rw [← neg_eq_zero, neg_sub]; exact h⟩
  have hrange : (shiftOp T μ).range = (T - μ • 1).range := by
    ext y
    simp only [LinearMap.mem_range, coe_coe, shiftOp_apply, sub_apply, smul_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, ← hx]; abel⟩⟩
  have hnul : (shiftOp T μ).nullity = (T - μ • 1).nullity := by
    simp only [ContinuousLinearMap.nullity_def, LinearMap.nullity_def]
    rw [hker]
  have hdef : (shiftOp T μ).deficiency = (T - μ • 1).deficiency := by
    simp only [ContinuousLinearMap.deficiency_def, LinearMap.deficiency_def]
    rw [hrange]
  rw [isRightWeyl_iff, isRightWeyl_iff, isRightFredholm_shiftOp_iff, hnul, hdef]

/-- **Corollary 4.9**: Under the complements condition, $\ker(D_k - \mu I) \preceq
X_j / \mathcal{R}(D_j - \mu I)$ ($j < k$), and the essential embedding hypothesis
$\ker(D_k - \mu I) \prec X_j / \mathcal{R}(D_j - \mu I)$ whenever $\beta(D_j - \mu I) = \infty$, we
have $\sigma_{lw}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{lw}(D_k)$ for all $A \in \mathcal{B}_n$
iff $\Delta_1 \cup \Delta_2 = \emptyset$, where
- $\Delta_1 = \bigcup_{k > 0} \{ \mu \in \left(\bigcap_{s < k} \rho_{le}(D_s)\right) \cap
  \left(\bigcup_{s \neq k - 1} \sigma_{lw}(D_s)\right) : \beta(D_{k-1} - \mu I) = \infty \}$,
- $\Delta_2 = \bigcup_{k=0}^{n-1} \{ \mu \in \bigcap_{s=0}^{n-1} \rho_{le}(D_s) :
  \sum_{s=0}^{n-1} \alpha(D_s - \mu I) \le \sum_{s=0}^{n-1} \beta(D_s - \mu I) \land
  \beta(D_k - \mu I) < \alpha(D_k - \mu I) \}$. -/
theorem forall_leftWeylSpectrum_upperTriangularOp_eq_iUnion_iff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range))
    (h_ess : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      ¬ (D j - μ • 1).range.CoFG →
        IsEssentiallyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (∀ A : UpperTriangularTuple X,
        leftWeylSpectrum (upperTriangularOp D A) =
          ⋃ k : Fin n, leftWeylSpectrum (D k)) ↔
      ((⋃ (k : Fin n) (hk : 0 < k.1),
        { μ : ℂ | (∀ s : Fin n, s < k → μ ∈ leftEssentialResolvent (D s)) ∧
            (∃ s : Fin n, s ≠ ⟨k.1 - 1, by omega⟩ ∧ μ ∈ leftWeylSpectrum (D s)) ∧
            ¬ (D ⟨k.1 - 1, by omega⟩ - μ • 1).range.CoFG }) ∪
       (⋃ k : Fin n,
        { μ : ℂ | (∀ s : Fin n, μ ∈ leftEssentialResolvent (D s)) ∧
            (∑ s : Fin n, (D s - μ • 1).nullity) ≤
              (∑ s : Fin n, (D s - μ • 1).deficiency) ∧
            (D k - μ • 1).deficiency < (D k - μ • 1).nullity })) = ∅ := by
  classical
  have hinter := leftWeylSpectrum_iInter_upperTriangularOp hn D h_comp h_emb h_ess
  refine ⟨fun hall ↦ ?_, fun hemp A ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro μ hμ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ
    rcases hμ with ⟨k, hk_pos, h_rho, ⟨r, _, hr_lw⟩, h_ncofg⟩ | ⟨k, h_rho, h_sum_le, h_k_gt⟩
    · have hμ_inter :
          μ ∈ ⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A) := by
        rw [Set.mem_iInter]
        intro A
        rw [hall A]
        exact Set.mem_iUnion.mpr ⟨r, hr_lw⟩
      rw [hinter] at hμ_inter
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ_inter
      rcases hμ_inter with (h0 | ⟨m, hm_pos, hm_le, hm_cofg⟩) | hind
      · have h0_lt_k : (⟨0, hn⟩ : Fin n) < k := Fin.lt_def.mpr hk_pos
        exact h_rho ⟨0, hn⟩ h0_lt_k h0
      · by_cases hmk : m < k
        · exact h_rho m hmk hm_le
        · have hkm : k ≤ m := not_lt.mp hmk
          have hk1_lt_m : (⟨k.1 - 1, by omega⟩ : Fin n) < m := by
            simp only [Fin.lt_def] at hkm ⊢; omega
          exact h_ncofg (hm_cofg ⟨k.1 - 1, by omega⟩ hk1_lt_m)
      · have hdef_top : (D ⟨k.1 - 1, by omega⟩ - μ • 1).deficiency = ⊤ :=
          ((D ⟨k.1 - 1, by omega⟩ - μ • 1).deficiency_eq_top_iff).mpr h_ncofg
        have hsum_top : (∑ s : Fin n, (D s - μ • 1).deficiency) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k.1 - 1, by omega⟩ : Fin n)),
            hdef_top, top_add]
        rw [hsum_top] at hind
        exact not_top_lt hind
    · have hk_lw : μ ∈ leftWeylSpectrum (D k) := by
        rw [mem_leftWeylSpectrum_iff, isLeftWeyl_shiftOp_iff]
        exact fun hW ↦ not_lt.mpr hW.2 h_k_gt
      have hμ_inter :
          μ ∈ ⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A) := by
        rw [Set.mem_iInter]
        intro A
        rw [hall A]
        exact Set.mem_iUnion.mpr ⟨k, hk_lw⟩
      rw [hinter] at hμ_inter
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ_inter
      rcases hμ_inter with (h0 | ⟨m, _, hm_le, _⟩) | hind
      · exact h_rho ⟨0, hn⟩ h0
      · exact h_rho m hm_le
      · exact not_lt.mpr h_sum_le hind
  · apply Set.Subset.antisymm (leftWeylSpectrum_subset_iUnion D A)
    intro μ hμ
    obtain ⟨r, hr_lw⟩ := Set.mem_iUnion.mp hμ
    have hμ_inter : μ ∈ ⋂ B : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D B) := by
      rw [hinter]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      let badLE : Finset (Fin n) := Finset.univ.filter fun s ↦ μ ∈ leftEssentialSpectrum (D s)
      by_cases hbadLE : badLE.Nonempty
      · let r₀ : Fin n := badLE.min' hbadLE
        have hr₀_mem : r₀ ∈ badLE := Finset.min'_mem badLE hbadLE
        have hr₀_le : μ ∈ leftEssentialSpectrum (D r₀) := (Finset.mem_filter.mp hr₀_mem).2
        by_cases hr₀0 : r₀.1 = 0
        · have hr₀_eq : r₀ = ⟨0, hn⟩ := by ext; exact hr₀0
          exact Or.inl (Or.inl (hr₀_eq ▸ hr₀_le))
        · have hr₀_pos : 0 < r₀.1 := Nat.pos_of_ne_zero hr₀0
          by_cases hcofg : ∀ s : Fin n, s < r₀ → (D s - μ • 1).range.CoFG
          · exact Or.inl (Or.inr ⟨r₀, hr₀_pos, hr₀_le, hcofg⟩)
          · exfalso
            push Not at hcofg
            obtain ⟨s₀, hs₀_lt, hs₀_ncofg⟩ := hcofg
            let k : Fin n := ⟨s₀.1 + 1, by
              have := r₀.2; have : s₀.1 < r₀.1 := Fin.lt_def.mp hs₀_lt; omega⟩
            have hk_pos : 0 < k.1 := Nat.succ_pos s₀.1
            have hk1_eq : (⟨k.1 - 1, by omega⟩ : Fin n) = s₀ := by ext; simp [k]
            have hr₀_ne : r₀ ≠ ⟨k.1 - 1, by omega⟩ := by
              rw [hk1_eq]; exact ne_of_gt hs₀_lt
            have hmem1 : μ ∈ (⋃ (k : Fin n) (hk : 0 < k.1),
                { μ : ℂ | (∀ s : Fin n, s < k → μ ∈ leftEssentialResolvent (D s)) ∧
                    (∃ s : Fin n, s ≠ ⟨k.1 - 1, by omega⟩ ∧ μ ∈ leftWeylSpectrum (D s)) ∧
                    ¬ (D ⟨k.1 - 1, by omega⟩ - μ • 1).range.CoFG }) ∪
                (⋃ k : Fin n,
                { μ : ℂ | (∀ s : Fin n, μ ∈ leftEssentialResolvent (D s)) ∧
                    (∑ s : Fin n, (D s - μ • 1).nullity) ≤
                      (∑ s : Fin n, (D s - μ • 1).deficiency) ∧
                    (D k - μ • 1).deficiency < (D k - μ • 1).nullity }) := by
              left
              refine Set.mem_iUnion₂.mpr ⟨k, hk_pos, ⟨?_, ⟨r₀, hr₀_ne,
                leftEssentialSpectrum_subset_leftWeylSpectrum _ hr₀_le⟩, ?_⟩⟩
              · intro s hsk
                have hsr₀ : s < r₀ := by
                  simp only [Fin.lt_def, k] at hsk hs₀_lt ⊢; omega
                have hs_not : s ∉ badLE := fun hmem ↦ not_lt.mpr (Finset.min'_le badLE s hmem) hsr₀
                simp only [badLE, Finset.mem_filter, Finset.mem_univ, true_and] at hs_not
                exact hs_not
              · rw [hk1_eq]; exact hs₀_ncofg
            rw [hemp] at hmem1
            exact hmem1
      · rw [Finset.not_nonempty_iff_eq_empty] at hbadLE
        have h_all_rho : ∀ s : Fin n, μ ∈ leftEssentialResolvent (D s) := by
          intro s
          have hs_not : s ∉ badLE := by simp [hbadLE]
          simp only [badLE, Finset.mem_filter, Finset.mem_univ, true_and] at hs_not
          exact hs_not
        by_cases hind : (∑ s : Fin n, (D s - μ • 1).deficiency) <
            (∑ s : Fin n, (D s - μ • 1).nullity)
        · exact Or.inr hind
        · exfalso
          have h_sum_le : (∑ s : Fin n, (D s - μ • 1).nullity) ≤
              (∑ s : Fin n, (D s - μ • 1).deficiency) := not_lt.mp hind
          have hr_gt : (D r - μ • 1).deficiency < (D r - μ • 1).nullity := by
            rw [mem_leftWeylSpectrum_iff, isLeftWeyl_shiftOp_iff] at hr_lw
            have hr_L : IsLeftFredholm (D r - μ • 1) := by
              have h := h_all_rho r
              rw [mem_leftEssentialResolvent_iff, isLeftFredholm_shiftOp_iff] at h
              exact h
            by_contra hle
            exact hr_lw ⟨hr_L, not_lt.mp hle⟩
          have hmem2 : μ ∈ (⋃ (k : Fin n) (hk : 0 < k.1),
              { μ : ℂ | (∀ s : Fin n, s < k → μ ∈ leftEssentialResolvent (D s)) ∧
                  (∃ s : Fin n, s ≠ ⟨k.1 - 1, by omega⟩ ∧ μ ∈ leftWeylSpectrum (D s)) ∧
                  ¬ (D ⟨k.1 - 1, by omega⟩ - μ • 1).range.CoFG }) ∪
              (⋃ k : Fin n,
              { μ : ℂ | (∀ s : Fin n, μ ∈ leftEssentialResolvent (D s)) ∧
                  (∑ s : Fin n, (D s - μ • 1).nullity) ≤
                    (∑ s : Fin n, (D s - μ • 1).deficiency) ∧
                  (D k - μ • 1).deficiency < (D k - μ • 1).nullity }) :=
            Or.inr (Set.mem_iUnion.mpr ⟨r, ⟨h_all_rho, h_sum_le, hr_gt⟩⟩)
          rw [hemp] at hmem2
          exact hmem2
    exact Set.mem_iInter.mp hμ_inter A

/-- **Corollary 4.10**: Under the complements condition, $X_k / \mathcal{R}(D_k - \mu I) \preceq
\ker(D_j - \mu I)$ ($k < j$), and the essential embedding hypothesis
$X_k / \mathcal{R}(D_k - \mu I) \prec \ker(D_j - \mu I)$ whenever $\alpha(D_j - \mu I) = \infty$, we
have $\sigma_{rw}(T_n^d(A)) = \bigcup_{k=0}^{n-1} \sigma_{rw}(D_k)$ for all $A \in \mathcal{B}_n$
iff $\Delta_1 \cup \Delta_2 = \emptyset$, where
- $\Delta_1 = \bigcup_{k < n-1} \{ \mu \in \left(\bigcap_{s > k} \rho_{re}(D_s)\right) \cap
  \left(\bigcup_{s \neq k + 1} \sigma_{rw}(D_s)\right) : \alpha(D_{k+1} - \mu I) = \infty \}$,
- $\Delta_2 = \bigcup_{k=0}^{n-1} \{ \mu \in \bigcap_{s=0}^{n-1} \rho_{re}(D_s) :
  \sum_{s=0}^{n-1} \beta(D_s - \mu I) \le \sum_{s=0}^{n-1} \alpha(D_s - \mu I) \land
  \alpha(D_k - \mu I) < \beta(D_k - \mu I) \}$. -/
theorem forall_rightWeylSpectrum_upperTriangularOp_eq_iUnion_iff
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker)
    (h_ess : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
        IsEssentiallyEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (∀ A : UpperTriangularTuple X,
        rightWeylSpectrum (upperTriangularOp D A) =
          ⋃ k : Fin n, rightWeylSpectrum (D k)) ↔
      ((⋃ (k : Fin n) (hk : k.1 + 1 < n),
        { μ : ℂ | (∀ s : Fin n, k < s → μ ∈ rightEssentialResolvent (D s)) ∧
            (∃ s : Fin n, s ≠ ⟨k.1 + 1, hk⟩ ∧ μ ∈ rightWeylSpectrum (D s)) ∧
            ¬ FiniteDimensional ℂ (D ⟨k.1 + 1, hk⟩ - μ • 1).ker }) ∪
       (⋃ k : Fin n,
        { μ : ℂ | (∀ s : Fin n, μ ∈ rightEssentialResolvent (D s)) ∧
            (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
              (∑ s : Fin n, (D s - μ • 1).nullity) ∧
            (D k - μ • 1).nullity < (D k - μ • 1).deficiency })) = ∅ := by
  classical
  have hinter := rightWeylSpectrum_iInter_upperTriangularOp hn D h_comp h_emb h_ess
  refine ⟨fun hall ↦ ?_, fun hemp A ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro μ hμ
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ
    rcases hμ with ⟨k, hk_lt, h_rho, ⟨r, _, hr_rw⟩, h_nfin⟩ | ⟨k, h_rho, h_sum_le, h_k_gt⟩
    · have hμ_inter :
          μ ∈ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
        rw [Set.mem_iInter]
        intro A
        rw [hall A]
        exact Set.mem_iUnion.mpr ⟨r, hr_rw⟩
      rw [hinter] at hμ_inter
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ_inter
      rcases hμ_inter with (hlast | ⟨m, hm_lt, hm_re, hm_fin⟩) | hind
      · have hk_lt_last : k < ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
          simp only [Fin.lt_def]; omega
        exact h_rho ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ hk_lt_last hlast
      · by_cases hkm : k < m
        · exact h_rho m hkm hm_re
        · have hmk : m ≤ k := not_lt.mp hkm
          have hm_lt_k1 : m < (⟨k.1 + 1, hk_lt⟩ : Fin n) := by
            simp only [Fin.lt_def] at hmk ⊢; omega
          exact h_nfin (hm_fin ⟨k.1 + 1, hk_lt⟩ hm_lt_k1)
      · have hnul_top : (D ⟨k.1 + 1, hk_lt⟩ - μ • 1).nullity = ⊤ :=
          ((D ⟨k.1 + 1, hk_lt⟩ - μ • 1).nullity_eq_top_iff).mpr h_nfin
        have hsum_top : (∑ s : Fin n, (D s - μ • 1).nullity) = ⊤ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k.1 + 1, hk_lt⟩ : Fin n)),
            hnul_top, top_add]
        rw [hsum_top] at hind
        exact not_top_lt hind
    · have hk_rw : μ ∈ rightWeylSpectrum (D k) := by
        rw [mem_rightWeylSpectrum_iff, isRightWeyl_shiftOp_iff]
        exact fun hW ↦ not_lt.mpr hW.2 h_k_gt
      have hμ_inter :
          μ ∈ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
        rw [Set.mem_iInter]
        intro A
        rw [hall A]
        exact Set.mem_iUnion.mpr ⟨k, hk_rw⟩
      rw [hinter] at hμ_inter
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ_inter
      rcases hμ_inter with (hlast | ⟨m, _, hm_re, _⟩) | hind
      · exact h_rho ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ hlast
      · exact h_rho m hm_re
      · exact not_lt.mpr h_sum_le hind
  · apply Set.Subset.antisymm (rightWeylSpectrum_subset_iUnion D A)
    intro μ hμ
    obtain ⟨r, hr_rw⟩ := Set.mem_iUnion.mp hμ
    have hμ_inter :
        μ ∈ ⋂ B : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D B) := by
      rw [hinter]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
      let badRE : Finset (Fin n) := Finset.univ.filter fun s ↦ μ ∈ rightEssentialSpectrum (D s)
      by_cases hbadRE : badRE.Nonempty
      · let r₀ : Fin n := badRE.max' hbadRE
        have hr₀_mem : r₀ ∈ badRE := Finset.max'_mem badRE hbadRE
        have hr₀_re : μ ∈ rightEssentialSpectrum (D r₀) := (Finset.mem_filter.mp hr₀_mem).2
        by_cases hr₀_last : r₀.1 + 1 < n
        · by_cases hfin : ∀ s : Fin n, r₀ < s → FiniteDimensional ℂ (D s - μ • 1).ker
          · exact Or.inl (Or.inr ⟨r₀, hr₀_last, hr₀_re, hfin⟩)
          · exfalso
            push Not at hfin
            obtain ⟨s₀, hr₀_lt, hs₀_nfin⟩ := hfin
            let k : Fin n := ⟨s₀.1 - 1, by omega⟩
            have hk_lt : k.1 + 1 < n := by
              have := s₀.2; have : r₀.1 < s₀.1 := Fin.lt_def.mp hr₀_lt; simp [k]; omega
            have hk1_eq : (⟨k.1 + 1, hk_lt⟩ : Fin n) = s₀ := by
              ext; have : r₀.1 < s₀.1 := Fin.lt_def.mp hr₀_lt; simp [k]; omega
            have hr₀_ne : r₀ ≠ ⟨k.1 + 1, hk_lt⟩ := by
              rw [hk1_eq]; exact ne_of_lt hr₀_lt
            have hmem1 : μ ∈ (⋃ (k : Fin n) (hk : k.1 + 1 < n),
                { μ : ℂ | (∀ s : Fin n, k < s → μ ∈ rightEssentialResolvent (D s)) ∧
                    (∃ s : Fin n, s ≠ ⟨k.1 + 1, hk⟩ ∧ μ ∈ rightWeylSpectrum (D s)) ∧
                    ¬ FiniteDimensional ℂ (D ⟨k.1 + 1, hk⟩ - μ • 1).ker }) ∪
                (⋃ k : Fin n,
                { μ : ℂ | (∀ s : Fin n, μ ∈ rightEssentialResolvent (D s)) ∧
                    (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
                      (∑ s : Fin n, (D s - μ • 1).nullity) ∧
                    (D k - μ • 1).nullity < (D k - μ • 1).deficiency }) := by
              left
              refine Set.mem_iUnion₂.mpr ⟨k, hk_lt, ⟨?_, ⟨r₀, hr₀_ne,
                rightEssentialSpectrum_subset_rightWeylSpectrum _ hr₀_re⟩, ?_⟩⟩
              · intro s hks
                have hr₀s : r₀ < s := by
                  simp only [Fin.lt_def, k] at hks hr₀_lt ⊢; omega
                have hs_not : s ∉ badRE := fun hmem ↦ not_lt.mpr (Finset.le_max' badRE s hmem) hr₀s
                simp only [badRE, Finset.mem_filter, Finset.mem_univ, true_and] at hs_not
                exact hs_not
              · rw [hk1_eq]; exact hs₀_nfin
            rw [hemp] at hmem1
            exact hmem1
        · have hr₀_eq : r₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
          exact Or.inl (Or.inl (hr₀_eq ▸ hr₀_re))
      · rw [Finset.not_nonempty_iff_eq_empty] at hbadRE
        have h_all_rho : ∀ s : Fin n, μ ∈ rightEssentialResolvent (D s) := by
          intro s
          have hs_not : s ∉ badRE := by simp [hbadRE]
          simp only [badRE, Finset.mem_filter, Finset.mem_univ, true_and] at hs_not
          exact hs_not
        by_cases hind : (∑ s : Fin n, (D s - μ • 1).nullity) <
            (∑ s : Fin n, (D s - μ • 1).deficiency)
        · exact Or.inr hind
        · exfalso
          have h_sum_le : (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
              (∑ s : Fin n, (D s - μ • 1).nullity) := not_lt.mp hind
          have hr_gt : (D r - μ • 1).nullity < (D r - μ • 1).deficiency := by
            rw [mem_rightWeylSpectrum_iff, isRightWeyl_shiftOp_iff] at hr_rw
            have hr_R : IsRightFredholm (D r - μ • 1) := by
              have h := h_all_rho r
              rw [mem_rightEssentialResolvent_iff, isRightFredholm_shiftOp_iff] at h
              exact h
            by_contra hle
            exact hr_rw ⟨hr_R, not_lt.mp hle⟩
          have hmem2 : μ ∈ (⋃ (k : Fin n) (hk : k.1 + 1 < n),
              { μ : ℂ | (∀ s : Fin n, k < s → μ ∈ rightEssentialResolvent (D s)) ∧
                  (∃ s : Fin n, s ≠ ⟨k.1 + 1, hk⟩ ∧ μ ∈ rightWeylSpectrum (D s)) ∧
                  ¬ FiniteDimensional ℂ (D ⟨k.1 + 1, hk⟩ - μ • 1).ker }) ∪
              (⋃ k : Fin n,
              { μ : ℂ | (∀ s : Fin n, μ ∈ rightEssentialResolvent (D s)) ∧
                  (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
                    (∑ s : Fin n, (D s - μ • 1).nullity) ∧
                  (D k - μ • 1).nullity < (D k - μ • 1).deficiency }) :=
            Or.inr (Set.mem_iUnion.mpr ⟨r, ⟨h_all_rho, h_sum_le, hr_gt⟩⟩)
          rw [hemp] at hmem2
          exact hmem2
    exact Set.mem_iInter.mp hμ_inter A

end WeylUnionCriteria

end Papers.arxiv_2108_12310
