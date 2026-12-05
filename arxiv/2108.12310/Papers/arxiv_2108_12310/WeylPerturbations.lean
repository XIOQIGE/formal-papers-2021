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

public import Papers.arxiv_2108_12310.EssentialPerturbations

/-!
# Perturbations of the Left and Right Weyl Spectra of $T_n^d(A)$ (Section 4)

This module formalizes Theorems 4.1, 4.3, 4.5, and 4.7 and Corollaries 4.2, 4.4, 4.6, and 4.8 of
`arXiv:2108.12310` (Sarajlija, *"Intersections of various spectra of operator matrices"*):

- `Papers.arxiv_2108_12310.leftWeylSpectrum_iInter_upperTriangularOp` (Theorem 4.1):
  characterization of $\bigcap_{A \in \mathcal{B}_n} \sigma_{lw}(T_n^d(A))$ when
  $\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ for all $j < k$ and
  $\ker(D_k - \mu I) \prec X_j / \mathcal{R}(D_j - \mu I)$ whenever $\beta(D_j - \mu I) = \infty$.
- `Papers.arxiv_2108_12310.leftWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular`
  (Corollary 4.2): specialization to relatively regular diagonal shifts $D_i - \mu I$.
- `leftWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_deficiency` (Theorem 4.3):
  characterization under $\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ ($j < k$) and
  $\beta(D_{n-1} - \mu I) = \infty$ whenever some $\beta(D_j - \mu I) = \infty$.
- `leftWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isEmbedded`
  (Corollary 4.4): specialization of Theorem 4.3 to relatively regular diagonal shifts.
- `Papers.arxiv_2108_12310.rightWeylSpectrum_iInter_upperTriangularOp` (Theorem 4.5):
  dual characterization of $\bigcap_{A \in \mathcal{B}_n} \sigma_{rw}(T_n^d(A))$ when
  $X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ for all $k < j$ and
  $X_k / \mathcal{R}(D_k - \mu I) \prec \ker(D_j - \mu I)$ whenever $\alpha(D_j - \mu I) = \infty$.
- `Papers.arxiv_2108_12310.rightWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular`
  (Corollary 4.6): specialization of Theorem 4.5 to relatively regular diagonal shifts.
- `rightWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_nullity` (Theorem 4.7):
  dual characterization under $X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ ($k < j$)
  and $\alpha(D_0 - \mu I) = \infty$ whenever some $\alpha(D_j - \mu I) = \infty$.
- `rightWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isEmbedded`
  (Corollary 4.8): specialization of Theorem 4.7 to relatively regular diagonal shifts.
-/

@[expose] public section

namespace Papers.arxiv_2108_12310

open ContinuousLinearMap Filter Module Submodule Topology

/-! ### 1. Left Weyl Spectrum Intersections (Theorems 4.1 & 4.3, Corollaries 4.2 & 4.4) -/

section LeftWeyl

private lemma isLeftWeyl_of_isLeftFredholm_and_not_cofg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hL : IsLeftFredholm T) (hncofg : ¬ T.range.CoFG) :
    IsLeftWeyl T := by
  refine ⟨hL, ?_⟩
  rw [(T.deficiency_eq_top_iff).mpr hncofg]
  exact le_top

private lemma not_mem_leftWeylSpectrum_zeroTuple_of_sum_nullity_le
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_fin_ker : ∀ s : Fin n, FiniteDimensional ℂ (D s - μ • 1).ker)
    (h_coker_fin : ∀ s : Fin n, (D s - μ • 1).range.CoFG)
    (hsum_le : (∑ s : Fin n, (D s - μ • 1).nullity) ≤
      (∑ s : Fin n, (D s - μ • 1).deficiency)) :
    μ ∉ leftWeylSpectrum (upperTriangularOp D (fun _ _ _ ↦ 0)) := by
  let P : ∀ s : Fin n, X s →L[ℂ] X s := fun s ↦ D s - μ • 1
  have h_all_fred : ∀ s : Fin n, (P s).IsFredholm := fun s ↦
    ContinuousLinearMap.IsFredholm.of_finite_ker_coker (P s) (h_fin_ker s) (h_coker_fin s)
  have hnul_eq : ∀ s : Fin n, (P s).nullity = (finrank ℂ (P s).ker : ENat) := by
    intro s
    have hne : (P s).nullity ≠ ⊤ := ((P s).nullity_lt_top_iff.mpr (h_fin_ker s)).ne
    rw [← ENat.natCast_toNat hne, (P s).nullity_def, LinearMap.toNat_nullity_eq_finrank]
  have hdef_eq : ∀ s : Fin n,
      (P s).deficiency = (finrank ℂ (X s ⧸ (P s).range) : ENat) := by
    intro s
    have hne : (P s).deficiency ≠ ⊤ := ((P s).deficiency_lt_top_iff.mpr (h_coker_fin s)).ne
    rw [← ENat.natCast_toNat hne, (P s).deficiency_def, LinearMap.toNat_deficiency_eq_finrank]
  have hsum_nat : (∑ s : Fin n, (P s).nullity) ≤ (∑ s : Fin n, (P s).deficiency) := hsum_le
  simp only [hnul_eq, hdef_eq, ← Nat.cast_sum, Nat.cast_le] at hsum_nat
  have hidx_sum_le : (∑ s : Fin n, (P s).index) ≤ 0 := by
    have hidx_s : ∀ s : Fin n,
        (P s).index = (finrank ℂ (P s).ker : ℤ) - (finrank ℂ (X s ⧸ (P s).range) : ℤ) := by
      intro s
      have : FiniteDimensional ℂ (P s).ker := h_fin_ker s
      have : FiniteDimensional ℂ (X s ⧸ (P s).range) := h_coker_fin s
      rw [(P s).index_def, LinearMap.index_eq_finrank_sub]
    simp only [hidx_s, Finset.sum_sub_distrib, ← Nat.cast_sum]
    omega
  let zeroTuple : UpperTriangularTuple X := fun _ _ _ ↦ 0
  obtain ⟨hP_fred, hP_idx⟩ :=
    isFredholm_upperTriangularOp_and_index_eq_sum P zeroTuple h_all_fred
  have hshift_eq : shiftOp (upperTriangularOp D zeroTuple) μ =
      -(upperTriangularOp P zeroTuple) := by
    ext x i; simp [zeroTuple, P, shiftOp_apply, upperTriangularOp_apply]
  have h0_fred : (shiftOp (upperTriangularOp D zeroTuple) μ).IsFredholm := by
    rw [hshift_eq]; exact hP_fred.neg
  have h0_idx : (shiftOp (upperTriangularOp D zeroTuple) μ).index ≤ 0 := by
    rw [hshift_eq, ContinuousLinearMap.index_neg, hP_idx]
    exact hidx_sum_le
  rw [mem_leftWeylSpectrum_iff, isLeftWeyl_iff_extendedIndex_le_zero,
    extendedIndex_of_isFredholm h0_fred, EReal.coe_nonpos, Int.cast_nonpos]
  exact fun h ↦ h ⟨(isLeftFredholm_iff_isUpperSemiFredholm _).mpr h0_fred.isUpperSemiFredholm,
    h0_idx⟩

/-- Unconditional lower bound (`⊇` direction) for Theorems 4.1 and 4.3:
$\sigma_{le}(D_0) \cup \bigcup_{k > 0} \Delta_k \cup \Delta_{n+1} \subseteq
\bigcap_{A \in \mathcal{B}_n} \sigma_{lw}(T_n^d(A))$. -/
theorem leftWeylSpectrum_lowerBound_subset
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) :
    leftEssentialSpectrum (D ⟨0, hn⟩) ∪
      (⋃ (k : Fin n) (_ : 0 < k.1),
        { μ ∈ leftEssentialSpectrum (D k) |
          ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
      { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                  (∑ s : Fin n, (D s - μ • 1).nullity) } ⊆
      ⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A) := by
  intro μ hμ
  rw [Set.mem_iInter]
  intro A
  rcases hμ with h_le | h_ind
  · exact leftEssentialSpectrum_subset_leftWeylSpectrum _
      (Set.mem_iInter.mp (leftEssentialSpectrum_lowerBound_subset hn D h_le) A)
  · by_cases h_any_le : ∃ i : Fin n, μ ∈ leftEssentialSpectrum (D i)
    · classical
      let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ μ ∈ leftEssentialSpectrum (D k)
      have hbad : bad.Nonempty := by
        obtain ⟨i, hi⟩ := h_any_le
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let k₀ : Fin n := bad.min' hbad
      have hk₀_le : μ ∈ leftEssentialSpectrum (D k₀) :=
        (Finset.mem_filter.mp (Finset.min'_mem bad hbad)).2
      have h_in_ess_lb : μ ∈ leftEssentialSpectrum (D ⟨0, hn⟩) ∪
          (⋃ (k : Fin n) (_ : 0 < k.1),
            { μ ∈ leftEssentialSpectrum (D k) |
              ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) := by
        by_cases hk₀0 : k₀.1 = 0
        · left
          have hk₀_eq : k₀ = ⟨0, hn⟩ := Fin.ext hk₀0
          exact hk₀_eq ▸ hk₀_le
        · right
          simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
          refine ⟨k₀, Nat.pos_of_ne_zero hk₀0, hk₀_le, fun s _ ↦ ?_⟩
          have hsum_lt : ∑ j : Fin n, (D j - μ • 1).deficiency < ⊤ :=
            lt_of_lt_of_le h_ind le_top
          have hle : (D s - μ • 1).deficiency ≤ ∑ j : Fin n, (D j - μ • 1).deficiency :=
            Finset.single_le_sum (f := fun j : Fin n ↦ (D j - μ • 1).deficiency)
              (fun _ _ ↦ bot_le) (Finset.mem_univ s)
          exact ((D s - μ • 1).deficiency_lt_top_iff).mp (lt_of_le_of_lt hle hsum_lt)
      exact leftEssentialSpectrum_subset_leftWeylSpectrum _
        (Set.mem_iInter.mp (leftEssentialSpectrum_lowerBound_subset hn D h_in_ess_lb) A)
    · push Not at h_any_le
      exact mem_leftWeylSpectrum_upperTriangularOp_of_sum_deficiency_lt_sum_nullity
        D μ h_any_le h_ind A

/-- General form of Theorem 4.1 assuming each $\ker(D_k - \mu I)$ admits a left-invertible
operator into $X_j / \mathcal{R}(D_j - \mu I)$, with infinite-codimensional range whenever
$\beta(D_j - \mu I) = \infty$. -/
theorem leftWeylSpectrum_iInter_upperTriangularOp_of_exists_infiniteCodim_leftInv
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_left : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      ∃ J : (D k - μ • 1).ker →L[ℂ] (X j ⧸ (D j - μ • 1).range), J.HasLeftInverse)
    (h_emb_inf : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      ¬ (D j - μ • 1).range.CoFG →
        ∃ J : (D k - μ • 1).ker →L[ℂ] (X j ⧸ (D j - μ • 1).range),
          J.HasLeftInverse ∧ ¬ J.range.CoFG) :
    (⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                    (∑ s : Fin n, (D s - μ • 1).nullity) } := by
  classical
  refine Set.Subset.antisymm ?_ (leftWeylSpectrum_lowerBound_subset hn D)
  intro μ hμ_inter
  rw [Set.mem_iInter] at hμ_inter
  by_contra h_not
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_not
  push Not at h_not
  obtain ⟨⟨h_not_le0, h_not_mid⟩, h_not_ind⟩ := h_not
  choose J hJ_left using fun (i : Fin n) (hi : i.1 + 1 < n) ↦
    h_left i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ
  let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ μ ∈ leftEssentialSpectrum (D k)
  by_cases hbad : bad.Nonempty
  · let k₀ : Fin n := bad.min' hbad
    have hk₀_mem : k₀ ∈ bad := Finset.min'_mem bad hbad
    have hk₀_le : μ ∈ leftEssentialSpectrum (D k₀) := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_pos : 0 < k₀.1 := by
      by_contra hk₀0
      have hk₀_eq : k₀ = ⟨0, hn⟩ := by ext; dsimp; omega
      exact h_not_le0 (hk₀_eq ▸ hk₀_le)
    obtain ⟨s₀, hs₀_lt, hs₀_ncofg⟩ := h_not_mid k₀ hk₀_pos hk₀_le
    have h_ker_fin : ∀ i : Fin n, i ≤ s₀ → FiniteDimensional ℂ (D i - μ • 1).ker := by
      intro i his₀
      have hik₀ : i < k₀ := lt_of_le_of_lt his₀ hs₀_lt
      have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.min'_le bad i hmem) hik₀
      have hiL : IsLeftFredholm (D i - μ • 1) := by
        by_contra hnL
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hnL⟩)
      exact ((isLeftFredholm_iff _).mp hiL).1
    have hs₀_lt_n : s₀.1 + 1 < n := by
      have := k₀.2; have : s₀.1 < k₀.1 := Fin.lt_def.mp hs₀_lt; omega
    obtain ⟨J₀, hJ₀_left, hJ₀_inf⟩ :=
      h_emb_inf s₀ ⟨s₀.1 + 1, hs₀_lt_n⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ hs₀_ncofg
    let J' : ∀ (i : Fin n) (hi : i.1 + 1 < n), s₀ ≤ i →
        (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range) :=
      fun i hi _ ↦ if h : i = s₀ then h ▸ J₀ else J i hi
    have hJ'_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hsi : s₀ ≤ i),
        (J' i hi hsi).HasLeftInverse := by
      intro i hi _
      dsimp only [J']
      split_ifs with h
      · subst h; exact hJ₀_left
      · exact hJ_left i hi
    have hJ'₀_inf : ¬ (J' s₀ hs₀_lt_n le_rfl).range.CoFG := by
      have heq : J' s₀ hs₀_lt_n le_rfl = J₀ := dite_eq_left rfl
      rw [heq]; exact hJ₀_inf
    obtain ⟨A, hAL, hA_inf⟩ := exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) s₀
      h_ker_fin J' hJ'_left
    have hA_ncofg : ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG :=
      hA_inf (Or.inl ⟨s₀, hs₀_lt_n, le_rfl, hJ'₀_inf⟩)
    have hμA := hμ_inter A
    rw [mem_leftWeylSpectrum_iff] at hμA
    exact hμA (isLeftWeyl_of_isLeftFredholm_and_not_cofg hAL hA_ncofg)
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    have h_all_L : ∀ i : Fin n, IsLeftFredholm (D i - μ • 1) := by
      intro i
      have hi_not_bad : i ∉ bad := by simp [hbad]
      by_contra hnL
      exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        by rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hnL⟩)
    have h_ker_fin : ∀ i : Fin n, FiniteDimensional ℂ (D i - μ • 1).ker :=
      fun i ↦ ((isLeftFredholm_iff _).mp (h_all_L i)).1
    by_cases h_any_ncofg : ∃ k : Fin n, ¬ (D k - μ • 1).range.CoFG
    · by_cases h_lt_ncofg : ∃ k : Fin n, k.1 + 1 < n ∧ ¬ (D k - μ • 1).range.CoFG
      · obtain ⟨k₀, hk₀_lt, hk₀_ncofg⟩ := h_lt_ncofg
        obtain ⟨J₀, hJ₀_left, hJ₀_inf⟩ :=
          h_emb_inf k₀ ⟨k₀.1 + 1, hk₀_lt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ hk₀_ncofg
        let J' : ∀ (i : Fin n) (hi : i.1 + 1 < n), k₀ ≤ i →
            (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range) :=
          fun i hi _ ↦ if h : i = k₀ then h ▸ J₀ else J i hi
        have hJ'_left : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hki : k₀ ≤ i),
            (J' i hi hki).HasLeftInverse := by
          intro i hi _
          dsimp only [J']
          split_ifs with h
          · subst h; exact hJ₀_left
          · exact hJ_left i hi
        have hJ'₀_inf : ¬ (J' k₀ hk₀_lt le_rfl).range.CoFG := by
          have heq : J' k₀ hk₀_lt le_rfl = J₀ := dite_eq_left rfl
          rw [heq]; exact hJ₀_inf
        obtain ⟨A, hAL, hA_inf⟩ := exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) k₀
          (fun i _ ↦ h_ker_fin i) J' hJ'_left
        have hA_ncofg : ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG :=
          hA_inf (Or.inl ⟨k₀, hk₀_lt, le_rfl, hJ'₀_inf⟩)
        have hμA := hμ_inter A
        rw [mem_leftWeylSpectrum_iff] at hμA
        exact hμA (isLeftWeyl_of_isLeftFredholm_and_not_cofg hAL hA_ncofg)
      · push Not at h_lt_ncofg
        let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        have h_last_ncofg : ¬ (D lastIdx - μ • 1).range.CoFG := by
          obtain ⟨k, hk_ncofg⟩ := h_any_ncofg
          by_cases hk_lt : k.1 + 1 < n
          · exact absurd (h_lt_ncofg k hk_lt) hk_ncofg
          · have hkeq : k = lastIdx := by ext; simp [lastIdx]; omega
            exact hkeq ▸ hk_ncofg
        obtain ⟨A, hAL, hA_inf⟩ := exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) lastIdx
          (fun i _ ↦ h_ker_fin i) (fun i hi _ ↦ J i hi) (fun i hi _ ↦ hJ_left i hi)
        have hA_ncofg : ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG :=
          hA_inf (Or.inr h_last_ncofg)
        have hμA := hμ_inter A
        rw [mem_leftWeylSpectrum_iff] at hμA
        exact hμA (isLeftWeyl_of_isLeftFredholm_and_not_cofg hAL hA_ncofg)
    · push Not at h_any_ncofg
      exact not_mem_leftWeylSpectrum_zeroTuple_of_sum_nullity_le D μ
        h_ker_fin h_any_ncofg h_not_ind (hμ_inter _)

/-- **Theorem 4.1**: Let $D_i \in \mathcal{B}(X_i)$ ($i = 0, \dots, n-1$)
satisfy the complements condition for all $\mu \in \mathbb{C}$, suppose
$\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ for all $j < k$ and $\mu \in \mathbb{C}$,
and suppose $\ker(D_k - \mu I) \prec X_j / \mathcal{R}(D_j - \mu I)$ whenever $j < k$ and
$\beta(D_j - \mu I) = \infty$. Then
$$\bigcap_{A \in \mathcal{B}_n} \sigma_{lw}(T_n^d(A)) =
  \sigma_{le}(D_0) \cup \left(\bigcup_{k=1}^{n-1} \Delta_k\right) \cup \Delta_{n+1},$$
where $\Delta_k = \{ \mu \in \sigma_{le}(D_k) : \sum_{s < k} \beta(D_s - \mu I) < \infty \}$
and $\Delta_{n+1} = \{ \mu \in \mathbb{C} : \sum_{s=0}^{n-1} \beta(D_s - \mu I) <
\sum_{s=0}^{n-1} \alpha(D_s - \mu I) \}$. -/
theorem leftWeylSpectrum_iInter_upperTriangularOp
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range))
    (h_ess : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      ¬ (D j - μ • 1).range.CoFG →
        IsEssentiallyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                    (∑ s : Fin n, (D s - μ • 1).nullity) } :=
  leftWeylSpectrum_iInter_upperTriangularOp_of_exists_infiniteCodim_leftInv hn D h_comp
    (fun j k hjk μ ↦ isEmbedded_iff.mp (h_emb j k hjk μ))
    fun j k hjk μ hj_ncofg ↦
      let ⟨hE, hJinf⟩ := h_ess j k hjk μ hj_ncofg
      let ⟨J, hJL⟩ := isEmbedded_iff.mp hE
      ⟨J, hJL, hJinf J⟩

/-- **Corollary 4.2**: Specialization of Theorem 4.1 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem leftWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range))
    (h_ess : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      ¬ (D j - μ • 1).range.CoFG →
        IsEssentiallyEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range)) :
    (⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                    (∑ s : Fin n, (D s - μ • 1).nullity) } :=
  leftWeylSpectrum_iInter_upperTriangularOp hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb h_ess

/-- **Theorem 4.3**: Let $D_i \in \mathcal{B}(X_i)$ ($i = 0, \dots, n-1$)
satisfy the complements condition for all $\mu \in \mathbb{C}$, suppose
$\ker(D_k - \mu I) \preceq X_j / \mathcal{R}(D_j - \mu I)$ for all $j < k$ and $\mu \in \mathbb{C}$,
and suppose $\beta(D_{n-1} - \mu I) = \infty$ whenever some $\beta(D_j - \mu I) = \infty$. Then
$\bigcap_{A \in \mathcal{B}_n} \sigma_{lw}(T_n^d(A))$ equals the same formula as in
Theorem 4.1. -/
theorem leftWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_deficiency
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range))
    (h_inf_last : ∀ μ : ℂ,
      (∃ j : Fin n, ¬ (D j - μ • 1).range.CoFG) →
        ¬ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).range.CoFG) :
    (⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                    (∑ s : Fin n, (D s - μ • 1).nullity) } := by
  classical
  refine Set.Subset.antisymm ?_ (leftWeylSpectrum_lowerBound_subset hn D)
  intro μ hμ_inter
  rw [Set.mem_iInter] at hμ_inter
  by_contra h_not
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_not
  push Not at h_not
  obtain ⟨⟨h_not_le0, h_not_mid⟩, h_not_ind⟩ := h_not
  choose J hJ_left using fun (i : Fin n) (hi : i.1 + 1 < n) ↦
    isEmbedded_iff.mp (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
  let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ μ ∈ leftEssentialSpectrum (D k)
  by_cases hbad : bad.Nonempty
  · let k₀ : Fin n := bad.min' hbad
    have hk₀_mem : k₀ ∈ bad := Finset.min'_mem bad hbad
    have hk₀_le : μ ∈ leftEssentialSpectrum (D k₀) := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_pos : 0 < k₀.1 := by
      by_contra hk₀0
      have hk₀_eq : k₀ = ⟨0, hn⟩ := by ext; dsimp; omega
      exact h_not_le0 (hk₀_eq ▸ hk₀_le)
    obtain ⟨s₀, hs₀_lt, hs₀_ncofg⟩ := h_not_mid k₀ hk₀_pos hk₀_le
    have h_ker_fin : ∀ i : Fin n, i ≤ s₀ → FiniteDimensional ℂ (D i - μ • 1).ker := by
      intro i his₀
      have hik₀ : i < k₀ := lt_of_le_of_lt his₀ hs₀_lt
      have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.min'_le bad i hmem) hik₀
      have hiL : IsLeftFredholm (D i - μ • 1) := by
        by_contra hnL
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hnL⟩)
      exact ((isLeftFredholm_iff _).mp hiL).1
    obtain ⟨A, hAL, hA_inf⟩ := exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) s₀
      h_ker_fin (fun i hi _ ↦ J i hi) (fun i hi _ ↦ hJ_left i hi)
    have hA_ncofg : ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG :=
      hA_inf (Or.inr (h_inf_last μ ⟨s₀, hs₀_ncofg⟩))
    have hμA := hμ_inter A
    rw [mem_leftWeylSpectrum_iff] at hμA
    exact hμA (isLeftWeyl_of_isLeftFredholm_and_not_cofg hAL hA_ncofg)
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have h_ker_all : ∀ i : Fin n, FiniteDimensional ℂ (D i - μ • 1).ker := by
      intro i
      have hi_not_bad : i ∉ bad := by simp [hbad]
      have hiL : IsLeftFredholm (D i - μ • 1) := by
        by_contra hnL
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]; exact hnL⟩)
      exact ((isLeftFredholm_iff _).mp hiL).1
    by_cases h_any_ncofg : ∃ j : Fin n, ¬ (D j - μ • 1).range.CoFG
    · obtain ⟨A, hAL, hA_inf⟩ := exists_isLeftFredholm_chain hn D μ (fun i ↦ h_comp i μ) lastIdx
        (fun i _ ↦ h_ker_all i) (fun i hi _ ↦ J i hi) (fun i hi _ ↦ hJ_left i hi)
      have hA_ncofg : ¬ (shiftOp (upperTriangularOp D A) μ).range.CoFG :=
        hA_inf (Or.inr (h_inf_last μ h_any_ncofg))
      have hμA := hμ_inter A
      rw [mem_leftWeylSpectrum_iff] at hμA
      exact hμA (isLeftWeyl_of_isLeftFredholm_and_not_cofg hAL hA_ncofg)
    · push Not at h_any_ncofg
      exact not_mem_leftWeylSpectrum_zeroTuple_of_sum_nullity_le D μ
        h_ker_all h_any_ncofg h_not_ind (hμ_inter _)

/-- **Corollary 4.4**: Specialization of Theorem 4.3 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem leftWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isEmbedded
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (j k : Fin n), j < k → ∀ μ : ℂ,
      IsEmbedded (D k - μ • 1).ker (X j ⧸ (D j - μ • 1).range))
    (h_inf_last : ∀ μ : ℂ,
      (∃ j : Fin n, ¬ (D j - μ • 1).range.CoFG) →
        ¬ (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ - μ • 1).range.CoFG) :
    (⋂ A : UpperTriangularTuple X, leftWeylSpectrum (upperTriangularOp D A)) =
      leftEssentialSpectrum (D ⟨0, hn⟩) ∪
        (⋃ (k : Fin n) (_ : 0 < k.1),
          { μ ∈ leftEssentialSpectrum (D k) |
            ∀ s : Fin n, s < k → (D s - μ • 1).range.CoFG }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).deficiency) <
                    (∑ s : Fin n, (D s - μ • 1).nullity) } :=
  leftWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_deficiency hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb h_inf_last

end LeftWeyl

/-! ### 2. Right Weyl Spectrum Intersections (Theorems 4.5 & 4.7, Corollaries 4.6 & 4.8) -/

section RightWeyl

private lemma isRightWeyl_of_isRightFredholm_and_not_fin_ker
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : E →L[ℂ] E} (hR : IsRightFredholm T) (hnfin : ¬ FiniteDimensional ℂ T.ker) :
    IsRightWeyl T := by
  refine ⟨hR, ?_⟩
  rw [(T.nullity_eq_top_iff).mpr hnfin]
  exact le_top

private lemma not_finiteDimensional_ker_of_hasLeftInverse_not_cofg
    {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    {J : E →L[ℂ] F} {G : F →L[ℂ] E}
    (hGJ : Function.LeftInverse G J) (hJinf : ¬ J.range.CoFG) :
    ¬ FiniteDimensional ℂ G.ker := by
  intro hfin
  let φ₀ : F →ₗ[ℂ] G.ker :=
    { toFun := fun y ↦ ⟨y - J (G y), by
        rw [LinearMap.mem_ker, coe_coe, map_sub, hGJ (G y), sub_self]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (by simp [map_add]; abel)
      map_smul' := fun c y ↦ Subtype.ext (by simp [map_smul, smul_sub]) }
  have hle : J.range ≤ LinearMap.ker φ₀ := by
    rintro _ ⟨e, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change J e - J (G (J e)) = 0
    rw [hGJ e, sub_self]
  let φ : (F ⧸ J.range) →ₗ[ℂ] G.ker := Submodule.liftQ J.range φ₀ hle
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective J.range q
    rw [Submodule.Quotient.mk_eq_zero]
    have hy : y - J (G y) = 0 := congrArg Subtype.val hq
    exact ⟨G y, (sub_eq_zero.mp hy).symm⟩
  exact hJinf (FiniteDimensional.of_injective φ hinj)

private noncomputable def castKer
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (P : ∀ i : Fin n, X i →L[ℂ] X i) {j j' : Fin n} (h : j = j') :
    (P j).ker ≃ₗ[ℂ] (P j').ker := by
  subst h
  exact LinearEquiv.refl ℂ _

private lemma castKer_symm_apply
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (P : ∀ i : Fin n, X i →L[ℂ] X i) {j j' : Fin n} (h : j = j') (u : (P j).ker) :
    castKer P h.symm (castKer P h u) = u := by
  subst h
  rfl

private lemma blockEntry_castKer
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (P : ∀ i : Fin n, X i →L[ℂ] X i)
    (M : ∀ i : Fin n, Submodule ℂ (X i))
    (R' : ∀ i : Fin n, Submodule ℂ (X i))
    (hM : ∀ i : Fin n, (P i).ker.IsTopCompl (M i))
    (hR' : ∀ i : Fin n, (P i).range.IsTopCompl (R' i))
    {i j j' : Fin n} (h : j = j')
    (K : (P j').ker →L[ℂ] R' i) (u : (P j).ker) :
    blockEntry (hM j) (hR' i) (h ▸ K) (u : X j) = (K (castKer P h u) : X i) := by
  subst h
  exact blockEntry_of_mem_ker (hM j) (hR' i) K u

private lemma exists_isRightFredholm_chain_with_ker
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (k : Fin n)
    (h_coker_fin : ∀ i : Fin n, k ≤ i → (D i - μ • 1).range.CoFG)
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      i < k → (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hik : i < k), (G i hi hik).HasRightInverse) :
    ∃ A : UpperTriangularTuple X,
      IsRightFredholm (shiftOp (upperTriangularOp D A) μ) ∧
      (¬ FiniteDimensional ℂ (D ⟨0, hn⟩ - μ • 1).ker →
        ¬ FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) μ).ker) ∧
      (∀ (hk0 : 0 < k.1),
        ¬ FiniteDimensional ℂ
            (G ⟨k.1 - 1, by omega⟩ (by dsimp; omega) (Fin.lt_def.mpr (by dsimp; omega))).ker →
          ¬ FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) μ).ker) := by
  let P : ∀ i : Fin n, X i →L[ℂ] X i := fun i ↦ D i - μ • 1
  choose M hM using fun i : Fin n ↦ (h_comp i).1.exists_isTopCompl
  choose R' hR' using fun i : Fin n ↦ (h_comp i).2.2.exists_isTopCompl
  let qR : ∀ i : Fin n, R' i ≃L[ℂ] (X i ⧸ (P i).range) := fun i ↦
    have : IsClosed ((P i).range : Set (X i)) := (h_comp i).2.1
    ((P i).range.quotientEquivOfIsTopCompl (R' i) (hR' i)).symm
  let G' : ∀ (i : Fin n) (hi : i.1 + 1 < n), i < k → (P ⟨i.1 + 1, hi⟩).ker →L[ℂ] R' i :=
    fun i hi hik ↦ (qR i).symm.toContinuousLinearMap.comp (G i hi hik)
  have hG'_right : ∀ (i : Fin n) (hi : i.1 + 1 < n) (hik : i < k),
      (G' i hi hik).HasRightInverse := by
    intro i hi hik
    obtain ⟨R, hR⟩ := hG_right i hi hik
    refine ⟨R.comp (qR i).toContinuousLinearMap, fun r' ↦ ?_⟩
    apply (qR i).injective
    change qR i ((qR i).symm (G i hi hik (R (qR i r')))) = qR i r'
    rw [(qR i).apply_symm_apply, hR]
  let A : UpperTriangularTuple X := fun i j hij ↦
    if hj_succ : j.1 = i.1 + 1 then
      if hik : i < k then
        have hi : i.1 + 1 < n := hj_succ ▸ j.2
        have hj_eq : j = ⟨i.1 + 1, hi⟩ := Fin.ext hj_succ
        blockEntry (hM j) (hR' i) (hj_eq ▸ G' i hi hik)
      else 0
    else 0
  have hshift : shiftOp (upperTriangularOp D A) μ = -(upperTriangularOp P A) := by
    ext x i; simp [P, shiftOp_apply, upperTriangularOp_apply]; abel
  have hker_eq : (shiftOp (upperTriangularOp D A) μ).ker = (upperTriangularOp P A).ker := by
    rw [hshift]
    ext x
    simp [LinearMap.mem_ker]
  have hrange_eq : (shiftOp (upperTriangularOp D A) μ).range = (upperTriangularOp P A).range := by
    rw [hshift]; ext y; simp only [LinearMap.mem_range, coe_coe, neg_apply]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩,
      fun ⟨x, hx⟩ ↦ ⟨-x, by simp [map_neg, hx]⟩⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · rw [isRightFredholm_iff, hrange_eq]
    let S : ∀ i : Fin n, Submodule ℂ (X i) := fun i ↦ if i < k then ⊤ else (P i).range
    have hpi_le : Submodule.pi Set.univ S ≤ (upperTriangularOp P A).range := by
      intro y hy
      rw [Submodule.mem_pi] at hy
      have hy' : ∀ i : Fin n, y i ∈ S i := fun i ↦ hy i (Set.mem_univ i)
      have hsplit : ∀ i : Fin n, ∃ (p : X i) (r' : R' i),
          p ∈ (P i).range ∧ (i < k → p + (r' : X i) = y i) ∧ (¬ i < k → p = y i) := by
        intro i
        by_cases hik : i < k
        · have hyi : y i ∈ (P i).range ⊔ R' i := by
            rw [(hR' i).isCompl.sup_eq_top]; exact Submodule.mem_top
          obtain ⟨p, hp, r, hr, hpr⟩ := Submodule.mem_sup.mp hyi
          exact ⟨p, ⟨r, hr⟩, hp, fun _ ↦ hpr, fun hnk ↦ absurd hik hnk⟩
        · have hyi : y i ∈ (P i).range := by simpa [S, hik] using hy' i
          exact ⟨y i, 0, hyi, fun hik' ↦ absurd hik' hik, fun _ ↦ rfl⟩
      let p : ∀ i : Fin n, X i := fun i ↦ (hsplit i).choose
      let r' : ∀ i : Fin n, R' i := fun i ↦ (hsplit i).choose_spec.choose
      have hp : ∀ i : Fin n, p i ∈ (P i).range :=
        fun i ↦ (hsplit i).choose_spec.choose_spec.1
      have h_lt : ∀ i : Fin n, i < k → p i + (r' i : X i) = y i :=
        fun i ↦ (hsplit i).choose_spec.choose_spec.2.1
      have h_ge : ∀ i : Fin n, ¬ i < k → p i = y i :=
        fun i ↦ (hsplit i).choose_spec.choose_spec.2.2
      let k_coord_aux : ∀ (m : ℕ) (hm : m < n), (P ⟨m, hm⟩).ker :=
        Nat.rec (motive := fun m ↦ ∀ (hm : m < n), (P ⟨m, hm⟩).ker)
          (fun _ ↦ 0)
          (fun m _ hm ↦
            let prev : Fin n := ⟨m, Nat.lt_trans (Nat.lt_succ_self m) hm⟩
            if hmk : prev < k then
              Classical.choose (hG'_right prev hm hmk) (r' prev)
            else 0)
      let k_coord : ∀ j : Fin n, (P j).ker := fun j ↦ k_coord_aux j.1 j.2
      have hp_mem : ∀ i : Fin n, ∃ x : X i, P i x = p i := fun i ↦ hp i
      let m_coord : ∀ i : Fin n, M i := fun i ↦
        (M i).projectionOntoL (P i).ker (hM i).symm (Classical.choose (hp_mem i))
      have hm_spec : ∀ i : Fin n, P i (m_coord i : X i) = p i := by
        intro i
        have hdecomp :=
          Submodule.projectionL_add_projectionL_eq_self (hM i).symm (Classical.choose (hp_mem i))
        have hker0 :
            P i ((P i).ker.projectionOntoL (M i) (hM i) (Classical.choose (hp_mem i)) : X i) = 0 :=
          ((P i).ker.projectionOntoL (M i) (hM i) (Classical.choose (hp_mem i))).2
        calc P i (m_coord i : X i)
            = P i (m_coord i : X i) +
                P i ((P i).ker.projectionOntoL (M i) (hM i)
                  (Classical.choose (hp_mem i)) : X i) := by rw [hker0, add_zero]
          _ = P i (Classical.choose (hp_mem i)) := by
              rw [← map_add]
              change P i ((M i).projectionL (D i - μ • 1).ker (hM i).symm
                (Classical.choose (hp_mem i)) +
                (D i - μ • 1).ker.projectionL (M i) (hM i) (Classical.choose (hp_mem i))) = _
              rw [hdecomp]
          _ = p i := Classical.choose_spec (hp_mem i)
      have hproj_coord : ∀ j : Fin n,
          (D j - μ • 1).ker.projectionOntoL (M j) (hM j)
            ((k_coord j : X j) + (m_coord j : X j)) = k_coord j := by
        intro j
        change (P j).ker.projectionOntoL (M j) (hM j)
          ((k_coord j : X j) + (m_coord j : X j)) = k_coord j
        rw [map_add, Submodule.projectionOntoL_apply_left (hM j),
          Submodule.projectionOntoL_apply_right (hM j), add_zero]
      refine ⟨fun j ↦ (k_coord j : X j) + (m_coord j : X j), funext fun i ↦ ?_⟩
      have hk0 : P i (k_coord i : X i) = 0 := (k_coord i).2
      change (upperTriangularOp P A) (fun j ↦ (k_coord j : X j) + (m_coord j : X j)) i = y i
      rw [upperTriangularOp_apply, map_add, hk0, zero_add, hm_spec i]
      by_cases hik : i < k
      · have hi : i.1 + 1 < n := by have := k.2; have : i.1 < k.1 := Fin.lt_def.mp hik; omega
        have hsum_single :
            (∑ j : Fin n, if h : i < j then
              A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) =
              A i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
                ((k_coord ⟨i.1 + 1, hi⟩ : X _) + (m_coord ⟨i.1 + 1, hi⟩ : X _)) := by
          rw [Finset.sum_eq_single ⟨i.1 + 1, hi⟩]
          · simp [Fin.lt_def]
          · intro j _ hjne
            split_ifs with hij
            · have hj_ne : j.1 ≠ i.1 + 1 := Fin.val_ne_of_ne hjne
              simp [A, dite_eq_right hj_ne]
            · rfl
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hsum_single]
        have hk_next : k_coord ⟨i.1 + 1, hi⟩ =
            Classical.choose (hG'_right i hi hik) (r' i) := by
          simp only [k_coord, k_coord_aux]
          have hprev_eq : (⟨(i.1 + 1) - 1,
              Nat.lt_trans (Nat.sub_lt (Nat.succ_pos i.1) Nat.one_pos) hi⟩ : Fin n) = i :=
            Fin.ext (Nat.add_sub_cancel i.1 1)
          generalize hprev : (⟨(i.1 + 1) - 1,
              Nat.lt_trans (Nat.sub_lt (Nat.succ_pos i.1) Nat.one_pos) hi⟩ : Fin n) = prev
              at hprev_eq ⊢
          subst hprev_eq
          simp [dite_eq_left hik]
        simp only [A, dite_true, dite_eq_left hik, blockEntry_apply, hproj_coord]
        rw [hk_next]
        have hright_spec := Classical.choose_spec (hG'_right i hi hik) (r' i)
        rw [hright_spec, h_lt i hik]
      · have hsum0 :
            (∑ j : Fin n, if h : i < j then
              A i j h ((k_coord j : X j) + (m_coord j : X j)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs with hij
          · by_cases hj_succ : j.1 = i.1 + 1
            · simp [A, dite_eq_left hj_succ, dite_eq_right hik]
            · simp [A, dite_eq_right hj_succ]
          · rfl
        rw [hsum0, add_zero, h_ge i hik]
    have hS_cofg : ∀ i : Fin n, (S i).CoFG := by
      intro i
      by_cases hik : i < k
      · have htop : S i = ⊤ := ite_eq_left hik
        have : Subsingleton (X i ⧸ S i) := Submodule.Quotient.subsingleton_iff.mpr htop
        infer_instance
      · have hbot : S i = (D i - μ • 1).range := ite_eq_right hik
        rw [hbot]
        exact h_coker_fin i (not_lt.mp hik)
    let qPi : (∀ i : Fin n, X i) →ₗ[ℂ] (∀ i : Fin n, X i ⧸ S i) :=
      LinearMap.pi fun i ↦ (S i).mkQ.comp (LinearMap.proj i)
    have hqPi_ker : LinearMap.ker qPi = Submodule.pi Set.univ S := by
      ext x; simp [qPi, LinearMap.mem_ker, Submodule.mem_pi, funext_iff]
    have hpi_cofg : (Submodule.pi Set.univ S).CoFG := by
      unfold Submodule.CoFG
      rw [← hqPi_ker]
      exact FiniteDimensional.of_injective
        ((LinearMap.range qPi).subtype.comp (LinearMap.quotKerEquivRange qPi).toLinearMap)
        ((Submodule.subtype_injective _).comp (LinearMap.quotKerEquivRange qPi).injective)
    exact Module.Finite.of_surjective (Submodule.factor hpi_le) (Submodule.factor_surjective hpi_le)
  · intro hnfin0 hfinA
    rw [hker_eq] at hfinA
    let emb0 : (P ⟨0, hn⟩).ker →ₗ[ℂ] (upperTriangularOp P A).ker :=
      { toFun := fun v ↦ ⟨Pi.single ⟨0, hn⟩ (v : X ⟨0, hn⟩), by
          rw [LinearMap.mem_ker]
          ext i
          simp only [coe_coe, upperTriangularOp_apply, Pi.zero_apply]
          by_cases hi0 : i = ⟨0, hn⟩
          · subst hi0
            have hv0 : P ⟨0, hn⟩ (v : X ⟨0, hn⟩) = 0 := v.2
            have hsum0 : (∑ j : Fin n, if h : (⟨0, hn⟩ : Fin n) < j then
                A ⟨0, hn⟩ j h (Pi.single (⟨0, hn⟩ : Fin n) (v : X ⟨0, hn⟩) j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with h0j
              · have hne : j ≠ ⟨0, hn⟩ := ne_of_gt h0j
                simp [Pi.single_eq_of_ne hne]
              · rfl
            simp [hv0, hsum0]
          · have hsum0 : (∑ j : Fin n, if h : i < j then
                A i j h (Pi.single (⟨0, hn⟩ : Fin n) (v : X ⟨0, hn⟩) j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · have hne : j ≠ ⟨0, hn⟩ := by
                  intro h; subst h; exact Nat.not_lt_zero i.1 hij
                simp [Pi.single_eq_of_ne hne]
              · rfl
            simp [Pi.single_eq_of_ne hi0, hsum0]⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [Pi.single_add])
        map_smul' := fun c v ↦ Subtype.ext (by simp [Pi.single_smul]) }
    have hinj0 : Function.Injective emb0 := by
      intro u v huv
      have h1 := congrFun (congrArg Subtype.val huv) ⟨0, hn⟩
      simp only [emb0, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at h1
      exact Subtype.ext h1
    exact hnfin0 (FiniteDimensional.of_injective emb0 hinj0)
  · intro hk0 hnfink hfinA
    rw [hker_eq] at hfinA
    let k1 : Fin n := ⟨k.1 - 1, by omega⟩
    have hk1_hi : k1.1 + 1 < n := by dsimp [k1]; omega
    have hk1_lt : k1 < k := Fin.lt_def.mpr (by dsimp [k1]; omega)
    have hk1_succ : k = ⟨k1.1 + 1, hk1_hi⟩ := by ext; dsimp [k1]; omega
    let toPk : (G k1 hk1_hi hk1_lt).ker →ₗ[ℂ] (P k).ker :=
      { toFun := fun v ↦ castKer P hk1_succ.symm (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker)
        map_add' := fun _ _ ↦ (castKer P hk1_succ.symm).map_add _ _
        map_smul' := fun c _ ↦ (castKer P hk1_succ.symm).map_smul c _ }
    let embk : (G k1 hk1_hi hk1_lt).ker →ₗ[ℂ] (upperTriangularOp P A).ker :=
      { toFun := fun v ↦ ⟨Pi.single k ((toPk v : (P k).ker) : X k), by
          rw [LinearMap.mem_ker]
          ext i
          simp only [coe_coe, upperTriangularOp_apply, Pi.zero_apply]
          by_cases hik : i = k
          · subst hik
            have hv0 : P i (toPk v : X i) = 0 := (toPk v).2
            have hsum0 : (∑ j : Fin n, if h : i < j then
                A i j h (Pi.single i (toPk v : X i) j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · simp [Pi.single_eq_of_ne (ne_of_gt hij)]
              · rfl
            simp only [Pi.single_eq_same, hv0, hsum0, add_zero]
          · have hsum_single : (∑ j : Fin n, if h : i < j then
                A i j h (Pi.single k ((toPk v : (P k).ker) : X k) j) else 0) = 0 := by
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              split_ifs with hij
              · by_cases hjk : j = k
                · subst hjk
                  simp only [Pi.single_eq_same]
                  by_cases hj_succ : j.1 = i.1 + 1
                  · have hik1 : i = k1 := by ext; dsimp [k1]; omega
                    subst hik1
                    dsimp only [A]
                    rw [dite_eq_left hj_succ, dite_eq_left hk1_lt]
                    change blockEntry (hM j) (hR' k1) (hk1_succ ▸ G' k1 hk1_hi hk1_lt)
                      ((castKer P hk1_succ.symm
                        (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker) : (P j).ker) : X j) = 0
                    rw [blockEntry_castKer P M R' hM hR' hk1_succ (G' k1 hk1_hi hk1_lt)]
                    have hcast_cancel :
                        castKer P hk1_succ
                            (castKer P hk1_succ.symm (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker)) =
                          (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker) :=
                      castKer_symm_apply P hk1_succ.symm (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker)
                    rw [hcast_cancel]
                    have hvG : G k1 hk1_hi hk1_lt (v : (P ⟨k1.1 + 1, hk1_hi⟩).ker) = 0 := v.2
                    simp [G', hvG]
                  · dsimp only [A]
                    rw [dite_eq_right hj_succ]
                    simp
                · simp [Pi.single_eq_of_ne hjk]
              · rfl
            simp only [Pi.single_eq_of_ne hik, hsum_single, map_zero, add_zero]⟩
        map_add' := fun u v ↦ Subtype.ext
          ((congrArg (Pi.single k) (congrArg Subtype.val (toPk.map_add u v))).trans
            (Pi.single_add k _ _))
        map_smul' := fun c v ↦ Subtype.ext
          ((congrArg (Pi.single k) (congrArg Subtype.val (toPk.map_smul c v))).trans
            (Pi.single_smul k c _)) }
    have hinjk : Function.Injective embk := by
      intro u v huv
      have h1 := congrFun (congrArg Subtype.val huv) k
      simp only [embk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at h1
      have h2 : toPk u = toPk v := Subtype.ext h1
      exact Subtype.ext ((castKer P hk1_succ.symm).injective h2)
    exact hnfink (FiniteDimensional.of_injective embk hinjk)

/-- Unconditional lower bound (`⊇` direction) for Theorems 4.5 and 4.7:
$\sigma_{re}(D_{n-1}) \cup \bigcup_{k < n-1} \Delta_k \cup \Delta_{n+1} \subseteq
\bigcap_{A \in \mathcal{B}_n} \sigma_{rw}(T_n^d(A))$. -/
theorem rightWeylSpectrum_lowerBound_subset
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1)) :
    rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
      (⋃ (k : Fin n) (_ : k.1 + 1 < n),
        { μ ∈ rightEssentialSpectrum (D k) |
          ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
      { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                  (∑ s : Fin n, (D s - μ • 1).deficiency) } ⊆
      ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
  intro μ hμ
  rw [Set.mem_iInter]
  intro A
  rw [rightWeylSpectrum_upperTriangularOp_eq]
  let D' : ∀ i : Fin n, StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)) :=
    fun i ↦ (precomp ℂ (D (Fin.rev i)) :
      StrongDual ℂ (X (Fin.rev i)) →L[ℂ] StrongDual ℂ (X (Fin.rev i)))
  have hpre_shift : ∀ (j : Fin n),
      (precomp ℂ (D j - μ • 1) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) =
        (precomp ℂ (D j) : StrongDual ℂ (X j) →L[ℂ] StrongDual ℂ (X j)) - μ • 1 := by
    intro j; ext f x; simp
  refine Set.mem_iInter.mp (leftWeylSpectrum_lowerBound_subset hn D' ?_)
    (dualUpperTriangularTuple A)
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at hμ ⊢
  rcases hμ with (hlast | ⟨k, hk_lt, hk_re, hk_fin⟩) | hind
  · left; left
    have hrev0 : Fin.rev (⟨0, hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
      ext; simp [Fin.rev]
    rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
    dsimp only [D']
    rw [← hpre_shift, ← isRightFredholm_iff_isLeftFredholm_precomp, hrev0]
    rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hlast
    exact hlast
  · left; right
    refine ⟨Fin.rev k, ?_, ?_, ?_⟩
    · simp [Fin.rev]; omega
    · rw [mem_leftEssentialSpectrum_iff, isLeftFredholm_shiftOp_iff]
      dsimp only [D']
      rw [← hpre_shift, Fin.rev_rev, ← isRightFredholm_iff_isLeftFredholm_precomp]
      rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff] at hk_re
      exact hk_re
    · intro s hsk
      have hrev_gt : k < Fin.rev s := by
        simpa [Fin.rev_rev] using Fin.rev_lt_rev.mpr hsk
      have hfin_s := hk_fin (Fin.rev s) hrev_gt
      have hclosed_s : IsClosed ((D (Fin.rev s) - μ • 1).range : Set (X (Fin.rev s))) :=
        (h_comp (Fin.rev s) μ).2.1
      dsimp only [D']
      rw [← hpre_shift, ← (precomp ℂ (D (Fin.rev s) - μ • 1)).deficiency_lt_top_iff,
        deficiency_precomp_eq_nullity _ hclosed_s, (D (Fin.rev s) - μ • 1).nullity_lt_top_iff]
      exact hfin_s
  · right
    have hnul_eq : ∀ i : Fin n,
        (D' i - μ • 1).nullity = (D (Fin.rev i) - μ • 1).deficiency := by
      intro i; dsimp only [D']; rw [← hpre_shift]
      exact nullity_precomp_eq_deficiency _ (h_comp (Fin.rev i) μ).2.1
    have hdef_eq : ∀ i : Fin n,
        (D' i - μ • 1).deficiency = (D (Fin.rev i) - μ • 1).nullity := by
      intro i; dsimp only [D']; rw [← hpre_shift]
      exact deficiency_precomp_eq_nullity _ (h_comp (Fin.rev i) μ).2.1
    simp only [hnul_eq, hdef_eq]
    have hsum1 : (∑ i : Fin n, (D (Fin.rev i) - μ • 1).nullity) =
        ∑ s : Fin n, (D s - μ • 1).nullity :=
      Equiv.sum_comp Fin.revPerm (fun s ↦ (D s - μ • 1).nullity)
    have hsum2 : (∑ i : Fin n, (D (Fin.rev i) - μ • 1).deficiency) =
        ∑ s : Fin n, (D s - μ • 1).deficiency :=
      Equiv.sum_comp Fin.revPerm (fun s ↦ (D s - μ • 1).deficiency)
    rw [hsum1, hsum2]
    exact hind

private lemma not_mem_rightWeylSpectrum_zeroTuple_of_sum_deficiency_le
    {n : ℕ} {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_fin_ker : ∀ s : Fin n, FiniteDimensional ℂ (D s - μ • 1).ker)
    (h_coker_fin : ∀ s : Fin n, (D s - μ • 1).range.CoFG)
    (hsum_le : (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
      (∑ s : Fin n, (D s - μ • 1).nullity)) :
    μ ∉ rightWeylSpectrum (upperTriangularOp D (fun _ _ _ ↦ 0)) := by
  let P : ∀ s : Fin n, X s →L[ℂ] X s := fun s ↦ D s - μ • 1
  have h_all_fred : ∀ s : Fin n, (P s).IsFredholm := fun s ↦
    ContinuousLinearMap.IsFredholm.of_finite_ker_coker (P s) (h_fin_ker s) (h_coker_fin s)
  have hnul_eq : ∀ s : Fin n, (P s).nullity = (finrank ℂ (P s).ker : ENat) := by
    intro s
    have hne : (P s).nullity ≠ ⊤ := ((P s).nullity_lt_top_iff.mpr (h_fin_ker s)).ne
    rw [← ENat.natCast_toNat hne, (P s).nullity_def, LinearMap.toNat_nullity_eq_finrank]
  have hdef_eq : ∀ s : Fin n,
      (P s).deficiency = (finrank ℂ (X s ⧸ (P s).range) : ENat) := by
    intro s
    have hne : (P s).deficiency ≠ ⊤ := ((P s).deficiency_lt_top_iff.mpr (h_coker_fin s)).ne
    rw [← ENat.natCast_toNat hne, (P s).deficiency_def, LinearMap.toNat_deficiency_eq_finrank]
  have hsum_nat : (∑ s : Fin n, (P s).deficiency) ≤ (∑ s : Fin n, (P s).nullity) := hsum_le
  simp only [hnul_eq, hdef_eq, ← Nat.cast_sum, Nat.cast_le] at hsum_nat
  have hidx_sum_ge : 0 ≤ (∑ s : Fin n, (P s).index) := by
    have hidx_s : ∀ s : Fin n,
        (P s).index = (finrank ℂ (P s).ker : ℤ) - (finrank ℂ (X s ⧸ (P s).range) : ℤ) := by
      intro s
      have : FiniteDimensional ℂ (P s).ker := h_fin_ker s
      have : FiniteDimensional ℂ (X s ⧸ (P s).range) := h_coker_fin s
      rw [(P s).index_def, LinearMap.index_eq_finrank_sub]
    simp only [hidx_s, Finset.sum_sub_distrib, ← Nat.cast_sum]
    omega
  let zeroTuple : UpperTriangularTuple X := fun _ _ _ ↦ 0
  obtain ⟨hP_fred, hP_idx⟩ :=
    isFredholm_upperTriangularOp_and_index_eq_sum P zeroTuple h_all_fred
  have hshift_eq : shiftOp (upperTriangularOp D zeroTuple) μ =
      -(upperTriangularOp P zeroTuple) := by
    ext x i; simp [zeroTuple, P, shiftOp_apply, upperTriangularOp_apply]
  have h0_fred : (shiftOp (upperTriangularOp D zeroTuple) μ).IsFredholm := by
    rw [hshift_eq]; exact hP_fred.neg
  have h0_idx : 0 ≤ (shiftOp (upperTriangularOp D zeroTuple) μ).index := by
    rw [hshift_eq, ContinuousLinearMap.index_neg, hP_idx]
    exact hidx_sum_ge
  rw [mem_rightWeylSpectrum_iff, isRightWeyl_iff_zero_le_extendedIndex,
    extendedIndex_of_isFredholm h0_fred, EReal.coe_nonneg, Int.cast_nonneg_iff]
  exact fun h ↦ h ⟨(isRightFredholm_iff_hasClosedFiniteCoker _).mpr h0_fred.hasClosedFiniteCoker,
    h0_idx⟩

private lemma not_mem_iInter_rightWeylSpectrum_of_pos_idx
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G i hi).HasRightInverse)
    (k : Fin n) (hk0 : 0 < k.1)
    (hG_inf : ¬ FiniteDimensional ℂ (G ⟨k.1 - 1, by omega⟩ (by dsimp; omega)).ker)
    (h_coker_fin : ∀ i : Fin n, k ≤ i → (D i - μ • 1).range.CoFG) :
    μ ∉ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
  intro hμ_inter
  rw [Set.mem_iInter] at hμ_inter
  obtain ⟨A, hAR, _, hA_ker_inf⟩ := exists_isRightFredholm_chain_with_ker hn D μ
    h_comp k h_coker_fin (fun i hi _ ↦ G i hi) (fun i hi _ ↦ hG_right i hi)
  have hA_nfin : ¬ FiniteDimensional ℂ (shiftOp (upperTriangularOp D A) μ).ker :=
    hA_ker_inf hk0 hG_inf
  have hμA := hμ_inter A
  rw [mem_rightWeylSpectrum_iff] at hμA
  exact hμA (isRightWeyl_of_isRightFredholm_and_not_fin_ker hAR hA_nfin)

private lemma not_mem_iInter_rightWeylSpectrum_of_zero_ker_inf
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G i hi).HasRightInverse)
    (h_coker_fin : ∀ i : Fin n, (D i - μ • 1).range.CoFG)
    (h_first_nfin : ¬ FiniteDimensional ℂ (D ⟨0, hn⟩ - μ • 1).ker) :
    μ ∉ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
  intro hμ_inter
  rw [Set.mem_iInter] at hμ_inter
  obtain ⟨A, hAR, hA_ker_inf0, _⟩ := exists_isRightFredholm_chain_with_ker hn D μ
    h_comp ⟨0, hn⟩ (fun i _ ↦ h_coker_fin i) (fun i hi _ ↦ G i hi) (fun i hi _ ↦ hG_right i hi)
  have hμA := hμ_inter A
  rw [mem_rightWeylSpectrum_iff] at hμA
  exact hμA (isRightWeyl_of_isRightFredholm_and_not_fin_ker hAR (hA_ker_inf0 h_first_nfin))

private lemma not_mem_iInter_rightWeylSpectrum_of_exists_rightEssential
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G i hi).HasRightInverse)
    (h_right_inf : ∀ (k j : Fin n), k < j → ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
      ∃ G₀ : (D j - μ • 1).ker →L[ℂ] (X k ⧸ (D k - μ • 1).range),
        G₀.HasRightInverse ∧ ¬ FiniteDimensional ℂ G₀.ker)
    (h_not_last : μ ∉ rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩))
    (h_not_mid : ∀ k : Fin n, k.1 + 1 < n → μ ∈ rightEssentialSpectrum (D k) →
      ∃ s : Fin n, k < s ∧ ¬ FiniteDimensional ℂ (D s - μ • 1).ker)
    (h_ex : ∃ k : Fin n, μ ∈ rightEssentialSpectrum (D k)) :
    μ ∉ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
  classical
  let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ μ ∈ rightEssentialSpectrum (D k)
  have hbad : bad.Nonempty := by
    obtain ⟨k, hk⟩ := h_ex
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin n := bad.max' hbad
  have hk₀_mem : k₀ ∈ bad := Finset.max'_mem bad hbad
  have hk₀_re : μ ∈ rightEssentialSpectrum (D k₀) := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_lt : k₀.1 + 1 < n := by
    by_contra hlast
    have hk₀_eq : k₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
    exact h_not_last (hk₀_eq ▸ hk₀_re)
  obtain ⟨s₀, hs₀_gt, hs₀_nfin⟩ := h_not_mid k₀ hk₀_lt hk₀_re
  have h_coker_fin : ∀ i : Fin n, s₀ ≤ i → (D i - μ • 1).range.CoFG := by
    intro i hs₀i
    have hk₀i : k₀ < i := lt_of_lt_of_le hs₀_gt hs₀i
    have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.le_max' bad i hmem) hk₀i
    have hiR : IsRightFredholm (D i - μ • 1) := by
      by_contra hnR
      exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        by rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff]; exact hnR⟩)
    exact (isRightFredholm_iff _).mp hiR
  have hs₀_pos : 0 < s₀.1 := by
    have : k₀.1 < s₀.1 := Fin.lt_def.mp hs₀_gt; omega
  let s₁ : Fin n := ⟨s₀.1 - 1, by omega⟩
  have hs₁_lt : s₁.1 + 1 < n := by have := s₀.2; dsimp [s₁]; omega
  have hs₀_eq : (⟨s₁.1 + 1, hs₁_lt⟩ : Fin n) = s₀ := by ext; dsimp [s₁]; omega
  obtain ⟨G₀, hG₀_right, hG₀_inf⟩ :=
    h_right_inf s₁ ⟨s₁.1 + 1, hs₁_lt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) (hs₀_eq ▸ hs₀_nfin)
  let G' : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range) :=
    fun i hi ↦ if h : i = s₁ then h ▸ G₀ else G i hi
  have hG'_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G' i hi).HasRightInverse := by
    intro i hi
    dsimp only [G']
    split_ifs with h
    · subst h; exact hG₀_right
    · exact hG_right i hi
  have hG'₀_inf :
      ¬ FiniteDimensional ℂ (G' ⟨s₀.1 - 1, by omega⟩ (by dsimp; omega)).ker := by
    change ¬ FiniteDimensional ℂ (G' s₁ hs₁_lt).ker
    have heq : G' s₁ hs₁_lt = G₀ := dite_eq_left rfl
    rw [heq]; exact hG₀_inf
  exact not_mem_iInter_rightWeylSpectrum_of_pos_idx hn D μ h_comp
    G' hG'_right s₀ hs₀_pos hG'₀_inf h_coker_fin

private lemma not_mem_iInter_rightWeylSpectrum_of_forall_isRightFredholm
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i) (μ : ℂ)
    (h_comp : ∀ i : Fin n, SatisfiesComplementsCond (D i - μ • 1))
    (G : ∀ (i : Fin n) (hi : i.1 + 1 < n),
      (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range))
    (hG_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G i hi).HasRightInverse)
    (h_right_inf : ∀ (k j : Fin n), k < j → ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
      ∃ G₀ : (D j - μ • 1).ker →L[ℂ] (X k ⧸ (D k - μ • 1).range),
        G₀.HasRightInverse ∧ ¬ FiniteDimensional ℂ G₀.ker)
    (h_not_ind : (∑ s : Fin n, (D s - μ • 1).deficiency) ≤
      (∑ s : Fin n, (D s - μ • 1).nullity))
    (h_all_R : ∀ i : Fin n, IsRightFredholm (D i - μ • 1)) :
    μ ∉ ⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A) := by
  classical
  have h_coker_fin : ∀ i : Fin n, (D i - μ • 1).range.CoFG :=
    fun i ↦ (isRightFredholm_iff _).mp (h_all_R i)
  by_cases h_any_nfin : ∃ k : Fin n, ¬ FiniteDimensional ℂ (D k - μ • 1).ker
  · by_cases h_pos_nfin : ∃ k : Fin n, 0 < k.1 ∧ ¬ FiniteDimensional ℂ (D k - μ • 1).ker
    · obtain ⟨k₀, hk₀_pos, hk₀_nfin⟩ := h_pos_nfin
      let k₁ : Fin n := ⟨k₀.1 - 1, by omega⟩
      have hk₁_lt : k₁.1 + 1 < n := by have := k₀.2; dsimp [k₁]; omega
      have hk₀_eq : (⟨k₁.1 + 1, hk₁_lt⟩ : Fin n) = k₀ := by ext; dsimp [k₁]; omega
      obtain ⟨G₀, hG₀_right, hG₀_inf⟩ :=
        h_right_inf k₁ ⟨k₁.1 + 1, hk₁_lt⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _))
          (hk₀_eq ▸ hk₀_nfin)
      let G' : ∀ (i : Fin n) (hi : i.1 + 1 < n),
          (D ⟨i.1 + 1, hi⟩ - μ • 1).ker →L[ℂ] (X i ⧸ (D i - μ • 1).range) :=
        fun i hi ↦ if h : i = k₁ then h ▸ G₀ else G i hi
      have hG'_right : ∀ (i : Fin n) (hi : i.1 + 1 < n), (G' i hi).HasRightInverse := by
        intro i hi
        dsimp only [G']
        split_ifs with h
        · subst h; exact hG₀_right
        · exact hG_right i hi
      have hG'₀_inf :
          ¬ FiniteDimensional ℂ (G' ⟨k₀.1 - 1, by omega⟩ (by dsimp; omega)).ker := by
        change ¬ FiniteDimensional ℂ (G' k₁ hk₁_lt).ker
        have heq : G' k₁ hk₁_lt = G₀ := dite_eq_left rfl
        rw [heq]; exact hG₀_inf
      exact not_mem_iInter_rightWeylSpectrum_of_pos_idx hn D μ h_comp
        G' hG'_right k₀ hk₀_pos hG'₀_inf (fun i _ ↦ h_coker_fin i)
    · push Not at h_pos_nfin
      let firstIdx : Fin n := ⟨0, hn⟩
      have h_first_nfin : ¬ FiniteDimensional ℂ (D firstIdx - μ • 1).ker := by
        obtain ⟨k, hk_nfin⟩ := h_any_nfin
        by_cases hk_pos : 0 < k.1
        · exact absurd (h_pos_nfin k hk_pos) hk_nfin
        · have hkeq : k = firstIdx := by ext; dsimp [firstIdx]; omega
          exact hkeq ▸ hk_nfin
      exact not_mem_iInter_rightWeylSpectrum_of_zero_ker_inf hn D μ h_comp
        G hG_right h_coker_fin h_first_nfin
  · push Not at h_any_nfin
    intro hμ_inter
    let zeroTuple : UpperTriangularTuple X := fun _ _ _ ↦ 0
    exact not_mem_rightWeylSpectrum_zeroTuple_of_sum_deficiency_le D μ
      h_any_nfin h_coker_fin h_not_ind (Set.mem_iInter.mp hμ_inter zeroTuple)

/-- General form of Theorem 4.5 assuming each $\ker(D_j - \mu I)$ admits a right-invertible
operator onto $X_k / \mathcal{R}(D_k - \mu I)$, with infinite-dimensional kernel whenever
$\alpha(D_j - \mu I) = \infty$. -/
theorem rightWeylSpectrum_iInter_upperTriangularOp_of_exists_infiniteKer_rightInv
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_right : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      ∃ G : (D j - μ • 1).ker →L[ℂ] (X k ⧸ (D k - μ • 1).range), G.HasRightInverse)
    (h_right_inf : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
        ∃ G : (D j - μ • 1).ker →L[ℂ] (X k ⧸ (D k - μ • 1).range),
          G.HasRightInverse ∧ ¬ FiniteDimensional ℂ G.ker) :
    (⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                    (∑ s : Fin n, (D s - μ • 1).deficiency) } := by
  classical
  refine Set.Subset.antisymm ?_ (rightWeylSpectrum_lowerBound_subset hn D h_comp)
  intro μ hμ_inter
  by_contra h_not
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_not
  push Not at h_not
  obtain ⟨⟨h_not_last, h_not_mid⟩, h_not_ind⟩ := h_not
  choose G hG_right using fun (i : Fin n) (hi : i.1 + 1 < n) ↦
    h_right i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ
  by_cases h_ex : ∃ k : Fin n, μ ∈ rightEssentialSpectrum (D k)
  · exact not_mem_iInter_rightWeylSpectrum_of_exists_rightEssential hn D μ (fun i ↦ h_comp i μ)
      G hG_right (fun k j hkj ↦ h_right_inf k j hkj μ) h_not_last h_not_mid h_ex hμ_inter
  · push Not at h_ex
    have h_all_R : ∀ i : Fin n, IsRightFredholm (D i - μ • 1) := by
      intro i
      have hi := h_ex i
      rwa [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff, not_not] at hi
    exact not_mem_iInter_rightWeylSpectrum_of_forall_isRightFredholm hn D μ (fun i ↦ h_comp i μ)
      G hG_right (fun k j hkj ↦ h_right_inf k j hkj μ) h_not_ind h_all_R hμ_inter

private lemma exists_infiniteKer_rightInv_of_isEssentiallyEmbedded
    {U V : Type*}
    [SeminormedAddCommGroup U] [NormedSpace ℂ U]
    [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (h : IsEssentiallyEmbedded U V) :
    ∃ G : V →L[ℂ] U, G.HasRightInverse ∧ ¬ FiniteDimensional ℂ G.ker := by
  obtain ⟨hE, hLinf⟩ := h
  obtain ⟨L, G, hGL⟩ := isEmbedded_iff.mp hE
  exact ⟨G, ⟨L, hGL⟩, not_finiteDimensional_ker_of_hasLeftInverse_not_cofg hGL (hLinf L)⟩

private lemma not_mem_triple_union_elim {ι : Type*} {P : ι → Prop}
    {S₀ S₃ : Set ℂ} {S : ι → Set ℂ} {Q : ι → ℂ → Prop} {μ : ℂ}
    (h_not : μ ∉ S₀ ∪ (⋃ (k : ι) (_ : P k), { μ ∈ S k | Q k μ }) ∪ S₃) :
    (μ ∉ S₀ ∧ ∀ k : ι, P k → μ ∈ S k → ¬ Q k μ) ∧ μ ∉ S₃ := by
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq] at h_not
  push Not at h_not
  exact h_not

/-- **Theorem 4.5**: Dual characterization of
$\bigcap_{A \in \mathcal{B}_n} \sigma_{rw}(T_n^d(A))$: under the complements condition on
$D_i - \mu I$, $X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ for all $k < j$,
and $X_k / \mathcal{R}(D_k - \mu I) \prec \ker(D_j - \mu I)$ whenever
$\alpha(D_j - \mu I) = \infty$,
$$\bigcap_{A \in \mathcal{B}_n} \sigma_{rw}(T_n^d(A)) =
  \sigma_{re}(D_{n-1}) \cup \left(\bigcup_{k=0}^{n-2} \Delta_k\right) \cup \Delta_{n+1},$$
where $\Delta_k = \{ \mu \in \sigma_{re}(D_k) : \sum_{s > k} \alpha(D_s - \mu I) < \infty \}$
and $\Delta_{n+1} = \{ \mu \in \mathbb{C} : \sum_{s=0}^{n-1} \alpha(D_s - \mu I) <
\sum_{s=0}^{n-1} \beta(D_s - \mu I) \}$. -/
theorem rightWeylSpectrum_iInter_upperTriangularOp
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker)
    (h_ess : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
        IsEssentiallyEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                    (∑ s : Fin n, (D s - μ • 1).deficiency) } := by
  exact rightWeylSpectrum_iInter_upperTriangularOp_of_exists_infiniteKer_rightInv hn D h_comp
    (fun k j hkj μ ↦ isEmbedded_iff_exists_hasRightInverse.mp (h_emb k j hkj μ))
    fun k j hkj μ hj_nfin ↦
      exists_infiniteKer_rightInv_of_isEssentiallyEmbedded (h_ess k j hkj μ hj_nfin)

/-- **Corollary 4.6**: Specialization of Theorem 4.5 to relatively regular diagonal shifts
$D_i - \mu I$ (retaining the $\Delta_{n+1}$ summand). -/
theorem rightWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker)
    (h_ess : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      ¬ FiniteDimensional ℂ (D j - μ • 1).ker →
        IsEssentiallyEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                    (∑ s : Fin n, (D s - μ • 1).deficiency) } :=
  rightWeylSpectrum_iInter_upperTriangularOp hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb h_ess

/-- **Theorem 4.7**: Dual characterization of
$\bigcap_{A \in \mathcal{B}_n} \sigma_{rw}(T_n^d(A))$ under
$X_k / \mathcal{R}(D_k - \mu I) \preceq \ker(D_j - \mu I)$ ($k < j$) and
$\alpha(D_0 - \mu I) = \infty$ whenever some $\alpha(D_j - \mu I) = \infty$. -/
theorem rightWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_nullity
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_comp : ∀ (i : Fin n) (μ : ℂ), SatisfiesComplementsCond (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker)
    (h_inf_fst : ∀ μ : ℂ,
      (∃ j : Fin n, ¬ FiniteDimensional ℂ (D j - μ • 1).ker) →
        ¬ FiniteDimensional ℂ (D ⟨0, hn⟩ - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                    (∑ s : Fin n, (D s - μ • 1).deficiency) } := by
  classical
  refine Set.Subset.antisymm ?_ (rightWeylSpectrum_lowerBound_subset hn D h_comp)
  intro μ hμ_inter
  rw [Set.mem_iInter] at hμ_inter
  by_contra h_not
  obtain ⟨⟨h_not_last, h_not_mid⟩, h_not_ind⟩ := not_mem_triple_union_elim h_not
  push Not at h_not_mid
  choose G hG_right using fun (i : Fin n) (hi : i.1 + 1 < n) ↦
    isEmbedded_iff_exists_hasRightInverse.mp
      (h_emb i ⟨i.1 + 1, hi⟩ (Fin.lt_def.mpr (Nat.lt_succ_self _)) μ)
  let bad : Finset (Fin n) := Finset.univ.filter fun k ↦ μ ∈ rightEssentialSpectrum (D k)
  by_cases hbad : bad.Nonempty
  · let k₀ : Fin n := bad.max' hbad
    have hk₀_mem : k₀ ∈ bad := Finset.max'_mem bad hbad
    have hk₀_re : μ ∈ rightEssentialSpectrum (D k₀) := (Finset.mem_filter.mp hk₀_mem).2
    have hk₀_lt : k₀.1 + 1 < n := by
      by_contra hlast
      have hk₀_eq : k₀ = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by ext; dsimp; omega
      exact h_not_last (hk₀_eq ▸ hk₀_re)
    obtain ⟨s₀, hs₀_gt, hs₀_nfin⟩ := h_not_mid k₀ hk₀_lt hk₀_re
    have h_coker_fin : ∀ i : Fin n, s₀ ≤ i → (D i - μ • 1).range.CoFG := by
      intro i hs₀i
      have hk₀i : k₀ < i := lt_of_lt_of_le hs₀_gt hs₀i
      have hi_not_bad : i ∉ bad := fun hmem ↦ not_lt.mpr (Finset.le_max' bad i hmem) hk₀i
      have hiR : IsRightFredholm (D i - μ • 1) := by
        by_contra hnR
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff]; exact hnR⟩)
      exact (isRightFredholm_iff _).mp hiR
    obtain ⟨A, hAR, hA_ker_inf0, _⟩ := exists_isRightFredholm_chain_with_ker hn D μ
      (fun i ↦ h_comp i μ) s₀ h_coker_fin (fun i hi _ ↦ G i hi) (fun i hi _ ↦ hG_right i hi)
    have hμA := hμ_inter A
    rw [mem_rightWeylSpectrum_iff] at hμA
    exact hμA (isRightWeyl_of_isRightFredholm_and_not_fin_ker hAR
      (hA_ker_inf0 (h_inf_fst μ ⟨s₀, hs₀_nfin⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hbad
    let firstIdx : Fin n := ⟨0, hn⟩
    have h_coker_fin : ∀ i : Fin n, (D i - μ • 1).range.CoFG := by
      intro i
      have hi_not_bad : i ∉ bad := by simp [hbad]
      have hiR : IsRightFredholm (D i - μ • 1) := by
        by_contra hnR
        exact hi_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          by rw [mem_rightEssentialSpectrum_iff, isRightFredholm_shiftOp_iff]; exact hnR⟩)
      exact (isRightFredholm_iff _).mp hiR
    by_cases h_any_nfin : ∃ j : Fin n, ¬ FiniteDimensional ℂ (D j - μ • 1).ker
    · obtain ⟨A, hAR, hA_ker_inf0, _⟩ := exists_isRightFredholm_chain_with_ker hn D μ
        (fun i ↦ h_comp i μ) firstIdx (fun i _ ↦ h_coker_fin i)
        (fun i hi _ ↦ G i hi) (fun i hi _ ↦ hG_right i hi)
      have hμA := hμ_inter A
      rw [mem_rightWeylSpectrum_iff] at hμA
      exact hμA (isRightWeyl_of_isRightFredholm_and_not_fin_ker hAR
        (hA_ker_inf0 (h_inf_fst μ h_any_nfin)))
    · push Not at h_any_nfin
      exact not_mem_rightWeylSpectrum_zeroTuple_of_sum_deficiency_le D μ
        h_any_nfin h_coker_fin (not_lt.mp h_not_ind) (hμ_inter _)

/-- **Corollary 4.8**: Specialization of Theorem 4.7 to relatively regular diagonal shifts
$D_i - \mu I$. -/
theorem rightWeylSpectrum_iInter_upperTriangularOp_of_isRelativelyRegular_and_isEmbedded
    {n : ℕ} (hn : 0 < n) {X : Fin n → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℂ (X i)] [∀ i, CompleteSpace (X i)]
    (D : ∀ i : Fin n, X i →L[ℂ] X i)
    (h_reg : ∀ (i : Fin n) (μ : ℂ), IsRelativelyRegular (D i - μ • 1))
    (h_emb : ∀ (k j : Fin n), k < j → ∀ μ : ℂ,
      IsEmbedded (X k ⧸ (D k - μ • 1).range) (D j - μ • 1).ker)
    (h_inf_fst : ∀ μ : ℂ,
      (∃ j : Fin n, ¬ FiniteDimensional ℂ (D j - μ • 1).ker) →
        ¬ FiniteDimensional ℂ (D ⟨0, hn⟩ - μ • 1).ker) :
    (⋂ A : UpperTriangularTuple X, rightWeylSpectrum (upperTriangularOp D A)) =
      rightEssentialSpectrum (D ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩) ∪
        (⋃ (k : Fin n) (_ : k.1 + 1 < n),
          { μ ∈ rightEssentialSpectrum (D k) |
            ∀ s : Fin n, k < s → FiniteDimensional ℂ (D s - μ • 1).ker }) ∪
        { μ : ℂ | (∑ s : Fin n, (D s - μ • 1).nullity) <
                    (∑ s : Fin n, (D s - μ • 1).deficiency) } :=
  rightWeylSpectrum_iInter_upperTriangularOp_of_isEmbedded_and_infinite_nullity hn D
    (fun i μ ↦ (isRelativelyRegular_iff_satisfiesComplementsCond _).mp (h_reg i μ)) h_emb h_inf_fst

end RightWeyl

end Papers.arxiv_2108_12310
