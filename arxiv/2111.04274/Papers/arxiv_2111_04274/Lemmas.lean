module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serik Sagitov, "Critical branching as a
   pure death process coming down from infinity", arXiv:2111.04274,
   https://arxiv.org/abs/2111.04274, DOI: https://doi.org/10.1017/jpr.2022.74. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04274.Defs

/-!
# Branching Equation (3.2) and Lemmas 1–4 for Critical GWO Processes

Formalizes the root–subtree disintegration of the Ulam–Harris GWO tree measure, extinction
absorbency and monotonicity of $P(t)$ and $Q(t)$, the non-linear branching integral equation
(3.2), Lemmas 1–4, and the
second-order asymptotic $\Phi(z) \sim b z^2$ from Section 3.1–3.2 of Serik Sagitov,
*Critical branching as a pure death process coming down from infinity* (`arXiv:2111.04274`).

## Main declarations

- `Papers.arxiv_2111_04274.gwoTreeMeasure_map_root_subtree`:
  root–subtree disintegration of `gwoTreeMeasure μ`.
- `Papers.arxiv_2111_04274.gwoPop_eq_zero_of_le`,
  `Papers.arxiv_2111_04274.gwoExtinctionProb_mono`,
  `Papers.arxiv_2111_04274.gwoSurvivalProb_anti`:
  extinction absorbency and monotonicity of $P(t)$ and $Q(t)$.
- `Papers.arxiv_2111_04274.gwoExtinctionProb_eq_integral`:
  non-linear branching equation (3.2).
- `Papers.arxiv_2111_04274.gwoPhi_div_eq_lemma1`: Lemma 1.
- `Papers.arxiv_2111_04274.tendsto_mul_integral_offspring_gt`: Lemma 2.
- `Papers.arxiv_2111_04274.tendsto_sq_mul_gwoTruncExpect_inv_sub`: Lemma 3.
- `Papers.arxiv_2111_04274.prod_one_sub_sub_prod_one_sub_eq`,
  `Papers.arxiv_2111_04274.one_sub_gwoProdCoeff_eq`,
  `Papers.arxiv_2111_04274.one_sub_gwoProdCoeff_le`,
  `Papers.arxiv_2111_04274.gwoProdRem_le_mul`,
  `Papers.arxiv_2111_04274.gwoProdRem_le_sq_mul`: Lemma 4.
- `Papers.arxiv_2111_04274.tendsto_gwoPhi_div_sq`,
  `Papers.arxiv_2111_04274.monotoneOn_gwoPhi`,
  `Papers.arxiv_2111_04274.exists_pos_mul_sq_le_gwoPhi`:
  second-order asymptotic $\Phi(z) \sim b z^2$ and monotonicity of $\Phi$.
-/

public section
noncomputable section

namespace Papers.arxiv_2111_04274

open Filter Function MeasureTheory ProbabilityTheory Set Finset TauCeti
open scoped ENNReal NNReal Topology

/-! ### 1. Root–Subtree Disintegration, Extinction Absorbency, and Equation (3.2) -/

private def gwoRootSubtreeCons
    (p : (ℕ × List ℕ) × (ℕ → List ℕ → ℕ × List ℕ)) : List ℕ → ℕ × List ℕ
  | [] => p.1 | i :: u => p.2 i u

private lemma measurable_gwoRootSubtreeCons : Measurable gwoRootSubtreeCons :=
  measurable_pi_iff.mpr fun
    | [] => measurable_fst
    | i :: w => (measurable_pi_apply w).comp ((measurable_pi_apply i).comp measurable_snd)

private lemma map_gwoRootSubtreeCons_prod_infinitePi (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] :
    (μ.prod (Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ))).map gwoRootSubtreeCons =
      gwoTreeMeasure μ := by
  rw [gwoTreeMeasure_def]; refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let sC : Finset (List ℕ) := s.erase []
  let I : Finset ℕ := sC.image (fun w ↦ w.headD 0)
  let J : ℕ → Finset (List ℕ) := fun i ↦ (sC.filter (fun w ↦ w.head? = some i)).image List.tail
  let S₀ : Set (ℕ × List ℕ) := if [] ∈ s then t [] else univ
  have hJ : ∀ {i u}, u ∈ J i ↔ i :: u ∈ sC := fun {i u} ↦ by
    simp only [J, Finset.mem_image, Finset.mem_filter]
    refine ⟨?_, fun h ↦ ⟨i :: u, ⟨h, rfl⟩, rfl⟩⟩
    rintro ⟨w, ⟨hw, hh⟩, rfl⟩; cases w with
    | nil => simp at hh
    | cons j v => simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; exact hw
  have hpre : gwoRootSubtreeCons ⁻¹' pi (s : Set (List ℕ)) t =
      S₀ ×ˢ pi (I : Set ℕ) (fun i ↦ pi (J i : Set (List ℕ)) fun u ↦ t (i :: u)) := by
    ext ⟨k, g⟩; simp only [Set.mem_preimage, Set.mem_pi, mem_prod, S₀]
    refine ⟨fun h ↦ ⟨by split_ifs with h0; exacts [h [] h0, trivial],
      fun i _ u hu ↦ h (i :: u) (Finset.mem_of_mem_erase (hJ.mp hu))⟩, fun ⟨hk, hg⟩ w hw ↦ ?_⟩
    cases w with
    | nil => rw [Finset.mem_coe] at hw; simpa [hw, gwoRootSubtreeCons] using hk
    | cons i u =>
      have hw' : i :: u ∈ sC := Finset.mem_erase.mpr ⟨List.cons_ne_nil i u, hw⟩
      exact hg i (Finset.mem_image.mpr ⟨i :: u, hw', rfl⟩) u (hJ.mpr hw')
  rw [Measure.map_apply measurable_gwoRootSubtreeCons
      (MeasurableSet.pi s.countable_toSet fun u _ ↦ ht u), hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ fun i _ ↦ MeasurableSet.pi (J i).countable_toSet fun u _ ↦ ht (i :: u),
    Finset.prod_congr rfl fun i _ ↦
      Measure.infinitePi_pi (fun _ : List ℕ ↦ μ) fun u _ ↦ ht (i :: u)]
  have hU : sC = I.biUnion fun i ↦ (J i).image (fun u ↦ i :: u) := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_image, hJ]
    refine ⟨fun hw ↦ ?_, fun ⟨_, _, _, hu, hw⟩ ↦ hw ▸ hu⟩
    cases w with
    | nil => exact ((Finset.mem_erase.mp hw).1 rfl).elim
    | cons i u => exact ⟨i, Finset.mem_image.mpr ⟨i :: u, hw, rfl⟩, u, hw, rfl⟩
  have hD : PairwiseDisjoint (I : Set ℕ) fun i ↦ (J i).image (fun u ↦ i :: u) :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun w hwi hwj ↦ hij <| by
      rcases Finset.mem_image.mp hwi with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hwj with ⟨v, _, heq⟩; exact (List.cons.inj heq).1.symm
  rw [show (∏ i ∈ I, ∏ u ∈ J i, μ (t (i :: u))) = ∏ w ∈ sC, μ (t w) by
    rw [hU, Finset.prod_biUnion hD]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_image fun _ _ _ _ h ↦ (List.cons.inj h).2]]
  by_cases h0 : [] ∈ s
  · simpa [S₀, h0, sC] using Finset.mul_prod_erase s (fun w ↦ μ (t w)) h0
  · simp [S₀, h0, sC]

/-- Root–subtree disintegration of `gwoTreeMeasure μ`: the root life record $\omega([])$ and the
sequence of daughter subtrees $(\theta_{[i]} \omega)_{i \in \mathbb{N}}$ are independent with joint
law $\mu \otimes \bigotimes_{i \in \mathbb{N}} \mathrm{GWO}(\mu)$. -/
theorem gwoTreeMeasure_map_root_subtree (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ] :
    (gwoTreeMeasure μ).map (fun ω ↦ (ω [], fun i : ℕ ↦ gwoSubtree [i] ω)) =
      μ.prod (Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ)) := by
  have hm : Measurable (fun ω : List ℕ → ℕ × List ℕ ↦ (ω [], fun i : ℕ ↦ gwoSubtree [i] ω)) :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_gwoSubtree [i])
  conv_lhs => rw [← map_gwoRootSubtreeCons_prod_infinitePi μ]
  rw [Measure.map_map hm measurable_gwoRootSubtreeCons,
    show (fun ω : List ℕ → ℕ × List ℕ ↦ (ω [], fun i : ℕ ↦ gwoSubtree [i] ω)) ∘
      gwoRootSubtreeCons = id from funext fun ⟨_, _⟩ ↦ Prod.ext rfl
        (funext fun _ ↦ funext fun _ ↦ by simp [gwoRootSubtreeCons]), Measure.map_id]

private lemma getD_mem_of_lt_length {l : List ℕ} {j : ℕ} (hj : j < l.length) (d : ℕ) :
    l.getD j d ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.getElem_mem hj

private lemma orderedBirthLife_getD {r : ℕ × List ℕ} (hr : IsOrderedBirthLife r) {j : ℕ}
    (hj : j ∈ Finset.range r.2.length) : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ r.1 :=
  ((isOrderedBirthLife_iff r).mp hr).2.2 _ (getD_mem_of_lt_length (Finset.mem_range.mp hj) 0)

/-- Extinction is an absorbing state for every GWO tree configuration whose nodes satisfy
`IsOrderedBirthLife`: if $Z(\omega, t_1) = 0$ and $t_1 \le t_2$, then $Z(\omega, t_2) = 0$. -/
theorem gwoPop_eq_zero_of_le {ω : List ℕ → ℕ × List ℕ}
    (hω : ∀ u : List ℕ, IsOrderedBirthLife (ω u)) {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (h0 : gwoPop ω t₁ = 0) : gwoPop ω t₂ = 0 := by
  induction t₁ using Nat.strong_induction_on generalizing ω t₂ with
  | _ t₁ ih =>
    rw [gwoPop_def] at h0 ⊢
    have hL₁ : ¬ (t₁ < (ω []).1) := fun hlt ↦ by simp [hlt] at h0
    have hL₂ : ¬ (t₂ < (ω []).1) := by omega
    have hsum₁ : (∑ j ∈ Finset.range (ω []).2.length,
        if 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t₁ then
          gwoPop (gwoSubtree [j] ω) (t₁ - (ω []).2.getD j 0) else 0) = 0 := by simpa [hL₁] using h0
    simp only [hL₂, ↓reduceIte, zero_add]; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD (hω []) hj
    have hcond₁ : 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t₁ := ⟨hτ.1, by omega⟩
    have hcond₂ : 1 ≤ (ω []).2.getD j 0 ∧ (ω []).2.getD j 0 ≤ t₂ := ⟨hτ.1, by omega⟩
    have hj0 : gwoPop (gwoSubtree [j] ω) (t₁ - (ω []).2.getD j 0) = 0 := by
      have hterm := Finset.sum_eq_zero_iff.mp hsum₁ j hj
      simp only [hcond₁, and_self, ↓reduceIte] at hterm; exact hterm
    have hsub : ∀ u : List ℕ, IsOrderedBirthLife (gwoSubtree [j] ω u) := fun u ↦ by
      rw [gwoSubtree_apply]; exact hω ([j] ++ u)
    simp only [hcond₂, and_self, ↓reduceIte]
    exact ih (t₁ - (ω []).2.getD j 0) (Nat.sub_lt (by omega) hτ.1) hsub
      (Nat.sub_le_sub_right ht _) hj0

private lemma ae_all_orderedBirthLife (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    ∀ᵐ ω ∂gwoTreeMeasure μ, ∀ u : List ℕ, IsOrderedBirthLife (ω u) :=
  ae_all_iff.mpr fun u ↦ (measurePreserving_eval_gwoTreeMeasure μ u).quasiMeasurePreserving.ae
    IsGWOLifeLaw.ae_orderedBirthLife

/-- Nonnegativity of `gwoExtinctionProb`. -/
theorem gwoExtinctionProb_nonneg (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    0 ≤ gwoExtinctionProb μ t := by rw [gwoExtinctionProb_def]; exact measureReal_nonneg

/-- Upper bound `gwoExtinctionProb μ t ≤ 1`. -/
theorem gwoExtinctionProb_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ] (t : ℕ) :
    gwoExtinctionProb μ t ≤ 1 := by rw [gwoExtinctionProb_def]; exact measureReal_le_one

/-- Nonnegativity of `gwoSurvivalProb`. -/
theorem gwoSurvivalProb_nonneg (μ : Measure (ℕ × List ℕ)) (t : ℕ) :
    0 ≤ gwoSurvivalProb μ t := by rw [gwoSurvivalProb_def]; exact measureReal_nonneg

/-- Upper bound `gwoSurvivalProb μ t ≤ 1`. -/
theorem gwoSurvivalProb_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ] (t : ℕ) :
    gwoSurvivalProb μ t ≤ 1 := by rw [gwoSurvivalProb_def]; exact measureReal_le_one

/-- Complementary probabilities $P(t) + Q(t) = 1$. -/
theorem gwoExtinctionProb_add_gwoSurvivalProb (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℕ) :
    gwoExtinctionProb μ t + gwoSurvivalProb μ t = 1 := by
  rw [gwoExtinctionProb_def, gwoSurvivalProb_def]
  have hm : MeasurableSet {ω : List ℕ → ℕ × List ℕ | gwoPop ω t = 0} :=
    (measurable_gwoPop t) (measurableSet_singleton 0)
  have hcompl : {ω : List ℕ → ℕ × List ℕ | 0 < gwoPop ω t} =
      {ω : List ℕ → ℕ × List ℕ | gwoPop ω t = 0}ᶜ := by ext ω; simp [Nat.pos_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub hm, add_sub_cancel]

/-- At time $t = 0$, the extinction probability is $P(0) = 0$. -/
@[simp] theorem gwoExtinctionProb_zero (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    gwoExtinctionProb μ 0 = 0 := by
  rw [gwoExtinctionProb_def, Measure.real]
  have hae : {ω : List ℕ → ℕ × List ℕ | gwoPop ω 0 = 0} =ᵐ[gwoTreeMeasure μ] (∅ : Set _) := by
    filter_upwards [ae_all_orderedBirthLife μ] with ω hω
    simp [gwoPop_zero_of_pos ω (((isOrderedBirthLife_iff (ω [])).mp (hω [])).1)]
  rw [measure_congr hae, measure_empty, ENNReal.toReal_zero]

/-- At time $t = 0$, the survival probability is $Q(0) = 1$. -/
@[simp] theorem gwoSurvivalProb_zero (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    gwoSurvivalProb μ 0 = 1 := by
  have h := gwoExtinctionProb_add_gwoSurvivalProb μ 0; rw [gwoExtinctionProb_zero] at h; linarith

/-- The extinction probability $P(t)$ is monotone non-decreasing in $t \in \mathbb{N}$. -/
theorem gwoExtinctionProb_mono (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    Monotone (gwoExtinctionProb μ) := fun _ _ ht ↦ by
  rw [gwoExtinctionProb_def, gwoExtinctionProb_def, Measure.real, Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_all_orderedBirthLife μ] with ω hω h0; exact gwoPop_eq_zero_of_le hω ht h0

/-- The survival probability $Q(t)$ is antitone non-increasing in $t \in \mathbb{N}$. -/
theorem gwoSurvivalProb_anti (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] :
    Antitone (gwoSurvivalProb μ) := fun t₁ t₂ ht ↦ by
  linarith [gwoExtinctionProb_add_gwoSurvivalProb μ t₁,
    gwoExtinctionProb_add_gwoSurvivalProb μ t₂, gwoExtinctionProb_mono μ ht]

/-- Nonnegativity of `gwoExtinctionProbReal`. -/
theorem gwoExtinctionProbReal_nonneg (μ : Measure (ℕ × List ℕ)) (s : ℝ) :
    0 ≤ gwoExtinctionProbReal μ s := by rw [gwoExtinctionProbReal_def]; exact measureReal_nonneg

/-- Upper bound `gwoExtinctionProbReal μ s ≤ 1`. -/
theorem gwoExtinctionProbReal_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ] (s : ℝ) :
    gwoExtinctionProbReal μ s ≤ 1 := by rw [gwoExtinctionProbReal_def]; exact measureReal_le_one

/-- Nonnegativity of `gwoSurvivalProbReal`. -/
theorem gwoSurvivalProbReal_nonneg (μ : Measure (ℕ × List ℕ)) (s : ℝ) :
    0 ≤ gwoSurvivalProbReal μ s := by rw [gwoSurvivalProbReal_def]; exact measureReal_nonneg

/-- Upper bound `gwoSurvivalProbReal μ s ≤ 1`. -/
theorem gwoSurvivalProbReal_le_one (μ : Measure (ℕ × List ℕ)) [IsProbabilityMeasure μ] (s : ℝ) :
    gwoSurvivalProbReal μ s ≤ 1 := by rw [gwoSurvivalProbReal_def]; exact measureReal_le_one

/-- Complementary probabilities $P(s) + Q(s) = 1$ for real time $s \in \mathbb{R}$. -/
theorem gwoExtinctionProbReal_add_gwoSurvivalProbReal (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (s : ℝ) :
    gwoExtinctionProbReal μ s + gwoSurvivalProbReal μ s = 1 := by
  rw [gwoExtinctionProbReal_def, gwoSurvivalProbReal_def]
  have hm : MeasurableSet {ω : List ℕ → ℕ × List ℕ | gwoPopReal ω s = 0} :=
    (measurable_gwoPopReal s) (measurableSet_singleton 0)
  have hcompl : {ω : List ℕ → ℕ × List ℕ | 0 < gwoPopReal ω s} =
      {ω : List ℕ → ℕ × List ℕ | gwoPopReal ω s = 0}ᶜ := by ext ω; simp [Nat.pos_iff_ne_zero]
  rw [hcompl, probReal_compl_eq_one_sub hm, add_sub_cancel]

/-- Non-linear branching equation (3.2):
$P(t) = \mathrm{E}(\prod_{j=1}^N P(t - \tau_j); L \le t)$. -/
theorem gwoExtinctionProb_eq_integral (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] (t : ℕ) :
    gwoExtinctionProb μ t =
      ∫ r in {r : ℕ × List ℕ | r.1 ≤ t}, gwoDaughterExtinctionProd μ (t : ℝ) r ∂μ := by
  let Φ : (List ℕ → ℕ × List ℕ) → (ℕ × List ℕ) × (ℕ → List ℕ → ℕ × List ℕ) :=
    fun ω ↦ (ω [], fun i : ℕ ↦ gwoSubtree [i] ω)
  let ν : Measure (ℕ → List ℕ → ℕ × List ℕ) := Measure.infinitePi (fun _ : ℕ ↦ gwoTreeMeasure μ)
  let E : ℕ × List ℕ → ℕ → Set (List ℕ → ℕ × List ℕ) := fun r j ↦
    if 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ t then {ω' | gwoPop ω' (t - r.2.getD j 0) = 0} else univ
  let S : Set ((ℕ × List ℕ) × (ℕ → List ℕ → ℕ × List ℕ)) :=
    {p | p.1.1 ≤ t ∧ p.2 ∈ Set.pi (Finset.range p.1.2.length : Set ℕ) (E p.1)}
  have hE_meas : ∀ r j, MeasurableSet (E r j) := fun r j ↦ by
    dsimp only [E]; split_ifs
    · exact (measurable_gwoPop _) (measurableSet_singleton 0)
    · exact MeasurableSet.univ
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = ⋃ r ∈ {r : ℕ × List ℕ | r.1 ≤ t},
        ({r} : Set (ℕ × List ℕ)) ×ˢ Set.pi (Finset.range r.2.length : Set ℕ) (E r) := by
      ext ⟨r, g⟩; simp [S]
    rw [hS_eq]
    exact MeasurableSet.biUnion (to_countable _) fun r _ ↦ (measurableSet_singleton r).prod
      (MeasurableSet.pi (Finset.countable_toSet _) fun j _ ↦ hE_meas r j)
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_apply []).prodMk (measurable_pi_iff.mpr fun i ↦ measurable_gwoSubtree [i])
  have hpre : {ω : List ℕ → ℕ × List ℕ | gwoPop ω t = 0} = Φ ⁻¹' S := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Φ, S, E, Set.mem_pi, Finset.mem_coe]
    rw [gwoPop_def, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by by_contra hlt; simp [hlt] at h1, fun j hj ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨by simp [not_lt.mpr h1], fun j hj ↦ ?_⟩⟩
    · have hj' := h2 j hj; split_ifs at hj' ⊢ with hcond; exacts [hj', trivial]
    · have hj' := h2 j hj; split_ifs at hj' ⊢ with hcond; exacts [hj', rfl]
  rw [gwoExtinctionProb_def, hpre, Measure.real,
    ← Measure.map_apply hΦ_meas hS_meas, gwoTreeMeasure_map_root_subtree,
    Measure.prod_apply hS_meas]
  have hlt : ∀ r : ℕ × List ℕ,
      ({r : ℕ × List ℕ | r.1 ≤ t}.indicator
        (fun r ↦ ∏ j ∈ Finset.range r.2.length, (gwoTreeMeasure μ) (E r j))) r ≠ ⊤ := fun r ↦ by
    by_cases hr : r.1 ≤ t
    · rw [Set.indicator_of_mem hr]; exact ENNReal.prod_ne_top fun j _ ↦ measure_ne_top _ _
    · simp [hr]
  have hprod_eq : (∫⁻ r, ν (Prod.mk r ⁻¹' S) ∂μ).toReal =
      ∫ r, (({r : ℕ × List ℕ | r.1 ≤ t}.indicator
        (fun r ↦ ∏ j ∈ Finset.range r.2.length, ((gwoTreeMeasure μ) (E r j)).toReal)) r) ∂μ := by
    have h1 : ∀ r, ν (Prod.mk r ⁻¹' S) =
        ({r : ℕ × List ℕ | r.1 ≤ t}.indicator
          (fun r ↦ ∏ j ∈ Finset.range r.2.length, (gwoTreeMeasure μ) (E r j))) r := fun r ↦ by
      by_cases hr : r.1 ≤ t
      · have hpre_r : Prod.mk r ⁻¹' S = Set.pi (Finset.range r.2.length : Set ℕ) (E r) := by
          ext g; simp [S, hr]
        rw [Set.indicator_of_mem hr, hpre_r, Measure.infinitePi_pi _ fun j _ ↦ hE_meas r j]
      · have hpre_r : Prod.mk r ⁻¹' S = ∅ := by ext g; simp [S, hr]
        rw [Set.indicator_of_notMem hr, hpre_r, measure_empty]
    simp_rw [h1]
    rw [← integral_toReal (measurable_of_countable _).aemeasurable
      (Eventually.of_forall fun r ↦ (hlt r).lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    by_cases hr : r.1 ≤ t <;> simp [hr, ENNReal.toReal_prod]
  rw [hprod_eq, ← integral_indicator MeasurableSet.of_discrete]; refine integral_congr_ae ?_
  filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
  by_cases hrt : r.1 ≤ t
  · rw [Set.indicator_of_mem hrt, Set.indicator_of_mem hrt, gwoDaughterExtinctionProd_def]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hτ := orderedBirthLife_getD hr hj
    have hcond : 1 ≤ r.2.getD j 0 ∧ r.2.getD j 0 ≤ t := ⟨hτ.1, hτ.2.trans hrt⟩
    have hcast : (t : ℝ) - (r.2.getD j 0 : ℝ) = ((t - r.2.getD j 0 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hcond.2]
    have hE_eq : E r j = {ω' | gwoPop ω' (t - r.2.getD j 0) = 0} := by
      dsimp only [E]; simp only [hcond, and_self, ↓reduceIte]
    rw [hE_eq, hcast, gwoExtinctionProbReal_natCast, gwoExtinctionProb_def, Measure.real]
  · simp [hrt]

/-- Real-cast form of the branching equation (3.2) in terms of `gwoTruncExpect`. -/
theorem gwoExtinctionProb_eq_gwoTruncExpect (μ : Measure (ℕ × List ℕ)) [IsGWOLifeLaw μ] (t : ℕ) :
    gwoExtinctionProb μ t =
      gwoTruncExpect μ (t : ℝ) (gwoDaughterExtinctionProd μ (t : ℝ)) := by
  rw [gwoExtinctionProb_eq_integral, gwoTruncExpect_def]
  have hset : {r : ℕ × List ℕ | r.1 ≤ t} = {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := by
    ext r; simp
  rw [hset]

/-! ### 2. Lemma 4: Product-Difference Identities and Remainder Bounds -/

private lemma prod_one_sub_mem_Icc (s : Finset ℕ) (h : ℕ → ℝ)
    (h0 : ∀ m ∈ s, 0 ≤ h m) (h1 : ∀ m ∈ s, h m ≤ 1) :
    0 ≤ ∏ m ∈ s, (1 - h m) ∧ ∏ m ∈ s, (1 - h m) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have ⟨ih0, ih1⟩ := ih (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    exact ⟨by nlinarith, by nlinarith⟩

/-- First algebraic identity of Lemma 4:
$\prod_{j=1}^k (1 - g_j) - \prod_{j=1}^k (1 - f_j) = \sum_{j=1}^k (f_j - g_j) r_j$. -/
theorem prod_one_sub_sub_prod_one_sub_eq (k : ℕ) (f g : ℕ → ℝ) :
    (∏ j ∈ Finset.Icc 1 k, (1 - g j)) - (∏ j ∈ Finset.Icc 1 k, (1 - f j)) =
      ∑ j ∈ Finset.Icc 1 k, (f j - g j) * gwoProdCoeff k f g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotMem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnotMem, Finset.prod_insert hnotMem, Finset.sum_insert hnotMem]
    have htop : gwoProdCoeff (k + 1) f g (k + 1) = ∏ j ∈ Finset.Icc 1 k, (1 - g j) := by
      rw [gwoProdCoeff_def]
      have h1 : Finset.Ico 1 (k + 1) = Finset.Icc 1 k := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
      simp [h1]
    have hsum : (∑ j ∈ Finset.Icc 1 k, (f j - g j) * gwoProdCoeff (k + 1) f g j) =
        (∑ j ∈ Finset.Icc 1 k, (f j - g j) * gwoProdCoeff k f g j) * (1 - f (k + 1)) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj; rw [gwoProdCoeff_def, gwoProdCoeff_def]
      have hJ : Finset.Icc (j + 1) (k + 1) = insert (k + 1) (Finset.Icc (j + 1) k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hJnot : k + 1 ∉ Finset.Icc (j + 1) k := by simp
      rw [hJ, Finset.prod_insert hJnot]; ring
    rw [htop, hsum, ← ih]; ring

/-- Nonnegativity $0 \le r_j$ in Lemma 4. -/
theorem gwoProdCoeff_nonneg (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1) :
    0 ≤ gwoProdCoeff k f g j := by
  rw [gwoProdCoeff_def]; rw [Finset.mem_Icc] at hj
  refine mul_nonneg (Finset.prod_nonneg fun i hi ↦ ?_) (Finset.prod_nonneg fun i hi ↦ ?_)
  · rw [Finset.mem_Ico] at hi; linarith [hg1 i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)]
  · rw [Finset.mem_Icc] at hi; linarith [hf1 i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)]

/-- Upper bound $r_j \le 1$ in Lemma 4. -/
theorem gwoProdCoeff_le_one (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    (hf0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1)
    (hg0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ g i) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1) :
    gwoProdCoeff k f g j ≤ 1 := by
  rw [gwoProdCoeff_def]; rw [Finset.mem_Icc] at hj
  have hsub1 : Finset.Ico 1 j ⊆ Finset.Icc 1 k := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi; exact Finset.mem_Icc.mpr ⟨hi.1, by omega⟩
  have hsub2 : Finset.Icc (j + 1) k ⊆ Finset.Icc 1 k := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi; exact Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
  have ⟨hA0, hA1⟩ := prod_one_sub_mem_Icc (Finset.Ico 1 j) g
    (fun i hi ↦ hg0 i (hsub1 hi)) (fun i hi ↦ hg1 i (hsub1 hi))
  have ⟨hB0, hB1⟩ := prod_one_sub_mem_Icc (Finset.Icc (j + 1) k) f
    (fun i hi ↦ hf0 i (hsub2 hi)) (fun i hi ↦ hf1 i (hsub2 hi))
  nlinarith

private lemma sum_mul_prod_one_sub_Ico (a b : ℕ) (h : ℕ → ℝ) (hab : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, h i * ∏ m ∈ Finset.Ico a i, (1 - h m)) =
      1 - ∏ m ∈ Finset.Ico a b, (1 - h m) := by
  induction b with
  | zero => have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; simp
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hIco : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnot : b ∉ Finset.Ico a b := by simp
      rw [hIco, Finset.sum_insert hnot, Finset.prod_insert hnot, ih hle]; ring
    · have hab' : a = b + 1 := by omega
      subst hab'; simp

/-- Second algebraic identity of Lemma 4:
$1 - r_j = \sum_{i=1}^{j-1} g_i + \sum_{i=j+1}^k f_i - R_j$. -/
theorem one_sub_gwoProdCoeff_eq (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k) :
    1 - gwoProdCoeff k f g j =
      (∑ i ∈ Finset.Ico 1 j, g i) + (∑ i ∈ Finset.Icc (j + 1) k, f i) - gwoProdRem k f g j := by
  rw [Finset.mem_Icc] at hj; rw [gwoProdCoeff_def, gwoProdRem_def]
  have hset : Finset.Icc (j + 1) k = Finset.Ico (j + 1) (k + 1) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  have h1 : (∑ i ∈ Finset.Icc (j + 1) k, f i) -
      (∑ i ∈ Finset.Icc (j + 1) k, f i * (1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m))) =
      1 - ∏ m ∈ Finset.Icc (j + 1) k, (1 - f m) := by
    rw [← Finset.sum_sub_distrib, hset, ← sum_mul_prod_one_sub_Ico (j + 1) (k + 1) f (by omega)]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i ∈ Finset.Ico 1 j, g i) -
      (∑ i ∈ Finset.Ico 1 j,
        g i * (1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) *
          (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m)))) =
      (1 - ∏ m ∈ Finset.Ico 1 j, (1 - g m)) * (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m)) := by
    rw [← Finset.sum_sub_distrib, ← sum_mul_prod_one_sub_Ico 1 j g hj.1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Nonnegativity $R_j \ge 0$ in Lemma 4. -/
theorem gwoProdRem_nonneg (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    (hf0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1)
    (hg0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ g i) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1) :
    0 ≤ gwoProdRem k f g j := by
  rw [Finset.mem_Icc] at hj; rw [gwoProdRem_def]
  refine add_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (Finset.sum_nonneg fun i hi ↦ ?_)
  · rw [Finset.mem_Icc] at hi
    have hsub : Finset.Ico (j + 1) i ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have ⟨_, hP1⟩ := prod_one_sub_mem_Icc _ f (fun m hm ↦ hf0 m (hsub hm))
      (fun m hm ↦ hf1 m (hsub hm))
    exact mul_nonneg (hf0 i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)) (by linarith)
  · rw [Finset.mem_Ico] at hi
    have hsub1 : Finset.Ico 1 i ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    have hsub2 : Finset.Icc (j + 1) k ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
    have ⟨hA0, hA1⟩ := prod_one_sub_mem_Icc _ g (fun m hm ↦ hg0 m (hsub1 hm))
      (fun m hm ↦ hg1 m (hsub1 hm))
    have ⟨hB0, hB1⟩ := prod_one_sub_mem_Icc _ f (fun m hm ↦ hf0 m (hsub2 hm))
      (fun m hm ↦ hf1 m (hsub2 hm))
    exact mul_nonneg (hg0 i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)) (by nlinarith)

private lemma sum_le_card_mul (s : Finset ℕ) (h : ℕ → ℝ) (q : ℝ) (hq : ∀ m ∈ s, h m ≤ q) :
    ∑ m ∈ s, h m ≤ (s.card : ℝ) * q := by simpa using Finset.sum_le_sum hq

private lemma sum_Ico_add_sum_Icc_le (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    {q : ℝ} (hfq : ∀ i ∈ Finset.Icc 1 k, f i ≤ q) (hgq : ∀ i ∈ Finset.Icc 1 k, g i ≤ q) :
    (∑ i ∈ Finset.Ico 1 j, g i) + (∑ i ∈ Finset.Icc (j + 1) k, f i) ≤ ((k - 1 : ℕ) : ℝ) * q := by
  rw [Finset.mem_Icc] at hj
  have h1 : ∑ i ∈ Finset.Ico 1 j, g i ≤ ((j - 1 : ℕ) : ℝ) * q := by
    simpa using sum_le_card_mul (Finset.Ico 1 j) g q fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; exact hgq i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
  have h2 : ∑ i ∈ Finset.Icc (j + 1) k, f i ≤ ((k - j : ℕ) : ℝ) * q := by
    simpa [Nat.add_sub_add_right] using sum_le_card_mul (Finset.Icc (j + 1) k) f q fun i hi ↦ by
      rw [Finset.mem_Icc] at hi; exact hfq i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
  have hnat : ((j - 1 : ℕ) : ℝ) * q + ((k - j : ℕ) : ℝ) * q = ((k - 1 : ℕ) : ℝ) * q := by
    rw [← add_mul]
    exact congrArg (· * q) (by exact_mod_cast (by omega : (j - 1) + (k - j) = k - 1))
  linarith

/-- Linear upper bound $1 - r_j \le (k - 1) q$ from Lemma 4. -/
theorem one_sub_gwoProdCoeff_le (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    {q : ℝ} (hf0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1)
    (hg0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ g i) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1)
    (hfq : ∀ i ∈ Finset.Icc 1 k, f i ≤ q) (hgq : ∀ i ∈ Finset.Icc 1 k, g i ≤ q) :
    1 - gwoProdCoeff k f g j ≤ ((k - 1 : ℕ) : ℝ) * q := by
  linarith [one_sub_gwoProdCoeff_eq k f g hj, gwoProdRem_nonneg k f g hj hf0 hf1 hg0 hg1,
    sum_Ico_add_sum_Icc_le k f g hj hfq hgq]

/-- Linear upper bound $R_j \le k q$ from Lemma 4. -/
theorem gwoProdRem_le_mul (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    {q : ℝ} (hq : 0 ≤ q)
    (hf0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1)
    (hg0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ g i) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1)
    (hfq : ∀ i ∈ Finset.Icc 1 k, f i ≤ q) (hgq : ∀ i ∈ Finset.Icc 1 k, g i ≤ q) :
    gwoProdRem k f g j ≤ (k : ℝ) * q := by
  have hk : ((k - 1 : ℕ) : ℝ) * q ≤ (k : ℝ) * q :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le k 1)) hq
  linarith [one_sub_gwoProdCoeff_eq k f g hj, gwoProdCoeff_le_one k f g hj hf0 hf1 hg0 hg1,
    sum_Ico_add_sum_Icc_le k f g hj hfq hgq]

private lemma one_sub_prod_one_sub_le_sum (s : Finset ℕ) (h : ℕ → ℝ)
    (h0 : ∀ m ∈ s, 0 ≤ h m) (h1 : ∀ m ∈ s, h m ≤ 1) :
    1 - ∏ m ∈ s, (1 - h m) ≤ ∑ m ∈ s, h m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ h a := h0 a (Finset.mem_insert_self a s)
    have ha1 : h a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have ⟨_, hprod_le⟩ := prod_one_sub_mem_Icc s h
      (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    have ih' := ih (fun m hm ↦ h0 m (Finset.mem_insert_of_mem hm))
      (fun m hm ↦ h1 m (Finset.mem_insert_of_mem hm))
    nlinarith

/-- Quadratic upper bound $R_j \le k^2 q^2$ from Lemma 4. -/
theorem gwoProdRem_le_sq_mul (k : ℕ) (f g : ℕ → ℝ) {j : ℕ} (hj : j ∈ Finset.Icc 1 k)
    {q : ℝ} (hq : 0 ≤ q)
    (hf0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ f i) (hf1 : ∀ i ∈ Finset.Icc 1 k, f i ≤ 1)
    (hg0 : ∀ i ∈ Finset.Icc 1 k, 0 ≤ g i) (hg1 : ∀ i ∈ Finset.Icc 1 k, g i ≤ 1)
    (hfq : ∀ i ∈ Finset.Icc 1 k, f i ≤ q) (hgq : ∀ i ∈ Finset.Icc 1 k, g i ≤ q) :
    gwoProdRem k f g j ≤ (k : ℝ) ^ 2 * q ^ 2 := by
  rw [Finset.mem_Icc] at hj; rw [gwoProdRem_def]
  have hterm1 : ∀ i ∈ Finset.Icc (j + 1) k,
      f i * (1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m)) ≤ (k : ℝ) * q ^ 2 := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    have hsub : Finset.Ico (j + 1) i ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hsum_f : ∑ m ∈ Finset.Ico (j + 1) i, f m ≤ ((i - (j + 1) : ℕ) : ℝ) * q := by
      simpa using sum_le_card_mul (Finset.Ico (j + 1) i) f q (fun m hm ↦ hfq m (hsub hm))
    have hle1 : 1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m) ≤ (k : ℝ) * q :=
      ((one_sub_prod_one_sub_le_sum _ _ (fun m hm ↦ hf0 m (hsub hm))
        (fun m hm ↦ hf1 m (hsub hm))).trans hsum_f).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hq)
    have ⟨_, hP1⟩ := prod_one_sub_mem_Icc _ f (fun m hm ↦ hf0 m (hsub hm))
      (fun m hm ↦ hf1 m (hsub hm))
    have hfi0 : 0 ≤ f i := hf0 i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
    have hfi : f i ≤ q := hfq i (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
    nlinarith
  have hterm2 : ∀ i ∈ Finset.Ico 1 j,
      g i * (1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) * (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m))) ≤
        (k : ℝ) * q ^ 2 := fun i hi ↦ by
    rw [Finset.mem_Ico] at hi
    have hsub1 : Finset.Ico 1 i ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Ico] at hm; exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    have hsub2 : Finset.Icc (j + 1) k ⊆ Finset.Icc 1 k := fun m hm ↦ by
      rw [Finset.mem_Icc] at hm; exact Finset.mem_Icc.mpr ⟨by omega, hm.2⟩
    have ⟨hA_nn, hA_le⟩ := prod_one_sub_mem_Icc _ g (fun m hm ↦ hg0 m (hsub1 hm))
      (fun m hm ↦ hg1 m (hsub1 hm))
    have ⟨hB_nn, hB_le⟩ := prod_one_sub_mem_Icc _ f (fun m hm ↦ hf0 m (hsub2 hm))
      (fun m hm ↦ hf1 m (hsub2 hm))
    have hsum_g : ∑ m ∈ Finset.Ico 1 i, g m ≤ ((i - 1 : ℕ) : ℝ) * q := by
      simpa using sum_le_card_mul (Finset.Ico 1 i) g q (fun m hm ↦ hgq m (hsub1 hm))
    have h1A : 1 - ∏ m ∈ Finset.Ico 1 i, (1 - g m) ≤ ((i - 1 : ℕ) : ℝ) * q :=
      (one_sub_prod_one_sub_le_sum _ _ (fun m hm ↦ hg0 m (hsub1 hm))
        (fun m hm ↦ hg1 m (hsub1 hm))).trans hsum_g
    have hsum_f2 : ∑ m ∈ Finset.Icc (j + 1) k, f m ≤ ((k - j : ℕ) : ℝ) * q := by
      simpa [Nat.add_sub_add_right] using
        sum_le_card_mul (Finset.Icc (j + 1) k) f q (fun m hm ↦ hfq m (hsub2 hm))
    have h1B : 1 - ∏ m ∈ Finset.Icc (j + 1) k, (1 - f m) ≤ ((k - j : ℕ) : ℝ) * q :=
      (one_sub_prod_one_sub_le_sum _ _ (fun m hm ↦ hf0 m (hsub2 hm))
        (fun m hm ↦ hf1 m (hsub2 hm))).trans hsum_f2
    have hcast : ((i - 1 : ℕ) : ℝ) * q + ((k - j : ℕ) : ℝ) * q ≤ (k : ℝ) * q := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast (by omega : (i - 1) + (k - j) ≤ k)) hq
    have hle : 1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) *
        (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m)) ≤ (k : ℝ) * q := by nlinarith
    have hnn : 0 ≤ 1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) *
        (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m)) := by nlinarith
    have hgi0 : 0 ≤ g i := hg0 i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    have hgi : g i ≤ q := hgq i (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)
    nlinarith
  have hsum1 : ∑ i ∈ Finset.Icc (j + 1) k,
      f i * (1 - ∏ m ∈ Finset.Ico (j + 1) i, (1 - f m)) ≤
      ((k - j : ℕ) : ℝ) * ((k : ℝ) * q ^ 2) := by
    simpa [Nat.add_sub_add_right] using sum_le_card_mul _ _ ((k : ℝ) * q ^ 2) hterm1
  have hsum2 : ∑ i ∈ Finset.Ico 1 j,
      g i * (1 - (∏ m ∈ Finset.Ico 1 i, (1 - g m)) * (∏ m ∈ Finset.Icc (j + 1) k, (1 - f m))) ≤
      ((j - 1 : ℕ) : ℝ) * ((k : ℝ) * q ^ 2) := by
    simpa using sum_le_card_mul _ _ ((k : ℝ) * q ^ 2) hterm2
  have hcast : ((k - j : ℕ) : ℝ) + ((j - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (by omega : (k - j) + (j - 1) ≤ k)
  have hkq_nn : 0 ≤ (k : ℝ) * q ^ 2 := by positivity
  nlinarith

/-! ### 3. Second-Order Asymptotic of $\Phi(z)$ -/

private lemma integrable_offspringLength (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ)) μ :=
  IsCriticalGWOLaw.integrable_offspringSq.mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg r.2.length)]
      have h : r.2.length ≤ r.2.length * r.2.length := by
        cases r.2.length <;> simp [Nat.mul_succ]
      simpa [sq] using (Nat.cast_le (α := ℝ)).mpr h)

private def gwoPhiKernel (n : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ m ∈ Finset.range k, (1 - z) ^ m

private lemma mul_sum_range_one_sub_pow (k : ℕ) (z : ℝ) :
    z * ∑ m ∈ Finset.range k, (1 - z) ^ m = 1 - (1 - z) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private lemma mul_sum_range_one_sub_one_sub_pow (n : ℕ) (z : ℝ) :
    z * ∑ k ∈ Finset.range n, (1 - (1 - z) ^ k) = (1 - z) ^ n - 1 + (n : ℝ) * z := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ, Nat.cast_succ]; ring

private lemma one_sub_pow_sub_one_add_mul_eq (n : ℕ) (z : ℝ) :
    (1 - z) ^ n - 1 + (n : ℝ) * z = z ^ 2 * gwoPhiKernel n z := by
  rw [gwoPhiKernel, sq, mul_assoc, Finset.mul_sum]; simp_rw [mul_sum_range_one_sub_pow]
  exact (mul_sum_range_one_sub_one_sub_pow n z).symm

private lemma gwoPhiKernel_zero (n : ℕ) :
    gwoPhiKernel n 0 = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp [gwoPhiKernel]
  | succ n ih =>
    rw [gwoPhiKernel, Finset.sum_range_succ, ← gwoPhiKernel, ih, Nat.cast_succ]; simp; ring

private lemma gwoPhiKernel_nonneg {n : ℕ} {z : ℝ} (hz1 : z ≤ 1) : 0 ≤ gwoPhiKernel n z :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun m _ ↦ pow_nonneg (by linarith) m

private lemma gwoPhiKernel_le_sq {n : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    gwoPhiKernel n z ≤ (n : ℝ) ^ 2 := by
  have hle : gwoPhiKernel n z ≤ gwoPhiKernel n 0 :=
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
      simpa using pow_le_one₀ (by linarith) (by linarith)
  rw [gwoPhiKernel_zero] at hle; have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith

private lemma integrable_gwoPhi_integrand (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Integrable (fun r : ℕ × List ℕ ↦ (1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) μ := by
  have heq : (fun r : ℕ × List ℕ ↦ (1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z) =
      fun r ↦ z ^ 2 * gwoPhiKernel r.2.length z :=
    funext fun r ↦ one_sub_pow_sub_one_add_mul_eq r.2.length z
  rw [heq]
  refine (IsCriticalGWOLaw.integrable_offspringSq.const_mul (z ^ 2)).mono'
    (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun r ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg z) (gwoPhiKernel_nonneg hz1))]
  exact mul_le_mul_of_nonneg_left (gwoPhiKernel_le_sq hz0 hz1) (sq_nonneg z)

private lemma integral_gwoPhiKernel_zero (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    (∫ r : ℕ × List ℕ, gwoPhiKernel r.2.length 0 ∂μ) = offspringHalfVar μ := by
  have hsq : Integrable (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) μ := by
    have hEq : (fun r : ℕ × List ℕ ↦ ((r.2.length : ℝ) - 1) ^ 2) =
        fun r ↦ (r.2.length : ℝ) ^ 2 - 2 * (r.2.length : ℝ) + 1 := by ext r; ring
    rw [hEq]
    exact (IsCriticalGWOLaw.integrable_offspringSq.sub
      ((integrable_offspringLength μ).const_mul 2)).add (integrable_const 1)
  have hlin : Integrable (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) - 1) μ :=
    (integrable_offspringLength μ).sub (integrable_const 1)
  have hlin_int : (∫ r : ℕ × List ℕ, ((r.2.length : ℝ) - 1) ∂μ) = 0 := by
    rw [integral_sub (integrable_offspringLength μ) (integrable_const 1),
      ← offspringMean_def, IsCriticalGWOLaw.offspringMean_eq_one, integral_const]; simp
  have hEq : (fun r : ℕ × List ℕ ↦ gwoPhiKernel r.2.length 0) =
      fun r ↦ (((r.2.length : ℝ) - 1) ^ 2 + ((r.2.length : ℝ) - 1)) / 2 := by
    ext r; rw [gwoPhiKernel_zero]; ring
  rw [hEq, integral_div, integral_add hsq hlin, hlin_int, add_zero, offspringHalfVar_def]

/-- Second-order asymptotic (3.15): $\Phi(z) / z^2 \to b$ as $z \to 0^+$. -/
theorem tendsto_gwoPhi_div_sq (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    Tendsto (fun z : ℝ ↦ gwoPhi μ z / z ^ 2) (𝓝[>] 0) (𝓝 (offspringHalfVar μ)) := by
  have hdom : Tendsto (fun z : ℝ ↦ ∫ r : ℕ × List ℕ, gwoPhiKernel r.2.length z ∂μ)
      (𝓝[>] 0) (𝓝 (∫ r : ℕ × List ℕ, gwoPhiKernel r.2.length 0 ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
      (Eventually.of_forall fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      ?_ IsCriticalGWOLaw.integrable_offspringSq ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      exact Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (gwoPhiKernel_nonneg hz.2.le)]
        exact gwoPhiKernel_le_sq hz.1.le hz.2.le
    · refine Eventually.of_forall fun r ↦ ?_
      have hcont : Continuous (fun z : ℝ ↦ gwoPhiKernel r.2.length z) := by
        unfold gwoPhiKernel; fun_prop
      exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [integral_gwoPhiKernel_zero] at hdom; refine hdom.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
  have hz_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 hz.1.ne'
  have hEq : gwoPhi μ z = z ^ 2 * ∫ r : ℕ × List ℕ, gwoPhiKernel r.2.length z ∂μ := by
    rw [gwoPhi_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun r ↦
      one_sub_pow_sub_one_add_mul_eq r.2.length z)
  rw [hEq, mul_div_cancel_left₀ _ hz_ne]

/-- $\Phi(z)$ is monotone non-decreasing on $[0, 1]$. -/
theorem monotoneOn_gwoPhi (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    MonotoneOn (gwoPhi μ) (Set.Icc 0 1) := fun z₁ hz₁ z₂ hz₂ hz ↦ by
  rw [gwoPhi_def, gwoPhi_def]
  refine integral_mono (integrable_gwoPhi_integrand μ hz₁.1 hz₁.2)
    (integrable_gwoPhi_integrand μ hz₂.1 hz₂.2) fun r ↦ ?_
  rw [← mul_sum_range_one_sub_one_sub_pow r.2.length z₁,
    ← mul_sum_range_one_sub_one_sub_pow r.2.length z₂]
  refine mul_le_mul hz (Finset.sum_le_sum fun k _ ↦ ?_) (Finset.sum_nonneg fun k _ ↦ ?_) hz₂.1
  · have hpow : (1 - z₂) ^ k ≤ (1 - z₁) ^ k :=
      pow_le_pow_left₀ (by linarith [hz₂.2]) (by linarith) k
    linarith
  · have hpow1 : (1 - z₁) ^ k ≤ 1 :=
      pow_le_one₀ (by linarith [hz₁.2]) (by linarith [hz₁.1])
    linarith

/-- Quadratic lower bound on $[0, 1]$: there exists $c_0 > 0$ such that
$c_0 z^2 \le \Phi(z)$ for all $z \in [0, 1]$. -/
theorem exists_pos_mul_sq_le_gwoPhi (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ] :
    ∃ c₀ > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, c₀ * z ^ 2 ≤ gwoPhi μ z := by
  have hb : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos
  have hev : ∀ᶠ z in 𝓝[>] (0 : ℝ), offspringHalfVar μ / 2 < gwoPhi μ z / z ^ 2 :=
    (tendsto_gwoPhi_div_sq μ).eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_iff, mem_nhdsGT_iff_exists_Ioc_subset] at hev; rcases hev with ⟨δ', hδ', hsub⟩
  let δ : ℝ := min δ' 1
  have hδ0 : 0 < δ := lt_min hδ' zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right δ' 1
  refine ⟨(offspringHalfVar μ / 2) * δ ^ 2, by positivity, fun z hz ↦ ?_⟩
  rcases eq_or_lt_of_le hz.1 with rfl | hz_pos
  · simp
  · by_cases hzδ : z ≤ δ
    · have h1 : (offspringHalfVar μ / 2) * z ^ 2 ≤ gwoPhi μ z :=
        (le_div_iff₀ (sq_pos_of_pos hz_pos)).mp
          (hsub ⟨hz_pos, hzδ.trans (min_le_left δ' 1)⟩).le
      have hδ_sq : δ ^ 2 ≤ 1 := by nlinarith
      have h2 : (offspringHalfVar μ / 2) * δ ^ 2 ≤ offspringHalfVar μ / 2 := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg z)) h1
    · have hzδ' : δ < z := not_le.mp hzδ
      have h1 : (offspringHalfVar μ / 2) * δ ^ 2 ≤ gwoPhi μ δ :=
        (le_div_iff₀ (sq_pos_of_pos hδ0)).mp (hsub ⟨hδ0, min_le_left δ' 1⟩).le
      have hmono : gwoPhi μ δ ≤ gwoPhi μ z := monotoneOn_gwoPhi μ ⟨hδ0.le, hδ1⟩ hz hzδ'.le
      have hz_sq : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      have h2 : (offspringHalfVar μ / 2) * δ ^ 2 * z ^ 2 ≤
          (offspringHalfVar μ / 2) * δ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left hz_sq (by positivity)
      linarith

/-! ### 4. Lemma 1: Decomposition of $\Phi(h t^{-1})$ -/

private lemma meanGenerationLength_nonneg (μ : Measure (ℕ × List ℕ)) :
    0 ≤ meanGenerationLength μ := by
  rw [meanGenerationLength_def]; exact integral_nonneg fun r ↦ Nat.cast_nonneg r.2.sum

private lemma asymptoticSurvivalConst_nonneg (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] : 0 ≤ asymptoticSurvivalConst μ d := by
  rw [asymptoticSurvivalConst_def]
  have hb : 0 < offspringHalfVar μ := IsCriticalGWOLaw.offspringHalfVar_pos
  exact div_nonneg (add_nonneg (meanGenerationLength_nonneg μ) (Real.sqrt_nonneg _)) (by linarith)

private lemma gwoDaughterExtinctionProd_mem_Icc (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℝ) (r : ℕ × List ℕ) :
    0 ≤ gwoDaughterExtinctionProd μ t r ∧ gwoDaughterExtinctionProd μ t r ≤ 1 := by
  rw [gwoDaughterExtinctionProd_def]
  have hEq : (∏ j ∈ Finset.range r.2.length, gwoExtinctionProbReal μ (t - (r.2.getD j 0 : ℝ))) =
      ∏ j ∈ Finset.range r.2.length, (1 - gwoSurvivalProbReal μ (t - (r.2.getD j 0 : ℝ))) :=
    Finset.prod_congr rfl fun j _ ↦ by
      linarith [gwoExtinctionProbReal_add_gwoSurvivalProbReal μ (t - (r.2.getD j 0 : ℝ))]
  rw [hEq]
  exact prod_one_sub_mem_Icc _ _ (fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _)
    (fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)

private lemma integrable_gwoDaughterExtinctionProd (μ : Measure (ℕ × List ℕ))
    [IsProbabilityMeasure μ] (t : ℝ) : Integrable (gwoDaughterExtinctionProd μ t) μ :=
  (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      have ⟨h0, h1⟩ := gwoDaughterExtinctionProd_mem_Icc μ t r
      rw [Real.norm_of_nonneg h0]; exact h1)

private lemma integrable_gwoDaughterSurvivalSum (μ : Measure (ℕ × List ℕ))
    [IsCriticalGWOLaw μ] (t : ℝ) : Integrable (gwoDaughterSurvivalSum μ t) μ :=
  (integrable_offspringLength μ).mono' (measurable_of_countable _).aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by
      rw [gwoDaughterSurvivalSum_def,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ gwoSurvivalProbReal_nonneg μ _)]
      simpa using sum_le_card_mul (Finset.range r.2.length) _ 1
        fun _ _ ↦ gwoSurvivalProbReal_le_one μ _)

/-- Lemma 1: for $0 < u \le t$ and $t \ge h$,
$\Phi(h t^{-1}) = \mathrm{P}(L > t) + \mathrm{E}_u(\sum_{j=1}^N Q(t - \tau_j)) - Q(t) +
\mathrm{E}_u(W(t)) + D(u, t)$. -/
theorem gwoPhi_div_eq_lemma1 (μ : Measure (ℕ × List ℕ)) (d : ℝ) [IsCriticalGWOLaw μ]
    {u : ℝ} {t : ℕ} (hu0 : 0 < u) (hut : u ≤ (t : ℝ))
    (hth : asymptoticSurvivalConst μ d ≤ (t : ℝ)) :
    gwoPhi μ (asymptoticSurvivalConst μ d * (t : ℝ)⁻¹) =
      μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} +
        gwoTruncExpect μ u (gwoDaughterSurvivalSum μ (t : ℝ)) -
        gwoSurvivalProb μ t +
        gwoTruncExpect μ u (gwoW μ d (t : ℝ)) +
        gwoD μ d u (t : ℝ) := by
  have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le hu0 hut
  let z : ℝ := asymptoticSurvivalConst μ d * (t : ℝ)⁻¹
  have hz0 : 0 ≤ z := mul_nonneg (asymptoticSurvivalConst_nonneg μ d) (inv_nonneg.mpr ht_pos.le)
  have hz1 : z ≤ 1 := by dsimp only [z]; rw [← div_eq_mul_inv]; exact (div_le_one ht_pos).mpr hth
  let f₁ : ℕ × List ℕ → ℝ := fun r ↦ (1 - z) ^ r.2.length - 1 + (r.2.length : ℝ) * z
  let f₂ : ℕ × List ℕ → ℝ := gwoDaughterExtinctionProd μ (t : ℝ)
  let f₃ : ℕ × List ℕ → ℝ := gwoDaughterSurvivalSum μ (t : ℝ)
  let f₄ : ℕ × List ℕ → ℝ := gwoW μ d (t : ℝ)
  have hf₁ : Integrable f₁ μ := integrable_gwoPhi_integrand μ hz0 hz1
  have hf₂ : Integrable f₂ μ := integrable_gwoDaughterExtinctionProd μ (t : ℝ)
  have hf₃ : Integrable f₃ μ := integrable_gwoDaughterSurvivalSum μ (t : ℝ)
  have hf₄_eq : f₄ = fun r ↦ f₁ r + 1 - f₃ r - f₂ r := by
    ext r; dsimp only [f₁, f₂, f₃, f₄, z]; rw [gwoW_def]; ring
  have hf₄ : Integrable f₄ μ := by
    rw [hf₄_eq]; exact ((hf₁.add (integrable_const 1)).sub hf₃).sub hf₂
  let g₁ : ℕ × List ℕ → ℝ :=
    {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)}.indicator (fun _ ↦ (1 : ℝ))
  let g₂ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}.indicator f₃
  let g₃ : ℕ × List ℕ → ℝ :=
    fun r ↦ (1 : ℝ) - {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)}.indicator f₂ r
  let g₄ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u}.indicator f₄
  let g₅ : ℕ × List ℕ → ℝ :=
    {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)}.indicator (fun r ↦ 1 - f₂ r)
  let g₆ : ℕ × List ℕ → ℝ := {r : ℕ × List ℕ | u < (r.1 : ℝ)}.indicator f₁
  have hg₁ : Integrable g₁ μ := (integrable_const 1).indicator MeasurableSet.of_discrete
  have hg₂ : Integrable g₂ μ := hf₃.indicator MeasurableSet.of_discrete
  have hg₃ : Integrable g₃ μ := (integrable_const 1).sub (hf₂.indicator MeasurableSet.of_discrete)
  have hg₄ : Integrable g₄ μ := hf₄.indicator MeasurableSet.of_discrete
  have hg₅ : Integrable g₅ μ :=
    ((integrable_const 1).sub hf₂).indicator MeasurableSet.of_discrete
  have hg₆ : Integrable g₆ μ := hf₁.indicator MeasurableSet.of_discrete
  have hQ : gwoSurvivalProb μ t = ∫ r, g₃ r ∂μ := by
    have h1 := gwoExtinctionProb_add_gwoSurvivalProb μ t
    have h2 := gwoExtinctionProb_eq_gwoTruncExpect μ t
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete] at h2
    dsimp only [g₃]
    rw [integral_sub (integrable_const 1) (hf₂.indicator MeasurableSet.of_discrete),
      integral_const]
    have huniv : μ.real univ = 1 := by simp
    rw [smul_eq_mul, mul_one, huniv]; linarith
  have htail : μ.real {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} = ∫ r, g₁ r ∂μ := by
    dsimp only [g₁]
    rw [integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul, mul_one]
  have hD_eq : gwoD μ d u (t : ℝ) = (∫ r, g₅ r ∂μ) + (∫ r, g₆ r ∂μ) := by
    rw [gwoD_def, ← integral_indicator MeasurableSet.of_discrete,
      ← integral_indicator MeasurableSet.of_discrete]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    dsimp only [g₆, f₁, z]
    by_cases hr : u < (r.1 : ℝ)
    · simp only [Set.mem_ofPred_eq, hr, Set.indicator_of_mem]; ring
    · simp [hr]
  have hpt : ∀ r, f₁ r = ((g₁ r + g₂ r - g₃ r + g₄ r) + (g₅ r + g₆ r)) := fun r ↦ by
    have hf₄_r : f₄ r = f₁ r + 1 - f₃ r - f₂ r := congrFun hf₄_eq r
    dsimp only [g₁, g₂, g₃, g₄, g₅, g₆]
    by_cases hru : (r.1 : ℝ) ≤ u
    · have hrt : (r.1 : ℝ) ≤ (t : ℝ) := hru.trans hut
      have h1 : r ∉ {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} := not_lt.mpr hrt
      have h2 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
      have h5 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} :=
        fun h ↦ (not_lt.mpr hru) h.1
      have h6 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := not_lt.mpr hru
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Set.indicator_of_mem h3,
        Set.indicator_of_mem h2, Set.indicator_of_notMem h5, Set.indicator_of_notMem h6, hf₄_r]
      ring
    · have hru' : u < (r.1 : ℝ) := not_le.mp hru
      have h2 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ u} := hru
      have h6 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ)} := hru'
      by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ)
      · have h1 : r ∉ {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} := not_lt.mpr hrt
        have h3 : r ∈ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
        have h5 : r ∈ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} := ⟨hru', hrt⟩
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, Set.indicator_of_mem h3,
          Set.indicator_of_notMem h2, Set.indicator_of_mem h5, Set.indicator_of_mem h6]
        ring
      · have h1 : r ∈ {r : ℕ × List ℕ | (t : ℝ) < (r.1 : ℝ)} := not_le.mp hrt
        have h3 : r ∉ {r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ)} := hrt
        have h5 : r ∉ {r : ℕ × List ℕ | u < (r.1 : ℝ) ∧ (r.1 : ℝ) ≤ (t : ℝ)} := fun h ↦ hrt h.2
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Set.indicator_of_notMem h3,
          Set.indicator_of_notMem h2, Set.indicator_of_notMem h5, Set.indicator_of_mem h6]
        ring
  have hphi : gwoPhi μ (asymptoticSurvivalConst μ d * (t : ℝ)⁻¹) =
      ∫ r, ((g₁ r + g₂ r - g₃ r + g₄ r) + (g₅ r + g₆ r)) ∂μ := by
    rw [gwoPhi_def]; exact integral_congr_ae (Eventually.of_forall hpt)
  have h12 := integral_add hg₁ hg₂
  have h123 := integral_sub (hg₁.add hg₂) hg₃
  have h1234 := integral_add ((hg₁.add hg₂).sub hg₃) hg₄
  have h56 := integral_add hg₅ hg₆
  have h123456 := integral_add (((hg₁.add hg₂).sub hg₃).add hg₄) (hg₅.add hg₆)
  dsimp only [Pi.add_apply, Pi.sub_apply] at h12 h123 h1234 h56 h123456
  have hT2 : gwoTruncExpect μ u (gwoDaughterSurvivalSum μ (t : ℝ)) = ∫ r, g₂ r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  have hT4 : gwoTruncExpect μ u (gwoW μ d (t : ℝ)) = ∫ r, g₄ r ∂μ := by
    rw [gwoTruncExpect_def, ← integral_indicator MeasurableSet.of_discrete]
  linarith

/-! ### 5. Lemma 2: Tail Expectation of Offspring Number -/

private lemma tendsto_setIntegral_offspringSq_gt (μ : Measure (ℕ × List ℕ)) [IsCriticalGWOLaw μ]
    {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ)
      atTop (𝓝 0) := by
  simp_rw [← integral_indicator MeasurableSet.of_discrete]
  have h0 : (0 : ℝ) = ∫ _r : ℕ × List ℕ, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun r : ℕ × List ℕ ↦ (r.2.length : ℝ) ^ 2)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    IsCriticalGWOLaw.integrable_offspringSq
    (fun t ↦ Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
  · by_cases hr : (t : ℝ) * y < (r.1 : ℝ)
    · rw [Set.indicator_of_mem hr, Real.norm_of_nonneg (sq_nonneg _)]
    · rw [Set.indicator_of_notMem hr, norm_zero]; exact sq_nonneg _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ((r.1 : ℝ) / y))] with t ht
    have hle : (r.1 : ℝ) ≤ (t : ℝ) * y :=
      (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
    simp [not_lt.mpr hle]

private lemma eventually_sq_mul_measureReal_gt_le (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsProbabilityMeasure μ] (hd : HasLifespanTailIndex μ d) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ t : ℕ in atTop,
      (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} ≤
        (4 / y ^ 2) * (d + 1) := by
  have hev : ∀ᶠ k : ℕ in atTop,
      (k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1} < d + 1 :=
    (((hasLifespanTailIndex_iff μ d).mp hd).2).eventually (Iio_mem_nhds (by linarith))
  rw [eventually_atTop] at hev ⊢; rcases hev with ⟨K₀, hK₀⟩
  refine ⟨Nat.ceil (((K₀ + 2 : ℕ) : ℝ) / y), fun t ht ↦ ?_⟩
  let k : ℕ := Nat.floor ((t : ℝ) * y)
  have hty_ge : ((K₀ + 2 : ℕ) : ℝ) ≤ (t : ℝ) * y :=
    (div_le_iff₀ hy).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
  have hk_ge : K₀ + 2 ≤ k := Nat.le_floor hty_ge
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have ht_le : (t : ℝ) ≤ (2 / y) * (k : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]; linarith [Nat.lt_floor_add_one ((t : ℝ) * y)]
  have htsq_le : (t : ℝ) ^ 2 ≤ (4 / y ^ 2) * (k : ℝ) ^ 2 := by
    linarith [pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2,
      show ((2 / y) * (k : ℝ)) ^ 2 = (4 / y ^ 2) * (k : ℝ) ^ 2 by ring]
  have hsub : {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} ⊆ {r : ℕ × List ℕ | k < r.1} :=
    fun r hr ↦ by
      simp only [Set.mem_ofPred_eq] at hr ⊢; by_contra hle
      linarith [Nat.cast_le (α := ℝ).mpr (not_lt.mp hle),
        Nat.floor_le (by positivity : 0 ≤ (t : ℝ) * y)]
  have hm_le : μ.real {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)} ≤
      μ.real {r : ℕ × List ℕ | k < r.1} := measureReal_mono hsub (measure_ne_top μ _)
  have hk_bound : (k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1} ≤ d + 1 := (hK₀ k (by omega)).le
  calc (t : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}
      ≤ ((4 / y ^ 2) * (k : ℝ) ^ 2) * μ.real {r : ℕ × List ℕ | k < r.1} :=
        mul_le_mul htsq_le hm_le measureReal_nonneg (by positivity)
    _ = (4 / y ^ 2) * ((k : ℝ) ^ 2 * μ.real {r : ℕ × List ℕ | k < r.1}) := by ring
    _ ≤ (4 / y ^ 2) * (d + 1) := mul_le_mul_of_nonneg_left hk_bound (by positivity)

/-- Lemma 2: under (1.1) and (1.3), $\mathrm{E}(N; L > t y) = o(t^{-1})$ as
$t \to \infty$ for any fixed $y > 0$. -/
theorem tendsto_mul_integral_offspring_gt (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) {y : ℝ} (hy : 0 < y) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hd0 : 0 ≤ d := ((hasLifespanTailIndex_iff μ d).mp hd).1
  let C : ℝ := (4 / y ^ 2) * (d + 1)
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := (δ / 2) / (y * C)
  have hε : 0 < ε := by positivity
  have hev1 := eventually_sq_mul_measureReal_gt_le μ d hd hy
  have hev2 : ∀ᶠ t : ℕ in atTop,
      (y * ε)⁻¹ * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ^ 2 ∂μ <
        δ / 2 := by
    have ht := (tendsto_setIntegral_offspringSq_gt μ hy).const_mul (y * ε)⁻¹
    rw [mul_zero] at ht; exact ht.eventually (Iio_mem_nhds (by linarith))
  have hev := (eventually_ge_atTop 1).and (hev1.and hev2)
  rw [eventually_atTop] at hev; rcases hev with ⟨T, hT⟩
  refine ⟨T, fun t ht ↦ ?_⟩; rcases hT t ht with ⟨ht1, htail, hsq⟩
  let S : Set (ℕ × List ℕ) := {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht1
  have htye_pos : 0 < (t : ℝ) * y * ε := by positivity
  have hnn : 0 ≤ (t : ℝ) * ∫ r in S, (r.2.length : ℝ) ∂μ :=
    mul_nonneg ht_pos.le (setIntegral_nonneg MeasurableSet.of_discrete fun r _ ↦ Nat.cast_nonneg _)
  have hpt : ∀ r : ℕ × List ℕ,
      (r.2.length : ℝ) ≤ (t : ℝ) * y * ε + ((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) ^ 2 := fun r ↦ by
    by_cases hle : (r.2.length : ℝ) ≤ (t : ℝ) * y * ε
    · have : 0 ≤ ((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) ^ 2 := by positivity
      linarith
    · have hdiv : 1 ≤ ((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) := by
        rw [inv_mul_eq_div, one_le_div htye_pos]; exact (not_le.mp hle).le
      have hlen_nn : 0 ≤ (r.2.length : ℝ) := Nat.cast_nonneg _
      nlinarith
  have hint_le : (∫ r in S, (r.2.length : ℝ) ∂μ) ≤
      ((t : ℝ) * y * ε) * μ.real S +
        ((t : ℝ) * y * ε)⁻¹ * ∫ r in S, (r.2.length : ℝ) ^ 2 ∂μ := by
    have hI1 : IntegrableOn (fun _ : ℕ × List ℕ ↦ (t : ℝ) * y * ε) S μ :=
      (integrable_const _).integrableOn
    have hI2 : IntegrableOn
        (fun r : ℕ × List ℕ ↦ ((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) ^ 2) S μ :=
      (IsCriticalGWOLaw.integrable_offspringSq.const_mul _).integrableOn
    calc (∫ r in S, (r.2.length : ℝ) ∂μ)
        ≤ ∫ r in S, ((t : ℝ) * y * ε + ((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) ^ 2) ∂μ :=
          setIntegral_mono (integrable_offspringLength μ).integrableOn (hI1.add hI2) hpt
      _ = (∫ _r in S, ((t : ℝ) * y * ε) ∂μ) +
            ∫ r in S, (((t : ℝ) * y * ε)⁻¹ * (r.2.length : ℝ) ^ 2) ∂μ := integral_add hI1 hI2
      _ = ((t : ℝ) * y * ε) * μ.real S +
            ((t : ℝ) * y * ε)⁻¹ * ∫ r in S, (r.2.length : ℝ) ^ 2 ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm (μ.real S), integral_const_mul]
  have hmul_t : (t : ℝ) * ∫ r in S, (r.2.length : ℝ) ∂μ ≤
      y * ε * ((t : ℝ) ^ 2 * μ.real S) + (y * ε)⁻¹ * ∫ r in S, (r.2.length : ℝ) ^ 2 ∂μ := by
    have h1 := mul_le_mul_of_nonneg_left hint_le ht_pos.le
    have h2 : (t : ℝ) * (((t : ℝ) * y * ε)⁻¹ * ∫ r in S, (r.2.length : ℝ) ^ 2 ∂μ) =
        (y * ε)⁻¹ * ∫ r in S, (r.2.length : ℝ) ^ 2 ∂μ := by
      have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'; field_simp
    linarith
  have hyεC : y * ε * C = δ / 2 := by
    dsimp only [ε]; have : y * C ≠ 0 := by positivity
    field_simp
  have hfirst : y * ε * ((t : ℝ) ^ 2 * μ.real S) ≤ δ / 2 :=
    (mul_le_mul_of_nonneg_left htail (by positivity)).trans_eq hyεC
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith

/-! ### 6. Lemma 3: Asymptotic of Truncated Birth-Age Reciprocal Sum -/

private lemma sum_range_getD_eq_sum (l : List ℕ) :
    (∑ j ∈ Finset.range l.length, (l.getD j 0 : ℝ)) = (l.sum : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Nat.cast_add, ← ih, add_comm]
    simp

private lemma tendsto_finset_sum_atTop (s : Finset ℕ) (f : ℕ → ℕ → ℝ) (g : ℕ → ℝ)
    (h : ∀ j ∈ s, Tendsto (f j) atTop (𝓝 (g j))) :
    Tendsto (fun t : ℕ ↦ ∑ j ∈ s, f j t) atTop (𝓝 (∑ j ∈ s, g j)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Lemma 3: under (1.1), (1.3), and $a < \infty$, for any fixed $0 < y < 1$,
$t^2 \mathrm{E}_{t y}(\sum_{j=1}^N (\frac{1}{t - \tau_j} - \frac{1}{t})) \to a$ as
$t \to \infty$. -/
theorem tendsto_sq_mul_gwoTruncExpect_inv_sub (μ : Measure (ℕ × List ℕ)) (d : ℝ)
    [IsCriticalGWOLaw μ] (hd : HasLifespanTailIndex μ d) (ha : HasFiniteGenerationLength μ)
    {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    Tendsto (fun t : ℕ ↦
      (t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))))
      atTop (𝓝 (meanGenerationLength μ)) := by
  have ha_int : Integrable (fun r : ℕ × List ℕ ↦ (r.2.sum : ℝ)) μ :=
    (hasFiniteGenerationLength_iff μ).mp ha
  let F : ℕ → ℕ × List ℕ → ℝ := fun t r ↦
    ({r : ℕ × List ℕ | (r.1 : ℝ) ≤ (t : ℝ) * y}).indicator
      (fun r ↦ (t : ℝ) ^ 2 * ∑ j ∈ Finset.range r.2.length,
        (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ))) r
  have hF_eq : ∀ t : ℕ,
      (t : ℝ) ^ 2 * gwoTruncExpect μ ((t : ℝ) * y)
        (fun r ↦ ∑ j ∈ Finset.range r.2.length,
          ((1 / ((t : ℝ) - (r.2.getD j 0 : ℝ))) - (1 / (t : ℝ)))) =
      ∫ r : ℕ × List ℕ, F t r ∂μ := fun t ↦ by
    rw [gwoTruncExpect_def, ← integral_const_mul, ← integral_indicator MeasurableSet.of_discrete]
  simp_rw [hF_eq, meanGenerationLength_def]
  have htail := tendsto_mul_integral_offspring_gt μ d hd hy0
  have hdom : Tendsto (fun t : ℕ ↦ (∫ r : ℕ × List ℕ, F t r ∂μ) +
      (t : ℝ) * ∫ r in {r : ℕ × List ℕ | (t : ℝ) * y < (r.1 : ℝ)}, (r.2.length : ℝ) ∂μ)
      atTop (𝓝 ((∫ r : ℕ × List ℕ, (r.2.sum : ℝ) ∂μ) + 0)) := by
    refine Tendsto.add ?_ htail
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℕ × List ℕ ↦ (1 - y)⁻¹ * (r.2.sum : ℝ))
      (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
      (ha_int.const_mul (1 - y)⁻¹) (fun t ↦ ?_) ?_
    · filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r hr
      by_cases hrt : (r.1 : ℝ) ≤ (t : ℝ) * y
      · have hL1 : (1 : ℝ) ≤ (r.1 : ℝ) :=
          Nat.one_le_cast.mpr ((isOrderedBirthLife_iff r).mp hr).1
        have ht_pos : 0 < (t : ℝ) :=
          pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hL1.trans hrt)) hy0.le
        have h1y : 0 < 1 - y := sub_pos.mpr hy1
        have hterm_nn : ∀ j ∈ Finset.range r.2.length,
            0 ≤ (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) ∧
            (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) ≤
              (1 - y)⁻¹ * (r.2.getD j 0 : ℝ) := fun j hj ↦ by
          have hτ := orderedBirthLife_getD hr hj
          have hτ0 : 0 ≤ (r.2.getD j 0 : ℝ) := Nat.cast_nonneg _
          have hτty : (r.2.getD j 0 : ℝ) ≤ (t : ℝ) * y := (Nat.cast_le.mpr hτ.2).trans hrt
          have hsub_ge : (t : ℝ) * (1 - y) ≤ (t : ℝ) - (r.2.getD j 0 : ℝ) := by linarith
          have hsub_pos : 0 < (t : ℝ) - (r.2.getD j 0 : ℝ) :=
            lt_of_lt_of_le (mul_pos ht_pos h1y) hsub_ge
          have halg : (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) =
              ((t : ℝ) * (r.2.getD j 0 : ℝ)) / ((t : ℝ) - (r.2.getD j 0 : ℝ)) := by
            have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
            have hsub_ne : (t : ℝ) - (r.2.getD j 0 : ℝ) ≠ 0 := hsub_pos.ne'
            field_simp; ring
          rw [halg]; refine ⟨by positivity, ?_⟩
          calc ((t : ℝ) * (r.2.getD j 0 : ℝ)) / ((t : ℝ) - (r.2.getD j 0 : ℝ))
              ≤ ((t : ℝ) * (r.2.getD j 0 : ℝ)) / ((t : ℝ) * (1 - y)) :=
                div_le_div_of_nonneg_left (by positivity) (mul_pos ht_pos h1y) hsub_ge
            _ = (1 - y)⁻¹ * (r.2.getD j 0 : ℝ) := by
                have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
                have h1y_ne : 1 - y ≠ 0 := h1y.ne'
                field_simp
        have hF_val : F t r = ∑ j ∈ Finset.range r.2.length,
            (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)) := by
          dsimp only [F]; rw [Set.indicator_of_mem hrt, Finset.mul_sum]
        rw [hF_val, Real.norm_of_nonneg (Finset.sum_nonneg fun j hj ↦ (hterm_nn j hj).1)]
        calc ∑ j ∈ Finset.range r.2.length,
              (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ))
            ≤ ∑ j ∈ Finset.range r.2.length, (1 - y)⁻¹ * (r.2.getD j 0 : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ (hterm_nn j hj).2
          _ = (1 - y)⁻¹ * (r.2.sum : ℝ) := by rw [← Finset.mul_sum, sum_range_getD_eq_sum]
      · rw [show F t r = 0 from Set.indicator_of_notMem hrt _, norm_zero]
        have h1y : 0 < 1 - y := sub_pos.mpr hy1
        positivity
    · filter_upwards [IsGWOLifeLaw.ae_orderedBirthLife] with r _hr
      rw [← sum_range_getD_eq_sum r.2]
      have hlim : Tendsto (fun t : ℕ ↦
          ∑ j ∈ Finset.range r.2.length,
            (t : ℝ) ^ 2 * (1 / ((t : ℝ) - (r.2.getD j 0 : ℝ)) - 1 / (t : ℝ)))
          atTop (𝓝 (∑ j ∈ Finset.range r.2.length, (r.2.getD j 0 : ℝ))) := by
        refine tendsto_finset_sum_atTop _ _ _ fun j _hj ↦ ?_
        let τ : ℝ := (r.2.getD j 0 : ℝ)
        have hinv : Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun t : ℕ ↦ τ / (1 - τ * (t : ℝ)⁻¹)) atTop (𝓝 (τ / (1 - τ * 0))) :=
          tendsto_const_nhds.div (tendsto_const_nhds.sub (hinv.const_mul τ)) (by simp)
        simp only [mul_zero, sub_zero, div_one] at h1; refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (r.2.getD j 0)] with t ht
        have ht_pos : 0 < (t : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt ht)
        have hsub_pos : 0 < (t : ℝ) - τ := sub_pos.mpr (Nat.cast_lt.mpr ht)
        have ht_ne : (t : ℝ) ≠ 0 := ht_pos.ne'
        have hsub_ne : (t : ℝ) - τ ≠ 0 := hsub_pos.ne'
        have h1_ne : 1 - τ * (t : ℝ)⁻¹ ≠ 0 := by
          rw [← div_eq_mul_inv, sub_ne_zero]
          exact ((div_lt_one ht_pos).mpr (Nat.cast_lt.mpr ht)).ne'
        dsimp only [τ] at *; field_simp; ring
      refine hlim.congr' ?_
      filter_upwards [eventually_ge_atTop (Nat.ceil ((r.1 : ℝ) / y))] with t ht
      have hrt : (r.1 : ℝ) ≤ (t : ℝ) * y :=
        (div_le_iff₀ hy0).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr ht))
      dsimp only [F]; rw [Set.indicator_of_mem hrt, Finset.mul_sum]
  simpa using hdom.sub htail

end Papers.arxiv_2111_04274
