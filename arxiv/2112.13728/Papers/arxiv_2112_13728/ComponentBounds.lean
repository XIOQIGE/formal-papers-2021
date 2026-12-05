module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13728.WalkFactorization

import Mathlib.Probability.Independence.Integration

/-!
# Unique-Edge Vanishing and Higher-Excess Component Bounds

This module proves exact vanishing of centered walk-component expectations whenever an edge has
total multiplicity `1`, together with the truncation-exponent bound
`L^{-∑_{s ∈ C} q_s} |𝔼[∏_{s ∈ C} Z_{w_s}]| ≤ K_C * L^{(2 τ - 1) D_C - |V_C|}` for every
edge-connected component `C` of size `≥ 2` in arXiv:2112.13728v1 (Section 2).

## Main declarations

- `Papers.arxiv_2112_13728.integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge`:
  vanishing whenever a component has an edge of total multiplicity `1`.
- `Papers.arxiv_2112_13728.scaled_component_expectation_le`: quantitative moment bound
  for edge-connected components of size `≥ 2` under recentered truncation.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2, vanishing of
  walk families with unique edges and `O(L^{(2τ - 1) D - |V|})` truncation estimates.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-! ### Unique-Edge Vanishing and Higher-Excess Bounds -/

section ComponentBounds

private lemma integral_walkMonomial_mul_eq_zero_of_unique_edge {k N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {A : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hA_ind : IsJointDysonEntryArray A P) {B : ℝ} (hB : 0 ≤ B)
    (hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ B)
    (hA_zero : ∀ i a b, ∫ ω, A i a b ω ∂P = 0)
    (idx : Fin N → Fin k) {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
    (s₀ : Fin N) (j₀ : Fin (2 * q s₀))
    (hj₀_uniq : ∀ j : Fin (2 * q s₀), (w s₀).edgeAt j = (w s₀).edgeAt j₀ → j = j₀)
    {F_rest : Ω → ℝ} (hF_meas : Measurable[TauCeti.Probability.blockSigma
      (fun (e : ℕ × ℕ) ω (i : Fin k) ↦ A i e.1 e.2 ω)
      ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))] F_rest)
    {M_rest : ℝ} (hF_bd : ∀ ω, |F_rest ω| ≤ M_rest) :
    ∫ ω, walkMonomial (A (idx s₀)) (w s₀) ω * F_rest ω ∂P = 0 := by
  let _ := completeSpace_dyson 𝔽
  let e₀ := (w s₀).edgeAt j₀
  let g : (ℕ × ℕ) → Ω → (Fin k → 𝔽) := fun e ω i ↦ A i e.1 e.2 ω
  have hg_meas : ∀ e, Measurable (g e) := fun e ↦
    measurable_pi_iff.mpr fun i ↦ hA_ind.2.1 i e.1 e.2
  let coeff : (Fin (2 * q s₀) → Fin (dysonDim 𝔽)) → ℝ := fun u ↦
    dysonRe (List.ofFn fun j : Fin (2 * q s₀) ↦
      if decide (j.1 % 2 = 0) then star (dysonBasis (u j)) else dysonBasis (u j)).prod
  have hexp : ∀ ω, walkMonomial (A (idx s₀)) (w s₀) ω * F_rest ω =
      ∑ u : Fin (2 * q s₀) → Fin (dysonDim 𝔽),
        coeff u * (dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀) *
          ((∏ j ∈ Finset.univ.erase j₀,
              dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)) *
            F_rest ω)) := by
    intro ω
    have hre := dysonRe_signed_ofFn_prod_eq_sum
      (fun j : Fin (2 * q s₀) ↦ A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω)
      (fun j : Fin (2 * q s₀) ↦ decide (j.1 % 2 = 0))
    simp_rw [walkMonomial_def, walkStep_def]
    rw [hre, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    dsimp [coeff, e₀]
    ring
  have hdisj : Disjoint ({e₀} : Set (ℕ × ℕ)) ({e₀}ᶜ : Set (ℕ × ℕ)) :=
    disjoint_compl_right
  have hind_blocks := TauCeti.Probability.indep_blockSigma_of_disjoint hA_ind.2.2 hg_meas hdisj
  have h1_meas (u : Fin (2 * q s₀) → Fin (dysonDim 𝔽)) :
      Measurable[TauCeti.Probability.blockSigma g ({e₀} : Set (ℕ × ℕ))]
        (fun ω ↦ dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀)) :=
    ((PiLp.continuous_apply 2 _ (u j₀)).comp dysonBasis.repr.continuous).measurable.comp
      ((measurable_pi_apply (idx s₀)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := e₀)
          (S := ({e₀} : Set (ℕ × ℕ))) (Set.mem_singleton e₀)))
  have h2_meas (u : Fin (2 * q s₀) → Fin (dysonDim 𝔽)) :
      Measurable[TauCeti.Probability.blockSigma g ({e₀}ᶜ : Set (ℕ × ℕ))]
        (fun ω ↦ (∏ j ∈ Finset.univ.erase j₀,
            dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)) *
          F_rest ω) := by
    refine (Finset.measurable_prod (Finset.univ.erase j₀) fun j hj ↦ ?_).mul hF_meas
    have hj_ne : (w s₀).edgeAt j ≠ e₀ := fun h ↦
      (Finset.mem_erase.mp hj).1 (hj₀_uniq j h)
    exact ((PiLp.continuous_apply 2 _ (u j)).comp dysonBasis.repr.continuous).measurable.comp
      ((measurable_pi_apply (idx s₀)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (w s₀).edgeAt j)
          (S := ({e₀}ᶜ : Set (ℕ × ℕ))) hj_ne))
  have hint_prod (u : Fin (2 * q s₀) → Fin (dysonDim 𝔽)) :
      Integrable (fun ω ↦ dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀) *
        ((∏ j ∈ Finset.univ.erase j₀,
            dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)) *
          F_rest ω)) P := by
    have hm1 : Measurable fun ω ↦ dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀) :=
      ((PiLp.continuous_apply 2 _ (u j₀)).comp dysonBasis.repr.continuous).measurable.comp
        (hA_ind.2.1 _ _ _)
    have hm2 : Measurable fun ω ↦ (∏ j ∈ Finset.univ.erase j₀,
          dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)) *
        F_rest ω :=
      (h2_meas u).mono
        (TauCeti.Probability.blockSigma_le (Z := g) (S := _) fun e _ ↦ hg_meas e) le_rfl
    refine Integrable.of_bound (hm1.mul hm2).aestronglyMeasurable
      (B * (B ^ (2 * q s₀ - 1) * max M_rest 0))
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod]
    have hcoord_le (i' : Fin k) (a' b' : ℕ) (v : Fin (dysonDim 𝔽)) :
        |dysonBasis.repr (A i' a' b' ω) v| ≤ B :=
      ((PiLp.norm_apply_le (dysonBasis.repr (A i' a' b' ω)) v).trans_eq
        (dysonBasis.repr.norm_map _)).trans (hA_bd i' a' b' ω)
    have hcard_er : (Finset.univ.erase j₀ : Finset (Fin (2 * q s₀))).card = 2 * q s₀ - 1 := by
      simp
    refine mul_le_mul (hcoord_le _ _ _ _) (mul_le_mul ?_ ((hF_bd ω).trans (le_max_left _ _))
      (abs_nonneg _) (by positivity))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _)) (by positivity)
    calc
      ∏ j ∈ Finset.univ.erase j₀,
          |dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)|
          ≤ ∏ _j ∈ Finset.univ.erase j₀, B :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hcoord_le _ _ _ _
      _ = B ^ (2 * q s₀ - 1) := by rw [Finset.prod_const, hcard_er]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun u _ ↦ (hint_prod u).const_mul _]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  rw [integral_const_mul]
  have hind_u : IndepFun
      (fun ω ↦ dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀))
      (fun ω ↦ (∏ j ∈ Finset.univ.erase j₀,
          dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω) (u j)) *
        F_rest ω) P :=
    indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦
      (Indep_iff _ _ _).1 hind_blocks _ _ ((h1_meas u) hs) ((h2_meas u) ht)
  change coeff u * ∫ ω,
      ((fun ω' ↦ dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω') (u j₀)) *
        (fun ω' ↦ (∏ j ∈ Finset.univ.erase j₀,
            dysonBasis.repr (A (idx s₀) ((w s₀).edgeAt j).1 ((w s₀).edgeAt j).2 ω') (u j)) *
          F_rest ω')) ω ∂P = 0
  rw [hind_u.integral_mul_eq_mul_integral
    (((PiLp.continuous_apply 2 _ (u j₀)).comp dysonBasis.repr.continuous).measurable.comp
      (hA_ind.2.1 _ _ _)).aestronglyMeasurable
    ((h2_meas u).mono
      (TauCeti.Probability.blockSigma_le (Z := g) (S := _) fun e _ ↦ hg_meas e)
      le_rfl).aestronglyMeasurable]
  have hzero_coord : ∫ ω, dysonBasis.repr (A (idx s₀) e₀.1 e₀.2 ω) (u j₀) ∂P = 0 := by
    let Lmap : 𝔽 →L[ℝ] ℝ :=
      (EuclideanSpace.proj (u j₀)).comp
        (dysonBasis (𝔽 := 𝔽)).repr.toContinuousLinearEquiv.toContinuousLinearMap
    have hint_A : Integrable (A (idx s₀) e₀.1 e₀.2) P :=
      Integrable.of_bound (aestronglyMeasurable_dyson (hA_ind.2.1 _ _ _)) B
        (Filter.Eventually.of_forall fun ω ↦ hA_bd _ _ _ ω)
    change ∫ ω, Lmap (A (idx s₀) e₀.1 e₀.2 ω) ∂P = 0
    rw [Lmap.integral_comp_comm hint_A, hA_zero, map_zero]
  rw [hzero_coord, zero_mul, mul_zero]

/-- If a walk subset `C` contains an edge `e₀` of total multiplicity `1`, then the expectation of
the product of centered walk monomials over `C` vanishes identically. -/
theorem integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge {k N : ℕ} {Ω 𝔽 : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽]
    [MeasurableSpace 𝔽] [BorelSpace 𝔽] {A : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hA_ind : IsJointDysonEntryArray A P) {B : ℝ} (hB : 0 ≤ B)
    (hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ B)
    (hA_zero : ∀ i a b, ∫ ω, A i a b ω ∂P = 0)
    (idx : Fin N → Fin k) {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
    {C : Finset (Fin N)} {e₀ : ℕ × ℕ} (he₀ : totalEdgeMult w C e₀ = 1) :
    ∫ ω, (∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P = 0 := by
  have he₀_sum : ∑ s ∈ C, (w s).edgeMult e₀ = 1 := he₀
  obtain ⟨s₀, hs₀C, hs₀_pos⟩ : ∃ s ∈ C, 0 < (w s).edgeMult e₀ := by
    by_contra hnone; push Not at hnone
    have : ∑ s ∈ C, (w s).edgeMult e₀ = 0 :=
      Finset.sum_eq_zero fun s hs ↦ Nat.eq_zero_of_le_zero (hnone s hs)
    omega
  have hs₀_mult : (w s₀).edgeMult e₀ = 1 := by
    have hle : (w s₀).edgeMult e₀ ≤ ∑ s ∈ C, (w s).edgeMult e₀ :=
      Finset.single_le_sum (f := fun s ↦ (w s).edgeMult e₀) (fun _ _ ↦ Nat.zero_le _) hs₀C
    omega
  have hother_zero : ∀ s ∈ C, s ≠ s₀ → (w s).edgeMult e₀ = 0 := by
    intro s hs hne
    have hsum2 : (w s₀).edgeMult e₀ + (w s).edgeMult e₀ ≤ ∑ s' ∈ C, (w s').edgeMult e₀ := by
      rw [← Finset.add_sum_erase C (fun s' ↦ (w s').edgeMult e₀) hs₀C]
      exact Nat.add_le_add_left
        (Finset.single_le_sum (f := fun s' ↦ (w s').edgeMult e₀)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hs⟩)) _
    omega
  rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hs₀_mult
  obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hs₀_mult
  have hj₀_edge : (w s₀).edgeAt j₀ = e₀ := by
    have hmem0 : j₀ ∈ Finset.univ.filter fun j ↦ (w s₀).edgeAt j = e₀ := by
      rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
    exact (Finset.mem_filter.mp hmem0).2
  have hj₀_uniq : ∀ j : Fin (2 * q s₀), (w s₀).edgeAt j = e₀ → j = j₀ := fun j hj ↦ by
    have hm : j ∈ Finset.univ.filter fun j' ↦ (w s₀).edgeAt j' = e₀ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hj₀_eq, Finset.mem_singleton] at hm; exact hm
  let g : (ℕ × ℕ) → Ω → (Fin k → 𝔽) := fun e ω i ↦ A i e.1 e.2 ω
  have hc_zero : ∫ ω', walkMonomial (A (idx s₀)) (w s₀) ω' ∂P = 0 := by
    simpa using integral_walkMonomial_mul_eq_zero_of_unique_edge hA_ind hB hA_bd hA_zero
      idx w s₀ j₀ (fun j hj ↦ hj₀_uniq j (hj.trans hj₀_edge))
      (F_rest := fun _ ↦ (1 : ℝ)) measurable_const (M_rest := 1) (fun _ ↦ by norm_num)
  let F_rest : Ω → ℝ := fun ω ↦ ∏ s ∈ C.erase s₀, centeredWalkMonomial P (A (idx s)) (w s) ω
  have hF_meas : Measurable[TauCeti.Probability.blockSigma g
      ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))] F_rest := by
    refine Finset.measurable_prod (C.erase s₀) fun s hs ↦ ?_
    rcases Finset.mem_erase.mp hs with ⟨hne, hsC⟩
    have hsub_meas : Measurable[TauCeti.Probability.blockSigma g
        ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))]
        (walkMonomial (A (idx s)) (w s)) := by
      refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun j ↦ ?_)
      refine (measurable_walkStep _ measurable_id).comp ?_
      have he_ne : (w s).edgeAt j ≠ (w s₀).edgeAt j₀ := by
        intro heq
        rw [hj₀_edge] at heq
        have hpos : 0 < (w s).edgeMult e₀ := by
          rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
        have := hother_zero s hsC hne
        omega
      exact (measurable_pi_apply (idx s)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (w s).edgeAt j)
          (S := ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))) he_ne)
    exact hsub_meas.sub measurable_const
  have hF_bd : ∀ ω, |F_rest ω| ≤ ∏ s ∈ C.erase s₀, 2 * B ^ (2 * q s) := fun ω ↦ by
    rw [Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
      abs_centeredWalkMonomial_le (hA_ind.2.1 _) (hA_bd _) _ ω
  have hsplit : (fun ω ↦ ∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) =
      fun ω ↦ walkMonomial (A (idx s₀)) (w s₀) ω * F_rest ω := by
    ext1 ω
    rw [← Finset.mul_prod_erase C _ hs₀C]
    simp [centeredWalkMonomial_def, hc_zero, F_rest]
  rw [hsplit]
  exact integral_walkMonomial_mul_eq_zero_of_unique_edge hA_ind hB hA_bd hA_zero
    idx w s₀ j₀ (fun j hj ↦ hj₀_uniq j (hj.trans hj₀_edge)) hF_meas hF_bd

private lemma abs_integral_prod_walkMonomial_le {k N : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {A : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hA_ind : IsJointDysonEntryArray A P) {B : ℝ} (hB : 0 ≤ B)
    (hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ B)
    (hA_zero : ∀ i a b, ∫ ω, A i a b ω ∂P = 0)
    {K₀ : ℝ} (hK₀ : 1 ≤ K₀)
    (hA_mom4 : ∀ i a b m_exp, ∫ ω, ‖A i a b ω‖ ^ m_exp ∂P ≤ B ^ (m_exp - 4) * K₀)
    (idx : Fin N → Fin k) {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
    (T : Finset (Fin N)) :
    |∫ ω, (∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) ∂P| ≤
      (∏ e ∈ unionEdgeFinset w T, ((totalEdgeMult w T e : ℝ) * K₀)) *
        B ^ (∑ e ∈ unionEdgeFinset w T, (totalEdgeMult w T e - 4)) := by
  by_cases hex_uniq : ∃ e ∈ unionEdgeFinset w T, totalEdgeMult w T e = 1
  · rcases hex_uniq with ⟨e₀, _, he₀⟩
    obtain ⟨s₀, hs₀T, hs₀_pos⟩ : ∃ s ∈ T, 0 < (w s).edgeMult e₀ := by
      by_contra hnone; push Not at hnone
      have : ∑ s ∈ T, (w s).edgeMult e₀ = 0 :=
        Finset.sum_eq_zero fun s hs ↦ Nat.eq_zero_of_le_zero (hnone s hs)
      change ∑ s ∈ T, (w s).edgeMult e₀ = 1 at he₀; omega
    have hs₀_mult : (w s₀).edgeMult e₀ = 1 := by
      have hle : (w s₀).edgeMult e₀ ≤ ∑ s ∈ T, (w s).edgeMult e₀ :=
        Finset.single_le_sum (f := fun s ↦ (w s).edgeMult e₀) (fun _ _ ↦ Nat.zero_le _) hs₀T
      change ∑ s ∈ T, (w s).edgeMult e₀ = 1 at he₀; omega
    have hother_zero : ∀ s ∈ T, s ≠ s₀ → (w s).edgeMult e₀ = 0 := by
      intro s hs hne
      have hsum2 : (w s₀).edgeMult e₀ + (w s).edgeMult e₀ ≤ ∑ s' ∈ T, (w s').edgeMult e₀ := by
        rw [← Finset.add_sum_erase T (fun s' ↦ (w s').edgeMult e₀) hs₀T]
        exact Nat.add_le_add_left
          (Finset.single_le_sum (f := fun s' ↦ (w s').edgeMult e₀)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne, hs⟩)) _
      change ∑ s ∈ T, (w s).edgeMult e₀ = 1 at he₀; omega
    rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt] at hs₀_mult
    obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hs₀_mult
    have hj₀_edge : (w s₀).edgeAt j₀ = e₀ := by
      have hmem0 : j₀ ∈ Finset.univ.filter fun j ↦ (w s₀).edgeAt j = e₀ := by
        rw [hj₀_eq]; exact Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp hmem0).2
    have hj₀_uniq : ∀ j : Fin (2 * q s₀), (w s₀).edgeAt j = e₀ → j = j₀ := fun j hj ↦ by
      have hm : j ∈ Finset.univ.filter fun j' ↦ (w s₀).edgeAt j' = e₀ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hj₀_eq, Finset.mem_singleton] at hm; exact hm
    let g : (ℕ × ℕ) → Ω → (Fin k → 𝔽) := fun e ω i ↦ A i e.1 e.2 ω
    let F_rest : Ω → ℝ := fun ω ↦ ∏ s ∈ T.erase s₀, walkMonomial (A (idx s)) (w s) ω
    have hF_meas : Measurable[TauCeti.Probability.blockSigma g
        ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))] F_rest := by
      refine Finset.measurable_prod (T.erase s₀) fun s hs ↦ ?_
      rcases Finset.mem_erase.mp hs with ⟨hne, hsT⟩
      refine continuous_dysonRe.measurable.comp (measurable_list_ofFn_prod_dyson fun j ↦ ?_)
      refine (measurable_walkStep _ measurable_id).comp ?_
      have he_ne : (w s).edgeAt j ≠ (w s₀).edgeAt j₀ := by
        intro heq; rw [hj₀_edge] at heq
        have hpos : 0 < (w s).edgeMult e₀ := by
          rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
        have := hother_zero s hsT hne; omega
      exact (measurable_pi_apply (idx s)).comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := g) (i := (w s).edgeAt j)
          (S := ({(w s₀).edgeAt j₀}ᶜ : Set (ℕ × ℕ))) he_ne)
    have hF_bd : ∀ ω, |F_rest ω| ≤ ∏ s ∈ T.erase s₀, B ^ (2 * q s) := fun ω ↦ by
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
        abs_walkMonomial_le (hA_bd _) _ ω
    have hsplit : (fun ω ↦ ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) =
        fun ω ↦ walkMonomial (A (idx s₀)) (w s₀) ω * F_rest ω := by
      ext1 ω; rw [← Finset.mul_prod_erase T _ hs₀T]
    have h0 : ∫ ω, (∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) ∂P = 0 := by
      rw [hsplit]
      exact integral_walkMonomial_mul_eq_zero_of_unique_edge hA_ind hB hA_bd hA_zero
        idx w s₀ j₀ (fun j hj ↦ hj₀_uniq j (hj.trans hj₀_edge)) hF_meas hF_bd
    rw [h0, abs_zero]
    positivity
  · push Not at hex_uniq
    let idxSet := T.sigma fun s ↦ (Finset.univ : Finset (Fin (2 * q s)))
    let E_T := unionEdgeFinset w T
    have hE_eq : idxSet.image (fun x ↦ (w x.1).edgeAt x.2) = E_T := by
      ext e
      simp only [idxSet, E_T, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, and_true,
        mem_unionEdgeFinset, BipartiteClosedWalk.mem_edgeFinset,
        BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt, Finset.card_pos,
        Finset.filter_nonempty_iff]
      constructor
      · rintro ⟨⟨s, j⟩, hsT, rfl⟩; exact ⟨s, hsT, j, trivial, rfl⟩
      · rintro ⟨s, hsT, j, _, rfl⟩; exact ⟨⟨s, j⟩, hsT, rfl⟩
    have hmult_eq (e : ℕ × ℕ) :
        (idxSet.filter fun x ↦ (w x.1).edgeAt x.2 = e).card = totalEdgeMult w T e := by
      rw [totalEdgeMult_def]
      have hcard_sigma :
          (T.sigma fun s ↦ Finset.univ.filter fun j : Fin (2 * q s) ↦ (w s).edgeAt j = e).card =
            ∑ s ∈ T, (w s).edgeMult e := by
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [BipartiteClosedWalk.edgeMult_eq_card_filter_edgeAt]
      rw [← hcard_sigma]
      congr 1; ext ⟨s, j⟩; simp [idxSet]
    let f_e : E_T → (Fin k → 𝔽) → ℝ := fun e y ↦
      ∏ x ∈ idxSet.filter (fun x ↦ (w x.1).edgeAt x.2 = e.1), ‖y (idx x.1)‖
    have hpt : ∀ ω, |∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω| ≤
        ∏ e : E_T, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) := fun ω ↦ by
      rw [Finset.abs_prod]
      calc
        ∏ s ∈ T, |walkMonomial (A (idx s)) (w s) ω|
            ≤ ∏ s ∈ T, ∏ j : Fin (2 * q s),
                ‖A (idx s) ((w s).edgeAt j).1 ((w s).edgeAt j).2 ω‖ := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ ?_
              refine (abs_dysonRe_list_prod_le _).trans ?_
              simp [List.map_ofFn, List.prod_ofFn, Function.comp_def, norm_walkStep]
        _ = ∏ x ∈ idxSet, ‖A (idx x.1) ((w x.1).edgeAt x.2).1 ((w x.1).edgeAt x.2).2 ω‖ :=
              Finset.prod_sigma' T _ _
        _ = ∏ e ∈ idxSet.image (fun x ↦ (w x.1).edgeAt x.2),
              ∏ x ∈ idxSet.filter (fun x ↦ (w x.1).edgeAt x.2 = e), ‖A (idx x.1) e.1 e.2 ω‖ := by
              rw [← Finset.prod_fiberwise_of_maps_to (t := idxSet.image fun x ↦ (w x.1).edgeAt x.2)
                (g := fun x ↦ (w x.1).edgeAt x.2) (fun x hx ↦ Finset.mem_image_of_mem _ hx)]
              exact Finset.prod_congr rfl fun e _ ↦ Finset.prod_congr rfl fun x hx ↦ by
                rw [(Finset.mem_filter.mp hx).2]
        _ = ∏ e : E_T, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) := by
              rw [hE_eq, ← Finset.prod_coe_sort E_T]
    have hf_meas (e : E_T) : Measurable (f_e e) :=
      Finset.measurable_prod _ fun x _ ↦
        continuous_norm.measurable.comp (measurable_pi_apply (idx x.1))
    have hf_int_le (e : E_T) :
        ∫ ω, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) ∂P ≤
          (totalEdgeMult w T e.1 : ℝ) * K₀ * B ^ (totalEdgeMult w T e.1 - 4) := by
      let S_e := idxSet.filter fun x ↦ (w x.1).edgeAt x.2 = e.1
      have hSe_card : S_e.card = totalEdgeMult w T e.1 := hmult_eq e.1
      have hSe_pos : 0 < S_e.card := hSe_card ▸ (mem_unionEdgeFinset_iff_pos w T e.1).mp e.2
      have hSe_ne : S_e.Nonempty := Finset.card_pos.mp hSe_pos
      have hdom : ∀ ω, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) ≤
          ∑ x ∈ S_e, ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1) := fun ω ↦ by
        obtain ⟨x₀, hx₀S, hx₀⟩ := Finset.exists_max_image S_e
          (fun x ↦ ‖A (idx x.1) e.1.1 e.1.2 ω‖) hSe_ne
        calc
          f_e e (fun i ↦ A i e.1.1 e.1.2 ω)
              ≤ ∏ _x ∈ S_e, ‖A (idx x₀.1) e.1.1 e.1.2 ω‖ :=
                Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x hx ↦ hx₀ x hx
          _ = ‖A (idx x₀.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1) := by
                rw [Finset.prod_const, hSe_card]
          _ ≤ ∑ x ∈ S_e, ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1) :=
                Finset.single_le_sum
                  (f := fun x ↦ ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1))
                  (fun _ _ ↦ pow_nonneg (norm_nonneg _) _) hx₀S
      have hint_lhs : Integrable (fun ω ↦ f_e e (fun i ↦ A i e.1.1 e.1.2 ω)) P :=
        Integrable.of_bound ((hf_meas e).comp
          (measurable_pi_iff.mpr fun i ↦ hA_ind.2.1 i e.1.1 e.1.2)).aestronglyMeasurable
          (B ^ (totalEdgeMult w T e.1))
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
            calc
              f_e e (fun i ↦ A i e.1.1 e.1.2 ω)
                  ≤ ∏ _x ∈ S_e, B :=
                    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ hA_bd _ _ _ ω
              _ = B ^ (totalEdgeMult w T e.1) := by rw [Finset.prod_const, hSe_card])
      have hint_rhs : Integrable
          (fun ω ↦ ∑ x ∈ S_e, ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1)) P :=
        integrable_finsetSum S_e fun x _ ↦
          Integrable.of_bound
            ((continuous_norm.pow _).measurable.comp (hA_ind.2.1 _ _ _)).aestronglyMeasurable
            (B ^ (totalEdgeMult w T e.1))
            (Filter.Eventually.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _ _ ω) _)
      calc
        ∫ ω, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) ∂P
            ≤ ∫ ω, ∑ x ∈ S_e, ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1) ∂P :=
              integral_mono hint_lhs hint_rhs hdom
        _ = ∑ x ∈ S_e, ∫ ω, ‖A (idx x.1) e.1.1 e.1.2 ω‖ ^ (totalEdgeMult w T e.1) ∂P :=
              integral_finsetSum S_e fun x _ ↦
                Integrable.of_bound
                  ((continuous_norm.pow _).measurable.comp (hA_ind.2.1 _ _ _)).aestronglyMeasurable
                  (B ^ (totalEdgeMult w T e.1))
                  (Filter.Eventually.of_forall fun ω ↦ by
                    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
                    exact pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _ _ ω) _)
        _ ≤ ∑ _x ∈ S_e, (B ^ (totalEdgeMult w T e.1 - 4) * K₀) :=
              Finset.sum_le_sum fun x _ ↦ hA_mom4 _ _ _ _
        _ = (totalEdgeMult w T e.1 : ℝ) * K₀ * B ^ (totalEdgeMult w T e.1 - 4) := by
              rw [Finset.sum_const, hSe_card, nsmul_eq_mul]; ring
    have hind_sub : iIndepFun (fun (e : E_T) ω i ↦ A i e.1.1 e.1.2 ω) P :=
      hA_ind.2.2.precomp (g := fun e : E_T ↦ e.1) Subtype.val_injective
    have hint_L : Integrable (fun ω ↦ ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) P :=
      Integrable.of_bound
        (Finset.measurable_prod T fun s _ ↦
          measurable_walkMonomial (hA_ind.2.1 _) _).aestronglyMeasurable
        (∏ s ∈ T, B ^ (2 * q s))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, Finset.abs_prod]
          exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
            abs_walkMonomial_le (hA_bd _) _ ω)
    have hint_R : Integrable (fun ω ↦ ∏ e : E_T, f_e e (fun i ↦ A i e.1.1 e.1.2 ω)) P :=
      Integrable.of_bound
        (Finset.measurable_prod Finset.univ fun e _ ↦ (hf_meas e).comp
          (measurable_pi_iff.mpr fun i ↦ hA_ind.2.1 i e.1.1 e.1.2)).aestronglyMeasurable
        (∏ e : E_T, B ^ (totalEdgeMult w T e.1))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
          refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            fun e _ ↦ ?_
          calc
            f_e e (fun i ↦ A i e.1.1 e.1.2 ω)
                ≤ ∏ _x ∈ idxSet.filter (fun x ↦ (w x.1).edgeAt x.2 = e.1), B :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun x _ ↦ hA_bd _ _ _ ω
            _ = B ^ (totalEdgeMult w T e.1) := by rw [Finset.prod_const, hmult_eq])
    calc
      |∫ ω, (∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) ∂P|
          ≤ ∫ ω, |∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ ω, ∏ e : E_T, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) ∂P :=
            integral_mono hint_L.abs hint_R hpt
      _ = ∏ e : E_T, ∫ ω, f_e e (fun i ↦ A i e.1.1 e.1.2 ω) ∂P :=
            hind_sub.integral_fun_prod_comp (f := f_e)
              (fun e ↦ (measurable_pi_iff.mpr fun i ↦ hA_ind.2.1 i e.1.1 e.1.2).aemeasurable)
              (fun e ↦ (hf_meas e).aestronglyMeasurable)
      _ ≤ ∏ e : E_T, ((totalEdgeMult w T e.1 : ℝ) * K₀ * B ^ (totalEdgeMult w T e.1 - 4)) :=
            Finset.prod_le_prod₀
              (fun e _ ↦ integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              fun e _ ↦ hf_int_le e
      _ = (∏ e ∈ E_T, ((totalEdgeMult w T e : ℝ) * K₀)) *
            B ^ (∑ e ∈ E_T, (totalEdgeMult w T e - 4)) := by
            rw [Finset.prod_coe_sort E_T
              (fun e ↦ (totalEdgeMult w T e : ℝ) * K₀ * B ^ (totalEdgeMult w T e - 4)),
              Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

private lemma sub_four_sum_le_of_subset {N : ℕ} {q : Fin N → ℕ}
    (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s))
    {C T : Finset (Fin N)} (hTC : T ⊆ C) :
    (∑ e ∈ unionEdgeFinset w T, (totalEdgeMult w T e - 4)) +
        ∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4) ≤
      ∑ e ∈ unionEdgeFinset w C, (totalEdgeMult w C e - 4) := by
  let E_C := unionEdgeFinset w C
  let E_T := unionEdgeFinset w T
  have hET_sub : E_T ⊆ E_C := Finset.biUnion_subset_biUnion_of_subset_left _ hTC
  have h1 : (∑ e ∈ E_T, (totalEdgeMult w T e - 4)) =
      ∑ e ∈ E_C, (if e ∈ E_T then totalEdgeMult w T e - 4 else 0) := by
    rw [← Finset.sum_subset hET_sub (fun e _ he ↦ by simp [he])]
    refine Finset.sum_congr rfl fun e he ↦ by simp [he]
  have h2 : (∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) =
      ∑ e ∈ E_C, ∑ s ∈ C \ T, (if e ∈ (w s).edgeFinset then (w s).edgeMult e - 4 else 0) := by
    have h2_each : ∀ s ∈ C \ T, (∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) =
        ∑ e ∈ E_C, (if e ∈ (w s).edgeFinset then (w s).edgeMult e - 4 else 0) := by
      intro s hs
      have hsub : (w s).edgeFinset ⊆ E_C :=
        Finset.subset_biUnion_of_mem (fun i ↦ (w i).edgeFinset) (Finset.mem_sdiff.mp hs).1
      rw [← Finset.sum_subset hsub (fun e _ he ↦ by simp [he])]
      refine Finset.sum_congr rfl fun e he ↦ by simp [he]
    rw [Finset.sum_congr rfl h2_each, Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have haux : ∀ S : Finset (Fin N),
      (if e ∈ E_T then totalEdgeMult w T e - 4 else 0) +
          ∑ s ∈ S, (if e ∈ (w s).edgeFinset then (w s).edgeMult e - 4 else 0) ≤
        (totalEdgeMult w T e + ∑ s ∈ S, (w s).edgeMult e) - 4 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, add_zero]
      split_ifs <;> omega
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.sum_insert hs]
      have hdh : (∑ x ∈ S, if e ∈ (w x).edgeFinset then (w x).edgeMult e - 4 else 0) ≤
          ∑ x ∈ S, (w x).edgeMult e :=
        Finset.sum_le_sum fun x _ ↦ by split_ifs <;> omega
      split_ifs <;> omega
  have hS := haux (C \ T)
  have htot : totalEdgeMult w T e + ∑ s ∈ C \ T, (w s).edgeMult e = totalEdgeMult w C e := by
    simp_rw [totalEdgeMult_def]
    rw [add_comm, Finset.sum_sdiff hTC]
  rwa [htot] at hS

/-- Uniform quantitative moment bound for any edge-connected component `C` of size `≥ 2` under
recentered truncation (`L ≥ 1`, `τ = truncTau ε`), with constant `K_C` depending only on `M`, `C`,
and `q` (independent of the walk family `w`):
`L^{-∑_{s ∈ C} q_s} |𝔼[∏_{s ∈ C} Z_{w_s}]| ≤ K_C * L^{(2 τ - 1) D_C - |V_C|}`
where `D_C = ∑_{s ∈ C} q_s - |V_C| ≥ 0`. -/
theorem scaled_component_expectation_le {k N : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    [BorelSpace 𝔽] {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (idx : Fin N → Fin k) {q : Fin N → ℕ} (hq : ∀ s, 0 < q s)
    {C : Finset (Fin N)} (hC_card : 2 ≤ C.card) :
    ∃ K_C : ℝ, 0 ≤ K_C ∧
      ∀ (w : ∀ s : Fin N, BipartiteClosedWalk ℕ ℕ (q s)),
        IsEdgeConnectedFamily w C →
        ∀ {L : ℕ}, 1 ≤ L →
          let τ := truncTau ε
          let D_C : ℤ := (∑ s ∈ C, (q s : ℤ)) - ((unionVertexFinset w C).card : ℤ)
          (L : ℝ)⁻¹ ^ (∑ s ∈ C, q s) *
            |∫ ω, (∏ s ∈ C, centeredWalkMonomial P
              (recenteredTruncArray (Z (idx s)) P (L : ℝ) τ) (w s) ω) ∂P| ≤
            K_C * (L : ℝ) ^ ((2 * τ - 1) * (D_C : ℝ) - ((unionVertexFinset w C).card : ℝ)) := by
  have hC_ne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hε : 0 < ε := (hZ_mom (idx (Classical.choose hC_ne))).1
  have hτ_pos : 0 < truncTau ε := truncTau_pos hε
  let K₀ : ℝ := 1 + 8 * (2 + max M 0)
  have hK₀ : 1 ≤ K₀ := by have := le_max_right M 0; dsimp [K₀]; linarith
  let Q_C : ℕ := ∑ s ∈ C, q s
  let multBound : ℝ := (2 * (Q_C : ℝ) * K₀) ^ (2 * Q_C)
  let K_C : ℝ := (2 : ℝ) ^ C.card * ((multBound + 1) ^ (C.card + 1) * (2 : ℝ) ^ (2 * Q_C))
  refine ⟨K_C, by positivity, ?_⟩
  intro w hC_conn L hL τ D_C
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
  have hLτ : 1 ≤ (L : ℝ) ^ τ := Real.one_le_rpow hL1 hτ_pos.le
  let B : ℝ := 2 * (L : ℝ) ^ τ
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  let A : Fin k → ℕ → ℕ → Ω → 𝔽 := fun i ↦ recenteredTruncArray (Z i) P (L : ℝ) τ
  have hA_ind : IsJointDysonEntryArray A P :=
    IsJointDysonEntryArray.recenteredTruncArray hZ_ind (L : ℝ) τ
  have hA_bd : ∀ i a b ω, ‖A i a b ω‖ ≤ B := fun i a b ω ↦
    (hZ_mom i).norm_recenteredTruncArray_le hL1 hτ_pos.le a b ω
  have hA_zero : ∀ i a b, ∫ ω, A i a b ω ∂P = 0 := fun i a b ↦
    integral_recenteredTruncArray_eq_zero (hZ_mom i).2.2.1 (L : ℝ) τ a b
  by_cases hex_uniq : ∃ e ∈ unionEdgeFinset w C, totalEdgeMult w C e = 1
  · rcases hex_uniq with ⟨e₀, _, he₀⟩
    have hzero := integral_prod_centeredWalkMonomial_eq_zero_of_unique_edge
      hA_ind (by positivity) hA_bd hA_zero idx w he₀
    rw [hzero, abs_zero, mul_zero]
    positivity
  · push Not at hex_uniq
    have he2 : ∀ e ∈ unionEdgeFinset w C, 2 ≤ totalEdgeMult w C e := by
      intro e he
      have hpos := (mem_unionEdgeFinset_iff_pos w C e).mp he
      have hne1 := hex_uniq e he
      omega
    have hA_mom4 : ∀ i a b m_exp, ∫ ω, ‖A i a b ω‖ ^ m_exp ∂P ≤ B ^ (m_exp - 4) * K₀ := by
      intro i a b m_exp
      have hM_le : 1 + 8 * (2 + M) ≤ K₀ := by
        have := le_max_left M 0; dsimp [K₀]; nlinarith
      calc
        ∫ ω, ‖A i a b ω‖ ^ m_exp ∂P
            ≤ (1 + 8 * (2 + M)) * B ^ (m_exp - 4) :=
              (hZ_mom i).integral_norm_pow_recenteredTruncArray_le hL1 hτ_pos.le a b m_exp
        _ ≤ K₀ * B ^ (m_exp - 4) :=
              mul_le_mul_of_nonneg_right hM_le (pow_nonneg (by positivity) _)
        _ = B ^ (m_exp - 4) * K₀ := mul_comm _ _
    let c : Fin N → ℝ := fun s ↦ ∫ ω', walkMonomial (A (idx s)) (w s) ω' ∂P
    have hc_le (s : Fin N) (hs : s ∈ C) :
        |c s| ≤ (multBound + 1) * B ^ (∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) := by
      have h1 := abs_integral_prod_walkMonomial_le hA_ind (by positivity) hA_bd hA_zero hK₀ hA_mom4
        idx w {s}
      have hE1 : unionEdgeFinset w {s} = (w s).edgeFinset := by
        ext e; simp [unionEdgeFinset_def]
      have hm1 : ∀ e, totalEdgeMult w {s} e = (w s).edgeMult e := fun e ↦ by
        simp
      simp only [Finset.prod_singleton, hE1] at h1
      simp_rw [hm1] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity) _))
      have hcard_E : (w s).edgeFinset.card ≤ 2 * Q_C := by
        calc
          (w s).edgeFinset.card ≤ ∑ e ∈ (w s).edgeFinset, (w s).edgeMult e := by
                calc
                  (w s).edgeFinset.card = ∑ _e ∈ (w s).edgeFinset, 1 := by simp
                  _ ≤ ∑ e ∈ (w s).edgeFinset, (w s).edgeMult e :=
                      Finset.sum_le_sum fun e he ↦
                        (BipartiteClosedWalk.mem_edgeFinset (w s) e).mp he
          _ = 2 * q s := (w s).sum_edgeMult_eq
          _ ≤ 2 * Q_C := Nat.mul_le_mul_left 2
                (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) hs)
      have hQC1 : (1 : ℝ) ≤ Q_C := by
        have : 1 ≤ Q_C := le_trans (hq s)
          (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) hs)
        exact_mod_cast this
      calc
        ∏ e ∈ (w s).edgeFinset, (((w s).edgeMult e : ℝ) * K₀)
            ≤ ∏ _e ∈ (w s).edgeFinset, (2 * (Q_C : ℝ) * K₀) := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun e he ↦ ?_
              have hme : ((w s).edgeMult e : ℝ) ≤ 2 * (Q_C : ℝ) := by
                have : (w s).edgeMult e ≤ 2 * Q_C :=
                  (Finset.single_le_sum (f := (w s).edgeMult) (fun _ _ ↦ Nat.zero_le _) he).trans
                    ((w s).sum_edgeMult_eq.le.trans
                      (Nat.mul_le_mul_left 2
                        (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) hs)))
                exact_mod_cast this
              exact mul_le_mul_of_nonneg_right hme (by positivity)
        _ = (2 * (Q_C : ℝ) * K₀) ^ (w s).edgeFinset.card := by rw [Finset.prod_const]
        _ ≤ (2 * (Q_C : ℝ) * K₀) ^ (2 * Q_C) := pow_le_pow_right₀ (by nlinarith) hcard_E
        _ ≤ multBound + 1 := by dsimp [multBound]; linarith
    have hexp_C : ∀ ω, (∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) =
        ∑ T ∈ C.powerset, (∏ s ∈ C \ T, (-c s)) * ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω := by
      intro ω
      simp_rw [centeredWalkMonomial_def, sub_eq_add_neg]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [mul_comm]
    have hint_T (T : Finset (Fin N)) :
        Integrable (fun ω ↦ (∏ s ∈ C \ T, (-c s)) * ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω) P :=
      Integrable.of_bound
        (measurable_const.mul (Finset.measurable_prod T fun s _ ↦
          measurable_walkMonomial (hA_ind.2.1 _) _)).aestronglyMeasurable
        ((∏ s ∈ C \ T, |c s|) * ∏ s ∈ T, B ^ (2 * q s))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod, Finset.abs_prod]
          exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by simp)
            (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
              abs_walkMonomial_le (hA_bd _) _ ω)
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
    have hD_nonneg : 0 ≤ D_C := by
      have hV_le := hC_conn.card_unionVertexFinset_le hC_card (fun s hs ↦ hq s) he2
      change (unionVertexFinset w C).card ≤ Q_C at hV_le
      have hsum_cast : (∑ s ∈ C, (q s : ℤ)) = (Q_C : ℤ) := by dsimp [Q_C]; push_cast; rfl
      dsimp [D_C]; omega
    have hexp_C_sub4 :
        ∑ e ∈ unionEdgeFinset w C, (totalEdgeMult w C e - 4) ≤ 2 * D_C.toNat := by
      have h4 := hC_conn.sum_totalEdgeMult_sub_four_le hC_ne (fun s _ ↦ hq s) he2
      change ∑ e ∈ unionEdgeFinset w C, (totalEdgeMult w C e - 4) ≤
        2 * (Q_C - (unionVertexFinset w C).card) at h4
      have hV_le : (unionVertexFinset w C).card ≤ Q_C :=
        hC_conn.card_unionVertexFinset_le hC_card (fun s _ ↦ hq s) he2
      have hsum_cast : (∑ s ∈ C, (q s : ℤ)) = (Q_C : ℤ) := by dsimp [Q_C]; push_cast; rfl
      have hD_eq : D_C.toNat = Q_C - (unionVertexFinset w C).card := by
        dsimp [D_C]; omega
      omega
    have hterm_T (T : Finset (Fin N)) (hT : T ∈ C.powerset) :
        |∫ ω, (∏ s ∈ C \ T, (-c s)) * ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω ∂P| ≤
          (multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat) := by
      have hTC : T ⊆ C := Finset.mem_powerset.mp hT
      rw [integral_const_mul, abs_mul, Finset.abs_prod]
      have hT_bd := abs_integral_prod_walkMonomial_le hA_ind (by positivity) hA_bd hA_zero
        hK₀ hA_mom4 idx w T
      have hET_pref : ∏ e ∈ unionEdgeFinset w T, ((totalEdgeMult w T e : ℝ) * K₀) ≤
          multBound + 1 := by
        have hcard_ET : (unionEdgeFinset w T).card ≤ 2 * Q_C := by
          calc
            (unionEdgeFinset w T).card ≤ ∑ e ∈ unionEdgeFinset w T, totalEdgeMult w T e := by
                  calc
                    (unionEdgeFinset w T).card = ∑ _e ∈ unionEdgeFinset w T, 1 := by simp
                    _ ≤ ∑ e ∈ unionEdgeFinset w T, totalEdgeMult w T e :=
                        Finset.sum_le_sum fun e he ↦ (mem_unionEdgeFinset_iff_pos w T e).mp he
            _ = 2 * ∑ s ∈ T, q s := sum_totalEdgeMult_eq w T
            _ ≤ 2 * Q_C := Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hTC)
        rcases hC_ne with ⟨s₀, hs₀C⟩
        have hQC1 : (1 : ℝ) ≤ Q_C := by
          have : 1 ≤ Q_C := le_trans (hq s₀)
            (Finset.single_le_sum (f := q) (fun _ _ ↦ Nat.zero_le _) hs₀C)
          exact_mod_cast this
        calc
          ∏ e ∈ unionEdgeFinset w T, ((totalEdgeMult w T e : ℝ) * K₀)
              ≤ ∏ _e ∈ unionEdgeFinset w T, (2 * (Q_C : ℝ) * K₀) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun e _ ↦ ?_
                have hme : (totalEdgeMult w T e : ℝ) ≤ 2 * (Q_C : ℝ) := by
                  have : totalEdgeMult w T e ≤ 2 * Q_C := by
                    have hle1 : totalEdgeMult w T e ≤
                        ∑ e' ∈ unionEdgeFinset w T, totalEdgeMult w T e' := by
                      by_cases he : e ∈ unionEdgeFinset w T
                      · exact Finset.single_le_sum (f := totalEdgeMult w T)
                          (fun _ _ ↦ Nat.zero_le _) he
                      · have : totalEdgeMult w T e = 0 := by
                          by_contra hpos
                          exact he
                            ((mem_unionEdgeFinset_iff_pos w T e).mpr (Nat.pos_of_ne_zero hpos))
                        omega
                    rw [sum_totalEdgeMult_eq] at hle1
                    exact hle1.trans (Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset hTC))
                  exact_mod_cast this
                exact mul_le_mul_of_nonneg_right hme (by positivity)
          _ = (2 * (Q_C : ℝ) * K₀) ^ (unionEdgeFinset w T).card := by rw [Finset.prod_const]
          _ ≤ (2 * (Q_C : ℝ) * K₀) ^ (2 * Q_C) := pow_le_pow_right₀ (by nlinarith) hcard_ET
          _ ≤ multBound + 1 := by dsimp [multBound]; linarith
      have hc_prod : ∏ s ∈ C \ T, |-c s| ≤
          (multBound + 1) ^ (C \ T).card *
            B ^ (∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) := by
        calc
          ∏ s ∈ C \ T, |-c s|
              ≤ ∏ s ∈ C \ T, ((multBound + 1) *
                  B ^ (∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4))) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s hs ↦ ?_
                rw [abs_neg]; exact hc_le s (Finset.mem_sdiff.mp hs).1
          _ = (multBound + 1) ^ (C \ T).card *
                B ^ (∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) := by
                rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
      have hexp_le : (∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) +
          ∑ e ∈ unionEdgeFinset w T, (totalEdgeMult w T e - 4) ≤ 2 * D_C.toNat := by
        have := sub_four_sum_le_of_subset w hTC
        omega
      have hmb_nn : 0 ≤ multBound := by dsimp [multBound]; positivity
      have hmb1 : 1 ≤ multBound + 1 := by linarith
      calc
        (∏ s ∈ C \ T, |-c s|) * |∫ ω, ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω ∂P|
            ≤ ((multBound + 1) ^ (C \ T).card *
                B ^ (∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4))) *
                ((multBound + 1) * B ^ (∑ e ∈ unionEdgeFinset w T, (totalEdgeMult w T e - 4))) :=
              mul_le_mul hc_prod
                (hT_bd.trans (mul_le_mul_of_nonneg_right hET_pref (pow_nonneg (by positivity) _)))
                (abs_nonneg _) (by positivity)
        _ = (multBound + 1) ^ ((C \ T).card + 1) *
              B ^ ((∑ s ∈ C \ T, ∑ e ∈ (w s).edgeFinset, ((w s).edgeMult e - 4)) +
                ∑ e ∈ unionEdgeFinset w T, (totalEdgeMult w T e - 4)) := by
              rw [pow_succ (multBound + 1), pow_add]; ring
        _ ≤ (multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat) :=
              mul_le_mul
                (pow_le_pow_right₀ hmb1
                  (Nat.add_le_add_right (Finset.card_le_card Finset.sdiff_subset) 1))
                (pow_le_pow_right₀ hB1 hexp_le)
                (pow_nonneg (by positivity) _) (by positivity)
    have hint_sum : |∫ ω, (∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P| ≤
        (2 : ℝ) ^ C.card * ((multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat)) := by
      simp_rw [hexp_C]
      rw [integral_finsetSum _ fun T _ ↦ hint_T T]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ T ∈ C.powerset,
            |∫ ω, (∏ s ∈ C \ T, (-c s)) * ∏ s ∈ T, walkMonomial (A (idx s)) (w s) ω ∂P|
            ≤ ∑ _T ∈ C.powerset, ((multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat)) :=
              Finset.sum_le_sum fun T hT ↦ hterm_T T hT
        _ = (2 : ℝ) ^ C.card * ((multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat)) := by
              rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
                Nat.cast_ofNat]
    have hB_pow : B ^ (2 * D_C.toNat) ≤
        (2 : ℝ) ^ (2 * Q_C) * (L : ℝ) ^ ((2 * τ) * (D_C : ℝ)) := by
      have hD_le : D_C.toNat ≤ Q_C := by
        have hsum_cast : (∑ s ∈ C, (q s : ℤ)) = (Q_C : ℤ) := by dsimp [Q_C]; push_cast; rfl
        dsimp [D_C] at hD_nonneg ⊢; omega
      have h2_le : (2 : ℝ) ^ (2 * D_C.toNat) ≤ (2 : ℝ) ^ (2 * Q_C) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left 2 hD_le)
      have hto : (D_C.toNat : ℝ) = (D_C : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hD_nonneg
      have hL_eq : ((L : ℝ) ^ τ) ^ (2 * D_C.toNat) ≤ (L : ℝ) ^ ((2 * τ) * (D_C : ℝ)) := by
        rw [← Real.rpow_natCast ((L : ℝ) ^ τ), ← Real.rpow_mul hLpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
        push_cast
        rw [hto]; ring_nf; exact le_rfl
      calc
        B ^ (2 * D_C.toNat) = (2 : ℝ) ^ (2 * D_C.toNat) * ((L : ℝ) ^ τ) ^ (2 * D_C.toNat) := by
              dsimp [B]; rw [mul_pow]
        _ ≤ (2 : ℝ) ^ (2 * Q_C) * (L : ℝ) ^ ((2 * τ) * (D_C : ℝ)) :=
              mul_le_mul h2_le hL_eq (pow_nonneg (Real.rpow_nonneg hLpos.le _) _) (by positivity)
    calc
      (L : ℝ)⁻¹ ^ Q_C * |∫ ω, (∏ s ∈ C, centeredWalkMonomial P (A (idx s)) (w s) ω) ∂P|
          ≤ (L : ℝ)⁻¹ ^ Q_C *
              ((2 : ℝ) ^ C.card * ((multBound + 1) ^ (C.card + 1) * B ^ (2 * D_C.toNat))) :=
            mul_le_mul_of_nonneg_left hint_sum (by positivity)
      _ ≤ (L : ℝ)⁻¹ ^ Q_C *
            ((2 : ℝ) ^ C.card * ((multBound + 1) ^ (C.card + 1) *
              ((2 : ℝ) ^ (2 * Q_C) * (L : ℝ) ^ ((2 * τ) * (D_C : ℝ))))) := by
            gcongr
      _ = K_C * ((L : ℝ) ^ (-(Q_C : ℝ)) * (L : ℝ) ^ ((2 * τ) * (D_C : ℝ))) := by
            rw [← Real.rpow_natCast (L : ℝ)⁻¹, Real.inv_rpow hLpos.le, ← Real.rpow_neg hLpos.le]
            dsimp [K_C]; ring
      _ = K_C * (L : ℝ) ^ ((2 * τ - 1) * (D_C : ℝ) - ((unionVertexFinset w C).card : ℝ)) := by
            rw [← Real.rpow_add hLpos]
            congr 2
            have hD_real : (D_C : ℝ) = (Q_C : ℝ) - ((unionVertexFinset w C).card : ℝ) := by
              dsimp [D_C, Q_C]; push_cast; ring
            rw [hD_real]
            ring

end ComponentBounds

end Papers.arxiv_2112_13728
