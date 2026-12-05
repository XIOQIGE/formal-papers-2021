module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Rik Versendaal, "Giant
   component in the configuration model under geometric constraints", arXiv:2108.04112,
   https://arxiv.org/abs/2108.04112. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_04112.VertexTreeCoupling

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Small-Component Convergence and Two-Vertex Chebyshev Concentration (Prop 4.10 & Thm 2.2)

This module proves Proposition 4.10 (``) and the two-vertex
second-moment Chebyshev concentration bound needed for Theorem 2.2 of Ivan Kryven and Rik
Versendaal, *Giant component in the configuration model under geometric constraints*
(`arXiv:2108.04112`), under standard Lean axioms:

1. `tendsto_uniformVertex_component_le_extProb` (Proposition 4.10): convergence of the uniform
   average probability `((k n) ^ d * m n)⁻¹ * ∑ v, P(#C_v ≤ β log m n)` to
   `twoStageExtinctionProb D`.
2. `tendsto_prob_abs_smallComponent_fraction_sub_extProb` (Theorem 2.2 concentration):
   convergence in probability of `#{v | #C_v ≤ β log m n} / n` to `twoStageExtinctionProb D`
   via the two-vertex second-moment bound and Chebyshev's inequality.

## Main declarations

- `Papers.arxiv_2108_04112.tendsto_uniformVertex_component_le_extProb`
- `Papers.arxiv_2108_04112.tendsto_prob_abs_smallComponent_fraction_sub_extProb`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.4 ``):
- Proposition 4.10 (``):
  `tendsto_uniformVertex_component_le_extProb`.
- Two-vertex second-moment concentration for Theorem 2.2:
  `tendsto_prob_abs_smallComponent_fraction_sub_extProb`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 4. Uniform-Vertex Averages, Prop 4.10, and Two-Vertex Chebyshev Theorem -/

section MainTheorems

private lemma sum_deg_filter_le_J {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    {D : Measure ℕ} (J : ℕ) (hk_pos : 0 < (k : ℝ)) (_hm_pos : 0 < (m : ℝ))
    {ε_d : ℝ} (hN₁ : ∀ i r, |(degCount deg i r : ℝ) / (m : ℝ) - D.real {r}| ≤ ε_d)
    (g : ℕ → ℝ) (hg_nn : ∀ r ≤ J, 0 ≤ g r) :
    let V : Finset (CompartmentVertex d k m) := Finset.univ
    |((k : ℝ) ^ d * (m : ℝ))⁻¹ * ∑ v ∈ V.filter (fun v ↦ deg v ≤ J), g (deg v) -
      ∑ r ∈ Finset.range (J + 1), D.real {r} * g r| ≤
      ε_d * ∑ r ∈ Finset.range (J + 1), g r := by
  intro V
  have hk_nn : 0 ≤ ((k : ℝ) ^ d)⁻¹ := inv_nonneg.mpr (pow_pos hk_pos d).le
  have hsum_eq : ∑ v ∈ V.filter (fun v ↦ deg v ≤ J), g (deg v) =
      ∑ i : CompartmentIdx d k, ∑ r ∈ Finset.range (J + 1), (degCount deg i r : ℝ) * g r := by
    rw [show V.filter (fun v ↦ deg v ≤ J) = Finset.univ.biUnion (fun i : CompartmentIdx d k ↦
        (compartmentFinset d k m i).filter (fun v ↦ deg v ≤ J)) by
      ext v; simp [V, mem_compartmentFinset], Finset.sum_biUnion (fun i _ j _ hij ↦
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hij (by
        have h1 := mem_compartmentFinset.mp (Finset.mem_filter.mp hv1).1
        have h2 := mem_compartmentFinset.mp (Finset.mem_filter.mp hv2).1
        exact h1.symm.trans h2))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := Finset.range (J + 1))
      (fun v hv ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2))]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hfilt : ((compartmentFinset d k m i).filter (fun v ↦ deg v ≤ J)).filter
        (fun v ↦ deg v = r) = (compartmentFinset d k m i).filter (fun v ↦ deg v = r) := by
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hr)⟩,
        h.2⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2],
      Finset.sum_const, ← degCount_def, nsmul_eq_mul]
  have havg_eq : ((k : ℝ) ^ d * (m : ℝ))⁻¹ * ∑ v ∈ V.filter (fun v ↦ deg v ≤ J), g (deg v) =
      ((k : ℝ) ^ d)⁻¹ * ∑ i : CompartmentIdx d k,
        ∑ r ∈ Finset.range (J + 1), ((degCount deg i r : ℝ) / (m : ℝ)) * g r := by
    rw [hsum_eq, mul_inv, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [div_eq_inv_mul]; ring
  have hconst_avg : ∑ r ∈ Finset.range (J + 1), D.real {r} * g r =
      ((k : ℝ) ^ d)⁻¹ * ∑ _i : CompartmentIdx d k,
        ∑ r ∈ Finset.range (J + 1), D.real {r} * g r := by
    rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul, Nat.cast_pow,
      inv_mul_cancel_left₀ (pow_pos hk_pos d).ne']
  rw [havg_eq, hconst_avg, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hk_nn]
  calc ((k : ℝ) ^ d)⁻¹ * |∑ i : CompartmentIdx d k,
        ((∑ r ∈ Finset.range (J + 1), (degCount deg i r : ℝ) / (m : ℝ) * g r) -
          ∑ r ∈ Finset.range (J + 1), D.real {r} * g r)|
      ≤ ((k : ℝ) ^ d)⁻¹ * ∑ i : CompartmentIdx d k,
          |(∑ r ∈ Finset.range (J + 1), (degCount deg i r : ℝ) / (m : ℝ) * g r) -
            ∑ r ∈ Finset.range (J + 1), D.real {r} * g r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hk_nn
    _ ≤ ((k : ℝ) ^ d)⁻¹ * ∑ _i : CompartmentIdx d k, (ε_d * ∑ r ∈ Finset.range (J + 1), g r) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hk_nn
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hgn : 0 ≤ g r := hg_nn r (Nat.le_of_lt_succ (Finset.mem_range.mp hr))
        rw [← sub_mul, abs_mul, abs_of_nonneg hgn]
        exact mul_le_mul_of_nonneg_right (hN₁ i r) hgn
    _ = ε_d * ∑ r ∈ Finset.range (J + 1), g r := by
        rw [Finset.sum_const, Finset.card_univ, card_compartmentIdx, nsmul_eq_mul, Nat.cast_pow,
          inv_mul_cancel_left₀ (pow_pos hk_pos d).ne']

private lemma D_real_Ioi_eq (D : Measure ℕ) [IsProbabilityMeasure D] (J : ℕ) :
    D.real (Set.Ioi J) = 1 - ∑ r ∈ Finset.range (J + 1), D.real {r} := by
  have hcompl : (Finset.range (J + 1) : Set ℕ)ᶜ = Set.Ioi J := by ext r; simp
  have hun : (⋃ r ∈ Finset.range (J + 1), ({r} : Set ℕ)) = (Finset.range (J + 1) : Set ℕ) := by
    ext r; simp
  have hadd := measureReal_add_measureReal_compl (μ := D)
    (Finset.measurableSet (Finset.range (J + 1)))
  rw [probReal_univ, hcompl, ← hun, measureReal_biUnion_finset
    (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h) (fun _ _ ↦ .of_discrete)
    (fun _ _ ↦ measure_ne_top _ _)] at hadd
  linarith only [hadd]

private lemma sum_range_D_real_sub_pgf_le {D : Measure ℕ} [IsProbabilityMeasure D]
    (J : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ TauCeti.Probability.pgf id D s - ∑ r ∈ Finset.range (J + 1), D.real {r} * s ^ r ∧
    TauCeti.Probability.pgf id D s - ∑ r ∈ Finset.range (J + 1), D.real {r} * s ^ r ≤
      D.real (Set.Ioi J) := by
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith only [hs.1], hs.2⟩
  have hhas_tail := (hasSum_nat_add_iff' (J + 1)).mpr (TauCeti.Probability.hasSum_pgf D hs_abs)
  have hsum_one : HasSum (fun r : ℕ ↦ D.real {r}) 1 := by
    simpa only [TauCeti.Probability.pgf_one, one_pow, mul_one, probReal_univ] using
      TauCeti.Probability.hasSum_pgf D (t := 1) (by norm_num)
  have htail_one := (hasSum_nat_add_iff' (J + 1)).mpr hsum_one
  have h1 : 0 ≤ ∑' n : ℕ, D.real {n + (J + 1)} * s ^ (n + (J + 1)) :=
    tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (pow_nonneg hs.1 _)
  have h2 : ∑' n : ℕ, D.real {n + (J + 1)} * s ^ (n + (J + 1)) ≤ ∑' n : ℕ, D.real {n + (J + 1)} :=
    hhas_tail.summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right measureReal_nonneg
      (pow_le_one₀ hs.1 hs.2)) htail_one.summable
  rw [hhas_tail.tsum_eq] at h1 h2
  rw [htail_one.tsum_eq, ← D_real_Ioi_eq D J] at h2
  exact ⟨h1, h2⟩

private lemma pgf_le_twoStageExtinctionProb {D : Measure ℕ} [IsProbabilityMeasure D]
    [IsProbabilityMeasure (shiftedNatSizeBias D)] (h : ℕ) :
    TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id (shiftedNatSizeBias D))^[h] 0) ≤
      twoStageExtinctionProb D := by
  let Z := shiftedNatSizeBias D
  have hp_mem : (TauCeti.Probability.pgf id Z)^[h] 0 ∈ Set.Icc (0 : ℝ) 1 :=
    iterate_pgf_zero_mem_Icc Z h
  have hq_mem : gwExtinctionProb Z ∈ Set.Icc (0 : ℝ) 1 := gwExtinctionProb_mem_Icc Z
  have hle : (TauCeti.Probability.pgf id Z)^[h] 0 ≤ gwExtinctionProb Z := by
    rw [gwExtinctionProb_def]
    exact le_ciSup (f := fun n ↦ (TauCeti.Probability.pgf id Z)^[n] 0)
      ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterate_pgf_zero_mem_Icc Z n).2⟩ h
  rw [twoStageExtinctionProb_def, TauCeti.Probability.pgf_def, TauCeti.Probability.pgf_def]
  exact integral_mono
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith only [hp_mem.1], hp_mem.2⟩))
    (TauCeti.Probability.integrable_pow_of_abs_le_one aemeasurable_id
      (abs_le.mpr ⟨by linarith only [hq_mem.1], hq_mem.2⟩))
    fun r ↦ pow_le_pow_left₀ hp_mem.1 hle r

private lemma sum_range_D_real_mul_le_integral {D : Measure ℕ}
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D) (J : ℕ) :
    ∑ r ∈ Finset.range (J + 1), D.real {r} * (r : ℝ) ≤ ∫ r : ℕ, (r : ℝ) ∂D := by
  have hu : (⋃ r : ℕ, ({r} : Set ℕ)) = Set.univ := by ext r; simp
  have h1 := hasSum_integral_iUnion (fun _ ↦ .of_discrete)
    (fun _ _ h ↦ Set.disjoint_singleton.mpr h) (by rw [hu]; exact integrableOn_univ.mpr hInt1)
  rw [hu, Measure.restrict_univ] at h1
  have htsum : HasSum (fun r : ℕ ↦ D.real {r} * (r : ℝ)) (∫ r : ℕ, (r : ℝ) ∂D) :=
    h1.congr_fun fun r ↦ ((setIntegral_congr_fun .of_discrete
      (g := fun _ : ℕ ↦ (r : ℝ)) fun k hk ↦ by rw [Set.mem_singleton_iff.mp hk]).trans (by
      rw [setIntegral_const, smul_eq_mul])).symm
  exact (htsum.summable.sum_le_tsum (Finset.range (J + 1)) fun r _ ↦
    mul_nonneg measureReal_nonneg (Nat.cast_nonneg r)).trans_eq htsum.tsum_eq

private lemma card_deg_gt_J_div_le {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    {D : Measure ℕ} [IsProbabilityMeasure D] (J : ℕ) (hk_pos : 0 < (k : ℝ))
    (hm_pos : 0 < (m : ℝ))
    {ε_d : ℝ} (hN₁ : ∀ i r, |(degCount deg i r : ℝ) / (m : ℝ) - D.real {r}| ≤ ε_d) :
    ((k : ℝ) ^ d * (m : ℝ))⁻¹ *
        (#((Finset.univ : Finset (CompartmentVertex d k m)).filter (fun v ↦ J < deg v)) : ℝ) ≤
      D.real (Set.Ioi J) + ((J + 1 : ℕ) : ℝ) * ε_d := by
  let V : Finset (CompartmentVertex d k m) := Finset.univ
  have hpart : #V = #(V.filter (fun v ↦ deg v ≤ J)) + #(V.filter (fun v ↦ J < deg v)) := by
    rw [← Finset.card_filter_add_card_filter_not (s := V) (fun v ↦ deg v ≤ J),
      show V.filter (fun v ↦ ¬ deg v ≤ J) = V.filter (fun v ↦ J < deg v) from by ext v; simp]
  have hV_card : (#V : ℝ) = (k : ℝ) ^ d * (m : ℝ) := by
    dsimp only [V]; rw [Finset.card_univ, card_compartmentVertex]; push_cast; rfl
  have hkdm_pos : 0 < (k : ℝ) ^ d * (m : ℝ) := mul_pos (pow_pos hk_pos d) hm_pos
  have h1 : ((k : ℝ) ^ d * (m : ℝ))⁻¹ * (#(V.filter (fun v ↦ J < deg v)) : ℝ) =
      1 - ((k : ℝ) ^ d * (m : ℝ))⁻¹ * (#(V.filter (fun v ↦ deg v ≤ J)) : ℝ) := by
    have : (#V : ℝ) = (#(V.filter (fun v ↦ deg v ≤ J)) : ℝ) +
        (#(V.filter (fun v ↦ J < deg v)) : ℝ) := by exact_mod_cast hpart
    rw [hV_card] at this; field_simp [hkdm_pos.ne']; linarith only [this]
  have h2 := sum_deg_filter_le_J deg J hk_pos hm_pos hN₁ (fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h2
  dsimp only [V] at h1
  rw [h1, D_real_Ioi_eq D J]
  have hsum_abs := (abs_le.mp h2).1
  push_cast at hsum_abs ⊢; linarith only [hsum_abs]

private lemma exists_smallComponent_frame {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ} [∀ n, NeZero (k n)]
    {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ} [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    {β ε_p : ℝ} (hβ : 0 < β) (hεp : 0 < ε_p) :
    ∃ (θ θ₁ : ℝ) (S h M₀ J : ℕ) (η_step ε_d : ℝ) (N_ev : ℕ),
      θ₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ θ₁ ≤ θ ∧
      1 ≤ S ∧ 1 ≤ h ∧ 1 ≤ M₀ ∧ 1 ≤ J ∧ 0 ≤ η_step ∧ 0 < ε_d ∧
      IsProbabilityMeasure (shiftedNatSizeBias D) ∧
      D.real (Set.Ioi J) < ε_p / 32 ∧
      (∫ r : ℕ, (r : ℝ) ∂D) *
        (gwDescendantMeasure (shiftedNatSizeBias D) h).real (Set.Ico 1 S) < ε_p / 32 ∧
      (∑ r ∈ Finset.range (J + 1), D.real {r} *
        (Measure.infinitePi fun _ : ℕ ↦ shiftedNatSizeBias D).real
          {ξ | M₀ ≤ lampertiClock ξ r h}) < ε_p / 32 ∧
      (M₀ : ℝ) * (shiftedNatSizeBias D).real (Set.Ici J) < ε_p / 64 ∧
      twoStageExtinctionProb D -
        TauCeti.Probability.pgf id D
          ((TauCeti.Probability.pgf id (shiftedNatSizeBias D))^[h] 0) < ε_p / 32 ∧
      (M₀ : ℝ) * η_step ≤ ε_p / 192 ∧
      ε_d * ((J + 1 : ℕ) : ℝ) ^ 2 ≤ ε_p / 128 ∧
      ∀ n ≥ N_ev, ∃ ε_tail : ℝ, 0 ≤ ε_tail ∧ ε_tail ≤ 1 ∧ ε_tail < ε_p / 16 ∧
        3 ≤ k n ∧ 1 ≤ m n ∧
        ((M₀ + 1 : ℕ) : ℝ) / ((k n : ℝ) ^ d * (m n : ℝ)) < ε_p / 32 ∧
        (compartmentModelMeasure (deg n)).real {σ | ¬ IsMacroBalancedMatching (deg n) θ₁ σ} <
          ε_p / 32 ∧
        (∀ i r, |(degCount (deg n) i r : ℝ) / (m n : ℝ) - D.real {r}| ≤ ε_d) ∧
        ∀ (st_init : StubState (deg n)) (v : CompartmentVertex d (k n) (m n)),
          StubInv st_init → #st_init.V_seen ≤ M₀ + 1 → #st_init.A ≤ 2 * M₀ →
          v ∉ st_init.V_seen →
          let μ := compartmentModelMeasure (deg n)
          let Z := shiftedNatSizeBias D
          let E₁ := {σ | IsMacroBalancedMatching (deg n) θ₁ σ ∧ AgreesOn st_init.A st_init.f σ}
          let E_θ := {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_init.A st_init.f σ}
          let Small := {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)}
          let Extinct := {σ | let res := exploreClean (deg n) h J M₀ σ (st_init.nextAttempt v);
            res.2 = true ∧ res.1.totalQueue = 0}
          let p_h := (TauCeti.Probability.pgf id Z)^[h] 0
          let lam_err :=
            (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ (deg n v) h}
          let mid_err := (deg n v : ℝ) * (gwDescendantMeasure Z h).real (Set.Ico 1 S)
          (E₁ ∩ Extinct ⊆ E₁ ∩ Small) ∧
          (p_h ^ (deg n v) - (lam_err + (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step)) *
              μ.real E₁ ≤ μ.real (E₁ ∩ Extinct) ∧
          μ.real (E₁ ∩ Extinct) ≤ (p_h ^ (deg n v) + (M₀ : ℝ) * η_step) * μ.real E₁ ∧
          μ.real (E₁ ∩ Small) ≤
            (p_h ^ (deg n v) + lam_err + mid_err + (M₀ : ℝ) * Z.real (Set.Ici J) +
                3 * ((M₀ : ℝ) * η_step)) * μ.real E₁ + ε_tail * μ.real E_θ := by
  let Z := shiftedNatSizeBias D
  have hsup : IsSupercriticalOffspring Z := isSupercriticalOffspring_shiftedNatSizeBias hmgf hsuper
  have hprobZ : IsProbabilityMeasure Z := hsup.toHasFiniteOffspringMean.toIsProbabilityMeasure
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  have hμD_pos : 0 < ∫ r : ℕ, (r : ℝ) ∂D := integral_natCast_pos_of_super hInt1 hsuper
  have hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := hm_top_of_hkmn_poly hkmn hm_poly
  obtain ⟨B_max, _, _, _, _, _, _, θ, δ_exp, ε_A, ε_coll, q_root, s_step, ρ_step,
    hθ, hδ_pos, _, _, hεc, hq, hs, _, _, _, N₀, hprop41⟩ :=
    exists_truncated_sizeBiased_offspring hd hconv hmgf hsuper hk_top hm_top
  let ε' := min ε_p 1
  have hε' : 0 < ε' := lt_min hεp one_pos
  obtain ⟨S, h, M₀, J, hS1, hh1, hM₀1, hJ1, hqS, hext_gap, hmid_gap, hlam_sum, hDJ, hZJ⟩ :=
    exists_finiteHorizon_tree_params hmgf hsuper hq hε'
  have hqS_p : q_root ^ S < ε_p / 32 := hqS.trans_le (div_le_div_of_nonneg_right (min_le_left _ _)
    (by norm_num))
  have hqS_half : q_root ^ S < 1 / 2 := hqS.trans_le (by linarith only [min_le_right ε_p 1])
  have hext_p : twoStageExtinctionProb D -
      TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id Z)^[h] 0) < ε_p / 32 :=
    hext_gap.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hmid_p : (∫ r : ℕ, (r : ℝ) ∂D) * (gwDescendantMeasure Z h).real (Set.Ico 1 S) < ε_p / 32 :=
    hmid_gap.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hlam_p : (∑ r ∈ Finset.range (J + 1), D.real {r} *
      (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h}) < ε_p / 32 :=
    hlam_sum.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hDJ_p : D.real (Set.Ioi J) < ε_p / 32 :=
    hDJ.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hZJ_p : (M₀ : ℝ) * Z.real (Set.Ici J) < ε_p / 64 :=
    hZJ.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀1
  let θ₁ : ℝ := min (θ / 2) (ε_p / (768 * (M₀ : ℝ) * (d : ℝ)))
  have hθ₁ : θ₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hθ.1) (by positivity),
      (min_le_left _ _).trans_lt (by linarith only [hθ.1, hθ.2])⟩
  have hθ₁_le : θ₁ ≤ θ := (min_le_left _ _).trans (by linarith only [hθ.1])
  let δ_err : ℝ := ε_p / (384 * (M₀ : ℝ))
  have hδ_err : 0 < δ_err := by positivity
  let η_step : ℝ := 2 * (d : ℝ) * θ₁ + δ_err
  have hη_nn : 0 ≤ η_step := by
    have := hθ₁.1; positivity
  have hMη : (M₀ : ℝ) * η_step ≤ ε_p / 192 := by
    have h1 : θ₁ ≤ ε_p / (768 * (M₀ : ℝ) * (d : ℝ)) := min_le_right _ _
    have h2 : (M₀ : ℝ) * (2 * (d : ℝ) * θ₁) ≤ ε_p / 384 := by
      have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (M₀ : ℝ) * (d : ℝ))
      have heq : 2 * (M₀ : ℝ) * (d : ℝ) * (ε_p / (768 * (M₀ : ℝ) * (d : ℝ))) = ε_p / 384 := by
        field_simp [hM₀_pos.ne', hd_pos.ne']; ring
      linarith only [h3, heq]
    have h3 : (M₀ : ℝ) * δ_err = ε_p / 384 := by
      dsimp only [δ_err]; field_simp [hM₀_pos.ne']
    nlinarith only [h2, h3]
  obtain ⟨N₁, hN₁⟩ := exists_one_step_offspring_bounds hd hconv hInt1 hμD_pos hk_top hm_top
    J (2 * M₀ + 2) (4 * M₀) hJ1 hθ₁ hδ_err
  let ε_d : ℝ := min 1 (ε_p / (128 * ((J + 1 : ℕ) : ℝ) ^ 2))
  have hεd_pos : 0 < ε_d := lt_min one_pos (by positivity)
  have hεd_bd : ε_d * ((J + 1 : ℕ) : ℝ) ^ 2 ≤ ε_p / 128 := by
    have h1 : ε_d ≤ ε_p / (128 * ((J + 1 : ℕ) : ℝ) ^ 2) := min_le_right _ _
    have h2 : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc ε_d * ((J + 1 : ℕ) : ℝ) ^ 2
        ≤ (ε_p / (128 * ((J + 1 : ℕ) : ℝ) ^ 2)) * ((J + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 h2.le
      _ = ε_p / 128 := by field_simp [h2.ne']
  obtain ⟨N_d, hN_d⟩ := (convergentDegreeSeq_iff.mp hconv).1 ε_d hεd_pos
  have hbal₁_ev := (tendsto_macroBalancedMatching_prob hd hconv hInt1 hμD_pos hk_top hkmn hm_poly
    hθ₁).eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε_p / 32))
  obtain ⟨N_b, hN_b⟩ := Filter.eventually_atTop.mp hbal₁_ev
  obtain ⟨K_m, hKm⟩ := Filter.eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_iff.mpr
    (by norm_num : |(1 / 2 : ℝ)| < 1)).eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < ε' / 32)))
  let K_req := max K_m 1
  have hKm_lt : (1 / 2 : ℝ) ^ K_req < ε' / 32 := hKm K_req (le_max_left _ _)
  have hKm_half : (1 / 2 : ℝ) ^ K_req ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      (le_max_right K_m 1)).trans_eq (pow_one _)
  let c_log : ℝ := δ_exp / (6 * β)
  have hc_log : 0 < c_log := by positivity
  let M_thresh : ℝ := max (max (((M₀ + 1 : ℕ) : ℝ) / β) ((K_req : ℝ) / β))
    (max (Real.exp (max (((M₀ + 1 : ℕ) : ℝ) / β) ((K_req : ℝ) / β)))
      (max (32 * ((M₀ + 1 : ℕ) : ℝ) / ε_p + 1)
        ((2 * (M₀ : ℝ) + 5 - 3 * β - 3 * β * Real.log c_log) / (δ_exp / 2))))
  have hlog_ev : ∀ᶠ n in atTop, M_thresh < (m n : ℝ) ∧
      max (((M₀ + 1 : ℕ) : ℝ) / β) ((K_req : ℝ) / β) ≤ Real.log (m n : ℝ) := by
    filter_upwards [hm_top.eventually_gt_atTop M_thresh,
      hm_top.eventually_gt_atTop (Real.exp (max (((M₀ + 1 : ℕ) : ℝ) / β) ((K_req : ℝ) / β)))]
      with n hm1 hm2
    refine ⟨hm1, ?_⟩
    exact (Real.lt_log_iff_exp_lt (lt_of_le_of_lt (Real.exp_pos _).le hm2)).mpr hm2 |>.le
  obtain ⟨N_m, hN_m⟩ := Filter.eventually_atTop.mp hlog_ev
  refine ⟨θ, θ₁, S, h, M₀, J, η_step, ε_d, max N₀ (max N₁ (max N_d (max N_b N_m))),
    hθ₁, hθ₁_le, hS1, hh1, hM₀1, hJ1, hη_nn, hεd_pos, hprobZ, hDJ_p, hmid_p, hlam_p, hZJ_p,
    hext_p, hMη, hεd_bd, fun n hn ↦ ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hnd : N_d ≤ n :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn))
  have hnb : N_b ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  have hnm : N_m ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)))
  obtain ⟨hk3, hm1, hdeg_sub, hloc⟩ := hprop41 n hn0
  have hone := (hN₁ n hn1).2.2
  have hdeg_d : ∀ i r, |(degCount (deg n) i r : ℝ) / (m n : ℝ) - D.real {r}| ≤ ε_d :=
    fun i r ↦ (hN_d n hnd i r).le
  have hbal₁ := hN_b n hnb
  obtain ⟨hm_gt, hlog_ge⟩ := hN_m n hnm
  let M_target : ℕ := Nat.floor (β * Real.log (m n : ℝ)) + 1
  have hM₀_log : ((M₀ + 1 : ℕ) : ℝ) ≤ β * Real.log (m n : ℝ) := by
    have h1 : (((M₀ + 1 : ℕ) : ℝ) / β) ≤ Real.log (m n : ℝ) := (le_max_left _ _).trans hlog_ge
    exact (div_le_iff₀ hβ).mp h1 |>.trans_eq (mul_comm _ _)
  have hK_le : K_req ≤ M_target := by
    have h1 : (K_req : ℝ) / β ≤ Real.log (m n : ℝ) := (le_max_right _ _).trans hlog_ge
    have h2 : (K_req : ℝ) ≤ β * Real.log (m n : ℝ) :=
      ((div_le_iff₀ hβ).mp h1).trans_eq (mul_comm _ _)
    exact (Nat.le_floor h2).trans (Nat.le_succ _)
  have hpow_Mt_lt : (1 / 2 : ℝ) ^ M_target < ε_p / 32 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_le).trans_lt
      (hKm_lt.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  have hpow_Mt_half : (1 / 2 : ℝ) ^ M_target ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK_le).trans hKm_half
  have hlogM : β * Real.log (m n : ℝ) < (M_target : ℝ) := by
    dsimp only [M_target]; push_cast
    exact Nat.lt_floor_add_one (β * Real.log (m n : ℝ))
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hcap_M : ((2 * M₀ + 2 : ℕ) : ℝ) + ((3 * M_target : ℕ) : ℝ) ≤ δ_exp * (m n : ℝ) := by
    have hfl : (M_target : ℝ) ≤ β * Real.log (m n : ℝ) + 1 := by
      dsimp only [M_target]; push_cast
      linarith only [Nat.floor_le (by linarith only [hM₀_log, (Nat.cast_nonneg (M₀ + 1) :
        (0 : ℝ) ≤ ((M₀ + 1 : ℕ) : ℝ))] : 0 ≤ β * Real.log (m n : ℝ))]
    have hlog_ub : Real.log (m n : ℝ) ≤ c_log * (m n : ℝ) - 1 - Real.log c_log := by
      have h1 := Real.log_le_sub_one_of_pos (mul_pos hc_log hm_pos)
      rw [Real.log_mul hc_log.ne' hm_pos.ne'] at h1; linarith only [h1]
    have hlog_3b : 3 * β * Real.log (m n : ℝ) ≤
        (δ_exp / 2) * (m n : ℝ) - 3 * β - 3 * β * Real.log c_log := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ 3 * β)
      have heq : 3 * β * c_log = δ_exp / 2 := by
        dsimp only [c_log]; field_simp [hβ.ne']; ring
      have h2 : 3 * β * (c_log * (m n : ℝ) - 1 - Real.log c_log) =
          (δ_exp / 2) * (m n : ℝ) - 3 * β - 3 * β * Real.log c_log := by
        linear_combination (m n : ℝ) * heq
      linarith only [h1, h2]
    have hm_ub : (2 * (M₀ : ℝ) + 5 - 3 * β - 3 * β * Real.log c_log) ≤ (δ_exp / 2) * (m n : ℝ) := by
      have h1 : (2 * (M₀ : ℝ) + 5 - 3 * β - 3 * β * Real.log c_log) / (δ_exp / 2) < (m n : ℝ) :=
        lt_of_le_of_lt ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          hm_gt
      exact ((div_lt_iff₀ (half_pos hδ_pos)).mp h1).le.trans_eq (mul_comm _ _)
    push_cast; nlinarith only [hfl, hlog_3b, hm_ub]
  have hM_div : ((M₀ + 1 : ℕ) : ℝ) / ((k n : ℝ) ^ d * (m n : ℝ)) < ε_p / 32 := by
    have hk1 : (1 : ℝ) ≤ (k n : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast (by omega : 1 ≤ k n)
      exact one_le_pow₀ this
    have hm_big : 32 * ((M₀ + 1 : ℕ) : ℝ) / ε_p < (m n : ℝ) := by
      have h1 : 32 * ((M₀ + 1 : ℕ) : ℝ) / ε_p + 1 ≤ M_thresh :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      linarith only [h1, hm_gt]
    have hkdm_big : 32 * ((M₀ + 1 : ℕ) : ℝ) / ε_p < (k n : ℝ) ^ d * (m n : ℝ) :=
      hm_big.trans_le (le_mul_of_one_le_left hm_pos.le hk1)
    rw [div_lt_iff₀ (mul_pos (pow_pos (by positivity) d) hm_pos)]
    have := (div_lt_iff₀ hεp).mp hkdm_big
    nlinarith only [this]
  refine ⟨q_root ^ S + (1 / 2 : ℝ) ^ M_target,
    add_nonneg (pow_nonneg hq.1.le S) (by positivity),
    by linarith only [hqS_half, hpow_Mt_half],
    by linarith only [hqS_p, hpow_Mt_lt], hk3, hm1, hM_div, hbal₁, hdeg_d,
    fun st_init v hinv hVs hAs hv ↦ ?_⟩
  exact fiber_smallComponent_sandwich D hθ₁_le hq hs hεc hη_nn hdeg_sub
    (fun i A f V h' hf hA hV hh' ↦
      ⟨(hloc i A f V h' hf hA hV hh').2.2.2.1, (hloc i A f V h' hf hA hV hh').2.2.2.2.1⟩)
    hh1 hone hM₀_log hlogM hcap_M hinv hVs hAs hv

private lemma avg_le_J_bounds {d k m : ℕ} [NeZero k] (deg : CompartmentVertex d k m → ℕ)
    {D : Measure ℕ} [IsProbabilityMeasure D]
    {Z : Measure ℕ} [IsProbabilityMeasure Z]
    (hInt1 : Integrable (fun r : ℕ ↦ (r : ℝ)) D)
    {S h M₀ J : ℕ} (hk_pos : 0 < (k : ℝ)) (hm_pos : 0 < (m : ℝ))
    {ε_p ε_d : ℝ} (_hεp : 0 < ε_p)
    (hDJ : D.real (Set.Ioi J) < ε_p / 32)
    (hmid : (∫ r : ℕ, (r : ℝ) ∂D) * (gwDescendantMeasure Z h).real (Set.Ico 1 S) < ε_p / 32)
    (hlam : (∑ r ∈ Finset.range (J + 1), D.real {r} *
      (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h}) < ε_p / 32)
    (hext : twoStageExtinctionProb D -
      TauCeti.Probability.pgf id D ((TauCeti.Probability.pgf id Z)^[h] 0) < ε_p / 32)
    (hZeq : Z = shiftedNatSizeBias D)
    (hεd_bd : ε_d * ((J + 1 : ℕ) : ℝ) ^ 2 ≤ ε_p / 128)
    (hdeg_d : ∀ i r, |(degCount deg i r : ℝ) / (m : ℝ) - D.real {r}| ≤ ε_d) :
    let V : Finset (CompartmentVertex d k m) := Finset.univ
    let V_le := V.filter (fun v ↦ deg v ≤ J)
    let V_gt := V.filter (fun v ↦ J < deg v)
    let N_n : ℝ := (k : ℝ) ^ d * (m : ℝ)
    let p_h := (TauCeti.Probability.pgf id Z)^[h] 0
    let lam_err (r : ℕ) := (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ r h}
    let mid_err (r : ℕ) := (r : ℝ) * (gwDescendantMeasure Z h).real (Set.Ico 1 S)
    twoStageExtinctionProb D - (ε_p / 16 + ε_p / 128) <
      N_n⁻¹ * ∑ v ∈ V_le, p_h ^ (deg v) ∧
    N_n⁻¹ * ∑ v ∈ V_le, p_h ^ (deg v) ≤ twoStageExtinctionProb D + ε_p / 128 ∧
    N_n⁻¹ * ∑ v ∈ V_le, lam_err (deg v) < ε_p / 32 + ε_p / 128 ∧
    N_n⁻¹ * ∑ v ∈ V_le, mid_err (deg v) < ε_p / 32 + ε_p / 128 ∧
    N_n⁻¹ * (#V_gt : ℝ) < ε_p / 32 + ε_p / 128 := by
  intro V V_le V_gt N_n p_h lam_err mid_err
  have hJ1_le : ((J + 1 : ℕ) : ℝ) ≤ ((J + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J
    nlinarith only [h1]
  have hεd_nn : 0 ≤ ε_d := le_trans (by positivity)
    (abs_nonneg _ |>.trans (hdeg_d (fun _ ↦ 0) 0))
  have hεd_J1 : ε_d * ((J + 1 : ℕ) : ℝ) ≤ ε_p / 128 :=
    (mul_le_mul_of_nonneg_left hJ1_le hεd_nn).trans hεd_bd
  have hp_mem : p_h ∈ Set.Icc (0 : ℝ) 1 := iterate_pgf_zero_mem_Icc Z h
  have h1 := sum_deg_filter_le_J deg J hk_pos hm_pos hdeg_d (fun r ↦ p_h ^ r)
    (fun _ _ ↦ pow_nonneg hp_mem.1 _)
  have h1_sum : ∑ r ∈ Finset.range (J + 1), p_h ^ r ≤ ((J + 1 : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.range (J + 1), p_h ^ r
        ≤ ∑ _r ∈ Finset.range (J + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ pow_le_one₀ hp_mem.1 hp_mem.2
      _ = ((J + 1 : ℕ) : ℝ) := by simp
  have h1_err : ε_d * ∑ r ∈ Finset.range (J + 1), p_h ^ r ≤ ε_p / 128 :=
    (mul_le_mul_of_nonneg_left h1_sum hεd_nn).trans hεd_J1
  have h1_pgf := sum_range_D_real_sub_pgf_le (D := D) J hp_mem
  have h1_ext : TauCeti.Probability.pgf id D p_h ≤ twoStageExtinctionProb D := by
    subst hZeq; exact pgf_le_twoStageExtinctionProb h
  have h1_lo : twoStageExtinctionProb D - (ε_p / 16 + ε_p / 128) <
      N_n⁻¹ * ∑ v ∈ V_le, p_h ^ (deg v) := by
    have ha := (abs_le.mp h1).1
    dsimp only [V_le, V, N_n, p_h] at ha h1_pgf h1_err ⊢
    linarith only [ha, h1_err, h1_pgf.2, hDJ, hext]
  have h1_hi : N_n⁻¹ * ∑ v ∈ V_le, p_h ^ (deg v) ≤ twoStageExtinctionProb D + ε_p / 128 := by
    have ha := (abs_le.mp h1).2
    dsimp only [V_le, V, N_n] at ha ⊢
    linarith only [ha, h1_err, h1_pgf.1, h1_ext]
  have h2 := sum_deg_filter_le_J deg J hk_pos hm_pos hdeg_d lam_err
    (fun _ _ ↦ measureReal_nonneg)
  have h2_sum : ∑ r ∈ Finset.range (J + 1), lam_err r ≤ ((J + 1 : ℕ) : ℝ) := by
    calc ∑ r ∈ Finset.range (J + 1), lam_err r
        ≤ ∑ _r ∈ Finset.range (J + 1), (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
      _ = ((J + 1 : ℕ) : ℝ) := by simp
  have h2_hi : N_n⁻¹ * ∑ v ∈ V_le, lam_err (deg v) < ε_p / 32 + ε_p / 128 := by
    have ha := (abs_le.mp h2).2
    have he := (mul_le_mul_of_nonneg_left h2_sum hεd_nn).trans hεd_J1
    dsimp only [V_le, V, N_n, lam_err] at ha he hlam ⊢
    linarith only [ha, he, hlam]
  have h3 := sum_deg_filter_le_J deg J hk_pos hm_pos hdeg_d mid_err
    (fun r _ ↦ mul_nonneg (Nat.cast_nonneg r) measureReal_nonneg)
  have h3_sum : ∑ r ∈ Finset.range (J + 1), mid_err r ≤ ((J + 1 : ℕ) : ℝ) ^ 2 := by
    calc ∑ r ∈ Finset.range (J + 1), mid_err r
        ≤ ∑ _r ∈ Finset.range (J + 1), ((J + 1 : ℕ) : ℝ) * 1 := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          have hrl : (r : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by
            exact_mod_cast (Finset.mem_range.mp hr).le
          exact mul_le_mul hrl measureReal_le_one measureReal_nonneg (by positivity)
      _ = ((J + 1 : ℕ) : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, sq]
  have h3_D : ∑ r ∈ Finset.range (J + 1), D.real {r} * mid_err r ≤
      (∫ r : ℕ, (r : ℝ) ∂D) * (gwDescendantMeasure Z h).real (Set.Ico 1 S) := by
    calc ∑ r ∈ Finset.range (J + 1), D.real {r} * ((r : ℝ) *
            (gwDescendantMeasure Z h).real (Set.Ico 1 S))
        = (∑ r ∈ Finset.range (J + 1), D.real {r} * (r : ℝ)) *
            (gwDescendantMeasure Z h).real (Set.Ico 1 S) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ (∫ r : ℕ, (r : ℝ) ∂D) * (gwDescendantMeasure Z h).real (Set.Ico 1 S) :=
          mul_le_mul_of_nonneg_right (sum_range_D_real_mul_le_integral hInt1 J) measureReal_nonneg
  have h3_hi : N_n⁻¹ * ∑ v ∈ V_le, mid_err (deg v) < ε_p / 32 + ε_p / 128 := by
    have ha := (abs_le.mp h3).2
    have he := (mul_le_mul_of_nonneg_left h3_sum hεd_nn).trans hεd_bd
    dsimp only [V_le, V, N_n, mid_err] at ha he h3_D hmid ⊢
    linarith only [ha, he, h3_D, hmid]
  have h4 := card_deg_gt_J_div_le deg J hk_pos hm_pos hdeg_d
  have h4_hi : N_n⁻¹ * (#V_gt : ℝ) < ε_p / 32 + ε_p / 128 := by
    dsimp only [V_gt, V, N_n] at h4 ⊢
    linarith only [h4, hDJ, hεd_J1]
  exact ⟨h1_lo, h1_hi, h2_hi, h3_hi, h4_hi⟩

/-- **Proposition 4.10** (``): convergence of the uniform
average probability that a vertex's connected component has size at most `β * log (m n)` to
`twoStageExtinctionProb D`. -/
theorem tendsto_uniformVertex_component_le_extProb {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun n ↦
        ((k n : ℝ) ^ d * (m n : ℝ))⁻¹ *
          ∑ v : CompartmentVertex d (k n) (m n),
            (compartmentModelMeasure (deg n)).real
              {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)})
      atTop (𝓝 (twoStageExtinctionProb D)) := by
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨θ, θ₁, S, h, M₀, J, η_step, ε_d, N_ev, _, _, _, hh1, _, _, hη_nn, _, hprobZ,
    hDJ, hmid, hlam, hZJ, hext, hMη, hεd_bd, hframe⟩ :=
    exists_smallComponent_frame hd hconv hmgf hsuper hk_top hkmn hm_poly hβ hε
  refine ⟨N_ev, fun n hn ↦ ?_⟩
  obtain ⟨ε_tail, hεt0, _, hεt_lt, hk3, hm1, _, hbal₁, hdeg_d, hsand⟩ := hframe n hn
  let μ := compartmentModelMeasure (deg n)
  let Z := shiftedNatSizeBias D
  let E₁_empty : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | IsMacroBalancedMatching (deg n) θ₁ σ}
  let V : Finset (CompartmentVertex d (k n) (m n)) := Finset.univ
  let V_le := V.filter (fun v ↦ deg n v ≤ J)
  let V_gt := V.filter (fun v ↦ J < deg n v)
  let N_n : ℝ := (k n : ℝ) ^ d * (m n : ℝ)
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : 0 < k n)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hN_pos : 0 < N_n := mul_pos (pow_pos hk_pos d) hm_pos
  have hV_card : (#V : ℝ) = N_n := by
    dsimp only [V, N_n]; rw [Finset.card_univ, card_compartmentVertex]; push_cast; rfl
  have hV_le_card : (#V_le : ℝ) ≤ N_n :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hV_card
  obtain ⟨h1_lo, h1_hi, h2_hi, h3_hi, h4_hi⟩ := avg_le_J_bounds (deg n) hInt1 hk_pos hm_pos hε
    hDJ hmid hlam hext rfl hεd_bd hdeg_d
  have hE1_comp : 1 - μ.real E₁_empty < ε / 32 := by
    have hadd : μ.real E₁_empty + μ.real E₁_emptyᶜ = 1 := probReal_add_probReal_compl .of_discrete
    have hc : E₁_emptyᶜ = {σ | ¬ IsMacroBalancedMatching (deg n) θ₁ σ} := rfl
    rw [← hc] at hbal₁; linarith only [hadd, hbal₁]
  have hE1_le1 : μ.real E₁_empty ≤ 1 := measureReal_le_one
  have hp_mem := iterate_pgf_zero_mem_Icc Z h
  let p_h := (TauCeti.Probability.pgf id Z)^[h] 0
  let lam_err (v : CompartmentVertex d (k n) (m n)) :=
    (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ (deg n v) h}
  let mid_err (v : CompartmentVertex d (k n) (m n)) :=
    (deg n v : ℝ) * (gwDescendantMeasure Z h).real (Set.Ico 1 S)
  let Small (v : CompartmentVertex d (k n) (m n)) :
      Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)}
  have hV_split : ∑ v ∈ V, μ.real (Small v) =
      ∑ v ∈ V_le, μ.real (Small v) + ∑ v ∈ V_gt, μ.real (Small v) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun v ↦ deg n v ≤ J)]
    congr 1; congr 1; ext v; simp [V_gt]
  have hv_bds (v : CompartmentVertex d (k n) (m n)) :
      p_h ^ (deg n v) - lam_err v - (M₀ : ℝ) * Z.real (Set.Ici J) - (M₀ : ℝ) * η_step -
          (1 - μ.real E₁_empty) ≤ μ.real (Small v) ∧
      μ.real (Small v) ≤ p_h ^ (deg n v) + lam_err v + mid_err v +
          (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
          (1 - μ.real E₁_empty) := by
    have hsd := hsand (emptyStubState (deg n)) v (stubInv_emptyStubState _) (by simp) (by simp)
      (by simp)
    have hE_eq : {σ | IsMacroBalancedMatching (deg n) θ₁ σ ∧
        AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} = E₁_empty := by
      ext σ; simp [E₁_empty, agreesOn_iff]
    rw [hE_eq] at hsd
    have hlo_v : p_h ^ (deg n v) - lam_err v - (M₀ : ℝ) * Z.real (Set.Ici J) - (M₀ : ℝ) * η_step -
        (1 - μ.real E₁_empty) ≤ μ.real (Small v) := by
      let a := p_h ^ (deg n v) - (lam_err v + (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step)
      have ha1 : a ≤ 1 := by
        have hp1 : p_h ^ (deg n v) ≤ 1 := pow_le_one₀ hp_mem.1 hp_mem.2
        have hlam0 : 0 ≤ lam_err v := measureReal_nonneg
        have hZ0 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
        have hη0 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
        linarith only [hp1, hlam0, hZ0, hη0]
      have hmul_le : a - (1 - μ.real E₁_empty) ≤ a * μ.real E₁_empty := by
        nlinarith only [ha1, hE1_le1]
      have hm1 : μ.real (E₁_empty ∩ Small v) ≤ μ.real (Small v) :=
        measureReal_mono Set.inter_subset_right (measure_ne_top _ _)
      have hm2 : μ.real _ ≤ μ.real (E₁_empty ∩ Small v) :=
        measureReal_mono hsd.1 (measure_ne_top _ _)
      linarith only [hmul_le, hsd.2.1, hm2, hm1]
    have hhi_v : μ.real (Small v) ≤ p_h ^ (deg n v) + lam_err v + mid_err v +
        (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
        (1 - μ.real E₁_empty) := by
      have hsub_cov : Small v ⊆ (E₁_empty ∩ Small v) ∪ E₁_emptyᶜ := fun σ hσ ↦ by
        by_cases hE : σ ∈ E₁_empty <;> [exact .inl ⟨hE, hσ⟩; exact .inr hE]
      have hmu_cov : μ.real (Small v) ≤ μ.real (E₁_empty ∩ Small v) + (1 - μ.real E₁_empty) := by
        have h1 := (measureReal_mono hsub_cov (measure_ne_top μ _)).trans (measureReal_union_le _ _)
        have h2 : μ.real E₁_empty + μ.real E₁_emptyᶜ = 1 :=
          probReal_add_probReal_compl .of_discrete
        linarith only [h1, h2]
      have hb_nn : 0 ≤ p_h ^ (deg n v) + lam_err v + mid_err v +
          (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) := by
        have hp0 : 0 ≤ p_h ^ (deg n v) := pow_nonneg hp_mem.1 _
        have hl0 : 0 ≤ lam_err v := measureReal_nonneg
        have hm0 : 0 ≤ mid_err v := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        have hZ0 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
        have hη0 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
        linarith only [hp0, hl0, hm0, hZ0, hη0]
      have hEθ_le1 : μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧
          AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} ≤ 1 :=
        measureReal_le_one
      nlinarith only [hmu_cov, hsd.2.2.2, hE1_le1, hEθ_le1, hb_nn, hεt0]
    exact ⟨hlo_v, hhi_v⟩
  have havg_lo : twoStageExtinctionProb D - ε < N_n⁻¹ * ∑ v ∈ V, μ.real (Small v) := by
    have hgt_nn : 0 ≤ ∑ v ∈ V_gt, μ.real (Small v) := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
    have hsum_le : ∑ v ∈ V_le, (p_h ^ (deg n v) - lam_err v - (M₀ : ℝ) * Z.real (Set.Ici J) -
          (M₀ : ℝ) * η_step - (1 - μ.real E₁_empty)) ≤ ∑ v ∈ V_le, μ.real (Small v) :=
      Finset.sum_le_sum fun v _ ↦ (hv_bds v).1
    have hsum_eq : ∑ v ∈ V_le, (p_h ^ (deg n v) - lam_err v - (M₀ : ℝ) * Z.real (Set.Ici J) -
          (M₀ : ℝ) * η_step - (1 - μ.real E₁_empty)) =
        (∑ v ∈ V_le, p_h ^ (deg n v)) - (∑ v ∈ V_le, lam_err v) -
          (#V_le : ℝ) * ((M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step +
            (1 - μ.real E₁_empty)) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hdiv_le : N_n⁻¹ * ∑ v ∈ V_le, (p_h ^ (deg n v) - lam_err v -
          (M₀ : ℝ) * Z.real (Set.Ici J) -
          (M₀ : ℝ) * η_step - (1 - μ.real E₁_empty)) ≤ N_n⁻¹ * ∑ v ∈ V, μ.real (Small v) :=
      mul_le_mul_of_nonneg_left (hsum_le.trans (by linarith only [hV_split, hgt_nn]))
        (inv_nonneg.mpr hN_pos.le)
    rw [hsum_eq, mul_sub, mul_sub, ← mul_assoc] at hdiv_le
    have hcard_rat : N_n⁻¹ * (#V_le : ℝ) ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hN_pos]; exact hV_le_card
    have hc_nn : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step + (1 - μ.real E₁_empty) := by
      have h1 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
      have h2 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
      have h3 : 0 ≤ 1 - μ.real E₁_empty := sub_nonneg.mpr hE1_le1
      linarith only [h1, h2, h3]
    have hc_bd : N_n⁻¹ * (#V_le : ℝ) *
        ((M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step + (1 - μ.real E₁_empty)) ≤
        (M₀ : ℝ) * Z.real (Set.Ici J) + (M₀ : ℝ) * η_step + (1 - μ.real E₁_empty) :=
      mul_le_of_le_one_left hc_nn hcard_rat
    dsimp only [p_h, lam_err] at h1_lo h2_hi hdiv_le ⊢
    linarith only [hdiv_le, hc_bd, h1_lo, h2_hi, hZJ, hMη, hE1_comp, hε]
  have havg_hi : N_n⁻¹ * ∑ v ∈ V, μ.real (Small v) < twoStageExtinctionProb D + ε := by
    have hgt_le : ∑ v ∈ V_gt, μ.real (Small v) ≤ (#V_gt : ℝ) := by
      calc ∑ v ∈ V_gt, μ.real (Small v) ≤ ∑ _v ∈ V_gt, (1 : ℝ) :=
            Finset.sum_le_sum fun _ _ ↦ measureReal_le_one
        _ = (#V_gt : ℝ) := by simp
    have hle_sum : ∑ v ∈ V_le, μ.real (Small v) ≤
        ∑ v ∈ V_le, (p_h ^ (deg n v) + lam_err v + mid_err v +
          (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
          (1 - μ.real E₁_empty)) := Finset.sum_le_sum fun v _ ↦ (hv_bds v).2
    have hsum_eq : ∑ v ∈ V_le, (p_h ^ (deg n v) + lam_err v + mid_err v +
          (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
          (1 - μ.real E₁_empty)) =
        (∑ v ∈ V_le, p_h ^ (deg n v)) + (∑ v ∈ V_le, lam_err v) + (∑ v ∈ V_le, mid_err v) +
          (#V_le : ℝ) * ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
            (1 - μ.real E₁_empty)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hdiv_le : N_n⁻¹ * ∑ v ∈ V, μ.real (Small v) ≤
        N_n⁻¹ * (∑ v ∈ V_le, p_h ^ (deg n v)) + N_n⁻¹ * (∑ v ∈ V_le, lam_err v) +
          N_n⁻¹ * (∑ v ∈ V_le, mid_err v) +
          (N_n⁻¹ * (#V_le : ℝ)) * ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) +
            ε_tail + (1 - μ.real E₁_empty)) +
          N_n⁻¹ * (#V_gt : ℝ) := by
      have h0 : ∑ v ∈ V, μ.real (Small v) ≤
          (∑ v ∈ V_le, p_h ^ (deg n v)) + (∑ v ∈ V_le, lam_err v) + (∑ v ∈ V_le, mid_err v) +
            (#V_le : ℝ) * ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
              (1 - μ.real E₁_empty)) + (#V_gt : ℝ) := by
        linarith only [hV_split, hgt_le, hle_sum, hsum_eq]
      have hm := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hN_pos.le)
      linarith only [hm]
    have hcard_rat : N_n⁻¹ * (#V_le : ℝ) ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hN_pos]; exact hV_le_card
    have hc_nn : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
        (1 - μ.real E₁_empty) := by
      have h1 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
      have h2 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
      have h3 : 0 ≤ 1 - μ.real E₁_empty := sub_nonneg.mpr hE1_le1
      linarith only [h1, h2, hεt0, h3]
    have hc_bd : N_n⁻¹ * (#V_le : ℝ) *
        ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
          (1 - μ.real E₁_empty)) ≤
        (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) + ε_tail +
          (1 - μ.real E₁_empty) :=
      mul_le_of_le_one_left hc_nn hcard_rat
    dsimp only [p_h, lam_err, mid_err] at h1_hi h2_hi h3_hi h4_hi hdiv_le ⊢
    linarith only [hdiv_le, hc_bd, h1_hi, h2_hi, h3_hi, h4_hi, hZJ, hMη, hεt_lt, hE1_comp, hε]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith only [havg_lo], by linarith only [havg_hi]⟩

private lemma second_moment_smallComponent_le {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) :
    ∀ᶠ n in atTop,
      let μ := compartmentModelMeasure (deg n)
      let N_n : ℝ := (k n : ℝ) ^ d * (m n : ℝ)
      let Small (v : CompartmentVertex d (k n) (m n)) :=
        {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)}
      N_n⁻¹ * N_n⁻¹ * ∑ x : CompartmentVertex d (k n) (m n),
        ∑ y : CompartmentVertex d (k n) (m n), μ.real (Small x ∩ Small y) ≤
          (twoStageExtinctionProb D) ^ 2 + δ := by
  obtain ⟨hInt1, -, -⟩ := integrable_moments_of_exp hmgf
  let ε_p : ℝ := min δ 1
  have hεp : 0 < ε_p := lt_min hδ one_pos
  have hεp1 : ε_p ≤ 1 := min_le_right _ _
  have hρ_mem := twoStageExtinctionProb_mem_Ico hmgf hsuper
  obtain ⟨θ, θ₁, S, h, M₀, J, η_step, ε_d, N_ev, _, hθ₁_le, _, hh1, _, _, hη_nn, _, hprobZ,
    hDJ, hmid, hlam, hZJ, hext, hMη, hεd_bd, hframe⟩ :=
    exists_smallComponent_frame hd hconv hmgf hsuper hk_top hkmn hm_poly hβ hεp
  refine Filter.eventually_atTop.mpr ⟨N_ev, fun n hn ↦ ?_⟩
  obtain ⟨ε_tail, hεt0, _, hεt_lt, hk3, hm1, hM_div, hbal₁, hdeg_d, hsand⟩ := hframe n hn
  let μ := compartmentModelMeasure (deg n)
  let Z := shiftedNatSizeBias D
  let E₁_empty : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | IsMacroBalancedMatching (deg n) θ₁ σ}
  let V : Finset (CompartmentVertex d (k n) (m n)) := Finset.univ
  let V_le := V.filter (fun v ↦ deg n v ≤ J)
  let V_gt := V.filter (fun v ↦ J < deg n v)
  let N_n : ℝ := (k n : ℝ) ^ d * (m n : ℝ)
  have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : 0 < k n)
  have hm_pos : (0 : ℝ) < (m n : ℝ) := by exact_mod_cast hm1
  have hN_pos : 0 < N_n := mul_pos (pow_pos hk_pos d) hm_pos
  have hN_nn : 0 ≤ N_n⁻¹ := inv_nonneg.mpr hN_pos.le
  have hV_card : (#V : ℝ) = N_n := by
    dsimp only [V, N_n]; rw [Finset.card_univ, card_compartmentVertex]; push_cast; rfl
  have hV_le_card : (#V_le : ℝ) ≤ N_n :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans_eq hV_card
  have hV_le_rat : N_n⁻¹ * (#V_le : ℝ) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hN_pos]; exact hV_le_card
  obtain ⟨_, h1_hi, h2_hi, h3_hi, h4_hi⟩ := avg_le_J_bounds (deg n) hInt1 hk_pos hm_pos hεp
    hDJ hmid hlam hext rfl hεd_bd hdeg_d
  have hE1_comp : μ.real E₁_emptyᶜ < ε_p / 32 := hbal₁
  have hE1_le1 : μ.real E₁_empty ≤ 1 := measureReal_le_one
  have hp_mem := iterate_pgf_zero_mem_Icc Z h
  let p_h := (TauCeti.Probability.pgf id Z)^[h] 0
  let lam_err (v : CompartmentVertex d (k n) (m n)) :=
    (Measure.infinitePi fun _ : ℕ ↦ Z).real {ξ | M₀ ≤ lampertiClock ξ (deg n v) h}
  let mid_err (v : CompartmentVertex d (k n) (m n)) :=
    (deg n v : ℝ) * (gwDescendantMeasure Z h).real (Set.Ico 1 S)
  let Small (v : CompartmentVertex d (k n) (m n)) :
      Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
    {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)}
  let avg_y : ℝ := twoStageExtinctionProb D + ε_p / 4
  have havg_y_nn : 0 ≤ avg_y := add_nonneg hρ_mem.1 (by positivity)
  have havg_y_bd : N_n⁻¹ * ((∑ y ∈ V_le, (p_h ^ (deg n y) + lam_err y + mid_err y +
        (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step))) + (#V_gt : ℝ) +
        ((M₀ + 1 : ℕ) : ℝ)) ≤ avg_y := by
    have hsum_y : ∑ y ∈ V_le, (p_h ^ (deg n y) + lam_err y + mid_err y +
          (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step)) =
        (∑ y ∈ V_le, p_h ^ (deg n y)) + (∑ y ∈ V_le, lam_err y) + (∑ y ∈ V_le, mid_err y) +
          (#V_le : ℝ) * ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    have hc_bd : N_n⁻¹ * (#V_le : ℝ) *
        ((M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step)) ≤
        (M₀ : ℝ) * Z.real (Set.Ici J) + 3 * ((M₀ : ℝ) * η_step) :=
      mul_le_of_le_one_left (add_nonneg (by positivity)
        (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hη_nn))) hV_le_rat
    rw [hsum_y]; dsimp only [p_h, lam_err, mid_err, avg_y] at h1_hi h2_hi h3_hi h4_hi hc_bd ⊢
    have hM_div' : N_n⁻¹ * ((M₀ + 1 : ℕ) : ℝ) < ε_p / 32 := by
      simpa only [N_n, div_eq_inv_mul, mul_comm] using hM_div
    nlinarith only [h1_hi, h2_hi, h3_hi, h4_hi, hc_bd, hZJ, hMη, hM_div', hN_pos, hεp]
  have hx_le (x : CompartmentVertex d (k n) (m n)) (_hx : x ∈ V_le) :
      N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y) ≤
        (p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y +
          (2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
            4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail + μ.real E₁_emptyᶜ) := by
    let Extinct_x : Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) := {σ |
      let res := exploreClean (deg n) h J M₀ σ ((emptyStubState (deg n)).nextAttempt x)
      res.2 = true ∧ res.1.totalQueue = 0}
    have hsd_x := hsand (emptyStubState (deg n)) x (stubInv_emptyStubState _) (by simp) (by simp)
      (by simp)
    have hE_eq : {σ | IsMacroBalancedMatching (deg n) θ₁ σ ∧
        AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} = E₁_empty := by
      ext σ; simp [E₁_empty, agreesOn_iff]
    rw [hE_eq] at hsd_x
    have hEθ_x1 : μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧
        AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} ≤ 1 :=
      measureReal_le_one
    have herr_x_bound : μ.real ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) ≤
        2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
          4 * ((M₀ : ℝ) * η_step) + ε_tail := by
      rw [measureReal_sdiff hsd_x.1 .of_discrete (measure_ne_top _ _)]
      have h1 : (p_h ^ (deg n x) + lam_err x + mid_err x + (M₀ : ℝ) * Z.real (Set.Ici J) +
            3 * ((M₀ : ℝ) * η_step)) * μ.real E₁_empty + ε_tail *
            μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧
              AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} -
            (p_h ^ (deg n x) - (lam_err x + (M₀ : ℝ) * Z.real (Set.Ici J) +
              (M₀ : ℝ) * η_step)) * μ.real E₁_empty =
          (2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
            4 * ((M₀ : ℝ) * η_step)) * μ.real E₁_empty +
            ε_tail * μ.real {σ | IsMacroBalancedMatching (deg n) θ σ ∧
              AgreesOn (emptyStubState (deg n)).A (emptyStubState (deg n)).f σ} := by ring
      have h2 : 0 ≤ 2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
          4 * ((M₀ : ℝ) * η_step) := by
        have hl0 : 0 ≤ lam_err x := measureReal_nonneg
        have hm0 : 0 ≤ mid_err x := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
        have hZ0 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
        have hη0 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
        linarith only [hl0, hm0, hZ0, hη0]
      nlinarith only [hsd_x.2.1, hsd_x.2.2.2, h1, h2, hE1_le1, hEθ_x1, hεt0]
    have hsplit_xy (y : CompartmentVertex d (k n) (m n)) :
        μ.real (Small x ∩ Small y) ≤
          μ.real (E₁_empty ∩ Extinct_x ∩ Small y) +
            μ.real ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) + μ.real E₁_emptyᶜ := by
      have hsub : Small x ∩ Small y ⊆ (E₁_empty ∩ Extinct_x ∩ Small y) ∪
          ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) ∪ E₁_emptyᶜ := fun σ ⟨hsx, hsy⟩ ↦ by
        by_cases hE : σ ∈ E₁_empty
        · by_cases hEx : σ ∈ Extinct_x
          · exact .inl (.inl ⟨⟨hE, hEx⟩, hsy⟩)
          · exact .inl (.inr ⟨⟨hE, hsx⟩, fun hc ↦ hEx hc.2⟩)
        · exact .inr hE
      exact (measureReal_mono hsub (measure_ne_top _ _)).trans
        ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
    obtain ⟨I_ext, hI_bds, hI_disj_θ, hI_eq, hI_meas⟩ :=
      emptyStubState_extinct_partition (deg := deg n) (θ := θ) (θ₁ := θ₁) (h := h) (J := J)
        (M₀ := M₀) x
    let E₁_of (st_x : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ₁ σ ∧ AgreesOn st_x.A st_x.f σ}
    let Eθ_of (st_x : StubState (deg n)) :=
      {σ | IsMacroBalancedMatching (deg n) θ σ ∧ AgreesOn st_x.A st_x.f σ}
    have hI_disj_1 : (↑I_ext : Set (StubState (deg n))).PairwiseDisjoint E₁_of := by
      intro s₁ hs₁ s₂ hs₂ hne
      refine (hI_disj_θ hs₁ hs₂ hne).mono ?_ ?_
      · intro σ hσ; exact ⟨isMacroBalancedMatching_mono_theta hθ₁_le hσ.1, hσ.2⟩
      · intro σ hσ; exact ⟨isMacroBalancedMatching_mono_theta hθ₁_le hσ.1, hσ.2⟩
    have hI_sum_θ : ∑ st_x ∈ I_ext, μ.real (Eθ_of st_x) ≤ 1 := by
      rw [← measureReal_biUnion_finset hI_disj_θ (fun _ _ ↦ .of_discrete)
        (fun _ _ ↦ measure_ne_top _ _)]
      exact measureReal_le_one
    let g_y (y : CompartmentVertex d (k n) (m n)) : ℝ :=
      p_h ^ (deg n y) + lam_err y + mid_err y + (M₀ : ℝ) * Z.real (Set.Ici J) +
        3 * ((M₀ : ℝ) * η_step)
    have hg_nn : ∀ y, 0 ≤ g_y y := fun y ↦ by
      have hp0 : 0 ≤ p_h ^ (deg n y) := pow_nonneg hp_mem.1 _
      have hl0 : 0 ≤ lam_err y := measureReal_nonneg
      have hm0 : 0 ≤ mid_err y := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
      have hZ0 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
      have hη0 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
      dsimp only [g_y]; linarith only [hp0, hl0, hm0, hZ0, hη0]
    have hsum_st (st_x : StubState (deg n)) (hst : st_x ∈ I_ext) :
        N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_of st_x ∩ Small y) ≤
          avg_y * μ.real (E₁_of st_x) + ε_tail * μ.real (Eθ_of st_x) := by
      obtain ⟨hi_st, hVs_st, hAs_st⟩ := hI_bds st_x hst
      let V_in := V.filter (· ∈ st_x.V_seen)
      let V_out := V.filter (· ∉ st_x.V_seen)
      let V_out_le := V_out.filter (fun y ↦ deg n y ≤ J)
      let V_out_gt := V_out.filter (fun y ↦ ¬ deg n y ≤ J)
      have hsplit_sum : ∑ y ∈ V, μ.real (E₁_of st_x ∩ Small y) =
          (∑ y ∈ V_in, μ.real (E₁_of st_x ∩ Small y)) +
            (∑ y ∈ V_out_le, μ.real (E₁_of st_x ∩ Small y)) +
            (∑ y ∈ V_out_gt, μ.real (E₁_of st_x ∩ Small y)) := by
        rw [← Finset.sum_filter_add_sum_filter_not V (· ∈ st_x.V_seen),
          ← Finset.sum_filter_add_sum_filter_not V_out (fun y ↦ deg n y ≤ J)]
        ring
      have h1_in : ∑ y ∈ V_in, μ.real (E₁_of st_x ∩ Small y) ≤
          ((M₀ + 1 : ℕ) : ℝ) * μ.real (E₁_of st_x) := by
        calc ∑ y ∈ V_in, μ.real (E₁_of st_x ∩ Small y)
            ≤ ∑ _y ∈ V_in, μ.real (E₁_of st_x) :=
              Finset.sum_le_sum fun _ _ ↦
                measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
          _ = (#V_in : ℝ) * μ.real (E₁_of st_x) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((M₀ + 1 : ℕ) : ℝ) * μ.real (E₁_of st_x) := by
              refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
              exact_mod_cast (Finset.card_le_card (fun y hy ↦ (Finset.mem_filter.mp hy).2)).trans
                hVs_st
      have h2_le : ∑ y ∈ V_out_le, μ.real (E₁_of st_x ∩ Small y) ≤
          (∑ y ∈ V_le, g_y y) * μ.real (E₁_of st_x) +
            (#V_le : ℝ) * ε_tail * μ.real (Eθ_of st_x) := by
        have hsub_Vle : V_out_le ⊆ V_le := fun y hy ↦ by
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1).1, hy2⟩
        calc ∑ y ∈ V_out_le, μ.real (E₁_of st_x ∩ Small y)
            ≤ ∑ y ∈ V_out_le, (g_y y * μ.real (E₁_of st_x) + ε_tail * μ.real (Eθ_of st_x)) := by
              refine Finset.sum_le_sum fun y hy ↦ ?_
              have hny : y ∉ st_x.V_seen :=
                (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
              exact (hsand st_x y hi_st hVs_st hAs_st hny).2.2.2
          _ = (∑ y ∈ V_out_le, g_y y) * μ.real (E₁_of st_x) +
                (#V_out_le : ℝ) * ε_tail * μ.real (Eθ_of st_x) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (∑ y ∈ V_le, g_y y) * μ.real (E₁_of st_x) +
                (#V_le : ℝ) * ε_tail * μ.real (Eθ_of st_x) := by
              refine add_le_add
                (mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub_Vle
                  fun y _ _ ↦ hg_nn y) measureReal_nonneg)
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (Nat.cast_le.mpr (Finset.card_le_card hsub_Vle)) hεt0) measureReal_nonneg)
      have h3_gt : ∑ y ∈ V_out_gt, μ.real (E₁_of st_x ∩ Small y) ≤
          (#V_gt : ℝ) * μ.real (E₁_of st_x) := by
        have hsub_Vgt : V_out_gt ⊆ V_gt := fun y hy ↦ by
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy1).1, lt_of_not_ge hy2⟩
        calc ∑ y ∈ V_out_gt, μ.real (E₁_of st_x ∩ Small y)
            ≤ ∑ _y ∈ V_out_gt, μ.real (E₁_of st_x) :=
              Finset.sum_le_sum fun _ _ ↦
                measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
          _ = (#V_out_gt : ℝ) * μ.real (E₁_of st_x) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (#V_gt : ℝ) * μ.real (E₁_of st_x) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub_Vgt))
                measureReal_nonneg
      have hsum_all : ∑ y ∈ V, μ.real (E₁_of st_x ∩ Small y) ≤
          ((∑ y ∈ V_le, g_y y) + (#V_gt : ℝ) + ((M₀ + 1 : ℕ) : ℝ)) * μ.real (E₁_of st_x) +
            (#V_le : ℝ) * ε_tail * μ.real (Eθ_of st_x) := by
        linarith only [hsplit_sum, h1_in, h2_le, h3_gt]
      calc N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_of st_x ∩ Small y)
          ≤ (N_n⁻¹ * ((∑ y ∈ V_le, g_y y) + (#V_gt : ℝ) + ((M₀ + 1 : ℕ) : ℝ))) *
              μ.real (E₁_of st_x) + (N_n⁻¹ * (#V_le : ℝ)) * (ε_tail * μ.real (Eθ_of st_x)) := by
            have := mul_le_mul_of_nonneg_left hsum_all hN_nn
            linarith only [this]
        _ ≤ avg_y * μ.real (E₁_of st_x) + 1 * (ε_tail * μ.real (Eθ_of st_x)) := by
            refine add_le_add (mul_le_mul_of_nonneg_right havg_y_bd measureReal_nonneg)
              (mul_le_mul_of_nonneg_right hV_le_rat (mul_nonneg hεt0 measureReal_nonneg))
        _ = avg_y * μ.real (E₁_of st_x) + ε_tail * μ.real (Eθ_of st_x) := by ring
    have hExt_y : N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_empty ∩ Extinct_x ∩ Small y) ≤
        (p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y + ε_tail := by
      have hterm_eq (y : CompartmentVertex d (k n) (m n)) :
          μ.real (E₁_empty ∩ Extinct_x ∩ Small y) =
            ∑ st_x ∈ I_ext, μ.real (E₁_of st_x ∩ Small y) := by
        have hset : E₁_empty ∩ Extinct_x ∩ Small y = ⋃ st_x ∈ I_ext, (E₁_of st_x ∩ Small y) := by
          dsimp only [E₁_of, E₁_empty, Extinct_x]; rw [hI_eq, Set.iUnion₂_inter]
        rw [hset]
        exact measureReal_biUnion_finset (fun s₁ hs₁ s₂ hs₂ hne ↦
          (hI_disj_1 hs₁ hs₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
          (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
      have hEx_le : μ.real (E₁_empty ∩ Extinct_x) ≤ p_h ^ (deg n x) + (M₀ : ℝ) * η_step := by
        have hnn : 0 ≤ p_h ^ (deg n x) + (M₀ : ℝ) * η_step :=
          add_nonneg (pow_nonneg hp_mem.1 _) (mul_nonneg (Nat.cast_nonneg _) hη_nn)
        dsimp only [μ, E₁_empty, Extinct_x, p_h] at hE1_le1 ⊢
        exact hsd_x.2.2.1.trans (mul_le_of_le_one_right hnn hE1_le1)
      calc N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_empty ∩ Extinct_x ∩ Small y)
          = ∑ st_x ∈ I_ext, (N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_of st_x ∩ Small y)) := by
            simp_rw [hterm_eq]; rw [Finset.sum_comm, Finset.mul_sum]
        _ ≤ ∑ st_x ∈ I_ext, (avg_y * μ.real (E₁_of st_x) + ε_tail * μ.real (Eθ_of st_x)) :=
            Finset.sum_le_sum hsum_st
        _ = avg_y * (∑ st_x ∈ I_ext, μ.real (E₁_of st_x)) +
              ε_tail * (∑ st_x ∈ I_ext, μ.real (Eθ_of st_x)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = avg_y * μ.real (E₁_empty ∩ Extinct_x) +
              ε_tail * (∑ st_x ∈ I_ext, μ.real (Eθ_of st_x)) := by
            dsimp only [μ, E₁_empty, Extinct_x]; rw [← hI_meas]
        _ ≤ avg_y * (p_h ^ (deg n x) + (M₀ : ℝ) * η_step) + ε_tail * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hEx_le havg_y_nn)
              (mul_le_mul_of_nonneg_left hI_sum_θ hεt0)
        _ = (p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y + ε_tail := by ring
    have hsum_xy : ∑ y ∈ V, μ.real (Small x ∩ Small y) ≤
        (∑ y ∈ V, μ.real (E₁_empty ∩ Extinct_x ∩ Small y)) +
          (#V : ℝ) * (μ.real ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) + μ.real E₁_emptyᶜ) :=
      (Finset.sum_le_sum fun y _ ↦ hsplit_xy y).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring)
    calc N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y)
        ≤ N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_empty ∩ Extinct_x ∩ Small y) +
            (N_n⁻¹ * (#V : ℝ)) *
              (μ.real ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) + μ.real E₁_emptyᶜ) := by
          have := mul_le_mul_of_nonneg_left hsum_xy hN_nn; linarith only [this]
      _ = N_n⁻¹ * ∑ y ∈ V, μ.real (E₁_empty ∩ Extinct_x ∩ Small y) +
            (μ.real ((E₁_empty ∩ Small x) \ (E₁_empty ∩ Extinct_x)) + μ.real E₁_emptyᶜ) := by
          rw [hV_card, inv_mul_cancel₀ hN_pos.ne', one_mul]
      _ ≤ ((p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y + ε_tail) +
            ((2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
              4 * ((M₀ : ℝ) * η_step) + ε_tail) + μ.real E₁_emptyᶜ) :=
          add_le_add hExt_y (add_le_add herr_x_bound le_rfl)
      _ = (p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y +
            (2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
              4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail + μ.real E₁_emptyᶜ) := by ring
  have hx_gt (x : CompartmentVertex d (k n) (m n)) :
      N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y) ≤ 1 := by
    calc N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y)
        ≤ N_n⁻¹ * ∑ _y ∈ V, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ measureReal_le_one) hN_nn
      _ = N_n⁻¹ * (#V : ℝ) := by simp
      _ = 1 := by rw [hV_card, inv_mul_cancel₀ hN_pos.ne']
  have houter_split : N_n⁻¹ * N_n⁻¹ * ∑ x ∈ V, ∑ y ∈ V, μ.real (Small x ∩ Small y) =
      N_n⁻¹ * (∑ x ∈ V_le, (N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y)) +
        ∑ x ∈ V_gt, (N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y))) := by
    rw [← Finset.sum_filter_add_sum_filter_not V (fun x ↦ deg n x ≤ J),
      show V.filter (fun x ↦ ¬ deg n x ≤ J) = V_gt from by ext x; simp [V_gt],
      mul_assoc, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hsum_Vle : ∑ x ∈ V_le, (N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y)) ≤
      (∑ x ∈ V_le, p_h ^ (deg n x)) * avg_y + 2 * (∑ x ∈ V_le, lam_err x) +
        (∑ x ∈ V_le, mid_err x) + (#V_le : ℝ) * ((M₀ : ℝ) * η_step * avg_y +
          2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) + 4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail +
          μ.real E₁_emptyᶜ) := by
    calc ∑ x ∈ V_le, (N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y))
        ≤ ∑ x ∈ V_le, ((p_h ^ (deg n x) + (M₀ : ℝ) * η_step) * avg_y +
            (2 * lam_err x + mid_err x + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
              4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail + μ.real E₁_emptyᶜ)) :=
          Finset.sum_le_sum hx_le
      _ = _ := by
          simp only [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]; ring
  have hsum_Vgt : ∑ x ∈ V_gt, (N_n⁻¹ * ∑ y ∈ V, μ.real (Small x ∩ Small y)) ≤ (#V_gt : ℝ) :=
    (Finset.sum_le_sum fun x _ ↦ hx_gt x).trans_eq (by simp)
  have hmain : N_n⁻¹ * N_n⁻¹ * ∑ x ∈ V, ∑ y ∈ V, μ.real (Small x ∩ Small y) ≤
      (N_n⁻¹ * ∑ x ∈ V_le, p_h ^ (deg n x)) * avg_y + 2 * (N_n⁻¹ * ∑ x ∈ V_le, lam_err x) +
        (N_n⁻¹ * ∑ x ∈ V_le, mid_err x) + (N_n⁻¹ * (#V_le : ℝ)) * ((M₀ : ℝ) * η_step * avg_y +
          2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) + 4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail +
          μ.real E₁_emptyᶜ) + N_n⁻¹ * (#V_gt : ℝ) := by
    have := mul_le_mul_of_nonneg_left (add_le_add hsum_Vle hsum_Vgt) hN_nn
    linarith only [houter_split, this]
  have hp_bd : (N_n⁻¹ * ∑ x ∈ V_le, p_h ^ (deg n x)) * avg_y ≤
      (twoStageExtinctionProb D + ε_p / 128) * avg_y :=
    mul_le_mul_of_nonneg_right h1_hi havg_y_nn
  have hMη_avg : (M₀ : ℝ) * η_step * avg_y ≤ (ε_p / 192) * (5 / 4) := by
    have havg_le : avg_y ≤ 5 / 4 := by dsimp only [avg_y]; linarith only [hρ_mem.2, hεp1]
    exact mul_le_mul hMη havg_le havg_y_nn (by positivity)
  have hconst_nn : 0 ≤ (M₀ : ℝ) * η_step * avg_y + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
      4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail + μ.real E₁_emptyᶜ := by
    have h1 : 0 ≤ (M₀ : ℝ) * η_step * avg_y :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hη_nn) havg_y_nn
    have h2 : 0 ≤ (M₀ : ℝ) * Z.real (Set.Ici J) := by positivity
    have h3 : 0 ≤ (M₀ : ℝ) * η_step := mul_nonneg (Nat.cast_nonneg _) hη_nn
    have h4 : 0 ≤ μ.real E₁_emptyᶜ := measureReal_nonneg
    linarith only [h1, h2, h3, hεt0, h4]
  have hconst_mul : (N_n⁻¹ * (#V_le : ℝ)) * ((M₀ : ℝ) * η_step * avg_y +
        2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) + 4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail +
        μ.real E₁_emptyᶜ) ≤
      (M₀ : ℝ) * η_step * avg_y + 2 * ((M₀ : ℝ) * Z.real (Set.Ici J)) +
        4 * ((M₀ : ℝ) * η_step) + 2 * ε_tail + μ.real E₁_emptyᶜ :=
    mul_le_of_le_one_left hconst_nn hV_le_rat
  have hε2 : ε_p * ε_p ≤ ε_p := mul_le_of_le_one_left hεp.le hεp1
  have hquad : (twoStageExtinctionProb D + ε_p / 128) * avg_y ≤
      (twoStageExtinctionProb D) ^ 2 + (133 / 512 : ℝ) * ε_p := by
    dsimp only [avg_y]
    nlinarith only [hρ_mem.1, hρ_mem.2, hεp, hε2]
  have hεp_le : ε_p ≤ δ := min_le_left _ _
  dsimp only [μ, N_n, Small, p_h, lam_err, mid_err] at hmain hp_bd h2_hi h3_hi h4_hi ⊢
  linarith only [hmain, hp_bd, hquad, h2_hi, h3_hi, h4_hi, hconst_mul, hMη_avg, hZJ, hMη,
    hεt_lt, hE1_comp, hεp_le, hεp]

/-- **Theorem 2.2 (Two-vertex Chebyshev concentration)**: the fraction of vertices whose
connected component has size at most `β * log (m n)` converges in probability to
`twoStageExtinctionProb D`. -/
theorem tendsto_prob_abs_smallComponent_fraction_sub_extProb {d : ℕ} (hd : 1 ≤ d) {k m : ℕ → ℕ}
    [∀ n, NeZero (k n)] {deg : ∀ n, CompartmentVertex d (k n) (m n) → ℕ} {D : Measure ℕ}
    [IsProbabilityMeasure D]
    (hconv : ConvergentDegreeSeq k m deg D)
    (hmgf : ∃ t > 0, Integrable (fun r : ℕ ↦ Real.exp (t * (r : ℝ))) D)
    (hsuper : 0 < ∫ r : ℕ, (r : ℝ) * ((r : ℝ) - 2) ∂D)
    (hk_top : ∀ᶠ n in atTop, 3 ≤ k n)
    (hkmn : Tendsto (fun n : ℕ ↦ ((k n : ℝ) ^ d * (m n : ℝ)) / (n : ℝ)) atTop (𝓝 1))
    (hm_poly : ∃ κ : ℕ, Tendsto (fun n : ℕ ↦ (n : ℝ) / ((m n : ℝ) ^ κ)) atTop (𝓝 0))
    (β : ℝ) (hβ : 0 < β) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n ↦ (compartmentModelMeasure (deg n)).real
        {σ | ε < |((Finset.univ.filter fun v : CompartmentVertex d (k n) (m n) ↦
              (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)).card : ℝ) / (n : ℝ) -
            twoStageExtinctionProb D|})
      atTop (𝓝 0) := by
  classical
  let ρ := twoStageExtinctionProb D
  have hρ_mem := twoStageExtinctionProb_mem_Ico hmgf hsuper
  have hm_top : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop := hm_top_of_hkmn_poly hkmn hm_poly
  rw [Metric.tendsto_atTop]; intro γ hγ
  let ε₂ : ℝ := ε / 2
  have hε₂ : 0 < ε₂ := half_pos hε
  let δ : ℝ := min 1 (γ * ε₂ ^ 2 / 4)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have h_rat := hkmn.eventually (Metric.ball_mem_nhds (1 : ℝ) hε₂)
  have h_mean := (tendsto_uniformVertex_component_le_extProb hd hconv hmgf hsuper hk_top hkmn
    hm_poly β hβ).eventually (Metric.ball_mem_nhds ρ hδ)
  have h_2nd := second_moment_smallComponent_le hd hconv hmgf hsuper hk_top hkmn hm_poly hβ hδ
  have h_all : ∀ᶠ n in atTop,
      ((compartmentModelMeasure (deg n)).real
        {σ | ε < |((Finset.univ.filter fun v : CompartmentVertex d (k n) (m n) ↦
              (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)).card : ℝ) / (n : ℝ) - ρ|}
        < γ) := by
    filter_upwards [h_rat, h_mean, h_2nd, hk_top, hm_top.eventually_ge_atTop 1]
      with n hrat hmean h2nd hk3 hm1
    let μ := compartmentModelMeasure (deg n)
    let N_n : ℝ := (k n : ℝ) ^ d * (m n : ℝ)
    let Small (v : CompartmentVertex d (k n) (m n)) :
        Set (Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :=
      {σ | (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)}
    let C (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) : ℕ :=
      (Finset.univ.filter fun v ↦ (#(componentFinset σ v) : ℝ) ≤ β * Real.log (m n : ℝ)).card
    let F (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) : ℝ := N_n⁻¹ * (C σ : ℝ)
    have hk_pos : (0 : ℝ) < (k n : ℝ) := by exact_mod_cast (by omega : 0 < k n)
    have hm_pos : (0 : ℝ) < (m n : ℝ) := by linarith only [hm1]
    have hN_pos : 0 < N_n := mul_pos (pow_pos hk_pos d) hm_pos
    have hF_nn : ∀ σ, 0 ≤ F σ := fun _ ↦ mul_nonneg (inv_nonneg.mpr hN_pos.le) (Nat.cast_nonneg _)
    have hF_le1 : ∀ σ, F σ ≤ 1 := fun σ ↦ by
      have hc : (C σ : ℝ) ≤ N_n := by
        have h1 : C σ ≤ Fintype.card (CompartmentVertex d (k n) (m n)) :=
          Finset.card_filter_le _ _
        rw [card_compartmentVertex] at h1; exact (Nat.cast_le.mpr h1).trans_eq (by push_cast; rfl)
      dsimp only [F]; rw [← div_eq_inv_mul, div_le_one hN_pos]; exact hc
    have hC_sum (σ : Equiv.Perm (SimpleGraph.HalfEdge (deg n))) :
        (C σ : ℝ) = ∑ v : CompartmentVertex d (k n) (m n),
          (Small v).indicator (fun _ ↦ (1 : ℝ)) σ := by
      simp only [C, Small, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole]
    have hF_int : ∫ σ, F σ ∂μ = N_n⁻¹ * ∑ v, μ.real (Small v) := by
      have h1 : F = fun σ ↦ N_n⁻¹ * ∑ v, (Small v).indicator (fun _ ↦ (1 : ℝ)) σ := by
        ext σ; simp only [F, hC_sum]
      rw [h1, integral_const_mul, integral_finsetSum _ fun _ _ ↦ .of_finite]
      congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
      exact integral_indicator_one .of_discrete
    have hF2_int : ∫ σ, (F σ) ^ 2 ∂μ = N_n⁻¹ * N_n⁻¹ * ∑ x, ∑ y, μ.real (Small x ∩ Small y) := by
      have h1 : (fun σ ↦ (F σ) ^ 2) = fun σ ↦
          N_n⁻¹ * N_n⁻¹ * ∑ x, ∑ y, (Small x ∩ Small y).indicator (fun _ ↦ (1 : ℝ)) σ := by
        ext σ
        have hind (x y) : (Small x).indicator (fun _ ↦ (1 : ℝ)) σ *
            (Small y).indicator (fun _ ↦ (1 : ℝ)) σ =
            (Small x ∩ Small y).indicator (fun _ ↦ (1 : ℝ)) σ := by
          by_cases hx : σ ∈ Small x <;> by_cases hy : σ ∈ Small y <;> simp [hx, hy]
        dsimp only [F]; rw [hC_sum, sq, mul_mul_mul_comm, Finset.sum_mul_sum]
        simp_rw [hind]
      rw [h1, integral_const_mul, integral_finsetSum _ fun _ _ ↦ .of_finite]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [integral_finsetSum _ fun _ _ ↦ .of_finite]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact integral_indicator_one .of_discrete
    have hvar_int : ∫ σ, (F σ - ρ) ^ 2 ∂μ ≤ 3 * δ := by
      have hexp : (fun σ ↦ (F σ - ρ) ^ 2) = fun σ ↦ (F σ) ^ 2 - 2 * ρ * F σ + ρ ^ 2 := by
        ext σ; ring
      have hsub1 : ∫ σ, ((F σ) ^ 2 - 2 * ρ * F σ + ρ ^ 2) ∂μ =
          (∫ σ, (F σ) ^ 2 ∂μ) - 2 * ρ * (∫ σ, F σ ∂μ) + ρ ^ 2 := by
        rw [integral_add (f := fun σ ↦ F σ ^ 2 - 2 * ρ * F σ) (g := fun _ ↦ ρ ^ 2)
            .of_finite (integrable_const _),
          integral_sub (f := fun σ ↦ F σ ^ 2) (g := fun σ ↦ 2 * ρ * F σ)
            .of_finite .of_finite,
          integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
      rw [hexp, hsub1, hF_int, hF2_int]
      have hm_abs : |N_n⁻¹ * ∑ v, μ.real (Small v) - ρ| < δ := by
        rw [← Real.dist_eq]; exact hmean
      have hm_lo : ρ - δ ≤ N_n⁻¹ * ∑ v, μ.real (Small v) := by linarith only [(abs_lt.mp hm_abs).1]
      dsimp only [μ, N_n, Small] at h2nd ⊢
      nlinarith only [h2nd, hm_lo, hρ_mem.1, hρ_mem.2, hδ]
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ)
      (Eventually.of_forall fun σ ↦ sq_nonneg (F σ - ρ)) .of_finite (ε₂ ^ 2)
    have hsub : {σ | ε < |(C σ : ℝ) / (n : ℝ) - ρ|} ⊆ {σ | ε₂ ^ 2 ≤ (F σ - ρ) ^ 2} := by
      intro σ hσ
      rw [Set.mem_ofPred_eq] at hσ ⊢
      have hrat_lt : |N_n / (n : ℝ) - 1| < ε₂ := by rw [← Real.dist_eq]; exact hrat
      have hdiv_eq : (C σ : ℝ) / (n : ℝ) - ρ = F σ * (N_n / (n : ℝ) - 1) + (F σ - ρ) := by
        have hF_mul : F σ * (N_n / (n : ℝ)) = (C σ : ℝ) / (n : ℝ) := by
          calc F σ * (N_n / (n : ℝ)) = N_n⁻¹ * (C σ : ℝ) * (N_n / (n : ℝ)) := rfl
            _ = (C σ : ℝ) / (n : ℝ) := by field_simp [hN_pos.ne']
        linarith only [hF_mul]
      have habs : |(C σ : ℝ) / (n : ℝ) - ρ| ≤ |F σ| * |N_n / (n : ℝ) - 1| + |F σ - ρ| := by
        rw [hdiv_eq, ← abs_mul]; exact abs_add_le _ _
      have hmul : |F σ| * |N_n / (n : ℝ) - 1| < ε₂ := by
        rw [abs_of_nonneg (hF_nn σ)]
        calc F σ * |N_n / (n : ℝ) - 1|
            ≤ 1 * |N_n / (n : ℝ) - 1| :=
              mul_le_mul_of_nonneg_right (hF_le1 σ) (abs_nonneg _)
          _ = |N_n / (n : ℝ) - 1| := one_mul _
          _ < ε₂ := hrat_lt
      have hε_eq : ε = 2 * ε₂ := by dsimp only [ε₂]; ring
      have hF_gt : ε₂ < |F σ - ρ| := by linarith only [hσ, habs, hmul, hε_eq]
      have hsq : ε₂ ^ 2 < |F σ - ρ| ^ 2 := by nlinarith only [hε₂, hF_gt]
      exact (by rwa [sq_abs] at hsq : ε₂ ^ 2 < (F σ - ρ) ^ 2).le
    have hmeas_bd : ε₂ ^ 2 * μ.real {σ | ε < |(C σ : ℝ) / (n : ℝ) - ρ|} ≤ 3 * δ :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _))
        (sq_nonneg ε₂)).trans (hmark.trans hvar_int)
    have hδ_lt : 3 * δ < γ * ε₂ ^ 2 := by
      have h1 : δ ≤ γ * ε₂ ^ 2 / 4 := min_le_right _ _
      have h2 : 0 < γ * ε₂ ^ 2 := by positivity
      linarith only [h1, h2]
    have hε2_pos : 0 < ε₂ ^ 2 := sq_pos_of_pos hε₂
    have hlt_mul : ε₂ ^ 2 * μ.real {σ | ε < |(C σ : ℝ) / (n : ℝ) - ρ|} < γ * ε₂ ^ 2 :=
      hmeas_bd.trans_lt hδ_lt
    nlinarith only [hlt_mul, hε2_pos]
  exact Filter.eventually_atTop.mp (h_all.mono fun n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hn)

end MainTheorems

end Papers.arxiv_2108_04112

