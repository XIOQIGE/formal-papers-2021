module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_10943.MainTheoremPart1

import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Theorem 1.1 `(ii)`, Time-Zero Counterexample, and Non-Vacuity Witness

This module completes the formalization of Vitalii Konarovskyi's preprint *On Number of Particles
in Coalescing-Fragmentating Wasserstein Dynamics* (`arXiv:2102.10943`):

1. **Theorem 1.1 `(ii)` (`thm_main_theorem_part2`)**: if `♯ξ < ∞`, then almost surely
   `♯X_t < ∞` simultaneously for all `t > 0`.
2. **Finite-initial-value extension (`thm_main_theorem_part2_of_finite_init`)**: if additionally
   `♯g < ∞`, then almost surely `♯X_t < ∞` simultaneously for all `t ∈ [0, ∞)`.
3. **Time-zero counterexample (`finiteness_prob_zero_at_zero_of_infinite_init` and
   `exists_infinite_init_and_finite_potential`)**: when `♯g = ∞` (for example `g(u) = u` and
   `ξ = 0`, satisfying all standing assumptions of Theorem 1.1 `(ii)`), `X_0 = g` almost surely,
   so `P {ω | ∀ t ≥ 0, ♯X_t < ∞} = 0` rather than `1`.
4. **Non-vacuity witness (`exists_isCFWDWeakSolution_constL2`)**: explicit weak solution for any
   constant initial datum and constant potential under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2102.10943».thm_main_theorem_part2`
* `Papers.«arxiv-2102.10943».thm_main_theorem_part2_of_finite_init`
* `Papers.«arxiv-2102.10943».not_dense_infinite_particles_of_finite_potential`
* `Papers.«arxiv-2102.10943».thm_main_theorem_iff_dense`
* `Papers.«arxiv-2102.10943».finiteness_prob_zero_at_zero_of_infinite_init`
* `Papers.«arxiv-2102.10943».exists_infinite_init_and_finite_potential`
* `Papers.«arxiv-2102.10943».exists_isCFWDWeakSolution_constL2`

## Source correspondence

* `Konarovskyi.tex`, Section 1 (`thm_main_theorem` `(ii)`,
  `equ_finiteness_of_number_of_particles`) and Section 3 (lines 285–307).

## Formalization notes

* `Konarovskyi.tex:150-154, 306` (`thm_main_theorem` `(ii)`): the unmodified claim
  `P {♯X_t < ∞, t ∈ [0, ∞)} = 1` fails at `t = 0` when `♯g = ∞` (see
  `Papers/arxiv-2102.10943/README.md`, `## Formalization Notes`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

/-! ### Part `(ii)` of Theorem 1.1 (`t > 0` and finite-`g` repair) -/

private lemma supermartingale_inner_testStep_min {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X)
    {I : ℝ≥0 → Ω → L2Unit}
    (hI_int : ∀ T : ℝ≥0, ∃ Φ : ℝ≥0 → Ω → (L2Unit →L[ℝ] L2Unit),
      ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1))
    (hae_eq1 : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (X t ω).1 = g.1 + I t ω +
      ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1))
    (N : ℝ≥0) {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ 1)
    (hξ0 : ⟪ξ.1, testStep r₁ r₂⟫_ℝ = 0) :
    Supermartingale (fun t ω ↦ ⟪(X (min t N) ω).1, testStep r₁ r₂⟫_ℝ) ℱ P := by
  have : TopologicalSpace.SeparableSpace L2Unit := separableSpace_L2Unit
  obtain ⟨hβ, hXc, hX_sm, hX_lp, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let h : L2Unit := testStep r₁ r₂
  let V : ℝ≥0 → Ω → ℝ := fun t ω ↦ ⟪(X (min t N) ω).1, h⟫_ℝ
  have hV_adp : StronglyAdapted ℱ V := fun t ↦
    (continuous_id.inner continuous_const).comp_stronglyMeasurable
      ((hX_sm (min t N)).mono (ℱ.mono (min_le_left t N)))
  have hV_int (t : ℝ≥0) : Integrable (V t) P := by
    have hint := (innerSL ℝ h).integrable_comp ((hX_lp (min t N)).integrable one_le_two)
    simpa [V, real_inner_comm] using hint
  obtain ⟨Φ, hΦ, _⟩ := hI_int N
  let M_min : ℝ≥0 → Ω → ℝ := fun t ω ↦ ⟪h, I (min t N) ω⟫_ℝ
  have hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e N
      (fun s ω ↦ (innerSL ℝ h).comp (Φ s ω)) (fun t ω ↦ ⟪h, I t ω⟫_ℝ) :=
    ProbabilityTheory.IsCylindricalHSWienerIntegral.inner_const hβ h hΦ
  have hM_mart : Martingale M_min ℱ P :=
    ProbabilityTheory.IsCylindricalHSWienerIntegral.mart_min hβ hM
  refine ⟨hV_adp, fun s t hst ↦ ?_, hV_int⟩
  let U : Ω → ℝ := fun ω ↦ V s ω + (M_min t ω - M_min s ω)
  have hU_int : Integrable U P :=
    (hV_int s).add ((hM_mart.integrable t).sub (hM_mart.integrable s))
  have hξh : ⟪h, ξ.1⟫_ℝ = 0 := by
    rw [real_inner_comm ξ.1 h]
    exact hξ0
  have hle : V t ≤ᵐ[P] U := by
    filter_upwards [hae_eq1] with ω hω
    have hV_eq (u : ℝ≥0) : V u ω = ⟪h, g.1⟫_ℝ + M_min u ω -
        ∫ r in Set.Icc (0 : ℝ) ((min u N : ℝ≥0) : ℝ),
          ⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ := by
      have hint := integrableOn_sub_projCLM (hXc ω) ξ.1 0 ((min u N : ℝ≥0) : ℝ)
      have hcomm := (innerSL ℝ h).integral_comp_comm hint
      have h1 := congrArg (fun z : L2Unit ↦ ⟪h, z⟫_ℝ) (hω (min u N))
      rw [inner_add_right, inner_add_right] at h1
      change ⟪h, (X (min u N) ω).1⟫_ℝ = ⟪h, g.1⟫_ℝ + M_min u ω + (innerSL ℝ h) _ at h1
      rw [← hcomm] at h1
      have hint_eq :
          (∫ r in Set.Icc (0 : ℝ) ((min u N : ℝ≥0) : ℝ),
              (innerSL ℝ h) (ξ.1 - projCLM (X r.toNNReal ω).1 ξ.1)) =
            - ∫ r in Set.Icc (0 : ℝ) ((min u N : ℝ≥0) : ℝ),
              ⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Icc fun r _ ↦ ?_
        change ⟪h, ξ.1 - projCLM (X r.toNNReal ω).1 ξ.1⟫_ℝ =
          -⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ
        rw [inner_sub_right, hξh, zero_sub, real_inner_comm _ h]
      rw [hint_eq] at h1
      rw [real_inner_comm _ h] at h1
      linarith
    have hint_t : IntegrableOn (fun r : ℝ ↦ ⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ)
        (Set.Icc (0 : ℝ) ((min t N : ℝ≥0) : ℝ)) := by
      have hint : IntegrableOn
          (fun r : ℝ ↦ -((innerSL ℝ h) (ξ.1 - projCLM (X r.toNNReal ω).1 ξ.1)))
          (Set.Icc (0 : ℝ) ((min t N : ℝ≥0) : ℝ)) :=
        ((innerSL ℝ h).integrable_comp
          (integrableOn_sub_projCLM (hXc ω) ξ.1 0 ((min t N : ℝ≥0) : ℝ))).neg
      refine hint.congr_fun (fun r _ ↦ ?_) measurableSet_Icc
      change -(⟪h, ξ.1 - projCLM (X r.toNNReal ω).1 ξ.1⟫_ℝ) = _
      rw [inner_sub_right, hξh, zero_sub, neg_neg, real_inner_comm _ h]
    have hmono_int :
        (∫ r in Set.Icc (0 : ℝ) ((min s N : ℝ≥0) : ℝ),
            ⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ) ≤
          ∫ r in Set.Icc (0 : ℝ) ((min t N : ℝ≥0) : ℝ),
            ⟪projCLM (X r.toNNReal ω).1 ξ.1, h⟫_ℝ :=
      setIntegral_mono_set hint_t
        (Eventually.of_forall fun r ↦ inner_testStep_nonneg_of_inL2Monotone
          (projCLM_mem_inL2Monotone (X r.toNNReal ω).2 ξ.2) hr1 hr12 hr2)
        (Eventually.of_forall (Set.Icc_subset_Icc_right
          (NNReal.coe_le_coe.mpr (min_le_min_right N hst))))
    dsimp only [U]
    rw [hV_eq t, hV_eq s]
    linarith
  have hcond_le : P[V t | ℱ s] ≤ᵐ[P] P[U | ℱ s] :=
    condExp_mono (m := ℱ s) (hV_int t) hU_int hle
  have hcond_U : P[U | ℱ s] =ᵐ[P] V s := by
    have h1 : P[U | ℱ s] =ᵐ[P] P[V s | ℱ s] + P[fun ω ↦ M_min t ω - M_min s ω | ℱ s] :=
      condExp_add (hV_int s) ((hM_mart.integrable t).sub (hM_mart.integrable s)) (ℱ s)
    have h2 : P[V s | ℱ s] = V s :=
      condExp_of_stronglyMeasurable (ℱ.le s) (hV_adp s) (hV_int s)
    have h3 : P[fun ω ↦ M_min t ω - M_min s ω | ℱ s] =ᵐ[P]
        P[M_min t | ℱ s] - P[M_min s | ℱ s] :=
      condExp_sub (hM_mart.integrable t) (hM_mart.integrable s) (ℱ s)
    have h4 : P[M_min t | ℱ s] =ᵐ[P] M_min s := hM_mart.condExp_ae_eq hst
    have h5 : P[M_min s | ℱ s] = M_min s :=
      condExp_of_stronglyMeasurable (ℱ.le s) (hM_mart.stronglyAdapted s) (hM_mart.integrable s)
    filter_upwards [h1, h3, h4] with ω hω1 hω3 hω4
    have hω2 := congrFun h2 ω
    have hω5 := congrFun h5 ω
    dsimp only [Pi.add_apply, Pi.sub_apply] at hω1 hω3
    linarith
  exact hcond_le.trans hcond_U.le

private lemma fin_interval_partition {n : ℕ} (_ : 0 < n) {q : Fin (n + 1) → ℝ}
    (hq_0 : q 0 = 0) (hq_n : q ⟨n, Nat.lt_succ_self n⟩ = 1) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ k : Fin n, q k.castSucc ≤ u ∧ u < q k.succ := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ u < q i
  have hS_ne : S.Nonempty := ⟨⟨n, Nat.lt_succ_self n⟩, by simp [S, hq_n, hu.2]⟩
  let i₀ : Fin (n + 1) := S.min' hS_ne
  have hi₀_mem : i₀ ∈ S := S.min'_mem hS_ne
  have hi₀_gt : u < q i₀ := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pos : 0 < i₀.1 := by
    by_contra h0
    have hval : i₀.1 = 0 := Nat.eq_zero_of_not_pos h0
    have hzero : i₀ = 0 := Fin.ext hval
    rw [hzero, hq_0] at hi₀_gt
    linarith [hu.1]
  let k : Fin n := ⟨i₀.1 - 1, by omega⟩
  have hk_succ : k.succ = i₀ := Fin.ext (by simp [k]; omega)
  have hk_cast_lt : k.castSucc < i₀ := Fin.lt_def.mpr (by dsimp [k]; omega)
  have hle : q k.castSucc ≤ u := by
    by_contra hlt
    push Not at hlt
    have hk_mem : k.castSucc ∈ S := by simp [S, hlt]
    exact absurd (S.min'_le k.castSucc hk_mem) (not_le.mpr hk_cast_lt)
  exact ⟨k, hle, hk_succ ▸ hi₀_gt⟩

/-- **Theorem 1.1 (`thm_main_theorem`), part `(ii)` (`t > 0`)**: if `♯ξ < ∞`, then along every
CFWD weak solution `X`, almost surely `♯X_t < ∞` simultaneously for all `t > 0`. -/
theorem thm_main_theorem_part2 {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hξ : distinctValuesCount ξ.1 ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → distinctValuesCount (X t ω).1 ≠ ⊤ := by
  classical
  obtain ⟨hβ, hXc, _, _, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨I, hI_int, _, hae_eq1⟩ := hX.exists_stochasticIntegral_ae_forall
  cases hξ_eq : distinctValuesCount ξ.1 with
  | top => exact absurd hξ_eq hξ
  | coe n =>
    obtain ⟨hn_pos, x, q, _, hq_mono, hq_0, hq_n, hq_const, _⟩ :=
      exists_jump_partition_of_distinctValuesCount_eq ξ.2 hξ_eq
    let GoodRat := {p : Fin n × ℚ × ℚ //
      q p.1.castSucc ≤ (p.2.1 : ℝ) ∧ p.2.1 < p.2.2 ∧ (p.2.2 : ℝ) ≤ q p.1.succ}
    have : Countable GoodRat := Subtype.countable
    have hV_absorb (p : GoodRat) (N : ℕ) :
        ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t →
          ⟪(X (min s (N : ℝ≥0)) ω).1, testStep p.1.2.1 p.1.2.2⟫_ℝ = 0 →
          ⟪(X (min t (N : ℝ≥0)) ω).1, testStep p.1.2.1 p.1.2.2⟫_ℝ = 0 := by
      let r₁ : ℝ := p.1.2.1
      let r₂ : ℝ := p.1.2.2
      have hr1 : 0 ≤ r₁ := by
        calc (0 : ℝ) = q 0 := hq_0.symm
          _ ≤ q p.1.1.castSucc := hq_mono.monotone (Fin.zero_le _)
          _ ≤ r₁ := p.2.1
      have hr12 : r₁ ≤ r₂ := (Rat.cast_lt.mpr p.2.2.1).le
      have hr2 : r₂ ≤ 1 := by
        calc r₂ ≤ q p.1.1.succ := p.2.2.2
          _ ≤ q ⟨n, Nat.lt_succ_self n⟩ := hq_mono.monotone (Fin.le_last _)
          _ = 1 := hq_n
      have hproj0 : projCLM ξ.1 (testStep r₁ r₂) = 0 := by
        refine projCLM_testStep_eq_zero_of_constOn hr1 hr12 hr2 ⟨x p.1.1, fun u hu ↦ ?_⟩
        refine hq_const p.1.1 u ⟨⟨p.2.1.trans hu.1.le, hu.2.trans_le p.2.2.2⟩, ?_⟩
        exact ⟨hr1.trans_lt hu.1, hu.2.trans_le hr2⟩
      have hξ0 : ⟪ξ.1, testStep r₁ r₂⟫_ℝ = 0 := by
        rw [← projCLM_self ξ.2, inner_projCLM_left, hproj0, inner_zero_right]
      have hsup := supermartingale_inner_testStep_min hX hI_int hae_eq1 (N : ℝ≥0) hr1 hr12 hr2 hξ0
      have hV0 (ω : Ω) (t : ℝ≥0) : 0 ≤ ⟪(X (min t (N : ℝ≥0)) ω).1, testStep r₁ r₂⟫_ℝ :=
        inner_testStep_nonneg_of_inL2Monotone (X (min t (N : ℝ≥0)) ω).2 hr1 hr12 hr2
      have hVc (ω : Ω) :
          Continuous (fun t : ℝ≥0 ↦ ⟪(X (min t (N : ℝ≥0)) ω).1, testStep r₁ r₂⟫_ℝ) :=
        ((continuous_subtype_val.comp (hXc ω)).comp (continuous_id.min continuous_const)).inner
          continuous_const
      exact supermartingale_ae_forall_eq_zero_of_le_of_nonneg_of_continuous hsup hV0 hVc
    have hall :
        ∀ᵐ ω ∂P, ∀ (p : GoodRat) (N : ℕ) (s t : ℝ≥0), s ≤ t →
          ⟪(X (min s (N : ℝ≥0)) ω).1, testStep p.1.2.1 p.1.2.2⟫_ℝ = 0 →
          ⟪(X (min t (N : ℝ≥0)) ω).1, testStep p.1.2.1 p.1.2.2⟫_ℝ = 0 :=
      ae_all_iff.mpr fun p ↦ ae_all_iff.mpr fun N ↦ hV_absorb p N
    filter_upwards [equ_finiteness_of_sharp_x hX, hall] with ω hω_fin hω_abs t ht
    obtain ⟨N, htN⟩ := exists_nat_ge (t : ℝ)
    have htN' : t ≤ (N : ℝ≥0) := htN
    have hex_s : ∃ s₀ : ℝ, s₀ ∈ Set.Ioo (0 : ℝ) (t : ℝ) ∧
        distinctValuesCount (X s₀.toNNReal ω).1 ≠ ⊤ := by
      by_contra hnone
      push Not at hnone
      have hsub : Set.Ioo (0 : ℝ) (t : ℝ) ⊆
          {s : ℝ | ¬ distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤} := fun s hs ↦ by
        simpa using hnone s hs
      have hzero : (volume.restrict (Set.Ici (0 : ℝ)))
          {s : ℝ | ¬ distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤} = 0 := ae_iff.mp hω_fin
      have hvol_res : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo (0 : ℝ) (t : ℝ)) = 0 :=
        measure_mono_null hsub hzero
      have hvol_eq : (volume.restrict (Set.Ici (0 : ℝ))) (Set.Ioo (0 : ℝ) (t : ℝ)) =
          ENNReal.ofReal (t : ℝ) := by
        rw [Measure.restrict_apply measurableSet_Ioo,
          Set.inter_eq_left.mpr (show Set.Ioo (0 : ℝ) (t : ℝ) ⊆ Set.Ici (0 : ℝ) from
            fun _ hx ↦ hx.1.le),
          Real.volume_Ioo, sub_zero]
      rw [hvol_eq] at hvol_res
      have hpos : 0 < ENNReal.ofReal (t : ℝ) := ENNReal.ofReal_pos.mpr ht
      exact hpos.ne' hvol_res
    obtain ⟨s₀, hs₀, hs₀_fin⟩ := hex_s
    let s : ℝ≥0 := s₀.toNNReal
    have hst : s ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs₀.2.le
    have hsN : s ≤ (N : ℝ≥0) := hst.trans htN'
    cases hd : distinctValuesCount (X s ω).1 with
    | top => exact absurd hd hs₀_fin
    | coe m =>
      obtain ⟨hm_pos, x', q', _, hq'_mono, hq'_0, hq'_m, hq'_const, _⟩ :=
        exists_jump_partition_of_distinctValuesCount_eq (X s ω).2 hd
      let J : Fin n × Fin m → Set ℝ := fun p ↦
        Set.Ico (max (q p.1.castSucc) (q' p.2.castSucc)) (min (q p.1.succ) (q' p.2.succ)) ∩
          Set.Ioo 0 1
      have hJ_fin (p : Fin n × Fin m) : (rightContVersion (X t ω).1 '' J p).Finite := by
        let k := p.1
        let j := p.2
        let a := max (q k.castSucc) (q' j.castSucc)
        let b := min (q k.succ) (q' j.succ)
        by_cases hab : a < b
        · have ha0 : 0 ≤ a := le_max_of_le_left
            ((hq_0.symm).trans_le (hq_mono.monotone (Fin.zero_le _)))
          have hb1 : b ≤ 1 := min_le_of_left_le
            ((hq_mono.monotone (Fin.le_last _)).trans_eq hq_n)
          have hrat_zero (r₁ r₂ : ℚ) (har1 : a ≤ r₁) (hr12 : r₁ < r₂) (hr2b : (r₂ : ℝ) ≤ b) :
              ⟪(X t ω).1, testStep r₁ r₂⟫_ℝ = 0 := by
            have hr1_nn : 0 ≤ (r₁ : ℝ) := ha0.trans har1
            have hr12_r : (r₁ : ℝ) ≤ r₂ := (Rat.cast_lt.mpr hr12).le
            have hr2_1 : (r₂ : ℝ) ≤ 1 := hr2b.trans hb1
            have hproj_s : projCLM (X s ω).1 (testStep r₁ r₂) = 0 := by
              refine projCLM_testStep_eq_zero_of_constOn hr1_nn hr12_r hr2_1
                ⟨x' j, fun u hu ↦ ?_⟩
              have hqa : q' j.castSucc ≤ a := le_max_right _ _
              have hqb : b ≤ q' j.succ := min_le_right _ _
              exact hq'_const j u ⟨⟨(hqa.trans har1).trans hu.1.le,
                hu.2.trans_le (hr2b.trans hqb)⟩, ⟨hr1_nn.trans_lt hu.1, hu.2.trans_le hr2_1⟩⟩
            have hs_zero : ⟪(X s ω).1, testStep r₁ r₂⟫_ℝ = 0 := by
              rw [← projCLM_self (X s ω).2, inner_projCLM_left, hproj_s, inner_zero_right]
            let gRat : GoodRat :=
              ⟨(k, r₁, r₂), (le_max_left _ _).trans har1, hr12, hr2b.trans (min_le_left _ _)⟩
            have hstep := hω_abs gRat N s t hst
              (by simpa [gRat, min_eq_left hsN] using hs_zero)
            simpa [gRat, min_eq_left htN'] using hstep
          rcases lt_or_eq_of_le ha0 with ha_pos | ha_eq0
          · have hconst := constOn_Ico_of_forall_rat_inner_testStep_eq_zero (X t ω).2
              ha_pos hab hb1 hrat_zero
            refine (Set.finite_singleton (rightContVersion (X t ω).1 a)).subset ?_
            rintro _ ⟨u, ⟨huI, _⟩, rfl⟩
            exact hconst u huI
          · obtain ⟨c, hc⟩ := constOn_Ioo_of_forall_rat_inner_testStep_eq_zero (X t ω).2
              ha0 hab hb1 hrat_zero
            refine (Set.finite_singleton c).subset ?_
            rintro _ ⟨u, ⟨huI, hu01⟩, rfl⟩
            exact hc u ⟨(ha_eq0.symm ▸ hu01.1), huI.2⟩
        · have hemp : J p = ∅ := by
            ext u
            simp only [J, Set.mem_inter_iff, Set.mem_Ico, Set.mem_empty_iff_false, iff_false,
              not_and]
            intro hu _
            exact hab (hu.1.trans_lt hu.2)
          simp [hemp]
      have hcov : Set.Ioo (0 : ℝ) 1 ⊆ ⋃ p : Fin n × Fin m, J p := by
        intro u hu
        obtain ⟨k, hk1, hk2⟩ := fin_interval_partition hn_pos hq_0 hq_n hu
        obtain ⟨j, hj1, hj2⟩ := fin_interval_partition hm_pos hq'_0 hq'_m hu
        exact Set.mem_iUnion.mpr ⟨(k, j), ⟨max_le hk1 hj1, lt_min hk2 hj2⟩, hu⟩
      have hfin : (rightContVersion (X t ω).1 '' Set.Ioo 0 1).Finite :=
        (Set.finite_iUnion hJ_fin).subset fun y ⟨u, hu, hy⟩ ↦ by
          obtain ⟨p, hup⟩ := Set.mem_iUnion.mp (hcov hu)
          exact Set.mem_iUnion.mpr ⟨p, u, hup, hy⟩
      exact (distinctValuesCount_ne_top_iff_finite (X t ω).1).mpr hfin

/-- **Finite-initial-value extension of Theorem 1.1 `(ii)`**: if `♯ξ < ∞` and `♯g < ∞`, then
almost surely `♯X_t < ∞` simultaneously for all `t ∈ [0, ∞)` (including `t = 0`). -/
theorem thm_main_theorem_part2_of_finite_init {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hξ : distinctValuesCount ξ.1 ≠ ⊤)
    (hg : distinctValuesCount g.1 ≠ ⊤) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤ := by
  obtain ⟨I, hI_int, _, hae_eq1⟩ := hX.exists_stochasticIntegral_ae_forall
  obtain ⟨Φ₀, hΦ₀, _⟩ := hI_int 0
  filter_upwards [hae_eq1, thm_main_theorem_part2 hX hξ] with ω hω0 hω_pos t
  rcases eq_zero_or_pos t with rfl | ht
  · have hX0 : (X 0 ω).1 = g.1 := by
      have h := hω0 0
      have hint0 :
          (∫ s in Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
              (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)) = 0 := by
        rw [integral_Icc_eq_integral_Ioc]
        simp
      rw [hΦ₀.eval_zero ω, hint0, add_zero, add_zero] at h
      exact h
    rwa [hX0]
  · exact hω_pos t ht

/-- When `♯ξ < ∞`, almost surely `{t : ℝ≥0 | ♯X_t = ∞}` is not dense in `[0, ∞)`. -/
theorem not_dense_infinite_particles_of_finite_potential {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hξ : distinctValuesCount ξ.1 ≠ ⊤) :
    ∀ᵐ ω ∂P, ¬ Dense {t : ℝ≥0 | distinctValuesCount (X t ω).1 = ⊤} := by
  filter_upwards [thm_main_theorem_part2 hX hξ] with _ hω hdense
  obtain ⟨t, ht⟩ :=
    hdense.exists_mem_open (isOpen_Ioi (a := (0 : ℝ≥0))) ⟨(1 : ℝ≥0), zero_lt_one⟩
  exact absurd ht.1 (hω t ht.2)

/-- **Abstract characterization (`Konarovskyi.tex:67`) / Theorem 1.1**: for any CFWD weak
solution `X`, almost surely `{t : ℝ≥0 | ♯X_t = ∞}` is dense in `[0, ∞)` if and only if
`♯ξ = ∞`. -/
theorem thm_main_theorem_iff_dense {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) :
    distinctValuesCount ξ.1 = ⊤ ↔
      ∀ᵐ ω ∂P, Dense {t : ℝ≥0 | distinctValuesCount (X t ω).1 = ⊤} := by
  constructor
  · exact thm_main_theorem_part1 hX
  · intro hdense
    by_contra hξ
    obtain ⟨hβ, _, _, _, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
    have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
    have hboth : ∀ᵐ _ ∂P, False := by
      filter_upwards [hdense, not_dense_infinite_particles_of_finite_potential hX hξ] with
        _ h1 h2
      exact h2 h1
    simp [ae_iff] at hboth

/-! ### Time-zero counterexample when `♯g = ∞` -/

/-- **Counterexample to Konarovskyi's unmodified Theorem 1.1 `(ii)` at `t = 0`**: for any CFWD
weak solution `X` starting from `g` with `♯g = ∞`, `(X 0 ω).1 = g.1` almost surely, so
`P {ω | ∀ t : ℝ≥0, ♯(X t ω) < ∞} = 0` (and `¬ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ♯(X t ω) < ∞`). -/
theorem finiteness_prob_zero_at_zero_of_infinite_init {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hg : distinctValuesCount g.1 = ⊤) :
    P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤} = 0 ∧
      ¬ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤ := by
  obtain ⟨hβ, _, _, _, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨I, hI_int, _, hae_eq1⟩ := hX.exists_stochasticIntegral_ae_forall
  obtain ⟨Φ₀, hΦ₀, _⟩ := hI_int 0
  have hae_inf : ∀ᵐ ω ∂P, distinctValuesCount (X 0 ω).1 = ⊤ := by
    filter_upwards [hae_eq1] with ω hω
    have h := hω 0
    have hint0 :
        (∫ s in Set.Icc (0 : ℝ) ((0 : ℝ≥0) : ℝ),
            (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)) = 0 := by
      rw [integral_Icc_eq_integral_Ioc]
      simp
    rw [hΦ₀.eval_zero ω, hint0, add_zero, add_zero] at h
    rwa [h]
  have hzero : P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤} = 0 := by
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_inf)
    exact (hω 0)
  refine ⟨hzero, fun hae ↦ ?_⟩
  have hcomp0 : P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤}ᶜ = 0 := ae_iff.mp hae
  have h1 : P Set.univ = 0 := le_antisymm (calc
      P Set.univ = P ({ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤} ∪
            {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤}ᶜ) := by rw [Set.union_compl_self]
        _ ≤ P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤} +
            P {ω | ∀ t : ℝ≥0, distinctValuesCount (X t ω).1 ≠ ⊤}ᶜ := measure_union_le _ _
        _ = 0 := by rw [hzero, hcomp0, add_zero]) bot_le
  rw [measure_univ] at h1
  exact one_ne_zero h1

/-- Explicit bounded monotone initial datum `g(u) = u` on `(0, 1)` with `♯g = ∞` paired with the
zero interaction potential `ξ = 0` (`♯ξ = 1 < ∞`), satisfying the standing assumptions of
Theorem 1.1 `(ii)` and `∫_0^1 |g|^{2+ε} < ∞`. -/
theorem exists_infinite_init_and_finite_potential :
    ∃ g ξ : L2Monotone,
      distinctValuesCount g.1 = ⊤ ∧ distinctValuesCount ξ.1 ≠ ⊤ ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, |rightContVersion g.1 u| ≤ 1) ∧
        (∀ u ∈ Set.Ioo (0 : ℝ) 1, rightContVersion ξ.1 u = 0) := by
  let f₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator id
  have hf₀_sm : AEStronglyMeasurable f₀ unitIntervalMeasure :=
    (measurable_id.indicator measurableSet_Ioo).aestronglyMeasurable
  have hf₀_mem : MemLp f₀ 2 unitIntervalMeasure := by
    refine MemLp.of_bound hf₀_sm 1 (Eventually.of_forall fun u ↦ ?_)
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · simp only [f₀, Real.norm_eq_abs, Set.indicator_of_mem hu, id_eq, abs_of_pos hu.1]
      exact hu.2.le
    · simp [f₀, hu]
  let g₀ : L2Unit := hf₀_mem.toLp f₀
  have hg₀_mono : MonotoneOn f₀ (Set.Ioo 0 1) := fun u hu v hv huv ↦ by
    simp [f₀, hu, hv, huv]
  have hg₀_cont : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f₀ (Set.Ici u) u := fun u hu ↦ by
    refine (continuous_id.continuousWithinAt (s := Set.Ici u) (x := u)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioo_mem_nhds hu.1 hu.2)) fun x hx ↦
        Set.indicator_of_mem hx id)
      (Set.indicator_of_mem hu id)
  have hg₀_out : ∀ u ∉ Set.Ioo (0 : ℝ) 1, f₀ u = 0 := fun u hu ↦ Set.indicator_of_notMem hu id
  have hg₀_ae : (g₀ : ℝ → ℝ) =ᵐ[unitIntervalMeasure] f₀ := hf₀_mem.coeFn_toLp
  have hg₀_in : InL2Monotone g₀ := ⟨f₀, hg₀_mono, hg₀_ae⟩
  have hrc_g₀ : rightContVersion g₀ = f₀ :=
    rightContVersion_eq_of_monotoneOn hg₀_mono hg₀_cont hg₀_out hg₀_ae
  have himg_g₀ : rightContVersion g₀ '' Set.Ioo 0 1 = Set.Ioo (0 : ℝ) 1 := by
    rw [hrc_g₀]
    ext y
    simp only [Set.mem_image, Set.mem_Ioo, f₀]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simp [hx]
    · intro hy
      exact ⟨y, hy, by simp [hy]⟩
  have hsharp_g₀ : distinctValuesCount g₀ = ⊤ := by
    rw [distinctValuesCount_eq_top_iff_infinite, himg_g₀]
    exact Set.Ioo_infinite zero_lt_one
  let ξ₀ : L2Monotone := ⟨constL2 0, inL2Monotone_constL2 0⟩
  have hsharp_ξ₀ : distinctValuesCount ξ₀.1 ≠ ⊤ := by
    simp [ξ₀, distinctValuesCount_constL2]
  refine ⟨⟨g₀, hg₀_in⟩, ξ₀, hsharp_g₀, hsharp_ξ₀, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · rw [hrc_g₀]
    simp only [f₀, Set.indicator_of_mem hu, id_eq, abs_of_pos hu.1]
    exact hu.2.le
  · simp [ξ₀, rightContVersion_constL2, hu]

/-! ### Non-vacuity witness for `IsCFWDWeakSolution` under standard Lean axioms -/

private lemma constL2_smul (c : ℝ) : constL2 c = c • constL2 1 := by
  refine Lp.ext ?_
  filter_upwards [constL2_ae_eq c, Lp.coeFn_smul c (constL2 1), constL2_ae_eq 1] with u hc hs h1
  rw [hc, hs, Pi.smul_apply, smul_eq_mul, h1, mul_one]

private lemma constL2_zero_eq : constL2 0 = 0 := by
  rw [constL2_smul 0, zero_smul]

private lemma constL2_add (a b : ℝ) : constL2 (a + b) = constL2 a + constL2 b := by
  rw [constL2_smul (a + b), constL2_smul a, constL2_smul b, add_smul]

private lemma inner_constL2_one (f : L2Unit) :
    ⟪constL2 1, f⟫_ℝ = ∫ u, (f : ℝ → ℝ) u ∂unitIntervalMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [constL2_ae_eq 1] with u hu
  simp [hu]

private lemma norm_constL2_one : ‖constL2 1‖ = 1 := by
  have hsq : ‖constL2 1‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_constL2_one]
    have hint : ∫ u, (constL2 1 : ℝ → ℝ) u ∂unitIntervalMeasure =
        ∫ _ : ℝ, (1 : ℝ) ∂unitIntervalMeasure :=
      integral_congr_ae (constL2_ae_eq 1)
    rw [hint, integral_const, smul_eq_mul, mul_one]
    simp
  nlinarith [norm_nonneg (constL2 1)]

private lemma hilbertSchmidtNorm_sq_neg {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] (T : E →L[ℝ] F) :
    (-T).hilbertSchmidtNorm ^ 2 = T.hilbertSchmidtNorm ^ 2 := by
  have h1 := ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm (-T)
  have h2 := ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm T
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1 h2
  rw [← h1, ← h2, ContinuousLinearMap.hilbertSchmidtInner_neg_left,
    ContinuousLinearMap.hilbertSchmidtInner_neg_right, neg_neg]

/-- **Standing-hypothesis non-vacuity witness**: for every `c₀, c₁ : ℝ`, there exist a normal
cylindrical Brownian motion `(ℱ, P, β)`, an orthonormal basis `e` of `L₂`, and a constant-in-space
CFWD weak solution `X_t = constL2 (c₀ + (β_{none}(t) - β_{none}(0)))` solving Equation `(1)`
with `g = constL2 c₀` and `ξ = constL2 c₁`. -/
theorem exists_isCFWDWeakSolution_constL2 (c₀ c₁ : ℝ) :
    ∃ (Ω κ : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
      (β : κ → ℝ≥0 → Ω → ℝ) (e : HilbertBasis κ ℝ L2Unit) (X : ℝ≥0 → Ω → L2Monotone),
      IsCFWDWeakSolution ℱ P β e ⟨constL2 c₀, inL2Monotone_constL2 c₀⟩
        ⟨constL2 c₁, inL2Monotone_constL2 c₁⟩ X := by
  classical
  have : TopologicalSpace.SeparableSpace L2Unit := separableSpace_L2Unit
  let v₀ : L2Unit := constL2 1
  let S : Submodule ℝ L2Unit := (ℝ ∙ v₀)ᗮ
  have : IsClosed (S : Set L2Unit) := Submodule.isClosed_orthogonal _
  have : CompleteSpace S := IsClosed.completeSpace_coe
  let w : Set S := (exists_hilbertBasis ℝ S).choose
  let b : HilbertBasis w ℝ S := (exists_hilbertBasis ℝ S).choose_spec.choose
  let v : Option w → L2Unit := fun o ↦ Option.elim o v₀ fun i ↦ (b i : L2Unit)
  have hv_ortho : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro o₁ o₂
    cases o₁ with
    | none =>
      cases o₂ with
      | none =>
        simp [v, v₀, norm_constL2_one]
      | some j =>
        have hj : (b j : L2Unit) ∈ (ℝ ∙ v₀)ᗮ := (b j).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hj
        simp [v, hj]
    | some i =>
      cases o₂ with
      | none =>
        have hi : (b i : L2Unit) ∈ (ℝ ∙ v₀)ᗮ := (b i).2
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hi
        simp [v, hi]
      | some j =>
        have h1 := orthonormal_iff_ite.mp b.orthonormal i j
        simpa [v] using h1
  have hv_bot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    have hx_v0 : ⟪v₀, x⟫_ℝ = 0 := by
      have hv0_mem : v₀ ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨none, rfl⟩
      exact real_inner_comm x v₀ ▸ hx v₀ hv0_mem
    have hxS : x ∈ S := (Submodule.mem_orthogonal_singleton_iff_inner_right).mpr hx_v0
    let xS : S := ⟨x, hxS⟩
    have hx_b (i : w) : ⟪b i, xS⟫_ℝ = 0 := by
      have hi_mem : (b i : L2Unit) ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨some i, rfl⟩
      exact hx (b i : L2Unit) hi_mem
    have hxS0 : xS = 0 := b.repr.injective (by
      ext i
      rw [HilbertBasis.repr_apply_apply, hx_b i]
      simp)
    exact congrArg Subtype.val hxS0
  let e : HilbertBasis (Option w) ℝ L2Unit := HilbertBasis.mkOfOrthogonalEqBot hv_ortho hv_bot
  have he_none : e none = v₀ := by
    have hcoe : ⇑e = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot
    exact congrFun hcoe none
  have he_some (i : w) : e (some i) = (b i : L2Unit) := by
    have hcoe : ⇑e = v := HilbertBasis.coe_mkOfOrthogonalEqBot hv_ortho hv_bot
    exact congrFun hcoe (some i)
  obtain ⟨Ω, mΩ, _, P, ℱ, β, hβ⟩ := ProbabilityTheory.exists_isNormalCylindricalBrownian (Option w)
  let _ : MeasurableSpace Ω := mΩ
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let X : ℝ≥0 → Ω → L2Monotone := fun t ω ↦
    ⟨constL2 (c₀ + (β none t ω - β none 0 ω)), inL2Monotone_constL2 _⟩
  let I : ℝ≥0 → Ω → L2Unit := fun t ω ↦ (β none t ω - β none 0 ω) • v₀
  let Φ₀ : L2Unit →L[ℝ] L2Unit := projCLM (constL2 0)
  have hΦ₀_apply (f : L2Unit) : Φ₀ f = ⟪e none, f⟫_ℝ • e none := by
    dsimp only [Φ₀]
    rw [projCLM_constL2_left, he_none, inner_constL2_one, constL2_smul]
  have hΦ₀_none : Φ₀ (e none) = e none := by
    rw [he_none]
    exact projCLM_constL2 (constL2 0) 1
  have hΦ₀_some (i : w) : Φ₀ (e (some i)) = 0 := by
    rw [hΦ₀_apply, orthonormal_iff_ite.mp e.orthonormal none (some i)]
    simp
  have hΦ₀_eq_proj (c : ℝ) : projCLM (constL2 c) = Φ₀ :=
    ContinuousLinearMap.ext fun f ↦ (projCLM_constL2_left c f).trans
      (projCLM_constL2_left 0 f).symm
  have hv0_norm : ‖v₀‖ = 1 := norm_constL2_one
  have hΦ₀_hs : Φ₀.IsHilbertSchmidt := by
    have hfin : Φ₀ = ∑ k ∈ ({none} : Finset (Option w)),
        (innerSL ℝ (e k)).smulRight (Φ₀ (e k)) := by
      apply ContinuousLinearMap.ext
      intro f
      simp [hΦ₀_apply, he_none, hv0_norm]
    rw [hfin]
    exact ProbabilityTheory.finiteRank_isHilbertSchmidt e {none} (fun k ↦ Φ₀ (e k))
  have hXc (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ X t ω) := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun t : ℝ≥0 ↦ constL2 (c₀ + (β none t ω - β none 0 ω))) =
        fun t : ℝ≥0 ↦ (c₀ + (β none t ω - β none 0 ω)) • v₀ :=
      funext fun t ↦ constL2_smul _
    rw [heq]
    exact (continuous_const.add ((hβ.continuous_path none ω).sub continuous_const)).smul
      continuous_const
  have hX_sm (t : ℝ≥0) : StronglyMeasurable[ℱ t] (fun ω ↦ (X t ω).1) := by
    have heq : (fun ω ↦ (X t ω).1) = fun ω ↦ constL2 c₀ + (β none t ω - β none 0 ω) • v₀ :=
      funext fun ω ↦ (constL2_add _ _).trans (congrArg (constL2 c₀ + ·) (constL2_smul _))
    rw [heq]
    have hb_sm : StronglyMeasurable[ℱ t] (fun ω ↦ β none t ω - β none 0 ω) :=
      (hβ.isCylindricalPreBrownian.stronglyAdapted none t).sub
        ((hβ.isCylindricalPreBrownian.stronglyAdapted none 0).mono (ℱ.mono bot_le))
    exact stronglyMeasurable_const.add (hb_sm.smul stronglyMeasurable_const)
  have hX_lp (t : ℝ≥0) : MemLp (fun ω ↦ (X t ω).1) 2 P := by
    have heq : (fun ω ↦ (X t ω).1) = fun ω ↦ constL2 c₀ + (β none t ω - β none 0 ω) • v₀ :=
      funext fun ω ↦ (constL2_add _ _).trans (congrArg (constL2 c₀ + ·) (constL2_smul _))
    rw [heq]
    refine (memLp_const (constL2 c₀)).add ?_
    exact hβ.isCylindricalPreBrownian.memLp_smul_sub none bot_le
      stronglyMeasurable_const (memLp_const v₀)
  have hI_int (T : ℝ≥0) : ∃ Φ : ℝ≥0 → Ω → (L2Unit →L[ℝ] L2Unit),
      ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Φ I ∧
      (∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
        Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1) := by
    refine ⟨fun _ _ ↦ Φ₀, ?_, Eventually.of_forall fun ω ↦ Eventually.of_forall fun s ↦ ?_⟩
    · let F₀ : Finset (Option w) := {none}
      let τ₀ : ℕ → ℝ≥0 := fun i ↦ if i = 0 then 0 else T
      let Ψ₀ : ℕ → Ω → (L2Unit →L[ℝ] L2Unit) := fun _ _ ↦ Φ₀
      have hτ₀ : MonotoneOn τ₀ (Set.Iic 1) := by
        intro a _ b _ hab
        dsimp only [τ₀]
        split_ifs with ha hb hb <;> simp_all
      have hΨ₀m : ∀ i < 1, ∀ k ∈ F₀, StronglyMeasurable[ℱ (τ₀ i)] (fun ω ↦ Ψ₀ i ω (e k)) :=
        fun _ _ _ _ ↦ by dsimp only [Ψ₀]; exact stronglyMeasurable_const
      have hΨ₀₂ : ∀ i < 1, ∀ k ∈ F₀, MemLp (fun ω ↦ Ψ₀ i ω (e k)) 2 P :=
        fun _ _ _ _ ↦ by dsimp only [Ψ₀]; exact memLp_const _
      have helem_eq (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
          ProbabilityTheory.cylindricalElemIntegral e β (fun i ↦ min (τ₀ i) t) Ψ₀ F₀ 1 ω =
            I t ω := by
        have hΦv : Φ₀ v₀ = v₀ := by rw [← he_none, hΦ₀_none]
        simp [ProbabilityTheory.cylindricalElemIntegral_apply, F₀, τ₀, Ψ₀,
          min_eq_right ht, he_none, hΦv, I]
      have hstep_eq (s : ℝ) (ω : Ω) :
          s ∈ Set.Ioc (0 : ℝ) T → ProbabilityTheory.hsStepApprox e F₀ τ₀ Ψ₀ 1 s ω = Φ₀ := by
        intro hs
        simp only [ProbabilityTheory.hsStepApprox_def, Finset.range_one, Finset.sum_singleton,
          τ₀, ↓reduceIte, Nat.add_eq_left, one_ne_zero, NNReal.coe_zero]
        rw [Set.indicator_of_mem hs]
        ext f
        simp [F₀, Ψ₀, hΦ₀_apply, he_none, hv0_norm]
      have hstep_ae (t : ℝ≥0) (ht : t ≤ T) (ω : Ω) :
          ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)),
            ProbabilityTheory.hsStepApprox e F₀ τ₀ Ψ₀ 1 s ω = Φ₀ := by
        have hsub_ae : ∀ᵐ s ∂(volume.restrict (Set.Icc (0 : ℝ) t)), s ∈ Set.Ioc (0 : ℝ) T := by
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := (0 : ℝ)))]
            with s hs0 hs_icc
          exact ⟨lt_of_le_of_ne hs_icc.1 (Ne.symm (by simpa using hs0)),
            hs_icc.2.trans (NNReal.coe_le_coe.mpr ht)⟩
        exact hsub_ae.mono fun s hs ↦ hstep_eq s ω hs
      let M_T : ℝ≥0 → Ω → L2Unit := fun t ω ↦
        ProbabilityTheory.cylindricalElemIntegral e β (fun i ↦ min (τ₀ i) (min t T)) Ψ₀ F₀ 1 ω
      obtain ⟨hMT_mart, hMT_cont⟩ :=
        hβ.martingale_cylindricalElemIntegral_min e T hτ₀ hΨ₀m hΨ₀₂
      have hMT_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) : M_T t ω = I t ω := by
        dsimp only [M_T]; rw [min_eq_left ht]; exact helem_eq t ht ω
      have hMT_mem : MemLp (M_T T) 2 P :=
        (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min e (min T T)
          hτ₀ hΨ₀m hΨ₀₂).1
      have hMT_sup :=
        ProbabilityTheory.memLp_and_integral_sq_sSup_norm_Iic_le_of_martingale T hMT_mart
          (fun ω ↦ (hMT_cont ω).continuousOn) hMT_mem
      have hI_sup : ProbabilityTheory.HasContinuousSupMoment ℱ P T 2 I := by
        refine ⟨fun t ht ↦ ?_, fun ω ↦ ?_, ?_⟩
        · have : I t = M_T t := funext fun ω ↦ (hMT_eq ht ω).symm
          rw [this]; exact hMT_mart.stronglyAdapted t
        · exact (((hβ.continuous_path none ω).sub continuous_const).smul
            continuous_const).continuousOn
        · have heq : (fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖I t ω‖) '' Set.Iic T)) =
              fun ω ↦ sSup ((fun t : ℝ≥0 ↦ ‖M_T t ω‖) '' Set.Iic T) := by
            ext ω; congr 1; ext r
            simp only [Set.mem_image, Set.mem_Iic]
            constructor
            · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [hMT_eq ht ω]⟩
            · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, by rw [hMT_eq ht ω]⟩
          rw [heq]; exact hMT_sup.1
      rw [ProbabilityTheory.isCylindricalHSWienerIntegral_iff]
      refine ⟨ProbabilityTheory.isStronglyProgressiveOn_const ℱ T Φ₀,
        fun _ _ _ ↦ hΦ₀_hs,
        Eventually.of_forall fun _ ↦ integrableOn_const (hs := measure_Icc_lt_top.ne),
        integrable_const _, hI_sup, fun ω ↦ by simp [I], fun t ht ↦ ?_, fun t ht ↦ ?_,
        fun t ht n F τ Ψ hτ hΨm hΨ₂ hlim ↦ ?_⟩
      · have hmean := (hβ.isCylindricalPreBrownian.memLp_and_integral_cylindricalElemIntegral_min
          e (min t T) hτ₀ hΨ₀m hΨ₀₂).2
        have hmin : (fun i ↦ min (τ₀ i) (min t T)) = (fun i ↦ min (τ₀ i) t) := by
          ext i; rw [min_eq_left ht]
        rw [hmin] at hmean
        have hrew_mean : (fun ω ↦ ProbabilityTheory.cylindricalElemIntegral e β
            (fun i ↦ min (τ₀ i) t) Ψ₀ F₀ 1 ω) = fun ω ↦ I t ω :=
          funext (helem_eq t ht)
        rwa [hrew_mean] at hmean
      · let F₂ : Finset (Option w) := ∅
        let τ₂ : ℕ → ℝ≥0 := fun _ ↦ 0
        let Ψ₂ : ℕ → Ω → (L2Unit →L[ℝ] L2Unit) := fun _ _ ↦ 0
        have hτ₂ : MonotoneOn τ₂ (Set.Iic 0) := fun _ _ _ _ _ ↦ le_rfl
        have hΨ₂m : ∀ i < 0, ∀ k ∈ F₂, StronglyMeasurable[ℱ (τ₂ i)] (fun ω ↦ Ψ₂ i ω (e k)) :=
          fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)
        have hΨ₂₂ : ∀ i < 0, ∀ k ∈ F₂, MemLp (fun ω ↦ Ψ₂ i ω (e k)) 2 P :=
          fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)
        have hiso :=
          hβ.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral e t
            hτ₀ hτ₂ hΨ₀m hΨ₀₂ hΨ₂m hΨ₂₂
        simp only [ProbabilityTheory.cylindricalElemIntegral_zero, Pi.zero_apply, sub_zero]
          at hiso
        have hrew_iso : (fun ω ↦ ‖ProbabilityTheory.cylindricalElemIntegral e β
            (fun i ↦ min (τ₀ i) t) Ψ₀ F₀ 1 ω‖ ^ 2) = fun ω ↦ ‖I t ω‖ ^ 2 :=
          funext fun ω ↦ by rw [helem_eq t ht ω]
        rw [hrew_iso] at hiso
        rw [hiso]
        refine integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_ae
          measurableSet_Icc (((ae_restrict_iff' measurableSet_Icc).mp (hstep_ae t ht ω)).mono
            fun s hs hs_mem ↦ ?_))
        rw [hs hs_mem, ProbabilityTheory.hsStepApprox_def]
        simp
      · have hdiff (m : ℕ) :=
          hβ.isCylindricalPreBrownian.integral_norm_sub_sq_cylindricalElemIntegral e t (hτ m) hτ₀
            (hΨm m) (hΨ₂ m) hΨ₀m hΨ₀₂
        have hrew (m : ℕ) :
            (∫ ω, ‖ProbabilityTheory.cylindricalElemIntegral e β (fun i ↦ min (τ m i) t)
                (Ψ m) (F m) (n m) ω - I t ω‖ ^ 2 ∂P) =
              ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
                (Φ₀ - ProbabilityTheory.hsStepApprox e (F m) (τ m) (Ψ m)
                  (n m) s ω).hilbertSchmidtNorm ^ 2) ∂P := by
          have heq1 :
              (∫ ω, ‖ProbabilityTheory.cylindricalElemIntegral e β (fun i ↦ min (τ m i) t)
                  (Ψ m) (F m) (n m) ω - I t ω‖ ^ 2 ∂P) =
                ∫ ω, (∫ s in Set.Icc (0 : ℝ) t,
                  (ProbabilityTheory.hsStepApprox e (F m) (τ m) (Ψ m) (n m) s ω -
                    ProbabilityTheory.hsStepApprox e F₀ τ₀ Ψ₀ 1 s ω).hilbertSchmidtNorm ^ 2)
                  ∂P := by
            convert hdiff m using 3 with ω
            rw [helem_eq t ht ω]
          rw [heq1]
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ setIntegral_congr_ae
            measurableSet_Icc (((ae_restrict_iff' measurableSet_Icc).mp (hstep_ae t ht ω)).mono
              fun s hs hs_mem ↦ ?_))
          rw [hs hs_mem, ← neg_sub Φ₀, hilbertSchmidtNorm_sq_neg]
        simp_rw [hrew]
        exact hlim
    · exact (hΦ₀_eq_proj _).symm
  refine ⟨Ω, Option w, mΩ, ℱ, P, β, e, X, ?_⟩
  rw [isCFWDWeakSolution_iff]
  refine ⟨hβ, hXc, hX_sm, hX_lp, I, hI_int, fun t ↦ Eventually.of_forall fun ω ↦ ?_⟩
  have hdrift : ∀ s : ℝ, constL2 c₁ - projCLM (X s.toNNReal ω).1 (constL2 c₁) = 0 := fun s ↦ by
    change constL2 c₁ - projCLM (constL2 _) (constL2 c₁) = 0
    rw [projCLM_constL2, sub_self]
  have hint0 : (∫ s in Set.Icc (0 : ℝ) t,
      (constL2 c₁ - projCLM (X s.toNNReal ω).1 (constL2 c₁))) = 0 := by
    simp only [hdrift, integral_zero]
  change (X t ω).1 = constL2 c₀ + I t ω +
    ∫ s in Set.Icc (0 : ℝ) t, (constL2 c₁ - projCLM (X s.toNNReal ω).1 (constL2 c₁))
  rw [hint0, add_zero]
  change constL2 (c₀ + (β none t ω - β none 0 ω)) = constL2 c₀ + (β none t ω - β none 0 ω) • v₀
  rw [constL2_add, constL2_smul (β none t ω - β none 0 ω)]

end Papers.arxiv_2102_10943
