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

public import Papers.arxiv_2108_04112.LocalLargeComponent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Repaired Proposition 4.5 (Stage 2): Generation-by-Generation Seed Queue Growth

This module formalizes the graph-side generation-by-generation BFS exponential queue-growth stage
(repaired Proposition 4.5, ``) supporting Section 4.2
(``) of Ivan Kryven and Rik Versendaal, *Giant component in the
configuration model under geometric constraints* (`arXiv:2108.04112`), under standard Lean axioms:

1. `exist_growth_rate_params_three`: constructs `η' ∈ (1, 3/2]` and `θ_g > 0` matching the
   `-3` collision penalty in `phi_popQCurStep_ge`.
2. `growRound`, `growRounds`, and `localSeedExplore`: computable generation-round stub explorer
   together with deterministic `StubInv`, `StubCompInv`, `AgreesOn`, cardinality, and torus-ball
   locality (`V_seen` distance) bounds.
3. `growRounds_succ_from_queue_tail_bound`: balanced-fiber exponential tail bound for multiple
   BFS generation rounds starting from any queue length `q_seed ≤ totalQueue`.

## Main declarations

- `Papers.arxiv_2108_04112.exist_growth_rate_params_three`
- `Papers.arxiv_2108_04112.growRound`, `Papers.arxiv_2108_04112.growRounds`,
  `Papers.arxiv_2108_04112.localSeedExplore`
- `Papers.arxiv_2108_04112.growRounds_succ_from_queue_tail_bound`

## Source correspondence

`Compartments_Higher_dimensions_ArXiv_15_12_2021.tex`
(`arXiv:2108.04112`, Section 4.2 ``, L1126–1205):
- Repaired Proposition 4.5 (``): `exist_growth_rate_params_three`,
  `growRound`, `growRounds`, `localSeedExplore`, `growRounds_succ_from_queue_tail_bound`.
-/

public section

namespace Papers.arxiv_2108_04112

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Finset NNReal

/-! ### 1. Three-Penalty Exponential Growth Rate Parameters -/

section GrowthRateParams

private lemma nat_prob_sum_range_eq_one_gg {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hνB : ν (Set.Ioi B) = 0) : ∑ k ∈ Finset.range (B + 1), ν.real {k} = 1 := by
  rw [← measureReal_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
    (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _),
    show (⋃ k ∈ Finset.range (B + 1), ({k} : Set ℕ)) = (Set.Ioi B)ᶜ by ext k; simp,
    probReal_compl_eq_one_sub .of_discrete, Measure.real, hνB, ENNReal.toReal_zero, sub_zero]

private lemma nat_prob_integral_eq_sum_gg {ν : Measure ℕ} [IsProbabilityMeasure ν] {B : ℕ}
    (hνB : ν (Set.Ioi B) = 0) (g : ℕ → ℝ) :
    ∫ k : ℕ, g k ∂ν = ∑ k ∈ Finset.range (B + 1), ν.real {k} * g k := by
  rw [integral_countable (integrable_natCast_of_Ioi_eq_zero hνB g),
    tsum_eq_sum (s := Finset.range (B + 1)) fun k hk ↦ by
      simp [Measure.real, measure_mono_null (Set.singleton_subset_iff.mpr
        (Nat.not_lt.mp (Finset.mem_range.not.mp hk))) hνB]]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _

/-- **Growth-rate parameters for `-3` collision penalty**: given bounded `ν_sub` and `ε_coll`
with `0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll`, construct `η' ∈ (1, 3/2]`
and `θ_g > 0` satisfying `(1 - ε_coll) * E[exp(-θ_g (X - η'))] + ε_coll * exp(3 θ_g) ≤ 1`. -/
theorem exist_growth_rate_params_three (ν_sub : Measure ℕ) [IsProbabilityMeasure ν_sub]
    {B_max : ℕ} (hB : ν_sub (Set.Ioi B_max) = 0)
    {ε_coll : ℝ} (hε0 : 0 ≤ ε_coll) (_hε1 : ε_coll < 1)
    (hdrift : 0 < (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll) :
    ∃ η' : ℝ, 1 < η' ∧ η' ≤ 3 / 2 ∧ ∃ θ_g > 0,
      (1 - ε_coll) * ∫ k : ℕ, Real.exp (-θ_g * ((k : ℝ) - η')) ∂ν_sub +
        ε_coll * Real.exp (3 * θ_g) ≤ 1 := by
  let drift₃ : ℝ := (1 - ε_coll) * (offspringMean ν_sub - 1) - 3 * ε_coll
  let η' : ℝ := min (3 / 2 : ℝ) (1 + drift₃ / 2)
  have hη1 : 1 < η' := lt_min (by norm_num) (by dsimp [drift₃]; linarith)
  have hη32 : η' ≤ 3 / 2 := min_le_left _ _
  have hsum_one : ∑ k ∈ Finset.range (B_max + 1), ν_sub.real {k} = 1 :=
    nat_prob_sum_range_eq_one_gg hB
  let Φ : ℝ → ℝ := fun t ↦ (1 - ε_coll) * ∑ k ∈ Finset.range (B_max + 1),
    ν_sub.real {k} * Real.exp (-t * ((k : ℝ) - η')) + ε_coll * Real.exp (3 * t)
  have hΦ0 : Φ 0 = 1 := by simp [Φ, hsum_one]
  have hΦ_deriv :
      HasDerivAt Φ (-((1 - ε_coll) * (offspringMean ν_sub - η') - 3 * ε_coll)) 0 := by
    have hsum_d : HasDerivAt (fun t ↦ ∑ k ∈ Finset.range (B_max + 1),
        ν_sub.real {k} * Real.exp (-t * ((k : ℝ) - η'))) (-(offspringMean ν_sub - η')) 0 := by
      refine (HasDerivAt.fun_sum fun k _ ↦ by
        have hl : HasDerivAt (fun t : ℝ ↦ -t * ((k : ℝ) - η')) (-((k : ℝ) - η')) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).neg).mul_const ((k : ℝ) - η')
        simpa using (hl.exp).const_mul (ν_sub.real {k})).congr_deriv ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul]
      rw [← nat_prob_integral_eq_sum_gg hB (fun k ↦ (k : ℝ)), ← offspringMean_def]
      ring
    exact ((hsum_d.const_mul (1 - ε_coll)).add (by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 3).exp).const_mul ε_coll)).congr_deriv
      (by ring)
  have hgap : 0 < (1 - ε_coll) * (offspringMean ν_sub - η') - 3 * ε_coll := by
    have h1 : η' - 1 ≤ drift₃ / 2 := by linarith [min_le_right (3 / 2 : ℝ) (1 + drift₃ / 2)]
    have h2 : (1 - ε_coll) * (η' - 1) ≤ drift₃ / 2 := by nlinarith [hε0, _hε1]
    dsimp [drift₃] at h2 ⊢; linarith
  have hev := (hasDerivAt_iff_tendsto_slope.mp hΦ_deriv).eventually (gt_mem_nhds
    (by linarith : -((1 - ε_coll) * (offspringMean ν_sub - η') - 3 * ε_coll) < 0))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hball⟩ := hev
  let θ_g : ℝ := δ / 2
  have hθ_pos : 0 < θ_g := half_pos hδ_pos
  have hΦ_lt1 : Φ θ_g < 1 := by
    have hs := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hθ_pos]; dsimp [θ_g]; linarith)
      hθ_pos.ne'
    rw [slope_def_field, hΦ0, sub_zero, div_lt_iff₀ hθ_pos] at hs
    linarith [zero_mul θ_g]
  refine ⟨η', hη1, hη32, θ_g, hθ_pos, ?_⟩
  rw [nat_prob_integral_eq_sum_gg hB]
  exact hΦ_lt1.le

end GrowthRateParams

/-! ### 2. Computable Generation-Round Explorer and Deterministic Invariants -/

section GrowRoundMachine

/-- Advance one BFS generation round: if `K_seed ≤ st.Q_cur.length`, leave `st` unchanged;
otherwise pop `st.Q_cur` via `runGenSteps` until `K_seed ≤ Q_next.length` or `Q_cur = []`,
then promote `Q_next` to `Q_cur`. -/
def growRound {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : StubState deg :=
  if K_seed ≤ st.Q_cur.length then st
  else (runGenSteps st.Q_cur.length (fun s ↦ decide (K_seed ≤ s.Q_next.length)) σ st).promoteNext

theorem growRound_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    growRound K_seed σ st =
      if K_seed ≤ st.Q_cur.length then st
      else (runGenSteps st.Q_cur.length
        (fun s ↦ decide (K_seed ≤ s.Q_next.length)) σ st).promoteNext := by rfl

/-- Run `G_grow` generation rounds of `growRound K_seed σ`. -/
def growRounds {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed G_grow : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) : StubState deg :=
  (growRound K_seed σ)^[G_grow] st

theorem growRounds_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed G_grow : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    growRounds K_seed G_grow σ st = (growRound K_seed σ)^[G_grow] st := by rfl

@[simp]
theorem growRounds_zero {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    growRounds K_seed 0 σ st = st := by rfl

theorem growRounds_succ {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ} (K_seed G_grow : ℕ)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st : StubState deg) :
    growRounds K_seed (G_grow + 1) σ st =
      growRounds K_seed G_grow σ (growRound K_seed σ st) := by
  simp [growRounds_def, Function.iterate_succ_apply]

/-- Combined local seed exploration: repeated `T₁`-step attempts in compartment `i`, followed by
`G_grow` rounds of `growRound K_seed` upon finding a surviving component. -/
def localSeedExplore {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T₁ R_att K_seed G_grow : ℕ) (i : CompartmentIdx d k)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st₀ : StubState deg) :
    StubState deg × Option (CompartmentVertex d k m) :=
  let res := repeatExplore T₁ i R_att σ st₀
  match res.2 with
  | none => (res.1, none)
  | some v₀ => (growRounds K_seed G_grow σ res.1, some v₀)

theorem localSeedExplore_def {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (T₁ R_att K_seed G_grow : ℕ) (i : CompartmentIdx d k)
    (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) (st₀ : StubState deg) :
    localSeedExplore T₁ R_att K_seed G_grow i σ st₀ =
      let res := repeatExplore T₁ i R_att σ st₀
      match res.2 with
      | none => (res.1, none)
      | some v₀ => (growRounds K_seed G_grow σ res.1, some v₀) := by rfl

private lemma finset_card_sdiff_le_gg {α : Type*} [DecidableEq α] (X Y Z : Finset α)
    (_hXY : X ⊆ Y) : #(Z \ X) ≤ #(Z \ Y) + #(Y \ X) :=
  (Finset.card_le_card fun a ha ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_union] at ha ⊢
    by_cases haY : a ∈ Y
    · exact .inr ⟨haY, ha.2⟩
    · exact .inl ⟨ha.1, haY⟩).trans (Finset.card_union_le _ _)

theorem growRound_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (K_seed : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hσ : Function.Involutive σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    let st' := growRound K_seed σ st
    st.A ⊆ st'.A ∧ st.V_seen ⊆ st'.V_seen ∧ st.V_cur ⊆ st'.V_cur ∧
      #(st'.A \ st.A) ≤ 2 * K_seed ∧ #(st'.V_seen \ st.V_seen) ≤ K_seed ∧
      st'.gen ≤ st.gen + 1 ∧ StubInv st' ∧
      AgreesOn st.A st.f st'.f ∧ AgreesOn st'.A st'.f σ ∧
      (K_seed ≤ st.Q_cur.length → st' = st) ∧
      (¬ K_seed ≤ st'.Q_cur.length → st'.Q_next = []) := by
  dsimp only; rw [growRound_def]
  by_cases hK : K_seed ≤ st.Q_cur.length
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp,
      Nat.le_succ _, hinv, agreesOn_iff.mpr (fun _ _ ↦ rfl), hagr, fun _ ↦ rfl,
      fun h ↦ (h hK).elim⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hK]
    let stop := fun s : StubState deg ↦ decide (K_seed ≤ s.Q_next.length)
    let smid := runGenSteps st.Q_cur.length stop σ st
    have hb := runGenSteps_bounds st.Q_cur.length stop σ st
    obtain ⟨hinvm, hagrm⟩ := StubInv.runGenSteps hσ st.Q_cur.length stop hinv hagr
    have hagr_old := agreesOn_runGenSteps_of_agreesOn hσ st.Q_cur.length stop hinv hagr
    have hlt : st.Q_cur.length ≤ K_seed := (Nat.lt_of_not_ge hK).le
    have hinv_p : StubInv smid.promoteNext := hinvm.promoteNext
    have hagr_old_p : AgreesOn st.A st.f smid.promoteNext.f := by
      simpa [StubState.promoteNext_def] using hagr_old
    have hagrm_p : AgreesOn smid.promoteNext.A smid.promoteNext.f σ := by
      simpa [StubState.promoteNext_def] using hagrm
    have hgen_p : smid.promoteNext.gen ≤ st.gen + 1 := by
      rw [StubState.promoteNext_def]; exact Nat.add_le_add_right hb.2.2.2.2.2.2 1
    exact ⟨by simpa [StubState.promoteNext_def] using hb.1,
      by simpa [StubState.promoteNext_def] using hb.2.1,
      by simpa [StubState.promoteNext_def] using hb.2.2.1,
      by simpa [StubState.promoteNext_def] using hb.2.2.2.1.trans (by omega),
      by simpa [StubState.promoteNext_def] using hb.2.2.2.2.1.trans hlt,
      hgen_p, hinv_p, hagr_old_p, hagrm_p, fun h ↦ (hK h).elim,
      fun _ ↦ by rw [StubState.promoteNext_def]⟩

theorem growRound_congr_of_agreesOn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (K_seed : ℕ) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} {st : StubState deg}
    (hagr : AgreesOn (growRound K_seed σ st).A (growRound K_seed σ st).f σ)
    (hagr' : AgreesOn (growRound K_seed σ st).A (growRound K_seed σ st).f σ') :
    growRound K_seed σ' st = growRound K_seed σ st := by
  by_cases hK : K_seed ≤ st.Q_cur.length
  · simp only [growRound_def, hK, ↓reduceIte]
  · simp only [growRound_def, hK, ↓reduceIte, StubState.promoteNext_def] at hagr hagr' ⊢
    rw [runGenSteps_congr_of_agreesOn _ _ hagr hagr']

theorem StubCompInv.growRound {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (K_seed : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (growRound K_seed σ st) := by
  rw [growRound_def]; split_ifs
  · exact hcinv
  · exact (hcinv.runGenSteps hallow _ _ hinv).promoteNext

theorem growRounds_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (K_seed G_grow : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ) :
    let st' := growRounds K_seed G_grow σ st
    st.A ⊆ st'.A ∧ st.V_seen ⊆ st'.V_seen ∧ st.V_cur ⊆ st'.V_cur ∧
      #(st'.A \ st.A) ≤ 2 * G_grow * K_seed ∧ #(st'.V_seen \ st.V_seen) ≤ G_grow * K_seed ∧
      st'.gen ≤ st.gen + G_grow ∧ StubInv st' ∧
      AgreesOn st.A st.f st'.f ∧ AgreesOn st'.A st'.f σ ∧
      (K_seed ≤ st.Q_cur.length → st' = st) := by
  induction G_grow generalizing st with
  | zero =>
    rw [growRounds_zero]
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl, Finset.Subset.rfl, by simp, by simp, by simp,
      hinv, agreesOn_iff.mpr (fun _ _ ↦ rfl), hagr, fun _ ↦ rfl⟩
  | succ G ih =>
    rw [growRounds_succ]
    obtain ⟨hA1, hVs1, hVc1, hcA1, hcVs1, hg1, hinv1, haold1, hagr1, hfix1, -⟩ :=
      growRound_spec K_seed hσ hinv hagr
    obtain ⟨hA2, hVs2, hVc2, hcA2, hcVs2, hg2, hinv2, haold2, hagr2, hfix2⟩ :=
      ih hinv1 hagr1
    have hAd := finset_card_sdiff_le_gg st.A (growRound K_seed σ st).A
      (growRounds K_seed G σ (growRound K_seed σ st)).A hA1
    have hVsd := finset_card_sdiff_le_gg st.V_seen (growRound K_seed σ st).V_seen
      (growRounds K_seed G σ (growRound K_seed σ st)).V_seen hVs1
    refine ⟨hA1.trans hA2, hVs1.trans hVs2, hVc1.trans hVc2, ?_, ?_, ?_, hinv2,
      agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp haold2 x (hA1 hx)).trans (agreesOn_iff.mp haold1 x hx),
      hagr2, fun hK ↦ ?_⟩
    · calc #((growRounds K_seed G σ (growRound K_seed σ st)).A \ st.A)
          ≤ 2 * G * K_seed + 2 * K_seed := by omega
        _ = 2 * (G + 1) * K_seed := by ring
    · calc #((growRounds K_seed G σ (growRound K_seed σ st)).V_seen \ st.V_seen)
          ≤ G * K_seed + K_seed := by omega
        _ = (G + 1) * K_seed := by ring
    · omega
    · have hK1 : K_seed ≤ (growRound K_seed σ st).Q_cur.length := by rwa [hfix1 hK]
      rw [hfix2 hK1, hfix1 hK]

theorem growRounds_congr_of_agreesOn {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (K_seed G_grow : ℕ) {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hσ : Function.Involutive σ) {st : StubState deg}
    (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    (hagr' : AgreesOn (growRounds K_seed G_grow σ st).A
      (growRounds K_seed G_grow σ st).f σ') :
    growRounds K_seed G_grow σ' st = growRounds K_seed G_grow σ st := by
  induction G_grow generalizing st with
  | zero => rw [growRounds_zero, growRounds_zero]
  | succ G ih =>
    rw [growRounds_succ, growRounds_succ]
    obtain ⟨hA1, -, -, -, -, -, hinv1, haold1, hagr1, -, -⟩ := growRound_spec K_seed hσ hinv hagr
    obtain ⟨hA2, -, -, -, -, -, -, haold2, -, -⟩ := growRounds_spec K_seed G hσ hinv1 hagr1
    have hagr_mid' : AgreesOn (growRound K_seed σ st).A (growRound K_seed σ st).f σ' :=
      agreesOn_iff.mpr fun x hx ↦
        (agreesOn_iff.mp hagr' x (hA2 hx)).trans (agreesOn_iff.mp haold2 x hx)
    rw [growRound_congr_of_agreesOn K_seed hagr1 hagr_mid']
    exact ih hinv1 hagr1 hagr'

theorem StubCompInv.growRounds {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (K_seed G_grow : ℕ) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) :
    StubCompInv σ v₀ (growRounds K_seed G_grow σ st) := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  induction G_grow generalizing st with
  | zero => rw [growRounds_zero]; exact hcinv
  | succ G ih =>
    rw [growRounds_succ]
    obtain ⟨-, -, -, -, -, -, hinv1, -, -, -, -⟩ := growRound_spec K_seed hσ hinv hcinv.agrees
    exact ih hinv1 (hcinv.growRound K_seed hallow hinv)

/-! ### 3. Torus-Ball Locality of Newly Exposed Vertices -/

private lemma popQCurStep_V_seen_torusDist {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hcinv : StubCompInv σ v₀ st) {x : CompartmentVertex d k m}
    (hx : x ∈ (popQCurStep σ st).V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st.gen + 1 := by
  cases hQ : st.Q_cur with
  | nil => simp [popQCurStep_def, hQ] at hx
  | cons h' rest =>
    rw [popQCurStep_def, hQ] at hx; dsimp only at hx
    split_ifs at hx with hfresh
    · simp only [Finset.mem_sdiff, Finset.mem_insert] at hx
      rcases hx.1 with rfl | hx_old
      · exact (ProbabilityTheory.torusDist_triangle v₀.1 h'.1.1 (σ h').1.1).trans
          (Nat.add_le_add (hcinv.torusDist_cur h' (hQ ▸ List.mem_cons_self))
            (areAllowedCompartments_iff.mp ((isAllowedPartialMatching_iff.mp hallow).2 h'
              hfresh.1)))
      · exact (hx.2 hx_old).elim
    · simp at hx

theorem runSteps_V_seen_torusDist {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) {x : CompartmentVertex d k m}
    (hx : x ∈ (runSteps n stop σ st).V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st.gen + n + 1 := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  induction n generalizing st with
  | zero => simp at hx
  | succ n ih =>
    rw [runSteps_succ] at hx; split_ifs at hx with hs
    · exact (ih hinv hcinv hx).trans (by omega)
    · let st1 := stubStep σ st
      have hinv1 := hinv.stubStep hσ hcinv.agrees
      have hcinv1 := hcinv.stubStep hallow hinv
      by_cases hx1 : x ∈ st1.V_seen
      · have hV_roll : st.rolloverGen.V_seen = st.V_seen := by
          rw [StubState.rolloverGen_def]; split_ifs <;> rfl
        have hr := popQCurStep_V_seen_torusDist hallow hcinv.rolloverGen (by
          rw [hV_roll, ← stubStep_def]
          exact Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        have hgen_le : st.rolloverGen.gen ≤ st.gen + 1 := by
          rw [StubState.rolloverGen_def]; split_ifs <;> simp
        exact (hr.trans (Nat.add_le_add_right hgen_le 1)).trans (by omega)
      · have hx_rem : x ∈ (runSteps n stop σ st1).V_seen \ st1.V_seen :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩
        have hgen1 : st1.gen ≤ st.gen + 1 := gen_stubStep_le σ st
        dsimp only [st1] at hgen1
        exact (ih hinv1 hcinv1 hx_rem).trans (by omega)

theorem runGenSteps_V_seen_torusDist {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (n : ℕ) (stop : StubState deg → Bool) {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)}
    (hallow : IsAllowedPartialMatching σ) {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) {x : CompartmentVertex d k m}
    (hx : x ∈ (runGenSteps n stop σ st).V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st.gen + 1 := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  induction n generalizing st with
  | zero => simp at hx
  | succ n ih =>
    rw [runGenSteps_succ] at hx; split_ifs at hx with hs
    · exact ih hinv hcinv hx
    · let st1 := popQCurStep σ st
      by_cases hx1 : x ∈ st1.V_seen
      · exact popQCurStep_V_seen_torusDist hallow hcinv
          (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
      · exact (ih (hinv.popQCurStep hσ hcinv.agrees) (hcinv.popQCurStep hallow hinv)
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)).trans
          (by rw [gen_popQCurStep])

theorem repeatExplore_V_seen_torusDist {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (T₁ : ℕ) (i : CompartmentIdx d k) (r : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st : StubState deg} (hinv : StubInv st) (hagr : AgreesOn st.A st.f σ)
    {x : CompartmentVertex d k m}
    (hx : x ∈ (repeatExplore T₁ i r σ st).1.V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist i x.1 ≤ T₁ + 1 := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  induction r generalizing st with
  | zero => rw [repeatExplore_zero] at hx; simp at hx
  | succ r ih =>
    rw [repeatExplore_succ] at hx
    cases hsel : nextUnseenPosDeg deg i st.V_seen with
    | none => rw [hsel] at hx; simp at hx
    | some v =>
      rw [hsel] at hx; dsimp only at hx
      obtain ⟨hvi, hv_ns, _⟩ := nextUnseenPosDeg_spec hsel
      have hvi_eq : v.1 = i := mem_compartmentFinset.mp hvi
      let stop0 := fun s : StubState deg ↦ decide (s.totalQueue = 0)
      let st_a := st.nextAttempt v
      let st₁ := runSteps T₁ stop0 σ st_a
      have hinv_a := hinv.nextAttempt hv_ns
      have hagr_a : AgreesOn st_a.A st_a.f σ := by
        simpa [st_a, StubState.nextAttempt_def] using hagr
      have hcinv_a : StubCompInv σ v st_a := stubCompInv_nextAttempt hagr v
      have hV_st1 : ∀ y ∈ st₁.V_seen \ st.V_seen,
          ProbabilityTheory.torusLeeDist i y.1 ≤ T₁ + 1 := by
        intro y hy
        by_cases hy_v : y = v
        · rw [hy_v, hvi_eq, ProbabilityTheory.torusDist_self]; omega
        · have hy_a : y ∈ st₁.V_seen \ st_a.V_seen := Finset.mem_sdiff.mpr
            ⟨(Finset.mem_sdiff.mp hy).1, by simp [st_a, StubState.nextAttempt_def, hy_v,
              (Finset.mem_sdiff.mp hy).2]⟩
          have hgen_a : st_a.gen = 0 := by simp [st_a, StubState.nextAttempt_def]
          have hd := runSteps_V_seen_torusDist T₁ stop0 hallow hinv_a hcinv_a hy_a
          rw [hgen_a, hvi_eq] at hd
          exact hd.trans (by omega)
      split_ifs at hx with hq0
      · by_cases hx1 : x ∈ st₁.V_seen
        · exact hV_st1 x (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)
        · obtain ⟨hinv1, hagr1⟩ := StubInv.runSteps hσ T₁ stop0 hinv_a hagr_a
          exact ih hinv1 hagr1 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)
      · exact hV_st1 x hx

theorem growRounds_V_seen_torusDist {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (K_seed G_grow : ℕ)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {v₀ : CompartmentVertex d k m} {st : StubState deg}
    (hinv : StubInv st) (hcinv : StubCompInv σ v₀ st) {x : CompartmentVertex d k m}
    (hx : x ∈ (growRounds K_seed G_grow σ st).V_seen \ st.V_seen) :
    ProbabilityTheory.torusLeeDist v₀.1 x.1 ≤ st.gen + G_grow + 1 := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  induction G_grow generalizing st with
  | zero => rw [growRounds_zero] at hx; simp at hx
  | succ G ih =>
    rw [growRounds_succ] at hx
    let st1 := growRound K_seed σ st
    have hV_st1 : ∀ y ∈ st1.V_seen \ st.V_seen,
        ProbabilityTheory.torusLeeDist v₀.1 y.1 ≤ st.gen + 1 := fun y hy ↦ by
      dsimp only [st1] at hy; rw [growRound_def] at hy; split_ifs at hy
      · simp at hy
      · simp only [StubState.promoteNext_def] at hy
        exact runGenSteps_V_seen_torusDist _ _ hallow hinv hcinv hy
    by_cases hx1 : x ∈ st1.V_seen
    · exact (hV_st1 x (Finset.mem_sdiff.mpr ⟨hx1, (Finset.mem_sdiff.mp hx).2⟩)).trans
        (by omega)
    · obtain ⟨-, -, -, -, -, hg1, hinv1, -, -, -, -⟩ := growRound_spec K_seed hσ hinv hcinv.agrees
      have hg1' : st1.gen ≤ st.gen + 1 := hg1
      have hcinv1 := hcinv.growRound K_seed hallow hinv
      exact (ih hinv1 hcinv1 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hx1⟩)).trans
        (by omega)

theorem localSeedExplore_spec {d k m : ℕ} [NeZero k] {deg : CompartmentVertex d k m → ℕ}
    (T₁ R_att K_seed G_grow : ℕ) (i : CompartmentIdx d k)
    {σ : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st₀ : StubState deg} (hinv₀ : StubInv st₀) (hagr₀ : AgreesOn st₀.A st₀.f σ) :
    let res := localSeedExplore T₁ R_att K_seed G_grow i σ st₀
    st₀.A ⊆ res.1.A ∧ st₀.V_seen ⊆ res.1.V_seen ∧
      #(res.1.A \ st₀.A) ≤ 2 * (R_att * T₁ + G_grow * K_seed) ∧
      #(res.1.V_seen \ st₀.V_seen) ≤ R_att * (T₁ + 1) + G_grow * K_seed ∧
      (∀ x ∈ res.1.V_seen \ st₀.V_seen, ProbabilityTheory.torusLeeDist i x.1 ≤ T₁ + G_grow + 1) ∧
      StubInv res.1 ∧ AgreesOn st₀.A st₀.f res.1.f ∧ AgreesOn res.1.A res.1.f σ ∧
      (∀ v₀, res.2 = some v₀ → v₀ ∈ compartmentFinset d k m i ∧
        res.1.gen ≤ T₁ + G_grow ∧ StubCompInv σ v₀ res.1) := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  dsimp only; rw [localSeedExplore_def]
  let rep := repeatExplore T₁ i R_att σ st₀
  obtain ⟨hAr, hVsr, hcAr, hcVsr, hinvr, haoldr, hagrr, hsome⟩ :=
    repeatExplore_spec T₁ i R_att hallow hinv₀ hagr₀
  change st₀.A ⊆ rep.1.A at hAr
  change st₀.V_seen ⊆ rep.1.V_seen at hVsr
  change #(rep.1.A \ st₀.A) ≤ 2 * R_att * T₁ at hcAr
  change #(rep.1.V_seen \ st₀.V_seen) ≤ R_att * (T₁ + 1) at hcVsr
  change StubInv rep.1 at hinvr
  change AgreesOn st₀.A st₀.f rep.1.f at haoldr
  change AgreesOn rep.1.A rep.1.f σ at hagrr
  change ∀ v, rep.2 = some v → v ∈ compartmentFinset d k m i ∧ 0 < rep.1.totalQueue ∧
    rep.1.gen ≤ T₁ ∧ StubCompInv σ v rep.1 at hsome
  cases hrep2 : (repeatExplore T₁ i R_att σ st₀).2 with
  | none =>
    simp only [hrep2]
    exact ⟨hAr, hVsr, hcAr.trans (by nlinarith), hcVsr.trans (by nlinarith), fun x hx ↦
      (repeatExplore_V_seen_torusDist T₁ i R_att hallow hinv₀ hagr₀ hx).trans (by omega),
      hinvr, haoldr, hagrr, fun _ h ↦ by simp at h⟩
  | some v₀ =>
    simp only [hrep2]
    obtain ⟨hv₀_i, _, hgen_r, hcinv_r⟩ := hsome v₀ hrep2
    obtain ⟨hAg, hVsg, _, hcAg, hcVsg, hgeng, hinvg, haoldg, hagrg, -⟩ :=
      growRounds_spec K_seed G_grow hσ hinvr hagrr
    have hAd := finset_card_sdiff_le_gg st₀.A rep.1.A
      (growRounds K_seed G_grow σ rep.1).A hAr
    have hVsd := finset_card_sdiff_le_gg st₀.V_seen rep.1.V_seen
      (growRounds K_seed G_grow σ rep.1).V_seen hVsr
    have hVsd' : #((growRounds K_seed G_grow σ (repeatExplore T₁ i R_att σ st₀).1).V_seen \
        st₀.V_seen) ≤ R_att * (T₁ + 1) + G_grow * K_seed := by
      change #((growRounds K_seed G_grow σ rep.1).V_seen \ st₀.V_seen) ≤ _; omega
    refine ⟨hAr.trans hAg, hVsr.trans hVsg, by nlinarith, hVsd', fun x hx ↦ ?_, hinvg,
      agreesOn_iff.mpr fun z hz ↦
        (agreesOn_iff.mp haoldg z (hAr hz)).trans (agreesOn_iff.mp haoldr z hz),
      hagrg, fun w hw ↦ ?_⟩
    · by_cases hxr : x ∈ rep.1.V_seen
      · exact (repeatExplore_V_seen_torusDist T₁ i R_att hallow hinv₀ hagr₀
          (Finset.mem_sdiff.mpr ⟨hxr, (Finset.mem_sdiff.mp hx).2⟩)).trans (by omega)
      · have hd := growRounds_V_seen_torusDist K_seed G_grow hallow hinvr hcinv_r
          (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, hxr⟩)
        rw [mem_compartmentFinset.mp hv₀_i] at hd
        exact hd.trans (by omega)
    · cases hw
      exact ⟨hv₀_i, hgeng.trans (by omega), hcinv_r.growRounds K_seed G_grow hallow hinvr⟩

theorem localSeedExplore_congr_of_agreesOn {d k m : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} (T₁ R_att K_seed G_grow : ℕ) (i : CompartmentIdx d k)
    {σ σ' : Equiv.Perm (SimpleGraph.HalfEdge deg)} (hallow : IsAllowedPartialMatching σ)
    {st₀ : StubState deg} (hinv₀ : StubInv st₀) (hagr₀ : AgreesOn st₀.A st₀.f σ)
    (hagr' : AgreesOn (localSeedExplore T₁ R_att K_seed G_grow i σ st₀).1.A
      (localSeedExplore T₁ R_att K_seed G_grow i σ st₀).1.f σ') :
    localSeedExplore T₁ R_att K_seed G_grow i σ' st₀ =
      localSeedExplore T₁ R_att K_seed G_grow i σ st₀ := by
  have hσ := (isAllowedPartialMatching_iff.mp hallow).1
  rw [localSeedExplore_def, localSeedExplore_def]; dsimp only
  rw [localSeedExplore_def] at hagr'; dsimp only at hagr'
  let rep := repeatExplore T₁ i R_att σ st₀
  obtain ⟨-, -, -, -, hinvr, -, hagrr, -⟩ := repeatExplore_spec T₁ i R_att hallow hinv₀ hagr₀
  cases hrep2 : (repeatExplore T₁ i R_att σ st₀).2 with
  | none =>
    simp only [hrep2] at hagr' ⊢
    have hcon : repeatExplore T₁ i R_att σ' st₀ = rep :=
      repeatExplore_congr_of_agreesOn T₁ i R_att hallow hinv₀ hagr₀ hagr'
    rw [hcon, show rep.2 = none from hrep2]
  | some v₀ =>
    simp only [hrep2] at hagr' ⊢
    obtain ⟨hAg, -, -, -, -, -, -, haoldg, -, -⟩ := growRounds_spec K_seed G_grow hσ hinvr hagrr
    have hagrr' : AgreesOn rep.1.A rep.1.f σ' := agreesOn_iff.mpr fun x hx ↦
      (agreesOn_iff.mp hagr' x (hAg hx)).trans (agreesOn_iff.mp haoldg x hx)
    have hcon : repeatExplore T₁ i R_att σ' st₀ = rep :=
      repeatExplore_congr_of_agreesOn T₁ i R_att hallow hinv₀ hagr₀ hagrr'
    rw [hcon, show rep.2 = some v₀ from hrep2]
    exact congrArg (·, some v₀) (growRounds_congr_of_agreesOn K_seed G_grow hσ hinvr hagrr hagr')

end GrowRoundMachine

/-! ### 4. Generation-by-Generation Exponential Growth Tail and `exists_local_seed_fiber` -/

section GrowRoundProb

private noncomputable def phiIn {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (η' : ℝ) (s : StubState deg) : ℝ :=
  (s.Q_next.length : ℝ) + η' * (s.Q_cur.length : ℝ)

private noncomputable def winPot {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (η' θ_g : ℝ) (s : StubState deg) : ℝ :=
  Real.exp (-θ_g * phiIn η' s)

private lemma winPot_pos {d k m : ℕ} {deg : CompartmentVertex d k m → ℕ}
    (η' θ_g : ℝ) (s : StubState deg) : 0 < winPot η' θ_g s :=
  Real.exp_pos _

private lemma winPot_pop_step_integral {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll η' θ_g : ℝ} (hη1 : 1 < η') (hη32 : η' ≤ 3 / 2)
    (hθg : 0 < θ_g) (hεc0 : 0 ≤ ε_coll)
    (hmgf_le : (1 - ε_coll) * ∫ j : ℕ, Real.exp (-θ_g * ((j : ℝ) - η')) ∂ν_sub +
      ε_coll * Real.exp (3 * θ_g) ≤ 1)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hp2 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      ∀ {g : ℕ → ℝ}, Antitone g →
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
          (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (hp3 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (stop_next : StubState deg → Bool) {st : StubState deg} (hinv : StubInv st)
    (hV : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) :
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    ∫ σ in E, winPot η' θ_g (if stop_next st then st else popQCurStep σ st) ∂μ ≤
      1 * winPot η' θ_g st * μ.real E := by
  intro μ E
  by_cases hs : stop_next st = true
  · simp only [hs, ↓reduceIte, setIntegral_const, smul_eq_mul, Measure.real]
    exact le_of_eq (by ring)
  simp only [hs, Bool.false_eq_true, ↓reduceIte]
  cases hQ : st.Q_cur with
  | nil =>
    have hpop : ∀ σ, popQCurStep σ st = st := fun σ ↦ by simp [popQCurStep_def, hQ]
    simp only [hpop, setIntegral_const, smul_eq_mul, Measure.real]
    exact le_of_eq (by ring)
  | cons h' rest =>
    have hh'_un : h' ∈ unexposedComp st.A h'.1.1 :=
      mem_unexposedComp.mpr ⟨rfl, hinv.A_disj_Q_cur h' (hQ ▸ List.mem_cons_self)⟩
    have hA_cap := card_A_filter_le_of_V_seen_cap hdeg_sub hinv hV
    have hp3' := hp3 st.A st.f st.V_seen h' hinv.f_closed hA_cap hV hh'_un
    let g : ℕ → ℝ := fun r ↦ Real.exp (-θ_g * ((r : ℝ) - η'))
    have hg_anti : Antitone g := fun a b hab ↦
      Real.exp_le_exp.mpr (by nlinarith [hθg, (Nat.cast_le (α := ℝ)).mpr hab])
    let C_set : Set (Equiv.Perm (SimpleGraph.HalfEdge deg)) :=
      {σ | σ h' = h' ∨ (σ h').1 ∈ st.V_seen}
    have hg_split (σ : Equiv.Perm (SimpleGraph.HalfEdge deg)) :
        winPot η' θ_g (popQCurStep σ st) ≤ winPot η' θ_g st *
          (g (stepOffspring deg σ st.A st.V_seen B_max h') +
            C_set.indicator (fun _ ↦ Real.exp (3 * θ_g) - Real.exp (θ_g * η')) σ) := by
      have hphi := phi_popQCurStep_ge σ hinv hQ B_max hη1.le hη32
      dsimp only [winPot, phiIn] at hphi ⊢
      have hexp_le : -θ_g * (((popQCurStep σ st).Q_next.length : ℝ) +
          η' * ((popQCurStep σ st).Q_cur.length : ℝ)) ≤ -θ_g * ((st.Q_next.length : ℝ) +
          η' * (st.Q_cur.length : ℝ)) + (-θ_g * (if σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen then
          (stepOffspring deg σ st.A st.V_seen B_max h' : ℝ) - η' else -3)) := by
        nlinarith [hθg, hphi]
      refine (Real.exp_le_exp.mpr hexp_le).trans_eq ?_
      rw [Real.exp_add]
      congr 1
      by_cases hfresh : σ h' ≠ h' ∧ (σ h').1 ∉ st.V_seen
      · have hnotC : σ ∉ C_set := fun h ↦ h.elim hfresh.1 hfresh.2
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hfresh h, Set.indicator_of_notMem hnotC, add_zero]
      · have hC : σ ∈ C_set := not_and_or.mp hfresh |>.imp not_not.mp not_not.mp
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hfresh, Set.indicator_of_mem hC,
          stepOffspring_def, ite_eq_right_iff.mpr fun h ↦ absurd h hfresh]
        simp [g, neg_mul, mul_neg, mul_comm θ_g 3]
    have hg_int_le : ∫ j : ℕ, g j ∂ν_sub ≤ Real.exp (θ_g * η') := by
      refine (integral_mono (integrable_natCast_of_Ioi_eq_zero hB_sub g)
        (integrable_const (Real.exp (θ_g * η'))) fun j ↦
          (hg_anti (Nat.zero_le j)).trans_eq (by simp [g])).trans_eq (by simp)
    have hint_rhs : ∫ σ in E, (g (stepOffspring deg σ st.A st.V_seen B_max h') +
          C_set.indicator (fun _ ↦ Real.exp (3 * θ_g) - Real.exp (θ_g * η')) σ) ∂μ ≤
        ((∫ j : ℕ, g j ∂ν_sub) +
          ε_coll * (Real.exp (3 * θ_g) - Real.exp (θ_g * η'))) * μ.real E := by
      rw [integral_add Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn,
        integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
        Measure.real, Measure.restrict_apply MeasurableSet.of_discrete, Set.inter_comm _ E,
        ← Measure.real]
      have hdiff_nn : 0 ≤ Real.exp (3 * θ_g) - Real.exp (θ_g * η') :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hθg, hη32]))
      have h1 := hp2 st.A st.f st.V_seen h' hinv.f_closed hA_cap hV hh'_un hg_anti
      have h2 := mul_le_mul_of_nonneg_left hp3' hdiff_nn
      nlinarith only [h1, h2]
    have hcoeff_le : (∫ j : ℕ, g j ∂ν_sub) +
        ε_coll * (Real.exp (3 * θ_g) - Real.exp (θ_g * η')) ≤ 1 := by
      have hsub_nn : ε_coll * (∫ j : ℕ, g j ∂ν_sub - Real.exp (θ_g * η')) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hεc0 (sub_nonpos.mpr hg_int_le)
      linarith [hmgf_le, show (∫ j : ℕ, g j ∂ν_sub) +
          ε_coll * (Real.exp (3 * θ_g) - Real.exp (θ_g * η')) =
        (1 - ε_coll) * ∫ j : ℕ, g j ∂ν_sub + ε_coll * Real.exp (3 * θ_g) +
          ε_coll * (∫ j : ℕ, g j ∂ν_sub - Real.exp (θ_g * η')) by ring]
    calc ∫ σ in E, winPot η' θ_g (popQCurStep σ st) ∂μ
        ≤ ∫ σ in E, winPot η' θ_g st *
            (g (stepOffspring deg σ st.A st.V_seen B_max h') +
              C_set.indicator (fun _ ↦ Real.exp (3 * θ_g) - Real.exp (θ_g * η')) σ) ∂μ :=
          setIntegral_mono_on Integrable.of_finite.integrableOn Integrable.of_finite.integrableOn
            MeasurableSet.of_discrete fun σ _ ↦ hg_split σ
      _ = winPot η' θ_g st * ∫ σ in E,
            (g (stepOffspring deg σ st.A st.V_seen B_max h') +
              C_set.indicator (fun _ ↦ Real.exp (3 * θ_g) - Real.exp (θ_g * η')) σ) ∂μ :=
          integral_const_mul _ _
      _ ≤ winPot η' θ_g st * (((∫ j : ℕ, g j ∂ν_sub) +
            ε_coll * (Real.exp (3 * θ_g) - Real.exp (θ_g * η'))) * μ.real E) :=
          mul_le_mul_of_nonneg_left hint_rhs (winPot_pos η' θ_g st).le
      _ ≤ winPot η' θ_g st * (1 * μ.real E) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff_le measureReal_nonneg)
            (winPot_pos η' θ_g st).le
      _ = 1 * winPot η' θ_g st * μ.real E := by ring

private lemma winPot_runGenSteps_le {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll η' θ_g : ℝ} (hη1 : 1 < η') (hη32 : η' ≤ 3 / 2)
    (hθg : 0 < θ_g) (hεc0 : 0 ≤ ε_coll)
    (hmgf_le : (1 - ε_coll) * ∫ j : ℕ, Real.exp (-θ_g * ((j : ℝ) - η')) ∂ν_sub +
      ε_coll * Real.exp (3 * θ_g) ≤ 1)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hp2 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      ∀ {g : ℕ → ℝ}, Antitone g →
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
          (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (hp3 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (K_seed : ℕ) {st₀ : StubState deg} (hinv₀ : StubInv st₀)
    (hV : ∀ c, (#(st₀.V_seen.filter (·.1 = c)) : ℝ) + (st₀.Q_cur.length : ℝ) ≤
      δ_exp * (m : ℝ)) :
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st₀.A st₀.f σ}
    let stop_next := fun s : StubState deg ↦ decide (K_seed ≤ s.Q_next.length)
    ∫ σ in E, winPot η' θ_g (runGenSteps st₀.Q_cur.length stop_next σ st₀) ∂μ ≤
      winPot η' θ_g st₀ * μ.real E := by
  intro μ E stop_next
  let step := fun σ s ↦ if stop_next s then s else popQCurStep σ s
  let P_inv (j : ℕ) (st : StubState deg) : Prop :=
    StubInv st ∧ st₀.V_seen ⊆ st.V_seen ∧ #(st.V_seen \ st₀.V_seen) ≤ j
  have hP_step : ∀ j < st₀.Q_cur.length, ∀ σ st, P_inv j st →
      IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ → P_inv (j + 1) (step σ st) :=
    fun j _ σ st ⟨hi, hs, hc⟩ hb ha ↦ by
      have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1
      dsimp only [step]; split_ifs
      · exact ⟨hi, hs, hc.trans (Nat.le_succ _)⟩
      · have htri : #((popQCurStep σ st).V_seen \ st₀.V_seen) ≤
            #((popQCurStep σ st).V_seen \ st.V_seen) + #(st.V_seen \ st₀.V_seen) :=
          (Finset.card_le_card fun x hx ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_union] at hx ⊢
            by_cases hxm : x ∈ st.V_seen
            · exact .inr ⟨hxm, hx.2⟩
            · exact .inl ⟨hx.1, hxm⟩).trans (Finset.card_union_le _ _)
        have h1 := card_V_seen_sdiff_popQCurStep_le σ st
        exact ⟨hi.popQCurStep hσ_inv ha, hs.trans (V_seen_subset_popQCurStep σ st), by omega⟩
  have hA_step : ∀ j < st₀.Q_cur.length, ∀ σ st, P_inv j st →
      IsMacroBalancedMatching deg θ σ → AgreesOn st.A st.f σ →
      st.A ⊆ (step σ st).A ∧ AgreesOn st.A st.f (step σ st).f ∧
      AgreesOn (step σ st).A (step σ st).f σ ∧
      (∀ σ', IsMacroBalancedMatching deg θ σ' →
        AgreesOn (step σ st).A (step σ st).f σ' → step σ' st = step σ st) :=
    fun _ _ σ st ⟨hi, _, _⟩ hb ha ↦ by
      have hσ := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
        (isMacroBalancedMatching_iff.mp hb).1).1).1
      by_cases hs : stop_next st = true
      · have heq : ∀ σ', step σ' st = st := fun σ' ↦ by simp [step, hs]
        rw [heq σ]
        exact ⟨Finset.Subset.rfl, agreesOn_iff.mpr fun _ _ ↦ rfl, ha, fun σ' _ _ ↦ heq σ'⟩
      · dsimp only [step]; simp only [hs, Bool.false_eq_true, ↓reduceIte]
        exact ⟨A_subset_popQCurStep σ st, agreesOn_old_popQCurStep hσ hi ha,
          agreesOn_popQCurStep_of_agreesOn hσ ha, fun σ' _ ha' ↦
          popQCurStep_congr_of_agreesOn Finset.Subset.rfl
            (agreesOn_popQCurStep_of_agreesOn hσ ha) ha'⟩
  have hV_cap_j : ∀ j < st₀.Q_cur.length, ∀ st, P_inv j st →
      ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ) :=
    fun j hj st ⟨_, _, hc⟩ c ↦ by
      have hsub : st.V_seen.filter (·.1 = c) ⊆
          st₀.V_seen.filter (·.1 = c) ∪ (st.V_seen \ st₀.V_seen) := fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
      have hle_nat : #(st.V_seen.filter (·.1 = c)) ≤
          #(st₀.V_seen.filter (·.1 = c)) + st₀.Q_cur.length :=
        (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      exact ((Nat.cast_le (α := ℝ)).mpr hle_nat).trans (by push_cast; exact hV c)
  simpa [E, μ, step, runGenSteps_def, one_pow, one_mul] using
    balSet_supermartingale_steps zero_le_one st₀.Q_cur.length step
      (fun _ s ↦ winPot η' θ_g s) P_inv hP_step hA_step
      (fun j hj st hP _ ↦ winPot_pop_step_integral hB_sub hη1 hη32 hθg hεc0 hmgf_le
        hdeg_sub hp2 hp3 stop_next hP.1 (hV_cap_j j hj st hP))
      st₀.Q_cur.length 0 (zero_add st₀.Q_cur.length).le st₀
      ⟨hinv₀, Finset.Subset.rfl, by simp⟩

private lemma growRound_tail_bound {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll η' θ_g : ℝ} (hη1 : 1 < η') (hη32 : η' ≤ 3 / 2)
    (hθg : 0 < θ_g) (hεc0 : 0 ≤ ε_coll)
    (hmgf_le : (1 - ε_coll) * ∫ j : ℕ, Real.exp (-θ_g * ((j : ℝ) - η')) ∂ν_sub +
      ε_coll * Real.exp (3 * θ_g) ≤ 1)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hp2 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      ∀ {g : ℕ → ℝ}, Antitone g →
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
          (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (hp3 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (K_seed : ℕ) {st : StubState deg} (hinv : StubInv st)
    (hV : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (K_seed : ℝ) ≤ δ_exp * (m : ℝ))
    (Φ_base T_next : ℝ) (hΦ_le : K_seed ≤ st.Q_cur.length ∨ Φ_base ≤ phiIn η' st) :
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    μ.real (E ∩ {σ | ¬ K_seed ≤ (growRound K_seed σ st).Q_cur.length ∧
        ((growRound K_seed σ st).Q_cur.length : ℝ) < T_next}) ≤
      Real.exp (-θ_g * (Φ_base - T_next)) * μ.real E := by
  intro μ E
  by_cases hK : K_seed ≤ st.Q_cur.length
  · have hemp : E ∩ {σ | ¬ K_seed ≤ (growRound K_seed σ st).Q_cur.length ∧
        ((growRound K_seed σ st).Q_cur.length : ℝ) < T_next} = ∅ := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro ⟨_, hbad, _⟩
      rw [growRound_def, ite_eq_left_iff.mpr fun h ↦ absurd hK h] at hbad
      exact hbad hK
    rw [hemp, measureReal_empty]; positivity
  have hΦ_ge : Φ_base ≤ phiIn η' st := hΦ_le.resolve_left hK
  have hV' : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (st.Q_cur.length : ℝ) ≤
      δ_exp * (m : ℝ) := fun c ↦ by
    have hlt : (st.Q_cur.length : ℝ) ≤ (K_seed : ℝ) := by exact_mod_cast (not_le.mp hK).le
    linarith [hV c]
  have hint := winPot_runGenSteps_le hB_sub hη1 hη32 hθg hεc0 hmgf_le hdeg_sub hp2 hp3
    K_seed hinv hV'
  let stop_next := fun s : StubState deg ↦ decide (K_seed ≤ s.Q_next.length)
  let smid := fun σ ↦ runGenSteps st.Q_cur.length stop_next σ st
  have hmark := integral_balSet_le_of_nonneg_weight (deg := deg) (E := E)
    {σ | ¬ K_seed ≤ (growRound K_seed σ st).Q_cur.length ∧
      ((growRound K_seed σ st).Q_cur.length : ℝ) < T_next}
    (Real.exp_pos (-θ_g * T_next)) (W := fun σ ↦ winPot η' θ_g (smid σ))
    (fun σ _ ↦ (winPot_pos η' θ_g _).le) fun σ ⟨_, hlt_K, hlt_T⟩ ↦ by
      have hst_eq : growRound K_seed σ st = (smid σ).promoteNext := by
        rw [growRound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hK]
      have hstop_f : stop_next (smid σ) = false := by
        dsimp only [stop_next]
        rw [decide_eq_false_iff_not]
        rwa [hst_eq, StubState.promoteNext_def] at hlt_K
      have hcur_nil : (smid σ).Q_cur = [] := by
        rcases runGenSteps_Q_cur_empty_or_stop stop_next σ st le_rfl with h | h
        · dsimp only [smid] at hstop_f
          exact absurd (hstop_f.symm.trans h) (by simp)
        · exact h
      have hphi_eq : phiIn η' (smid σ) = ((growRound K_seed σ st).Q_cur.length : ℝ) := by
        rw [phiIn, hcur_nil, List.length_nil, Nat.cast_zero, mul_zero, add_zero, hst_eq,
          StubState.promoteNext_def]
      dsimp only [winPot]
      rw [hphi_eq]
      exact Real.exp_le_exp.mpr (by nlinarith [hθg, hlt_T])
  refine hmark.trans ((div_le_div_of_nonneg_right hint (Real.exp_pos _).le).trans ?_)
  have hratio : winPot η' θ_g st / Real.exp (-θ_g * T_next) ≤
      Real.exp (-θ_g * (Φ_base - T_next)) := by
    dsimp only [winPot]
    rw [← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by nlinarith [hθg, hΦ_ge])
  rw [mul_comm (winPot η' θ_g st) (μ.real E), mul_div_assoc,
    mul_comm (Real.exp (-θ_g * (Φ_base - T_next))) (μ.real E)]
  exact mul_le_mul_of_nonneg_left hratio measureReal_nonneg

private lemma growRounds_tail_bound {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll η' θ_g : ℝ} (hη1 : 1 < η') (hη32 : η' ≤ 3 / 2)
    (hθg : 0 < θ_g) (hεc0 : 0 ≤ ε_coll)
    (hmgf_le : (1 - ε_coll) * ∫ j : ℕ, Real.exp (-θ_g * ((j : ℝ) - η')) ∂ν_sub +
      ε_coll * Real.exp (3 * θ_g) ≤ 1)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hp2 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      ∀ {g : ℕ → ℝ}, Antitone g →
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
          (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (hp3 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (K_seed : ℕ) (g : ℕ) :
    let η'' := (1 + η') / 2
    ∀ (T_r : ℝ) (st : StubState deg), 0 ≤ T_r → StubInv st →
      (∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + ((g * K_seed : ℕ) : ℝ) ≤ δ_exp * (m : ℝ)) →
      (K_seed ≤ st.Q_cur.length ∨ (T_r ≤ (st.Q_cur.length : ℝ) ∧ st.Q_next = [])) →
      let μ := compartmentModelMeasure deg
      let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
      μ.real (E ∩ {σ | ¬ K_seed ≤ (growRounds K_seed g σ st).Q_cur.length ∧
          ((growRounds K_seed g σ st).Q_cur.length : ℝ) < η'' ^ g * T_r}) ≤
        (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
  intro η''
  have hη''1 : 1 < η'' := by dsimp [η'']; linarith
  have hη''_lt : η'' < η' := by dsimp [η'']; linarith
  induction g with
  | zero =>
    intro T_r st _ _ _ hcond μ E
    have hemp : E ∩ {σ | ¬ K_seed ≤ (growRounds K_seed 0 σ st).Q_cur.length ∧
        ((growRounds K_seed 0 σ st).Q_cur.length : ℝ) < η'' ^ 0 * T_r} = ∅ := by
      ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        growRounds_zero, pow_zero, one_mul]
      intro ⟨_, hltK, hltT⟩
      rcases hcond with hK | ⟨hT, _⟩
      · exact hltK hK
      · linarith
    rw [hemp, measureReal_empty]; simp
  | succ g ih =>
    intro T_r st hTr hinv hV hcond μ E
    by_cases hK : K_seed ≤ st.Q_cur.length
    · have hemp : E ∩ {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ st).Q_cur.length ∧
          ((growRounds K_seed (g + 1) σ st).Q_cur.length : ℝ) < η'' ^ (g + 1) * T_r} = ∅ := by
        ext σ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨hσ, hltK, _⟩
        have hσ_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hσ.1).1).1).1
        obtain ⟨-, -, -, -, -, -, -, -, -, hfix⟩ :=
          growRounds_spec K_seed (g + 1) hσ_inv hinv hσ.2
        rw [hfix hK] at hltK
        exact hltK hK
      rw [hemp, measureReal_empty]; positivity
    rcases hcond.resolve_left hK with ⟨hTr_le, hQn_nil⟩
    have hV1 : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (K_seed : ℝ) ≤ δ_exp * (m : ℝ) :=
      fun c ↦ by
        have hg1 : (K_seed : ℝ) ≤ ((g + 1) * K_seed : ℕ) := by
          exact_mod_cast Nat.le_mul_of_pos_left K_seed (Nat.succ_pos g)
        linarith [hV c]
    have hstep1 := growRound_tail_bound hB_sub hη1 hη32 hθg hεc0 hmgf_le hdeg_sub hp2 hp3
      K_seed hinv hV1 (η' * T_r) (η'' * T_r) (Or.inr (by
        dsimp only [phiIn]
        rw [hQn_nil, List.length_nil, Nat.cast_zero, zero_add]
        exact mul_le_mul_of_nonneg_left hTr_le (by linarith)))
    dsimp only at hstep1
    have hstep1' : μ.real (E ∩ {σ | ¬ K_seed ≤ (growRound K_seed σ st).Q_cur.length ∧
          ((growRound K_seed σ st).Q_cur.length : ℝ) < η'' * T_r}) ≤
        Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
      refine hstep1.trans_eq ?_; congr 2; ring
    let st₁ := fun σ ↦ growRound K_seed σ st
    let S := {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ st).Q_cur.length ∧
      ((growRounds K_seed (g + 1) σ st).Q_cur.length : ℝ) < η'' ^ (g + 1) * T_r}
    obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg) (θ := θ)
      (A₀ := st.A) (f₀ := st.f) st₁
      (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        hinv ha).1)
      (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        hinv ha).2.2.2.2.2.2.2.1)
      (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        hinv ha).2.2.2.2.2.2.2.2.1)
      (fun σ hb ha σ' _ ha' ↦ growRound_congr_of_agreesOn K_seed
        ((growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
          (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
          hinv ha).2.2.2.2.2.2.2.2.1) ha')
    let E' (st' : StubState deg) := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st'.A st'.f σ}
    have hdecomp (T : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))) :
        μ.real (E ∩ T) = ∑ st' ∈ I, μ.real (E' st' ∩ T) := by
      rw [show E ∩ T = (⋃ st' ∈ I, E' st') ∩ T from congrArg (· ∩ T) hunion, Set.iUnion₂_inter]
      exact measureReal_biUnion_finset
        (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
          Set.inter_subset_left)
        (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
    let bad1 (st' : StubState deg) : Prop :=
      ¬ K_seed ≤ st'.Q_cur.length ∧ (st'.Q_cur.length : ℝ) < η'' * T_r
    have hbad_le : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) ≤
        Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
      let T_b1 := {σ | ¬ K_seed ≤ (st₁ σ).Q_cur.length ∧ ((st₁ σ).Q_cur.length : ℝ) < η'' * T_r}
      have hs1 : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) ≤
          ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ T_b1) :=
        Finset.sum_le_sum fun st' hst' ↦ by
          obtain ⟨hst'I, hb1⟩ := Finset.mem_filter.mp hst'
          have hsub : E' st' ∩ S ⊆ E' st' ∩ T_b1 := fun σ hσ ↦ by
            refine ⟨hσ.1, ?_⟩
            have h1 : st₁ σ = st' := (hI st' hst'I).2.2.2.2 σ hσ.1.1 hσ.1.2
            simpa [T_b1, bad1, h1] using hb1
          exact measureReal_mono hsub (measure_ne_top _ _)
      have hs2 : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ T_b1) ≤ μ.real (E ∩ T_b1) := by
        rw [hdecomp T_b1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ measureReal_nonneg
      exact (hs1.trans hs2).trans hstep1'
    have hgood_le : ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S) ≤
        (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
      have hterm : ∀ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S) ≤
          (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real (E' st') := fun st' hst' ↦ by
        obtain ⟨hst'I, hnb⟩ := Finset.mem_filter.mp hst'
        obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, -⟩ := hI st' hst'I
        have hσ₀_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hσ₀_bal).1).1).1
        obtain ⟨-, _, _, _, hcVs, _, hinv', _, _, _, hQn_nil'⟩ :=
          growRound_spec K_seed hσ₀_inv hinv hσ₀_agr
        have hV' : ∀ c, (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) + ((g * K_seed : ℕ) : ℝ) ≤
            δ_exp * (m : ℝ) := fun c ↦ by
          have hsub : (st₁ σ₀).V_seen.filter (·.1 = c) ⊆
              st.V_seen.filter (·.1 = c) ∪ ((st₁ σ₀).V_seen \ st.V_seen) := fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
          change #((st₁ σ₀).V_seen \ st.V_seen) ≤ K_seed at hcVs
          have hc1 : #((st₁ σ₀).V_seen.filter (·.1 = c)) ≤
              #(st.V_seen.filter (·.1 = c)) + K_seed :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hcVs _))
          have hc1r : (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st.V_seen.filter (·.1 = c)) + (K_seed : ℝ) := by exact_mod_cast hc1
          have hc_tot := hV c
          have hm_cast : (((g + 1) * K_seed : ℕ) : ℝ) =
              ((g * K_seed : ℕ) : ℝ) + (K_seed : ℝ) := by
            push_cast; ring
          linarith
        have hcond' : K_seed ≤ (st₁ σ₀).Q_cur.length ∨
            (η'' * T_r ≤ ((st₁ σ₀).Q_cur.length : ℝ) ∧ (st₁ σ₀).Q_next = []) := by
          by_cases hK' : K_seed ≤ (st₁ σ₀).Q_cur.length
          · exact .inl hK'
          · refine .inr ⟨?_, hQn_nil' hK'⟩
            dsimp only [bad1] at hnb
            push Not at hnb
            exact hnb (not_le.mp hK')
        have heq_S : E' (st₁ σ₀) ∩ S = E' (st₁ σ₀) ∩
            {σ | ¬ K_seed ≤ (growRounds K_seed g σ (st₁ σ₀)).Q_cur.length ∧
              ((growRounds K_seed g σ (st₁ σ₀)).Q_cur.length : ℝ) < η'' ^ g * (η'' * T_r)} := by
          ext σ; simp only [E', S, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine and_congr_right fun hσ ↦ ?_
          have h1 : st₁ σ = st₁ σ₀ := (hI (st₁ σ₀) hst'I).2.2.2.2 σ hσ.1 hσ.2
          rw [growRounds_succ]
          change ¬ K_seed ≤ (growRounds K_seed g σ (st₁ σ)).Q_cur.length ∧
              ((growRounds K_seed g σ (st₁ σ)).Q_cur.length : ℝ) < η'' ^ (g + 1) * T_r ↔ _
          rw [h1, show η'' ^ (g + 1) * T_r = η'' ^ g * (η'' * T_r) by rw [pow_succ']; ring]
        rw [heq_S]
        have hih := ih (η'' * T_r) (st₁ σ₀) (mul_nonneg (by linarith) hTr) hinv' hV' hcond'
        dsimp only at hih
        have hexp_le : Real.exp (-θ_g * (η' - η'') * (η'' * T_r)) ≤
            Real.exp (-θ_g * (η' - η'') * T_r) := by
          refine Real.exp_le_exp.mpr ?_
          have hTr_le : T_r ≤ η'' * T_r := le_mul_of_one_le_left hTr hη''1.le
          have hgap_nn : 0 ≤ θ_g * (η' - η'') := mul_nonneg hθg.le (sub_nonneg.mpr hη''_lt.le)
          nlinarith
        exact hih.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg _)) measureReal_nonneg)
      calc ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S)
          ≤ ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s),
              (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real (E' st') :=
            Finset.sum_le_sum hterm
        _ ≤ ∑ st' ∈ I, (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real (E' st') :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * ∑ st' ∈ I, μ.real (E' st') := by
            rw [← Finset.mul_sum]
        _ = (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
            have htot := hdecomp Set.univ
            simp only [Set.inter_univ] at htot; rw [htot]
    rw [hdecomp S, ← Finset.sum_filter_add_sum_filter_not I bad1 (fun st' ↦ μ.real (E' st' ∩ S))]
    calc ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) +
            ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S)
        ≤ Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E +
            (g : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E :=
          add_le_add hbad_le hgood_le
      _ = ((g + 1 : ℕ) : ℝ) * Real.exp (-θ_g * (η' - η'') * T_r) * μ.real E := by
          push_cast; ring

/-- Tail bound for `g + 1` rounds of `growRound` starting from queue size `≥ q_seed`. -/
theorem growRounds_succ_from_queue_tail_bound {d k m B_max : ℕ} [NeZero k]
    {deg : CompartmentVertex d k m → ℕ} {ν_sub : Measure ℕ} [IsProbabilityMeasure ν_sub]
    (hB_sub : ν_sub (Set.Ioi B_max) = 0)
    {θ δ_exp ε_A ε_coll η' θ_g : ℝ} (hη1 : 1 < η') (hη32 : η' ≤ 3 / 2)
    (hθg : 0 < θ_g) (hεc0 : 0 ≤ ε_coll)
    (hmgf_le : (1 - ε_coll) * ∫ j : ℕ, Real.exp (-θ_g * ((j : ℝ) - η')) ∂ν_sub +
      ε_coll * Real.exp (3 * θ_g) ≤ 1)
    (hdeg_sub : ∀ c S, S ⊆ compartmentFinset d k m c → (#S : ℝ) ≤ δ_exp * (m : ℝ) →
      ∑ x ∈ S, (deg x : ℝ) ≤ ε_A * (m : ℝ))
    (hp2 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      ∀ {g : ℕ → ℝ}, Antitone g →
        ∫ σ in {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ},
          g (stepOffspring deg σ A V_seen B_max h') ∂(compartmentModelMeasure deg) ≤
          (∫ j : ℕ, g j ∂ν_sub) * (compartmentModelMeasure deg).real
            {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (hp3 : ∀ (A : Finset (SimpleGraph.HalfEdge deg))
      (f : SimpleGraph.HalfEdge deg → SimpleGraph.HalfEdge deg)
      (V_seen : Finset (CompartmentVertex d k m)) (h' : SimpleGraph.HalfEdge deg),
      (∀ h ∈ A, f h ∈ A) → (∀ c, (#(A.filter (fun h ↦ h.1.1 = c)) : ℝ) ≤ ε_A * (m : ℝ)) →
      (∀ c, (#(V_seen.filter (fun x ↦ x.1 = c)) : ℝ) ≤ δ_exp * (m : ℝ)) →
      h' ∈ unexposedComp A h'.1.1 →
      (compartmentModelMeasure deg).real
          ({σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ} ∩
            {σ | σ h' = h' ∨ (σ h').1 ∈ V_seen}) ≤
        ε_coll * (compartmentModelMeasure deg).real
          {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn A f σ})
    (K_seed g q_seed : ℕ) (st : StubState deg) (hinv : StubInv st)
    (hq_seed : q_seed ≤ st.totalQueue)
    (hV : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (((g + 1) * K_seed : ℕ) : ℝ) ≤
      δ_exp * (m : ℝ)) :
    let η'' := (1 + η') / 2
    let μ := compartmentModelMeasure deg
    let E := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st.A st.f σ}
    μ.real (E ∩ {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ st).Q_cur.length ∧
        ((growRounds K_seed (g + 1) σ st).Q_cur.length : ℝ) < η'' ^ g * ((q_seed : ℝ) / 2)}) ≤
      ((g + 1 : ℕ) : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
  intro η'' μ E
  have hphi_ge : (q_seed : ℝ) ≤ phiIn η' st := by
    have hq_r : (q_seed : ℝ) ≤ (st.Q_cur.length : ℝ) + (st.Q_next.length : ℝ) := by
      have hqt := st.totalQueue_def
      exact_mod_cast hq_seed.trans_eq hqt
    have hcur_le : (st.Q_cur.length : ℝ) ≤ η' * (st.Q_cur.length : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) hη1.le
    dsimp only [phiIn]; linarith
  have hV1 : ∀ c, (#(st.V_seen.filter (·.1 = c)) : ℝ) + (K_seed : ℝ) ≤ δ_exp * (m : ℝ) :=
    fun c ↦ by
      have hg1 : (K_seed : ℝ) ≤ ((g + 1) * K_seed : ℕ) := by
        exact_mod_cast Nat.le_mul_of_pos_left K_seed (Nat.succ_pos g)
      linarith [hV c]
  have hstep1 := growRound_tail_bound hB_sub hη1 hη32 hθg hεc0 hmgf_le hdeg_sub hp2 hp3
    K_seed hinv hV1 (q_seed : ℝ) ((q_seed : ℝ) / 2) (.inr hphi_ge)
  dsimp only at hstep1
  have hη_gap_le : η' - η'' ≤ 1 := by dsimp [η'']; linarith
  have hstep1' : μ.real (E ∩ {σ | ¬ K_seed ≤ (growRound K_seed σ st).Q_cur.length ∧
        ((growRound K_seed σ st).Q_cur.length : ℝ) < (q_seed : ℝ) / 2}) ≤
      Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
    refine hstep1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) measureReal_nonneg)
    have hq2_nn : (0 : ℝ) ≤ (q_seed : ℝ) / 2 := by positivity
    nlinarith [mul_nonneg hθg.le hq2_nn]
  let st₁ := fun σ ↦ growRound K_seed σ st
  let S := {σ | ¬ K_seed ≤ (growRounds K_seed (g + 1) σ st).Q_cur.length ∧
    ((growRounds K_seed (g + 1) σ st).Q_cur.length : ℝ) < η'' ^ g * ((q_seed : ℝ) / 2)}
  obtain ⟨I, hI, hdisj, hunion⟩ := balSet_fiber_partition (deg := deg) (θ := θ)
    (A₀ := st.A) (f₀ := st.f) st₁
    (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
      hinv ha).1)
    (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
      hinv ha).2.2.2.2.2.2.2.1)
    (fun σ hb ha ↦ (growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
      (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
      hinv ha).2.2.2.2.2.2.2.2.1)
    (fun σ hb ha σ' _ ha' ↦ growRound_congr_of_agreesOn K_seed
      ((growRound_spec K_seed ((isAllowedPartialMatching_iff.mp
        (isMaximalAllowedMatching_iff.mp (isMacroBalancedMatching_iff.mp hb).1).1).1)
        hinv ha).2.2.2.2.2.2.2.2.1) ha')
  let E' (st' : StubState deg) := {σ | IsMacroBalancedMatching deg θ σ ∧ AgreesOn st'.A st'.f σ}
  have hdecomp (T : Set (Equiv.Perm (SimpleGraph.HalfEdge deg))) :
      μ.real (E ∩ T) = ∑ st' ∈ I, μ.real (E' st' ∩ T) := by
    rw [show E ∩ T = (⋃ st' ∈ I, E' st') ∩ T from congrArg (· ∩ T) hunion, Set.iUnion₂_inter]
    exact measureReal_biUnion_finset
      (fun s₁ hs₁ s₂ hs₂ hne ↦ (hdisj hs₁ hs₂ hne).mono Set.inter_subset_left
        Set.inter_subset_left)
      (fun _ _ ↦ .of_discrete) (fun _ _ ↦ measure_ne_top _ _)
  let bad1 (st' : StubState deg) : Prop :=
    ¬ K_seed ≤ st'.Q_cur.length ∧ (st'.Q_cur.length : ℝ) < (q_seed : ℝ) / 2
  have hbad_le : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) ≤
      Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
    let T_b1 := {σ | ¬ K_seed ≤ (st₁ σ).Q_cur.length ∧
      ((st₁ σ).Q_cur.length : ℝ) < (q_seed : ℝ) / 2}
    have hs1 : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) ≤
        ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ T_b1) :=
      Finset.sum_le_sum fun st' hst' ↦ by
        obtain ⟨hst'I, hb1⟩ := Finset.mem_filter.mp hst'
        refine measureReal_mono (fun σ hσ ↦ ⟨hσ.1, ?_⟩) (measure_ne_top _ _)
        simpa [T_b1, bad1, (hI st' hst'I).2.2.2.2 σ hσ.1.1 hσ.1.2] using hb1
    have hs2 : ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ T_b1) ≤ μ.real (E ∩ T_b1) := by
      rw [hdecomp T_b1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ measureReal_nonneg
    exact (hs1.trans hs2).trans hstep1'
  have hgood_le : ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S) ≤
      (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
    have hterm : ∀ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S) ≤
        (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real (E' st') :=
      fun st' hst' ↦ by
        obtain ⟨hst'I, hnb⟩ := Finset.mem_filter.mp hst'
        obtain ⟨⟨σ₀, hσ₀_bal, hσ₀_agr, rfl⟩, -, -, -, -⟩ := hI st' hst'I
        have hσ₀_inv := (isAllowedPartialMatching_iff.mp (isMaximalAllowedMatching_iff.mp
          (isMacroBalancedMatching_iff.mp hσ₀_bal).1).1).1
        obtain ⟨-, _, _, _, hcVs, _, hinv', _, _, _, hQn_nil'⟩ :=
          growRound_spec K_seed hσ₀_inv hinv hσ₀_agr
        have hV' : ∀ c, (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) + ((g * K_seed : ℕ) : ℝ) ≤
            δ_exp * (m : ℝ) := fun c ↦ by
          have hsub : (st₁ σ₀).V_seen.filter (·.1 = c) ⊆
              st.V_seen.filter (·.1 = c) ∪ ((st₁ σ₀).V_seen \ st.V_seen) := fun x hx ↦ by
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
          change #((st₁ σ₀).V_seen \ st.V_seen) ≤ K_seed at hcVs
          have hc1 : #((st₁ σ₀).V_seen.filter (·.1 = c)) ≤
              #(st.V_seen.filter (·.1 = c)) + K_seed :=
            (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
              (Nat.add_le_add_left hcVs _))
          have hc1r : (#((st₁ σ₀).V_seen.filter (·.1 = c)) : ℝ) ≤
              #(st.V_seen.filter (·.1 = c)) + (K_seed : ℝ) := by exact_mod_cast hc1
          have hc_tot := hV c
          have hm_cast : (((g + 1) * K_seed : ℕ) : ℝ) =
              ((g * K_seed : ℕ) : ℝ) + (K_seed : ℝ) := by push_cast; ring
          linarith
        have hcond' : K_seed ≤ (st₁ σ₀).Q_cur.length ∨
            ((q_seed : ℝ) / 2 ≤ ((st₁ σ₀).Q_cur.length : ℝ) ∧ (st₁ σ₀).Q_next = []) := by
          by_cases hK' : K_seed ≤ (st₁ σ₀).Q_cur.length
          · exact .inl hK'
          · refine .inr ⟨?_, hQn_nil' hK'⟩
            dsimp only [bad1] at hnb; push Not at hnb; exact hnb (not_le.mp hK')
        have heq_S : E' (st₁ σ₀) ∩ S = E' (st₁ σ₀) ∩
            {σ | ¬ K_seed ≤ (growRounds K_seed g σ (st₁ σ₀)).Q_cur.length ∧
              ((growRounds K_seed g σ (st₁ σ₀)).Q_cur.length : ℝ) <
                η'' ^ g * ((q_seed : ℝ) / 2)} := by
          ext σ; simp only [E', S, Set.mem_inter_iff, Set.mem_ofPred_eq]
          refine and_congr_right fun hσ ↦ ?_
          have h1 : st₁ σ = st₁ σ₀ := (hI (st₁ σ₀) hst'I).2.2.2.2 σ hσ.1 hσ.2
          rw [growRounds_succ]
          change ¬ K_seed ≤ (growRounds K_seed g σ (st₁ σ)).Q_cur.length ∧
              ((growRounds K_seed g σ (st₁ σ)).Q_cur.length : ℝ) <
                η'' ^ g * ((q_seed : ℝ) / 2) ↔ _
          rw [h1]
        rw [heq_S]
        exact growRounds_tail_bound hB_sub hη1 hη32 hθg hεc0 hmgf_le hdeg_sub hp2 hp3
          K_seed g ((q_seed : ℝ) / 2) (st₁ σ₀) (by positivity) hinv' hV' hcond'
    calc ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S)
        ≤ ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s),
            (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real (E' st') :=
          Finset.sum_le_sum hterm
      _ ≤ ∑ st' ∈ I,
            (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real (E' st') :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
            positivity
      _ = (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * ∑ st' ∈ I,
            μ.real (E' st') := by rw [← Finset.mul_sum]
      _ = (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
          have htot := hdecomp Set.univ
          simp only [Set.inter_univ] at htot; rw [htot]
  rw [hdecomp S, ← Finset.sum_filter_add_sum_filter_not I bad1 (fun st' ↦ μ.real (E' st' ∩ S))]
  calc ∑ st' ∈ I.filter bad1, μ.real (E' st' ∩ S) +
          ∑ st' ∈ I.filter (fun s ↦ ¬ bad1 s), μ.real (E' st' ∩ S)
      ≤ Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E +
          (g : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E :=
        add_le_add hbad_le hgood_le
    _ = ((g + 1 : ℕ) : ℝ) * Real.exp (-θ_g * (η' - η'') * ((q_seed : ℝ) / 2)) * μ.real E := by
        push_cast; ring

end GrowRoundProb

end Papers.arxiv_2108_04112
