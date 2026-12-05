module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, "Spread of
   Infection over P.A. random graphs with edge insertion", arXiv:2103.16708v1,
   https://arxiv.org/abs/2103.16708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16708.GraphProperties
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bootstrap Percolation Monotonicity, Slowdown, and Main Outbreak Theorems

Formalizes the final steps of Section 3 (`bootstrap.tex:25-39,
309-319`) and the main outbreak theorems of Section 1 (`intro_nova.tex:106-126`,
Theorem 2', Theorem 2) of Alves and Ribeiro (`arXiv:2103.16708v1`):

1. Monotonicity of `bpLaw V a` in `a : ℝ` for both the stabilized infected proportion and the
   3-round outbreak hitting time (`bootstrap.tex:32-37`).
2. Existence of a monotone slowdown `a' ≤ a` tending to `+∞` and satisfying condition `(L)`
   (`bootstrap.tex:25-39`).
3. Round-0 star-neighbor multiplicative Chernoff lower bound (`bootstrap.tex:309-319`).
4. The main theorems `thm_tau_and_bootstrap`, `thm_tau` (Theorem 2'), and `thm_bootstrap`
   (Theorem 2) with a shared constant `c > 0` independent of `(a_t)`.

## Main declarations

- `Papers.arxiv_2103_16708.bpLaw_mono_final`,
  `Papers.arxiv_2103_16708.bpLaw_mono_outbreakTime`: monotonicity in `a`.
- `Papers.arxiv_2103_16708.exists_monotone_condL_slowdown`: monotone `(L)` slowdown.
- `Papers.arxiv_2103_16708.bpLaw_star_neighbors_ge_of_outbreakGraph`: round-0 star Chernoff.
- `Papers.arxiv_2103_16708.thm_tau_and_bootstrap`, `Papers.arxiv_2103_16708.thm_tau`,
  `Papers.arxiv_2103_16708.thm_bootstrap`: main outbreak theorems.

## Source correspondence

- `bootstrap.tex:32-37`: `bpLaw_mono_final`, `bpLaw_mono_outbreakTime`.
- `bootstrap.tex:25-39`: `exists_monotone_condL_slowdown`.
- `bootstrap.tex:309-319`: `bpLaw_star_neighbors_ge_of_outbreakGraph`.
- `intro_nova.tex:106-126` (Theorem 2', Theorem 2), `bootstrap.tex:292-320`:
  `thm_tau_and_bootstrap`, `thm_tau`, `thm_bootstrap`.
-/

public section

noncomputable section

open Asymptotics Filter Finset MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_16708

/-! ### 1. Monotonicity of bootstrap percolation in `a` -/

private lemma bpEdgeCount_mono_seed (G : Graph ℕ ℕ) (E : Finset ℕ) {J₁ J₂ : Finset ℕ}
    (hJ : J₁ ⊆ J₂) (v : ℕ) : bpEdgeCount G E J₁ v ≤ bpEdgeCount G E J₂ v := by
  classical
  rw [bpEdgeCount_eq_card_filter, bpEdgeCount_eq_card_filter]
  refine Finset.card_le_card fun e he ↦ ?_
  rw [Finset.mem_filter] at he ⊢
  exact ⟨he.1, let ⟨u, hu, hlk⟩ := he.2; ⟨u, hJ hu, hlk⟩⟩

private lemma bpStep_mono_seed (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) {J₁ J₂ : Finset ℕ}
    (hJ : J₁ ⊆ J₂) : bpStep G V E r J₁ ⊆ bpStep G V E r J₂ := by
  intro v hv
  rw [mem_bpStep] at hv ⊢
  rcases hv with hv1 | ⟨hvV, hdeg⟩
  · exact Or.inl (hJ hv1)
  · exact Or.inr ⟨hvV, hdeg.trans (bpEdgeCount_mono_seed G E hJ v)⟩

private lemma bpOutbreakTime_anti_seed (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (c : ℝ)
    {I₁ I₂ : Finset ℕ} (hI : I₁ ⊆ I₂) :
    bpOutbreakTime G V E r c I₂ ≤ bpOutbreakTime G V E r c I₁ := by
  rw [bpOutbreakTime_def, bpOutbreakTime_def]
  refine sInf_le_sInf ?_
  rintro x ⟨s, hs, rfl⟩
  refine ⟨s, ?_, rfl⟩
  change c * (#V : ℝ) ≤ (#(bpIter G V E r I₁ s) : ℝ) at hs
  have hcard : (#(bpIter G V E r I₁ s) : ℝ) ≤ (#(bpIter G V E r I₂ s) : ℝ) := by
    exact_mod_cast Finset.card_le_card (bpIter_mono_seed hI s)
  exact hs.trans hcard

private lemma bpSeed_mono {V : Finset ℕ} {η₁ η₂ : V → Bool}
    (hη : ∀ v : V, η₁ v = true → η₂ v = true) : bpSeed η₁ ⊆ bpSeed η₂ := by
  intro v hv
  rw [mem_bpSeed] at hv ⊢
  exact let ⟨hvV, h1⟩ := hv; ⟨hvV, hη ⟨v, hvV⟩ h1⟩

private def uniformUnitMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma isProbabilityMeasure_uniformUnitMeasure :
    IsProbabilityMeasure uniformUnitMeasure := by
  refine ⟨?_⟩
  rw [uniformUnitMeasure, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private lemma map_ite_le_uniformUnitMeasure (p : unitInterval) :
    uniformUnitMeasure.map (fun x : ℝ ↦ @ite Bool (x ≤ (p : ℝ)) (Classical.propDecidable _)
      true false) = ProbabilityTheory.bernoulliMeasure true false p := by
  classical
  let φ : ℝ → Bool := fun x ↦ if x ≤ (p : ℝ) then true else false
  have hφ_meas : Measurable φ :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  refine Measure.ext_of_singleton fun b ↦ ?_
  rw [Measure.map_apply hφ_meas (measurableSet_singleton b),
    ProbabilityTheory.bernoulliMeasure_apply p (measurableSet_singleton b)]
  have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
  have hp1 : (p : ℝ) ≤ 1 := unitInterval.le_one p
  cases b
  · have hpre : φ ⁻¹' {false} = Set.Ioi (p : ℝ) := by
      ext x
      rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioi, ← not_le]
      by_cases h : x ≤ (p : ℝ) <;> simp [φ, h]
    rw [hpre, uniformUnitMeasure, Measure.restrict_apply measurableSet_Ioi]
    have hinter : Set.Ioi (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc (p : ℝ) 1 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
      exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hp0.trans h1.le, h2⟩⟩
    rw [hinter, Real.volume_Ioc, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext (by simp [unitInterval.coe_symm_eq]))
  · have hpre : φ ⁻¹' {true} = Set.Iic (p : ℝ) := by
      ext x
      by_cases h : x ≤ (p : ℝ) <;> simp [φ, h]
    rw [hpre, uniformUnitMeasure, Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (p : ℝ) ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) (p : ℝ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans hp1⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero, ENNReal.ofReal_eq_coe_nnreal hp0]
    exact congrArg ((↑) : ℝ≥0 → ℝ≥0∞) (Subtype.ext rfl)

private lemma bpLaw_real_mono_event (V : Finset ℕ) {a a' : ℝ} (ha : a ≤ a')
    {E : Set (V → Bool)}
    (hE_mono : ∀ ⦃η₁ η₂ : V → Bool⦄, (∀ v : V, η₁ v = true → η₂ v = true) → η₁ ∈ E → η₂ ∈ E) :
    (bpLaw V a).real E ≤ (bpLaw V a').real E := by
  classical
  by_cases hV : 0 < #V
  · let : IsProbabilityMeasure uniformUnitMeasure := isProbabilityMeasure_uniformUnitMeasure
    let φ : unitInterval → ℝ → Bool := fun p x ↦ if x ≤ (p : ℝ) then true else false
    have hφ_meas : ∀ p : unitInterval, Measurable (φ p) := fun p ↦
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    let Φ : unitInterval → (V → ℝ) → (V → Bool) := fun p x v ↦ φ p (x v)
    have hΦ_meas : ∀ p : unitInterval, Measurable (Φ p) := fun p ↦
      measurable_pi_iff.mpr fun v ↦ (hφ_meas p).comp (measurable_pi_apply v)
    let μ : Measure (V → ℝ) := Measure.pi fun _ : V ↦ uniformUnitMeasure
    have hmap : ∀ p : unitInterval,
        Measure.map (Φ p) μ =
          Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false p :=
      fun p ↦ by
        have hsf : ∀ _ : V, SigmaFinite (Measure.map (φ p) uniformUnitMeasure) := fun _ ↦ by
          rw [map_ite_le_uniformUnitMeasure p]; infer_instance
        rw [Measure.pi_map_pi (fun _ ↦ (hφ_meas p).aemeasurable)]
        congr 1; funext _; exact map_ite_le_uniformUnitMeasure p
    rw [bpLaw_eq_pi hV a, bpLaw_eq_pi hV a', ← hmap (bpProb V a), ← hmap (bpProb V a'),
      measureReal_def, measureReal_def,
      Measure.map_apply (hΦ_meas (bpProb V a)) MeasurableSet.of_discrete,
      Measure.map_apply (hΦ_meas (bpProb V a')) MeasurableSet.of_discrete]
    refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun x hx ↦ ?_)
    rw [Set.mem_preimage] at hx ⊢
    refine hE_mono (fun v hv ↦ ?_) hx
    dsimp only [Φ, φ] at hv ⊢
    by_cases h1 : x v ≤ (bpProb V a : ℝ)
    · have h2 : x v ≤ (bpProb V a' : ℝ) := h1.trans (bpProb_mono ha)
      simp [h2]
    · simp [h1] at hv
  · rw [bpLaw_def, bpLaw_def]; simp only [hV, ↓reduceIte, le_rfl]

/-- Monotonicity of the stabilized infected fraction under `bpLaw` with respect to `a`. -/
theorem bpLaw_mono_final (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (c : ℝ) {a a' : ℝ}
    (ha : a ≤ a') :
    (bpLaw V a).real {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)} ≤
      (bpLaw V a').real {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)} :=
  bpLaw_real_mono_event V ha fun _ _ hη hmem ↦ by
    change c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed _)) : ℝ) at hmem ⊢
    exact hmem.trans (Nat.cast_le.mpr (Finset.card_le_card (bpFinal_mono_seed (bpSeed_mono hη))))

/-- Monotonicity of the 3-round outbreak probability under `bpLaw` with respect to `a`. -/
theorem bpLaw_mono_outbreakTime (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (c : ℝ) {a a' : ℝ}
    (ha : a ≤ a') :
    (bpLaw V a).real {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)} ≤
      (bpLaw V a').real {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)} :=
  bpLaw_real_mono_event V ha fun _ _ hη hmem ↦ by
    change bpOutbreakTime G V E r c (bpSeed _) ≤ (3 : ℕ∞) at hmem ⊢
    exact (bpOutbreakTime_anti_seed G V E r c (bpSeed_mono hη)).trans hmem

/-! ### 2. Monotone `(L)` slowdown construction -/

/-- For any `a : ℕ → ℝ` diverging to `+∞`, there exists a monotone slowdown `a' ≤ a` diverging
to `+∞` that satisfies condition `(L)`. -/
theorem exists_monotone_condL_slowdown {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ a' : ℕ → ℝ, Monotone a' ∧ Tendsto a' atTop atTop ∧
      (∀ᶠ t : ℕ in atTop, a' t ≤ a t) ∧ SatisfiesCondL f a' := by
  classical
  have hlog_lim : Tendsto (fun t : ℕ ↦ f (t : ℝ) * Real.log (t : ℝ)) atTop (𝓝 0) :=
    (tendsto_mul_log_nhds_zero hγ0 hγ1 hf hS).comp tendsto_natCast_atTop_atTop
  have htf_top : Tendsto (fun t : ℕ ↦ (t : ℝ) * f (t : ℝ)) atTop atTop :=
    ((tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop).congr
      fun _ ↦ mul_comm _ _
  have hN₀ : ∀ k : ℕ, ∃ N₀ : ℕ, 2 ≤ k → ∀ t : ℕ, N₀ ≤ t →
      (k : ℝ) ≤ a t ∧ k ≤ t ∧ f (t : ℝ) * Real.log (t : ℝ) ≤ f (k : ℝ) * Real.log (k : ℝ) ∧
        (k : ℝ) ≤ (t : ℝ) * f (t : ℝ) * (f (k : ℝ) * Real.log (k : ℝ)) := by
    intro k
    by_cases hk : 2 ≤ k
    · have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
      have hfk_pos : 0 < f (k : ℝ) * Real.log (k : ℝ) :=
        mul_pos (hf.pos_of_one_le hk1.le) (Real.log_pos hk1)
      have hev : ∀ᶠ t : ℕ in atTop, (k : ℝ) ≤ a t ∧ k ≤ t ∧
          f (t : ℝ) * Real.log (t : ℝ) ≤ f (k : ℝ) * Real.log (k : ℝ) ∧
          (k : ℝ) ≤ (t : ℝ) * f (t : ℝ) * (f (k : ℝ) * Real.log (k : ℝ)) :=
        (ha.eventually_ge_atTop (k : ℝ)).and ((eventually_ge_atTop k).and
          ((hlog_lim.eventually ((gt_mem_nhds hfk_pos).mono fun _ h ↦ h.le)).and
            ((htf_top.atTop_mul_const hfk_pos).eventually_ge_atTop (k : ℝ))))
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
      exact ⟨N₀, fun _ ↦ hN₀⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose N₀ hN₀_spec using hN₀
  let N : ℕ → ℕ := Nat.rec (motive := fun _ ↦ ℕ) 0 fun k nk ↦ max (nk + 1) (N₀ (k + 1))
  have hN_zero : N 0 = 0 := rfl
  have hN_step : ∀ k : ℕ, N k < N (k + 1) := fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ hN_step
  have hN_id : ∀ k : ℕ, k ≤ N k := hN_strict.id_le
  have hN_ge_N₀ : ∀ k : ℕ, 1 ≤ k → N₀ k ≤ N k := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact le_max_right _ _
  let S : ℕ → Finset ℕ := fun t ↦
    @Finset.filter ℕ (fun k ↦ N k ≤ t) (fun k ↦ Nat.decLe (N k) t) (Finset.range (t + 1))
  have hS_ne : ∀ t : ℕ, (S t).Nonempty := fun t ↦
    ⟨0, by
      dsimp only [S]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.succ_pos t), hN_zero.symm ▸ Nat.zero_le t⟩⟩
  let idx : ℕ → ℕ := fun t ↦ (S t).max' (hS_ne t)
  have hidx_mem : ∀ t : ℕ, idx t ∈ S t := fun t ↦ Finset.max'_mem (S t) (hS_ne t)
  have hidx_N : ∀ t : ℕ, N (idx t) ≤ t := fun t ↦ by
    have h := hidx_mem t
    dsimp only [S] at h
    exact (Finset.mem_filter.mp h).2
  have hidx_ge : ∀ {k t : ℕ}, N k ≤ t → k ≤ idx t := fun {k t} hkt ↦
    Finset.le_max' (S t) k (by
      dsimp only [S]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hN_id k).trans hkt)), hkt⟩)
  have hidx_mono : Monotone idx := fun t₁ t₂ h12 ↦
    hidx_ge ((hidx_N t₁).trans h12)
  let a' : ℕ → ℝ := fun t ↦ max 1 (idx t : ℝ)
  have ha'_mono : Monotone a' := fun _ _ h ↦ max_le_max le_rfl (Nat.cast_le.mpr (hidx_mono h))
  have ha'_top : Tendsto a' atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨k, hk⟩ := exists_nat_ge M
    refine ⟨N k, fun t ht ↦ ?_⟩
    exact hk.trans ((Nat.cast_le.mpr (hidx_ge ht)).trans (le_max_right _ _))
  have hev_all : ∀ t : ℕ, N 2 ≤ t →
      a' t ≤ a t ∧ (1 ≤ a' t ∧ a' t ≤ (t : ℝ)) ∧
        f (t : ℝ) * Real.log (t : ℝ) ≤ f (a' t) * Real.log (a' t) ∧
        a' t ≤ (t : ℝ) * f (t : ℝ) * f (a' t) * Real.log (a' t) := fun t ht ↦ by
    have hidx2 : 2 ≤ idx t := hidx_ge ht
    have ha'_eq : a' t = (idx t : ℝ) := max_eq_right (by exact_mod_cast (by omega : 1 ≤ idx t))
    have ht_ge : N₀ (idx t) ≤ t := (hN_ge_N₀ (idx t) (by omega)).trans (hidx_N t)
    obtain ⟨h1, h2, h3, h4⟩ := hN₀_spec (idx t) hidx2 t ht_ge
    refine ⟨ha'_eq ▸ h1, ⟨le_max_left 1 _, ha'_eq ▸ (by exact_mod_cast h2)⟩, ha'_eq ▸ h3, ?_⟩
    rw [ha'_eq, mul_assoc ((t : ℝ) * f (t : ℝ))]
    exact h4
  refine ⟨a', ha'_mono, ha'_top,
    eventually_atTop.mpr ⟨N 2, fun t ht ↦ (hev_all t ht).1⟩, satisfiesCondL_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · exact tendsto_atTop_mono' atTop
      (eventually_atTop.mpr ⟨N 2, fun t ht ↦ (hev_all t ht).2.2.2⟩) ha'_top
  · exact eventually_atTop.mpr ⟨N 2, fun t ht ↦ (hev_all t ht).2.1⟩
  · exact eventually_atTop.mpr ⟨N 2, fun t ht ↦ (hev_all t ht).2.2.1⟩

/-! ### 3. Round-0 star-neighbor Chernoff bound -/

/-- Round-0 multiplicative Chernoff lower bound for the number of infected neighbors of the star
`vStar` in `bpLaw V a`. -/
theorem bpLaw_star_neighbors_ge_of_outbreakGraph {G : Graph ℕ ℕ} {V E : Finset ℕ}
    (hE : ∀ e x y, G.IsLink e x y → e ∈ E) {vStar : ℕ} (hvStar : vStar ∈ V) (r : ℕ) (a : ℝ)
    (N₀ : Finset ℕ) (hN₀ : N₀ = @Finset.filter ℕ (fun u ↦ G.Adj vStar u) (Classical.decPred _) V)
    (hmu : (2 * (r : ℝ)) ≤ (#N₀ : ℝ) * (bpProb V a : ℝ)) :
    1 - Real.exp (-((#N₀ : ℝ) * (bpProb V a : ℝ)) / 8) ≤
      (bpLaw V a).real {η : V → Bool | r ≤ bpEdgeCount G E (bpSeed η) vStar} := by
  classical
  have hV : 0 < #V := Finset.card_pos.mpr ⟨vStar, hvStar⟩
  let μ : Measure (V → Bool) := bpLaw V a
  have hμ_eq :
      μ = Measure.pi fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (bpProb V a) :=
    bpLaw_eq_pi hV a
  let ind : Bool → ℝ := fun b ↦ if b = true then 1 else 0
  let X : V → (V → Bool) → ℝ := fun u η ↦ ind (η u)
  have hX_indep : iIndepFun X μ := by
    rw [hμ_eq]
    exact ProbabilityTheory.iIndepFun_pi fun _ ↦ (Measurable.of_discrete (f := ind)).aemeasurable
  have hX_meas : ∀ u : V, AEMeasurable (X u) μ := fun u ↦
    ((Measurable.of_discrete (f := ind)).comp (measurable_pi_apply u)).aemeasurable
  have hX_01 : ∀ u : V, ∀ᵐ η ∂μ, X u η ∈ Set.Icc (0 : ℝ) 1 := fun u ↦
    ae_of_all _ fun η ↦ by dsimp only [X, ind]; split_ifs <;> norm_num
  have hX_int : ∀ u : V, ∫ η, X u η ∂μ = (bpProb V a : ℝ) := fun u ↦ by
    have hmp := measurePreserving_eval
      (fun _ : V ↦ ProbabilityTheory.bernoulliMeasure true false (bpProb V a)) u
    have heq : ∫ b, ind b ∂ProbabilityTheory.bernoulliMeasure true false (bpProb V a) =
        ∫ η, X u η ∂μ := by
      rw [← hmp.map_eq, integral_map hmp.aemeasurable
        (Measurable.of_discrete (f := ind)).aestronglyMeasurable, hμ_eq]
    rw [← heq, ProbabilityTheory.integral_bernoulliMeasure]
    simp [ind]
  let s : Finset V := Finset.univ.filter (fun u : V ↦ u.1 ∈ N₀)
  have hs_card : #s = #N₀ := by
    have himg : s.image Subtype.val = N₀ := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, s]
      refine ⟨fun ⟨v, hv, heq⟩ ↦ heq ▸ hv, fun hu ↦ ?_⟩
      have hu' := hu
      rw [hN₀] at hu'
      exact ⟨⟨u, (Finset.mem_filter.mp hu').1⟩, hu, rfl⟩
    rw [← himg, Finset.card_image_of_injective s Subtype.val_injective]
  have hsum_int : ∑ u ∈ s, ∫ η, X u η ∂μ = (#N₀ : ℝ) * (bpProb V a : ℝ) := by
    simp [hX_int, hs_card]
  have hchernoff := hX_indep.measureReal_sum_le_one_sub_mul_le_exp (s := s) (δ := 1 / 2)
    (fun u _ ↦ hX_meas u) (fun u _ ↦ hX_01 u) (by norm_num)
  rw [hsum_int] at hchernoff
  have hdet_le : ∀ η : V → Bool, ∑ u ∈ s, X u η ≤ (bpEdgeCount G E (bpSeed η) vStar : ℝ) := by
    intro η
    let A : Finset V := s.filter (fun u : V ↦ η u = true)
    have hsum_A : ∑ u ∈ s, X u η = (#A : ℝ) := by
      rw [← Finset.sum_filter (p := fun u ↦ η u = true)]
      change ∑ _u ∈ A, (1 : ℝ) = (#A : ℝ)
      simp
    rw [hsum_A, bpEdgeCount_eq_card_filter]
    norm_cast
    let B : Finset ℕ := E.filter (fun e ↦ ∃ w ∈ bpSeed η, G.IsLink e vStar w)
    have hex_edge : ∀ u : V, u ∈ A → ∃ e : ℕ, G.IsLink e vStar u.1 := fun u hu ↦ by
      have huN : u.1 ∈ N₀ := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
      rw [hN₀] at huN
      exact (Finset.mem_filter.mp huN).2
    let fE : V → ℕ := fun u ↦ if h : u ∈ A then Classical.choose (hex_edge u h) else 0
    have hfE_spec : ∀ u ∈ A, G.IsLink (fE u) vStar u.1 := fun u hu ↦ by
      dsimp only [fE]
      rw [dite_eq_left hu]
      exact Classical.choose_spec (hex_edge u hu)
    refine Finset.card_le_card_of_injOn fE (fun u hu ↦ ?_) (fun u₁ h₁ u₂ h₂ heq ↦ ?_)
    · have hlk : G.IsLink (fE u) vStar u.1 := hfE_spec u hu
      have hu_seed : u.1 ∈ bpSeed η :=
        mem_bpSeed η |>.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hE _ _ _ hlk, u.1, hu_seed, hlk⟩)
    · have hlk₁ : G.IsLink (fE u₁) vStar u₁.1 := hfE_spec u₁ h₁
      have hlk₂ : G.IsLink (fE u₁) vStar u₂.1 := heq ▸ hfE_spec u₂ h₂
      rcases G.eq_or_eq_of_isLink_of_isLink hlk₁.symm hlk₂ with h | h
      · have hlk₁' : G.IsLink (fE u₁) vStar vStar := h ▸ hlk₁
        rcases G.eq_or_eq_of_isLink_of_isLink hlk₂.symm hlk₁' with h' | h'
        · exact Subtype.ext (h.trans h'.symm)
        · exact Subtype.ext (h.trans h'.symm)
      · exact Subtype.ext h
  let Good : Set (V → Bool) := {η : V → Bool | r ≤ bpEdgeCount G E (bpSeed η) vStar}
  have hcompl_sub : Goodᶜ ⊆
      {η : V → Bool | ∑ u ∈ s, X u η ≤ (1 - (1 / 2 : ℝ)) * ((#N₀ : ℝ) * (bpProb V a : ℝ))} := by
    intro η hη
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Good] at hη ⊢
    have hlt : (bpEdgeCount G E (bpSeed η) vStar : ℝ) < (r : ℝ) := by exact_mod_cast hη
    exact (hdet_le η).trans (by linarith)
  have hcompl_eq : μ.real Goodᶜ = 1 - μ.real Good := by
    rw [measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  have hbound := (measureReal_mono hcompl_sub).trans hchernoff
  rw [hcompl_eq] at hbound
  have hexp_eq : -((#N₀ : ℝ) * (bpProb V a : ℝ)) * (1 / 2 : ℝ) ^ 2 / 2 =
      -((#N₀ : ℝ) * (bpProb V a : ℝ)) / 8 := by ring
  rw [hexp_eq] at hbound
  change 1 - Real.exp (-((#N₀ : ℝ) * (bpProb V a : ℝ)) / 8) ≤ μ.real Good
  linarith

/-! ### 4. Three-round outbreak cascade and main theorems -/

private lemma bpIter_mono_round (G : Graph ℕ ℕ) (V E : Finset ℕ) (r : ℕ) (I₀ : Finset ℕ)
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) : bpIter G V E r I₀ s₁ ⊆ bpIter G V E r I₀ s₂ := by
  induction s₂, hs using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ k _ ih =>
    intro v hv
    rw [bpIter_succ, mem_bpStep]
    exact Or.inl (ih hv)

private lemma bpOutbreakTime_le_three_and_bpFinal_ge_of_star {G : Graph ℕ ℕ} {V E : Finset ℕ}
    {r : ℕ} {c : ℝ} {vStar : ℕ} (hvStar : vStar ∈ V) {H S : Finset ℕ} (hH : H ⊆ V)
    (hH_links : ∀ v ∈ H, r ≤ bpEdgeCount G E {vStar} v) (hS : S ⊆ V)
    (hS_card : c * (#V : ℝ) ≤ (#S : ℝ)) (hS_links : ∀ v ∈ S, r ≤ bpEdgeCount G E H v)
    {I₀ : Finset ℕ} (hI₀ : r ≤ bpEdgeCount G E I₀ vStar) :
    bpOutbreakTime G V E r c I₀ ≤ (3 : ℕ∞) ∧
      (3 ≤ #V → c * (#V : ℝ) ≤ (#(bpFinal G V E r I₀) : ℝ)) := by
  have hv_iter1 : {vStar} ⊆ bpIter G V E r I₀ 1 := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    rw [bpIter_succ, bpIter_zero, mem_bpStep]
    exact Or.inr ⟨hvStar, hI₀⟩
  have hH_iter2 : H ⊆ bpIter G V E r I₀ 2 := by
    intro v hv
    rw [bpIter_succ, mem_bpStep]
    exact Or.inr ⟨hH hv, (hH_links v hv).trans (bpEdgeCount_mono_seed G E hv_iter1 v)⟩
  have hS_iter3 : S ⊆ bpIter G V E r I₀ 3 := by
    intro v hv
    rw [bpIter_succ, mem_bpStep]
    exact Or.inr ⟨hS hv, (hS_links v hv).trans (bpEdgeCount_mono_seed G E hH_iter2 v)⟩
  have hcard3 : c * (#V : ℝ) ≤ (#(bpIter G V E r I₀ 3) : ℝ) :=
    hS_card.trans (by exact_mod_cast Finset.card_le_card hS_iter3)
  refine ⟨?_, fun hV3 ↦ ?_⟩
  · rw [bpOutbreakTime_def]
    exact sInf_le ⟨3, hcard3, rfl⟩
  · rw [bpFinal_def]
    exact hcard3.trans (by exact_mod_cast Finset.card_le_card (bpIter_mono_round G V E r I₀ hV3))

/-- Joint outbreak theorem: for every `f ∈ RES(-γ)` (`0 ≤ γ < 1`) satisfying `(S)` and every
threshold `r ≥ 2`, there exists a constant `c > 0` (depending only on `f`, `γ`, `r`) such that for
every rate sequence `a t → +∞`, an a.a.s. graph family `𝒢_t` experiences a 3-round infection
outbreak of size at least `c |V|` with probability tending to `1` uniformly over `G ∈ 𝒢_t`. -/
theorem thm_tau_and_bootstrap {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a : ℕ → ℝ), Tendsto a atTop atTop →
        ∃ (𝒢 : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → Prop),
          Tendsto (fun t : ℕ ↦ (paLaw f).real
            {ω | 𝒢 t (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)})
            atTop (𝓝 1) ∧
          (∃ lb : ℕ → ℝ, Tendsto lb atTop (𝓝 1) ∧
            ∀ t : ℕ, ∀ (G : Graph ℕ ℕ) (V E : Finset ℕ), 𝒢 t G V E →
              lb t ≤ (bpLaw V (a t)).real
                {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)}) ∧
          (∃ lb : ℕ → ℝ, Tendsto lb atTop (𝓝 1) ∧
            ∀ t : ℕ, ∀ (G : Graph ℕ ℕ) (V E : Finset ℕ), 𝒢 t G V E →
              lb t ≤ (bpLaw V (a t)).real
                {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)}) := by
  classical
  have hf_edge : IsEdgeStepFn f := (inRES_iff.mp hf).1
  have hf_anti : AntitoneOn f (Set.Ici 1) := (decreasesTo_iff.mp (inRES_iff.mp hf).2.1).1
  have hf_rv : IsRegularlyVarying f (-γ) := (inRES_iff.mp hf).2.2
  obtain ⟨C₁, C₂, hC₁, hC₂, hC_bnd⟩ := phi_linear_bounds_of_satisfiesCondS hf_edge hS
  have hC₁₂ : C₁ ≤ C₂ := by
    have h1 := hC_bnd 1 le_rfl
    rw [phi_one] at h1
    simp only [Nat.cast_one, mul_one] at h1
    linarith
  obtain ⟨ζ₀, hζ₀, κ₀, hκ₀, hP_all⟩ :=
    exists_all_times_outbreak_family hγ0 hγ1 hf hS hC₁ hC₁₂ hC_bnd r hr
  let c : ℝ := ζ₀ * 8 * (1 - γ) / 15
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  refine ⟨c, hc_pos, fun a ha_top ↦ ?_⟩
  obtain ⟨a', ha'_mono, ha'_top, ha'_le, ha'L⟩ :=
    exists_monotone_condL_slowdown hγ0 hγ1 hf hS ha_top
  let 𝒢 : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → Prop :=
    outbreakGraphs f γ C₁ C₂ r a' ζ₀ κ₀
  have h𝒢_prob := hP_all ha'_top ha'L
  let D : ℕ := 2 * (r + 1) ^ 2
  have hD_pos : 0 < D := by positivity
  let m : ℕ → ℕ := fun t ↦ t / D
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨D * b, fun t ht ↦ (Nat.le_div_iff_mul_le hD_pos).mpr (by simpa [mul_comm] using ht)⟩
  let K_H : ℝ := 6 * (((r : ℝ) + 1) ^ 2) * C₂ / (C₁ * (1 - γ))
  have hKH_pos : 0 < K_H := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    dsimp only [K_H]; positivity
  let c_D : ℝ := (D : ℝ) / 2 * (2 * (D : ℝ)) ^ (-γ)
  have hcD_pos : 0 < c_D := by dsimp only [c_D]; positivity
  let mu₁ : ℕ → ℝ := fun t ↦
    (κ₀ * K_H * c_D) * ((m t : ℝ) * f (m t : ℝ) * f (a' (m t)) * Real.log (a' (m t)))
  let mu₂ : ℕ → ℝ := fun t ↦
    (κ₀ * 8 * (1 - γ) / 15 * K_H) * (a' (m t) * f (a' (m t)) * Real.log (a' (m t)))
  let mu_lb : ℕ → ℝ := fun t ↦ min (mu₁ t) (mu₂ t)
  have hmu₁_top : Tendsto mu₁ atTop atTop :=
    ((satisfiesCondL_iff.mp ha'L).1.comp hm_top).const_mul_atTop (by positivity)
  have hxfl_top : Tendsto (fun x : ℝ ↦ x * f x * Real.log x) atTop atTop := by
    have hfx_top : Tendsto (fun x : ℝ ↦ x * f x) atTop atTop :=
      (tendsto_mul_self_atTop hγ1 hf).congr fun _ ↦ mul_comm _ _
    refine tendsto_atTop_mono' atTop ?_ hfx_top
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with x hx
    have h1x : 1 ≤ x := (Real.one_le_exp zero_le_one).trans hx
    have hlog1 : 1 ≤ Real.log x := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hx
    have hx_nn : 0 ≤ x * f x := mul_nonneg (zero_le_one.trans h1x) (hf_edge.nonneg h1x)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog1 hx_nn
  have hmu₂_top : Tendsto mu₂ atTop atTop :=
    (hxfl_top.comp (ha'_top.comp hm_top)).const_mul_atTop
      (by have : 0 < 1 - γ := sub_pos.mpr hγ1; positivity)
  have hmu_top : Tendsto mu_lb atTop atTop := tendsto_atTop_atTop.mpr fun B ↦ by
    obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hmu₁_top.eventually_ge_atTop B)
    obtain ⟨t₂, ht₂⟩ := eventually_atTop.mp (hmu₂_top.eventually_ge_atTop B)
    exact ⟨max t₁ t₂, fun t ht ↦ le_min (ht₁ t ((le_max_left _ _).trans ht))
      (ht₂ t ((le_max_right _ _).trans ht))⟩
  have hdiv_f : Tendsto (fun k : ℕ ↦ f (2 * (D : ℝ) * (k : ℝ)) / f (k : ℝ)) atTop
      (𝓝 ((2 * (D : ℝ)) ^ (-γ))) :=
    ((hf_rv.tendsto_div (by positivity : (0 : ℝ) < 2 * D)).comp
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by dsimp only [Function.comp_apply]
  have hev_ratio : ∀ᶠ t : ℕ in atTop,
      (1 / 2 : ℝ) * (2 * (D : ℝ)) ^ (-γ) * f (m t : ℝ) ≤ f (2 * (D : ℝ) * (m t : ℝ)) := by
    have hhalf : (1 / 2 : ℝ) * (2 * (D : ℝ)) ^ (-γ) < (2 * (D : ℝ)) ^ (-γ) := by
      have hp : 0 < (2 * (D : ℝ)) ^ (-γ) := by positivity
      linarith
    filter_upwards [(hdiv_f.comp hm_top).eventually (lt_mem_nhds hhalf),
      hm_top.eventually_ge_atTop 1] with t ht hm1
    have hfm_pos : 0 < f (m t : ℝ) := hf.pos_of_one_le (by exact_mod_cast hm1)
    exact (le_div_iff₀ hfm_pos).mp ht.le
  have hft_top : Tendsto (fun t : ℕ ↦ f (t : ℝ) * (t : ℝ)) atTop atTop :=
    (tendsto_mul_self_atTop hγ1 hf).comp tendsto_natCast_atTop_atTop
  have h3_ev : ∀ᶠ t : ℕ in atTop, 3 ≤ ζ₀ * f (t : ℝ) * (t : ℝ) :=
    ((hft_top.const_mul_atTop hζ₀).eventually_ge_atTop 3).mono fun _ h ↦ by linarith
  have hev_t₀ : ∀ᶠ t : ℕ in atTop, D ≤ t ∧ a' t ≤ a t ∧ 3 ≤ ζ₀ * f (t : ℝ) * (t : ℝ) ∧
      1 < a' (m t) ∧ (1 / 2 : ℝ) * (2 * (D : ℝ)) ^ (-γ) * f (m t : ℝ) ≤
        f (2 * (D : ℝ) * (m t : ℝ)) ∧ 2 * (r : ℝ) ≤ mu_lb t :=
    (eventually_ge_atTop D).and (ha'_le.and (h3_ev.and
      ((ha'_top.comp hm_top).eventually_gt_atTop 1 |>.and
        (hev_ratio.and (hmu_top.eventually_ge_atTop (2 * (r : ℝ)))))))
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hev_t₀
  let lb : ℕ → ℝ := fun t ↦ if t < t₀ then 0 else 1 - Real.exp (-mu_lb t / 8)
  have hlb_lim : Tendsto lb atTop (𝓝 1) := by
    have hlim : Tendsto (fun t : ℕ ↦ 1 - Real.exp (-mu_lb t / 8)) atTop (𝓝 1) := by
      have hexp : Tendsto (fun t : ℕ ↦ Real.exp (-mu_lb t / 8)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp hmu_top).atBot_div_const (by norm_num))
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht)).symm
  have hmain_bound : ∀ t : ℕ, ∀ (G : Graph ℕ ℕ) (V E : Finset ℕ), 𝒢 t G V E →
      lb t ≤ (bpLaw V (a t)).real
        {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)} ∧
      lb t ≤ (bpLaw V (a t)).real
        {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)} := by
    intro t G V E hG
    by_cases hlt : t < t₀
    · simp only [lb, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      exact ⟨measureReal_nonneg, measureReal_nonneg⟩
    · have ht_ge : t₀ ≤ t := not_lt.mp hlt
      obtain ⟨htD, ha_le, h3_le, ha1, hrat, hmu_ge⟩ := ht₀ t ht_ge
      have hm1 : 1 ≤ m t := Nat.div_pos htD hD_pos
      have ht1 : 1 ≤ t := hD_pos.trans_le htD
      have hm_le_t : m t ≤ t := Nat.div_le_self t D
      have ha_mono_mt : a' (m t) ≤ a' t := ha'_mono hm_le_t
      have ha'_pos : 0 < a' t :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (ha1.le.trans ha_mono_mt)
      obtain ⟨hV_ub, hE, vStar, hvStar, hv_nb, H, hH, hH_links, S, hS_sub, hS_card, hS_links⟩ :=
        outbreakGraphs_iff.mp hG
      have hS_le_V : (#S : ℝ) ≤ (#V : ℝ) := by exact_mod_cast Finset.card_le_card hS_sub
      have hV3 : 3 ≤ #V := by exact_mod_cast h3_le.trans (hS_card.trans hS_le_V)
      have hV_pos : 0 < #V := by omega
      have hcV_le_S : c * (#V : ℝ) ≤ (#S : ℝ) := by
        have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
        calc c * (#V : ℝ)
            ≤ c * (15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ))) :=
              mul_le_mul_of_nonneg_left hV_ub hc_pos.le
          _ = ζ₀ * f (t : ℝ) * (t : ℝ) := by
              dsimp only [c]; field_simp [h1γ.ne']
          _ ≤ (#S : ℝ) := hS_card
      let N₀ : Finset ℕ := @Finset.filter ℕ (fun u ↦ G.Adj vStar u) (Classical.decPred _) V
      have hN₀_card : #N₀ = graphNeighborCard G V vStar := by
        rw [graphNeighborCard_def]
      have hN₀_ge : κ₀ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a' (m t)) ≤ (#N₀ : ℝ) := by
        rw [hN₀_card]; exact hv_nb
      have hscaleH_inv : ∀ {x : ℝ}, 1 < x →
          (scaleH f γ C₁ C₂ r x)⁻¹ = K_H * f x * Real.log x := fun {x} hx ↦ by
        have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
        have hfx : 0 < f x := hf.pos_of_one_le hx.le
        have hlogx : 0 < Real.log x := Real.log_pos hx
        rw [scaleH_def, scaleG_def]
        dsimp only [K_H]
        field_simp [hC₁.ne', hC₂.ne', h1γ.ne', hfx.ne', hlogx.ne']
      have hH_pos : 0 < scaleH f γ C₁ C₂ r (a' (m t)) := by
        have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
        have hfx : 0 < f (a' (m t)) := hf.pos_of_one_le ha1.le
        have hlogx : 0 < Real.log (a' (m t)) := Real.log_pos ha1
        rw [scaleH_def, scaleG_def]; positivity
      have hft_pos : 0 < f (t : ℝ) := hf.pos_of_one_le (by exact_mod_cast ht1)
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hmu_prod : mu_lb t ≤ (#N₀ : ℝ) * (bpProb V (a' t) : ℝ) := by
        rw [bpProb_def, ite_eq_left_iff.mpr fun h ↦ absurd hV_pos h]
        change mu_lb t ≤ (#N₀ : ℝ) * min 1 (max 0 (a' t / (#V : ℝ)))
        have hq_nn : 0 ≤ a' t / (#V : ℝ) := div_nonneg ha'_pos.le (Nat.cast_nonneg _)
        rw [max_eq_right hq_nn]
        rcases le_or_gt 1 (a' t / (#V : ℝ)) with hq1 | hq1
        · rw [min_eq_left hq1, mul_one]
          have htf_cmp : c_D * ((m t : ℝ) * f (m t : ℝ)) ≤ (t : ℝ) * f (t : ℝ) := by
            have hm_le_2Dm : (t : ℝ) ≤ 2 * (D : ℝ) * (m t : ℝ) := by
              have hlt' : t < D * (m t + 1) := Nat.lt_mul_div_succ t hD_pos
              have hm1' : 1 ≤ m t := hm1
              exact_mod_cast (by nlinarith : t ≤ 2 * D * m t)
            have hDm_le_t : (D : ℝ) * (m t : ℝ) ≤ (t : ℝ) := by
              exact_mod_cast Nat.mul_div_le t D
            have hf_le : f (2 * (D : ℝ) * (m t : ℝ)) ≤ f (t : ℝ) :=
              hf_anti (Set.mem_Ici.mpr (by exact_mod_cast ht1))
                (Set.mem_Ici.mpr (by exact_mod_cast (by nlinarith : 1 ≤ 2 * D * m t))) hm_le_2Dm
            have hfm_nn : 0 ≤ f (m t : ℝ) := (hf.pos_of_one_le (by exact_mod_cast hm1)).le
            calc c_D * ((m t : ℝ) * f (m t : ℝ))
                = (D : ℝ) * (m t : ℝ) * ((1 / 2 : ℝ) * (2 * (D : ℝ)) ^ (-γ) * f (m t : ℝ)) := by
                  dsimp only [c_D]; ring
              _ ≤ (t : ℝ) * f (2 * (D : ℝ) * (m t : ℝ)) :=
                  mul_le_mul hDm_le_t hrat (mul_nonneg (by positivity) hfm_nn) (by positivity)
              _ ≤ (t : ℝ) * f (t : ℝ) :=
                  mul_le_mul_of_nonneg_left hf_le (Nat.cast_nonneg t)
          have hmu1_le : mu₁ t ≤ κ₀ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a' (m t)) := by
            rw [div_eq_mul_inv, hscaleH_inv ha1]
            have hid : mu₁ t = κ₀ * (c_D * ((m t : ℝ) * f (m t : ℝ))) *
                (K_H * f (a' (m t)) * Real.log (a' (m t))) := by
              dsimp only [mu₁]; ring
            rw [hid]
            have hfac_nn : 0 ≤ K_H * f (a' (m t)) * Real.log (a' (m t)) :=
              mul_nonneg (mul_nonneg hKH_pos.le (hf.pos_of_one_le ha1.le).le)
                (Real.log_pos ha1).le
            have hmul := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htf_cmp hκ₀.le) hfac_nn
            refine hmul.trans_eq ?_; ring
          exact (min_le_left _ _).trans (hmu1_le.trans hN₀_ge)
        · rw [min_eq_right hq1.le]
          have hV_pos_real : (0 : ℝ) < (#V : ℝ) := Nat.cast_pos.mpr hV_pos
          have hp_ge : (8 * (1 - γ) / 15) * a' t / (f (t : ℝ) * (t : ℝ)) ≤ a' t / (#V : ℝ) := by
            have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
            rw [show (8 * (1 - γ) / 15) * a' t / (f (t : ℝ) * (t : ℝ)) =
                a' t / (15 * f (t : ℝ) * (t : ℝ) / (8 * (1 - γ))) by
              field_simp [h1γ.ne', hft_pos.ne', ht_pos.ne']]
            exact div_le_div_of_nonneg_left ha'_pos.le hV_pos_real hV_ub
          have hprod1 : (κ₀ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a' (m t))) *
              ((8 * (1 - γ) / 15) * a' t / (f (t : ℝ) * (t : ℝ))) ≤
              (#N₀ : ℝ) * (a' t / (#V : ℝ)) :=
            mul_le_mul hN₀_ge hp_ge (by have : 0 < 1 - γ := sub_pos.mpr hγ1; positivity)
              (le_trans (by positivity) hN₀_ge)
          have hprod2 : mu₂ t ≤ (κ₀ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a' (m t))) *
              ((8 * (1 - γ) / 15) * a' t / (f (t : ℝ) * (t : ℝ))) := by
            have hid : (κ₀ * f (t : ℝ) * (t : ℝ) / scaleH f γ C₁ C₂ r (a' (m t))) *
                ((8 * (1 - γ) / 15) * a' t / (f (t : ℝ) * (t : ℝ))) =
                (κ₀ * 8 * (1 - γ) / 15) * (a' t * (scaleH f γ C₁ C₂ r (a' (m t)))⁻¹) := by
              field_simp [hH_pos.ne', hft_pos.ne', ht_pos.ne']
            rw [hid, hscaleH_inv ha1]
            have hid2 : mu₂ t = (κ₀ * 8 * (1 - γ) / 15) *
                (a' (m t) * (K_H * f (a' (m t)) * Real.log (a' (m t)))) := by
              dsimp only [mu₂]; ring
            rw [hid2]
            have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
            have hfac_nn : 0 ≤ K_H * f (a' (m t)) * Real.log (a' (m t)) :=
              mul_nonneg (mul_nonneg hKH_pos.le (hf.pos_of_one_le ha1.le).le)
                (Real.log_pos ha1).le
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha_mono_mt hfac_nn)
              (by positivity)
          exact (min_le_right _ _).trans (hprod2.trans hprod1)
      have hchern := bpLaw_star_neighbors_ge_of_outbreakGraph hE hvStar r (a' t) N₀ rfl
        (hmu_ge.trans hmu_prod)
      have hlb_le_chern : lb t ≤ 1 - Real.exp (-((#N₀ : ℝ) * (bpProb V (a' t) : ℝ)) / 8) := by
        dsimp only [lb]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have hexp : Real.exp (-((#N₀ : ℝ) * (bpProb V (a' t) : ℝ)) / 8) ≤
            Real.exp (-mu_lb t / 8) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hcasc_tau :
          {η : V → Bool | r ≤ bpEdgeCount G E (bpSeed η) vStar} ⊆
            {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)} := fun η hη ↦
        (bpOutbreakTime_le_three_and_bpFinal_ge_of_star hvStar hH hH_links hS_sub hcV_le_S
          hS_links hη).1
      have hcasc_fin :
          {η : V → Bool | r ≤ bpEdgeCount G E (bpSeed η) vStar} ⊆
            {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)} := fun η hη ↦
        (bpOutbreakTime_le_three_and_bpFinal_ge_of_star hvStar hH hH_links hS_sub hcV_le_S
          hS_links hη).2 hV3
      exact ⟨(hlb_le_chern.trans (hchern.trans (measureReal_mono hcasc_tau))).trans
          (bpLaw_mono_outbreakTime G V E r c ha_le),
        (hlb_le_chern.trans (hchern.trans (measureReal_mono hcasc_fin))).trans
          (bpLaw_mono_final G V E r c ha_le)⟩
  exact ⟨𝒢, h𝒢_prob,
    ⟨lb, hlb_lim, fun t G V E hG ↦ (hmain_bound t G V E hG).1⟩,
    ⟨lb, hlb_lim, fun t G V E hG ↦ (hmain_bound t G V E hG).2⟩⟩

/-- Outbreak hitting-time bound: under `f ∈ RES(-γ)` (`0 ≤ γ < 1`) and `(S)` with threshold
`r ≥ 2`, there is `c > 0` (independent of `(a_t)`) such that for every `a_t → +∞`, an a.a.s.
graph family `𝒢_t` reaches infected size `c |V|` in at most `3` rounds w.h.p. -/
theorem thm_tau {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a : ℕ → ℝ), Tendsto a atTop atTop →
        ∃ (𝒢 : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → Prop),
          Tendsto (fun t : ℕ ↦ (paLaw f).real
            {ω | 𝒢 t (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)})
            atTop (𝓝 1) ∧
          ∃ lb : ℕ → ℝ, Tendsto lb atTop (𝓝 1) ∧
            ∀ t : ℕ, ∀ (G : Graph ℕ ℕ) (V E : Finset ℕ), 𝒢 t G V E →
              lb t ≤ (bpLaw V (a t)).real
                {η : V → Bool | bpOutbreakTime G V E r c (bpSeed η) ≤ (3 : ℕ∞)} := by
  obtain ⟨c, hc, hmain⟩ := thm_tau_and_bootstrap hγ0 hγ1 hf hS hr
  refine ⟨c, hc, fun a ha ↦ ?_⟩
  obtain ⟨𝒢, h𝒢, htau, _⟩ := hmain a ha
  exact ⟨𝒢, h𝒢, htau⟩

/-- Main outbreak phenomenon theorem: under `f ∈ RES(-γ)` (`0 ≤ γ < 1`) and `(S)` with threshold
`r ≥ 2`, there is `c > 0` (independent of `(a_t)`) such that for every `a_t → +∞`, an a.a.s.
graph family `𝒢_t` experiences a final infection of size at least `c |V|` w.h.p. -/
theorem thm_bootstrap {f : ℝ → ℝ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hf : InRES f γ) (hS : SatisfiesCondS f) {r : ℕ} (hr : 2 ≤ r) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a : ℕ → ℝ), Tendsto a atTop atTop →
        ∃ (𝒢 : ℕ → Graph ℕ ℕ → Finset ℕ → Finset ℕ → Prop),
          Tendsto (fun t : ℕ ↦ (paLaw f).real
            {ω | 𝒢 t (paGraph t ω) (Finset.Icc 1 (paVertexCount t ω)) (Finset.Icc 1 t)})
            atTop (𝓝 1) ∧
          ∃ lb : ℕ → ℝ, Tendsto lb atTop (𝓝 1) ∧
            ∀ t : ℕ, ∀ (G : Graph ℕ ℕ) (V E : Finset ℕ), 𝒢 t G V E →
              lb t ≤ (bpLaw V (a t)).real
                {η : V → Bool | c * (#V : ℝ) ≤ (#(bpFinal G V E r (bpSeed η)) : ℝ)} := by
  obtain ⟨c, hc, hmain⟩ := thm_tau_and_bootstrap hγ0 hγ1 hf hS hr
  refine ⟨c, hc, fun a ha ↦ ?_⟩
  obtain ⟨𝒢, h𝒢, _, hboot⟩ := hmain a ha
  exact ⟨𝒢, h𝒢, hboot⟩

end Papers.arxiv_2103_16708
