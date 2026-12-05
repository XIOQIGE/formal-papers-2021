module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Rachinskii, Samiha Rouf, "Dynamics
   of SIR model with heterogeneous response to intervention policy", arXiv:2103.07989,
   https://arxiv.org/abs/2103.07989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07989.Preisach.Solutions

/-!
# Dynamical Semiflow `Φ : ℝ≥0 × U → U`, Equilibria, and Periodic Solutions

This submodule builds on `Preisach.Solutions` to construct the continuous dynamical semiflow
`Φ_t(u) = (I(t), S(t), r(t))` on `U` from §3.2–3.3 and §6.1 of Dmitrii Rachinskii and Samiha Rouf
(`arXiv:2103.07989v1`), together with equilibria and periodic solutions, under standard Lean
axioms:

- `preisachSemiflow`, `preisachTrajectoryI`, `preisachTrajectoryS`, `preisachSemiflow_zero_dist`,
  `preisachSemiflow_add_dist`, `preisachSemiflow_continuous`: the forward semiflow
  `Φ : ℝ≥0 × U → U`, the semigroup axioms `Φ_0 = id` and `Φ_{s+t} = Φ_t ∘ Φ_s`, and joint
  continuity on `ℝ≥0 × U`.
- `IsPreisachEquilibrium`, `isPreisachEquilibrium_iff_constant_solution`,
  `isPreisachEquilibrium_iff_semiflow_fixed`,
  `isPreisachEquilibrium_iff_infectionFree_of_I_zero`: equilibria `E ∈ U`, equivalence with
  constant trajectories and fixed points of the semiflow, and classification at `I = 0`.
- `IsPreisachPeriodicSolution`, `isPreisachPeriodicSolution_reproduction_periodic`: `T`-periodic
  solutions and `T`-periodicity of `R(t) = 𝓡[r₀; I](t)` along any periodic trajectory.

## Source correspondence

- Source file: `Paper_copy.tex` (`arXiv:2103.07989v1`).
- Section 3.3 & Appendix 6.1 (`\label{preR0}`, lines 484–500, 844–847): `preisachSemiflow`,
  `preisachSemiflow_continuous`, `IsPreisachEquilibrium`, `IsPreisachPeriodicSolution`, and
  `isPreisachPeriodicSolution_reproduction_periodic`.

## Formalization notes

None in this submodule.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2103_07989

/-! ### 11. Semiflow `Φ : ℝ≥0 × U → U`, Semigroup Property, and Continuity -/

/-- The unique global `I`-component trajectory starting at `u ∈ U`. -/
noncomputable def preisachTrajectoryI {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) : ℝ → ℝ :=
  Classical.choose (existsUnique_preisachSIRSolution hR₀ hR hρ₀ hρ₁ hq u)

/-- The unique global `S`-component trajectory starting at `u ∈ U`. -/
noncomputable def preisachTrajectoryS {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) : ℝ → ℝ :=
  Classical.choose (Classical.choose_spec
    (existsUnique_preisachSIRSolution hR₀ hR hρ₀ hρ₁ hq u))

theorem preisachTrajectory_spec {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) :
    let I := preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u
    let S := preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u
    I 0 = u.I₀ ∧ S 0 = u.S₀ ∧
      IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S ∧
      ∀ I' S' : ℝ → ℝ, I' 0 = u.I₀ → S' 0 = u.S₀ →
        IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I' S' →
        ∀ t ∈ Set.Ici 0, I' t = I t ∧ S' t = S t :=
  Classical.choose_spec (Classical.choose_spec
    (existsUnique_preisachSIRSolution hR₀ hR hρ₀ hρ₁ hq u))

/-- Dynamical semiflow `Φ(t, u) = (I(t), S(t), 𝓡_t[u.r₀; I])` on `U`. -/
noncomputable def preisachSemiflow {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (t : ℝ) (u : PreisachPhasePoint) : PreisachPhasePoint :=
  if ht : 0 ≤ t then
    let I := preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u
    let S := preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u
    let hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
    have hinv := sirSimplex_invariant hρ₀ hρ₁ hq hspec.2.2.1 (hspec.1.symm ▸ u.compat)
      (by simpa [hspec.1, hspec.2.1] using ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩) t ht
    ⟨I t, S t, preisachState u.r₀ I t, hinv.1.1, hinv.1.2.1, hinv.1.2.2, hinv.2⟩
  else u

theorem preisachSemiflow_I₀ {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {t : ℝ} (ht : 0 ≤ t) (u : PreisachPhasePoint) :
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).I₀ =
      preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u t := by
  simp [preisachSemiflow, ht]

theorem preisachSemiflow_S₀ {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {t : ℝ} (ht : 0 ≤ t) (u : PreisachPhasePoint) :
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).S₀ =
      preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u t := by
  simp [preisachSemiflow, ht]

theorem preisachSemiflow_r₀ {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {t : ℝ} (ht : 0 ≤ t) (u : PreisachPhasePoint) (α : ℝ × ℝ) :
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).r₀ α =
      preisachState u.r₀ (preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u) t α := by
  simp [preisachSemiflow, ht]

/-- At `t = 0`, `Φ_0(u) = u` in `U` (componentwise and up to `L¹(Π)` equivalence). -/
theorem preisachSemiflow_zero_components {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) :
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq 0 u).I₀ = u.I₀ ∧
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq 0 u).S₀ = u.S₀ ∧
    ∀ α ∈ preisachTriangle,
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq 0 u).r₀ α = u.r₀ α := by
  have hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
  refine ⟨?_, ?_, fun α hα ↦ ?_⟩
  · rw [preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq le_rfl, hspec.1]
  · rw [preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq le_rfl, hspec.2.1]
  · rw [preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq le_rfl]
    exact preisachState_zero hα (hspec.1.symm ▸ u.compat)

/-- At `t = 0`, `dist (Φ_0(u), u) = 0` in `U`. -/
theorem preisachSemiflow_zero_dist {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    (u : PreisachPhasePoint) :
    dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq 0 u) u = 0 := by
  have hcomp := preisachSemiflow_zero_components hR₀ hR hρ₀ hρ₁ hq u
  rw [phaseDist_eq, hcomp.1, hcomp.2.1, sub_self, abs_zero]
  have hint : ∫ α in preisachTriangle,
      |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq 0 u).r₀ α - u.r₀ α| = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
    simp [hcomp.2.2 α hα]
  rw [hint]
  simp

/-- Semigroup property `Φ(s + t, u) = Φ(t, Φ(s, u))` in `U` for all `s, t ≥ 0`. -/
theorem preisachSemiflow_add_components {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : PreisachPhasePoint) :
    let us := preisachSemiflow hR₀ hR hρ₀ hρ₁ hq s u
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (s + t) u).I₀ =
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t us).I₀ ∧
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (s + t) u).S₀ =
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t us).S₀ ∧
    ∀ α ∈ preisachTriangle,
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (s + t) u).r₀ α =
        (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t us).r₀ α := by
  intro us
  let I := preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u
  let S := preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u
  have hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
  have hI0 : I 0 = u.I₀ := hspec.1
  have hS0 : S 0 = u.S₀ := hspec.2.1
  have hsol : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S := hspec.2.2.1
  let I₂ : ℝ → ℝ := fun τ ↦ I (s + τ)
  let S₂ : ℝ → ℝ := fun τ ↦ S (s + τ)
  have hus_I : us.I₀ = I s := preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq hs u
  have hus_S : us.S₀ = S s := preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq hs u
  have hI₂0 : I₂ 0 = us.I₀ := by dsimp [I₂]; rw [add_zero, hus_I]
  have hS₂0 : S₂ 0 = us.S₀ := by dsimp [S₂]; rw [add_zero, hus_S]
  have hmaps : Set.MapsTo (fun τ : ℝ ↦ s + τ) (Set.Ici 0) (Set.Ici 0) :=
    fun τ hτ ↦ add_nonneg hs hτ
  have hsol₂ : IsPreisachSIRSolution Rnat Rint ρ q us.r₀ I₂ S₂ := by
    refine ⟨hsol.1.comp (continuous_const.add continuous_id).continuousOn hmaps,
      hsol.2.1.comp (continuous_const.add continuous_id).continuousOn hmaps, fun τ hτ ↦ ?_⟩
    have hshift : HasDerivWithinAt (fun x : ℝ ↦ s + x) 1 (Set.Ici 0) τ := by
      simpa using (hasDerivWithinAt_id τ (Set.Ici 0)).const_add s
    have hd := hsol.2.2 (s + τ) (add_nonneg hs hτ)
    have h_op : preisachOp Rnat Rint q us.r₀ I₂ τ = preisachOp Rnat Rint q u.r₀ I (s + τ) := by
      have hr₀_eq : us.r₀ = preisachState u.r₀ I s := by
        funext α; exact preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq hs u α
      rw [hr₀_eq]
      exact preisachOp_add q hs hτ (hsol.1.mono fun _ hx ↦ hs.trans hx.1)
    rw [h_op]
    refine ⟨?_, ?_⟩
    · simpa only [Function.comp_def, mul_one] using hd.1.comp τ hshift hmaps
    · simpa only [Function.comp_def, mul_one] using hd.2.comp τ hshift hmaps
  have hspec_us := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq us
  have h_eq_all := hspec_us.2.2.2 I₂ S₂ hI₂0 hS₂0 hsol₂
  have ht_eq := h_eq_all t ht
  have hst : 0 ≤ s + t := add_nonneg hs ht
  refine ⟨?_, ?_, fun α hα ↦ ?_⟩
  · rw [preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq hst u,
      preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq ht us]
    exact ht_eq.1
  · rw [preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq hst u,
      preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq ht us]
    exact ht_eq.2
  · rw [preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq hst u α,
      preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq ht us α]
    have hIc_st : ContinuousOn I (Set.Icc s (s + t)) := hsol.1.mono fun _ hx ↦ hs.trans hx.1
    have h_cat : preisachState (preisachState u.r₀ I s) I₂ t α = preisachState u.r₀ I (s + t) α :=
      preisachState_add hs ht hIc_st (preisachTriangle_subset_halfPlane hα)
    have hr_eq : us.r₀ α = preisachState u.r₀ I s α :=
      preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq hs u α
    have hnn := preisachState_nonneg (I := I) (t := s) hα (hI0.symm ▸ u.compat)
    have hle1 := preisachState_le_one (I := I) (t := s) hα (hI0.symm ▸ u.compat)
    rw [← h_cat]
    refine preisachState_congr hr_eq.symm hnn hle1 fun τ hτ ↦ ?_
    exact (h_eq_all τ hτ.1).1

theorem preisachSemiflow_add_dist {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u : PreisachPhasePoint) :
    dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (s + t) u)
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t
        (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq s u)) = 0 := by
  have hc := preisachSemiflow_add_components hR₀ hR hρ₀ hρ₁ hq hs ht u
  rw [phaseDist_eq, hc.1, hc.2.1, sub_self, abs_zero]
  have hint : ∫ α in preisachTriangle,
      |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (s + t) u).r₀ α -
        (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t
          (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq s u)).r₀ α| = 0 := by
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
    simp [hc.2.2 α hα]
  rw [hint]
  simp

private lemma preisachState_const_of_compat {i₀ : ℝ} {r₀ : (ℝ × ℝ) → ℝ}
    (hr₀ : IsCompatibleInit i₀ r₀) {t : ℝ} (ht : 0 ≤ t) {α : ℝ × ℝ}
    (hα : α ∈ preisachTriangle) :
    preisachState r₀ (fun _ ↦ i₀) t α = r₀ α := by
  by_cases h1 : i₀ ≤ α.1
  · rw [(hr₀.2 α hα).2.1 h1]
    exact preisachState_eq_zero_of_le ht h1
  · by_cases h2 : α.2 ≤ i₀
    · rw [(hr₀.2 α hα).2.2 h2]
      exact preisachState_eq_one_of_ge ht (preisachTriangle_subset_halfPlane hα) h2
    · exact preisachState_eq_init_of_mem_Ioo fun _ _ ↦ ⟨lt_of_not_ge h1, lt_of_not_ge h2⟩

/-- Joint continuity of `Φ : ℝ≥0 × U → U`. -/
theorem preisachSemiflow_continuous {Rnat Rint ρ : ℝ} (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) :
    Continuous (fun p : NNReal × PreisachPhasePoint ↦
      preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (p.1 : ℝ) p.2) := by
  rw [Metric.continuous_iff]
  rintro ⟨t₀, u₀⟩ ε hε
  let I₀ := preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u₀
  let S₀ := preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u₀
  have hspec₀ := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u₀
  have hI₀0 : I₀ 0 = u₀.I₀ := hspec₀.1
  have hS₀0 : S₀ 0 = u₀.S₀ := hspec₀.2.1
  have hsol₀ : IsPreisachSIRSolution Rnat Rint ρ q u₀.r₀ I₀ S₀ := hspec₀.2.2.1
  let T : ℝ := (t₀ : ℝ) + 1
  have hT_nn : 0 ≤ T := by dsimp [T]; positivity
  have hsubT : Set.Icc (0 : ℝ) T ⊆ Set.Ici 0 := fun _ hx ↦ hx.1
  have hI₀_uc : UniformContinuousOn I₀ (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hsol₀.1.mono hsubT)
  have hS₀_uc : UniformContinuousOn S₀ (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hsol₀.2.1.mono hsubT)
  rw [Metric.uniformContinuousOn_iff] at hI₀_uc hS₀_uc
  obtain ⟨δI, hδI_pos, hδI⟩ := hI₀_uc (ε / 4) (by positivity)
  obtain ⟨δS, hδS_pos, hδS⟩ := hS₀_uc (ε / 4) (by positivity)
  let Lq := (Rnat - Rint) * preisachSup q
  let B := 4 * Lq + 4 * Rnat + ρ + 1
  let K : ℝ := 1 + 2 * ((2 + 2 * Lq * T) * Real.exp (B * T))
  have hLq_nn : 0 ≤ Lq := mul_nonneg (sub_nonneg.mpr hR) hq.preisachSup_nonneg
  have hB_pos : 0 < B := by dsimp [B]; linarith [hR₀.trans hR]
  have hK_pos : 1 ≤ K := by
    dsimp [K]
    have h1 : 0 ≤ 2 + 2 * Lq * T := by positivity
    have h2 : 0 ≤ 2 * ((2 + 2 * Lq * T) * Real.exp (B * T)) :=
      mul_nonneg (by norm_num) (mul_nonneg h1 (Real.exp_pos _).le)
    linarith
  let δ := min (min δI δS) (min 1 (ε / (2 * K)))
  have hδ_pos : 0 < δ := lt_min (lt_min hδI_pos hδS_pos) (lt_min zero_lt_one (by positivity))
  refine ⟨δ, hδ_pos, ?_⟩
  rintro ⟨t, u⟩ hdist
  rw [Prod.dist_eq] at hdist
  have ht_d : dist (t : ℝ) (t₀ : ℝ) < δ := by
    rw [Real.dist_eq, ← NNReal.dist_eq]
    exact (le_max_left _ _).trans_lt hdist
  have ht_d_min : dist (t : ℝ) (t₀ : ℝ) < min δI δS :=
    ht_d.trans_le (min_le_left _ _)
  have ht_d_1 : dist (t : ℝ) (t₀ : ℝ) < 1 :=
    ht_d.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu_dist : dist u u₀ < ε / (2 * K) :=
    (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have ht_le_T : (t : ℝ) ≤ T := by
    have h1 : |(t : ℝ) - (t₀ : ℝ)| < 1 := by simpa [Real.dist_eq] using ht_d_1
    linarith [(abs_lt.mp h1).2]
  have ht₀_le_T : (t₀ : ℝ) ≤ T := by dsimp [T]; linarith
  have h_time_dist : dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀)
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t₀ : ℝ) u₀) ≤ ε / 2 := by
    have h_pair : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → dist a b < min δI δS →
        dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq a u₀)
          (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq b u₀) ≤ ε / 2 := by
      intro a b ha hab hbT h_ab_dist
      have haT : a ∈ Set.Icc 0 T := ⟨ha, hab.trans hbT⟩
      have hbT' : b ∈ Set.Icc 0 T := ⟨ha.trans hab, hbT⟩
      have hI_ab : |I₀ a - I₀ b| < ε / 4 :=
        Real.dist_eq (I₀ a) (I₀ b) ▸ hδI a haT b hbT' (h_ab_dist.trans_le (min_le_left _ _))
      have hS_ab : |S₀ a - S₀ b| < ε / 4 :=
        Real.dist_eq (S₀ a) (S₀ b) ▸ hδS a haT b hbT' (h_ab_dist.trans_le (min_le_right _ _))
      have hinv_a := sirSimplex_invariant hρ₀ hρ₁ hq hsol₀ (hI₀0.symm ▸ u₀.compat)
        (by simpa [hI₀0, hS₀0] using ⟨u₀.nonneg_I, u₀.nonneg_S, u₀.sum_le_one⟩) a ha
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      have hIc_ab : ContinuousOn I₀ (Set.Icc a (a + (b - a))) :=
        hsol₀.1.mono fun _ hx ↦ ha.trans hx.1
      have h_eq_r : ∀ α ∈ preisachTriangle,
          preisachState u₀.r₀ I₀ b α - preisachState u₀.r₀ I₀ a α =
            preisachState (preisachState u₀.r₀ I₀ a) (fun τ ↦ I₀ (a + τ)) (b - a) α -
              preisachState (preisachState u₀.r₀ I₀ a) (fun _ ↦ I₀ a) (b - a) α := by
        intro α hα
        have hcat := preisachState_add ha hba hIc_ab
          (preisachTriangle_subset_halfPlane hα) (r₀ := u₀.r₀)
        rw [add_sub_cancel] at hcat
        rw [hcat, preisachState_const_of_compat hinv_a.2 hba hα]
      have hI_shift_c : ContinuousOn (fun τ ↦ I₀ (a + τ)) (Set.Icc 0 (b - a)) :=
        (hsol₀.1.mono hsubT).comp (continuous_const.add continuous_id).continuousOn
          fun τ hτ ↦ ⟨add_nonneg ha hτ.1, by linarith [hτ.2, hbT]⟩
      have hcompat_shift : IsCompatibleInit (I₀ (a + 0)) (preisachState u₀.r₀ I₀ a) := by
        simpa [add_zero] using hinv_a.2
      have hLip := preisachState_L1_lipschitz hba hI_shift_c continuousOn_const
        hcompat_shift hinv_a.2
      have h_zero : ∫ α in preisachTriangle,
          |preisachState u₀.r₀ I₀ a α - preisachState u₀.r₀ I₀ a α| = 0 := by simp
      rw [h_zero, zero_add] at hLip
      have h_sup_le : sSup ((fun τ ↦ |I₀ (a + τ) - I₀ a|) '' Set.Icc 0 (b - a)) ≤ ε / 4 := by
        refine csSup_le ⟨|I₀ (a + 0) - I₀ a|, 0, ⟨le_rfl, hba⟩, rfl⟩ ?_
        rintro y ⟨τ, hτ, rfl⟩
        have haτT : a + τ ∈ Set.Icc 0 T := ⟨add_nonneg ha hτ.1, by linarith [hτ.2, hbT]⟩
        have h_dist_aτ : dist (a + τ) a < δI := by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hτ.1]
          have hab_d : b - a < min δI δS := by
            rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg hba] at h_ab_dist
          exact (hτ.2.trans_lt hab_d).trans_le (min_le_left _ _)
        exact (Real.dist_eq (I₀ (a + τ)) (I₀ a) ▸ hδI (a + τ) haτT a haT h_dist_aτ).le
      have hr_dist : ∫ α in preisachTriangle,
          |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq a u₀).r₀ α -
            (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq b u₀).r₀ α| ≤ ε / 2 := by
        calc _ = ∫ α in preisachTriangle,
              |preisachState (preisachState u₀.r₀ I₀ a) (fun τ ↦ I₀ (a + τ)) (b - a) α -
                preisachState (preisachState u₀.r₀ I₀ a) (fun _ ↦ I₀ a) (b - a) α| := by
                refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle
                  fun α hα ↦ ?_
                rw [preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq ha,
                  preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq (ha.trans hab), abs_sub_comm, h_eq_r α hα]
          _ ≤ 2 * sSup ((fun τ ↦ |I₀ (a + τ) - I₀ a|) '' Set.Icc 0 (b - a)) := hLip
          _ ≤ 2 * (ε / 4) := by gcongr
          _ = ε / 2 := by ring
      rw [phaseDist_eq, preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq ha,
        preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq (ha.trans hab),
        preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq ha,
        preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq (ha.trans hab)]
      exact max_le (max_le (hI_ab.le.trans (by linarith)) (hS_ab.le.trans (by linarith))) hr_dist
    rcases le_total (t : ℝ) (t₀ : ℝ) with htt0 | ht0t
    · exact h_pair t.2 htt0 ht₀_le_T ht_d_min
    · rw [dist_comm]
      exact h_pair t₀.2 ht0t ht_le_T (dist_comm (t : ℝ) (t₀ : ℝ) ▸ ht_d_min)
  have h_space_dist : dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u)
      (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀) < ε / 2 := by
    let I := preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u
    let S := preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u
    have hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
    have hsolOn := isPreisachSIRSolutionOn_of_solution (T := T) hspec.2.2.1
    have hsolOn₀ := isPreisachSIRSolutionOn_of_solution (T := T) hsol₀
    have hG := preisachSIR_gronwall_bound hR₀ hR hρ₀ hρ₁ hq hT_nn hsolOn hsolOn₀
      (hspec.1.symm ▸ u.compat) (hI₀0.symm ▸ u₀.compat)
      (by simpa [hspec.1, hspec.2.1] using ⟨u.nonneg_I, u.nonneg_S, u.sum_le_one⟩)
      (by simpa [hI₀0, hS₀0] using ⟨u₀.nonneg_I, u₀.nonneg_S, u₀.sum_le_one⟩)
      (t : ℝ) ⟨t.2, ht_le_T⟩
    have hu_comp := phaseDist_eq u u₀
    have hI0_eq : I₀ 0 = u₀.I₀ := hI₀0
    have hS0_eq : S₀ 0 = u₀.S₀ := hS₀0
    have hdI0 : |I 0 - I₀ 0| ≤ dist u u₀ := by
      dsimp [I]
      rw [hspec.1, hI0_eq, hu_comp]
      exact (le_max_left _ _).trans (le_max_left _ _)
    have hdS0 : |S 0 - S₀ 0| ≤ dist u u₀ := by
      dsimp [S]
      rw [hspec.2.1, hS0_eq, hu_comp]
      exact (le_max_right _ _).trans (le_max_left _ _)
    have hdr0 : ∫ α in preisachTriangle, |u.r₀ α - u₀.r₀ α| ≤ dist u u₀ := by
      rw [hu_comp]; exact le_max_right _ _
    have hC0_le : |I 0 - I₀ 0| + |S 0 - S₀ 0| +
        2 * Lq * T * ∫ α in preisachTriangle, |u.r₀ α - u₀.r₀ α| ≤
        (2 + 2 * Lq * T) * dist u u₀ := by
      have h1 : 0 ≤ 2 * Lq * T := by positivity
      nlinarith
    have hexp_le : Real.exp (B * (t : ℝ)) ≤ Real.exp (B * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_T hB_pos.le)
    have hCexp : (|I 0 - I₀ 0| + |S 0 - S₀ 0| +
        2 * Lq * T * ∫ α in preisachTriangle, |u.r₀ α - u₀.r₀ α|) * Real.exp (B * (t : ℝ)) ≤
        ((2 + 2 * Lq * T) * Real.exp (B * T)) * dist u u₀ := by
      calc _ ≤ ((2 + 2 * Lq * T) * dist u u₀) * Real.exp (B * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right hC0_le (Real.exp_pos _).le
        _ ≤ ((2 + 2 * Lq * T) * dist u u₀) * Real.exp (B * T) :=
            mul_le_mul_of_nonneg_left hexp_le (mul_nonneg (by positivity) dist_nonneg)
        _ = _ := by ring
    have h_maxIS : max |I (t : ℝ) - I₀ (t : ℝ)| |S (t : ℝ) - S₀ (t : ℝ)| ≤ K * dist u u₀ := by
      have h1 : |I (t : ℝ) - I₀ (t : ℝ)| ≤ K * dist u u₀ := by
        have h_add := (le_add_of_nonneg_right (abs_nonneg (S (t : ℝ) - S₀ (t : ℝ)))).trans
          (hG.1.trans hCexp)
        have h_sub : ((2 + 2 * Lq * T) * Real.exp (B * T)) * dist u u₀ ≤ K * dist u u₀ := by
          dsimp [K]
          have h_nn : 0 ≤ (2 + 2 * Lq * T) * Real.exp (B * T) := by positivity
          nlinarith [dist_nonneg (x := u) (y := u₀)]
        exact h_add.trans h_sub
      have h2 : |S (t : ℝ) - S₀ (t : ℝ)| ≤ K * dist u u₀ := by
        have h_add := (le_add_of_nonneg_left (abs_nonneg (I (t : ℝ) - I₀ (t : ℝ)))).trans
          (hG.1.trans hCexp)
        have h_sub : ((2 + 2 * Lq * T) * Real.exp (B * T)) * dist u u₀ ≤ K * dist u u₀ := by
          dsimp [K]
          have h_nn : 0 ≤ (2 + 2 * Lq * T) * Real.exp (B * T) := by positivity
          nlinarith [dist_nonneg (x := u) (y := u₀)]
        exact h_add.trans h_sub
      exact max_le h1 h2
    have ht_nn : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have h_r_le : ∫ α in preisachTriangle,
        |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u).r₀ α -
          (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀).r₀ α| ≤ K * dist u u₀ := by
      calc _ = ∫ α in preisachTriangle,
            |preisachState u.r₀ I t α - preisachState u₀.r₀ I₀ t α| := by
            refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle
              fun α _ ↦ ?_
            rw [preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u α,
              preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u₀ α]
        _ ≤ (∫ α in preisachTriangle, |u.r₀ α - u₀.r₀ α|) +
            2 * ((|I 0 - I₀ 0| + |S 0 - S₀ 0| +
              2 * Lq * T * ∫ α in preisachTriangle, |u.r₀ α - u₀.r₀ α|) *
              Real.exp (B * (t : ℝ))) := hG.2
        _ ≤ dist u u₀ +
            2 * (((2 + 2 * Lq * T) * Real.exp (B * T)) * dist u u₀) := by gcongr
        _ = K * dist u u₀ := by dsimp [K]; ring
    have h_dist_le : dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u)
        (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀) ≤ K * dist u u₀ := by
      rw [phaseDist_eq,
        preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u,
        preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u₀,
        preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u,
        preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq (t := (t : ℝ)) ht_nn u₀]
      exact max_le h_maxIS h_r_le
    calc dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u)
          (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀) ≤ K * dist u u₀ := h_dist_le
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hu_dist (by linarith)
      _ = ε / 2 := by field_simp [show (0 : ℝ) < K by linarith]
  have h_fin := (dist_triangle (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u)
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t : ℝ) u₀)
    (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq (t₀ : ℝ) u₀)).trans_lt (add_lt_add_of_lt_of_le
      h_space_dist h_time_dist)
  have h_half : ε / 2 + ε / 2 = ε := by ring
  simpa only [h_half] using h_fin

/-! ### 12. Equilibria and Periodic Solutions -/

/-- An equilibrium point `u ∈ U` of the SIR–Preisach system:
`𝓡[u.r₀; const u.I₀](0) * u.S₀ * u.I₀ - u.I₀ = 0` and
`-𝓡[u.r₀; const u.I₀](0) * u.S₀ * u.I₀ - ρ * u.S₀ + ρ = 0`. -/
def IsPreisachEquilibrium (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (u : PreisachPhasePoint) : Prop :=
  let R₀ := preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0
  R₀ * u.S₀ * u.I₀ - u.I₀ = 0 ∧ -R₀ * u.S₀ * u.I₀ - ρ * u.S₀ + ρ = 0

theorem isPreisachEquilibrium_def (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (u : PreisachPhasePoint) :
    IsPreisachEquilibrium Rnat Rint ρ q u ↔
      let R₀ := preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0
      R₀ * u.S₀ * u.I₀ - u.I₀ = 0 ∧ -R₀ * u.S₀ * u.I₀ - ρ * u.S₀ + ρ = 0 :=
  Iff.rfl

theorem preisachOp_const_eq {Rnat Rint : ℝ} {q : ℝ × ℝ → ℝ} {u : PreisachPhasePoint}
    {t : ℝ} (ht : 0 ≤ t) :
    preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) t =
      preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 := by
  rw [preisachOp_def, preisachOp_def]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  have h0 : preisachState u.r₀ (fun _ ↦ u.I₀) 0 α = u.r₀ α := preisachState_zero hα u.compat
  have ht_eq : preisachState u.r₀ (fun _ ↦ u.I₀) t α = u.r₀ α :=
    preisachState_const_of_compat u.compat ht hα
  rw [h0, ht_eq]

theorem isPreisachEquilibrium_iff_constant_solution {Rnat Rint ρ : ℝ}
    {q : ℝ × ℝ → ℝ} (u : PreisachPhasePoint) :
    IsPreisachEquilibrium Rnat Rint ρ q u ↔
      IsPreisachSIRSolution Rnat Rint ρ q u.r₀ (fun _ ↦ u.I₀) (fun _ ↦ u.S₀) := by
  constructor
  · intro heq
    refine ⟨continuousOn_const, continuousOn_const, fun t ht ↦ ?_⟩
    rw [preisachOp_const_eq (u := u) ht]
    have h0I : (0 : ℝ) = preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 * u.S₀ * u.I₀ - u.I₀ :=
      heq.1.symm
    have h0S : (0 : ℝ) = -preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 * u.S₀ * u.I₀ -
        ρ * u.S₀ + ρ := heq.2.symm
    exact ⟨h0I ▸ hasDerivWithinAt_const t (Set.Ici 0) u.I₀,
      h0S ▸ hasDerivWithinAt_const t (Set.Ici 0) u.S₀⟩
  · intro hsol
    have hd := hsol.2.2 0 le_rfl
    have hcI := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) u.I₀
    have hcS := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) u.S₀
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    exact ⟨(hd.1.derivWithin hu).symm.trans (hcI.derivWithin hu),
      (hd.2.derivWithin hu).symm.trans (hcS.derivWithin hu)⟩

theorem isPreisachEquilibrium_iff_semiflow_fixed {Rnat Rint ρ : ℝ}
    (hR₀ : 0 ≤ Rint) (hR : Rint ≤ Rnat) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {q : ℝ × ℝ → ℝ} (hq : IsPreisachDensity q) (u : PreisachPhasePoint) :
    IsPreisachEquilibrium Rnat Rint ρ q u ↔
      ∀ t : ℝ, 0 ≤ t → dist (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u) u = 0 := by
  constructor
  · intro heq t ht
    have hsol_const : IsPreisachSIRSolution Rnat Rint ρ q u.r₀ (fun _ ↦ u.I₀) (fun _ ↦ u.S₀) :=
      (isPreisachEquilibrium_iff_constant_solution u).mp heq
    have hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
    have h_eq := hspec.2.2.2 (fun _ ↦ u.I₀) (fun _ ↦ u.S₀) rfl rfl hsol_const t ht
    have hI : (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).I₀ = u.I₀ := by
      rw [preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq ht, ← h_eq.1]
    have hS : (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).S₀ = u.S₀ := by
      rw [preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq ht, ← h_eq.2]
    have hr : ∀ α ∈ preisachTriangle,
        (preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).r₀ α = u.r₀ α := by
      intro α hα
      rw [preisachSemiflow_r₀ hR₀ hR hρ₀ hρ₁ hq ht]
      have hr₀_01 : 0 ≤ u.r₀ α ∧ u.r₀ α ≤ 1 := by
        rcases (u.compat.2 α hα).1 with h | h <;> exact ⟨by linarith, by linarith⟩
      rw [preisachState_congr_I hr₀_01.1 hr₀_01.2
        (fun τ hτ ↦ (hspec.2.2.2 (fun _ ↦ u.I₀) (fun _ ↦ u.S₀) rfl rfl hsol_const τ hτ.1).1.symm)]
      exact preisachState_const_of_compat u.compat ht hα
    rw [phaseDist_eq, hI, hS, sub_self, abs_zero]
    have hint : ∫ α in preisachTriangle,
        |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).r₀ α - u.r₀ α| = 0 := by
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun α hα ↦ ?_
      simp [hr α hα]
    rw [hint]
    simp
  · intro hfixed
    have hconst : ∀ t : ℝ, 0 ≤ t →
        preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u t = u.I₀ ∧
        preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u t = u.S₀ := by
      intro t ht
      have h0 := hfixed t ht
      rw [phaseDist_eq] at h0
      have hmax1 : max |((preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).I₀ - u.I₀)|
          |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).S₀ - u.S₀| ≤ 0 := by
        linarith [le_max_left (max |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).I₀ - u.I₀|
          |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).S₀ - u.S₀|)
          (∫ α in preisachTriangle,
            |(preisachSemiflow hR₀ hR hρ₀ hρ₁ hq t u).r₀ α - u.r₀ α|)]
      rw [preisachSemiflow_I₀ hR₀ hR hρ₀ hρ₁ hq ht,
        preisachSemiflow_S₀ hR₀ hR hρ₀ hρ₁ hq ht] at hmax1
      have hI : |preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u t - u.I₀| ≤ 0 :=
        (le_max_left _ _).trans hmax1
      have hS : |preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u t - u.S₀| ≤ 0 :=
        (le_max_right _ _).trans hmax1
      exact ⟨sub_eq_zero.mp (abs_nonpos_iff.mp hI), sub_eq_zero.mp (abs_nonpos_iff.mp hS)⟩
    have hspec := preisachTrajectory_spec hR₀ hR hρ₀ hρ₁ hq u
    have hd := hspec.2.2.1.2.2 0 le_rfl
    have hI0_d : HasDerivWithinAt (fun _ : ℝ ↦ u.I₀)
        (preisachOp Rnat Rint q u.r₀ (preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u) 0 *
          preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u 0 *
          preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u 0 -
          preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u 0) (Set.Ici 0) 0 :=
      hd.1.congr (fun t ht ↦ (hconst t ht).1.symm) (hconst 0 le_rfl).1.symm
    have hS0_d : HasDerivWithinAt (fun _ : ℝ ↦ u.S₀)
        (-preisachOp Rnat Rint q u.r₀ (preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u) 0 *
          preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u 0 *
          preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u 0 -
          ρ * preisachTrajectoryS hR₀ hR hρ₀ hρ₁ hq u 0 + ρ) (Set.Ici 0) 0 :=
      hd.2.congr (fun t ht ↦ (hconst t ht).2.symm) (hconst 0 le_rfl).2.symm
    have hOp0 : preisachOp Rnat Rint q u.r₀ (preisachTrajectoryI hR₀ hR hρ₀ hρ₁ hq u) 0 =
        preisachOp Rnat Rint q u.r₀ (fun _ ↦ u.I₀) 0 := by
      rw [preisachOp_def, preisachOp_def]
      congr 2
      refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
      have hr₀_01 : 0 ≤ u.r₀ α ∧ u.r₀ α ≤ 1 := by
        rcases (u.compat.2 α hα).1 with h | h <;> exact ⟨by linarith, by linarith⟩
      congr 1
      exact preisachState_congr_I hr₀_01.1 hr₀_01.2
        (fun τ hτ ↦ (hconst τ (le_antisymm hτ.2 hτ.1 ▸ le_rfl)).1)
    rw [hOp0, hspec.1, hspec.2.1] at hI0_d hS0_d
    have hu := uniqueDiffWithinAt_Ici (0 : ℝ)
    have hcI := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) u.I₀
    have hcS := hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) u.S₀
    exact ⟨(hI0_d.derivWithin hu).symm.trans (hcI.derivWithin hu),
      (hS0_d.derivWithin hu).symm.trans (hcS.derivWithin hu)⟩

theorem isPreisachEquilibrium_iff_infectionFree_of_I_zero {Rnat Rint ρ : ℝ} (hρ : 0 < ρ)
    (q : ℝ × ℝ → ℝ) (u : PreisachPhasePoint) (hI : u.I₀ = 0) :
    IsPreisachEquilibrium Rnat Rint ρ q u ↔ u.S₀ = 1 := by
  rw [isPreisachEquilibrium_def]
  simp only [hI, mul_zero, sub_zero]
  constructor
  · rintro ⟨_, hS⟩
    nlinarith
  · intro hS
    refine ⟨trivial, ?_⟩
    rw [hS]
    ring

theorem infectionFreeEquilibrium_isEquilibrium (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) :
    IsPreisachEquilibrium Rnat Rint ρ q infectionFreeEquilibrium := by
  simp [isPreisachEquilibrium_def]

/-- A `T`-periodic solution `(I, S)` on `ℝ` (`T > 0`) of the SIR–Preisach system with initial
state `u.r₀`, returning to `u` after period `T`. -/
def IsPreisachPeriodicSolution (Rnat Rint ρ : ℝ) (q : ℝ × ℝ → ℝ) (u : PreisachPhasePoint)
    (I S : ℝ → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
  I 0 = u.I₀ ∧ S 0 = u.S₀ ∧
  (∀ t : ℝ, I (t + T) = I t ∧ S (t + T) = S t) ∧
  IsPreisachSIRSolution Rnat Rint ρ q u.r₀ I S ∧
  (∀ α ∈ preisachTriangle, preisachState u.r₀ I T α = u.r₀ α)

/-- Along any `T`-periodic solution in `U`, the effective reproduction number
`R(t) = 𝓡[u.r₀; I](t)` is `T`-periodic on `[0, ∞)` (`R(t + T) = R(t)`). -/
theorem isPreisachPeriodicSolution_reproduction_periodic {Rnat Rint ρ : ℝ} (q : ℝ × ℝ → ℝ)
    {u : PreisachPhasePoint} {I S : ℝ → ℝ} {T : ℝ}
    (hper : IsPreisachPeriodicSolution Rnat Rint ρ q u I S T) :
    ∀ t : ℝ, 0 ≤ t →
      preisachOp Rnat Rint q u.r₀ I (t + T) = preisachOp Rnat Rint q u.r₀ I t := by
  intro t ht
  have hT := hper.1.le
  have h_add : preisachOp Rnat Rint q (preisachState u.r₀ I T) (fun τ ↦ I (T + τ)) t =
      preisachOp Rnat Rint q u.r₀ I (T + t) :=
    preisachOp_add q hT ht
      (hper.2.2.2.2.1.1.mono fun _ hx ↦ hT.trans hx.1)
  rw [add_comm t T, ← h_add, preisachOp_def, preisachOp_def]
  congr 2
  refine MeasureTheory.setIntegral_congr_fun measurableSet_preisachTriangle fun α hα ↦ ?_
  have hr₀_01 : 0 ≤ u.r₀ α ∧ u.r₀ α ≤ 1 := by
    rcases (u.compat.2 α hα).1 with h | h <;> exact ⟨by linarith, by linarith⟩
  have hr_per := hper.2.2.2.2.2 α hα
  have hr_per_nn : 0 ≤ preisachState u.r₀ I T α := hr_per ▸ hr₀_01.1
  have hr_per_le : preisachState u.r₀ I T α ≤ 1 := hr_per ▸ hr₀_01.2
  have hI_per : ∀ τ ∈ Set.Icc 0 t, I (T + τ) = I τ := fun τ _ ↦ by
    rw [add_comm T τ]; exact (hper.2.2.2.1 τ).1
  congr 1
  exact preisachState_congr hr_per hr_per_nn hr_per_le hI_per

end Papers.arxiv_2103_07989
