module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojan Mohar, "Min-max theorem for the game
   of Cops and Robber on geodesic spaces", arXiv:2112.03018, https://arxiv.org/abs/2112.03018.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03018.FiniteApprox
public import Papers.arxiv_2112_03018.GameDefs

/-!
# Finite Approximation Uniformity and Strategy Subdivision

This module formalizes the finite-game approximation theorems and robber-strategy subdivision
results for the game of Cops and Robber on compact geodesic spaces (Section 5 of Bojan Mohar,
*Min-max theorem for the game of Cops and Robber on geodesic spaces*, `arXiv:2112.03018`).

## Main declarations

* **Pointwise, Uniform, and Fixed-Agility Finite Approximations**:
  - `Papers.arxiv_2112_03018.exists_finiteVal_approx_stdVal`: pointwise `ε`-approximation of
    the standard game value `stdVal r c` by a finite game `finiteVal N r c τ`.
  - `Papers.arxiv_2112_03018.exists_finiteVal_approx_stdVal_of_ge_duration`: uniform
    `ε`-approximation of `stdVal r c` across all initial positions `(r, c)` by a single finite
    game `(N, τ)` of duration at least `T₀ > 0`.
  - `Papers.arxiv_2112_03018.isClosed_stdVal_eq_zero`: closedness of the set of positions with
    `stdVal r c = 0`.
  - `Papers.arxiv_2112_03018.exists_forall_isEpsApprox`: uniform `N₀`-step `ε`-approximation of
    `infVal r c τ` across all initial positions for any agility `τ`.
  - `Papers.arxiv_2112_03018.exists_forall_isEpsApprox_of_isAgility`: duration-bounded version
    for standard agilities `IsAgility τ`.
- `Papers.arxiv_2112_03018.exists_trajectory_of_path`: constructing a realized game
  `trajectory` from a finite valid robber/cop step sequence.
* **Subdivision of Robber Strategies**:
  - `Papers.arxiv_2112_03018.exists_robberMoveStrategy_subdiv`: transferring a robber move
    strategy from `τ` to a decreasing subdivision `τ'` without lowering the infimum over cop
    strategies.
  - `Papers.arxiv_2112_03018.exists_robberStrategy_subdiv`: full-strategy version for
    `gameOutcome`.
  - `Papers.arxiv_2112_03018.valCFrom_le_of_isSubdivision`,
    `Papers.arxiv_2112_03018.valCAt_le_of_isSubdivision`: monotonicity of `valCFrom` and `valCAt`
    under decreasing subdivisions.
  - `Papers.arxiv_2112_03018.exists_decreasing_subdivision_valCAt`,
    `Papers.arxiv_2112_03018.valC_eq_sSup_decreasing`: reduction of `valC` to strictly
    decreasing agilities.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`, Section 5:
  - Lemma `\label{lem:subdivide tau}` and Lemma `\label{lem:subdivide strategies}`(b):
    `Papers.arxiv_2112_03018.finiteVal_le_of_isFiniteSubdivision` and
    `Papers.arxiv_2112_03018.infVal_le_of_isSubdivision` (proved in `FiniteApprox.lean`).
  - Lemma `\label{lem:approx_RC}`: `Papers.arxiv_2112_03018.exists_finiteVal_approx_stdVal`.
  - Corollary `\label{cor:approx_allRC}` and closedness of cop-winning positions (line 367):
    `Papers.arxiv_2112_03018.exists_finiteVal_approx_stdVal_of_ge_duration`,
    `Papers.arxiv_2112_03018.isClosed_stdVal_eq_zero`.
  - Uniform fixed-agility approximation (used in Section 7):
    `Papers.arxiv_2112_03018.exists_forall_isEpsApprox`,
    `Papers.arxiv_2112_03018.exists_forall_isEpsApprox_of_isAgility`.
  - Lemma `\label{lem:subdivide strategies}`(a) and reduction to decreasing agilities:
    `Papers.arxiv_2112_03018.exists_robberMoveStrategy_subdiv`,
    `Papers.arxiv_2112_03018.exists_robberStrategy_subdiv`,
    `Papers.arxiv_2112_03018.valCFrom_le_of_isSubdivision`,
    `Papers.arxiv_2112_03018.valCAt_le_of_isSubdivision`,
    `Papers.arxiv_2112_03018.exists_decreasing_subdivision_valCAt`,
    `Papers.arxiv_2112_03018.valC_eq_sSup_decreasing`.

## Formalization Notes

* In Lemma `\label{lem:approx_RC}`, the preprint repeats "for any initial position $(r, c)$"
  inside the existential quantification; as its proof reflects, `(N, τ)` depends on `(r, c)`
  (`exists_finiteVal_approx_stdVal`), whereas uniform approximation over all `(r, c)` is the
  content of Corollary `\label{cor:approx_allRC}` (`exists_finiteVal_approx_stdVal_of_ge_duration`).
- In Corollary `\label{cor:approx_allRC}`, taking a common subdivision of the finite-net
  agilities requires them to share a common duration `T★ ≥ T₀`; the formalization chooses one
  duration `T★` uniformly valid on the finite net before applying
  `exists_finite_common_subdivision_finset`.
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Pointwise, Uniform, and Fixed-Agility Finite Approximations -/

section PointwiseApprox

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

private lemma exists_finiteVal_approx_stdVal_at_ge_duration {ε T₀ : ℝ} (hε : 0 < ε)
    (hT₀ : 0 < T₀) (r : X) (c : Fin k → X) :
    ∃ (N : ℕ) (τ : ℕ → ℝ) (T : ℝ),
      T₀ ≤ T ∧ IsPosAgility τ ∧ partialSum τ N = T ∧
        stdVal r c - ε < finiteVal N r c τ ∧ finiteVal N r c τ < stdVal r c + ε := by
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_durationVal_stdVal r c) ε hε
  let T : ℝ := max T₀ T₁
  have hT_pos : 0 < T := lt_of_lt_of_le hT₀ (le_max_left _ _)
  have hT_dist := hT₁ T (le_max_right _ _)
  have hdur_ge : stdVal r c ≤ durationVal r c T := stdVal_le_durationVal r c hT_pos
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hdur_ge)] at hT_dist
  have hdur_lt : durationVal r c T < stdVal r c + ε := by linarith
  have hne : {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ),
      IsPosAgility τ ∧ partialSum τ N = T ∧ v = finiteVal N r c τ}.Nonempty :=
    ⟨finiteVal 1 r c (constAgility T), 1, constAgility T,
      fun _ ↦ by rw [constAgility_apply]; exact hT_pos,
      by simp [partialSum_def, constAgility_apply], rfl⟩
  have hbdd : BddAbove {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ),
      IsPosAgility τ ∧ partialSum τ N = T ∧ v = finiteVal N r c τ} :=
    ⟨copDist r c, by rintro _ ⟨N, τ, _, _, rfl⟩; exact finiteVal_le_copDist N r c τ⟩
  have hlt_sup : durationVal r c T - ε < durationVal r c T := by linarith
  rw [durationVal_def, lt_csSup_iff hbdd hne] at hlt_sup
  rcases hlt_sup with ⟨_, ⟨N, τ, hτ, hsum, rfl⟩, hgt⟩
  have hle_dur : finiteVal N r c τ ≤ durationVal r c T := finiteVal_le_durationVal hτ hsum r c
  rw [← durationVal_def] at hgt
  exact ⟨N, τ, T, le_max_left _ _, hτ, hsum, by linarith, by linarith⟩

/-- Pointwise finite-game approximation of `stdVal`: for every `ε > 0` and initial position
`(r, c)`, there exist `N : ℕ` and a positive agility `τ` such that `finiteVal N r c τ` lies
within `ε` of `stdVal r c`. -/
theorem exists_finiteVal_approx_stdVal {ε : ℝ} (hε : 0 < ε) (r : X) (c : Fin k → X) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧
      stdVal r c - ε < finiteVal N r c τ ∧ finiteVal N r c τ < stdVal r c + ε := by
  obtain ⟨N, τ, _, _, hτ, _, hlo, hhi⟩ :=
    exists_finiteVal_approx_stdVal_at_ge_duration hε one_pos r c
  exact ⟨N, τ, hτ, hlo, hhi⟩

/-- The set of initial positions `(r, c)` with `stdVal r c = 0` is closed in `X × (Fin k → X)`. -/
theorem isClosed_stdVal_eq_zero :
    IsClosed {p : X × (Fin k → X) | stdVal p.1 p.2 = 0} :=
  isClosed_singleton.preimage continuous_stdVal

end PointwiseApprox

section UniformApprox

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [TauCeti.IsGeodesicSpace X]
  {k : ℕ} [NeZero k]

/-- Uniform finite-game approximation of `stdVal` with arbitrary minimum duration `T₀ > 0`:
for every `ε > 0` and `T₀ > 0`, a single finite game `(N, τ)` with `T₀ ≤ partialSum τ N`
`ε`-approximates `stdVal r c` simultaneously for all initial positions `(r, c)`. -/
theorem exists_finiteVal_approx_stdVal_of_ge_duration {ε T₀ : ℝ} (hε : 0 < ε) (hT₀ : 0 < T₀) :
    ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧ T₀ ≤ partialSum τ N ∧
      ∀ (r : X) (c : Fin k → X),
        stdVal r c - ε < finiteVal N r c τ ∧ finiteVal N r c τ < stdVal r c + ε := by
  classical
  have hcov : (Set.univ : Set (X × (Fin k → X))) ⊆
      ⋃ p : X × (Fin k → X), Metric.ball p (ε / 8) :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X × (Fin k → X) ↦ Metric.ball p (ε / 8)) (fun _ ↦ Metric.isOpen_ball) hcov
  by_cases hne : s.Nonempty
  · have hp_time : ∀ p : X × (Fin k → X),
        ∃ T_p : ℝ, 0 < T_p ∧ durationVal p.1 p.2 T_p < stdVal p.1 p.2 + ε / 4 := by
      intro p
      obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_durationVal_stdVal p.1 p.2)
        (ε / 4) (by positivity)
      refine ⟨max 1 T₁, by positivity, ?_⟩
      have h := hT₁ (max 1 T₁) (le_max_right _ _)
      have hle := stdVal_le_durationVal p.1 p.2 (by positivity : (0 : ℝ) < max 1 T₁)
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)] at h
      linarith
    choose T_p hT_p_pos hT_p_lt using hp_time
    let T_star : ℝ := max T₀ (s.sup' hne T_p)
    have hT_star_pos : 0 < T_star := lt_of_lt_of_le hT₀ (le_max_left _ _)
    have hp_real : ∀ p : X × (Fin k → X),
        ∃ (N_p : ℕ) (τ_p : ℕ → ℝ), IsPosAgility τ_p ∧ partialSum τ_p N_p = T_star ∧
          durationVal p.1 p.2 T_star - ε / 4 < finiteVal N_p p.1 p.2 τ_p := by
      intro p
      have hne_set : {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ),
          IsPosAgility τ ∧ partialSum τ N = T_star ∧ v = finiteVal N p.1 p.2 τ}.Nonempty :=
        ⟨finiteVal 1 p.1 p.2 (constAgility T_star), 1, constAgility T_star,
          fun _ ↦ by rw [constAgility_apply]; exact hT_star_pos,
          by simp [partialSum_def, constAgility_apply], rfl⟩
      have hbdd_set : BddAbove {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ),
          IsPosAgility τ ∧ partialSum τ N = T_star ∧ v = finiteVal N p.1 p.2 τ} :=
        ⟨copDist p.1 p.2, by rintro _ ⟨N, τ, _, _, rfl⟩; exact finiteVal_le_copDist N p.1 p.2 τ⟩
      have hlt_sup : durationVal p.1 p.2 T_star - ε / 4 < durationVal p.1 p.2 T_star := by linarith
      rw [durationVal_def, lt_csSup_iff hbdd_set hne_set] at hlt_sup
      rcases hlt_sup with ⟨_, ⟨N_p, τ_p, hτ_p, hsum_p, rfl⟩, hgt⟩
      exact ⟨N_p, τ_p, hτ_p, hsum_p, hgt⟩
    choose N_p τ_p hτ_p_pos hτ_p_sum hτ_p_gt using hp_real
    obtain ⟨N, τ, hτ_pos, hτ_sum, hsub⟩ :=
      exists_finite_common_subdivision_finset s hne N_p τ_p T_star
        (fun p _ ↦ hτ_p_pos p) (fun p _ ↦ hτ_p_sum p)
    refine ⟨N, τ, hτ_pos, hτ_sum.symm ▸ le_max_left _ _, fun r c ↦ ?_⟩
    have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (ε / 8) := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, hdist⟩
    have hpT : T_p p ≤ T_star := (Finset.le_sup' T_p hp).trans (le_max_right _ _)
    have hdur_p : durationVal p.1 p.2 T_star < stdVal p.1 p.2 + ε / 4 :=
      (durationVal_anti p.1 p.2 (hT_p_pos p) hpT).trans_lt (hT_p_lt p)
    have hsub_p := finiteVal_le_of_isFiniteSubdivision hτ_pos (hτ_p_pos p) (hsub p hp) p.1 p.2
    have hlo_p : stdVal p.1 p.2 - ε / 4 < finiteVal N p.1 p.2 τ := by
      have := stdVal_le_durationVal p.1 p.2 hT_star_pos
      linarith [hτ_p_gt p]
    have hhi_p : finiteVal N p.1 p.2 τ < stdVal p.1 p.2 + ε / 4 :=
      (finiteVal_le_durationVal hτ_pos hτ_sum p.1 p.2).trans_lt hdur_p
    have hdp : dist (r, c) p < ε / 8 := Metric.mem_ball.mp hdist
    have h1 := abs_stdVal_sub_le_two_mul_dist r p.1 c p.2
    have h2 := abs_finiteVal_sub_le_two_mul_dist N r p.1 c p.2 τ
    rw [abs_sub_le_iff] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · refine ⟨1, constAgility T₀, fun _ ↦ by rw [constAgility_apply]; exact hT₀,
      by simp [partialSum_def, constAgility_apply], fun r c ↦ ?_⟩
    exfalso
    have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (ε / 8) := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, _⟩
    exact hne ⟨p, hp⟩

/-- Uniform finite-step `ε`-approximation for a fixed agility `τ`: for every `ε > 0`, there
exists `N₀ : ℕ` such that for all `N ≥ N₀` and every `(r, c)`, `finiteVal N r c τ - infVal r c τ
< ε`. -/
theorem exists_forall_isEpsApprox {ε : ℝ} (hε : 0 < ε) (τ : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (r : X) (c : Fin k → X), finiteVal N r c τ - infVal r c τ < ε := by
  classical
  have hcov : (Set.univ : Set (X × (Fin k → X))) ⊆
      ⋃ p : X × (Fin k → X), Metric.ball p (ε / 8) :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X × (Fin k → X) ↦ Metric.ball p (ε / 8)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hp_approx : ∀ p : X × (Fin k → X),
      ∃ N_p : ℕ, finiteVal N_p p.1 p.2 τ - infVal p.1 p.2 τ < ε / 2 := fun p ↦ by
    obtain ⟨N_p, hN_p⟩ := exists_isEpsApprox (half_pos hε) p.1 p.2 τ
    rw [isEpsApprox_iff] at hN_p
    exact ⟨N_p, hN_p⟩
  choose N_p hN_p using hp_approx
  let N₀ : ℕ := s.sup N_p
  refine ⟨N₀, fun N hN r c ↦ ?_⟩
  have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (ε / 8) := hs (Set.mem_univ _)
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨p, hp, hdist⟩
  have hpN : N_p p ≤ N := (Finset.le_sup hp).trans hN
  have hanti : finiteVal N p.1 p.2 τ ≤ finiteVal (N_p p) p.1 p.2 τ :=
    finiteVal_le_of_le hpN p.1 p.2 τ
  have hdp : dist (r, c) p < ε / 8 := Metric.mem_ball.mp hdist
  have hdp' : dist p (r, c) < ε / 8 := by rwa [dist_comm]
  have h1 := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist N r p.1 c p.2 τ)).1
  have h2 := (abs_sub_le_iff.mp (abs_infVal_sub_le_two_mul_dist p.1 r p.2 c τ)).1
  linarith [hN_p p]

/-- Uniform finite-step `ε`-approximation with a duration lower bound `T₀` for any standard
agility `τ`. -/
theorem exists_forall_isEpsApprox_of_isAgility {ε : ℝ} (hε : 0 < ε) (T₀ : ℝ) {τ : ℕ → ℝ}
    (hτ : IsAgility τ) :
    ∃ N₀ : ℕ, T₀ ≤ partialSum τ N₀ ∧
      ∀ N ≥ N₀, ∀ (r : X) (c : Fin k → X), finiteVal N r c τ - infVal r c τ < ε := by
  obtain ⟨N₁, hN₁⟩ := exists_forall_isEpsApprox (X := X) (k := k) hε τ
  obtain ⟨N₂, hN₂⟩ := hτ.exists_partialSum_ge T₀
  refine ⟨max N₁ N₂, hN₂.trans (partialSum_mono hτ.isNonneg (le_max_right N₁ N₂)),
    fun N hN r c ↦ hN₁ N ((le_max_left N₁ N₂).trans hN) r c⟩

end UniformApprox

/-! ### 2. Subdivision of Robber Strategies -/

section StrategySubdivision

section ReachableAndBlockHelpers

private inductive Reachable {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (s : RobberMoveStrategy X k) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ) :
    ℕ → X → (Fin k → X) → Prop
  | base : Reachable s r₀ c₀ τ 0 r₀ c₀
  | step {n : ℕ} {r : X} {c c' : Fin k → X} :
      Reachable s r₀ c₀ τ n r c →
      (∀ i, dist (c i) (c' i) ≤ τ n) →
      Reachable s r₀ c₀ τ (n + 1) (s.move r c (shift^[n] τ)) c'

private lemma exists_path_of_reachable {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    {s : RobberMoveStrategy X k} {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ}
    {n : ℕ} {r : X} {c : Fin k → X} (hreach : Reachable s r₀ c₀ τ n r c) :
    ∃ (rs : ℕ → X) (cs : ℕ → Fin k → X),
      rs 0 = r₀ ∧ cs 0 = c₀ ∧ rs n = r ∧ cs n = c ∧
        ∀ m < n, rs (m + 1) = s.move (rs m) (cs m) (shift^[m] τ) ∧
          ∀ i, dist (cs m i) (cs (m + 1) i) ≤ τ m := by
  induction hreach with
  | base =>
    exact ⟨fun _ ↦ r₀, fun _ ↦ c₀, rfl, rfl, rfl, rfl, fun m hm ↦ absurd hm (Nat.not_lt_zero m)⟩
  | @step n r c c' _ hdist ih =>
    rcases ih with ⟨rs, cs, hrs0, hcs0, hrsn, hcsn, hstep⟩
    refine ⟨fun m ↦ if m ≤ n then rs m else s.move r c (shift^[n] τ),
      fun m ↦ if m ≤ n then cs m else c',
      by simp [hrs0], by simp [hcs0], by simp, by simp, fun m hm ↦ ?_⟩
    by_cases hlt : m < n
    · simp only [hlt.le, show m + 1 ≤ n by omega, ↓reduceIte]
      exact hstep m hlt
    · have hm_eq : m = n := by omega
      subst hm_eq
      refine ⟨?_, ?_⟩
      · simp only [le_refl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, hrsn, hcsn]
      · simpa only [le_refl, show ¬ m + 1 ≤ m by omega, ↓reduceIte, hcsn] using hdist

/-- Given a finite path `(rs, cs)` satisfying the robber strategy moves and cop step bounds,
construct a `CopStrategy` realizing `(r, c)` at some finite step along a `trajectory`. -/
lemma exists_trajectory_of_path {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (s : RobberMoveStrategy X k) (r₀ : X) (c₀ : Fin k → X) (τ : ℕ → ℝ)
    (r : X) (c : Fin k → X) (n : ℕ) :
    ∀ (rs : ℕ → X) (cs : ℕ → Fin k → X),
      rs 0 = r₀ → cs 0 = c₀ → rs n = r → cs n = c →
      (∀ m < n, rs (m + 1) = s.move (rs m) (cs m) (shift^[m] τ) ∧
        ∀ i, dist (cs m i) (cs (m + 1) i) ≤ τ m) →
      ∃ (n' : ℕ) (q : CopStrategy X k), trajectory r₀ c₀ τ s q n' = (r, c) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro rs cs hrs0 hcs0 hrsn hcsn hstep
    by_cases hrep : ∃ m₁ < n, ∃ m₂ < n, m₁ < m₂ ∧
        rs (m₁ + 1) = rs (m₂ + 1) ∧ cs m₁ = cs m₂ ∧ shift^[m₁] τ = shift^[m₂] τ
    · rcases hrep with ⟨m₁, hm₁, m₂, hm₂, h12, hr_eq, hc_eq, hτ_eq⟩
      let d : ℕ := m₂ - m₁
      let n' : ℕ := n - d
      have hn'_lt : n' < n := by omega
      let idx : ℕ → ℕ := fun m ↦ if m ≤ m₁ then m else m + d
      have hidx_n' : idx n' = n := by
        dsimp only [idx]
        rw [ite_eq_right (by omega)]
        omega
      have hshift_eq : ∀ m, m₁ < m → shift^[m] τ = shift^[m + d] τ := by
        intro m hm
        have h1 : m = (m - m₁) + m₁ := by omega
        have h2 : m + d = (m - m₁) + m₂ := by omega
        conv_lhs => rw [h1, Function.iterate_add_apply, hτ_eq]
        conv_rhs => rw [h2, Function.iterate_add_apply]
      refine ih n' hn'_lt (fun m ↦ rs (idx m)) (fun m ↦ cs (idx m))
        (by simp [idx, hrs0]) (by simp [idx, hcs0])
        (by rw [hidx_n', hrsn]) (by rw [hidx_n', hcsn]) fun m hm ↦ ?_
      by_cases hm_lt : m < m₁
      · simp only [idx, hm_lt.le, show m + 1 ≤ m₁ by omega, ↓reduceIte]
        exact hstep m (by omega)
      · by_cases hm_eq : m = m₁
        · have hidx_m : idx m = m₁ := by simp [idx, hm_eq]
          have hidx_succ : idx (m + 1) = m₂ + 1 := by
            simp only [idx, show ¬ m + 1 ≤ m₁ by omega, ↓reduceIte]
            omega
          rw [hidx_m, hidx_succ]
          refine ⟨?_, fun i ↦ ?_⟩
          · rw [← hr_eq, hm_eq]
            exact (hstep m₁ hm₁).1
          · rw [hc_eq]
            have hτm : τ m = τ m₂ := by
              have h0 := congrFun hτ_eq 0
              simpa [shift_iterate, hm_eq] using h0
            rw [hτm]
            exact (hstep m₂ hm₂).2 i
        · have hm_gt : m₁ < m := by omega
          have hidx_m : idx m = m + d := by simp [idx, show ¬ m ≤ m₁ by omega]
          have hidx_succ : idx (m + 1) = m + d + 1 := by
            simp only [idx, show ¬ m + 1 ≤ m₁ by omega, ↓reduceIte]
            omega
          rw [hidx_m, hidx_succ]
          have hsh := hshift_eq m hm_gt
          have hτm : τ m = τ (m + d) := by
            have h0 := congrFun hsh 0
            simpa [shift_iterate] using h0
          rw [hsh, hτm]
          exact hstep (m + d) (by omega)
    · push Not at hrep
      let q : CopStrategy X k :=
        { move := fun r' c' σ ↦
            let := Classical.propDecidable
            if h : ∃ m < n, r' = rs (m + 1) ∧ c' = cs m ∧ σ = shift^[m] τ then
              cs (@Nat.find _ (fun a ↦ Classical.propDecidable _) h + 1)
            else c'
          dist_move_le := fun r' c' σ hσ i ↦ by
            dsimp only
            split_ifs with h
            · have hspec := @Nat.find_spec _ (fun a ↦ Classical.propDecidable _) h
              have hm := hspec.1
              have hc' : c' = cs (@Nat.find _ (fun a ↦ Classical.propDecidable _) h) :=
                hspec.2.2.1
              have hσm : σ = shift^[@Nat.find _ (fun a ↦ Classical.propDecidable _) h] τ :=
                hspec.2.2.2
              have hτm : τ (@Nat.find _ (fun a ↦ Classical.propDecidable _) h) = σ 0 := by
                have h0 := congrFun hσm 0
                simpa [shift_iterate] using h0.symm
              calc
                dist (c' i) (cs (@Nat.find _ (fun a ↦ Classical.propDecidable _) h + 1) i)
                    = dist (cs (@Nat.find _ (fun a ↦ Classical.propDecidable _) h) i)
                        (cs (@Nat.find _ (fun a ↦ Classical.propDecidable _) h + 1) i) := by
                      exact congrArg (fun x ↦ dist (x i) _) hc'
                _ ≤ τ (@Nat.find _ (fun a ↦ Classical.propDecidable _) h) := (hstep _ hm).2 i
                _ = σ 0 := hτm
            · simpa only [dist_self] using hσ }
      have htraj : ∀ m ≤ n, trajectory r₀ c₀ τ s q m = (rs m, cs m) := by
        intro m
        induction m with
        | zero => intro _; exact Prod.ext hrs0.symm hcs0.symm
        | succ m ihm =>
          intro hm_le
          have hm : m < n := Nat.lt_of_succ_le hm_le
          rw [trajectory_succ, ihm hm.le]
          dsimp only
          have hrob : s.move (rs m) (cs m) (shift^[m] τ) = rs (m + 1) := (hstep m hm).1.symm
          rw [hrob]
          refine Prod.ext rfl ?_
          dsimp only [q]
          have hex : ∃ m' < n,
              rs (m + 1) = rs (m' + 1) ∧ cs m = cs m' ∧ shift^[m] τ = shift^[m'] τ :=
            ⟨m, hm, rfl, rfl, rfl⟩
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hspec := @Nat.find_spec _ (fun a ↦ Classical.propDecidable _) hex
          have hfind_eq : @Nat.find _ (fun a ↦ Classical.propDecidable _) hex = m := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hrep _ hspec.1 m hm hlt hspec.2.1.symm hspec.2.2.1.symm hspec.2.2.2.symm
            · exact hrep m hm _ hspec.1 hgt hspec.2.1 hspec.2.2.1 hspec.2.2.2
          rw [hfind_eq]
      exact ⟨n, q, (htraj n (le_refl n)).trans (Prod.ext hrsn hcsn)⟩

private lemma le_copDist_of_reachable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    {s : RobberMoveStrategy X k} {r₀ : X} {c₀ : Fin k → X} {τ : ℕ → ℝ}
    {n : ℕ} {r : X} {c : Fin k → X} (hreach : Reachable s r₀ c₀ τ n r c) :
    (⨅ q : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ s q) ≤ copDist r c := by
  obtain ⟨rs, cs, hrs0, hcs0, hrsn, hcsn, hstep⟩ := exists_path_of_reachable hreach
  obtain ⟨n', q, hq⟩ := exists_trajectory_of_path s r₀ c₀ τ r c n rs cs hrs0 hcs0 hrsn hcsn hstep
  have hbdd : BddBelow (Set.range fun q' : CopStrategy X k ↦ gameOutcomeFrom r₀ c₀ τ s q') :=
    ⟨0, Set.forall_mem_range.2 fun q' ↦ gameOutcomeFrom_nonneg r₀ c₀ τ s q'⟩
  refine (ciInf_le hbdd q).trans ?_
  have hstep_le := gameOutcomeFrom_le_step r₀ c₀ τ s q n'
  rwa [hq] at hstep_le

private def blockElapsed (kB : ℕ → ℕ) (τ' : ℕ → ℝ) (n j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico (kB n) j, τ' l

private def blockRem (kB : ℕ → ℕ) (τ' : ℕ → ℝ) (n j : ℕ) : ℝ :=
  ∑ l ∈ Finset.Ico j (kB (n + 1)), τ' l

private lemma blockElapsed_nonneg {kB : ℕ → ℕ} {τ' : ℕ → ℝ} (hτ' : ∀ l, 0 ≤ τ' l)
    (n j : ℕ) : 0 ≤ blockElapsed kB τ' n j :=
  Finset.sum_nonneg fun l _ ↦ hτ' l

private lemma blockRem_nonneg {kB : ℕ → ℕ} {τ' : ℕ → ℝ} (hτ' : ∀ l, 0 ≤ τ' l)
    (n j : ℕ) : 0 ≤ blockRem kB τ' n j :=
  Finset.sum_nonneg fun l _ ↦ hτ' l

private lemma blockElapsed_add_blockRem {kB : ℕ → ℕ} {τ' τ : ℕ → ℝ}
    (hsum : ∀ m, ∑ l ∈ Finset.Ico (kB m) (kB (m + 1)), τ' l = τ m)
    {n j : ℕ} (hj1 : kB n ≤ j) (hj2 : j ≤ kB (n + 1)) :
    blockElapsed kB τ' n j + blockRem kB τ' n j = τ n := by
  dsimp only [blockElapsed, blockRem]
  rw [Finset.sum_Ico_consecutive τ' hj1 hj2, hsum n]

private lemma blockElapsed_succ {kB : ℕ → ℕ} (τ' : ℕ → ℝ) {n j : ℕ} (hj : kB n ≤ j) :
    blockElapsed kB τ' n (j + 1) = blockElapsed kB τ' n j + τ' j := by
  dsimp only [blockElapsed]
  rw [Finset.sum_Ico_succ_top hj]

private lemma blockRem_eq_add_succ {kB : ℕ → ℕ} (τ' : ℕ → ℝ) {n j : ℕ} (hj : j < kB (n + 1)) :
    blockRem kB τ' n j = τ' j + blockRem kB τ' n (j + 1) := by
  dsimp only [blockRem]
  rw [Finset.sum_eq_sum_Ico_succ_bot hj]

private lemma blockRem_self {kB : ℕ → ℕ} {τ' τ : ℕ → ℝ}
    (hsum : ∀ m, ∑ l ∈ Finset.Ico (kB m) (kB (m + 1)), τ' l = τ m) (n : ℕ) :
    blockRem kB τ' n (kB n) = τ n := by
  dsimp only [blockRem]
  exact hsum n

private lemma blockElapsed_self (kB : ℕ → ℕ) (τ' : ℕ → ℝ) (n : ℕ) :
    blockElapsed kB τ' n (kB n) = 0 := by
  simp [blockElapsed]

private lemma blockRem_top (kB : ℕ → ℕ) (τ' : ℕ → ℝ) (n : ℕ) :
    blockRem kB τ' n (kB (n + 1)) = 0 := by
  simp [blockRem]

end ReachableAndBlockHelpers

section FixedStartSubdivision

variable {X : Type*} [MetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

/-- **Lemma 8 (a)**, fixed-start form: given a standard agility `τ`, a strictly decreasing
subdivision `τ'` of `τ`, an initial position `(r₀, c₀)`, and a robber move strategy `s` for `τ`,
there exists a robber move strategy `s'` for `τ'` whose infimal outcome over all cop strategies
is at least that of `s` under `τ`. -/
theorem exists_robberMoveStrategy_subdiv {τ τ' : ℕ → ℝ} (hτ : IsAgility τ)
    (hτ' : IsDecreasingAgility τ') (hsub : IsSubdivision τ' τ)
    (r₀ : X) (c₀ : Fin k → X) (s : RobberMoveStrategy X k) :
    ∃ s' : RobberMoveStrategy X k,
      (⨅ q : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ s q) ≤
        ⨅ q' : CopStrategy X k, gameOutcomeFrom r₀ c₀ τ' s' q' := by
  classical
  rcases (isSubdivision_def τ' τ).mp hsub with ⟨kB, hkB0, hkB_mono, hkB_sum⟩
  let Good (j : ℕ) (r : X) (c : Fin k → X) : Prop :=
    ∃ (n : ℕ) (r_b : X) (c_b : Fin k → X),
      kB n ≤ j ∧ j < kB (n + 1) ∧
      Reachable s r₀ c₀ τ n r_b c_b ∧
      dist r (s.move r_b c_b (shift^[n] τ)) ≤ blockRem kB τ' n j ∧
      ∀ i, dist (c_b i) (c i) ≤ blockElapsed kB τ' n j
  let s' : RobberMoveStrategy X k :=
    { move := fun r c σ ↦
        let := Classical.propDecidable
        if h : ∃ j : ℕ, σ = shift^[j] τ' ∧ Good j r c then
          let j := @Exists.choose _ (fun j ↦ σ = shift^[j] τ' ∧ Good j r c) h
          let hj := (@Exists.choose_spec _ (fun j ↦ σ = shift^[j] τ' ∧ Good j r c) h).2
          let n := hj.choose
          let r_b := hj.choose_spec.choose
          let c_b := hj.choose_spec.choose_spec.choose
          geodesicStep r (s.move r_b c_b (shift^[n] τ)) (τ' j)
        else r
      dist_move_le := fun r c σ hσ ↦ by
        dsimp only
        split_ifs with h
        · have hspec := @Exists.choose_spec _ (fun j ↦ σ = shift^[j] τ' ∧ Good j r c) h
          have hτ_eq : τ' (@Exists.choose _ (fun j ↦ σ = shift^[j] τ' ∧ Good j r c) h) = σ 0 := by
            have h0 := congrFun hspec.1 0
            simpa [shift_iterate] using h0.symm
          calc
            dist r (geodesicStep r _ (τ' (@Exists.choose _ _ h)))
                ≤ τ' (@Exists.choose _ _ h) := dist_geodesicStep_left (hτ_eq.symm ▸ hσ)
            _ = σ 0 := hτ_eq
        · simpa only [dist_self] using hσ }
  have hGood_traj : ∀ (q' : CopStrategy X k) (j : ℕ),
      Good j (trajectory r₀ c₀ τ' s' q' j).1 (trajectory r₀ c₀ τ' s' q' j).2 := by
    intro q' j
    induction j with
    | zero =>
      have hrem0 : blockRem kB τ' 0 0 = τ 0 := by
        simpa only [hkB0] using blockRem_self hkB_sum 0
      have hel0 : blockElapsed kB τ' 0 0 = 0 := by
        simpa only [hkB0] using blockElapsed_self kB τ' 0
      refine ⟨0, r₀, c₀, by omega, ?_, Reachable.base, ?_, fun i ↦ ?_⟩
      · have h01 : kB 0 < kB 1 := hkB_mono Nat.zero_lt_one
        rw [hkB0] at h01
        exact h01
      · rw [hrem0, Function.iterate_zero_apply]
        exact s.dist_move_le r₀ c₀ τ (hτ.nonneg 0)
      · rw [hel0, trajectory_zero, dist_self]
    | succ j ih =>
      set p := trajectory r₀ c₀ τ' s' q' j
      have hex : ∃ j' : ℕ, shift^[j] τ' = shift^[j'] τ' ∧ Good j' p.1 p.2 := ⟨j, rfl, ih⟩
      let j' := @Exists.choose _ (fun a ↦ shift^[j] τ' = shift^[a] τ' ∧ Good a p.1 p.2) hex
      have hspec :=
        @Exists.choose_spec _ (fun a ↦ shift^[j] τ' = shift^[a] τ' ∧ Good a p.1 p.2) hex
      have hj'_eq : j' = j := by
        have h0 := congrFun hspec.1 0
        simp only [shift_iterate, zero_add] at h0
        exact hτ'.injective h0.symm
      have hj_good : Good j' p.1 p.2 := hspec.2
      let n := hj_good.choose
      let r_b := hj_good.choose_spec.choose
      let c_b := hj_good.choose_spec.choose_spec.choose
      have hw := hj_good.choose_spec.choose_spec.choose_spec
      have hkn : kB n ≤ j := by rw [← hj'_eq]; exact hw.1
      have hkn1 : j < kB (n + 1) := by rw [← hj'_eq]; exact hw.2.1
      have hreach : Reachable s r₀ c₀ τ n r_b c_b := hw.2.2.1
      have hdist_r : dist p.1 (s.move r_b c_b (shift^[n] τ)) ≤ blockRem kB τ' n j := by
        rw [← hj'_eq]; exact hw.2.2.2.1
      have hdist_c : ∀ i, dist (c_b i) (p.2 i) ≤ blockElapsed kB τ' n j := by
        rw [← hj'_eq]; exact hw.2.2.2.2
      let r_t := s.move r_b c_b (shift^[n] τ)
      have hr'_eq : (trajectory r₀ c₀ τ' s' q' (j + 1)).1 =
          geodesicStep p.1 r_t (τ' j) := by
        rw [trajectory_succ]
        change s'.move p.1 p.2 (shift^[j] τ') = geodesicStep p.1 r_t (τ' j)
        dsimp only [s']
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact congrArg (geodesicStep p.1 r_t) (congrArg τ' hj'_eq)
      have hdist_r' : dist (trajectory r₀ c₀ τ' s' q' (j + 1)).1 r_t =
          max 0 (dist p.1 r_t - τ' j) := by
        rw [hr'_eq, geodesicStep_dist_right (hτ'.isAgility.nonneg j)]
      have hdist_c' : ∀ i, dist (c_b i) ((trajectory r₀ c₀ τ' s' q' (j + 1)).2 i) ≤
          blockElapsed kB τ' n (j + 1) := by
        intro i
        have hstep_c := trajectory_cop_dist_le r₀ c₀ s' q' (hτ'.isAgility.nonneg j) (n := j) i
        change dist (p.2 i) ((trajectory r₀ c₀ τ' s' q' (j + 1)).2 i) ≤ τ' j at hstep_c
        rw [blockElapsed_succ τ' hkn]
        exact (dist_triangle (c_b i) (p.2 i) _).trans (add_le_add (hdist_c i) hstep_c)
      by_cases hlt_end : j + 1 < kB (n + 1)
      · refine ⟨n, r_b, c_b, by omega, hlt_end, hreach, ?_, hdist_c'⟩
        rw [hdist_r']
        refine max_le (blockRem_nonneg hτ'.isAgility.nonneg n (j + 1)) ?_
        have hrem_eq := blockRem_eq_add_succ τ' hkn1
        linarith
      · have heq_end : j + 1 = kB (n + 1) := by omega
        have hrem_j : blockRem kB τ' n j = τ' j := by
          rw [blockRem_eq_add_succ τ' hkn1, heq_end, blockRem_top, add_zero]
        have hdist_zero : dist (trajectory r₀ c₀ τ' s' q' (j + 1)).1 r_t = 0 := by
          rw [hdist_r', max_eq_left (sub_nonpos.mpr (hrem_j ▸ hdist_r))]
        have hr_next : (trajectory r₀ c₀ τ' s' q' (j + 1)).1 = r_t := dist_eq_zero.mp hdist_zero
        have hsum_eq : blockElapsed kB τ' n (j + 1) = τ n := by
          rw [heq_end]
          have := blockElapsed_add_blockRem hkB_sum (hkB_mono.monotone (Nat.le_succ n)) (le_refl _)
          rwa [blockRem_top, add_zero] at this
        have hdist_cb : ∀ i, dist (c_b i) ((trajectory r₀ c₀ τ' s' q' (j + 1)).2 i) ≤ τ n :=
          fun i ↦ hsum_eq ▸ hdist_c' i
        have hreach_next : Reachable s r₀ c₀ τ (n + 1)
            (trajectory r₀ c₀ τ' s' q' (j + 1)).1 (trajectory r₀ c₀ τ' s' q' (j + 1)).2 := by
          rw [hr_next]
          exact Reachable.step hreach hdist_cb
        have hrem_next : blockRem kB τ' (n + 1) (j + 1) = τ (n + 1) := by
          rw [heq_end]
          exact blockRem_self hkB_sum (n + 1)
        have hel_next : blockElapsed kB τ' (n + 1) (j + 1) = 0 := by
          rw [heq_end]
          exact blockElapsed_self kB τ' (n + 1)
        refine ⟨n + 1, (trajectory r₀ c₀ τ' s' q' (j + 1)).1,
          (trajectory r₀ c₀ τ' s' q' (j + 1)).2, heq_end.symm.le, ?_, hreach_next, ?_, fun i ↦ ?_⟩
        · rw [heq_end]
          exact hkB_mono (Nat.lt_succ_self (n + 1))
        · rw [hrem_next]
          have hmove := s.dist_move_le (trajectory r₀ c₀ τ' s' q' (j + 1)).1
            (trajectory r₀ c₀ τ' s' q' (j + 1)).2 (shift^[n + 1] τ)
            (by simpa [shift_iterate] using hτ.nonneg (n + 1))
          simpa [shift_iterate] using hmove
        · rw [hel_next, dist_self]
  refine ⟨s', le_ciInf fun q' ↦ le_gameOutcomeFrom_iff.2 fun j ↦ ?_⟩
  set p := trajectory r₀ c₀ τ' s' q' j
  obtain ⟨n, r_b, c_b, hkn, hkn1, hreach, hdist_r, hdist_c⟩ := hGood_traj q' j
  let r_t := s.move r_b c_b (shift^[n] τ)
  let c_end : Fin k → X := fun i ↦ geodesicStep (p.2 i) r_t (blockRem kB τ' n j)
  have hrem_nn : 0 ≤ blockRem kB τ' n j := blockRem_nonneg hτ'.isAgility.nonneg n j
  have hdist_end : ∀ i, dist (c_b i) (c_end i) ≤ τ n := by
    intro i
    have h1 := hdist_c i
    have h2 : dist (p.2 i) (c_end i) ≤ blockRem kB τ' n j := dist_geodesicStep_left hrem_nn
    have hsum_eq := blockElapsed_add_blockRem hkB_sum hkn hkn1.le
    exact (dist_triangle (c_b i) (p.2 i) (c_end i)).trans (by linarith)
  have hreach_end : Reachable s r₀ c₀ τ (n + 1) r_t c_end := Reachable.step hreach hdist_end
  have hv_le := le_copDist_of_reachable hreach_end
  obtain ⟨i₀, hi₀⟩ := exists_copDist_eq p.1 p.2
  refine hv_le.trans ((copDist_le r_t c_end i₀).trans ?_)
  rw [hi₀, dist_comm r_t (c_end i₀), geodesicStep_dist_right hrem_nn]
  refine max_le dist_nonneg ?_
  have htri : dist (p.2 i₀) r_t ≤ dist (p.2 i₀) p.1 + dist p.1 r_t :=
    dist_triangle (p.2 i₀) p.1 r_t
  rw [dist_comm (p.2 i₀) p.1] at htri
  linarith

/-- Full-strategy version of `exists_robberMoveStrategy_subdiv` for `gameOutcome`: given a
standard agility `τ`, a strictly decreasing subdivision `τ'` of `τ`, and a robber strategy `s`,
there exists a robber strategy `s'` with the same starting position whose infimal outcome under
`τ'` is at least that of `s` under `τ`. -/
theorem exists_robberStrategy_subdiv {τ τ' : ℕ → ℝ} (hτ : IsAgility τ)
    (hτ' : IsDecreasingAgility τ') (hsub : IsSubdivision τ' τ) (s : RobberStrategy X k) :
    ∃ s' : RobberStrategy X k,
      (⨅ q : CopStrategy X k, gameOutcome τ s q) ≤
        ⨅ q' : CopStrategy X k, gameOutcome τ' s' q' := by
  obtain ⟨sM', hsM'⟩ := exists_robberMoveStrategy_subdiv hτ hτ' hsub s.initR s.initC s.moveStrat
  refine ⟨⟨s.initR, s.initC, sM'⟩, ?_⟩
  simpa only [gameOutcome_def] using hsM'

/-- Fixed-start monotonicity of `valCFrom` under strictly decreasing subdivisions:
`valCFrom r₀ c₀ τ ≤ valCFrom r₀ c₀ τ'`. -/
theorem valCFrom_le_of_isSubdivision {τ τ' : ℕ → ℝ} (hτ : IsAgility τ)
    (hτ' : IsDecreasingAgility τ') (hsub : IsSubdivision τ' τ) (r₀ : X) (c₀ : Fin k → X) :
    valCFrom r₀ c₀ τ ≤ valCFrom r₀ c₀ τ' := by
  rw [valCFrom_def]
  refine ciSup_le fun s ↦ ?_
  obtain ⟨s', hs'⟩ := exists_robberMoveStrategy_subdiv hτ hτ' hsub r₀ c₀ s
  refine hs'.trans (le_valCFrom_of_strategy s' fun q' ↦ ?_)
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ gameOutcomeFrom_nonneg _ _ _ _ _⟩ q'

end FixedStartSubdivision

section GlobalSubdivision

variable {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [TauCeti.IsGeodesicSpace X]
  {k : ℕ} [NeZero k]

/-- Monotonicity of `valCAt` under strictly decreasing subdivisions:
`\underline{\mathrm{Val}}_C(\tau) \le \underline{\mathrm{Val}}_C(\tau')`. -/
theorem valCAt_le_of_isSubdivision {τ τ' : ℕ → ℝ} (hτ : IsAgility τ)
    (hτ' : IsDecreasingAgility τ') (hsub : IsSubdivision τ' τ) :
    valCAt X k τ ≤ valCAt X k τ' := by
  rw [valCAt_def]
  refine ciSup_le fun s ↦ ?_
  obtain ⟨s', hs'⟩ := exists_robberStrategy_subdiv hτ hτ' hsub s
  refine hs'.trans (le_valCAt_of_strategy s' fun q' ↦ ?_)
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ gameOutcome_nonneg _ _ _⟩ q'

/-- Every standard agility `τ` admits a strictly decreasing standard agility subdivision `τ'`
with `valCAt X k τ ≤ valCAt X k τ'`. -/
theorem exists_decreasing_subdivision_valCAt {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    ∃ τ', IsDecreasingAgility τ' ∧ IsSubdivision τ' τ ∧ valCAt X k τ ≤ valCAt X k τ' := by
  obtain ⟨τ', hτ', hsub⟩ := exists_decreasing_subdivision hτ
  exact ⟨τ', hτ', hsub, valCAt_le_of_isSubdivision hτ hτ' hsub⟩

/-- The standard game lower value `valC X k` equals the supremum of `valCAt X k τ` over strictly
decreasing standard agilities. -/
theorem valC_eq_sSup_decreasing :
    valC X k = sSup (valCAt X k '' {τ | IsDecreasingAgility τ}) := by
  have hne_dec : (valCAt X k '' {τ | IsDecreasingAgility τ}).Nonempty :=
    ⟨valCAt X k (harmonicAgility 1), harmonicAgility 1,
      isDecreasingAgility_harmonicAgility one_pos, rfl⟩
  have hbdd_dec : BddAbove (valCAt X k '' {τ | IsDecreasingAgility τ}) :=
    ⟨Metric.diam (Set.univ : Set X), by rintro _ ⟨τ, _, rfl⟩; exact valCAt_le_diam τ⟩
  refine le_antisymm ?_ ?_
  · refine valC_le_iff.2 fun τ hτ ↦ ?_
    obtain ⟨τ', hτ', _, hle⟩ := exists_decreasing_subdivision_valCAt (X := X) (k := k) hτ
    exact hle.trans (le_csSup hbdd_dec ⟨τ', hτ', rfl⟩)
  · refine csSup_le hne_dec ?_
    rintro _ ⟨τ, hτ, rfl⟩
    exact le_valC_of_agility hτ.isAgility

end GlobalSubdivision

end StrategySubdivision

end Papers.arxiv_2112_03018

end
