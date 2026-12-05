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

public import Papers.arxiv_2112_03018.Agility
public import Papers.arxiv_2112_03018.GeodesicTools

/-!
# Finite-Game Approximation and Value Functions

This module formalizes finite-step and infinite-horizon value functions for Cops and Robber on
geodesic metric spaces (Section 4 of Bojan Mohar, *Min-max theorem for the game of Cops and
Robber on geodesic spaces*, `arXiv:2112.03018`), together with the generalized Bellman operator
underlying finite-subdivision monotonicity and the fixed-duration/standard value identity.

## Main declarations

* **Generalized Bellman Operator**:
  - `Papers.arxiv_2112_03018.bellmanVal`: `N`-step minimax Bellman operator with terminal
    payoff `f`.
  - `Papers.arxiv_2112_03018.abs_bellmanVal_sub_le_of_lipschitz`,
    `Papers.arxiv_2112_03018.abs_bellmanVal_sub_le_agilityL1Dist`: Lipschitz estimates in initial
    positions and `ℓ¹` agility prefixes.
  - `Papers.arxiv_2112_03018.bellmanVal_add`, `Papers.arxiv_2112_03018.bellmanVal_mono`,
    `Papers.arxiv_2112_03018.bellmanVal_add_const`,
    `Papers.arxiv_2112_03018.bellmanVal_le_elemSubdiv`,
    `Papers.arxiv_2112_03018.bellmanVal_le_of_isFiniteSubdivision`.
* **Finite-Step Value, Intermediate Value, Continuity, and Optimal Moves**:
  - `Papers.arxiv_2112_03018.finiteVal`, `Papers.arxiv_2112_03018.finiteValInter`,
    `Papers.arxiv_2112_03018.finiteValPath`.
  - `Papers.arxiv_2112_03018.finiteVal_le_copDist`,
    `Papers.arxiv_2112_03018.finiteVal_eq_finiteValInter`,
    `Papers.arxiv_2112_03018.finiteVal_eq_finiteValPath`,
    `Papers.arxiv_2112_03018.finiteVal_anti`, `Papers.arxiv_2112_03018.finiteVal_le_of_le`.
  - `Papers.arxiv_2112_03018.abs_finiteVal_sub_le_two_mul_dist`,
    `Papers.arxiv_2112_03018.continuous_finiteVal`,
    `Papers.arxiv_2112_03018.abs_finiteVal_sub_le_two_mul_agilityL1Dist`.
  - `Papers.arxiv_2112_03018.finiteVal_le_elemSubdiv`,
    `Papers.arxiv_2112_03018.finiteVal_le_of_isFiniteSubdivision`.
  - `Papers.arxiv_2112_03018.exists_optimal_cop_step`,
    `Papers.arxiv_2112_03018.exists_optimal_robber_step`,
    `Papers.arxiv_2112_03018.optCopStep`, `Papers.arxiv_2112_03018.optRobberStep`.
* **Infinite-Step, Fixed-Duration, and Standard Value Functions**:
  - `Papers.arxiv_2112_03018.infVal`, `Papers.arxiv_2112_03018.tendsto_finiteVal_infVal`,
    `Papers.arxiv_2112_03018.IsEpsApprox`, `Papers.arxiv_2112_03018.exists_isEpsApprox`,
    `Papers.arxiv_2112_03018.infVal_le_of_isSubdivision`.
  - `Papers.arxiv_2112_03018.durationVal`, `Papers.arxiv_2112_03018.durationVal_anti`,
    `Papers.arxiv_2112_03018.abs_durationVal_sub_le_two_mul_dist`,
    `Papers.arxiv_2112_03018.continuous_durationVal`.
  - `Papers.arxiv_2112_03018.stdVal`, `Papers.arxiv_2112_03018.tendsto_durationVal_stdVal`,
    `Papers.arxiv_2112_03018.abs_stdVal_sub_le_two_mul_dist`,
    `Papers.arxiv_2112_03018.continuous_stdVal`,
    `Papers.arxiv_2112_03018.stdVal_eq_sSup_infVal`.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`, Section 4:
  - Eq. (2): `finiteVal` (via `bellmanVal`).
  - Optimal finite-step move attainment (lines 231–235): `exists_optimal_cop_step`,
    `exists_optimal_robber_step`, `optCopStep`, `optRobberStep`.
  - Eq. (3): `finiteValInter`, `finiteValPath`.
  - Lemma `\label{lem:L1}`: `finiteVal_eq_finiteValInter`, `finiteVal_eq_finiteValPath`.
  - Lemma `\label{lem:value decreases with more steps}`: `finiteVal_anti`, `finiteVal_le_of_le`.
  - Eq. (4): `infVal`, `tendsto_finiteVal_infVal`.
  - `ε`-approximation (line 272): `IsEpsApprox`, `exists_isEpsApprox`.
  - Lemma `\label{lem:value_is_continuous}`: `abs_finiteVal_sub_le_two_mul_dist`,
    `continuous_finiteVal`, `abs_finiteVal_sub_le_two_mul_agilityL1Dist`.
  - Eq. (5): `durationVal`, `durationVal_anti`.
  - Eq. (6) and line 303: `stdVal`,
    `tendsto_durationVal_stdVal`, `stdVal_eq_sSup_infVal`.

## Formalization Notes

* In Eq. (3), the recursive call inside `\Val'`
  is printed as `\Val` rather than `\Val'`, whereas the proof of Lemma `\label{lem:L1}` applies
  the induction hypothesis to the intermediate-minimum formulation. Both versions coincide with
  `finiteVal` (`finiteVal_eq_finiteValInter` and `finiteVal_eq_finiteValPath`).
-/

@[expose] public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Generalized Bellman Operator -/

section BellmanOperator

/-- `N`-step minimax Bellman operator starting at `(r, c)` under agility `τ` with terminal
payoff `f`. Negative step bounds are clamped to `0` via `max (τ 0) 0` so closed move balls are
always nonempty. -/
noncomputable def bellmanVal {X : Type*} [PseudoMetricSpace X] {k : ℕ} :
    ℕ → (X → (Fin k → X) → ℝ) → X → (Fin k → X) → (ℕ → ℝ) → ℝ
  | 0, f, r, c, _ => f r c
  | N + 1, f, r, c, τ =>
      sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
        Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0))

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}

lemma bellmanVal_def (N : ℕ) (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal N f r c τ =
      match N with
      | 0 => f r c
      | N' + 1 =>
          sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N' f r' c' (shift τ)) ''
            Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) := by
  cases N <;> rfl

@[simp, grind =]
lemma bellmanVal_zero (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal 0 f r c τ = f r c :=
  rfl

lemma bellmanVal_succ (N : ℕ) (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal (N + 1) f r c τ =
      sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
        Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) :=
  rfl

lemma bellmanVal_succ_of_nonneg {N : ℕ} {τ : ℕ → ℝ} (hτ : 0 ≤ τ 0)
    (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X) :
    bellmanVal (N + 1) f r c τ =
      sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
        Metric.closedBall c (τ 0))) '' Metric.closedBall r (τ 0)) := by
  rw [bellmanVal_succ, max_eq_left hτ]

/-- `bellmanVal N` depends only on the first `N` entries of `τ`. -/
theorem bellmanVal_congr {N : ℕ} (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X)
    {τ₁ τ₂ : ℕ → ℝ} (h : ∀ i < N, τ₁ i = τ₂ i) :
    bellmanVal N f r c τ₁ = bellmanVal N f r c τ₂ := by
  induction N generalizing r c τ₁ τ₂ with
  | zero => simp
  | succ N ih =>
    have h0 : τ₁ 0 = τ₂ 0 := h 0 (Nat.succ_pos N)
    rw [bellmanVal_succ, bellmanVal_succ, h0]
    refine sSup_image_congr fun r' _ ↦ sInf_image_congr fun c' _ ↦ ih r' c' fun i hi ↦ ?_
    simpa [shift_apply] using h (i + 1) (Nat.succ_lt_succ hi)

/-- Decomposition of `bellmanVal (M + N)` into an `M`-step Bellman operator applied to the
`N`-step Bellman operator on the shifted agility. -/
theorem bellmanVal_add (M N : ℕ) (f : X → (Fin k → X) → ℝ) (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) :
    bellmanVal (M + N) f r c τ =
      bellmanVal M (fun r' c' ↦ bellmanVal N f r' c' (shift^[M] τ)) r c τ := by
  induction M generalizing r c τ with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_add, bellmanVal_succ, bellmanVal_succ]
    refine sSup_image_congr fun r' _ ↦ sInf_image_congr fun c' _ ↦ ?_
    rw [ih r' c' (shift τ), Function.iterate_succ_apply]

/-- `bellmanVal` preserves uniform upper and lower bounds `a ≤ f ≤ b`. -/
theorem bellmanVal_bounds {a b : ℝ} {N : ℕ} {f : X → (Fin k → X) → ℝ}
    (ha : ∀ r c, a ≤ f r c) (hb : ∀ r c, f r c ≤ b) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    a ≤ bellmanVal N f r c τ ∧ bellmanVal N f r c τ ≤ b := by
  induction N generalizing r c τ with
  | zero => exact ⟨ha r c, hb r c⟩
  | succ N ih =>
    rw [bellmanVal_succ]
    have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
    have hr_mem : r ∈ Metric.closedBall r (max (τ 0) 0) := Metric.mem_closedBall_self hR
    have hc_mem : c ∈ Metric.closedBall c (max (τ 0) 0) := Metric.mem_closedBall_self hR
    have hinner : ∀ r',
        a ≤ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0)) ∧
        sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0)) ≤ b := by
      intro r'
      have hcs : sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0)) ≤ bellmanVal N f r' c (shift τ) :=
        csInf_le ⟨a, by rintro _ ⟨c', _, rfl⟩; exact (ih r' c' (shift τ)).1⟩ ⟨c, hc_mem, rfl⟩
      refine ⟨le_csInf (nonempty_image_closedBall c hR _)
          (by rintro _ ⟨c', _, rfl⟩; exact (ih r' c' (shift τ)).1),
        hcs.trans (ih r' c (shift τ)).2⟩
    refine ⟨(hinner r).1.trans (le_csSup ⟨b, by rintro _ ⟨r', _, rfl⟩; exact (hinner r').2⟩
        ⟨r, hr_mem, rfl⟩),
      csSup_le (nonempty_image_closedBall r hR _) (by rintro _ ⟨r', _, rfl⟩; exact (hinner r').2)⟩

end PseudoMetric

section GeodesicBellman

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ}

omit [TauCeti.IsGeodesicSpace X] in
private lemma bdd_of_lipschitz_step {L : ℝ} (hL : 0 ≤ L) (g : X → (Fin k → X) → ℝ)
    (hg : ∀ r₁ r₂ c₁ c₂, |g r₁ c₁ - g r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    (r : X) (c : Fin k → X) (R : ℝ) (hR : 0 ≤ R) :
    (∀ r', BddBelow ((fun c' ↦ g r' c') '' Metric.closedBall c R)) ∧
      BddAbove ((fun r' ↦ sInf ((fun c' ↦ g r' c') '' Metric.closedBall c R)) ''
        Metric.closedBall r R) := by
  have hbb : ∀ r', BddBelow ((fun c' ↦ g r' c') '' Metric.closedBall c R) := by
    intro r'
    refine ⟨g r' c - L * R, ?_⟩
    rintro _ ⟨c', hc', rfl⟩
    have hd : dist (r', c') (r', c) ≤ R := by
      rw [Prod.dist_eq, dist_self]; exact max_le hR (Metric.mem_closedBall.mp hc')
    linarith [(abs_sub_le_iff.mp ((hg r' r' c' c).trans (mul_le_mul_of_nonneg_left hd hL))).2]
  refine ⟨hbb, ⟨g r c + L * R, ?_⟩⟩
  rintro _ ⟨r', hr', rfl⟩
  refine (csInf_le (hbb r') ⟨c, Metric.mem_closedBall_self hR, rfl⟩).trans ?_
  have hd : dist (r', c) (r, c) ≤ R := by
    rw [Prod.dist_eq, dist_self]; exact max_le (Metric.mem_closedBall.mp hr') hR
  linarith [(abs_sub_le_iff.mp ((hg r' r c c).trans (mul_le_mul_of_nonneg_left hd hL))).1]

/-- Position Lipschitz preservation under the Bellman operator: if `f` is `L`-Lipschitz in
`(r, c)` (`0 ≤ L`), then `bellmanVal N f · · τ` is also `L`-Lipschitz in `(r, c)`. -/
theorem abs_bellmanVal_sub_le_of_lipschitz {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    (N : ℕ) (r₁ r₂ : X) (c₁ c₂ : Fin k → X) (τ : ℕ → ℝ) :
    |bellmanVal N f r₁ c₁ τ - bellmanVal N f r₂ c₂ τ| ≤ L * dist (r₁, c₁) (r₂, c₂) := by
  induction N generalizing r₁ r₂ c₁ c₂ τ with
  | zero => exact hf r₁ r₂ c₁ c₂
  | succ N ih =>
    let R := max (τ 0) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hstep := fun r c ↦ bdd_of_lipschitz_step hL (fun u v ↦ bellmanVal N f u v (shift τ))
      (fun u₁ u₂ v₁ v₂ ↦ ih u₁ u₂ v₁ v₂ (shift τ)) r c R hR
    have hside : ∀ x₁ x₂ y₁ y₂,
        bellmanVal (N + 1) f x₁ y₁ τ - bellmanVal (N + 1) f x₂ y₂ τ ≤
          L * dist (x₁, y₁) (x₂, y₂) := by
      intro x₁ x₂ y₁ y₂
      let δ := dist (x₁, y₁) (x₂, y₂)
      have hδ1 : dist x₁ x₂ ≤ δ := le_max_left _ _
      have hδ2 : dist y₂ y₁ ≤ δ := by rw [dist_comm]; exact le_max_right _ _
      rw [bellmanVal_succ, bellmanVal_succ, sub_le_iff_le_add]
      refine csSup_le (nonempty_image_closedBall x₁ hR _) ?_
      rintro _ ⟨r₁', hr₁', rfl⟩
      have hr₁'_dist : dist x₁ r₁' ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hr₁'
      obtain ⟨r₂', hr₂'_dist, hr₁₂'⟩ := exists_ball_shift hδ1 hr₁'_dist hR
      have hr₂' : r₂' ∈ Metric.closedBall x₂ R := by
        rw [Metric.mem_closedBall, dist_comm]; exact hr₂'_dist
      have hsup : sInf ((fun c' ↦ bellmanVal N f r₂' c' (shift τ)) '' Metric.closedBall y₂ R) ≤
          sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
            Metric.closedBall y₂ R)) '' Metric.closedBall x₂ R) :=
        le_csSup (hstep x₂ y₂).2 ⟨r₂', hr₂', rfl⟩
      have hinf_diff : sInf ((fun c' ↦ bellmanVal N f r₁' c' (shift τ)) ''
            Metric.closedBall y₁ R) -
          sInf ((fun c' ↦ bellmanVal N f r₂' c' (shift τ)) ''
            Metric.closedBall y₂ R) ≤ L * δ := by
        rw [sub_le_comm]
        refine le_csInf (nonempty_image_closedBall y₂ hR _) ?_
        rintro _ ⟨c₂', hc₂', rfl⟩
        have hc₂'_dist : dist y₂ c₂' ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hc₂'
        obtain ⟨c₁', hc₁'_dist, hc₂₁'⟩ := exists_ball_shift_pi hδ2 hc₂'_dist hR
        have hc₁' : c₁' ∈ Metric.closedBall y₁ R := by
          rw [Metric.mem_closedBall, dist_comm]; exact hc₁'_dist
        have hle_inf := csInf_le ((hstep x₁ y₁).1 r₁') ⟨c₁', hc₁', rfl⟩
        have hd12 : dist (r₁', c₁') (r₂', c₂') ≤ δ := by
          rw [Prod.dist_eq, dist_comm c₁' c₂']; exact max_le hr₁₂' hc₂₁'
        linarith [(abs_sub_le_iff.mp ((ih r₁' r₂' c₁' c₂' (shift τ)).trans
          (mul_le_mul_of_nonneg_left hd12 hL))).1]
      dsimp only
      linarith
    exact abs_sub_le_iff.2 ⟨hside r₁ r₂ c₁ c₂, by
      simpa only [dist_comm (r₂, c₂) (r₁, c₁)] using hside r₂ r₁ c₂ c₁⟩

private lemma bellmanVal_inner_bddBelow {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    (N : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    BddBelow ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0)) :=
  (bdd_of_lipschitz_step hL (fun u v ↦ bellmanVal N f u v (shift τ))
    (fun u₁ u₂ v₁ v₂ ↦ abs_bellmanVal_sub_le_of_lipschitz hL hf N u₁ u₂ v₁ v₂ (shift τ))
    r' c (max (τ 0) 0) (le_max_right _ _)).1 r'

private lemma bellmanVal_outer_bddAbove {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    BddAbove ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) :=
  (bdd_of_lipschitz_step hL (fun u v ↦ bellmanVal N f u v (shift τ))
    (fun u₁ u₂ v₁ v₂ ↦ abs_bellmanVal_sub_le_of_lipschitz hL hf N u₁ u₂ v₁ v₂ (shift τ))
    r c (max (τ 0) 0) (le_max_right _ _)).2

/-- Agility `ℓ¹` Lipschitz estimate for `bellmanVal`: if `f` is `L`-Lipschitz (`0 ≤ L`) and
`τ₁, τ₂` are nonnegative on `[0, N)`, then
`|bellmanVal N f r c τ₁ - bellmanVal N f r c τ₂| ≤ L * agilityL1Dist N τ₁ τ₂`. -/
theorem abs_bellmanVal_sub_le_agilityL1Dist {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    {N : ℕ} (r : X) (c : Fin k → X) {τ₁ τ₂ : ℕ → ℝ}
    (hτ₁ : ∀ i < N, 0 ≤ τ₁ i) (hτ₂ : ∀ i < N, 0 ≤ τ₂ i) :
    |bellmanVal N f r c τ₁ - bellmanVal N f r c τ₂| ≤ L * agilityL1Dist N τ₁ τ₂ := by
  induction N generalizing r c τ₁ τ₂ with
  | zero => simp
  | succ N ih =>
    have hdist_split : ∀ σ₁ σ₂ : ℕ → ℝ,
        agilityL1Dist (N + 1) σ₁ σ₂ = |σ₁ 0 - σ₂ 0| + agilityL1Dist N (shift σ₁) (shift σ₂) := by
      intro σ₁ σ₂
      simp only [agilityL1Dist_def, Finset.sum_range_succ', shift_apply]
      rw [add_comm]
    have hside : ∀ σ₁ σ₂ : ℕ → ℝ, (∀ i < N + 1, 0 ≤ σ₁ i) → (∀ i < N + 1, 0 ≤ σ₂ i) →
        bellmanVal (N + 1) f r c σ₁ - bellmanVal (N + 1) f r c σ₂ ≤
          L * agilityL1Dist (N + 1) σ₁ σ₂ := by
      intro σ₁ σ₂ hσ₁ hσ₂
      have h0σ₁ : 0 ≤ σ₁ 0 := hσ₁ 0 (Nat.succ_pos N)
      have h0σ₂ : 0 ≤ σ₂ 0 := hσ₂ 0 (Nat.succ_pos N)
      have hsh₁ : ∀ i < N, 0 ≤ shift σ₁ i := fun i hi ↦ by
        rw [shift_apply]; exact hσ₁ (i + 1) (Nat.succ_lt_succ hi)
      have hsh₂ : ∀ i < N, 0 ≤ shift σ₂ i := fun i hi ↦ by
        rw [shift_apply]; exact hσ₂ (i + 1) (Nat.succ_lt_succ hi)
      rw [hdist_split σ₁ σ₂, bellmanVal_succ_of_nonneg h0σ₁, bellmanVal_succ_of_nonneg h0σ₂,
        sub_le_iff_le_add]
      refine csSup_le (nonempty_image_closedBall r h0σ₁ _) ?_
      rintro _ ⟨r₁', hr₁', rfl⟩
      have hr₁'_dist : dist r r₁' ≤ σ₁ 0 := by rw [dist_comm]; exact Metric.mem_closedBall.mp hr₁'
      obtain ⟨r₂', hr₂'_dist, hr₁₂'⟩ := exists_ball_radius_shift hr₁'_dist h0σ₂
      have hr₂' : r₂' ∈ Metric.closedBall r (σ₂ 0) := by
        rw [Metric.mem_closedBall, dist_comm]; exact hr₂'_dist
      have houter := bellmanVal_outer_bddAbove hL hf N r c σ₂
      rw [max_eq_left h0σ₂] at houter
      have hsup : sInf ((fun c' ↦ bellmanVal N f r₂' c' (shift σ₂)) '' Metric.closedBall c (σ₂ 0)) ≤
          sSup ((fun r' ↦ sInf ((fun c' ↦ bellmanVal N f r' c' (shift σ₂)) ''
            Metric.closedBall c (σ₂ 0))) '' Metric.closedBall r (σ₂ 0)) :=
        le_csSup houter ⟨r₂', hr₂', rfl⟩
      have hinf_diff : sInf ((fun c' ↦ bellmanVal N f r₁' c' (shift σ₁)) ''
            Metric.closedBall c (σ₁ 0)) -
          sInf ((fun c' ↦ bellmanVal N f r₂' c' (shift σ₂)) ''
            Metric.closedBall c (σ₂ 0)) ≤
          L * (|σ₁ 0 - σ₂ 0| + agilityL1Dist N (shift σ₁) (shift σ₂)) := by
        rw [sub_le_comm]
        refine le_csInf (nonempty_image_closedBall c h0σ₂ _) ?_
        rintro _ ⟨c₂', hc₂', rfl⟩
        have hc₂'_dist : dist c c₂' ≤ σ₂ 0 := by
          rw [dist_comm]; exact Metric.mem_closedBall.mp hc₂'
        obtain ⟨c₁', hc₁'_dist, hc₂₁'⟩ := exists_ball_radius_shift_pi hc₂'_dist h0σ₁
        have hc₁' : c₁' ∈ Metric.closedBall c (σ₁ 0) := by
          rw [Metric.mem_closedBall, dist_comm]; exact hc₁'_dist
        have hinner := bellmanVal_inner_bddBelow hL hf N r₁' c σ₁
        rw [max_eq_left h0σ₁] at hinner
        have hle_inf := csInf_le hinner ⟨c₁', hc₁', rfl⟩
        have hd : dist (r₁', c₁') (r₂', c₂') ≤ |σ₁ 0 - σ₂ 0| := by
          rw [Prod.dist_eq, dist_comm c₁' c₂']
          exact max_le hr₁₂' (by rw [abs_sub_comm]; exact hc₂₁')
        have h1 := (abs_sub_le_iff.mp ((abs_bellmanVal_sub_le_of_lipschitz hL hf N
          r₁' r₂' c₁' c₂' (shift σ₁)).trans (mul_le_mul_of_nonneg_left hd hL))).1
        have h2 := (abs_sub_le_iff.mp (ih r₂' c₂' hsh₁ hsh₂)).1
        linarith
      dsimp only
      linarith
    exact abs_sub_le_iff.2 ⟨hside τ₁ τ₂ hτ₁ hτ₂, by
      simpa only [agilityL1Dist_comm (N + 1) τ₂ τ₁] using hside τ₂ τ₁ hτ₂ hτ₁⟩

/-- Monotonicity of `bellmanVal` in the terminal payoff function `f` for Lipschitz payoffs. -/
theorem bellmanVal_mono {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {f g : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L₁ * dist (r₁, c₁) (r₂, c₂))
    (hg : ∀ r₁ r₂ c₁ c₂, |g r₁ c₁ - g r₂ c₂| ≤ L₂ * dist (r₁, c₁) (r₂, c₂))
    (hfg : ∀ r c, f r c ≤ g r c) (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal N f r c τ ≤ bellmanVal N g r c τ := by
  induction N generalizing r c τ with
  | zero => exact hfg r c
  | succ N ih =>
    have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
    rw [bellmanVal_succ, bellmanVal_succ]
    refine csSup_le (nonempty_image_closedBall r hR _) ?_
    rintro _ ⟨r', hr', rfl⟩
    refine le_trans ?_ (le_csSup (bellmanVal_outer_bddAbove hL₂ hg N r c τ) ⟨r', hr', rfl⟩)
    refine le_csInf (nonempty_image_closedBall c hR _) ?_
    rintro _ ⟨c', hc', rfl⟩
    exact (csInf_le (bellmanVal_inner_bddBelow hL₁ hf N r' c τ) ⟨c', hc', rfl⟩).trans
      (ih r' c' (shift τ))

/-- Translation invariance of `bellmanVal` under adding a constant `a` to a Lipschitz terminal
payoff. -/
theorem bellmanVal_add_const {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    (a : ℝ) (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal N (fun r' c' ↦ f r' c' + a) r c τ = bellmanVal N f r c τ + a := by
  induction N generalizing r c τ with
  | zero => simp
  | succ N ih =>
    have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
    rw [bellmanVal_succ, bellmanVal_succ]
    have hinner : ∀ r',
        sInf ((fun c' ↦ bellmanVal N (fun u v ↦ f u v + a) r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0)) =
        sInf ((fun c' ↦ bellmanVal N f r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0)) + a := by
      intro r'
      rw [sInf_image_congr (fun c' _ ↦ ih r' c' (shift τ))]
      exact sInf_image_add_const ⟨c, Metric.mem_closedBall_self hR⟩ _
        (bellmanVal_inner_bddBelow hL hf N r' c τ) a
    rw [sSup_image_congr (fun r' _ ↦ hinner r')]
    exact sSup_image_add_const ⟨r, Metric.mem_closedBall_self hR⟩ _
      (bellmanVal_outer_bddAbove hL hf N r c τ) a

private lemma shift_shift_elemSubdiv_zero (τ : ℕ → ℝ) (α : ℝ) :
    shift (shift (elemSubdiv τ 0 α)) = shift τ := by
  ext n; rw [shift_apply, shift_apply, shift_apply, elemSubdiv_of_gt τ α (by omega)]; rfl

/-- Elementary subdivision does not decrease `bellmanVal` for any Lipschitz terminal payoff. -/
theorem bellmanVal_le_elemSubdiv {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    {N i : ℕ} (hi : i < N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (r : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : ∀ j < N, 0 ≤ τ j) :
    bellmanVal N f r c τ ≤ bellmanVal (N + 1) f r c (elemSubdiv τ i α) := by
  induction N generalizing i r c τ with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero =>
      have h0 : 0 ≤ τ 0 := hτ 0 (Nat.succ_pos m)
      let τ' := elemSubdiv τ 0 α
      have hτ'0 : τ' 0 = α * τ 0 := elemSubdiv_eq τ 0 α
      have hτ'1 : shift τ' 0 = (1 - α) * τ 0 := by rw [shift_apply]; exact elemSubdiv_succ τ 0 α
      have hR1 : 0 ≤ τ' 0 := hτ'0 ▸ mul_nonneg hα0 h0
      have hR2 : 0 ≤ shift τ' 0 := hτ'1 ▸ mul_nonneg (by linarith) h0
      rw [bellmanVal_succ_of_nonneg h0, bellmanVal_succ_of_nonneg hR1]
      refine csSup_le (nonempty_image_closedBall r h0 _) ?_
      rintro _ ⟨r', hr', rfl⟩
      have hr'_dist : dist r r' ≤ τ' 0 + shift τ' 0 := by
        rw [hτ'0, hτ'1]; have := Metric.mem_closedBall.mp hr'; rw [dist_comm] at this; linarith
      obtain ⟨r₁, hr₁, hr₁'⟩ := exists_step_split hr'_dist hR1 hR2
      have houter' := bellmanVal_outer_bddAbove hL hf (m + 1) r c τ'
      rw [max_eq_left hR1] at houter'
      refine le_trans ?_
        (le_csSup houter' ⟨r₁, by rw [Metric.mem_closedBall, dist_comm]; exact hr₁, rfl⟩)
      refine le_csInf (nonempty_image_closedBall c hR1 _) ?_
      rintro _ ⟨c₁, hc₁, rfl⟩
      dsimp only
      rw [bellmanVal_succ_of_nonneg hR2, shift_shift_elemSubdiv_zero τ α]
      have houter2 := bellmanVal_outer_bddAbove hL hf m r₁ c₁ (shift τ')
      rw [max_eq_left hR2, shift_shift_elemSubdiv_zero τ α] at houter2
      refine le_trans ?_ (le_csSup houter2
        ⟨r', by rw [Metric.mem_closedBall, dist_comm]; exact hr₁', rfl⟩)
      refine le_csInf (nonempty_image_closedBall c₁ hR2 _) ?_
      rintro _ ⟨c₂, hc₂, rfl⟩
      have hc₂_mem : c₂ ∈ Metric.closedBall c (τ 0) := by
        rw [Metric.mem_closedBall]
        have h21 : dist c₂ c₁ ≤ (1 - α) * τ 0 := by rw [← hτ'1]; exact Metric.mem_closedBall.mp hc₂
        have h10 : dist c₁ c ≤ α * τ 0 := by rw [← hτ'0]; exact Metric.mem_closedBall.mp hc₁
        calc dist c₂ c ≤ dist c₂ c₁ + dist c₁ c := dist_triangle c₂ c₁ c
          _ ≤ (1 - α) * τ 0 + α * τ 0 := add_le_add h21 h10
          _ = τ 0 := by ring
      have hinner := bellmanVal_inner_bddBelow hL hf m r' c τ
      rw [max_eq_left h0] at hinner
      exact csInf_le hinner ⟨c₂, hc₂_mem, rfl⟩
    | succ j =>
      have hj : j < m := Nat.lt_of_succ_lt_succ hi
      have h0 : 0 ≤ τ 0 := hτ 0 (Nat.succ_pos m)
      have h0' : elemSubdiv τ (j + 1) α 0 = τ 0 := elemSubdiv_of_lt τ α (Nat.succ_pos j)
      have h0'_nn : 0 ≤ elemSubdiv τ (j + 1) α 0 := h0'.symm ▸ h0
      rw [bellmanVal_succ_of_nonneg h0, bellmanVal_succ_of_nonneg h0'_nn, h0',
        shift_elemSubdiv_succ]
      refine csSup_le (nonempty_image_closedBall r h0 _) ?_
      rintro _ ⟨r', hr', rfl⟩
      have houter := bellmanVal_outer_bddAbove hL hf (m + 1) r c (elemSubdiv τ (j + 1) α)
      rw [max_eq_left h0'_nn, h0', shift_elemSubdiv_succ] at houter
      refine le_trans ?_ (le_csSup houter ⟨r', hr', rfl⟩)
      refine le_csInf (nonempty_image_closedBall c h0 _) ?_
      rintro _ ⟨c', hc', rfl⟩
      have hinner := bellmanVal_inner_bddBelow hL hf m r' c τ
      rw [max_eq_left h0] at hinner
      refine (csInf_le hinner ⟨c', hc', rfl⟩).trans ?_
      exact ih hj r' c' fun n hn ↦ by rw [shift_apply]; exact hτ (n + 1) (Nat.succ_lt_succ hn)

/-- Finite subdivision monotonicity for `bellmanVal`: any finite subdivision of a positive agility
never decreases `bellmanVal` for a Lipschitz terminal payoff. -/
theorem bellmanVal_le_of_isFiniteSubdivision {L : ℝ} (hL : 0 ≤ L) {f : X → (Fin k → X) → ℝ}
    (hf : ∀ r₁ r₂ c₁ c₂, |f r₁ c₁ - f r₂ c₂| ≤ L * dist (r₁, c₁) (r₂, c₂))
    {N' N : ℕ} {τ' τ : ℕ → ℝ} (hpos' : IsPosAgility τ') (hpos : IsPosAgility τ)
    (hsub : IsFiniteSubdivision N' τ' N τ) (r : X) (c : Fin k → X) :
    bellmanVal N f r c τ ≤ bellmanVal N' f r c τ' := by
  refine IsFiniteSubdivision.induction
    (P := fun M σ ↦ bellmanVal N f r c τ ≤ bellmanVal M f r c σ)
    (fun M σ i α hσ hi hα0 hα1 hle ↦ ?_) (fun M σ₁ σ₂ hcongr hle ↦ ?_) hpos' hpos hsub le_rfl
  · exact hle.trans (bellmanVal_le_elemSubdiv hL hf hi hα0.le hα1.le r c fun j _ ↦ (hσ j).le)
  · rwa [← bellmanVal_congr f r c hcongr]

end GeodesicBellman

end BellmanOperator

/-! ### 2. Finite-Step Value Functions, Continuity, and Optimal Moves -/

section FiniteVal

/-- Finite `N`-step game value `\Val(r, c, N, τ^N)` (Eq. (2)). -/
noncomputable def finiteVal {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) : ℝ :=
  bellmanVal N copDist r c τ

/-- Intermediate-distance finite `N`-step game value `\Val'(r, c, N, τ^N)` (Eq. (3)). -/
noncomputable def finiteValInter {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] :
    ℕ → X → (Fin k → X) → (ℕ → ℝ) → ℝ
  | 0, r, c, _ => copDist r c
  | N + 1, r, c, τ =>
      min (copDist r c)
        (sSup ((fun r' ↦ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)))

/-- Recursive intermediate-distance finite `N`-step game value, taking the minimum with `copDist`
at every step. -/
noncomputable def finiteValPath {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] :
    ℕ → X → (Fin k → X) → (ℕ → ℝ) → ℝ
  | 0, r, c, _ => copDist r c
  | N + 1, r, c, τ =>
      min (copDist r c)
        (sSup ((fun r' ↦ sInf ((fun c' ↦ finiteValPath N r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)))

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

lemma finiteVal_def (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ = bellmanVal N copDist r c τ := rfl

@[simp, grind =]
lemma finiteVal_zero (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal 0 r c τ = copDist r c := rfl

lemma finiteVal_succ (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal (N + 1) r c τ =
      sSup ((fun r' ↦ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
        Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) :=
  bellmanVal_succ N copDist r c τ

lemma finiteVal_succ_of_nonneg {N : ℕ} {τ : ℕ → ℝ} (hτ : 0 ≤ τ 0) (r : X) (c : Fin k → X) :
    finiteVal (N + 1) r c τ =
      sSup ((fun r' ↦ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
        Metric.closedBall c (τ 0))) '' Metric.closedBall r (τ 0)) :=
  bellmanVal_succ_of_nonneg hτ copDist r c

lemma finiteValInter_def (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValInter N r c τ =
      match N with
      | 0 => copDist r c
      | N' + 1 => min (copDist r c) (finiteVal (N' + 1) r c τ) := by
  cases N <;> rfl

@[simp, grind =]
lemma finiteValInter_zero (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValInter 0 r c τ = copDist r c := rfl

lemma finiteValInter_succ (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValInter (N + 1) r c τ = min (copDist r c) (finiteVal (N + 1) r c τ) := rfl

lemma finiteValPath_def (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValPath N r c τ =
      match N with
      | 0 => copDist r c
      | N' + 1 =>
          min (copDist r c)
            (sSup ((fun r' ↦ sInf ((fun c' ↦ finiteValPath N' r' c' (shift τ)) ''
              Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0))) := by
  cases N <;> rfl

@[simp, grind =]
lemma finiteValPath_zero (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValPath 0 r c τ = copDist r c := rfl

lemma finiteValPath_succ (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteValPath (N + 1) r c τ =
      min (copDist r c)
        (sSup ((fun r' ↦ sInf ((fun c' ↦ finiteValPath N r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0))) := rfl

/-- `finiteVal N` depends only on the first `N` entries of `τ`. -/
theorem finiteVal_congr {N : ℕ} (r : X) (c : Fin k → X) {τ₁ τ₂ : ℕ → ℝ}
    (h : ∀ i < N, τ₁ i = τ₂ i) : finiteVal N r c τ₁ = finiteVal N r c τ₂ :=
  bellmanVal_congr copDist r c h

private lemma finiteVal_nonneg_and_le_sum (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    0 ≤ finiteVal N r c τ ∧
      finiteVal N r c τ ≤ copDist r c + ∑ i ∈ Finset.range N, max (τ i) 0 := by
  induction N generalizing r c τ with
  | zero => simp
  | succ N ih =>
    let R := max (τ 0) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hinner : ∀ r' ∈ Metric.closedBall r R,
        0 ≤ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c R) ∧
        sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c R) ≤
          copDist r c + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 := by
      intro r' hr'
      have hb_inner : BddBelow
          ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c R) :=
        ⟨0, by rintro _ ⟨c', _, rfl⟩; exact (ih r' c' (shift τ)).1⟩
      refine ⟨le_csInf ⟨_, c, Metric.mem_closedBall_self hR, rfl⟩
          (by rintro _ ⟨c', _, rfl⟩; exact (ih r' c' (shift τ)).1), ?_⟩
      refine (csInf_le hb_inner ⟨c, Metric.mem_closedBall_self hR, rfl⟩).trans ?_
      have hih := (ih r' c (shift τ)).2
      have hcd : copDist r' c - copDist r c ≤ dist r' r := by
        have h := abs_copDist_sub_le r' r c c; rw [dist_self, add_zero] at h
        exact (abs_sub_le_iff.mp h).1
      have hr'r : dist r' r ≤ R := Metric.mem_closedBall.mp hr'
      have hsum : R + ∑ i ∈ Finset.range N, max (shift τ i) 0 =
          ∑ i ∈ Finset.range (N + 1), max (τ i) 0 := by
        rw [Finset.sum_range_succ']; simp only [shift_apply, R]; ring
      linarith
    rw [finiteVal_succ]
    refine ⟨(hinner r (Metric.mem_closedBall_self hR)).1.trans (le_csSup
        ⟨_, by rintro _ ⟨r', hr', rfl⟩; exact (hinner r' hr').2⟩
        ⟨r, Metric.mem_closedBall_self hR, rfl⟩),
      csSup_le ⟨_, r, Metric.mem_closedBall_self hR, rfl⟩
        (by rintro _ ⟨r', hr', rfl⟩; exact (hinner r' hr').2)⟩

/-- `finiteVal` is always nonnegative. -/
theorem finiteVal_nonneg (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    0 ≤ finiteVal N r c τ :=
  (finiteVal_nonneg_and_le_sum N r c τ).1

/-- In a compact space, `finiteVal` is bounded above by the diameter of the space. -/
theorem finiteVal_le_diam [CompactSpace X] (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ ≤ Metric.diam (Set.univ : Set X) :=
  (bellmanVal_bounds (fun u v ↦ copDist_nonneg u v) (fun u v ↦ copDist_le_diam u v) r c τ).2

end PseudoMetric

section GeodesicFiniteVal

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

private lemma sInf_finiteVal_le_copDist (N : ℕ) (r r' : X) (c : Fin k → X) (τ : ℕ → ℝ)
    (hr' : r' ∈ Metric.closedBall r (max (τ 0) 0))
    (hih : ∀ (u : X) (v : Fin k → X) (σ : ℕ → ℝ), finiteVal N u v σ ≤ copDist u v) :
    sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0)) ≤ copDist r c := by
  classical
  let R := max (τ 0) 0
  have hR : 0 ≤ R := le_max_right _ _
  obtain ⟨i₀, hi₀⟩ := exists_copDist_eq r c
  have hrr' : dist r r' ≤ R := by rw [dist_comm]; exact Metric.mem_closedBall.mp hr'
  obtain ⟨y, hcy, hry⟩ := exists_ball_shift hi₀.symm.le hrr' hR
  let c' : Fin k → X := Function.update c i₀ y
  have hc'_mem : c' ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall]
    refine (dist_pi_le_iff hR).2 fun i ↦ ?_
    by_cases hi : i = i₀
    · subst hi; simp only [c', Function.update_self]; rw [dist_comm]; exact hcy
    · simp only [c', Function.update_of_ne hi, dist_self]; exact hR
  have hbb : BddBelow ((fun c'' ↦ finiteVal N r' c'' (shift τ)) '' Metric.closedBall c R) :=
    ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg N r' c'' (shift τ)⟩
  refine (csInf_le hbb ⟨c', hc'_mem, rfl⟩).trans ?_
  refine (hih r' c' (shift τ)).trans ((copDist_le r' c' i₀).trans ?_)
  simpa only [c', Function.update_self] using hry

/-- For any finite-step game on a geodesic space, `finiteVal N r c τ ≤ copDist r c`. -/
theorem finiteVal_le_copDist (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ ≤ copDist r c := by
  induction N generalizing r c τ with
  | zero => exact le_rfl
  | succ N ih =>
    rw [finiteVal_succ]
    refine csSup_le ⟨_, r, Metric.mem_closedBall_self (le_max_right _ _), rfl⟩ ?_
    rintro _ ⟨r', hr', rfl⟩
    exact sInf_finiteVal_le_copDist N r r' c τ hr' ih

/-- Equivalence of the standard and intermediate finite-game values (`\Val = \Val'`). -/
theorem finiteVal_eq_finiteValInter (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ = finiteValInter N r c τ := by
  cases N with
  | zero => rfl
  | succ N =>
    rw [finiteValInter_succ, eq_comm, min_eq_right (finiteVal_le_copDist (N + 1) r c τ)]

/-- Equivalence of `finiteVal` and the fully recursive intermediate-distance value
`finiteValPath`. -/
theorem finiteVal_eq_finiteValPath (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ = finiteValPath N r c τ := by
  induction N generalizing r c τ with
  | zero => rfl
  | succ N ih =>
    rw [finiteValPath_succ]
    have hsup :
        sSup ((fun r' ↦ sInf ((fun c' ↦ finiteValPath N r' c' (shift τ)) ''
          Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) =
        finiteVal (N + 1) r c τ := by
      rw [finiteVal_succ]
      exact sSup_image_congr fun r' _ ↦ sInf_image_congr fun c' _ ↦ (ih r' c' (shift τ)).symm
    rw [hsup, eq_comm, min_eq_right (finiteVal_le_copDist (N + 1) r c τ)]

private lemma finiteVal_succ_le (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal (N + 1) r c τ ≤ finiteVal N r c τ := by
  induction N generalizing r c τ with
  | zero => simpa only [finiteVal_zero] using finiteVal_le_copDist 1 r c τ
  | succ N ih =>
    let R := max (τ 0) 0
    have hR : 0 ≤ R := le_max_right _ _
    have houter : BddAbove ((fun r' ↦ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
        Metric.closedBall c R)) '' Metric.closedBall r R) :=
      ⟨copDist r c, by
        rintro _ ⟨r', hr', rfl⟩
        exact sInf_finiteVal_le_copDist N r r' c τ hr' (fun u v σ ↦ finiteVal_le_copDist N u v σ)⟩
    rw [finiteVal_succ, finiteVal_succ]
    refine csSup_le (nonempty_image_closedBall r hR _) ?_
    rintro _ ⟨r', hr', rfl⟩
    refine le_trans ?_ (le_csSup houter ⟨r', hr', rfl⟩)
    refine le_csInf (nonempty_image_closedBall c hR _) ?_
    rintro _ ⟨c', hc', rfl⟩
    have hbb : BddBelow
        ((fun c'' ↦ finiteVal (N + 1) r' c'' (shift τ)) '' Metric.closedBall c R) :=
      ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg (N + 1) r' c'' (shift τ)⟩
    exact (csInf_le hbb ⟨c', hc', rfl⟩).trans (ih r' c' (shift τ))

/-- The finite-step game value is nonincreasing in the number of steps `N`. -/
theorem finiteVal_anti (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    Antitone (fun N ↦ finiteVal N r c τ) :=
  antitone_nat_of_succ_le fun N ↦ finiteVal_succ_le N r c τ

/-- Monotonicity form of `finiteVal_anti`: if `N ≤ M`, then
`finiteVal M r c τ ≤ finiteVal N r c τ`. -/
theorem finiteVal_le_of_le {N M : ℕ} (hNM : N ≤ M) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal M r c τ ≤ finiteVal N r c τ :=
  finiteVal_anti r c τ hNM

/-- Position `2`-Lipschitz estimate for `finiteVal`. -/
theorem abs_finiteVal_sub_le_two_mul_dist (N : ℕ) (r r' : X) (c c' : Fin k → X) (τ : ℕ → ℝ) :
    |finiteVal N r c τ - finiteVal N r' c' τ| ≤ 2 * dist (r, c) (r', c') :=
  abs_bellmanVal_sub_le_of_lipschitz zero_le_two
    (fun u₁ u₂ v₁ v₂ ↦ abs_copDist_sub_le_two_mul u₁ u₂ v₁ v₂) N r r' c c' τ

/-- Bounded-perturbation version of `abs_finiteVal_sub_le_two_mul_dist`: if
`dist (r, c) (r', c') ≤ δ`, then `|finiteVal N r c τ - finiteVal N r' c' τ| ≤ 2 * δ`. -/
theorem abs_finiteVal_sub_le_two_mul_dist_of_le (N : ℕ) {r r' : X} {c c' : Fin k → X}
    {δ : ℝ} (hδ : dist (r, c) (r', c') ≤ δ) (τ : ℕ → ℝ) :
    |finiteVal N r c τ - finiteVal N r' c' τ| ≤ 2 * δ :=
  (abs_finiteVal_sub_le_two_mul_dist N r r' c c' τ).trans (mul_le_mul_of_nonneg_left hδ zero_le_two)

/-- Joint continuity of `finiteVal N · · τ` on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_finiteVal (N : ℕ) (τ : ℕ → ℝ) :
    Continuous (fun p : X × (Fin k → X) ↦ finiteVal N p.1 p.2 τ) :=
  continuous_of_two_mul_dist (fun u v ↦ finiteVal N u v τ)
    (fun r r' c c' ↦ abs_finiteVal_sub_le_two_mul_dist N r r' c c' τ)

/-- Agility `ℓ¹` `2`-Lipschitz estimate for `finiteVal` when `τ₁, τ₂` are nonnegative on `[0, N)`.
-/
theorem abs_finiteVal_sub_le_two_mul_agilityL1Dist {N : ℕ} (r : X) (c : Fin k → X)
    {τ₁ τ₂ : ℕ → ℝ} (hτ₁ : ∀ i < N, 0 ≤ τ₁ i) (hτ₂ : ∀ i < N, 0 ≤ τ₂ i) :
    |finiteVal N r c τ₁ - finiteVal N r c τ₂| ≤ 2 * agilityL1Dist N τ₁ τ₂ :=
  abs_bellmanVal_sub_le_agilityL1Dist zero_le_two
    (fun u₁ u₂ v₁ v₂ ↦ abs_copDist_sub_le_two_mul u₁ u₂ v₁ v₂) r c hτ₁ hτ₂

/-- Bounded-perturbation version of `abs_finiteVal_sub_le_two_mul_agilityL1Dist` for nonnegative
agilities. -/
theorem abs_finiteVal_sub_le_two_mul_agilityL1Dist_of_le {N : ℕ} (r : X) (c : Fin k → X)
    {τ₁ τ₂ : ℕ → ℝ} (hτ₁ : IsNonnegAgility τ₁) (hτ₂ : IsNonnegAgility τ₂)
    {ε : ℝ} (hε : agilityL1Dist N τ₁ τ₂ ≤ ε) :
    |finiteVal N r c τ₁ - finiteVal N r c τ₂| ≤ 2 * ε :=
  (abs_finiteVal_sub_le_two_mul_agilityL1Dist r c (fun i _ ↦ hτ₁ i) (fun i _ ↦ hτ₂ i)).trans
    (mul_le_mul_of_nonneg_left hε zero_le_two)

/-- Elementary subdivision does not decrease `finiteVal`. -/
theorem finiteVal_le_elemSubdiv {N i : ℕ} (hi : i < N) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (r : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : ∀ j < N, 0 ≤ τ j) :
    finiteVal N r c τ ≤ finiteVal (N + 1) r c (elemSubdiv τ i α) :=
  bellmanVal_le_elemSubdiv zero_le_two
    (fun u₁ u₂ v₁ v₂ ↦ abs_copDist_sub_le_two_mul u₁ u₂ v₁ v₂) hi hα0 hα1 r c hτ

/-- Any finite subdivision of a positive agility does not decrease `finiteVal`. -/
theorem finiteVal_le_of_isFiniteSubdivision {N' N : ℕ} {τ' τ : ℕ → ℝ}
    (hpos' : IsPosAgility τ') (hpos : IsPosAgility τ)
    (hsub : IsFiniteSubdivision N' τ' N τ) (r : X) (c : Fin k → X) :
    finiteVal N r c τ ≤ finiteVal N' r c τ' :=
  bellmanVal_le_of_isFiniteSubdivision zero_le_two
    (fun u₁ u₂ v₁ v₂ ↦ abs_copDist_sub_le_two_mul u₁ u₂ v₁ v₂) hpos' hpos hsub r c

section Attainment

variable [CompactSpace X]

omit [CompactSpace X] in
private lemma continuous_inner_sInf (N : ℕ) (c : Fin k → X) (τ : ℕ → ℝ) :
    Continuous (fun r' : X ↦ sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0))) := by
  refine continuous_iff_continuousAt.2 fun r₀ ↦ Metric.continuousAt_iff.2 fun ε hε ↦ ?_
  refine ⟨ε / 2, half_pos hε, fun r₁ hr₁ ↦ ?_⟩
  let R := max (τ 0) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hne : (Metric.closedBall c R).Nonempty := ⟨c, Metric.mem_closedBall_self hR⟩
  have hbdd : ∀ r', BddBelow ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c R) :=
    fun r' ↦ ⟨0, by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg N r' c' (shift τ)⟩
  have hside : ∀ u v : X,
      sInf ((fun c' ↦ finiteVal N u c' (shift τ)) '' Metric.closedBall c R) -
        sInf ((fun c' ↦ finiteVal N v c' (shift τ)) '' Metric.closedBall c R) ≤ 2 * dist u v := by
    intro u v
    rw [sub_le_comm]
    refine le_csInf (Set.Nonempty.image _ hne) ?_
    rintro _ ⟨c', hc', rfl⟩
    have hle := csInf_le (hbdd u) ⟨c', hc', rfl⟩
    have hdiff := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist N u v c' c' (shift τ))).1
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hdiff
    linarith
  rw [Real.dist_eq]
  have habs : |sInf ((fun c' ↦ finiteVal N r₁ c' (shift τ)) '' Metric.closedBall c R) -
      sInf ((fun c' ↦ finiteVal N r₀ c' (shift τ)) '' Metric.closedBall c R)| ≤ 2 * dist r₁ r₀ :=
    abs_sub_le_iff.2 ⟨hside r₁ r₀, by rw [dist_comm r₁ r₀]; exact hside r₀ r₁⟩
  exact habs.trans_lt (by linarith)

/-- Existence of an optimal cop response attaining the inner infimum in `finiteVal (N + 1)`. -/
theorem exists_optimal_cop_step (N : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    ∃ c' ∈ Metric.closedBall c (max (τ 0) 0),
      finiteVal N r' c' (shift τ) =
        sInf ((fun c'' ↦ finiteVal N r' c'' (shift τ)) '' Metric.closedBall c (max (τ 0) 0)) := by
  let S := Metric.closedBall c (max (τ 0) 0)
  have hne : S.Nonempty := ⟨c, Metric.mem_closedBall_self (le_max_right _ _)⟩
  have hcont : Continuous (fun c'' : Fin k → X ↦ finiteVal N r' c'' (shift τ)) :=
    (continuous_finiteVal N (shift τ)).comp (continuous_const.prodMk continuous_id)
  obtain ⟨c', hc', hmin⟩ :=
    Metric.isClosed_closedBall.isCompact.exists_isMinOn hne hcont.continuousOn
  refine ⟨c', hc', le_antisymm ?_ ?_⟩
  · refine le_csInf (Set.Nonempty.image _ hne) ?_; rintro _ ⟨c'', hc'', rfl⟩; exact hmin hc''
  · exact csInf_le ⟨finiteVal N r' c' (shift τ), by rintro _ ⟨c'', hc'', rfl⟩; exact hmin hc''⟩
      ⟨c', hc', rfl⟩

/-- Existence of an optimal robber move attaining the outer supremum in `finiteVal (N + 1)`. -/
theorem exists_optimal_robber_step (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    ∃ r' ∈ Metric.closedBall r (max (τ 0) 0),
      sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c (max (τ 0) 0)) =
        finiteVal (N + 1) r c τ := by
  let S := Metric.closedBall r (max (τ 0) 0)
  let g : X → ℝ := fun r' ↦
    sInf ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c (max (τ 0) 0))
  have hne : S.Nonempty := ⟨r, Metric.mem_closedBall_self (le_max_right _ _)⟩
  obtain ⟨r', hr', hmax⟩ := Metric.isClosed_closedBall.isCompact.exists_isMaxOn hne
    (continuous_inner_sInf N c τ).continuousOn
  refine ⟨r', hr', ?_⟩
  rw [finiteVal_succ]
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨g r', by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨r', hr', rfl⟩
  · exact csSup_le (Set.Nonempty.image g hne) (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu)

/-- Optimal first-step robber move in the `(N + 1)`-step finite game `finiteVal (N + 1) r c τ`. -/
noncomputable def optRobberStep (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) : X :=
  (exists_optimal_robber_step N r c τ).choose

/-- Optimal first-step cop response to `r'` in the `(N + 1)`-step finite game starting from `c`. -/
noncomputable def optCopStep (N : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) : Fin k → X :=
  (exists_optimal_cop_step N r' c τ).choose

lemma optRobberStep_mem_closedBall (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    optRobberStep N r c τ ∈ Metric.closedBall r (max (τ 0) 0) :=
  (exists_optimal_robber_step N r c τ).choose_spec.1

lemma dist_optRobberStep_le {N : ℕ} (r : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : 0 ≤ τ 0) :
    dist r (optRobberStep N r c τ) ≤ τ 0 := by
  have h := Metric.mem_closedBall.mp (optRobberStep_mem_closedBall N r c τ)
  rw [max_eq_left hτ, dist_comm] at h; exact h

lemma optRobberStep_spec (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    sInf ((fun c' ↦ finiteVal N (optRobberStep N r c τ) c' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0)) = finiteVal (N + 1) r c τ :=
  (exists_optimal_robber_step N r c τ).choose_spec.2

lemma optCopStep_mem_closedBall (N : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    optCopStep N r' c τ ∈ Metric.closedBall c (max (τ 0) 0) :=
  (exists_optimal_cop_step N r' c τ).choose_spec.1

lemma dist_optCopStep_le {N : ℕ} (r' : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : 0 ≤ τ 0) :
    dist c (optCopStep N r' c τ) ≤ τ 0 := by
  have h := Metric.mem_closedBall.mp (optCopStep_mem_closedBall N r' c τ)
  rw [max_eq_left hτ, dist_comm] at h; exact h

lemma dist_optCopStep_apply_le {N : ℕ} (r' : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : 0 ≤ τ 0)
    (i : Fin k) : dist (c i) (optCopStep N r' c τ i) ≤ τ 0 :=
  (dist_le_pi_dist c (optCopStep N r' c τ) i).trans (dist_optCopStep_le r' c hτ)

lemma optCopStep_spec (N : ℕ) (r' : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r' (optCopStep N r' c τ) (shift τ) =
      sInf ((fun c'' ↦ finiteVal N r' c'' (shift τ)) '' Metric.closedBall c (max (τ 0) 0)) :=
  (exists_optimal_cop_step N r' c τ).choose_spec.2

/-- Optimality of `optCopStep`: for any admissible cop move `c'`, `optCopStep` achieves a value
at least as small as `c'`. -/
theorem finiteVal_optCopStep_le {N : ℕ} {r' : X} {c c' : Fin k → X} {τ : ℕ → ℝ}
    (hτ : 0 ≤ τ 0) (hc' : ∀ i, dist (c i) (c' i) ≤ τ 0) :
    finiteVal N r' (optCopStep N r' c τ) (shift τ) ≤ finiteVal N r' c' (shift τ) := by
  rw [optCopStep_spec]
  have hc'_mem : c' ∈ Metric.closedBall c (max (τ 0) 0) := by
    rw [Metric.mem_closedBall, max_eq_left hτ]
    exact (dist_pi_le_iff hτ).2 fun i ↦ by rw [dist_comm]; exact hc' i
  exact csInf_le ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg N r' c'' (shift τ)⟩
    ⟨c', hc'_mem, rfl⟩

/-- Against `optCopStep`, any admissible robber move `r'` gives value at most
`finiteVal (N + 1) r c τ`. -/
theorem finiteVal_optCopStep_le_succ {N : ℕ} {r r' : X} {c : Fin k → X} {τ : ℕ → ℝ}
    (hτ : 0 ≤ τ 0) (hr' : dist r r' ≤ τ 0) :
    finiteVal N r' (optCopStep N r' c τ) (shift τ) ≤ finiteVal (N + 1) r c τ := by
  rw [optCopStep_spec, finiteVal_succ_of_nonneg hτ, max_eq_left hτ]
  have hr'_mem : r' ∈ Metric.closedBall r (τ 0) := by
    rw [Metric.mem_closedBall, dist_comm]; exact hr'
  have houter := bellmanVal_outer_bddAbove zero_le_two
    (fun u₁ u₂ v₁ v₂ ↦ abs_copDist_sub_le_two_mul u₁ u₂ v₁ v₂) N r c τ
  rw [max_eq_left hτ] at houter
  exact le_csSup houter ⟨r', hr'_mem, rfl⟩

/-- Against `optRobberStep`, any admissible cop move `c'` gives value at least
`finiteVal (N + 1) r c τ`. -/
theorem le_finiteVal_optRobberStep {N : ℕ} {r : X} {c c' : Fin k → X} {τ : ℕ → ℝ}
    (hτ : 0 ≤ τ 0) (hc' : ∀ i, dist (c i) (c' i) ≤ τ 0) :
    finiteVal (N + 1) r c τ ≤ finiteVal N (optRobberStep N r c τ) c' (shift τ) := by
  rw [← optRobberStep_spec N r c τ]
  have hc'_mem : c' ∈ Metric.closedBall c (max (τ 0) 0) := by
    rw [Metric.mem_closedBall, max_eq_left hτ]
    exact (dist_pi_le_iff hτ).2 fun i ↦ by rw [dist_comm]; exact hc' i
  exact csInf_le ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg N _ c'' (shift τ)⟩
    ⟨c', hc'_mem, rfl⟩

/-- Exact minimax attainment by `optRobberStep` and `optCopStep`. -/
theorem finiteVal_succ_eq_opt (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal (N + 1) r c τ =
      finiteVal N (optRobberStep N r c τ)
        (optCopStep N (optRobberStep N r c τ) c τ) (shift τ) := by
  rw [optCopStep_spec, optRobberStep_spec]

end Attainment

end GeodesicFiniteVal

end FiniteVal

/-! ### 3. Infinite Fixed-Agility, Fixed-Duration, and Standard Value Functions -/

section AsymptoticValues

/-- Infinite-horizon game value `\Val(r, c, τ) = \inf_N \Val(r, c, N, τ^N)` for a fixed agility
`τ` (Eq. (4)). -/
noncomputable def infVal {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (r : X) (c : Fin k → X) (τ : ℕ → ℝ) : ℝ :=
  ⨅ N : ℕ, finiteVal N r c τ

/-- Predicate asserting that the `N`-step finite game `ε`-approximates `\Gamma(r, c, τ)`
(line 272). -/
def IsEpsApprox {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (ε : ℝ) (r : X) (c : Fin k → X) (N : ℕ) (τ : ℕ → ℝ) : Prop :=
  finiteVal N r c τ - infVal r c τ < ε

/-- Fixed-duration game value `\Val(r, c, T)` (Eq. (5)). -/
noncomputable def durationVal {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (r : X) (c : Fin k → X) (T : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧ partialSum τ N = T ∧
    v = finiteVal N r c τ}

/-- Standard game value `\Val(r, c) = \inf_{T > 0} \Val(r, c, T)` (Eq. (6)). -/
noncomputable def stdVal {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]
    (r : X) (c : Fin k → X) : ℝ :=
  sInf (durationVal r c '' Set.Ioi (0 : ℝ))

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

lemma infVal_def (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    infVal r c τ = ⨅ N : ℕ, finiteVal N r c τ := rfl

lemma isEpsApprox_def (ε : ℝ) (r : X) (c : Fin k → X) (N : ℕ) (τ : ℕ → ℝ) :
    IsEpsApprox ε r c N τ ↔ finiteVal N r c τ - infVal r c τ < ε := Iff.rfl

@[simp, grind =]
lemma isEpsApprox_iff (ε : ℝ) (r : X) (c : Fin k → X) (N : ℕ) (τ : ℕ → ℝ) :
    IsEpsApprox ε r c N τ ↔ finiteVal N r c τ - infVal r c τ < ε := Iff.rfl

lemma durationVal_def (r : X) (c : Fin k → X) (T : ℝ) :
    durationVal r c T =
      sSup {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧ partialSum τ N = T ∧
        v = finiteVal N r c τ} := rfl

lemma stdVal_def (r : X) (c : Fin k → X) :
    stdVal r c = sInf (durationVal r c '' Set.Ioi (0 : ℝ)) := rfl

private lemma finiteVal_range_bddBelow (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    BddBelow (Set.range fun N ↦ finiteVal N r c τ) :=
  ⟨0, by rintro _ ⟨N, rfl⟩; exact finiteVal_nonneg N r c τ⟩

/-- `infVal` is always nonnegative. -/
theorem infVal_nonneg (r : X) (c : Fin k → X) (τ : ℕ → ℝ) : 0 ≤ infVal r c τ :=
  le_ciInf fun N ↦ finiteVal_nonneg N r c τ

/-- `infVal r c τ` is at most `finiteVal N r c τ` for every `N`. -/
theorem infVal_le_finiteVal (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    infVal r c τ ≤ finiteVal N r c τ :=
  ciInf_le (finiteVal_range_bddBelow r c τ) N

/-- Lower bound characterization for `infVal`. -/
theorem le_infVal_iff {a : ℝ} {r : X} {c : Fin k → X} {τ : ℕ → ℝ} :
    a ≤ infVal r c τ ↔ ∀ N : ℕ, a ≤ finiteVal N r c τ :=
  le_ciInf_iff (finiteVal_range_bddBelow r c τ)

/-- `infVal r c τ` is at most `copDist r c`. -/
theorem infVal_le_copDist (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    infVal r c τ ≤ copDist r c := by
  simpa only [finiteVal_zero] using infVal_le_finiteVal 0 r c τ

/-- Nonnegativity of the `ε`-approximation error `finiteVal N r c τ - infVal r c τ`. -/
theorem sub_nonneg_of_infVal (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    0 ≤ finiteVal N r c τ - infVal r c τ :=
  sub_nonneg.mpr (infVal_le_finiteVal N r c τ)

private lemma durationValSet_nonempty (r : X) (c : Fin k → X) {T : ℝ} (hT : 0 < T) :
    {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧ partialSum τ N = T ∧
      v = finiteVal N r c τ}.Nonempty :=
  ⟨finiteVal 1 r c (constAgility T), 1, constAgility T,
    fun _ ↦ by rw [constAgility_apply]; exact hT, by simp [partialSum_def, constAgility_apply], rfl⟩

private lemma durationVal_image_nonempty (r : X) (c : Fin k → X) :
    (durationVal r c '' Set.Ioi (0 : ℝ)).Nonempty :=
  ⟨durationVal r c 1, 1, one_pos, rfl⟩

end PseudoMetric

section GeodesicValues

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

/-- Limit characterization of `infVal` (Eq. (4)): `finiteVal N r c τ → infVal r c τ` as
`N → ∞`. -/
theorem tendsto_finiteVal_infVal (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    Filter.Tendsto (fun N ↦ finiteVal N r c τ) Filter.atTop (nhds (infVal r c τ)) :=
  tendsto_atTop_ciInf (finiteVal_anti r c τ) (finiteVal_range_bddBelow r c τ)

/-- For every `ε > 0`, some finite `N`-step game `ε`-approximates `\Gamma(r, c, τ)`. -/
theorem exists_isEpsApprox {ε : ℝ} (hε : 0 < ε) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    ∃ N : ℕ, IsEpsApprox ε r c N τ := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_finiteVal_infVal r c τ) ε hε
  refine ⟨N, ?_⟩
  rw [isEpsApprox_iff]
  have h := hN N (le_refl N)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg_of_infVal N r c τ)] at h
  exact h

/-- Position `2`-Lipschitz estimate for `infVal`. -/
theorem abs_infVal_sub_le_two_mul_dist (r r' : X) (c c' : Fin k → X) (τ : ℕ → ℝ) :
    |infVal r c τ - infVal r' c' τ| ≤ 2 * dist (r, c) (r', c') := by
  have hside : ∀ (u u' : X) (v v' : Fin k → X),
      infVal u v τ - infVal u' v' τ ≤ 2 * dist (u, v) (u', v') := by
    intro u u' v v'
    rw [sub_le_comm]
    refine le_infVal_iff.2 fun N ↦ ?_
    have h1 := infVal_le_finiteVal N u v τ
    have h2 := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist N u u' v v' τ)).1
    linarith
  exact abs_sub_le_iff.2 ⟨hside r r' c c', by
    simpa only [dist_comm (r', c') (r, c)] using hside r' r c' c⟩

/-- Joint continuity of `infVal · · τ` on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_infVal (τ : ℕ → ℝ) :
    Continuous (fun p : X × (Fin k → X) ↦ infVal p.1 p.2 τ) :=
  continuous_of_two_mul_dist (fun u v ↦ infVal u v τ)
    (fun r r' c c' ↦ abs_infVal_sub_le_two_mul_dist r r' c c' τ)

/-- Infinite subdivision monotonicity for `infVal`: subdividing a positive agility does not
decrease `infVal`. -/
theorem infVal_le_of_isSubdivision {τ' τ : ℕ → ℝ} (hsub : IsSubdivision τ' τ)
    (hpos' : IsPosAgility τ') (hpos : IsPosAgility τ) (r : X) (c : Fin k → X) :
    infVal r c τ ≤ infVal r c τ' := by
  refine le_infVal_iff.2 fun M ↦ ?_
  obtain ⟨N', hMN', hfin⟩ := hsub.isFiniteSubdivision M
  exact (infVal_le_finiteVal M r c τ).trans
    ((finiteVal_le_of_isFiniteSubdivision hpos' hpos hfin r c).trans
      (finiteVal_le_of_le hMN' r c τ'))

private lemma durationValSet_bddAbove (r : X) (c : Fin k → X) (T : ℝ) :
    BddAbove {v : ℝ | ∃ (N : ℕ) (τ : ℕ → ℝ), IsPosAgility τ ∧ partialSum τ N = T ∧
      v = finiteVal N r c τ} :=
  ⟨copDist r c, by rintro _ ⟨N, τ, _, _, rfl⟩; exact finiteVal_le_copDist N r c τ⟩

/-- Every positive finite-step realization of duration `T` is bounded above by `durationVal r c T`.
-/
theorem finiteVal_le_durationVal {N : ℕ} {τ : ℕ → ℝ} (hτ : IsPosAgility τ) {T : ℝ}
    (hT : partialSum τ N = T) (r : X) (c : Fin k → X) :
    finiteVal N r c τ ≤ durationVal r c T := by
  rw [durationVal_def]
  exact le_csSup (durationValSet_bddAbove r c T) ⟨N, τ, hτ, hT, rfl⟩

/-- `durationVal r c T` is nonnegative for `0 < T`. -/
theorem durationVal_nonneg (r : X) (c : Fin k → X) {T : ℝ} (hT : 0 < T) :
    0 ≤ durationVal r c T := by
  have h := finiteVal_le_durationVal (N := 1) (τ := constAgility T) (T := T)
    (fun _ ↦ by rw [constAgility_apply]; exact hT)
    (by simp [partialSum_def, constAgility_apply]) r c
  exact (finiteVal_nonneg 1 r c (constAgility T)).trans h

/-- `durationVal r c T` is at most `copDist r c` for `0 < T`. -/
theorem durationVal_le_copDist (r : X) (c : Fin k → X) {T : ℝ} (hT : 0 < T) :
    durationVal r c T ≤ copDist r c := by
  rw [durationVal_def]
  refine csSup_le (durationValSet_nonempty r c hT) ?_
  rintro _ ⟨N, τ, _, _, rfl⟩
  exact finiteVal_le_copDist N r c τ

/-- `durationVal r c T` is nonincreasing in `T > 0`. -/
theorem durationVal_anti (r : X) (c : Fin k → X) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) :
    durationVal r c T₂ ≤ durationVal r c T₁ := by
  rcases eq_or_lt_of_le h12 with rfl | hlt
  · exact le_rfl
  rw [durationVal_def]
  refine csSup_le (durationValSet_nonempty r c (hT₁.trans hlt)) ?_
  rintro _ ⟨N, τ, hτ, hsum, rfl⟩
  obtain ⟨N', M, τ', hMN', hpos', hsub, hsum'⟩ :=
    exists_subdiv_split_at_duration hτ hT₁ (hsum.symm ▸ hlt)
  exact (finiteVal_le_of_isFiniteSubdivision hpos' hτ hsub r c).trans
    ((finiteVal_le_of_le hMN'.le r c τ').trans (finiteVal_le_durationVal hpos' hsum' r c))

/-- Position `2`-Lipschitz estimate for `durationVal` at any duration `T > 0`. -/
theorem abs_durationVal_sub_le_two_mul_dist (r r' : X) (c c' : Fin k → X) {T : ℝ} (hT : 0 < T) :
    |durationVal r c T - durationVal r' c' T| ≤ 2 * dist (r, c) (r', c') := by
  have hside : ∀ (u u' : X) (v v' : Fin k → X),
      durationVal u v T - durationVal u' v' T ≤ 2 * dist (u, v) (u', v') := by
    intro u u' v v'
    rw [durationVal_def, sub_le_iff_le_add]
    refine csSup_le (durationValSet_nonempty u v hT) ?_
    rintro _ ⟨N, τ, hτ, hsum, rfl⟩
    have hdiff := (abs_sub_le_iff.mp (abs_finiteVal_sub_le_two_mul_dist N u u' v v' τ)).1
    have hle := finiteVal_le_durationVal hτ hsum u' v'
    linarith
  exact abs_sub_le_iff.2 ⟨hside r r' c c', by
    simpa only [dist_comm (r', c') (r, c)] using hside r' r c' c⟩

/-- Joint continuity of `durationVal · · T` on `X × (Fin k → X)` for `T > 0`. -/
@[continuity, fun_prop]
theorem continuous_durationVal {T : ℝ} (hT : 0 < T) :
    Continuous (fun p : X × (Fin k → X) ↦ durationVal p.1 p.2 T) :=
  continuous_of_two_mul_dist (fun u v ↦ durationVal u v T)
    (fun r r' c c' ↦ abs_durationVal_sub_le_two_mul_dist r r' c c' hT)

private lemma durationVal_image_bddBelow (r : X) (c : Fin k → X) :
    BddBelow (durationVal r c '' Set.Ioi (0 : ℝ)) :=
  ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact durationVal_nonneg r c hT⟩

/-- `stdVal` is always nonnegative. -/
theorem stdVal_nonneg (r : X) (c : Fin k → X) : 0 ≤ stdVal r c := by
  rw [stdVal_def]
  exact le_csInf (durationVal_image_nonempty r c) fun _ ⟨T, hT, hEq⟩ ↦
    hEq ▸ durationVal_nonneg r c hT

/-- For any `T > 0`, `stdVal r c ≤ durationVal r c T`. -/
theorem stdVal_le_durationVal (r : X) (c : Fin k → X) {T : ℝ} (hT : 0 < T) :
    stdVal r c ≤ durationVal r c T := by
  rw [stdVal_def]
  exact csInf_le (durationVal_image_bddBelow r c) ⟨T, hT, rfl⟩

/-- `stdVal r c` is at most `copDist r c`. -/
theorem stdVal_le_copDist (r : X) (c : Fin k → X) : stdVal r c ≤ copDist r c :=
  (stdVal_le_durationVal r c one_pos).trans (durationVal_le_copDist r c one_pos)

/-- Limit characterization of `stdVal`: `durationVal r c T → stdVal r c` as `T → ∞`. -/
theorem tendsto_durationVal_stdVal (r : X) (c : Fin k → X) :
    Filter.Tendsto (durationVal r c) Filter.atTop (nhds (stdVal r c)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v, hv, hlt⟩ := exists_lt_of_csInf_lt (durationVal_image_nonempty r c)
    (show stdVal r c < stdVal r c + ε by linarith)
  rcases hv with ⟨T₀, hT₀, rfl⟩
  refine ⟨T₀, fun T hT ↦ ?_⟩
  have hle1 : stdVal r c ≤ durationVal r c T := stdVal_le_durationVal r c (lt_of_lt_of_le hT₀ hT)
  have hle2 : durationVal r c T ≤ durationVal r c T₀ := durationVal_anti r c hT₀ hT
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  linarith

/-- Position `2`-Lipschitz estimate for `stdVal`. -/
theorem abs_stdVal_sub_le_two_mul_dist (r r' : X) (c c' : Fin k → X) :
    |stdVal r c - stdVal r' c'| ≤ 2 * dist (r, c) (r', c') := by
  have hside : ∀ (u u' : X) (v v' : Fin k → X),
      stdVal u v - stdVal u' v' ≤ 2 * dist (u, v) (u', v') := by
    intro u u' v v'
    rw [sub_le_comm]
    nth_rw 2 [stdVal_def]
    refine le_csInf (durationVal_image_nonempty u' v') ?_
    rintro _ ⟨T, hT, rfl⟩
    have h1 := stdVal_le_durationVal u v hT
    have h2 := (abs_sub_le_iff.mp (abs_durationVal_sub_le_two_mul_dist u u' v v' hT)).1
    linarith
  exact abs_sub_le_iff.2 ⟨hside r r' c c', by
    simpa only [dist_comm (r', c') (r, c)] using hside r' r c' c⟩

/-- Joint continuity of `stdVal` on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_stdVal :
    Continuous (fun p : X × (Fin k → X) ↦ stdVal p.1 p.2) :=
  continuous_of_two_mul_dist stdVal abs_stdVal_sub_le_two_mul_dist

/-- Upper bound for standard agilities: `infVal r c τ ≤ stdVal r c` for every `IsAgility τ`. -/
theorem infVal_le_stdVal (r : X) (c : Fin k → X) {τ : ℕ → ℝ} (hτ : IsAgility τ) :
    infVal r c τ ≤ stdVal r c := by
  rw [stdVal_def]
  refine le_csInf (durationVal_image_nonempty r c) ?_
  rintro _ ⟨T, hT, rfl⟩
  obtain ⟨N, hN⟩ := hτ.exists_partialSum_ge (T + 1)
  obtain ⟨N', M, τ', hMN', hpos', hsub, hsum'⟩ :=
    exists_subdiv_split_at_duration hτ.isPos hT (by linarith)
  exact (infVal_le_finiteVal N r c τ).trans
    ((finiteVal_le_of_isFiniteSubdivision hpos' hτ.isPos hsub r c).trans
      ((finiteVal_le_of_le hMN'.le r c τ').trans (finiteVal_le_durationVal hpos' hsum' r c)))

section CompactIdentity

variable [CompactSpace X]

private lemma exists_durationVal_sub_stdVal_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₂ : ℝ, 0 < T₂ ∧ ∀ (r : X) (c : Fin k → X), durationVal r c T₂ ≤ stdVal r c + δ := by
  classical
  have hcov : (Set.univ : Set (X × (Fin k → X))) ⊆
      ⋃ p : X × (Fin k → X), Metric.ball p (δ / 8) :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X × (Fin k → X) ↦ Metric.ball p (δ / 8)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hp_time : ∀ p : X × (Fin k → X),
      ∃ T_p : ℝ, 0 < T_p ∧ durationVal p.1 p.2 T_p ≤ stdVal p.1 p.2 + δ / 2 := by
    intro p
    obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp (tendsto_durationVal_stdVal p.1 p.2)
      (δ / 2) (by positivity)
    refine ⟨max 1 T₁, by positivity, ?_⟩
    have h := hT₁ (max 1 T₁) (le_max_right _ _)
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (stdVal_le_durationVal p.1 p.2 (lt_of_lt_of_le one_pos (le_max_left _ _))))] at h
    linarith
  choose T_p hT_p_pos hT_p_le using hp_time
  let T₂ : ℝ := if hne : s.Nonempty then max 1 (s.sup' hne T_p) else 1
  have hT₂_pos : 0 < T₂ := by
    by_cases hne : s.Nonempty
    · simp only [T₂, hne, ↓reduceDIte]; positivity
    · simp only [T₂, hne, ↓reduceDIte]; exact one_pos
  refine ⟨T₂, hT₂_pos, fun r c ↦ ?_⟩
  have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (δ / 8) := hs (Set.mem_univ _)
  rw [Set.mem_iUnion₂] at hmem
  rcases hmem with ⟨p, hp, hdist⟩
  have hpT₂ : T_p p ≤ T₂ := by
    dsimp only [T₂]
    split_ifs with hne
    · exact (Finset.le_sup' T_p hp).trans (le_max_right _ _)
    · exact absurd ⟨p, hp⟩ hne
  have hdur_anti := durationVal_anti p.1 p.2 (hT_p_pos p) hpT₂
  have h1 := (abs_sub_le_iff.mp (abs_durationVal_sub_le_two_mul_dist r p.1 c p.2 hT₂_pos)).1
  have h2 := (abs_sub_le_iff.mp (abs_stdVal_sub_le_two_mul_dist p.1 r p.2 c)).1
  have hdp : dist (r, c) p < δ / 8 := Metric.mem_ball.mp hdist
  have hdp' : dist p (r, c) < δ / 8 := by rwa [dist_comm]
  linarith [hT_p_le p]

private lemma exists_pointwise_bellman_stdVal_ge (r₀ : X) (c₀ : Fin k → X) {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (σ : ℕ → ℝ), 1 ≤ M ∧ IsPosAgility σ ∧ partialSum σ M = 1 ∧
      stdVal r₀ c₀ - η ≤ bellmanVal M stdVal r₀ c₀ σ := by
  obtain ⟨T₂, hT₂_pos, hT₂_unif⟩ := exists_durationVal_sub_stdVal_lt (X := X) (k := k)
    (δ := η / 2) (by positivity)
  have h12_pos : 0 < 1 + T₂ := by linarith
  have hlt : stdVal r₀ c₀ - η / 2 < durationVal r₀ c₀ (1 + T₂) := by
    have hle := stdVal_le_durationVal r₀ c₀ h12_pos; linarith
  rw [durationVal_def, lt_csSup_iff (durationValSet_bddAbove r₀ c₀ (1 + T₂))
    (durationValSet_nonempty r₀ c₀ h12_pos)] at hlt
  rcases hlt with ⟨_, ⟨K, ρ, hρ_pos, hρ_sum, rfl⟩, hK_gt⟩
  obtain ⟨K', M, τ', hMK', hpos', hsub, hsum_M⟩ :=
    exists_subdiv_split_at_duration hρ_pos one_pos (hρ_sum.symm ▸ (by linarith : 1 < 1 + T₂))
  have hM_ge : 1 ≤ M := by
    by_contra hM0; have hMeq : M = 0 := by omega
    rw [hMeq, partialSum_zero] at hsum_M; linarith
  let N := K' - M
  have hMN : M + N = K' := Nat.add_sub_of_le hMK'.le
  have hsum_N : partialSum (shift^[M] τ') N = T₂ := by
    have hfull := partialSum_add τ' M N; rw [hMN, hsub.partialSum_eq, hρ_sum, hsum_M] at hfull
    linarith
  have htail_le : ∀ r' c', finiteVal N r' c' (shift^[M] τ') ≤ stdVal r' c' + η / 2 :=
    fun r' c' ↦ (finiteVal_le_durationVal (hpos'.shift_iterate M) hsum_N r' c').trans
      (hT₂_unif r' c')
  have hbell_step : finiteVal K' r₀ c₀ τ' ≤ bellmanVal M stdVal r₀ c₀ τ' + η / 2 := by
    rw [finiteVal_def, ← hMN, bellmanVal_add]
    have hmono := bellmanVal_mono zero_le_two zero_le_two
      (fun u₁ u₂ v₁ v₂ ↦ abs_bellmanVal_sub_le_of_lipschitz zero_le_two
        (fun a₁ a₂ b₁ b₂ ↦ abs_copDist_sub_le_two_mul a₁ a₂ b₁ b₂) N u₁ u₂ v₁ v₂ (shift^[M] τ'))
      (fun u₁ u₂ v₁ v₂ ↦ by
        simpa only [add_sub_add_right_eq_sub] using abs_stdVal_sub_le_two_mul_dist u₁ u₂ v₁ v₂)
      htail_le M r₀ c₀ τ'
    have hconst := bellmanVal_add_const zero_le_two
      abs_stdVal_sub_le_two_mul_dist (η / 2) M r₀ c₀ τ'
    linarith
  have hfin_sub := finiteVal_le_of_isFiniteSubdivision hpos' hρ_pos hsub r₀ c₀
  exact ⟨M, τ', hM_ge, hpos', hsum_M, by linarith⟩

private lemma exists_uniform_bellman_stdVal_ge {η : ℝ} (hη : 0 < η) :
    ∃ (M : ℕ) (τ_blk : ℕ → ℝ), 1 ≤ M ∧ IsPosAgility τ_blk ∧ partialSum τ_blk M = 1 ∧
      ∀ (r : X) (c : Fin k → X), stdVal r c - η ≤ bellmanVal M stdVal r c τ_blk := by
  classical
  have hcov : (Set.univ : Set (X × (Fin k → X))) ⊆
      ⋃ p : X × (Fin k → X), Metric.ball p (η / 8) :=
    fun p _ ↦ Set.mem_iUnion.2 ⟨p, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : X × (Fin k → X) ↦ Metric.ball p (η / 8)) (fun _ ↦ Metric.isOpen_ball) hcov
  by_cases hne : s.Nonempty
  · have hp_blk : ∀ p : X × (Fin k → X),
        ∃ (M_p : ℕ) (σ_p : ℕ → ℝ), 1 ≤ M_p ∧ IsPosAgility σ_p ∧ partialSum σ_p M_p = 1 ∧
          stdVal p.1 p.2 - η / 2 ≤ bellmanVal M_p stdVal p.1 p.2 σ_p :=
      fun p ↦ exists_pointwise_bellman_stdVal_ge p.1 p.2 (by positivity)
    choose M_p σ_p hM_p_ge hσ_p_pos hσ_p_sum hσ_p_le using hp_blk
    obtain ⟨M, τ_blk, hτ_pos, hτ_sum, hτ_sub⟩ :=
      exists_finite_common_subdivision_finset s hne M_p σ_p 1
        (fun p _ ↦ hσ_p_pos p) (fun p _ ↦ hσ_p_sum p)
    obtain ⟨p₀, hp₀⟩ := hne
    refine ⟨M, τ_blk, (hM_p_ge p₀).trans (hτ_sub p₀ hp₀).le, hτ_pos, hτ_sum, fun r c ↦ ?_⟩
    have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (η / 8) := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, hdist⟩
    have hsub_mono := bellmanVal_le_of_isFiniteSubdivision zero_le_two
      abs_stdVal_sub_le_two_mul_dist hτ_pos (hσ_p_pos p) (hτ_sub p hp) p.1 p.2
    have h1 := (abs_sub_le_iff.mp (abs_stdVal_sub_le_two_mul_dist r p.1 c p.2)).1
    have h2 := (abs_sub_le_iff.mp (abs_bellmanVal_sub_le_of_lipschitz zero_le_two
      abs_stdVal_sub_le_two_mul_dist M p.1 r p.2 c τ_blk)).1
    have hdp : dist (r, c) p < η / 8 := Metric.mem_ball.mp hdist
    have hdp' : dist p (r, c) < η / 8 := by rwa [dist_comm]
    linarith [hσ_p_le p]
  · refine ⟨1, constAgility 1, le_rfl, fun _ ↦ one_pos,
      by simp [partialSum_def, constAgility_apply], fun r c ↦ ?_⟩
    exfalso
    have hmem : (r, c) ∈ ⋃ p ∈ s, Metric.ball p (η / 8) := hs (Set.mem_univ _)
    rw [Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨p, hp, _⟩
    exact hne ⟨p, hp⟩

/-- Line 303 identity: the standard game value `\Val(r, c)` equals the supremum of `\Val(r, c, τ)`
over all standard agilities `τ ∈ Σ⁰`. -/
theorem stdVal_eq_sSup_infVal (r : X) (c : Fin k → X) :
    stdVal r c = sSup (infVal r c '' {τ : ℕ → ℝ | IsAgility τ}) := by
  have hne : (infVal r c '' {τ : ℕ → ℝ | IsAgility τ}).Nonempty :=
    ⟨infVal r c (constAgility 1), constAgility 1, isAgility_constAgility one_pos, rfl⟩
  have hle_sup : sSup (infVal r c '' {τ : ℕ → ℝ | IsAgility τ}) ≤ stdVal r c := by
    refine csSup_le hne ?_; rintro _ ⟨τ, hτ, rfl⟩; exact infVal_le_stdVal r c hτ
  refine le_antisymm ?_ hle_sup
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hblk : ∀ m : ℕ, ∃ (N_m : ℕ) (σ_m : ℕ → ℝ),
      1 ≤ N_m ∧ IsPosAgility σ_m ∧ partialSum σ_m N_m = 1 ∧
        ∀ (u : X) (v : Fin k → X), stdVal u v - ε / 2 ^ (m + 1) ≤
          bellmanVal N_m stdVal u v σ_m :=
    fun m ↦ exists_uniform_bellman_stdVal_ge (by positivity)
  choose N σ hN_ge hσ_pos hσ_sum hσ_bound using hblk
  let τ := concatSeq N σ
  have hτ_ag : IsAgility τ := isAgility_concatSeq hN_ge hσ_pos (fun m ↦ (hσ_sum m).ge)
  have hchain : ∀ d m : ℕ, ∀ (u : X) (v : Fin k → X),
      stdVal u v - ∑ j ∈ Finset.Ico m (m + d), ε / 2 ^ (j + 1) ≤
        finiteVal (blockStart N (m + d) - blockStart N m) u v (shift^[blockStart N m] τ) := by
    intro d
    induction d with
    | zero =>
      intro m u v
      simp only [add_zero, Finset.Ico_self, Finset.sum_empty, sub_zero, Nat.sub_self,
        finiteVal_zero]
      exact stdVal_le_copDist u v
    | succ d ih =>
      intro m u v
      have hm_le : blockStart N (m + 1) ≤ blockStart N (m + 1 + d) :=
        (blockStart_strictMono hN_ge).monotone (Nat.le_add_right (m + 1) d)
      have hlen : blockStart N (m + (d + 1)) - blockStart N m =
          N m + (blockStart N (m + 1 + d) - blockStart N (m + 1)) := by
        have h_idx : m + (d + 1) = m + 1 + d := by omega
        rw [h_idx]; have := blockStart_succ N m; omega
      rw [hlen, finiteVal_def, bellmanVal_add]
      have hsh_eq : shift^[N m] (shift^[blockStart N m] τ) = shift^[blockStart N (m + 1)] τ := by
        ext n; rw [shift_iterate, shift_iterate, shift_iterate, blockStart_succ]; congr 1; omega
      have hcongr_blk :
          bellmanVal (N m) (fun (u' : X) (v' : Fin k → X) ↦
              bellmanVal (blockStart N (m + 1 + d) - blockStart N (m + 1)) copDist u' v'
                (shift^[N m] (shift^[blockStart N m] τ))) u v (shift^[blockStart N m] τ) =
          bellmanVal (N m) (fun (u' : X) (v' : Fin k → X) ↦
              finiteVal (blockStart N (m + 1 + d) - blockStart N (m + 1)) u' v'
                (shift^[blockStart N (m + 1)] τ)) u v (σ m) := by
        have hfn : (fun (u' : X) (v' : Fin k → X) ↦
            bellmanVal (blockStart N (m + 1 + d) - blockStart N (m + 1)) copDist u' v'
              (shift^[N m] (shift^[blockStart N m] τ))) =
            (fun (u' : X) (v' : Fin k → X) ↦
              finiteVal (blockStart N (m + 1 + d) - blockStart N (m + 1)) u' v'
                (shift^[blockStart N (m + 1)] τ)) := by
          ext u' v'; rw [hsh_eq, finiteVal_def]
        rw [hfn]
        exact bellmanVal_congr _ u v fun j hj ↦ shift_iterate_concatSeq_eq hN_ge σ m j hj
      rw [hcongr_blk]
      let S := ∑ j ∈ Finset.Ico (m + 1) (m + 1 + d), ε / 2 ^ (j + 1)
      have hsub_ih : ∀ (u' : X) (v' : Fin k → X), stdVal u' v' + (-S) ≤
          finiteVal (blockStart N (m + 1 + d) - blockStart N (m + 1)) u' v'
            (shift^[blockStart N (m + 1)] τ) := fun u' v' ↦ by
        have h := ih (m + 1) u' v'
        linarith
      have hmono := bellmanVal_mono zero_le_two zero_le_two
        (fun a₁ a₂ b₁ b₂ ↦ by
          simpa only [add_sub_add_right_eq_sub] using abs_stdVal_sub_le_two_mul_dist a₁ a₂ b₁ b₂)
        (fun a₁ a₂ b₁ b₂ ↦ abs_finiteVal_sub_le_two_mul_dist
          (blockStart N (m + 1 + d) - blockStart N (m + 1)) a₁ a₂ b₁ b₂
          (shift^[blockStart N (m + 1)] τ))
        hsub_ih (N m) u v (σ m)
      have hconst := bellmanVal_add_const zero_le_two abs_stdVal_sub_le_two_mul_dist (-S)
        (N m) u v (σ m)
      have hsum_ico : ∑ j ∈ Finset.Ico m (m + (d + 1)), ε / 2 ^ (j + 1) =
          ε / 2 ^ (m + 1) + S := by
        rw [show m + (d + 1) = m + 1 + d by omega, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hsum_ico]
      linarith [hσ_bound m u v]
  have hgeom : ∀ K : ℕ, ∑ j ∈ Finset.range K, ε / 2 ^ (j + 1) ≤ ε := by
    intro K
    have hsum : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
      have hpow : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ K) := by
        rw [geom_sum_eq (by norm_num)]; ring
      have hmul : ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) =
          (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ']
      rw [hmul, hpow]
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      linarith
    calc ∑ j ∈ Finset.range K, ε / 2 ^ (j + 1)
        = ε * ∑ j ∈ Finset.range K, (1 / 2 : ℝ) ^ (j + 1) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, inv_pow, div_eq_mul_inv]
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hsum hε.le
      _ = ε := mul_one ε
  have hinf_ge : stdVal r c - ε ≤ infVal r c τ := by
    refine le_infVal_iff.2 fun K ↦ ?_
    have hanti : finiteVal (blockStart N K) r c τ ≤ finiteVal K r c τ :=
      finiteVal_le_of_le ((blockStart_strictMono hN_ge).id_le K) r c τ
    have hblk_K := hchain K 0 r c
    simp only [Nat.zero_add, blockStart_zero, Nat.sub_zero, Function.iterate_zero_apply,
      Nat.Ico_zero_eq_range] at hblk_K
    linarith [hgeom K]
  have hsup_ge : infVal r c τ ≤ sSup (infVal r c '' {τ' : ℕ → ℝ | IsAgility τ'}) :=
    le_csSup ⟨stdVal r c, by rintro _ ⟨τ', hτ', rfl⟩; exact infVal_le_stdVal r c hτ'⟩
      ⟨τ, hτ_ag, rfl⟩
  linarith

end CompactIdentity

end GeodesicValues

end AsymptoticValues

end Papers.arxiv_2112_03018

end
