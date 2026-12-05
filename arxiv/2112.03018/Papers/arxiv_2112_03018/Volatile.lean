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

/-!
# Volatile Cops and Robber Games

This module formalizes finite-step volatile Cops and Robber games with adversarial position
perturbations, the cop-favorable and robber-favorable volatile game values, Lipschitz and
continuity bounds, and the perturbation comparison lemma (Section 6 of Bojan Mohar,
*Min-max theorem for the game of Cops and Robber on geodesic spaces*, `arXiv:2112.03018`).

## Main declarations

* **Volatile perturbation sums**: `Papers.arxiv_2112_03018.pertSum`, `pertSum_def`,
  `pertSum_zero`, `pertSum_succ`, `pertSum_shift`, `pertSum_nonneg`.
* **Volatile game values & bounds**: `Papers.arxiv_2112_03018.volatileValC`,
  `Papers.arxiv_2112_03018.volatileValR`, `volatileValC_nonneg`, `volatileValC_le_finiteVal`,
  `finiteVal_le_volatileValR`, `volatileValC_le_volatileValR`,
  `abs_volatileValC_sub_le_two_mul_dist`, `continuous_volatileValC`,
  `abs_volatileValR_sub_le_two_mul_dist`, `continuous_volatileValR`.
* **Volatile perturbation lemma**: `finiteVal_sub_two_mul_pertSum_le_volatileValC`,
  `volatileValR_le_finiteVal_add_two_mul_partialSum`,
  `volatileValR_succ_le_finiteVal_add_two_mul_pertSum`.

## Source correspondence

* `CR_geodesic_spaces_minmaxthm.tex`, Section 6 (Volatile games):
  - Eq. (8): `volatileValC`.
  - Eq. (9): `volatileValR`.
  - Lemma `\label{lem:value volatile game}`: `pertSum`,
    `finiteVal_sub_two_mul_pertSum_le_volatileValC`,
    `volatileValR_le_finiteVal_add_two_mul_partialSum`,
    `volatileValR_succ_le_finiteVal_add_two_mul_pertSum`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03018

/-! ### 1. Volatile Perturbation Sums -/

section PerturbationSums

/-- Cumulative adversarial perturbation `∑ i ∈ Finset.range (N + 1), eps i` through step `N`. -/
def pertSum (eps : ℕ → ℝ) (N : ℕ) : ℝ := ∑ i ∈ Finset.range (N + 1), eps i

lemma pertSum_def (eps : ℕ → ℝ) (N : ℕ) :
    pertSum eps N = ∑ i ∈ Finset.range (N + 1), eps i := by rfl

lemma pertSum_eq_partialSum_succ (eps : ℕ → ℝ) (N : ℕ) :
    pertSum eps N = partialSum eps (N + 1) := by rfl

@[simp, grind =]
lemma pertSum_zero (eps : ℕ → ℝ) : pertSum eps 0 = eps 0 := by simp [pertSum_def]

lemma pertSum_succ (eps : ℕ → ℝ) (N : ℕ) :
    pertSum eps (N + 1) = pertSum eps N + eps (N + 1) := by
  simp [pertSum_def, Finset.sum_range_succ]

lemma pertSum_shift (eps : ℕ → ℝ) (N : ℕ) :
    pertSum eps (N + 1) = eps 0 + pertSum (shift eps) N := by
  simpa only [pertSum_eq_partialSum_succ] using partialSum_shift eps (N + 1)

lemma pertSum_congr {eps₁ eps₂ : ℕ → ℝ} {N : ℕ} (h : ∀ i ≤ N, eps₁ i = eps₂ i) :
    pertSum eps₁ N = pertSum eps₂ N :=
  Finset.sum_congr rfl fun i hi ↦ h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma pertSum_nonneg {eps : ℕ → ℝ} {N : ℕ} (hε : ∀ i ≤ N, 0 ≤ eps i) : 0 ≤ pertSum eps N :=
  Finset.sum_nonneg fun i hi ↦ hε i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

lemma pertSum_nonneg_of_isNonnegAgility {eps : ℕ → ℝ} (hε : IsNonnegAgility eps) (N : ℕ) :
    0 ≤ pertSum eps N := pertSum_nonneg fun i _ ↦ hε i

lemma pertSum_mono {eps : ℕ → ℝ} (hε : IsNonnegAgility eps) : Monotone (pertSum eps) :=
  fun _ _ hmn ↦ partialSum_mono hε (Nat.add_le_add_right hmn 1)

private lemma sum_range_succ_max_shift (τ : ℕ → ℝ) (N : ℕ) :
    max (τ 0) 0 + ∑ i ∈ Finset.range N, max (shift τ i) 0 =
      ∑ i ∈ Finset.range (N + 1), max (τ i) 0 := by
  rw [Finset.sum_range_succ']; simp only [shift_apply, add_comm]

private lemma partialSum_max_shift (eps : ℕ → ℝ) (N : ℕ) :
    partialSum (fun i ↦ max (eps i) 0) (N + 1) =
      max (eps 0) 0 + partialSum (fun i ↦ max (shift eps i) 0) N := by rw [partialSum_shift]; rfl

private lemma pertSum_max_shift (eps : ℕ → ℝ) (N : ℕ) :
    pertSum (fun i ↦ max (eps i) 0) (N + 1) =
      max (eps 0) 0 + pertSum (fun i ↦ max (shift eps i) 0) N := by rw [pertSum_shift]; rfl

end PerturbationSums

/-! ### 2. Volatile Game Value Functions -/

section VolatileValues

/-- Cop-favorable finite-step volatile game value starting at `(r, c)` with step durations `τ`
and adversarial perturbations `eps`. Negative step bounds and perturbations are clamped to `0` so
closed move balls are nonempty. -/
noncomputable def volatileValC {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] :
    ℕ → X → (Fin k → X) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, r, c, _, eps => max (copDist r c - 2 * max (eps 0) 0) 0
  | N + 1, r, c, τ, eps =>
      let E := max (eps 0) 0
      let R := max (τ 0) 0
      sInf ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 R)) '' Metric.closedBall p.1 R)) ''
        (Metric.closedBall r E ×ˢ Metric.closedBall c E))

/-- Robber-favorable finite-step volatile game value starting at `(r, c)` with step durations
`τ` and adversarial perturbations `eps`. Negative step bounds and perturbations are clamped to `0`
so closed move balls are nonempty. -/
noncomputable def volatileValR {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] :
    ℕ → X → (Fin k → X) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, r, c, _, _ => copDist r c
  | N + 1, r, c, τ, eps =>
      let E := max (eps 0) 0
      let R := max (τ 0) 0
      sSup ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 R)) '' Metric.closedBall p.1 R)) ''
        (Metric.closedBall r E ×ˢ Metric.closedBall c E))

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k]

lemma volatileValC_def (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC N r c τ eps =
      match N with
      | 0 => max (copDist r c - 2 * max (eps 0) 0) 0
      | N' + 1 =>
          sInf ((fun p : X × (Fin k → X) ↦
            sSup ((fun r'' ↦
              sInf ((fun c'' ↦ volatileValC N' r'' c'' (shift τ) (shift eps)) ''
                Metric.closedBall p.2 (max (τ 0) 0))) ''
              Metric.closedBall p.1 (max (τ 0) 0))) ''
            (Metric.closedBall r (max (eps 0) 0) ×ˢ
              Metric.closedBall c (max (eps 0) 0))) := by
  cases N <;> rfl

@[simp, grind =]
lemma volatileValC_zero (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC 0 r c τ eps = max (copDist r c - 2 * max (eps 0) 0) 0 := by rfl

lemma volatileValC_zero_of_nonneg {eps : ℕ → ℝ} (hε : 0 ≤ eps 0) (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) : volatileValC 0 r c τ eps = max (copDist r c - 2 * eps 0) 0 := by
  rw [volatileValC_zero, max_eq_left hε]

lemma volatileValC_succ (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC (N + 1) r c τ eps =
      sInf ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 (max (τ 0) 0))) ''
          Metric.closedBall p.1 (max (τ 0) 0))) ''
        (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by rfl

lemma volatileValC_succ_of_nonneg {N : ℕ} {τ eps : ℕ → ℝ} (hτ : 0 ≤ τ 0) (hε : 0 ≤ eps 0)
    (r : X) (c : Fin k → X) :
    volatileValC (N + 1) r c τ eps =
      sInf ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 (τ 0))) ''
          Metric.closedBall p.1 (τ 0))) ''
        (Metric.closedBall r (eps 0) ×ˢ Metric.closedBall c (eps 0))) := by
  rw [volatileValC_succ, max_eq_left hτ, max_eq_left hε]

lemma volatileValC_succ_eq_sInf_bellmanVal (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC (N + 1) r c τ eps =
      sInf ((fun p : X × (Fin k → X) ↦
        bellmanVal 1 (fun u v ↦ volatileValC N u v (shift τ) (shift eps)) p.1 p.2 τ) ''
        (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by
  rw [volatileValC_succ]
  exact sInf_image_congr fun p _ ↦ (bellmanVal_succ 0 _ p.1 p.2 τ).symm

lemma volatileValR_def (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValR N r c τ eps =
      match N with
      | 0 => copDist r c
      | N' + 1 =>
          sSup ((fun p : X × (Fin k → X) ↦
            sSup ((fun r'' ↦
              sInf ((fun c'' ↦ volatileValR N' r'' c'' (shift τ) (shift eps)) ''
                Metric.closedBall p.2 (max (τ 0) 0))) ''
              Metric.closedBall p.1 (max (τ 0) 0))) ''
            (Metric.closedBall r (max (eps 0) 0) ×ˢ
              Metric.closedBall c (max (eps 0) 0))) := by
  cases N <;> rfl

@[simp, grind =]
lemma volatileValR_zero (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValR 0 r c τ eps = copDist r c := by rfl

lemma volatileValR_succ (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValR (N + 1) r c τ eps =
      sSup ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 (max (τ 0) 0))) ''
          Metric.closedBall p.1 (max (τ 0) 0))) ''
        (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by rfl

lemma volatileValR_succ_of_nonneg {N : ℕ} {τ eps : ℕ → ℝ} (hτ : 0 ≤ τ 0) (hε : 0 ≤ eps 0)
    (r : X) (c : Fin k → X) :
    volatileValR (N + 1) r c τ eps =
      sSup ((fun p : X × (Fin k → X) ↦
        sSup ((fun r'' ↦
          sInf ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
            Metric.closedBall p.2 (τ 0))) ''
          Metric.closedBall p.1 (τ 0))) ''
        (Metric.closedBall r (eps 0) ×ˢ Metric.closedBall c (eps 0))) := by
  rw [volatileValR_succ, max_eq_left hτ, max_eq_left hε]

lemma volatileValR_succ_eq_sSup_bellmanVal (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValR (N + 1) r c τ eps =
      sSup ((fun p : X × (Fin k → X) ↦
        bellmanVal 1 (fun u v ↦ volatileValR N u v (shift τ) (shift eps)) p.1 p.2 τ) ''
        (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by
  rw [volatileValR_succ]
  exact sSup_image_congr fun p _ ↦ (bellmanVal_succ 0 _ p.1 p.2 τ).symm

/-- `volatileValC N` depends only on `τ i` for `i < N` and `eps i` for `i ≤ N`. -/
theorem volatileValC_congr {N : ℕ} (r : X) (c : Fin k → X) {τ₁ τ₂ eps₁ eps₂ : ℕ → ℝ}
    (hτ : ∀ i < N, τ₁ i = τ₂ i) (hε : ∀ i ≤ N, eps₁ i = eps₂ i) :
    volatileValC N r c τ₁ eps₁ = volatileValC N r c τ₂ eps₂ := by
  induction N generalizing r c τ₁ τ₂ eps₁ eps₂ with
  | zero => simp [volatileValC_zero, hε 0 (le_refl 0)]
  | succ N ih =>
    rw [volatileValC_succ, volatileValC_succ, hτ 0 (Nat.succ_pos N), hε 0 (Nat.zero_le (N + 1))]
    exact sInf_image_congr fun p _ ↦ sSup_image_congr fun r'' _ ↦ sInf_image_congr fun c'' _ ↦
      ih r'' c'' (fun i hi ↦ hτ (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ hε (i + 1) (Nat.succ_le_succ hi))

/-- `volatileValR N` depends only on `τ i` and `eps i` for `i < N`. -/
theorem volatileValR_congr {N : ℕ} (r : X) (c : Fin k → X) {τ₁ τ₂ eps₁ eps₂ : ℕ → ℝ}
    (hτ : ∀ i < N, τ₁ i = τ₂ i) (hε : ∀ i < N, eps₁ i = eps₂ i) :
    volatileValR N r c τ₁ eps₁ = volatileValR N r c τ₂ eps₂ := by
  induction N generalizing r c τ₁ τ₂ eps₁ eps₂ with
  | zero => simp
  | succ N ih =>
    rw [volatileValR_succ, volatileValR_succ, hτ 0 (Nat.succ_pos N), hε 0 (Nat.succ_pos N)]
    exact sSup_image_congr fun p _ ↦ sSup_image_congr fun r'' _ ↦ sInf_image_congr fun c'' _ ↦
      ih r'' c'' (fun i hi ↦ hτ (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi ↦ hε (i + 1) (Nat.succ_lt_succ hi))

omit [NeZero k] in
private lemma nonempty_closedBall_prod (r : X) (c : Fin k → X) {E : ℝ} (hE : 0 ≤ E) :
    (Metric.closedBall r E ×ˢ Metric.closedBall c E).Nonempty :=
  ⟨(r, c), Metric.mem_closedBall_self hE, Metric.mem_closedBall_self hE⟩

private lemma copDist_sub_le_left {r r' : X} {c : Fin k → X} {R : ℝ} (h : dist r' r ≤ R) :
    copDist r' c - copDist r c ≤ R := by
  have h1 := (abs_sub_le_iff.mp (abs_copDist_sub_le r' r c c)).1
  rw [dist_self, add_zero] at h1; exact h1.trans h

private lemma copDist_sub_le_prod {r r' : X} {c c' : Fin k → X} {E : ℝ}
    (hr : dist r' r ≤ E) (hc : dist c' c ≤ E) : copDist r' c' - copDist r c ≤ 2 * E := by
  have h1 := (abs_sub_le_iff.mp (abs_copDist_sub_le r' r c' c)).1; linarith

private lemma finiteVal_le_copDist_add (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    finiteVal N r c τ ≤ copDist r c + ∑ i ∈ Finset.range N, max (τ i) 0 := by
  induction N generalizing r c τ with
  | zero => simp
  | succ N ih =>
    let R := max (τ 0) 0; have hR : 0 ≤ R := le_max_right _ _
    rw [finiteVal_succ]
    refine csSup_le (nonempty_image_closedBall r hR _) ?_
    rintro _ ⟨r', hr', rfl⟩
    have hbb : BddBelow ((fun c' ↦ finiteVal N r' c' (shift τ)) '' Metric.closedBall c R) :=
      ⟨0, by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg N r' c' (shift τ)⟩
    refine (csInf_le hbb ⟨c, Metric.mem_closedBall_self hR, rfl⟩).trans ?_
    have hcd := copDist_sub_le_left (c := c) (Metric.mem_closedBall.mp hr')
    have hsum := sum_range_succ_max_shift τ N
    linarith [ih r' c (shift τ)]

private lemma bellmanVal_one_finiteVal_eq (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    bellmanVal 1 (fun u v ↦ finiteVal N u v (shift τ)) r c τ = finiteVal (N + 1) r c τ := by
  rw [finiteVal_def, show N + 1 = 1 + N by omega, bellmanVal_add]; simp [finiteVal_def]

private lemma finiteVal_middle_bddAbove (N : ℕ) (r : X) (c : Fin k → X) (τ : ℕ → ℝ) :
    BddAbove ((fun r'' ↦ sInf ((fun c'' ↦ finiteVal N r'' c'' (shift τ)) ''
      Metric.closedBall c (max (τ 0) 0))) '' Metric.closedBall r (max (τ 0) 0)) := by
  let R := max (τ 0) 0; have hR : 0 ≤ R := le_max_right _ _
  refine ⟨copDist r c + ∑ i ∈ Finset.range (N + 1), max (τ i) 0, ?_⟩
  rintro _ ⟨r'', hr'', rfl⟩
  have hbb : BddBelow ((fun c'' ↦ finiteVal N r'' c'' (shift τ)) '' Metric.closedBall c R) :=
    ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact finiteVal_nonneg N r'' c'' (shift τ)⟩
  refine (csInf_le hbb ⟨c, Metric.mem_closedBall_self hR, rfl⟩).trans ?_
  have h2 := finiteVal_le_copDist_add N r'' c (shift τ)
  have hcd := copDist_sub_le_left (c := c) (Metric.mem_closedBall.mp hr'')
  have hsum := sum_range_succ_max_shift τ N
  linarith

private lemma volatileValC_step_le_of_ih {N : ℕ} {r' : X} {c' : Fin k → X} {τ eps : ℕ → ℝ}
    (hnn : ∀ (u : X) (v : Fin k → X), 0 ≤ volatileValC N u v (shift τ) (shift eps))
    (hub : ∀ (u : X) (v : Fin k → X),
      volatileValC N u v (shift τ) (shift eps) ≤ finiteVal N u v (shift τ))
    {r'' : X} (hr'' : dist r'' r' ≤ max (τ 0) 0) :
    sInf ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) ≤
      copDist r' c' + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 := by
  have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
  have hbb : BddBelow ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) :=
    ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact hnn r'' c''⟩
  refine (csInf_le hbb ⟨c', Metric.mem_closedBall_self hR, rfl⟩).trans ?_
  have h1 := hub r'' c'
  have h2 := finiteVal_le_copDist_add N r'' c' (shift τ)
  have hcd := copDist_sub_le_left (c := c') hr''
  have hsum := sum_range_succ_max_shift τ N
  linarith

private lemma volatileValC_bounds_aux (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    0 ≤ volatileValC N r c τ eps ∧ volatileValC N r c τ eps ≤ finiteVal N r c τ := by
  induction N generalizing r c τ eps with
  | zero =>
    rw [volatileValC_zero, finiteVal_zero]
    exact ⟨le_max_right _ _, max_le_iff.2 ⟨by linarith [le_max_right (eps 0) 0],
      copDist_nonneg r c⟩⟩
  | succ N ih =>
    let E := max (eps 0) 0; let R := max (τ 0) 0
    have hE : 0 ≤ E := le_max_right _ _; have hR : 0 ≤ R := le_max_right _ _
    have hnn := fun u v ↦ (ih u v (shift τ) (shift eps)).1
    have hub := fun u v ↦ (ih u v (shift τ) (shift eps)).2
    have hmid : ∀ p : X × (Fin k → X), 0 ≤ sSup ((fun r'' ↦ sInf ((fun c'' ↦
        volatileValC N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 R)) ''
        Metric.closedBall p.1 R) := fun p ↦
      (le_csInf (nonempty_image_closedBall p.2 hR _)
        (by rintro _ ⟨c'', _, rfl⟩; exact hnn p.1 c'')).trans
        (le_csSup ⟨copDist p.1 p.2 + ∑ i ∈ Finset.range (N + 1), max (τ i) 0, by
          rintro _ ⟨r'', hr'', rfl⟩
          exact volatileValC_step_le_of_ih hnn hub (Metric.mem_closedBall.mp hr'')⟩
          ⟨p.1, Metric.mem_closedBall_self hR, rfl⟩)
    rw [volatileValC_succ]
    have houter_bb : BddBelow ((fun p : X × (Fin k → X) ↦ sSup ((fun r'' ↦ sInf ((fun c'' ↦
        volatileValC N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 R)) ''
        Metric.closedBall p.1 R)) '' (Metric.closedBall r E ×ˢ Metric.closedBall c E)) :=
      ⟨0, by rintro _ ⟨p, _, rfl⟩; exact hmid p⟩
    refine ⟨le_csInf (Set.Nonempty.image _ (nonempty_closedBall_prod r c hE))
        (by rintro _ ⟨p, _, rfl⟩; exact hmid p), ?_⟩
    refine (csInf_le houter_bb ⟨(r, c),
      ⟨Metric.mem_closedBall_self hE, Metric.mem_closedBall_self hE⟩, rfl⟩).trans ?_
    rw [finiteVal_succ]
    refine csSup_le (nonempty_image_closedBall r hR _) ?_
    rintro _ ⟨r'', hr'', rfl⟩
    refine le_trans ?_ (le_csSup (finiteVal_middle_bddAbove N r c τ) ⟨r'', hr'', rfl⟩)
    refine le_csInf (nonempty_image_closedBall c hR _) ?_
    rintro _ ⟨c'', hc'', rfl⟩
    have hbb_c : BddBelow ((fun c' ↦ volatileValC N r'' c' (shift τ) (shift eps)) ''
        Metric.closedBall c R) := ⟨0, by rintro _ ⟨c', _, rfl⟩; exact hnn r'' c'⟩
    exact (csInf_le hbb_c ⟨c'', hc'', rfl⟩).trans (hub r'' c'')

/-- `volatileValC` is always nonnegative. -/
theorem volatileValC_nonneg (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    0 ≤ volatileValC N r c τ eps :=
  (volatileValC_bounds_aux N r c τ eps).1

/-- `volatileValC` never exceeds the unperturbed finite-game value `finiteVal`. -/
theorem volatileValC_le_finiteVal (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC N r c τ eps ≤ finiteVal N r c τ :=
  (volatileValC_bounds_aux N r c τ eps).2

/-- In a compact space, `volatileValC` is bounded above by the diameter of the space. -/
theorem volatileValC_le_diam [CompactSpace X] (N : ℕ) (r : X) (c : Fin k → X)
    (τ eps : ℕ → ℝ) : volatileValC N r c τ eps ≤ Metric.diam (Set.univ : Set X) :=
  (volatileValC_le_finiteVal N r c τ eps).trans (finiteVal_le_diam N r c τ)

lemma volatileValC_inner_bddBelow (N : ℕ) (r'' : X) (c' : Fin k → X) (τ eps : ℕ → ℝ) :
    BddBelow ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) :=
  ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact volatileValC_nonneg N r'' c'' (shift τ) (shift eps)⟩

lemma volatileValC_middle_bddAbove (N : ℕ) (r' : X) (c' : Fin k → X) (τ eps : ℕ → ℝ) :
    BddAbove ((fun r'' ↦ sInf ((fun c'' ↦ volatileValC N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0))) '' Metric.closedBall r' (max (τ 0) 0)) :=
  ⟨copDist r' c' + ∑ i ∈ Finset.range (N + 1), max (τ i) 0, by
    rintro _ ⟨r'', hr'', rfl⟩
    exact volatileValC_step_le_of_ih
      (fun u v ↦ volatileValC_nonneg N u v (shift τ) (shift eps))
      (fun u v ↦ volatileValC_le_finiteVal N u v (shift τ) (shift eps))
      (Metric.mem_closedBall.mp hr'')⟩

lemma volatileValC_outer_bddBelow (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    BddBelow ((fun p : X × (Fin k → X) ↦ sSup ((fun r'' ↦ sInf ((fun c'' ↦
      volatileValC N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 (max (τ 0) 0))) ''
      Metric.closedBall p.1 (max (τ 0) 0))) ''
      (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, _, rfl⟩
  have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
  exact (le_csInf (nonempty_image_closedBall p.2 hR _) (by
    rintro _ ⟨c'', _, rfl⟩; exact volatileValC_nonneg N p.1 c'' (shift τ) (shift eps))).trans
    (le_csSup (volatileValC_middle_bddAbove N p.1 p.2 τ eps)
      ⟨p.1, Metric.mem_closedBall_self hR, rfl⟩)

private lemma volatileValR_step_le_of_ih {N : ℕ} {r' : X} {c' : Fin k → X} {τ eps : ℕ → ℝ}
    (hnn : ∀ (u : X) (v : Fin k → X), 0 ≤ volatileValR N u v (shift τ) (shift eps))
    (hub : ∀ (u : X) (v : Fin k → X), volatileValR N u v (shift τ) (shift eps) ≤
      copDist u v + ∑ i ∈ Finset.range N, max (shift τ i) 0 +
        2 * partialSum (fun i ↦ max (shift eps i) 0) N)
    {r'' : X} (hr'' : dist r'' r' ≤ max (τ 0) 0) :
    sInf ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) ≤
      copDist r' c' + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 +
        2 * partialSum (fun i ↦ max (shift eps i) 0) N := by
  have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
  have hbb : BddBelow ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) :=
    ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact hnn r'' c''⟩
  refine (csInf_le hbb ⟨c', Metric.mem_closedBall_self hR, rfl⟩).trans ?_
  have h2 := hub r'' c'; have hcd := copDist_sub_le_left (c := c') hr''
  have hsum_τ := sum_range_succ_max_shift τ N; linarith

private lemma volatileValR_bounds_aux (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    finiteVal N r c τ ≤ volatileValR N r c τ eps ∧
      volatileValR N r c τ eps ≤
        copDist r c + ∑ i ∈ Finset.range N, max (τ i) 0 +
          2 * partialSum (fun i ↦ max (eps i) 0) N := by
  induction N generalizing r c τ eps with
  | zero => simp [volatileValR_zero, finiteVal_zero]
  | succ N ih =>
    let E := max (eps 0) 0; let R := max (τ 0) 0
    have hE : 0 ≤ E := le_max_right _ _; have hR : 0 ≤ R := le_max_right _ _
    have hnn : ∀ (u : X) (v : Fin k → X), 0 ≤ volatileValR N u v (shift τ) (shift eps) :=
      fun u v ↦ (finiteVal_nonneg N u v (shift τ)).trans (ih u v (shift τ) (shift eps)).1
    have hub := fun u v ↦ (ih u v (shift τ) (shift eps)).2
    let U := copDist r c + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 +
      2 * partialSum (fun i ↦ max (eps i) 0) (N + 1)
    have hcell_le : ∀ p ∈ Metric.closedBall r E ×ˢ Metric.closedBall c E,
        ∀ r'' ∈ Metric.closedBall p.1 R, sInf ((fun c'' ↦
          volatileValR N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 R) ≤ U := by
      intro p hp r'' hr''
      have h1 := volatileValR_step_le_of_ih hnn hub (c' := p.2) (Metric.mem_closedBall.mp hr'')
      have hcd2 := copDist_sub_le_prod (Metric.mem_closedBall.mp hp.1)
        (Metric.mem_closedBall.mp hp.2)
      have hsum_ε := partialSum_max_shift eps N; dsimp only [U]; linarith
    have houter_ba : BddAbove ((fun p : X × (Fin k → X) ↦ sSup ((fun r'' ↦ sInf ((fun c'' ↦
        volatileValR N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 R)) ''
        Metric.closedBall p.1 R)) '' (Metric.closedBall r E ×ˢ Metric.closedBall c E)) :=
      ⟨U, fun _ ⟨p, hp, hEq⟩ ↦ hEq ▸ csSup_le (nonempty_image_closedBall p.1 hR _)
        (fun _ ⟨r'', hr'', hEq'⟩ ↦ hEq' ▸ hcell_le p hp r'' hr'')⟩
    rw [volatileValR_succ]
    refine ⟨?_, csSup_le (Set.Nonempty.image _ (nonempty_closedBall_prod r c hE)) fun _ ⟨p, hp,
      hEq⟩ ↦ hEq ▸ csSup_le (nonempty_image_closedBall p.1 hR _) fun _ ⟨r'', hr'', hEq'⟩ ↦
        hEq' ▸ hcell_le p hp r'' hr''⟩
    have hrc : (r, c) ∈ Metric.closedBall r E ×ˢ Metric.closedBall c E :=
      ⟨Metric.mem_closedBall_self hE, Metric.mem_closedBall_self hE⟩
    refine le_trans ?_ (le_csSup houter_ba ⟨(r, c), hrc, rfl⟩)
    rw [finiteVal_succ]
    refine csSup_le (nonempty_image_closedBall r hR _) ?_
    rintro _ ⟨r'', hr'', rfl⟩
    refine le_trans ?_ (le_csSup ⟨U, fun _ ⟨u, hu, hEq⟩ ↦
      hEq ▸ hcell_le (r, c) hrc u hu⟩ ⟨r'', hr'', rfl⟩)
    refine le_csInf (nonempty_image_closedBall c hR _) ?_
    rintro _ ⟨c'', hc'', rfl⟩
    have hbb_fin : BddBelow ((fun c' ↦ finiteVal N r'' c' (shift τ)) ''
        Metric.closedBall c R) :=
      ⟨0, by rintro _ ⟨c', _, rfl⟩; exact finiteVal_nonneg N r'' c' (shift τ)⟩
    exact (csInf_le hbb_fin ⟨c'', hc'', rfl⟩).trans (ih r'' c'' (shift τ) (shift eps)).1

/-- The unperturbed finite-game value `finiteVal` never exceeds `volatileValR`. -/
theorem finiteVal_le_volatileValR (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    finiteVal N r c τ ≤ volatileValR N r c τ eps :=
  (volatileValR_bounds_aux N r c τ eps).1

/-- `volatileValR` is always nonnegative. -/
theorem volatileValR_nonneg (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    0 ≤ volatileValR N r c τ eps :=
  (finiteVal_nonneg N r c τ).trans (finiteVal_le_volatileValR N r c τ eps)

/-- General upper bound for `volatileValR` in any pseudometric space. -/
theorem volatileValR_le_copDist_add (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValR N r c τ eps ≤
      copDist r c + ∑ i ∈ Finset.range N, max (τ i) 0 +
        2 * partialSum (fun i ↦ max (eps i) 0) N :=
  (volatileValR_bounds_aux N r c τ eps).2

lemma volatileValR_inner_bddBelow (N : ℕ) (r'' : X) (c' : Fin k → X) (τ eps : ℕ → ℝ) :
    BddBelow ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0)) :=
  ⟨0, by rintro _ ⟨c'', _, rfl⟩; exact volatileValR_nonneg N r'' c'' (shift τ) (shift eps)⟩

lemma volatileValR_middle_bddAbove (N : ℕ) (r' : X) (c' : Fin k → X) (τ eps : ℕ → ℝ) :
    BddAbove ((fun r'' ↦ sInf ((fun c'' ↦ volatileValR N r'' c'' (shift τ) (shift eps)) ''
      Metric.closedBall c' (max (τ 0) 0))) '' Metric.closedBall r' (max (τ 0) 0)) :=
  ⟨copDist r' c' + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 +
      2 * partialSum (fun i ↦ max (shift eps i) 0) N, by
    rintro _ ⟨r'', hr'', rfl⟩
    exact volatileValR_step_le_of_ih
      (fun u v ↦ volatileValR_nonneg N u v (shift τ) (shift eps))
      (fun u v ↦ volatileValR_le_copDist_add N u v (shift τ) (shift eps))
      (Metric.mem_closedBall.mp hr'')⟩

lemma volatileValR_outer_bddAbove (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    BddAbove ((fun p : X × (Fin k → X) ↦ sSup ((fun r'' ↦ sInf ((fun c'' ↦
      volatileValR N r'' c'' (shift τ) (shift eps)) '' Metric.closedBall p.2 (max (τ 0) 0))) ''
      Metric.closedBall p.1 (max (τ 0) 0))) ''
      (Metric.closedBall r (max (eps 0) 0) ×ˢ Metric.closedBall c (max (eps 0) 0))) := by
  have hR : 0 ≤ max (τ 0) 0 := le_max_right _ _
  refine ⟨copDist r c + ∑ i ∈ Finset.range (N + 1), max (τ i) 0 +
      2 * partialSum (fun i ↦ max (eps i) 0) (N + 1), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  refine csSup_le (nonempty_image_closedBall p.1 hR _) ?_
  rintro _ ⟨r'', hr'', rfl⟩
  have h1 := volatileValR_step_le_of_ih (c' := p.2)
    (fun u v ↦ volatileValR_nonneg N u v (shift τ) (shift eps))
    (fun u v ↦ volatileValR_le_copDist_add N u v (shift τ) (shift eps))
    (Metric.mem_closedBall.mp hr'')
  have hcd2 := copDist_sub_le_prod (Metric.mem_closedBall.mp hp.1) (Metric.mem_closedBall.mp hp.2)
  have hsum_ε := partialSum_max_shift eps N
  linarith

/-- The cop-favorable volatile value never exceeds the robber-favorable volatile value. -/
theorem volatileValC_le_volatileValR (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC N r c τ eps ≤ volatileValR N r c τ eps :=
  (volatileValC_le_finiteVal N r c τ eps).trans (finiteVal_le_volatileValR N r c τ eps)

end PseudoMetric

/-! ### 3. Geodesic Lipschitz Bounds and Perturbation Comparison -/

section GeodesicVolatile

variable {X : Type*} [PseudoMetricSpace X] [TauCeti.IsGeodesicSpace X] {k : ℕ} [NeZero k]

/-- On a geodesic space, `volatileValC` never exceeds the initial cop-to-robber distance. -/
theorem volatileValC_le_copDist (N : ℕ) (r : X) (c : Fin k → X) (τ eps : ℕ → ℝ) :
    volatileValC N r c τ eps ≤ copDist r c :=
  (volatileValC_le_finiteVal N r c τ eps).trans (finiteVal_le_copDist N r c τ)

private lemma abs_max_sub_le (a b C : ℝ) : |max (a - C) 0 - max (b - C) 0| ≤ |a - b| := by
  have hside : ∀ u v : ℝ, max (u - C) 0 - max (v - C) 0 ≤ |u - v| := by
    intro u v
    by_cases hu : u - C ≤ 0
    · rw [max_eq_right hu]; linarith [le_max_right (v - C) 0, abs_nonneg (u - v)]
    · rw [max_eq_left (le_of_not_ge hu)]
      linarith [le_max_left (v - C) 0, le_abs_self (u - v)]
  exact abs_sub_le_iff.2 ⟨hside a b, by rw [abs_sub_comm]; exact hside b a⟩

omit [NeZero k] in
private lemma exists_ball_prod_shift {x₁ x₂ : X} {y₁ y₂ : Fin k → X} {E : ℝ} (hE : 0 ≤ E)
    {p₁ : X × (Fin k → X)} (hp₁ : p₁ ∈ Metric.closedBall x₁ E ×ˢ Metric.closedBall y₁ E) :
    ∃ p₂ ∈ Metric.closedBall x₂ E ×ˢ Metric.closedBall y₂ E,
      dist p₁ p₂ ≤ dist (x₁, y₁) (x₂, y₂) := by
  have hδ1 : dist x₁ x₂ ≤ dist (x₁, y₁) (x₂, y₂) := le_max_left _ _
  have hδ2 : dist y₁ y₂ ≤ dist (x₁, y₁) (x₂, y₂) := le_max_right _ _
  obtain ⟨r₂, hr₂, hr₁₂⟩ := exists_ball_shift hδ1
    (by rw [dist_comm]; exact Metric.mem_closedBall.mp hp₁.1) hE
  obtain ⟨c₂, hc₂, hc₁₂⟩ := exists_ball_shift_pi hδ2
    (by rw [dist_comm]; exact Metric.mem_closedBall.mp hp₁.2) hE
  exact ⟨(r₂, c₂), ⟨by rw [Metric.mem_closedBall, dist_comm]; exact hr₂,
    by rw [Metric.mem_closedBall, dist_comm]; exact hc₂⟩,
    by rw [Prod.dist_eq]; exact max_le hr₁₂ hc₁₂⟩

/-- Position `2`-Lipschitz estimate for `volatileValC`. -/
theorem abs_volatileValC_sub_le_two_mul_dist (N : ℕ) (r₁ r₂ : X) (c₁ c₂ : Fin k → X)
    (τ eps : ℕ → ℝ) :
    |volatileValC N r₁ c₁ τ eps - volatileValC N r₂ c₂ τ eps| ≤
      2 * dist (r₁, c₁) (r₂, c₂) := by
  induction N generalizing r₁ r₂ c₁ c₂ τ eps with
  | zero =>
    rw [volatileValC_zero, volatileValC_zero]
    exact (abs_max_sub_le _ _ _).trans (abs_copDist_sub_le_two_mul r₁ r₂ c₁ c₂)
  | succ N ih =>
    let E := max (eps 0) 0; have hE : 0 ≤ E := le_max_right _ _
    let g : X → (Fin k → X) → ℝ :=
      fun u v ↦ bellmanVal 1 (fun x y ↦ volatileValC N x y (shift τ) (shift eps)) u v τ
    have hg : ∀ u₁ u₂ v₁ v₂, |g u₁ v₁ - g u₂ v₂| ≤ 2 * dist (u₁, v₁) (u₂, v₂) :=
      fun u₁ u₂ v₁ v₂ ↦ abs_bellmanVal_sub_le_of_lipschitz zero_le_two
        (fun a₁ a₂ b₁ b₂ ↦ ih a₁ a₂ b₁ b₂ (shift τ) (shift eps)) 1 u₁ u₂ v₁ v₂ τ
    have hside : ∀ (x₁ x₂ : X) (y₁ y₂ : Fin k → X),
        volatileValC (N + 1) x₁ y₁ τ eps - volatileValC (N + 1) x₂ y₂ τ eps ≤
          2 * dist (x₁, y₁) (x₂, y₂) := by
      intro x₁ x₂ y₁ y₂
      rw [volatileValC_succ_eq_sInf_bellmanVal, volatileValC_succ_eq_sInf_bellmanVal, sub_le_comm]
      refine le_csInf (Set.Nonempty.image _ (nonempty_closedBall_prod x₂ y₂ hE)) ?_
      rintro _ ⟨p₂, hp₂, rfl⟩
      obtain ⟨p₁, hp₁, hd⟩ := exists_ball_prod_shift (x₁ := x₂) (x₂ := x₁) (y₁ := y₂) (y₂ := y₁)
        hE hp₂
      have hbb : BddBelow ((fun p : X × (Fin k → X) ↦ g p.1 p.2) ''
          (Metric.closedBall x₁ E ×ˢ Metric.closedBall y₁ E)) := by
        simpa only [g, bellmanVal_succ, bellmanVal_zero] using
          volatileValC_outer_bddBelow N x₁ y₁ τ eps
      have hle_inf := csInf_le hbb ⟨p₁, hp₁, rfl⟩
      rw [dist_comm p₂ p₁, dist_comm (x₂, y₂) (x₁, y₁)] at hd
      have hdiff := (abs_sub_le_iff.mp ((hg p₁.1 p₂.1 p₁.2 p₂.2).trans
        (mul_le_mul_of_nonneg_left hd zero_le_two))).1
      dsimp only [g] at hle_inf hdiff; linarith
    exact abs_sub_le_iff.2 ⟨hside r₁ r₂ c₁ c₂, by
      simpa only [dist_comm (r₂, c₂) (r₁, c₁)] using hside r₂ r₁ c₂ c₁⟩

/-- Bounded-perturbation version of `abs_volatileValC_sub_le_two_mul_dist`. -/
theorem abs_volatileValC_sub_le_two_mul_dist_of_le (N : ℕ) {r₁ r₂ : X} {c₁ c₂ : Fin k → X}
    {δ : ℝ} (hδ : dist (r₁, c₁) (r₂, c₂) ≤ δ) (τ eps : ℕ → ℝ) :
    |volatileValC N r₁ c₁ τ eps - volatileValC N r₂ c₂ τ eps| ≤ 2 * δ :=
  (abs_volatileValC_sub_le_two_mul_dist N r₁ r₂ c₁ c₂ τ eps).trans
    (mul_le_mul_of_nonneg_left hδ zero_le_two)

/-- Joint continuity of `volatileValC N · · τ eps` on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_volatileValC (N : ℕ) (τ eps : ℕ → ℝ) :
    Continuous (fun p : X × (Fin k → X) ↦ volatileValC N p.1 p.2 τ eps) :=
  continuous_of_two_mul_dist (fun u v ↦ volatileValC N u v τ eps)
    (fun r₁ r₂ c₁ c₂ ↦ abs_volatileValC_sub_le_two_mul_dist N r₁ r₂ c₁ c₂ τ eps)

/-- Position `2`-Lipschitz estimate for `volatileValR`. -/
theorem abs_volatileValR_sub_le_two_mul_dist (N : ℕ) (r₁ r₂ : X) (c₁ c₂ : Fin k → X)
    (τ eps : ℕ → ℝ) :
    |volatileValR N r₁ c₁ τ eps - volatileValR N r₂ c₂ τ eps| ≤
      2 * dist (r₁, c₁) (r₂, c₂) := by
  induction N generalizing r₁ r₂ c₁ c₂ τ eps with
  | zero =>
    rw [volatileValR_zero, volatileValR_zero]
    exact abs_copDist_sub_le_two_mul r₁ r₂ c₁ c₂
  | succ N ih =>
    let E := max (eps 0) 0; have hE : 0 ≤ E := le_max_right _ _
    let g : X → (Fin k → X) → ℝ :=
      fun u v ↦ bellmanVal 1 (fun x y ↦ volatileValR N x y (shift τ) (shift eps)) u v τ
    have hg : ∀ u₁ u₂ v₁ v₂, |g u₁ v₁ - g u₂ v₂| ≤ 2 * dist (u₁, v₁) (u₂, v₂) :=
      fun u₁ u₂ v₁ v₂ ↦ abs_bellmanVal_sub_le_of_lipschitz zero_le_two
        (fun a₁ a₂ b₁ b₂ ↦ ih a₁ a₂ b₁ b₂ (shift τ) (shift eps)) 1 u₁ u₂ v₁ v₂ τ
    have hside : ∀ (x₁ x₂ : X) (y₁ y₂ : Fin k → X),
        volatileValR (N + 1) x₁ y₁ τ eps - volatileValR (N + 1) x₂ y₂ τ eps ≤
          2 * dist (x₁, y₁) (x₂, y₂) := by
      intro x₁ x₂ y₁ y₂
      rw [volatileValR_succ_eq_sSup_bellmanVal, volatileValR_succ_eq_sSup_bellmanVal,
        sub_le_iff_le_add]
      refine csSup_le (Set.Nonempty.image _ (nonempty_closedBall_prod x₁ y₁ hE)) ?_
      rintro _ ⟨p₁, hp₁, rfl⟩
      obtain ⟨p₂, hp₂, hd⟩ := exists_ball_prod_shift (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂)
        hE hp₁
      have hba : BddAbove ((fun p : X × (Fin k → X) ↦ g p.1 p.2) ''
          (Metric.closedBall x₂ E ×ˢ Metric.closedBall y₂ E)) := by
        simpa only [g, bellmanVal_succ, bellmanVal_zero] using
          volatileValR_outer_bddAbove N x₂ y₂ τ eps
      have hle_sup := le_csSup hba ⟨p₂, hp₂, rfl⟩
      have hdiff := (abs_sub_le_iff.mp ((hg p₁.1 p₂.1 p₁.2 p₂.2).trans
        (mul_le_mul_of_nonneg_left hd zero_le_two))).1
      dsimp only [g] at hle_sup hdiff; linarith
    exact abs_sub_le_iff.2 ⟨hside r₁ r₂ c₁ c₂, by
      simpa only [dist_comm (r₂, c₂) (r₁, c₁)] using hside r₂ r₁ c₂ c₁⟩

/-- Bounded-perturbation version of `abs_volatileValR_sub_le_two_mul_dist`. -/
theorem abs_volatileValR_sub_le_two_mul_dist_of_le (N : ℕ) {r₁ r₂ : X} {c₁ c₂ : Fin k → X}
    {δ : ℝ} (hδ : dist (r₁, c₁) (r₂, c₂) ≤ δ) (τ eps : ℕ → ℝ) :
    |volatileValR N r₁ c₁ τ eps - volatileValR N r₂ c₂ τ eps| ≤ 2 * δ :=
  (abs_volatileValR_sub_le_two_mul_dist N r₁ r₂ c₁ c₂ τ eps).trans
    (mul_le_mul_of_nonneg_left hδ zero_le_two)

/-- Joint continuity of `volatileValR N · · τ eps` on `X × (Fin k → X)`. -/
@[continuity, fun_prop]
theorem continuous_volatileValR (N : ℕ) (τ eps : ℕ → ℝ) :
    Continuous (fun p : X × (Fin k → X) ↦ volatileValR N p.1 p.2 τ eps) :=
  continuous_of_two_mul_dist (fun u v ↦ volatileValR N u v τ eps)
    (fun r₁ r₂ c₁ c₂ ↦ abs_volatileValR_sub_le_two_mul_dist N r₁ r₂ c₁ c₂ τ eps)

/-- Lower bound for `volatileValC` in terms of `finiteVal` for arbitrary real perturbations (with
negative entries clamped to `0`). -/
theorem finiteVal_sub_two_mul_pertSum_max_le_volatileValC (N : ℕ) (r : X) (c : Fin k → X)
    (τ eps : ℕ → ℝ) :
    finiteVal N r c τ - 2 * pertSum (fun i ↦ max (eps i) 0) N ≤ volatileValC N r c τ eps := by
  induction N generalizing r c τ eps with
  | zero => rw [finiteVal_zero, pertSum_zero, volatileValC_zero]; exact le_max_left _ _
  | succ N ih =>
    let E := max (eps 0) 0; have hE : 0 ≤ E := le_max_right _ _
    rw [volatileValC_succ_eq_sInf_bellmanVal]
    refine le_csInf (Set.Nonempty.image _ (nonempty_closedBall_prod r c hE)) ?_
    rintro _ ⟨p, hp, rfl⟩
    let S := 2 * pertSum (fun i ↦ max (shift eps i) 0) N
    have hmono := bellmanVal_mono zero_le_two zero_le_two
      (f := fun u v ↦ finiteVal N u v (shift τ) + -S)
      (g := fun u v ↦ volatileValC N u v (shift τ) (shift eps))
      (fun u₁ u₂ v₁ v₂ ↦ by simpa only [add_sub_add_right_eq_sub] using
        abs_finiteVal_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ))
      (fun u₁ u₂ v₁ v₂ ↦
        abs_volatileValC_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ) (shift eps))
      (fun u v ↦ by have h := ih u v (shift τ) (shift eps); dsimp only [S]; linarith) 1 p.1 p.2 τ
    have hconst := bellmanVal_add_const zero_le_two
      (fun u₁ u₂ v₁ v₂ ↦ abs_finiteVal_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ))
      (-S) 1 p.1 p.2 τ
    have hfin_eq := bellmanVal_one_finiteVal_eq N p.1 p.2 τ
    have hdp : dist (r, c) p ≤ E := by
      rw [Prod.dist_eq, dist_comm r p.1, dist_comm c p.2]
      exact max_le (Metric.mem_closedBall.mp hp.1) (Metric.mem_closedBall.mp hp.2)
    have hdist := (abs_sub_le_iff.mp
      (abs_finiteVal_sub_le_two_mul_dist_of_le (N + 1) hdp τ)).1
    have hsum := pertSum_max_shift eps N
    dsimp only [E, S] at hconst hdist ⊢; linarith

/-- Lower bound on `volatileValC` for nonnegative perturbations on `[0, N]`:
`finiteVal N r c τ - 2 * pertSum eps N ≤ volatileValC N r c τ eps`. -/
theorem finiteVal_sub_two_mul_pertSum_le_volatileValC {N : ℕ} (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) {eps : ℕ → ℝ} (hε : ∀ i ≤ N, 0 ≤ eps i) :
    finiteVal N r c τ - 2 * pertSum eps N ≤ volatileValC N r c τ eps := by
  have hcongr : pertSum (fun i ↦ max (eps i) 0) N = pertSum eps N :=
    pertSum_congr fun i hi ↦ max_eq_left (hε i hi)
  rw [← hcongr]
  exact finiteVal_sub_two_mul_pertSum_max_le_volatileValC N r c τ eps

/-- Lower bound on `volatileValC` for globally nonnegative perturbation sequences. -/
theorem finiteVal_sub_two_mul_pertSum_le_volatileValC_of_isNonnegAgility (N : ℕ) (r : X)
    (c : Fin k → X) (τ : ℕ → ℝ) {eps : ℕ → ℝ} (hε : IsNonnegAgility eps) :
    finiteVal N r c τ - 2 * pertSum eps N ≤ volatileValC N r c τ eps :=
  finiteVal_sub_two_mul_pertSum_le_volatileValC r c τ fun i _ ↦ hε i

/-- Upper bound for `volatileValR` in terms of `finiteVal` for arbitrary real perturbations (with
negative entries clamped to `0`). -/
theorem volatileValR_le_finiteVal_add_two_mul_partialSum_max (N : ℕ) (r : X) (c : Fin k → X)
    (τ eps : ℕ → ℝ) :
    volatileValR N r c τ eps ≤
      finiteVal N r c τ + 2 * partialSum (fun i ↦ max (eps i) 0) N := by
  induction N generalizing r c τ eps with
  | zero => simp [volatileValR_zero, finiteVal_zero]
  | succ N ih =>
    let E := max (eps 0) 0; have hE : 0 ≤ E := le_max_right _ _
    rw [volatileValR_succ_eq_sSup_bellmanVal]
    refine csSup_le (Set.Nonempty.image _ (nonempty_closedBall_prod r c hE)) ?_
    rintro _ ⟨p, hp, rfl⟩
    let S := 2 * partialSum (fun i ↦ max (shift eps i) 0) N
    have hmono := bellmanVal_mono zero_le_two zero_le_two
      (fun u₁ u₂ v₁ v₂ ↦
        abs_volatileValR_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ) (shift eps))
      (fun u₁ u₂ v₁ v₂ ↦ by simpa only [add_sub_add_right_eq_sub] using
        abs_finiteVal_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ))
      (fun u v ↦ ih u v (shift τ) (shift eps)) 1 p.1 p.2 τ
    have hconst := bellmanVal_add_const zero_le_two
      (fun u₁ u₂ v₁ v₂ ↦ abs_finiteVal_sub_le_two_mul_dist N u₁ u₂ v₁ v₂ (shift τ))
      S 1 p.1 p.2 τ
    have hfin_eq := bellmanVal_one_finiteVal_eq N p.1 p.2 τ
    have hdp : dist p (r, c) ≤ E := by
      rw [Prod.dist_eq]
      exact max_le (Metric.mem_closedBall.mp hp.1) (Metric.mem_closedBall.mp hp.2)
    have hdist := (abs_sub_le_iff.mp
      (abs_finiteVal_sub_le_two_mul_dist_of_le (N + 1) hdp τ)).1
    have hsum := partialSum_max_shift eps N
    dsimp only [E, S] at hconst hdist ⊢; linarith

/-- Upper bound on `volatileValR` for nonnegative perturbations on `[0, N)`:
`volatileValR N r c τ eps ≤ finiteVal N r c τ + 2 * partialSum eps N`. -/
theorem volatileValR_le_finiteVal_add_two_mul_partialSum {N : ℕ} (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) {eps : ℕ → ℝ} (hε : ∀ i < N, 0 ≤ eps i) :
    volatileValR N r c τ eps ≤ finiteVal N r c τ + 2 * partialSum eps N := by
  have hcongr : partialSum (fun i ↦ max (eps i) 0) N = partialSum eps N := by
    simp only [partialSum_def]
    exact Finset.sum_congr rfl fun i hi ↦ max_eq_left (hε i (Finset.mem_range.mp hi))
  rw [← hcongr]
  exact volatileValR_le_finiteVal_add_two_mul_partialSum_max N r c τ eps

/-- Upper bound on `volatileValR` for globally nonnegative perturbation sequences. -/
theorem volatileValR_le_finiteVal_add_two_mul_partialSum_of_isNonnegAgility (N : ℕ) (r : X)
    (c : Fin k → X) (τ : ℕ → ℝ) {eps : ℕ → ℝ} (hε : IsNonnegAgility eps) :
    volatileValR N r c τ eps ≤ finiteVal N r c τ + 2 * partialSum eps N :=
  volatileValR_le_finiteVal_add_two_mul_partialSum r c τ fun i _ ↦ hε i

/-- `(N + 1)`-step form of the upper bound on `volatileValR` using `pertSum eps N`. -/
theorem volatileValR_succ_le_finiteVal_add_two_mul_pertSum {N : ℕ} (r : X) (c : Fin k → X)
    (τ : ℕ → ℝ) {eps : ℕ → ℝ} (hε : ∀ i ≤ N, 0 ≤ eps i) :
    volatileValR (N + 1) r c τ eps ≤ finiteVal (N + 1) r c τ + 2 * pertSum eps N := by
  rw [pertSum_eq_partialSum_succ]
  exact volatileValR_le_finiteVal_add_two_mul_partialSum r c τ
    fun i hi ↦ hε i (Nat.lt_succ_iff.mp hi)

/-- Combined proximity bound between `volatileValR` and `volatileValC`. -/
theorem volatileValR_sub_volatileValC_le {N : ℕ} (r : X) (c : Fin k → X) (τ : ℕ → ℝ)
    {eps : ℕ → ℝ} (hε : ∀ i ≤ N, 0 ≤ eps i) :
    volatileValR N r c τ eps - volatileValC N r c τ eps ≤
      2 * (partialSum eps N + pertSum eps N) := by
  have h1 := volatileValR_le_finiteVal_add_two_mul_partialSum r c τ fun i hi ↦ hε i hi.le
  have h2 := finiteVal_sub_two_mul_pertSum_le_volatileValC r c τ hε
  linarith

end GeodesicVolatile

end VolatileValues

end Papers.arxiv_2112_03018

end
