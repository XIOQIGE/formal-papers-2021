module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreenivas Gollapudi, Guru Guruganesh,
   Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, Jon Schneider, "Contextual
   Recommendations and Low-Regret Cutting-Plane Algorithms", arXiv:2106.04819 (v1),
   https://arxiv.org/abs/2106.04819. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04819.Defs

/-!
# Reduction from Contextual Recommendation to Cutting-Plane Algorithms

This module formalizes the black-box reduction from contextual recommendation to low-regret
cutting-plane algorithms against adaptive strong separation oracles from Sreenivas Gollapudi,
Guru Guruganesh, Kostas Kollias, Pasin Manurangsi, Renato Paes Leme, and Jon Schneider,
*Contextual Recommendations and Low-Regret Cutting-Plane Algorithms* (`arXiv:2106.04819v1`).

## Main declarations

- `Papers.arxiv_2106_04819.bestResponseChoice`,
  `Papers.arxiv_2106_04819.bestResponseChoice_mem`
- `Papers.arxiv_2106_04819.IsValidCuttingPlaneHistory`,
  `Papers.arxiv_2106_04819.contextualRecHistory`,
  `Papers.arxiv_2106_04819.contextualRecOfCuttingPlane`,
  `Papers.arxiv_2106_04819.contextualRecOfCuttingPlane_mem`
- `Papers.arxiv_2106_04819.reduction_round_case_two`
- `Papers.arxiv_2106_04819.reduction_to_cutting_plane_deterministic`,
  `Papers.arxiv_2106_04819.reduction_to_cutting_plane_deterministic_fixed_horizon`
- `Papers.arxiv_2106_04819.expectedContextualRecRegretUniform`,
  `Papers.arxiv_2106_04819.expectedContextualRecRegret`
- `Papers.arxiv_2106_04819.reduction_to_cutting_plane_uniform`,
  `Papers.arxiv_2106_04819.reduction_to_cutting_plane`,
  `Papers.arxiv_2106_04819.intro_reduction_to_cutting_plane`

## Source correspondence

- `reduction.tex:7-43` (`thm:reduction`):
  - Single-round separation vector and regret inequality (`reduction.tex:15-27`):
    `reduction_round_case_two`.
  - Deterministic reduction (`reduction.tex:7-28`):
    `contextualRecOfCuttingPlane`, `reduction_to_cutting_plane_deterministic`,
    `reduction_to_cutting_plane_deterministic_fixed_horizon`.
  - Randomized reduction (`reduction.tex:7-28`, `model.tex:5, 17`):
    `reduction_to_cutting_plane_uniform`, `reduction_to_cutting_plane`.
- `intro.tex:55-57` (`thm:intro_reduction`):
  - Existential introduction restatement: `intro_reduction_to_cutting_plane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

/-! ### 1. Best-response selection and contextual recommendation reduction -/

section AlgorithmConstruction

/-- Canonical best-response selector choosing an element of `bestResponseSet X p` when `X` is
nonempty and compact. -/
noncomputable def bestResponseChoice {d : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  @dite _ (bestResponseSet X p).Nonempty (Classical.propDecidable _)
    (fun h ↦ h.choose) (fun _ ↦ 0)

/-- When `X` is nonempty and compact, `bestResponseChoice X p` belongs to `bestResponseSet X p`.
-/
theorem bestResponseChoice_mem {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hXc : IsCompact X) (hXne : X.Nonempty) (p : EuclideanSpace ℝ (Fin d)) :
    bestResponseChoice X p ∈ bestResponseSet X p := by
  have hne : (bestResponseSet X p).Nonempty := bestResponseSet_nonempty_of_isCompact hXc hXne p
  dsimp [bestResponseChoice]
  split_ifs
  exact hne.choose_spec

/-- A cutting-plane interaction history is valid if every recorded query lies in `unitBall d`
and every recorded separation vector lies in `unitSphere d`. -/
def IsValidCuttingPlaneHistory {d : ℕ}
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ pair ∈ hist, pair.1 ∈ unitBall d ∧ pair.2 ∈ unitSphere d

@[simp, grind =] theorem isValidCuttingPlaneHistory_iff {d : ℕ}
    {hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))} :
    IsValidCuttingPlaneHistory hist ↔
      ∀ pair ∈ hist, pair.1 ∈ unitBall d ∧ pair.2 ∈ unitSphere d := by rfl

/-- Cutting-plane history maintained by the contextual recommendation reduction at the start of
round `t`. -/
noncomputable def contextualRecHistory {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
  | 0 => []
  | t + 1 =>
    let hist := contextualRecHistory alg X xStar t
    let p := alg hist
    let x := bestResponseChoice (X t) p
    if xStar t = x then hist
    else hist ++ [(p, ‖xStar t - x‖⁻¹ • (xStar t - x))]

@[simp] theorem contextualRecHistory_zero {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) :
    contextualRecHistory alg X xStar 0 = [] := by rfl

@[simp] theorem contextualRecHistory_succ {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    contextualRecHistory alg X xStar (t + 1) =
      let hist := contextualRecHistory alg X xStar t
      let p := alg hist
      let x := bestResponseChoice (X t) p
      if xStar t = x then hist
      else hist ++ [(p, ‖xStar t - x‖⁻¹ • (xStar t - x))] := by rfl

/-- Contextual recommendation algorithm constructed from a deterministic cutting-plane query
rule `alg` by querying `p_t = alg hist` and playing a best response in `X t` to `p_t`. -/
noncomputable def contextualRecOfCuttingPlane {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  bestResponseChoice (X t) (alg (contextualRecHistory alg X xStar t))

theorem contextualRecOfCuttingPlane_def {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    contextualRecOfCuttingPlane alg X xStar t =
      bestResponseChoice (X t) (alg (contextualRecHistory alg X xStar t)) := by rfl

/-- At every round `t` where `X t` is nonempty and compact, `contextualRecOfCuttingPlane`
selects a valid action in `X t`. -/
theorem contextualRecOfCuttingPlane_mem {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) {t : ℕ}
    (hXc : IsCompact (X t)) (hXne : (X t).Nonempty) :
    contextualRecOfCuttingPlane alg X xStar t ∈ X t :=
  (mem_bestResponseSet_iff.mp (bestResponseChoice_mem hXc hXne _)).1

end AlgorithmConstruction

/-! ### 2. Single-round separation oracle and regret inequality -/

section SingleRound

/-- Case 2 of the reduction (`reduction.tex:15-27`): when `xStar ≠ x`, the unit vector
`v = ‖xStar - x‖⁻¹ • (xStar - x)` lies on `unitSphere d`, separates `p` from `wStar` with
`0 ≤ ⟪wStar - p, v⟫_ℝ`, and satisfies `⟪xStar - x, wStar⟫_ℝ ≤ 2 * ⟪wStar - p, v⟫_ℝ`. -/
theorem reduction_round_case_two {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {wStar p xStar x : EuclideanSpace ℝ (Fin d)}
    (hXsub : X ⊆ unitBall d)
    (hxStar : xStar ∈ bestResponseSet X wStar)
    (hx : x ∈ bestResponseSet X p)
    (hne : xStar ≠ x) :
    let v := ‖xStar - x‖⁻¹ • (xStar - x)
    v ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p, v⟫_ℝ ∧
      ⟪xStar - x, wStar⟫_ℝ ≤ 2 * ⟪wStar - p, v⟫_ℝ := by
  intro v
  have hnorm_pos : 0 < ‖xStar - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv_sphere : v ∈ unitSphere d := by
    rw [mem_unitSphere_iff]
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  obtain ⟨hxStarX, hxStarMax⟩ := mem_bestResponseSet_iff.mp hxStar
  obtain ⟨hxX, hxMax⟩ := mem_bestResponseSet_iff.mp hx
  have hw_nonneg : 0 ≤ ⟪xStar - x, wStar⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]
    exact hxStarMax x hxX
  have hp_nonneg : 0 ≤ ⟪x - xStar, p⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]
    exact hxMax xStar hxStarX
  have hinner_ge : ⟪xStar - x, wStar⟫_ℝ ≤ ⟪wStar - p, xStar - x⟫_ℝ := by
    have hx_neg : x - xStar = -(xStar - x) := by abel
    have hsplit : ⟪wStar - p, xStar - x⟫_ℝ = ⟪xStar - x, wStar⟫_ℝ + ⟪x - xStar, p⟫_ℝ := by
      rw [inner_sub_left, real_inner_comm wStar (xStar - x), hx_neg, inner_neg_left,
        real_inner_comm (xStar - x) p]
      ring
    linarith
  have hv_inner : ⟪wStar - p, v⟫_ℝ = ‖xStar - x‖⁻¹ * ⟪wStar - p, xStar - x⟫_ℝ := by
    dsimp [v]
    exact real_inner_smul_right (wStar - p) (xStar - x) ‖xStar - x‖⁻¹
  have hv_nonneg : 0 ≤ ⟪wStar - p, v⟫_ℝ := by
    rw [hv_inner]
    exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (le_trans hw_nonneg hinner_ge)
  have hreg_bound : ⟪xStar - x, wStar⟫_ℝ ≤ 2 * ⟪wStar - p, v⟫_ℝ := by
    have hnorm_le : ‖xStar - x‖ ≤ 2 :=
      norm_sub_le_two_of_mem_unitBall (hXsub hxStarX) (hXsub hxX)
    have hmul : ⟪xStar - x, wStar⟫_ℝ ≤ ‖xStar - x‖ * ⟪wStar - p, v⟫_ℝ := by
      rw [hv_inner, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
      exact hinner_ge
    exact le_trans hmul (mul_le_mul_of_nonneg_right hnorm_le hv_nonneg)
  exact ⟨hv_sphere, hv_nonneg, hreg_bound⟩

end SingleRound

/-! ### 3. Deterministic reduction from contextual recommendation to cutting planes -/

section DeterministicReduction

/-- Starting at round `t`, the first round `s ∈ [t, T)` where
`xStar s ≠ bestResponseChoice (X s) p`, or `T` if no such round exists. -/
private noncomputable def firstMismatch {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (p : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℕ :=
  if h : t < T then
    if xStar t = bestResponseChoice (X t) p then
      firstMismatch X xStar T p (t + 1)
    else t
  else T
termination_by T - t

private lemma le_firstMismatch {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} :
    ∀ {t : ℕ}, t ≤ T → t ≤ firstMismatch X xStar T p t := by
  intro t
  induction h : T - t generalizing t with
  | zero =>
    intro ht
    unfold firstMismatch
    split_ifs <;> omega
  | succ n ih =>
    intro ht
    unfold firstMismatch
    split_ifs with hlt heq
    · have ih' := ih (t := t + 1) (by omega) (by omega)
      omega
    · exact le_rfl
    · exact ht

private lemma firstMismatch_le {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} :
    ∀ {t : ℕ}, t ≤ T → firstMismatch X xStar T p t ≤ T := by
  intro t
  induction h : T - t generalizing t with
  | zero =>
    intro ht
    unfold firstMismatch
    split_ifs <;> omega
  | succ n ih =>
    intro ht
    unfold firstMismatch
    split_ifs with hlt heq
    · exact ih (t := t + 1) (by omega) (by omega)
    · exact hlt.le
    · exact le_rfl

private lemma eq_bestResponseChoice_of_lt_firstMismatch {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} :
    ∀ {t s : ℕ}, t ≤ s → s < firstMismatch X xStar T p t →
      xStar s = bestResponseChoice (X s) p := by
  intro t
  induction h : T - t generalizing t with
  | zero =>
    intro s hts hs
    unfold firstMismatch at hs
    split_ifs at hs <;> omega
  | succ n ih =>
    intro s hts hs
    unfold firstMismatch at hs
    split_ifs at hs with hlt heq
    · rcases eq_or_lt_of_le hts with rfl | hlt_s
      · exact heq
      · exact ih (t := t + 1) (by omega) (Nat.succ_le_of_lt hlt_s) hs
    · omega
    · omega

private lemma ne_bestResponseChoice_firstMismatch {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    {p : EuclideanSpace ℝ (Fin d)} :
    ∀ {t : ℕ}, firstMismatch X xStar T p t < T →
      xStar (firstMismatch X xStar T p t) ≠
        bestResponseChoice (X (firstMismatch X xStar T p t)) p := by
  intro t
  induction h : T - t generalizing t with
  | zero =>
    intro hlt
    unfold firstMismatch at hlt
    split_ifs at hlt <;> omega
  | succ n ih =>
    intro hlt
    unfold firstMismatch at hlt ⊢
    split_ifs at hlt ⊢ with h1 heq
    · exact ih (t := t + 1) (by omega) hlt
    · exact heq
    · omega

/-- Contextual-recommendation round reached after processing cutting-plane history `hist`
starting from round `t`. -/
private noncomputable def roundFrom {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) (t : ℕ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℕ
  | [] => t
  | (p, _) :: rest => roundFrom X xStar T (min T (firstMismatch X xStar T p t + 1)) rest

/-- Contextual-recommendation round reached after processing cutting-plane history `hist`. -/
private noncomputable def roundAfterHistory {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) : ℕ :=
  roundFrom X xStar T 0 hist

private lemma roundFrom_le {d : ℕ}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} :
    ∀ {t : ℕ}, t ≤ T →
      ∀ hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        roundFrom X xStar T t hist ≤ T := by
  intro t ht hist
  induction hist generalizing t with
  | nil => exact ht
  | cons hd rest ih => exact ih (Nat.min_le_left _ _)

private lemma roundAfterHistory_le {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    roundAfterHistory X xStar T hist ≤ T :=
  roundFrom_le (Nat.zero_le T) hist

private lemma roundFrom_append_singleton {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∀ {t : ℕ} (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
      (p v : EuclideanSpace ℝ (Fin d)),
      roundFrom X xStar T t (hist ++ [(p, v)]) =
        min T (firstMismatch X xStar T p (roundFrom X xStar T t hist) + 1) := by
  intro t hist p v
  induction hist generalizing t with
  | nil => rfl
  | cons hd rest ih => exact ih

private lemma roundAfterHistory_append_singleton {d : ℕ}
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p v : EuclideanSpace ℝ (Fin d)) :
    roundAfterHistory X xStar T (hist ++ [(p, v)]) =
      min T (firstMismatch X xStar T p (roundAfterHistory X xStar T hist) + 1) :=
  roundFrom_append_singleton X xStar T hist p v

/-- Adaptive strong separation oracle induced by a contextual recommendation instance
`(X, xStar)`, falling back to `weakOracleResponse wStar u₀` once round `T` is reached. -/
private noncomputable def reductionOracle {d : ℕ}
    (wStar : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d))
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let t := firstMismatch X xStar T p (roundAfterHistory X xStar T hist)
  if t < T then
    let x := bestResponseChoice (X t) p
    ‖xStar t - x‖⁻¹ • (xStar t - x)
  else
    weakOracleResponse wStar u₀ p

private lemma reductionOracle_valid {d : ℕ}
    {wStar u₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (hu₀ : u₀ ∈ unitSphere d)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsValidStrongOracle wStar (reductionOracle wStar X xStar T u₀ hist) := by
  rw [isValidStrongOracle_iff]
  intro p hp
  dsimp [reductionOracle]
  split_ifs with hlt
  · have hne := ne_bestResponseChoice_firstMismatch (X := X) (xStar := xStar) (T := T) hlt
    have hx := bestResponseChoice_mem (hXc _ hlt) (hXne _ hlt) p
    have hcase := reduction_round_case_two (hXsub _ hlt) (hxStar _ hlt) hx hne
    exact ⟨hcase.1, hcase.2.1⟩
  · exact isValidStrongOracle_iff.mp (weakOracleResponse_valid hu₀) p hp

private lemma contextualRecHistory_const_of_eq {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ s : ℕ} (hs₀ : s₀ ≤ s)
    (heq : ∀ r, s₀ ≤ r → r < s →
      xStar r = bestResponseChoice (X r) (alg (contextualRecHistory alg X xStar s₀))) :
    contextualRecHistory alg X xStar s = contextualRecHistory alg X xStar s₀ := by
  induction s with
  | zero =>
    obtain rfl : s₀ = 0 := Nat.eq_zero_of_le_zero hs₀
    rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hs₀ with rfl | hlt
    · rfl
    · have hs₀' : s₀ ≤ s := Nat.le_of_lt_succ hlt
      have ih' := ih hs₀' fun r hr₁ hr₂ ↦ heq r hr₁ (Nat.lt_succ_of_lt hr₂)
      rw [contextualRecHistory_succ, ih']
      dsimp only
      split_ifs with h
      · rfl
      · exact absurd (heq s hs₀' (Nat.lt_succ_self s)) h

private lemma sum_regret_Ico_eq_zero {d : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (wStar : EuclideanSpace ℝ (Fin d))
    (X : ℕ → Set (EuclideanSpace ℝ (Fin d)))
    (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    {s₀ s : ℕ} (hs₀ : s₀ ≤ s)
    (heq : ∀ r, s₀ ≤ r → r < s →
      xStar r = bestResponseChoice (X r) (alg (contextualRecHistory alg X xStar s₀))) :
    ∑ j ∈ Finset.range (s - s₀),
      ⟪xStar (s₀ + j) - contextualRecOfCuttingPlane alg X xStar (s₀ + j), wStar⟫_ℝ = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hj_lt : j < s - s₀ := Finset.mem_range.mp hj
  have h1 : s₀ ≤ s₀ + j := Nat.le_add_right s₀ j
  have h2 : s₀ + j < s := by omega
  have hhist := contextualRecHistory_const_of_eq alg X xStar h1
    fun r hr₁ hr₂ ↦ heq r hr₁ (lt_trans hr₂ h2)
  have hx : contextualRecOfCuttingPlane alg X xStar (s₀ + j) = xStar (s₀ + j) := by
    rw [contextualRecOfCuttingPlane_def, hhist, ← heq (s₀ + j) h1 h2]
  rw [hx, sub_self, inner_zero_left]

private lemma sum_range_split {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, f i =
      (∑ i ∈ Finset.range a, f i) + ∑ j ∈ Finset.range (b - a), f (a + j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (Nat.le_add_right a m), add_assoc]

private lemma pathwise_reduction_bound {d : ℕ}
    {wStar u₀ : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)) :
    let oracle := reductionOracle wStar X xStar T u₀
    ∃ T' ≤ T,
      contextualRecRegret wStar xStar (contextualRecOfCuttingPlane alg X xStar) T ≤
        2 * cuttingPlaneRegret wStar
          (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
          (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
            (alg (cuttingPlaneHistory alg oracle k))) T' := by
  intro oracle
  let H := cuttingPlaneHistory alg oracle
  let pos (k : ℕ) := roundAfterHistory X xStar T (H k)
  let recReg (t : ℕ) :=
    ∑ s ∈ Finset.range t, ⟪xStar s - contextualRecOfCuttingPlane alg X xStar s, wStar⟫_ℝ
  have hprefix : ∀ k, (∀ j < k, firstMismatch X xStar T (alg (H j)) (pos j) < T) →
      k ≤ pos k ∧ contextualRecHistory alg X xStar (pos k) = H k ∧
      recReg (pos k) ≤ 2 * cuttingPlaneRegret wStar
        (fun j ↦ alg (H j)) (fun j ↦ oracle (H j) (alg (H j))) k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hH0 : H 0 = [] := cuttingPlaneHistory_zero alg oracle
      have hpos0 : pos 0 = 0 := by
        dsimp [pos]
        rw [hH0]
        rfl
      refine ⟨Nat.zero_le _, ?_, ?_⟩
      · rw [hpos0, hH0, contextualRecHistory_zero]
      · rw [hpos0, cuttingPlaneRegret_def]
        simp [recReg]
    | succ k ih =>
      intro hact
      obtain ⟨hk_le, hhist_k, hreg_k⟩ := ih fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)
      have hmis_lt : firstMismatch X xStar T (alg (H k)) (pos k) < T :=
        hact k (Nat.lt_succ_self k)
      set t_mis := firstMismatch X xStar T (alg (H k)) (pos k)
      have hpos_k_le : pos k ≤ T := roundAfterHistory_le X xStar T (H k)
      have hpos_le_mis : pos k ≤ t_mis := le_firstMismatch hpos_k_le
      have hpos_succ : pos (k + 1) = t_mis + 1 := by
        dsimp [pos, H]
        rw [cuttingPlaneHistory_succ, roundAfterHistory_append_singleton]
        exact min_eq_right (Nat.succ_le_of_lt hmis_lt)
      have heq_on : ∀ r, pos k ≤ r → r < t_mis →
          xStar r = bestResponseChoice (X r) (alg (contextualRecHistory alg X xStar (pos k))) := by
        intro r hr₁ hr₂
        rw [hhist_k]
        exact eq_bestResponseChoice_of_lt_firstMismatch hr₁ hr₂
      have hhist_mis : contextualRecHistory alg X xStar t_mis = H k := by
        rw [← hhist_k]
        exact contextualRecHistory_const_of_eq alg X xStar hpos_le_mis heq_on
      have horacle_k : oracle (H k) (alg (H k)) =
          ‖xStar t_mis - bestResponseChoice (X t_mis) (alg (H k))‖⁻¹ •
            (xStar t_mis - bestResponseChoice (X t_mis) (alg (H k))) := by
        dsimp [oracle, reductionOracle]
        split_ifs with h
        · rfl
        · exact absurd hmis_lt h
      have hhist_succ : contextualRecHistory alg X xStar (pos (k + 1)) = H (k + 1) := by
        rw [hpos_succ, contextualRecHistory_succ, hhist_mis]
        dsimp only
        split_ifs with h
        · exact absurd h (ne_bestResponseChoice_firstMismatch hmis_lt)
        · dsimp [H]
          rw [cuttingPlaneHistory_succ, horacle_k]
      have hround_step : ⟪xStar t_mis - contextualRecOfCuttingPlane alg X xStar t_mis, wStar⟫_ℝ ≤
          2 * ⟪wStar - alg (H k), oracle (H k) (alg (H k))⟫_ℝ := by
        have hne := ne_bestResponseChoice_firstMismatch (X := X) (xStar := xStar) (T := T) hmis_lt
        have hx := bestResponseChoice_mem (hXc t_mis hmis_lt) (hXne t_mis hmis_lt) (alg (H k))
        have hcase := reduction_round_case_two (hXsub t_mis hmis_lt) (hxStar t_mis hmis_lt) hx hne
        rw [contextualRecOfCuttingPlane_def, hhist_mis, horacle_k]
        exact hcase.2.2
      have hreg_succ : recReg (pos (k + 1)) ≤ 2 * cuttingPlaneRegret wStar
          (fun j ↦ alg (H j)) (fun j ↦ oracle (H j) (alg (H j))) (k + 1) := by
        rw [hpos_succ]
        have hsplit := sum_range_split
          (f := fun s ↦ ⟪xStar s - contextualRecOfCuttingPlane alg X xStar s, wStar⟫_ℝ)
          hpos_le_mis
        dsimp [recReg] at hreg_k ⊢
        rw [Finset.sum_range_succ, hsplit,
          sum_regret_Ico_eq_zero alg wStar X xStar hpos_le_mis heq_on, add_zero,
          cuttingPlaneRegret_def, Finset.sum_range_succ, mul_add]
        rw [cuttingPlaneRegret_def] at hreg_k
        linarith
      exact ⟨by omega, hhist_succ, hreg_succ⟩
  suffices hsuff : ∀ m k, k + m = T →
      (∀ j < k, firstMismatch X xStar T (alg (H j)) (pos j) < T) →
      ∃ T' ≤ T, recReg T ≤ 2 * cuttingPlaneRegret wStar
        (fun j ↦ alg (H j)) (fun j ↦ oracle (H j) (alg (H j))) T' by
    obtain ⟨T', hT', hbound⟩ :=
      hsuff T 0 (Nat.zero_add T) fun j hj ↦ absurd hj (Nat.not_lt_zero j)
    refine ⟨T', hT', ?_⟩
    simpa [contextualRecRegret_def, recReg] using hbound
  intro m
  induction m with
  | zero =>
    intro k hk hact
    obtain ⟨hk_le, _, hreg_k⟩ := hprefix k hact
    have hpos_eq : pos k = T := le_antisymm (roundAfterHistory_le X xStar T (H k)) (by omega)
    refine ⟨k, by omega, ?_⟩
    simpa [contextualRecRegret_def, recReg, hpos_eq] using hreg_k
  | succ m ih =>
    intro k hk hact
    by_cases hstep : firstMismatch X xStar T (alg (H k)) (pos k) < T
    · refine ih (k + 1) (by omega) fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
      · exact hact j hj'
      · exact hstep
    · obtain ⟨_, hhist_k, hreg_k⟩ := hprefix k hact
      have hpos_k_le : pos k ≤ T := roundAfterHistory_le X xStar T (H k)
      have hmis_eq : firstMismatch X xStar T (alg (H k)) (pos k) = T :=
        le_antisymm (firstMismatch_le hpos_k_le) (Nat.not_lt.mp hstep)
      have heq_on : ∀ r, pos k ≤ r → r < T →
          xStar r = bestResponseChoice (X r) (alg (contextualRecHistory alg X xStar (pos k))) := by
        intro r hr₁ hr₂
        rw [hhist_k]
        exact eq_bestResponseChoice_of_lt_firstMismatch hr₁ (hmis_eq ▸ hr₂)
      have hsplit := sum_range_split
        (f := fun s ↦ ⟪xStar s - contextualRecOfCuttingPlane alg X xStar s, wStar⟫_ℝ) hpos_k_le
      have hreg_T : recReg T = recReg (pos k) := by
        dsimp [recReg]
        rw [hsplit, sum_regret_Ico_eq_zero alg wStar X xStar hpos_k_le heq_on, add_zero]
      refine ⟨k, by omega, ?_⟩
      simpa [contextualRecRegret_def, recReg, hreg_T] using hreg_k

private lemma cuttingPlaneRegret_mono_of_valid {d : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)}
    {alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d)}
    (halg_ball : ∀ hist, IsValidCuttingPlaneHistory hist → alg hist ∈ unitBall d)
    {oracle : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (horacle : ∀ hist, IsValidStrongOracle wStar (oracle hist))
    {T' T : ℕ} (hT : T' ≤ T) :
    cuttingPlaneRegret wStar
      (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
      (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
        (alg (cuttingPlaneHistory alg oracle k))) T' ≤
    cuttingPlaneRegret wStar
      (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
      (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
        (alg (cuttingPlaneHistory alg oracle k))) T := by
  have hvalid : ∀ k, IsValidCuttingPlaneHistory (cuttingPlaneHistory alg oracle k) ∧
      0 ≤ ⟪wStar - alg (cuttingPlaneHistory alg oracle k),
        oracle (cuttingPlaneHistory alg oracle k) (alg (cuttingPlaneHistory alg oracle k))⟫_ℝ := by
    intro k
    induction k with
    | zero =>
      have h0 : IsValidCuttingPlaneHistory (cuttingPlaneHistory alg oracle 0) := by
        intro pair hp
        rw [cuttingPlaneHistory_zero] at hp
        simp at hp
      have hp0 : alg (cuttingPlaneHistory alg oracle 0) ∈ unitBall d := halg_ball _ h0
      exact ⟨h0, (isValidStrongOracle_iff.mp (horacle (cuttingPlaneHistory alg oracle 0)) _ hp0).2⟩
    | succ k ih =>
      have hpk : alg (cuttingPlaneHistory alg oracle k) ∈ unitBall d := halg_ball _ ih.1
      have hor_k := isValidStrongOracle_iff.mp (horacle (cuttingPlaneHistory alg oracle k)) _ hpk
      have hk1 : IsValidCuttingPlaneHistory (cuttingPlaneHistory alg oracle (k + 1)) := by
        intro pair hp
        rw [cuttingPlaneHistory_succ, List.mem_append, List.mem_singleton] at hp
        rcases hp with hp | rfl
        · exact ih.1 pair hp
        · exact ⟨hpk, hor_k.1⟩
      exact ⟨hk1, (isValidStrongOracle_iff.mp
        (horacle (cuttingPlaneHistory alg oracle (k + 1))) _ (halg_ball _ hk1)).2⟩
  have hsplit := sum_range_split
    (f := fun k ↦ ⟪wStar - alg (cuttingPlaneHistory alg oracle k),
      oracle (cuttingPlaneHistory alg oracle k) (alg (cuttingPlaneHistory alg oracle k))⟫_ℝ) hT
  rw [cuttingPlaneRegret_def, cuttingPlaneRegret_def, hsplit]
  have hnonneg : 0 ≤ ∑ j ∈ Finset.range (T - T'),
      ⟪wStar - alg (cuttingPlaneHistory alg oracle (T' + j)),
        oracle (cuttingPlaneHistory alg oracle (T' + j))
          (alg (cuttingPlaneHistory alg oracle (T' + j)))⟫_ℝ :=
    Finset.sum_nonneg fun j _ ↦ (hvalid (T' + j)).2
  linarith

private lemma subsingleton_contextualRecRegret_zero {d : ℕ} (hd : d = 0)
    (wStar : EuclideanSpace ℝ (Fin d))
    (xStar x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    contextualRecRegret wStar xStar x T = 0 := by
  subst hd
  rw [contextualRecRegret_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have heq : xStar t = x t := Subsingleton.elim _ _
  rw [heq, sub_self, inner_zero_left]

/-- Main deterministic reduction (`reduction.tex:7-43`, `thm:reduction`): if `alg` incurs
cutting-plane regret at most `ρ` (`0 ≤ ρ`) on every horizon `T' ≤ T` against every valid
adaptive strong separation oracle, then `contextualRecOfCuttingPlane alg X xStar` incurs
contextual recommendation regret at most `2 * ρ`. -/
theorem reduction_to_cutting_plane_deterministic {d T : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (halg_reg : ∀ T' ≤ T, ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      cuttingPlaneRegret wStar
        (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
          (alg (cuttingPlaneHistory alg oracle k))) T' ≤ ρ) :
    contextualRecRegret wStar xStar (contextualRecOfCuttingPlane alg X xStar) T ≤ 2 * ρ := by
  by_cases hd : d = 0
  · rw [subsingleton_contextualRecRegret_zero hd]; linarith
  · have hne_d : NeZero d := ⟨hd⟩
    obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty d
    obtain ⟨T', hT', hbound⟩ := pathwise_reduction_bound (u₀ := u₀) hXc hXne hXsub hxStar alg
    have hreg := halg_reg T' hT' (reductionOracle wStar X xStar T u₀)
      (reductionOracle_valid hXc hXne hXsub hxStar hu₀)
    linarith

/-- Fixed-horizon deterministic reduction (`reduction.tex:7-43`, `thm:reduction`): if `alg`
queries inside `unitBall d` on valid histories and incurs cutting-plane regret at most `ρ`
(`0 ≤ ρ`) at horizon `T` against every valid adaptive strong separation oracle (padding any
remaining `T - T'` steps with a valid separation oracle), then `contextualRecOfCuttingPlane`
incurs contextual recommendation regret at most `2 * ρ`. -/
theorem reduction_to_cutting_plane_deterministic_fixed_horizon {d T : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (halg_ball : ∀ hist, IsValidCuttingPlaneHistory hist → alg hist ∈ unitBall d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (halg_reg : ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      cuttingPlaneRegret wStar
        (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
          (alg (cuttingPlaneHistory alg oracle k))) T ≤ ρ) :
    contextualRecRegret wStar xStar (contextualRecOfCuttingPlane alg X xStar) T ≤ 2 * ρ := by
  refine reduction_to_cutting_plane_deterministic hXc hXne hXsub hxStar alg hρ ?_
  intro T' hT' oracle horacle
  exact le_trans (cuttingPlaneRegret_mono_of_valid halg_ball horacle hT') (halg_reg oracle horacle)

end DeterministicReduction

/-! ### 4. Randomized reduction and introduction restatement -/

section RandomizedReduction

/-- Expected contextual recommendation regret over a finite uniform probability space `Ω`. -/
noncomputable def expectedContextualRecRegretUniform {d : ℕ} {Ω : Type*} [Fintype Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (x : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  uniformExpectation fun ω ↦ contextualRecRegret wStar xStar (x ω) T

theorem expectedContextualRecRegretUniform_def {d : ℕ} {Ω : Type*} [Fintype Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (x : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    expectedContextualRecRegretUniform wStar xStar x T =
      uniformExpectation fun ω ↦ contextualRecRegret wStar xStar (x ω) T := by rfl

/-- Expected contextual recommendation regret over a probability space `(Ω : Type*)
[MeasureSpace Ω]`. -/
noncomputable def expectedContextualRecRegret {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (x : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  ∫ ω, contextualRecRegret wStar xStar (x ω) T

theorem expectedContextualRecRegret_def {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (wStar : EuclideanSpace ℝ (Fin d)) (xStar : ℕ → EuclideanSpace ℝ (Fin d))
    (x : Ω → ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    expectedContextualRecRegret wStar xStar x T =
      ∫ ω, contextualRecRegret wStar xStar (x ω) T := by rfl

/-- Randomized reduction over a finite uniform probability space `Ω` (`reduction.tex:7-43`,
`thm:reduction`): if `alg` incurs expected cutting-plane regret at most `ρ` (`0 ≤ ρ`) against
every valid adaptive strong separation oracle, then `contextualRecOfCuttingPlane` incurs
expected contextual recommendation regret at most `2 * ρ`. -/
theorem reduction_to_cutting_plane_uniform {d T : ℕ} {Ω : Type*} [Fintype Ω]
    {wStar : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (halg_ball : ∀ ω hist, IsValidCuttingPlaneHistory hist → alg ω hist ∈ unitBall d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (halg_reg : ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      (uniformExpectation fun ω ↦ cuttingPlaneRegret wStar
        (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
          (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) ≤ ρ) :
    expectedContextualRecRegretUniform wStar xStar
      (fun ω ↦ contextualRecOfCuttingPlane (alg ω) X xStar) T ≤ 2 * ρ := by
  by_cases hd : d = 0
  · rw [expectedContextualRecRegretUniform_def, uniformExpectation_def]
    simp only [subsingleton_contextualRecRegret_zero hd, Finset.sum_const_zero, mul_zero]
    linarith
  · have hne_d : NeZero d := ⟨hd⟩
    obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty d
    let oracle := reductionOracle wStar X xStar T u₀
    have horacle := reductionOracle_valid (wStar := wStar) hXc hXne hXsub hxStar hu₀
    have hpointwise : ∀ ω : Ω,
        contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T ≤
          2 * cuttingPlaneRegret wStar
            (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
            (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
              (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T := by
      intro ω
      obtain ⟨T', hT', hbound⟩ := pathwise_reduction_bound (u₀ := u₀) hXc hXne hXsub hxStar (alg ω)
      exact le_trans hbound (mul_le_mul_of_nonneg_left
        (cuttingPlaneRegret_mono_of_valid (halg_ball ω) horacle hT') zero_le_two)
    rw [expectedContextualRecRegretUniform_def, uniformExpectation_def]
    have hsum : ∑ ω : Ω,
        contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T ≤
        2 * ∑ ω : Ω, cuttingPlaneRegret wStar
          (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
          (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
            (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun ω _ ↦ hpointwise ω
    have hcard_nonneg : (0 : ℝ) ≤ (Fintype.card Ω : ℝ)⁻¹ :=
      inv_nonneg.mpr (Nat.cast_nonneg _)
    have hexp : (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
        contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T ≤
        2 * uniformExpectation fun ω ↦ cuttingPlaneRegret wStar
          (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
          (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
            (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T := by
      rw [uniformExpectation_def]
      calc (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω,
              contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T
          ≤ (Fintype.card Ω : ℝ)⁻¹ * (2 * ∑ ω : Ω, cuttingPlaneRegret wStar
              (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
              (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
                (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) :=
            mul_le_mul_of_nonneg_left hsum hcard_nonneg
        _ = 2 * ((Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, cuttingPlaneRegret wStar
              (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
              (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
                (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) := by
            ring
    exact le_trans hexp (mul_le_mul_of_nonneg_left (halg_reg oracle horacle) zero_le_two)

/-- Main randomized reduction over a measure space `(Ω : Type*) [MeasureSpace Ω]`
(`reduction.tex:7-43`, `thm:reduction`): if `alg` incurs expected cutting-plane regret at most
`ρ` (`0 ≤ ρ`) against every valid adaptive strong separation oracle, then
`contextualRecOfCuttingPlane` incurs expected contextual recommendation regret at most `2 * ρ`.
-/
theorem reduction_to_cutting_plane {d T : ℕ} {Ω : Type*} [MeasureSpace Ω]
    {wStar : EuclideanSpace ℝ (Fin d)}
    {X : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ t < T, IsCompact (X t)) (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, X t ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t) wStar)
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (halg_ball : ∀ ω hist, IsValidCuttingPlaneHistory hist → alg ω hist ∈ unitBall d)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hint_rec : Integrable (fun ω ↦
      contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T))
    (hint_cp : ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      Integrable (fun ω ↦ cuttingPlaneRegret wStar
        (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
          (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T))
    (halg_reg : ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      (∫ ω, cuttingPlaneRegret wStar
        (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
          (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) ≤ ρ) :
    expectedContextualRecRegret wStar xStar
      (fun ω ↦ contextualRecOfCuttingPlane (alg ω) X xStar) T ≤ 2 * ρ := by
  by_cases hd : d = 0
  · rw [expectedContextualRecRegret_def]
    simp only [subsingleton_contextualRecRegret_zero hd, integral_zero]
    linarith
  · have hne_d : NeZero d := ⟨hd⟩
    obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty d
    let oracle := reductionOracle wStar X xStar T u₀
    have horacle := reductionOracle_valid (wStar := wStar) hXc hXne hXsub hxStar hu₀
    have hpointwise : ∀ ω : Ω,
        contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T ≤
          2 * cuttingPlaneRegret wStar
            (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
            (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
              (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T := by
      intro ω
      obtain ⟨T', hT', hbound⟩ := pathwise_reduction_bound (u₀ := u₀) hXc hXne hXsub hxStar (alg ω)
      exact le_trans hbound (mul_le_mul_of_nonneg_left
        (cuttingPlaneRegret_mono_of_valid (halg_ball ω) horacle hT') zero_le_two)
    rw [expectedContextualRecRegret_def]
    have hint_two : Integrable (fun ω ↦ 2 * cuttingPlaneRegret wStar
        (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
          (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) :=
      (hint_cp oracle horacle).const_mul 2
    have hmono : ∫ ω, contextualRecRegret wStar xStar
          (contextualRecOfCuttingPlane (alg ω) X xStar) T ≤
        ∫ ω, 2 * cuttingPlaneRegret wStar
          (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
          (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
            (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T :=
      integral_mono hint_rec hint_two hpointwise
    rw [integral_const_mul] at hmono
    exact le_trans hmono (mul_le_mul_of_nonneg_left (halg_reg oracle horacle) zero_le_two)

/-- Restatement of `reduction_to_cutting_plane` (`intro.tex:55-57`, `thm:intro_reduction`): given a
cutting-plane algorithm `alg` querying inside `unitBall d`, there exists a causal online
contextual recommendation algorithm `recAlg` (choosing an action in `X t` from the past history of
`(X s, xStar s)` and `X t`) such that on every horizon `T`, hidden point `wStar ∈ unitBall d`, and
valid action sequence `(X, xStar)` where `alg` incurs expected cutting-plane regret at most `ρ`
(`0 ≤ ρ`) against every valid adaptive strong separation oracle, `recAlg` plays valid actions in
`X t` and incurs expected contextual recommendation regret at most `2 * ρ`. -/
theorem intro_reduction_to_cutting_plane {d : ℕ} {Ω : Type*} [MeasureSpace Ω]
    (alg : Ω → List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (halg_ball : ∀ ω hist, IsValidCuttingPlaneHistory hist → alg ω hist ∈ unitBall d) :
    ∃ recAlg : Ω → (ℕ → Set (EuclideanSpace ℝ (Fin d))) →
        (ℕ → EuclideanSpace ℝ (Fin d)) → ℕ → EuclideanSpace ℝ (Fin d),
      (∀ ω X₁ X₂ xStar₁ xStar₂ t,
        (∀ s ≤ t, X₁ s = X₂ s) → (∀ s < t, xStar₁ s = xStar₂ s) →
        recAlg ω X₁ xStar₁ t = recAlg ω X₂ xStar₂ t) ∧
      ∀ {T : ℕ} {wStar : EuclideanSpace ℝ (Fin d)}
        {X : ℕ → Set (EuclideanSpace ℝ (Fin d))},
        (∀ t < T, IsCompact (X t)) → (∀ t < T, (X t).Nonempty) →
        (∀ t < T, X t ⊆ unitBall d) →
        ∀ {xStar : ℕ → EuclideanSpace ℝ (Fin d)},
        (∀ t < T, xStar t ∈ bestResponseSet (X t) wStar) →
        ∀ {ρ : ℝ}, 0 ≤ ρ →
        Integrable (fun ω ↦
          contextualRecRegret wStar xStar (contextualRecOfCuttingPlane (alg ω) X xStar) T) →
        (∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
          Integrable (fun ω ↦ cuttingPlaneRegret wStar
            (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
            (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
              (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T)) →
        (∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
          (∫ ω, cuttingPlaneRegret wStar
            (fun k ↦ alg ω (cuttingPlaneHistory (alg ω) oracle k))
            (fun k ↦ oracle (cuttingPlaneHistory (alg ω) oracle k)
              (alg ω (cuttingPlaneHistory (alg ω) oracle k))) T) ≤ ρ) →
        (∀ ω t, t < T → recAlg ω X xStar t ∈ X t) ∧
        Integrable (fun ω ↦ contextualRecRegret wStar xStar (recAlg ω X xStar) T) volume ∧
        expectedContextualRecRegret wStar xStar (fun ω : Ω ↦ recAlg ω X xStar) T ≤ 2 * ρ := by
  refine ⟨fun ω X xStar t ↦ contextualRecOfCuttingPlane (alg ω) X xStar t, ?_, ?_⟩
  · intro ω X₁ X₂ xStar₁ xStar₂ t hX hxStar
    have hhist : ∀ k ≤ t,
        contextualRecHistory (alg ω) X₁ xStar₁ k =
          contextualRecHistory (alg ω) X₂ xStar₂ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk)
        rw [contextualRecHistory_succ, contextualRecHistory_succ, ih',
          hX k (Nat.le_of_lt (Nat.lt_of_succ_le hk)), hxStar k (Nat.lt_of_succ_le hk)]
    dsimp only
    rw [contextualRecOfCuttingPlane_def, contextualRecOfCuttingPlane_def,
      hhist t le_rfl, hX t le_rfl]
  · intro T wStar X hXc hXne hXsub xStar hxStar ρ hρ hint_rec hint_cp halg_reg
    exact ⟨fun ω t ht ↦ contextualRecOfCuttingPlane_mem (alg ω) xStar (hXc t ht) (hXne t ht),
      hint_rec,
      reduction_to_cutting_plane hXc hXne hXsub hxStar alg halg_ball hρ hint_rec hint_cp halg_reg⟩

end RandomizedReduction

end Papers.arxiv_2106_04819
