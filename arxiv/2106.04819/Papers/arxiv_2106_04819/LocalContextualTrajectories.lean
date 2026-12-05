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
public import Papers.arxiv_2106_04819.Reduction
public import Mathlib.Data.Finset.Powerset

/-!
# Local Contextual Recommendation: Trajectories and Pathwise Reduction

Formalization of the local contextual recommendation interaction state, exploratory sublist
sampling, adaptive local feedback, single-round reduction inequality, and pathwise cutting-plane
reduction oracle from Section `sec:loc-alg` (`contextual-search-not-worse.tex:19-80`) of
Gollapudi, Guruganesh, Kollias, Manurangsi, Paes Leme, and Schneider (`arXiv:2106.04819v1`).

## Main declarations

- `Papers.arxiv_2106_04819.LocalContextualSampleSpace`,
  `Papers.arxiv_2106_04819.localContextualSampleSpace_nonempty`
- `Papers.arxiv_2106_04819.IsValidAdaptiveLocalFeedback`
- `Papers.arxiv_2106_04819.localRecRandomSublist`,
  `Papers.arxiv_2106_04819.localRecCPHistory`, `Papers.arxiv_2106_04819.localRecHistory`,
  `Papers.arxiv_2106_04819.localRecQuery`, `Papers.arxiv_2106_04819.localRecPrimaryAction`,
  `Papers.arxiv_2106_04819.localRecList`, `Papers.arxiv_2106_04819.localRecFeedback`
- `Papers.arxiv_2106_04819.local_reduction_round_ineq`,
  `Papers.arxiv_2106_04819.localReductionOracle`,
  `Papers.arxiv_2106_04819.localReductionOracle_valid`,
  `Papers.arxiv_2106_04819.local_pathwise_reduction_bound`

## Source correspondence

- `contextual-search-not-worse.tex:38-68` (`thm:reduction-local`
  setup, algorithm trajectory, and per-round inequality).

## Formalization Notes

- `contextual-search-not-worse.tex:62`: the intermediate
  inequality `⟪xLoc_t - x_t, wStar - p_t⟫_ℝ ≥ max_{x ∈ L_t} ⟪x - x_t, wStar - p_t⟫_ℝ` does not hold
  in general because `xLoc_t` maximizes `⟪·, wStar⟫_ℝ` rather than `⟪·, wStar - p_t⟫_ℝ` over `L_t`.
  The downstream bound `⟪xLoc_t - x_t, wStar - p_t⟫_ℝ ≥ max ⟪x' - x_t, wStar⟫_ℝ 0` for `x' ∈ L'_t`
  is proved directly in `local_reduction_round_ineq` via `⟪x_t - xLoc_t, p_t⟫_ℝ ≥ 0`.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Sample space, adaptive local feedback, and local reduction trajectories -/

section LocalTrajectoryDefs

/-- Product sample space of uniformly chosen `(min (H - 1) |X_t|)`-subsets over rounds `t < T`. -/
abbrev LocalContextualSampleSpace {d : ℕ}
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (H T : ℕ) : Type :=
  ∀ t : Fin T,
    {S : Finset (EuclideanSpace ℝ (Fin d)) //
      S ∈ (X t.1).powersetCard (min (H - 1) (X t.1).card)}

/-- The product sample space `LocalContextualSampleSpace X H T` is always nonempty. -/
theorem localContextualSampleSpace_nonempty {d : ℕ}
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (H T : ℕ) :
    Nonempty (LocalContextualSampleSpace X H T) := by
  refine ⟨fun t ↦ ?_⟩
  have hne := Finset.powersetCard_nonempty.mpr (Nat.min_le_right (H - 1) (X t.1).card)
  exact ⟨hne.choose, hne.choose_spec⟩

/-- Adaptive local feedback validity: at every round `t < T`, given a past interaction history of
length `t` and any nonempty offered sublist `L ⊆ X t`, the user's response `xLoc hist L` lies in
`X t` and achieves inner product with `wStar` at least that of every action in `L`. -/
def IsValidAdaptiveLocalFeedback {d : ℕ}
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (wStar : EuclideanSpace ℝ (Fin d))
    (xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (T : ℕ) : Prop :=
  ∀ t < T, ∀ (hist : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)))
    (L : Finset (EuclideanSpace ℝ (Fin d))),
    hist.length = t → (L : Set (EuclideanSpace ℝ (Fin d))) ⊆ (X t : Set _) →
    L.Nonempty →
    IsValidLocalFeedback (X t : Set _) (L : Set _) wStar (xLoc hist L)

@[simp, grind =] theorem isValidAdaptiveLocalFeedback_iff {d : ℕ}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)}
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {T : ℕ} :
    IsValidAdaptiveLocalFeedback X wStar xLoc T ↔
      ∀ t < T, ∀ (hist : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)))
        (L : Finset (EuclideanSpace ℝ (Fin d))),
        hist.length = t → (L : Set (EuclideanSpace ℝ (Fin d))) ⊆ (X t : Set _) →
        L.Nonempty →
        IsValidLocalFeedback (X t : Set _) (L : Set _) wStar (xLoc hist L) := by rfl

private structure LocalReductionState (d : ℕ) where
  cpHist : List (Vec d × Vec d)
  locHist : List (Finset (Vec d) × Vec d)

/-- Uniformly sampled exploratory sublist `L'_t ⊆ X t` of size `min (H - 1) (X t).card`. -/
def localRecRandomSublist {d : ℕ}
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (H T : ℕ)
    (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) :=
  if ht : t < T then (ω ⟨t, ht⟩).1 else ∅

theorem localRecRandomSublist_def {d : ℕ}
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d))) (H T : ℕ)
    (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecRandomSublist X H T ω t = if ht : t < T then (ω ⟨t, ht⟩).1 else ∅ := by rfl

/-- Evaluation of `localRecRandomSublist` for an active round `t < T`. -/
theorem localRecRandomSublist_eq {d : ℕ}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {H T : ℕ}
    (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : t < T) :
    localRecRandomSublist X H T ω t = (ω ⟨t, ht⟩).1 := by
  rw [localRecRandomSublist_def]; simp [ht]

/-- For `t < T`, the exploratory sublist `localRecRandomSublist X H T ω t` is contained in `X t`.
-/
theorem localRecRandomSublist_subset {d : ℕ}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {H T : ℕ}
    (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : t < T) :
    localRecRandomSublist X H T ω t ⊆ X t := by
  rw [localRecRandomSublist_eq ω ht]
  exact (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).1

/-- For `t < T`, `localRecRandomSublist X H T ω t` has cardinality `min (H - 1) (X t).card`. -/
theorem localRecRandomSublist_card {d : ℕ}
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))} {H T : ℕ}
    (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : t < T) :
    (localRecRandomSublist X H T ω t).card = min (H - 1) (X t).card := by
  rw [localRecRandomSublist_eq ω ht]
  exact (Finset.mem_powersetCard.mp (ω ⟨t, ht⟩).2).2

section Trajectory
variable {d : ℕ}
  (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
    EuclideanSpace ℝ (Fin d))
  (X : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
  (xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
    Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))

private noncomputable def localReductionState
    {H T : ℕ} (ω : LocalContextualSampleSpace X H T) : ℕ → LocalReductionState d
  | 0 => ⟨[], []⟩
  | t + 1 =>
    let st := localReductionState ω t; let p := alg st.cpHist
    let x := bestResponseChoice (X t : Set (Vec d)) p
    let L : Finset (Vec d) := by classical exact insert x (localRecRandomSublist X H T ω t)
    let fb := xLoc st.locHist L
    ⟨if fb = x then st.cpHist else st.cpHist ++ [(p, ‖fb - x‖⁻¹ • (fb - x))],
      st.locHist ++ [(L, fb)]⟩

/-- Internal cutting-plane history maintained by the randomized local reduction before round `t`.
-/
noncomputable def localRecCPHistory {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (localReductionState alg X xLoc ω t).cpHist

/-- Local interaction history `[(L_0, xLoc_0), ..., (L_{t-1}, xLoc_{t-1})]` before round `t`. -/
noncomputable def localRecHistory {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
  (localReductionState alg X xLoc ω t).locHist

/-- Cutting-plane query `p_t` issued by `alg` at round `t` of the local reduction. -/
noncomputable def localRecQuery {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  alg (localRecCPHistory alg X xLoc ω t)

/-- Primary recommended action `x_t = bestResponseChoice (X t) p_t` at round `t`. -/
noncomputable def localRecPrimaryAction {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  bestResponseChoice (X t : Set (EuclideanSpace ℝ (Fin d))) (localRecQuery alg X xLoc ω t)

/-- Offered recommendation list `L_t = insert x_t L'_t` at round `t`. -/
noncomputable def localRecList {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact insert (localRecPrimaryAction alg X xLoc ω t) (localRecRandomSublist X H T ω t)

/-- Adaptive local feedback `xLoc_t` observed at round `t`. -/
noncomputable def localRecFeedback {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  xLoc (localRecHistory alg X xLoc ω t) (localRecList alg X xLoc ω t)

@[simp] theorem localRecCPHistory_zero {H T : ℕ} (ω : LocalContextualSampleSpace X H T) :
    localRecCPHistory alg X xLoc ω 0 = [] := by rfl

@[simp] theorem localRecCPHistory_succ {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecCPHistory alg X xLoc ω (t + 1) =
      if localRecFeedback alg X xLoc ω t = localRecPrimaryAction alg X xLoc ω t then
        localRecCPHistory alg X xLoc ω t
      else localRecCPHistory alg X xLoc ω t ++
        [(localRecQuery alg X xLoc ω t,
          ‖localRecFeedback alg X xLoc ω t - localRecPrimaryAction alg X xLoc ω t‖⁻¹ •
            (localRecFeedback alg X xLoc ω t - localRecPrimaryAction alg X xLoc ω t))] := by rfl

@[simp] theorem localRecHistory_zero {H T : ℕ} (ω : LocalContextualSampleSpace X H T) :
    localRecHistory alg X xLoc ω 0 = [] := by rfl

@[simp] theorem localRecHistory_succ {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecHistory alg X xLoc ω (t + 1) = localRecHistory alg X xLoc ω t ++
      [(localRecList alg X xLoc ω t, localRecFeedback alg X xLoc ω t)] := by rfl

theorem localRecQuery_def {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecQuery alg X xLoc ω t = alg (localRecCPHistory alg X xLoc ω t) := by rfl

theorem localRecPrimaryAction_def {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecPrimaryAction alg X xLoc ω t =
      bestResponseChoice (X t : Set (EuclideanSpace ℝ (Fin d)))
        (localRecQuery alg X xLoc ω t) := by rfl

theorem localRecList_def {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    (localRecList alg X xLoc ω t : Set (EuclideanSpace ℝ (Fin d))) =
      insert (localRecPrimaryAction alg X xLoc ω t)
        (localRecRandomSublist X H T ω t : Set (EuclideanSpace ℝ (Fin d))) := by
  dsimp [localRecList]; classical simp

theorem localRecFeedback_def {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecFeedback alg X xLoc ω t =
      xLoc (localRecHistory alg X xLoc ω t) (localRecList alg X xLoc ω t) := by rfl

/-- The local interaction history before round `t` has length `t`. -/
theorem localRecHistory_length {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    (localRecHistory alg X xLoc ω t).length = t := by
  induction t with | zero => rfl | succ t ih => simp [ih]

/-- The primary recommended action `localRecPrimaryAction` always belongs to `localRecList`. -/
theorem localRecPrimaryAction_mem_localRecList {H T : ℕ}
    (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecPrimaryAction alg X xLoc ω t ∈ localRecList alg X xLoc ω t := by
  dsimp [localRecList]; classical exact Finset.mem_insert_self _ _

/-- Every element of `localRecRandomSublist` belongs to `localRecList`. -/
theorem localRecRandomSublist_subset_localRecList {H T : ℕ}
    (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    localRecRandomSublist X H T ω t ⊆ localRecList alg X xLoc ω t := by
  dsimp [localRecList]; classical exact Finset.subset_insert _ _

/-- The offered list `localRecList` is always nonempty. -/
theorem localRecList_nonempty {H T : ℕ} (ω : LocalContextualSampleSpace X H T) (t : ℕ) :
    (localRecList alg X xLoc ω t).Nonempty :=
  ⟨localRecPrimaryAction alg X xLoc ω t, localRecPrimaryAction_mem_localRecList alg X xLoc ω t⟩

/-- Whenever `(X t).Nonempty` and `t < T`, `localRecList` is a subset of `X t`. -/
theorem localRecList_subset {H T : ℕ} (ω : LocalContextualSampleSpace X H T)
    {t : ℕ} (ht : t < T) (hXne : (X t).Nonempty) :
    localRecList alg X xLoc ω t ⊆ X t := by
  have hx : localRecPrimaryAction alg X xLoc ω t ∈ X t :=
    (mem_bestResponseSet_iff.mp (bestResponseChoice_mem (X t).finite_toSet.isCompact hXne
      (localRecQuery alg X xLoc ω t))).1
  dsimp [localRecList]; classical exact Finset.insert_subset hx (localRecRandomSublist_subset ω ht)

/-- List-size bound (`thm:reduction-local`): for every `2 ≤ H`, every sample `ω`, and every
round `t < T`, `(localRecList alg X xLoc ω t).card ≤ H`. -/
theorem localRecList_card_le {H T : ℕ} (hH2 : 2 ≤ H)
    (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : t < T) :
    (localRecList alg X xLoc ω t).card ≤ H := by
  have hsub : (localRecRandomSublist X H T ω t).card ≤ H - 1 := by
    rw [localRecRandomSublist_card ω ht]; exact Nat.min_le_left _ _
  have hcard : (localRecList alg X xLoc ω t).card ≤ (localRecRandomSublist X H T ω t).card + 1 := by
    dsimp [localRecList]; classical exact Finset.card_insert_le _ _
  omega

/-- The primary action at round `t` depends only on the random sublists at rounds `k < t`. -/
theorem localRecPrimaryAction_eq_of_sublist_eq {H T : ℕ}
    {ω₁ ω₂ : LocalContextualSampleSpace X H T} {t : ℕ}
    (hsub : ∀ k < t, localRecRandomSublist X H T ω₁ k = localRecRandomSublist X H T ω₂ k) :
    localRecPrimaryAction alg X xLoc ω₁ t = localRecPrimaryAction alg X xLoc ω₂ t := by
  have hst : ∀ k ≤ t,
      localReductionState alg X xLoc ω₁ k = localReductionState alg X xLoc ω₂ k := by
    intro k; induction k with
    | zero => exact fun _ ↦ rfl
    | succ k ih =>
      intro hk
      dsimp [localReductionState]
      rw [ih (Nat.le_of_succ_le hk), hsub k (Nat.lt_of_succ_le hk)]
  rw [localRecPrimaryAction_def, localRecPrimaryAction_def, localRecQuery_def, localRecQuery_def]
  dsimp [localRecCPHistory]
  rw [hst t le_rfl]

end Trajectory

/-- Single-round local feedback inequality (`contextual-search-not-worse.tex:54-64`):
for `x ∈ bestResponseSet X p`, `L' ⊆ X`, `L = insert x L'`, and valid local feedback `xLoc` on
`L`, `⟪xLoc - x, wStar - p⟫_ℝ ≥ max ⟪x' - x, wStar⟫_ℝ 0` for every `x' ∈ L'`, and when
`xLoc ≠ x` and `X ⊆ unitBall d`, `v = ‖xLoc - x‖⁻¹ • (xLoc - x)` lies on `unitSphere d` and
satisfies `⟪xLoc - x, wStar - p⟫_ℝ ≤ 2 * ⟪wStar - p, v⟫_ℝ`. -/
theorem local_reduction_round_ineq {d : ℕ}
    {X L' : Set (EuclideanSpace ℝ (Fin d))}
    {wStar p x xLoc : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ bestResponseSet X p)
    (hfb : IsValidLocalFeedback X (insert x L') wStar xLoc) :
    0 ≤ ⟪xLoc - x, wStar⟫_ℝ ∧
    ⟪xLoc - x, wStar⟫_ℝ ≤ ⟪xLoc - x, wStar - p⟫_ℝ ∧
    (∀ x' ∈ L', max ⟪x' - x, wStar⟫_ℝ 0 ≤ ⟪xLoc - x, wStar - p⟫_ℝ) ∧
    (X ⊆ unitBall d → xLoc ≠ x →
      let v := ‖xLoc - x‖⁻¹ • (xLoc - x)
      v ∈ unitSphere d ∧ 0 ≤ ⟪wStar - p, v⟫_ℝ ∧
        ⟪xLoc - x, wStar - p⟫_ℝ ≤ 2 * ⟪wStar - p, v⟫_ℝ) := by
  obtain ⟨hxX, hxMax⟩ := mem_bestResponseSet_iff.mp hx
  obtain ⟨hxLocX, hxLocMax⟩ := isValidLocalFeedback_iff.mp hfb
  have hw_nonneg : 0 ≤ ⟪xLoc - x, wStar⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]; exact hxLocMax x (mem_insert x L')
  have hp_nonneg : 0 ≤ ⟪x - xLoc, p⟫_ℝ := by
    rw [inner_sub_left, sub_nonneg]; exact hxMax xLoc hxLocX
  have hshift : ⟪xLoc - x, wStar⟫_ℝ ≤ ⟪xLoc - x, wStar - p⟫_ℝ := by
    have hsplit : ⟪xLoc - x, wStar - p⟫_ℝ = ⟪xLoc - x, wStar⟫_ℝ + ⟪x - xLoc, p⟫_ℝ := by
      rw [inner_sub_right, show x - xLoc = -(xLoc - x) by abel, inner_neg_left]; ring
    linarith
  have hmax : ∀ x' ∈ L', max ⟪x' - x, wStar⟫_ℝ 0 ≤ ⟪xLoc - x, wStar - p⟫_ℝ := by
    intro x' hx'; refine max_le ?_ (le_trans hw_nonneg hshift)
    have hle : ⟪x' - x, wStar⟫_ℝ ≤ ⟪xLoc - x, wStar⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left]; linarith [hxLocMax x' (mem_insert_of_mem x hx')]
    exact le_trans hle hshift
  refine ⟨hw_nonneg, hshift, hmax, fun hXsub hne ↦ ?_⟩; intro v
  have hnorm_pos : 0 < ‖xLoc - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hv_sphere : v ∈ unitSphere d := by
    rw [mem_unitSphere_iff]; dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
  have hv_inner : ⟪wStar - p, v⟫_ℝ = ‖xLoc - x‖⁻¹ * ⟪xLoc - x, wStar - p⟫_ℝ := by
    dsimp [v]; rw [real_inner_smul_right, real_inner_comm (wStar - p) (xLoc - x)]
  have hv_nonneg : 0 ≤ ⟪wStar - p, v⟫_ℝ :=
    (hv_inner ▸ mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (le_trans hw_nonneg hshift))
  have hmul : ⟪xLoc - x, wStar - p⟫_ℝ ≤ ‖xLoc - x‖ * ⟪wStar - p, v⟫_ℝ := by
    rw [hv_inner, ← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul]
  exact ⟨hv_sphere, hv_nonneg, le_trans hmul (mul_le_mul_of_nonneg_right
    (norm_sub_le_two_of_mem_unitBall (hXsub hxLocX) (hXsub hxX)) hv_nonneg)⟩

end LocalTrajectoryDefs

/-! ### 2. Pathwise reduction oracle and active-round replay bound -/

section PathwiseReduction

private abbrev CPAlg (d : ℕ) := List (Vec d × Vec d) → Vec d
private abbrev LocFb (d : ℕ) := List (Finset (Vec d) × Vec d) → Finset (Vec d) → Vec d

private noncomputable def firstActiveAux {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) : ℕ → ℕ → ℕ
  | 0, _ => T
  | k + 1, t => by
    classical
    exact if localRecFeedback alg X xLoc ω t = localRecPrimaryAction alg X xLoc ω t then
      firstActiveAux alg X xLoc ω k (t + 1) else t

private noncomputable def firstActiveLocalRound {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (t : ℕ) : ℕ :=
  firstActiveAux alg X xLoc ω (T - t) t

private lemma firstActiveLocalRound_of_lt {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : t < T) :
    firstActiveLocalRound alg X xLoc ω t = by
      classical
      exact if localRecFeedback alg X xLoc ω t = localRecPrimaryAction alg X xLoc ω t then
        firstActiveLocalRound alg X xLoc ω (t + 1) else t := by
  rw [firstActiveLocalRound, show T - t = (T - (t + 1)) + 1 by omega, firstActiveAux]; rfl

private lemma firstActiveLocalRound_of_ge {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) {t : ℕ} (ht : T ≤ t) :
    firstActiveLocalRound alg X xLoc ω t = T := by
  rw [firstActiveLocalRound, show T - t = 0 by omega, firstActiveAux]

private noncomputable def localRoundAfterHistory {d H T : ℕ} (alg : CPAlg d)
    (X : ℕ → Finset (Vec d)) (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T)
    (hist : List (Vec d × Vec d)) : ℕ :=
  hist.foldl (fun s _ ↦ min T (firstActiveLocalRound alg X xLoc ω s + 1)) 0

private lemma le_firstActiveLocalRound {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (t : ℕ) (ht : t ≤ T) :
    t ≤ firstActiveLocalRound alg X xLoc ω t := by
  induction h : T - t generalizing t with
  | zero => rw [firstActiveLocalRound_of_ge alg X xLoc ω (by omega)]; exact ht
  | succ n ih =>
    rw [firstActiveLocalRound_of_lt alg X xLoc ω (by omega)]; split_ifs
    · have := ih (t + 1) (by omega) (by omega); omega
    · exact le_rfl

private lemma firstActiveLocalRound_le {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (t : ℕ) (ht : t ≤ T) :
    firstActiveLocalRound alg X xLoc ω t ≤ T := by
  induction h : T - t generalizing t with
  | zero => rw [firstActiveLocalRound_of_ge alg X xLoc ω (by omega)]
  | succ n ih =>
    rw [firstActiveLocalRound_of_lt alg X xLoc ω (by omega)]; split_ifs
    · exact ih (t + 1) (by omega) (by omega)
    · omega

private lemma eq_of_lt_firstActiveLocalRound {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (t s : ℕ) (hts : t ≤ s)
    (hs : s < firstActiveLocalRound alg X xLoc ω t) :
    localRecFeedback alg X xLoc ω s = localRecPrimaryAction alg X xLoc ω s := by
  induction h : T - t generalizing t s with
  | zero => rw [firstActiveLocalRound_of_ge alg X xLoc ω (by omega)] at hs; omega
  | succ n ih =>
    rw [firstActiveLocalRound_of_lt alg X xLoc ω (by omega)] at hs; split_ifs at hs with heq
    · rcases eq_or_lt_of_le hts with rfl | hlt_s; · exact heq
      · exact ih (t + 1) s (Nat.succ_le_of_lt hlt_s) hs (by omega)
    · omega

private lemma ne_firstActiveLocalRound {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (t : ℕ)
    (hlt : firstActiveLocalRound alg X xLoc ω t < T) :
    localRecFeedback alg X xLoc ω (firstActiveLocalRound alg X xLoc ω t) ≠
      localRecPrimaryAction alg X xLoc ω (firstActiveLocalRound alg X xLoc ω t) := by
  induction h : T - t generalizing t with
  | zero => rw [firstActiveLocalRound_of_ge alg X xLoc ω (by omega)] at hlt; omega
  | succ n ih =>
    rw [firstActiveLocalRound_of_lt alg X xLoc ω (by omega)] at hlt ⊢; split_ifs at hlt ⊢ with heq
    · exact ih (t + 1) hlt (by omega)
    · exact heq

private lemma localRoundAfterHistory_le {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) (hist : List (Vec d × Vec d)) :
    localRoundAfterHistory alg X xLoc ω hist ≤ T := by
  suffices h : ∀ t ≤ T,
      hist.foldl (fun s _ ↦ min T (firstActiveLocalRound alg X xLoc ω s + 1)) t ≤ T from
    h 0 (Nat.zero_le T)
  induction hist with
  | nil => exact fun _ ht ↦ ht
  | cons _ _ ih => exact fun _ _ ↦ ih _ (Nat.min_le_left _ _)

private lemma localRoundAfterHistory_append_singleton {d H T : ℕ} (alg : CPAlg d)
    (X : ℕ → Finset (Vec d)) (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T)
    (hist : List (Vec d × Vec d)) (p v : Vec d) :
    localRoundAfterHistory alg X xLoc ω (hist ++ [(p, v)]) =
      min T (firstActiveLocalRound alg X xLoc ω
        (localRoundAfterHistory alg X xLoc ω hist) + 1) := by
  simp [localRoundAfterHistory, List.foldl_append]

/-- Adaptive separation oracle induced by local contextual recommendation feedback along sample
trajectory `ω`. -/
noncomputable def localReductionOracle {d H T : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : LocalContextualSampleSpace X H T)
    (wStar u₀ : EuclideanSpace ℝ (Fin d))
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := by
  classical
  exact
    let s := firstActiveLocalRound alg X xLoc ω (localRoundAfterHistory alg X xLoc ω hist)
    if s < T then
      let x := bestResponseChoice (X s : Set (Vec d)) p
      let fb := xLoc (localRecHistory alg X xLoc ω s) (insert x (localRecRandomSublist X H T ω s))
      if fb ≠ x then ‖fb - x‖⁻¹ • (fb - x) else weakOracleResponse wStar u₀ p
    else weakOracleResponse wStar u₀ p

/-- `localReductionOracle` is a valid adaptive strong separation oracle on `unitBall d`. -/
theorem localReductionOracle_valid {d H T : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : LocalContextualSampleSpace X H T)
    {wStar u₀ : EuclideanSpace ℝ (Fin d)} (hXne : ∀ t < T, (X t).Nonempty)
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) (hu₀ : u₀ ∈ unitSphere d)
    (hist : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    IsValidStrongOracle wStar (localReductionOracle alg X xLoc ω wStar u₀ hist) := by
  classical
  refine isValidStrongOracle_iff.mpr fun p _ ↦ ?_
  simp only [localReductionOracle]; split_ifs with hs hne
  · set s := firstActiveLocalRound alg X xLoc ω (localRoundAfterHistory alg X xLoc ω hist)
    set x := bestResponseChoice (X s : Set (Vec d)) p
    let L : Finset (Vec d) := insert x (localRecRandomSublist X H T ω s)
    have hx := bestResponseChoice_mem (X s).finite_toSet.isCompact (hXne s hs) p
    have hLsub : (L : Set (Vec d)) ⊆ (X s : Set _) := by
      intro y hy; dsimp [L] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'; · exact (mem_bestResponseSet_iff.mp hx).1
      · exact localRecRandomSublist_subset ω hs hy'
    have hfb := hxLoc s hs (localRecHistory alg X xLoc ω s) L
      (localRecHistory_length alg X xLoc ω s) hLsub ⟨x, Finset.mem_insert_self _ _⟩
    rw [show (L : Set (Vec d)) = insert x (localRecRandomSublist X H T ω s : Set (Vec d)) by
      dsimp [L]; simp] at hfb
    have hround := local_reduction_round_ineq hx hfb
    have hnorm_pos : 0 < ‖xLoc (localRecHistory alg X xLoc ω s) L - x‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨?_, ?_⟩
    · rw [mem_unitSphere_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
        inv_mul_cancel₀ hnorm_pos.ne']
    · rw [real_inner_smul_right, real_inner_comm]
      exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (le_trans hround.1 hround.2.1)
  · exact ⟨weakOracleResponse_mem_sphere hu₀, weakOracleResponse_nonneg_inner wStar u₀ p⟩
  · exact ⟨weakOracleResponse_mem_sphere hu₀, weakOracleResponse_nonneg_inner wStar u₀ p⟩

private lemma localRecCPHistory_const_of_eq {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) {s₀ s : ℕ} (hs₀ : s₀ ≤ s)
    (heq : ∀ r, s₀ ≤ r → r < s →
      localRecFeedback alg X xLoc ω r = localRecPrimaryAction alg X xLoc ω r) :
    localRecCPHistory alg X xLoc ω s = localRecCPHistory alg X xLoc ω s₀ := by
  induction s with
  | zero => obtain rfl : s₀ = 0 := Nat.eq_zero_of_le_zero hs₀; rfl
  | succ s ih =>
    rcases eq_or_lt_of_le hs₀ with rfl | hlt; · rfl
    · have hs₀' : s₀ ≤ s := Nat.le_of_lt_succ hlt; classical
      rw [localRecCPHistory_succ]; split_ifs with hcond
      · exact ih hs₀' fun r hr₁ hr₂ ↦ heq r hr₁ (Nat.lt_succ_of_lt hr₂)
      · exact absurd (heq s hs₀' (Nat.lt_succ_self s)) hcond

private lemma sum_local_range_split {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.range b, f i =
      (∑ i ∈ Finset.range a, f i) + ∑ j ∈ Finset.range (b - a), f (a + j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; rw [Nat.add_sub_cancel_left]
  induction m with | zero => simp | succ m ih =>
    rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ,
      ih (Nat.le_add_right a m), add_assoc]

private lemma localRecFeedback_isValid {d H T : ℕ} (alg : CPAlg d) (X : ℕ → Finset (Vec d))
    (xLoc : LocFb d) (ω : LocalContextualSampleSpace X H T) {wStar : Vec d}
    (hXne : ∀ t < T, (X t).Nonempty) (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T)
    {s : ℕ} (hs : s < T) :
    IsValidLocalFeedback (X s : Set (Vec d))
      (insert (localRecPrimaryAction alg X xLoc ω s) (localRecRandomSublist X H T ω s : Set _))
      wStar (localRecFeedback alg X xLoc ω s) := by
  rw [← localRecList_def]
  exact hxLoc s hs (localRecHistory alg X xLoc ω s) (localRecList alg X xLoc ω s)
    (localRecHistory_length alg X xLoc ω s)
    (fun y hy ↦ localRecList_subset alg X xLoc ω hs (hXne s hs) hy)
    (localRecList_nonempty alg X xLoc ω s)

/-- Pathwise active-round replay inequality: for every sample `ω`, the sum of indicator losses over
rounds where `xStar t ∈ localRecRandomSublist X H T ω t` is at most twice the cutting-plane
regret of `alg` against `localReductionOracle` on a prefix `T' ≤ T`. -/
theorem local_pathwise_reduction_bound {d H T : ℕ}
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    (X : ℕ → Finset (EuclideanSpace ℝ (Fin d)))
    (xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (ω : LocalContextualSampleSpace X H T)
    {wStar u₀ : EuclideanSpace ℝ (Fin d)} (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) :
    let oracle := localReductionOracle alg X xLoc ω wStar u₀
    ∃ T' ≤ T,
      (∑ t ∈ Finset.range T,
        if xStar t ∈ localRecRandomSublist X H T ω t then
          ⟪xStar t - localRecPrimaryAction alg X xLoc ω t, wStar⟫_ℝ else 0) ≤
        2 * cuttingPlaneRegret wStar
          (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
          (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
            (alg (cuttingPlaneHistory alg oracle k))) T' := by
  intro oracle; classical
  let H_cp := cuttingPlaneHistory alg oracle
  let pos (k : ℕ) := localRoundAfterHistory alg X xLoc ω (H_cp k)
  let ind (s : ℕ) := if xStar s ∈ localRecRandomSublist X H T ω s then
    ⟪xStar s - localRecPrimaryAction alg X xLoc ω s, wStar⟫_ℝ else 0
  let indSum (t : ℕ) := ∑ s ∈ Finset.range t, ind s
  have hzero : ∀ s₀ s, s ≤ T →
      (∀ r, s₀ ≤ r → r < s →
        localRecFeedback alg X xLoc ω r = localRecPrimaryAction alg X xLoc ω r) →
      ∑ j ∈ Finset.range (s - s₀), ind (s₀ + j) = 0 := by
    intro s₀ s hsT heq; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjs : s₀ + j < s := by have := Finset.mem_range.mp hj; omega
    have hr_lt : s₀ + j < T := lt_of_lt_of_le hjs hsT
    dsimp [ind]; split_ifs with hmem
    · have hx := bestResponseChoice_mem (X (s₀ + j)).finite_toSet.isCompact (hXne _ hr_lt)
        (localRecQuery alg X xLoc ω (s₀ + j))
      have hle := (local_reduction_round_ineq hx
        (localRecFeedback_isValid alg X xLoc ω hXne hxLoc hr_lt)).2.2.1 _ hmem
      rw [← localRecPrimaryAction_def, heq (s₀ + j) (Nat.le_add_right s₀ j) hjs,
        sub_self, inner_zero_left] at hle
      have hnonneg :
          0 ≤ ⟪xStar (s₀ + j) - localRecPrimaryAction alg X xLoc ω (s₀ + j), wStar⟫_ℝ := by
        rw [inner_sub_left, sub_nonneg]
        exact (mem_bestResponseSet_iff.mp (hxStar _ hr_lt)).2 _ (mem_bestResponseSet_iff.mp hx).1
      linarith [le_max_left
        ⟪xStar (s₀ + j) - localRecPrimaryAction alg X xLoc ω (s₀ + j), wStar⟫_ℝ 0]
    · rfl
  have hprefix : ∀ k, (∀ j < k, firstActiveLocalRound alg X xLoc ω (pos j) < T) →
      k ≤ pos k ∧ localRecCPHistory alg X xLoc ω (pos k) = H_cp k ∧
      indSum (pos k) ≤ 2 * cuttingPlaneRegret wStar
        (fun j ↦ alg (H_cp j)) (fun j ↦ oracle (H_cp j) (alg (H_cp j))) k := by
    intro k; induction k with
    | zero =>
      intro _; have hH0 : H_cp 0 = [] := cuttingPlaneHistory_zero alg oracle
      have hpos0 : pos 0 = 0 := by dsimp [pos]; rw [hH0]; rfl
      exact ⟨Nat.zero_le _, by rw [hpos0, hH0, localRecCPHistory_zero],
        by rw [hpos0, cuttingPlaneRegret_def]; simp [indSum]⟩
    | succ k ih =>
      intro hact; obtain ⟨hk_le, hhist_k, hreg_k⟩ := ih fun j hj ↦ hact j (Nat.lt_succ_of_lt hj)
      have hact_lt := hact k (Nat.lt_succ_self k)
      set s_act := firstActiveLocalRound alg X xLoc ω (pos k)
      have hpos_le_act : pos k ≤ s_act :=
        le_firstActiveLocalRound alg X xLoc ω _ (localRoundAfterHistory_le alg X xLoc ω (H_cp k))
      have hpos_succ : pos (k + 1) = s_act + 1 := by
        dsimp [pos, H_cp]; rw [cuttingPlaneHistory_succ, localRoundAfterHistory_append_singleton]
        exact min_eq_right (Nat.succ_le_of_lt hact_lt)
      have heq_on : ∀ r, pos k ≤ r → r < s_act →
          localRecFeedback alg X xLoc ω r = localRecPrimaryAction alg X xLoc ω r :=
        fun r hr₁ hr₂ ↦ eq_of_lt_firstActiveLocalRound alg X xLoc ω _ _ hr₁ hr₂
      have hhist_act : localRecCPHistory alg X xLoc ω s_act = H_cp k := by
        rw [← hhist_k]; exact localRecCPHistory_const_of_eq alg X xLoc ω hpos_le_act heq_on
      have hq_act : localRecQuery alg X xLoc ω s_act = alg (H_cp k) := by
        rw [localRecQuery_def, hhist_act]
      have hx_act : localRecPrimaryAction alg X xLoc ω s_act =
          bestResponseChoice (X s_act : Set (Vec d)) (alg (H_cp k)) := by
        rw [localRecPrimaryAction_def, hq_act]
      have hne_s := ne_firstActiveLocalRound alg X xLoc ω _ hact_lt
      have horacle_k : oracle (H_cp k) (alg (H_cp k)) =
          ‖localRecFeedback alg X xLoc ω s_act - localRecPrimaryAction alg X xLoc ω s_act‖⁻¹ •
            (localRecFeedback alg X xLoc ω s_act - localRecPrimaryAction alg X xLoc ω s_act) := by
        have hfb_eq : xLoc (localRecHistory alg X xLoc ω s_act)
            (insert (bestResponseChoice (X s_act : Set (Vec d)) (alg (H_cp k)))
              (localRecRandomSublist X H T ω s_act)) =
            localRecFeedback alg X xLoc ω s_act := by
          rw [show insert (bestResponseChoice (X s_act : Set (Vec d)) (alg (H_cp k)))
            (localRecRandomSublist X H T ω s_act) = localRecList alg X xLoc ω s_act by
              ext y; dsimp [localRecList]; simp [hx_act]]; rfl
        dsimp [oracle, localReductionOracle]; split_ifs with h2 h1
        · rw [hfb_eq, ← hx_act] at h1; exact absurd h1 hne_s
        · rw [hfb_eq, ← hx_act]
        · exact absurd hact_lt h2
        · exact absurd hact_lt h2
      have hhist_succ : localRecCPHistory alg X xLoc ω (pos (k + 1)) = H_cp (k + 1) := by
        dsimp [H_cp]; rw [cuttingPlaneHistory_succ, hpos_succ, localRecCPHistory_succ]
        split_ifs with hcond; exacts [absurd hcond hne_s, by rw [hhist_act, hq_act, horacle_k]]
      have hstep_bound : ind s_act ≤
          2 * ⟪wStar - alg (H_cp k), oracle (H_cp k) (alg (H_cp k))⟫_ℝ := by
        have hx := bestResponseChoice_mem (X s_act).finite_toSet.isCompact (hXne _ hact_lt)
          (localRecQuery alg X xLoc ω s_act)
        have hround := local_reduction_round_ineq hx
          (localRecFeedback_isValid alg X xLoc ω hXne hxLoc hact_lt)
        have hind_le : ind s_act ≤
            ⟪localRecFeedback alg X xLoc ω s_act - localRecPrimaryAction alg X xLoc ω s_act,
              wStar - localRecQuery alg X xLoc ω s_act⟫_ℝ := by
          dsimp [ind]; split_ifs with hmem
          exacts [le_trans (le_max_left _ _) (hround.2.2.1 _ hmem), le_trans hround.1 hround.2.1]
        have hstep := (hround.2.2.2 (hXsub _ hact_lt) hne_s).2.2
        rw [hq_act] at hind_le; rw [hq_act, ← hx_act] at hstep; rw [horacle_k]
        exact le_trans hind_le hstep
      have hreg_succ : indSum (pos (k + 1)) ≤ 2 * cuttingPlaneRegret wStar
          (fun j ↦ alg (H_cp j)) (fun j ↦ oracle (H_cp j) (alg (H_cp j))) (k + 1) := by
        rw [hpos_succ]; dsimp [indSum] at hreg_k ⊢
        rw [Finset.sum_range_succ, sum_local_range_split (f := ind) hpos_le_act,
          hzero _ _ hact_lt.le heq_on, add_zero, cuttingPlaneRegret_def, Finset.sum_range_succ,
          mul_add]
        rw [cuttingPlaneRegret_def] at hreg_k; linarith
      exact ⟨by omega, hhist_succ, hreg_succ⟩
  suffices hsuff : ∀ m k, k + m = T →
      (∀ j < k, firstActiveLocalRound alg X xLoc ω (pos j) < T) →
      ∃ T' ≤ T, indSum T ≤ 2 * cuttingPlaneRegret wStar
        (fun j ↦ alg (H_cp j)) (fun j ↦ oracle (H_cp j) (alg (H_cp j))) T' from
    hsuff T 0 (Nat.zero_add T) fun j hj ↦ absurd hj (Nat.not_lt_zero j)
  intro m; induction m with
  | zero =>
    intro k hk hact; obtain ⟨hk_le, _, hreg_k⟩ := hprefix k hact
    have hpos_eq : pos k = T :=
      le_antisymm (localRoundAfterHistory_le alg X xLoc ω (H_cp k)) (by omega)
    rw [hpos_eq] at hreg_k
    exact ⟨k, by omega, hreg_k⟩
  | succ m ih =>
    intro k hk hact
    by_cases hstep : firstActiveLocalRound alg X xLoc ω (pos k) < T
    · refine ih (k + 1) (by omega) fun j hj ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl; exacts [hact j hj', hstep]
    · obtain ⟨_, _, hreg_k⟩ := hprefix k hact
      have hpos_k_le : pos k ≤ T := localRoundAfterHistory_le alg X xLoc ω (H_cp k)
      have hact_eq : firstActiveLocalRound alg X xLoc ω (pos k) = T :=
        le_antisymm (firstActiveLocalRound_le alg X xLoc ω _ hpos_k_le) (Nat.not_lt.mp hstep)
      have hreg_T : indSum T = indSum (pos k) := by
        dsimp [indSum]; rw [sum_local_range_split (f := ind) hpos_k_le,
          hzero _ _ le_rfl (fun r hr₁ hr₂ ↦ eq_of_lt_firstActiveLocalRound alg X xLoc ω _ _ hr₁
            (lt_of_lt_of_eq hr₂ hact_eq.symm)), add_zero]
      exact ⟨k, by omega, hreg_T ▸ hreg_k⟩

end PathwiseReduction

end Papers.arxiv_2106_04819
