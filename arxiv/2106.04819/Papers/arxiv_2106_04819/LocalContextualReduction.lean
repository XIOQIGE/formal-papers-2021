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

public import Papers.arxiv_2106_04819.LocalContextualTrajectories
public import Papers.arxiv_2106_04819.JohnEllipsoidRegret
public import Papers.arxiv_2106_04819.ShiftedCentroidRegret

/-!
# Local Contextual Recommendation: Reduction and Upper Bounds

Formalization of the randomized reduction (`thm:reduction-local`) and `exp(O(d log d))` and
`O(d log T)` upper-bound corollaries (`cor:local-expdlod`, `cor:local-dlogt`, including both
abstract cutting-plane instantiations and concrete instantiations with `johnEllipsoidRule` and
`shiftedCentroidRule`) from `contextual-search-not-worse.tex:19-80` of Gollapudi, Guruganesh,
Kollias, Manurangsi, Paes Leme, and Schneider (`arXiv:2106.04819v1`).

## Main declarations

- `Papers.arxiv_2106_04819.reduction_to_cutting_plane_local`
- `Papers.arxiv_2106_04819.local_contextual_exp_d_log_d_of_cutting_plane`,
  `Papers.arxiv_2106_04819.local_contextual_d_log_t_of_cutting_plane`
- `Papers.arxiv_2106_04819.local_contextual_john_ellipsoid_regret`,
  `Papers.arxiv_2106_04819.local_contextual_shifted_centroid_regret`

## Source correspondence

- `contextual-search-not-worse.tex`:
  - `thm:reduction-local` (`contextual-search-not-worse.tex:19-80`):
    `reduction_to_cutting_plane_local`.
  - `cor:local-expdlod` (`contextual-search-not-worse.tex:25-27`):
    `local_contextual_exp_d_log_d_of_cutting_plane`, `local_contextual_john_ellipsoid_regret`.
  - `cor:local-dlogt` (`contextual-search-not-worse.tex:29-31`):
    `local_contextual_d_log_t_of_cutting_plane`, `local_contextual_shifted_centroid_regret`.

## Formalization Notes

- `contextual-search-not-worse.tex:62`: the intermediate
  inequality `⟪xLoc_t - x_t, wStar - p_t⟫_ℝ ≥ max_{x ∈ L_t} ⟪x - x_t, wStar - p_t⟫_ℝ` is
  bypassed via `local_reduction_round_ineq`.
-/

public section

namespace Papers.arxiv_2106_04819

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

section LocalExpectationReduction

private lemma powersetCard_filter_mem_card_mul {α : Type*} [DecidableEq α]
    (U : Finset α) (k : ℕ) {x₀ : α} (hx₀ : x₀ ∈ U) :
    ((U.powersetCard k).filter (fun S ↦ x₀ ∈ S)).card * U.card = k * (U.powersetCard k).card := by
  let F := U.powersetCard k
  have h1 : ∑ S ∈ F, ∑ y ∈ S, (1 : ℕ) = k * F.card := by
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun S hS ↦ (Finset.mem_powersetCard.mp hS).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ S ∈ F, ∑ y ∈ S, (1 : ℕ) = ∑ y ∈ U, (F.filter (fun S ↦ y ∈ S)).card := by
    have hrw : ∀ S ∈ F, ∑ y ∈ S, (1 : ℕ) = ∑ y ∈ U, (if y ∈ S then 1 else 0) := fun S hS ↦ by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1,
        Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hrw, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.card_filter _ _).symm
  have hsymm : ∀ y ∈ U, (F.filter (fun S ↦ y ∈ S)).card = (F.filter (fun S ↦ x₀ ∈ S)).card := by
    intro y hy; let σ : α ≃ α := Equiv.swap x₀ y
    let φ : Finset α ↪ Finset α := (Finset.mapEmbedding σ.toEmbedding).toEmbedding
    have hmaps : ∀ S ∈ F, φ S ∈ F := fun S hS ↦ by
      rw [Finset.mem_powersetCard] at hS ⊢; refine ⟨fun z hz ↦ ?_, by simp [φ, hS.2]⟩
      simp only [φ, σ, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
        Function.Embedding.coeFn_mk] at hz
      obtain ⟨w, hw, rfl⟩ := hz; have hwU : w ∈ U := hS.1 hw
      rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    refine Finset.card_bij (fun S _ ↦ φ S)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨hmaps S (Finset.mem_filter.mp hS).1,
        Finset.mem_map.mpr ⟨y, (Finset.mem_filter.mp hS).2, by simp [σ]⟩⟩)
      (fun _ _ _ _ hEq ↦ φ.injective hEq)
      (fun S' hS' ↦ ⟨φ S', Finset.mem_filter.mpr ⟨hmaps S' (Finset.mem_filter.mp hS').1,
        Finset.mem_map.mpr ⟨x₀, (Finset.mem_filter.mp hS').2, by simp [σ]⟩⟩, ?_⟩)
    ext z; simp only [φ, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; simpa [σ] using hu,
      fun hz ↦ ⟨σ z, ⟨z, hz, rfl⟩, by simp [σ]⟩⟩
  rw [h2, Finset.sum_congr rfl hsymm, Finset.sum_const, smul_eq_mul, mul_comm] at h1; exact h1

private lemma uniform_subset_inclusion_prob {α : Type*} [DecidableEq α] (U : Finset α)
    (hUne : U.Nonempty) {A H : ℕ} (hUA : U.card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {x₀ : α} (hx₀ : x₀ ∈ U) :
    (((H : ℝ) - 1) / (A : ℝ)) * (Fintype.card ↥(U.powersetCard (min (H - 1) U.card)) : ℝ) ≤
      ((Finset.univ.filter (fun S : ↥(U.powersetCard (min (H - 1) U.card)) ↦
        x₀ ∈ S.1)).card : ℝ) := by
  set k := min (H - 1) U.card; have hUpos : 0 < U.card := Finset.card_pos.mpr hUne
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (lt_of_lt_of_le hUpos hUA)
  have hUposR : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hUpos
  have hfiltCard : (Finset.univ.filter (fun S : ↥(U.powersetCard k) ↦
      x₀ ∈ S.1)).card = ((U.powersetCard k).filter (fun S ↦ x₀ ∈ S)).card :=
    Finset.card_bij (fun S _ ↦ S.1)
      (fun S hS ↦ Finset.mem_filter.mpr ⟨S.2, (Finset.mem_filter.mp hS).2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun S hS ↦ ⟨⟨S, (Finset.mem_filter.mp hS).1⟩, by simp [(Finset.mem_filter.mp hS).2], rfl⟩)
  have hcount : ((Finset.univ.filter (fun S : ↥(U.powersetCard k) ↦
      x₀ ∈ S.1)).card : ℝ) * (U.card : ℝ) = (k : ℝ) * (Fintype.card ↥(U.powersetCard k) : ℝ) := by
    rw [hfiltCard, Fintype.card_coe]; exact_mod_cast powersetCard_filter_mem_card_mul U k hx₀
  have hfrac : ((H : ℝ) - 1) / (A : ℝ) ≤ (k : ℝ) / (U.card : ℝ) := by
    by_cases hle : H - 1 ≤ U.card
    · rw [show (k : ℝ) = (H : ℝ) - 1 by
        rw [show k = H - 1 from min_eq_left hle, Nat.cast_sub (by omega), Nat.cast_one]]
      have hHnn : (0 : ℝ) ≤ (H : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
        linarith
      exact div_le_div_of_nonneg_left hHnn hUposR (by exact_mod_cast hUA)
    · rw [show (k : ℝ) = (U.card : ℝ) by
        rw [show k = U.card from min_eq_right (Nat.not_le.mp hle).le], div_self hUposR.ne',
        div_le_one hApos]
      have : (H : ℝ) ≤ (A : ℝ) := by exact_mod_cast hHA
      linarith
  calc (((H : ℝ) - 1) / (A : ℝ)) * (Fintype.card ↥(U.powersetCard k) : ℝ)
      ≤ ((k : ℝ) / (U.card : ℝ)) * (Fintype.card ↥(U.powersetCard k) : ℝ) :=
        mul_le_mul_of_nonneg_right hfrac (Nat.cast_nonneg _)
    _ = (((Finset.univ.filter (fun S : ↥(U.powersetCard k) ↦
          x₀ ∈ S.1)).card : ℝ) * (U.card : ℝ)) / (U.card : ℝ) := by rw [div_mul_eq_mul_div, hcount]
    _ = ((Finset.univ.filter (fun S : ↥(U.powersetCard k) ↦
          x₀ ∈ S.1)).card : ℝ) := mul_div_cancel_right₀ _ hUposR.ne'

private lemma round_expectation_indicator_ge {d H T A : ℕ}
    {wStar : Vec d} {X : ℕ → Finset (Vec d)}
    (hXne : ∀ t < T, (X t).Nonempty) (hXcard : ∀ t < T, (X t).card ≤ A)
    {xStar : ℕ → Vec d} (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    (alg : List (Vec d × Vec d) → Vec d)
    (xLoc : List (Finset (Vec d) × Vec d) → Finset (Vec d) → Vec d)
    (hH2 : 2 ≤ H) (hHA : H ≤ A) {t : ℕ} (ht : t < T) :
    (((H : ℝ) - 1) / (A : ℝ)) *
      uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
        ⟪xStar t - localRecPrimaryAction alg X xLoc ω t, wStar⟫_ℝ) ≤
      uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
        if xStar t ∈ localRecRandomSublist X H T ω t then
          ⟪xStar t - localRecPrimaryAction alg X xLoc ω t, wStar⟫_ℝ else 0) := by
  classical
  let i₀ : Fin T := ⟨t, ht⟩
  let SubT (i : Fin T) := ↥((X i.1).powersetCard (min (H - 1) (X i.1).card))
  let e := Equiv.piSplitAt i₀ SubT
  have hcard_eq : (Fintype.card (LocalContextualSampleSpace X H T) : ℝ) =
      (Fintype.card (SubT i₀) : ℝ) *
        (Fintype.card (∀ j : {j : Fin T // j ≠ i₀}, SubT j.1) : ℝ) := by
    exact_mod_cast (by rw [Fintype.card_congr e, Fintype.card_prod] :
      Fintype.card (LocalContextualSampleSpace X H T) = _)
  have hFiber_val : ∀ (S : SubT i₀) (r : ∀ j : {j : Fin T // j ≠ i₀}, SubT j.1),
      localRecRandomSublist X H T (e.symm (S, r)) t = S.1 := fun S r ↦ by
    rw [localRecRandomSublist_eq _ ht]
    change (e.symm (S, r) i₀).1 = S.1; simp [e]
  have hAct_indep : ∀ (S₁ S₂ : SubT i₀) (r : ∀ j : {j : Fin T // j ≠ i₀}, SubT j.1),
      localRecPrimaryAction alg X xLoc (e.symm (S₁, r)) t =
        localRecPrimaryAction alg X xLoc (e.symm (S₂, r)) t := by
    intro S₁ S₂ r
    refine localRecPrimaryAction_eq_of_sublist_eq alg X xLoc fun k hk ↦ ?_
    have hkT : k < T := lt_trans hk ht
    have hne : (⟨k, hkT⟩ : Fin T) ≠ i₀ := fun hEq ↦ by
      have := congr_arg Fin.val hEq; dsimp [i₀] at this; omega
    rw [localRecRandomSublist_eq _ hkT, localRecRandomSublist_eq _ hkT]
    exact congr_arg Subtype.val (by simp [e, Equiv.piSplitAt_symm_apply, hne])
  obtain ⟨S₀⟩ : Nonempty (SubT i₀) := by
    have hne := Finset.powersetCard_nonempty.mpr (Nat.min_le_right (H - 1) (X t).card)
    exact ⟨⟨hne.choose, hne.choose_spec⟩⟩
  let c (r : ∀ j : {j : Fin T // j ≠ i₀}, SubT j.1) : ℝ :=
    ⟪xStar t - localRecPrimaryAction alg X xLoc (e.symm (S₀, r)) t, wStar⟫_ℝ
  have hc_nonneg : ∀ r, 0 ≤ c r := fun r ↦ by
    dsimp [c]; rw [inner_sub_left, sub_nonneg, localRecPrimaryAction_def]
    exact (mem_bestResponseSet_iff.mp (hxStar t ht)).2 _
      (mem_bestResponseSet_iff.mp (bestResponseChoice_mem (X t).finite_toSet.isCompact
        (hXne t ht) _)).1
  have hprob := uniform_subset_inclusion_prob (X t) (hXne t ht) (hXcard t ht) hH2 hHA
    (mem_bestResponseSet_iff.mp (hxStar t ht)).1
  rw [uniformExpectation_def, uniformExpectation_def, hcard_eq,
    ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have hsumL : ∑ S : SubT i₀,
      ∑ r, ⟪xStar t - localRecPrimaryAction alg X xLoc (e.symm (S, r)) t, wStar⟫_ℝ =
      (Fintype.card (SubT i₀) : ℝ) * ∑ r, c r := by
    have h1 : ∀ S : SubT i₀,
        ∑ r, ⟪xStar t - localRecPrimaryAction alg X xLoc (e.symm (S, r)) t, wStar⟫_ℝ =
          ∑ r, c r := fun S ↦
      Finset.sum_congr rfl fun r _ ↦ by dsimp [c]; rw [hAct_indep S S₀ r]
    rw [Finset.sum_congr rfl fun S _ ↦ h1 S, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsumR : ∑ S : SubT i₀, ∑ r, (if xStar t ∈ localRecRandomSublist X H T (e.symm (S, r)) t then
        ⟪xStar t - localRecPrimaryAction alg X xLoc (e.symm (S, r)) t, wStar⟫_ℝ else 0) =
      ((Finset.univ.filter (fun S : SubT i₀ ↦ xStar t ∈ S.1)).card : ℝ) * ∑ r, c r := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun r _ ↦ ?_, ← Finset.mul_sum]
    have hterm : ∀ S : SubT i₀, (if xStar t ∈ localRecRandomSublist X H T (e.symm (S, r)) t then
        ⟪xStar t - localRecPrimaryAction alg X xLoc (e.symm (S, r)) t, wStar⟫_ℝ else 0) =
        if xStar t ∈ S.1 then c r else 0 := fun S ↦ by
      rw [hFiber_val S r]; split_ifs with h; · dsimp [c]; rw [hAct_indep S S₀ r]
      · rfl
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsumL, hsumR]
  calc (((H : ℝ) - 1) / (A : ℝ)) *
        (((Fintype.card _ : ℝ) * (Fintype.card _ : ℝ))⁻¹ * ((Fintype.card _ : ℝ) * ∑ r, c r))
      = ((Fintype.card _ : ℝ) * (Fintype.card _ : ℝ))⁻¹ *
          ((((H : ℝ) - 1) / (A : ℝ)) * (Fintype.card _ : ℝ) * ∑ r, c r) := by ring
    _ ≤ ((Fintype.card _ : ℝ) * (Fintype.card _ : ℝ))⁻¹ *
          (((Finset.univ.filter (fun S : SubT i₀ ↦ xStar t ∈ S.1)).card : ℝ) * ∑ r, c r) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hprob (Finset.sum_nonneg fun r _ ↦ hc_nonneg r))
          (by positivity)

private lemma subsingleton_local_regrets_zero {d H T : ℕ} (hd : d = 0)
    (wStar : Vec d) (xStar : ℕ → Vec d) (alg : List (Vec d × Vec d) → Vec d)
    (X : ℕ → Finset (Vec d)) (xLoc : List (Finset (Vec d) × Vec d) → Finset (Vec d) → Vec d)
    (ω : LocalContextualSampleSpace X H T) :
    contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T = 0 ∧
      localRecRegret wStar xStar (fun t ↦ (localRecList alg X xLoc ω t : Set (Vec d))) T = 0 := by
  subst hd; refine ⟨?_, ?_⟩
  · rw [contextualRecRegret_def]; exact Finset.sum_eq_zero fun t _ ↦ by
      rw [Subsingleton.elim (xStar t) (localRecPrimaryAction alg X xLoc ω t),
        sub_self, inner_zero_left]
  · rw [localRecRegret_def]; refine Finset.sum_eq_zero fun t _ ↦ ?_; rw [listRoundLoss_def]
    have hL : (localRecList alg X xLoc ω t : Set (Vec 0)) =
        {localRecPrimaryAction alg X xLoc ω t} := by
      ext y; refine ⟨fun _ ↦ Subsingleton.elim _ _, fun hy ↦ ?_⟩
      rw [Finset.mem_coe, Set.mem_singleton_iff.mp hy]
      exact localRecPrimaryAction_mem_localRecList alg X xLoc ω t
    rw [hL, image_singleton, csSup_singleton,
      Subsingleton.elim (xStar t) (localRecPrimaryAction alg X xLoc ω t), sub_self]

/-- Main local contextual recommendation reduction (`contextual-search-not-worse.tex:19-80`,
`thm:reduction-local`): if `(X t).Nonempty`, `(X t : Set _) ⊆ unitBall d`, and `(X t).card ≤ A`
for all `t < T` with `2 ≤ H` and `H ≤ A`, and `alg` is a deterministic cutting-plane query rule
with regret at most `ρ` (`0 ≤ ρ`) on every horizon `T' ≤ T` against every valid adaptive strong
separation oracle, then the randomized local contextual recommendation algorithm over
`LocalContextualSampleSpace X H T` outputs lists of size at most `H` and incurs expected regret
at most `(2 * ρ * A) / (H - 1)` (both against `localRecPrimaryAction` and against the best offered
action in `localRecList`). -/
theorem reduction_to_cutting_plane_local {d T A H : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    (hXcard : ∀ t < T, (X t).card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (halg_reg : ∀ T' ≤ T, ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      cuttingPlaneRegret wStar (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
          (alg (cuttingPlaneHistory alg oracle k))) T' ≤ ρ) :
    (∀ (ω : LocalContextualSampleSpace X H T) (t : ℕ), t < T →
      (localRecList alg X xLoc ω t).card ≤ H) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T) ≤
      (2 * ρ * (A : ℝ)) / ((H : ℝ) - 1) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      localRecRegret wStar xStar
        (fun t ↦ (localRecList alg X xLoc ω t : Set (EuclideanSpace ℝ (Fin d)))) T) ≤
      (2 * ρ * (A : ℝ)) / ((H : ℝ) - 1) := by
  refine ⟨fun ω t ht ↦ localRecList_card_le alg X xLoc hH2 ω ht, ?_⟩
  have hHsub_pos : (0 : ℝ) < (H : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
    linarith
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < H) hHA
  let Ω := LocalContextualSampleSpace X H T
  have hloc_le_prim : ∀ ω : Ω,
      localRecRegret wStar xStar (fun t ↦ (localRecList alg X xLoc ω t : Set (Vec d))) T ≤
      contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T := by
    intro ω; rw [localRecRegret_def, contextualRecRegret_def]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [listRoundLoss_def, inner_sub_left, real_inner_comm (xStar t) wStar]
    have hle : ⟪wStar, localRecPrimaryAction alg X xLoc ω t⟫_ℝ ≤
        sSup ((fun x ↦ ⟪wStar, x⟫_ℝ) '' (localRecList alg X xLoc ω t : Set (Vec d))) :=
      le_csSup ((localRecList alg X xLoc ω t).finite_toSet.image _).bddAbove
        ⟨_, localRecPrimaryAction_mem_localRecList alg X xLoc ω t, rfl⟩
    rw [real_inner_comm] at hle; linarith
  have hprim : uniformExpectation (fun ω : Ω ↦
      contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T) ≤
      (2 * ρ * (A : ℝ)) / ((H : ℝ) - 1) := by
    by_cases hd : d = 0
    · rw [uniformExpectation_def]
      simp only [(subsingleton_local_regrets_zero hd wStar xStar alg X xLoc _).1,
        Finset.sum_const_zero, mul_zero]; exact div_nonneg (by positivity) hHsub_pos.le
    · have hne_d : NeZero d := ⟨hd⟩; obtain ⟨u₀, hu₀⟩ := unitSphere_nonempty d
      let ind (ω : Ω) (t : ℕ) := if xStar t ∈ localRecRandomSublist X H T ω t then
        ⟪xStar t - localRecPrimaryAction alg X xLoc ω t, wStar⟫_ℝ else 0
      have hexp_path : uniformExpectation (fun ω : Ω ↦ ∑ t ∈ Finset.range T, ind ω t) ≤ 2 * ρ := by
        rw [uniformExpectation_def]
        have hsum_le : ∑ ω : Ω, ∑ t ∈ Finset.range T, ind ω t ≤ ∑ _ω : Ω, (2 * ρ) :=
          Finset.sum_le_sum fun ω _ ↦ by
            obtain ⟨T', hT', hbound⟩ :=
              local_pathwise_reduction_bound alg X xLoc ω (u₀ := u₀) hXne hXsub hxStar hxLoc
            have hor := halg_reg T' hT' (localReductionOracle alg X xLoc ω wStar u₀)
              (localReductionOracle_valid alg X xLoc ω hXne hxLoc hu₀)
            linarith
        have hcard_le : (Fintype.card Ω : ℝ)⁻¹ * (Fintype.card Ω : ℝ) ≤ 1 := by
          by_cases hc : Fintype.card Ω = 0; · simp [hc]
          · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc)]
        calc (Fintype.card Ω : ℝ)⁻¹ * ∑ ω : Ω, ∑ t ∈ Finset.range T, ind ω t
            ≤ (Fintype.card Ω : ℝ)⁻¹ * ∑ _ω : Ω, (2 * ρ) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
          _ ≤ 1 * (2 * ρ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
              exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
          _ = 2 * ρ := one_mul _
      have hratio : (((H : ℝ) - 1) / (A : ℝ)) *
          uniformExpectation (fun ω : Ω ↦
            contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T) ≤ 2 * ρ := by
        rw [show uniformExpectation (fun ω : Ω ↦
              contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T) =
            ∑ t ∈ Finset.range T, uniformExpectation (fun ω : Ω ↦
              ⟪xStar t - localRecPrimaryAction alg X xLoc ω t, wStar⟫_ℝ) by
          simp only [uniformExpectation_def, contextualRecRegret_def]
          rw [Finset.sum_comm, Finset.mul_sum], Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum fun t ht ↦ round_expectation_indicator_ge
          hXne hXcard hxStar alg xLoc hH2 hHA (Finset.mem_range.mp ht)) ?_
        rw [show ∑ t ∈ Finset.range T, uniformExpectation (fun ω : Ω ↦ ind ω t) =
            uniformExpectation (fun ω : Ω ↦ ∑ t ∈ Finset.range T, ind ω t) by
          simp only [uniformExpectation_def]; rw [Finset.sum_comm, Finset.mul_sum]]
        exact hexp_path
      have hcancel : ((A : ℝ) / ((H : ℝ) - 1)) * (((H : ℝ) - 1) / (A : ℝ)) = 1 := by
        field_simp [hA_pos.ne', hHsub_pos.ne']
      calc uniformExpectation (fun ω : Ω ↦
            contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T)
          = ((A : ℝ) / ((H : ℝ) - 1)) * ((((H : ℝ) - 1) / (A : ℝ)) *
              uniformExpectation (fun ω : Ω ↦
                contextualRecRegret wStar xStar (localRecPrimaryAction alg X xLoc ω) T)) := by
              rw [← mul_assoc, hcancel, one_mul]
        _ ≤ ((A : ℝ) / ((H : ℝ) - 1)) * (2 * ρ) :=
              mul_le_mul_of_nonneg_left hratio (div_nonneg hA_pos.le hHsub_pos.le)
        _ = (2 * ρ * (A : ℝ)) / ((H : ℝ) - 1) := by ring
  refine ⟨hprim, le_trans ?_ hprim⟩
  rw [uniformExpectation_def, uniformExpectation_def]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ω _ ↦ hloc_le_prim ω) (by positivity)

/-- Abstract `exp(O(d log d))` corollary (`contextual-search-not-worse.tex:25-27`,
`cor:local-expdlod`): instantiating `reduction_to_cutting_plane_local` with a cutting-plane query
rule incurring regret at most `C * exp(d log d)`. -/
theorem local_contextual_exp_d_log_d_of_cutting_plane {d T A H : ℕ}
    {wStar : EuclideanSpace ℝ (Fin d)} {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    (hXcard : ∀ t < T, (X t).card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) {C : ℝ} (hC : 0 ≤ C)
    (halg_reg : ∀ T' ≤ T, ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      cuttingPlaneRegret wStar (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
          (alg (cuttingPlaneHistory alg oracle k))) T' ≤
        C * Real.exp ((d : ℝ) * Real.log (d : ℝ))) :
    (∀ (ω : LocalContextualSampleSpace X H T) (t : ℕ), t < T →
      (localRecList alg X xLoc ω t).card ≤ H) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      localRecRegret wStar xStar
        (fun t ↦ (localRecList alg X xLoc ω t : Set (EuclideanSpace ℝ (Fin d)))) T) ≤
      (2 * (C * Real.exp ((d : ℝ) * Real.log (d : ℝ))) * (A : ℝ)) / ((H : ℝ) - 1) := by
  have hmain := reduction_to_cutting_plane_local hXne hXsub hXcard hH2 hHA hxStar alg hxLoc
    (mul_nonneg hC (Real.exp_pos _).le) halg_reg
  exact ⟨hmain.1, hmain.2.2⟩

/-- Abstract `O(d log T)` corollary (`contextual-search-not-worse.tex:29-31`, `cor:local-dlogt`):
instantiating `reduction_to_cutting_plane_local` with a cutting-plane query rule incurring regret at
most `C * d * log (2 * T)` (`1 ≤ T`). -/
theorem local_contextual_d_log_t_of_cutting_plane {d T A H : ℕ} (hT1 : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    (hXcard : ∀ t < T, (X t).card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    (alg : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d))
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) {C : ℝ} (hC : 0 ≤ C)
    (halg_reg : ∀ T' ≤ T, ∀ oracle, (∀ hist, IsValidStrongOracle wStar (oracle hist)) →
      cuttingPlaneRegret wStar (fun k ↦ alg (cuttingPlaneHistory alg oracle k))
        (fun k ↦ oracle (cuttingPlaneHistory alg oracle k)
          (alg (cuttingPlaneHistory alg oracle k))) T' ≤
        C * (d : ℝ) * Real.log (2 * (T : ℝ))) :
    (∀ (ω : LocalContextualSampleSpace X H T) (t : ℕ), t < T →
      (localRecList alg X xLoc ω t).card ≤ H) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      localRecRegret wStar xStar
        (fun t ↦ (localRecList alg X xLoc ω t : Set (EuclideanSpace ℝ (Fin d)))) T) ≤
      (2 * (C * (d : ℝ) * Real.log (2 * (T : ℝ))) * (A : ℝ)) / ((H : ℝ) - 1) := by
  have hlog : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by
    have hT' : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
    linarith)
  have hmain := reduction_to_cutting_plane_local hXne hXsub hXcard hH2 hHA hxStar alg hxLoc
    (mul_nonneg (mul_nonneg hC (Nat.cast_nonneg d)) hlog) halg_reg
  exact ⟨hmain.1, hmain.2.2⟩

/-- Concrete `exp(O(d log d))` local contextual recommendation algorithm (`cor:local-expdlod`,
`contextual-search-not-worse.tex:25-27`): running `reduction_to_cutting_plane_local` with
`johnEllipsoidRule d` yields list size at most `H` and expected regret at most
`(2 * (25000 * d ^ (2 * (d + 1))) * A) / (H - 1)`. -/
theorem local_contextual_john_ellipsoid_regret {d T A H : ℕ} (hd : 1 ≤ d)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    (hXcard : ∀ t < T, (X t).card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) :
    (∀ (ω : LocalContextualSampleSpace X H T) (t : ℕ), t < T →
      (localRecList (johnEllipsoidRule d) X xLoc ω t).card ≤ H) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      localRecRegret wStar xStar
        (fun t ↦ (localRecList (johnEllipsoidRule d) X xLoc ω t : Set (EuclideanSpace ℝ (Fin d))))
        T) ≤
      (2 * (25000 * (d : ℝ) ^ (2 * (d + 1))) * (A : ℝ)) / ((H : ℝ) - 1) := by
  have hmain := reduction_to_cutting_plane_local hXne hXsub hXcard hH2 hHA hxStar
    (johnEllipsoidRule d) hxLoc (ρ := 25000 * (d : ℝ) ^ (2 * (d + 1))) (by positivity)
    fun T' _ oracle horacle ↦ by
      have h := john_ellipsoid_rule_cutting_plane_regret hd hwStar oracle horacle T'
      have hq : cuttingPlaneQuery (johnEllipsoidRule d) oracle =
          fun k ↦ johnEllipsoidRule d (cuttingPlaneHistory (johnEllipsoidRule d) oracle k) :=
        funext fun k ↦ cuttingPlaneQuery_def _ _ k
      have hr : cuttingPlaneResponse (johnEllipsoidRule d) oracle =
          fun k ↦ oracle (cuttingPlaneHistory (johnEllipsoidRule d) oracle k)
            (johnEllipsoidRule d (cuttingPlaneHistory (johnEllipsoidRule d) oracle k)) :=
        funext fun k ↦ by rw [cuttingPlaneResponse_def, cuttingPlaneQuery_def]
      rwa [hq, hr] at h
  exact ⟨hmain.1, hmain.2.2⟩

/-- Concrete `O(d log T)` local contextual recommendation algorithm (`cor:local-dlogt`,
`contextual-search-not-worse.tex:29-31`): running `reduction_to_cutting_plane_local` with
`shiftedCentroidRule d T` yields list size at most `H` and expected regret at most
`(2 * (51 * d + (40 / log(10 / 9)) * (d * log(2 * T) + 1)) * A) / (H - 1)`. -/
theorem local_contextual_shifted_centroid_regret {d T A H : ℕ} (hd : 1 ≤ d) (hT : 1 ≤ T)
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ unitBall d)
    {X : ℕ → Finset (EuclideanSpace ℝ (Fin d))}
    (hXne : ∀ t < T, (X t).Nonempty)
    (hXsub : ∀ t < T, (X t : Set (EuclideanSpace ℝ (Fin d))) ⊆ unitBall d)
    (hXcard : ∀ t < T, (X t).card ≤ A) (hH2 : 2 ≤ H) (hHA : H ≤ A)
    {xStar : ℕ → EuclideanSpace ℝ (Fin d)}
    (hxStar : ∀ t < T, xStar t ∈ bestResponseSet (X t : Set _) wStar)
    {xLoc : List (Finset (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) →
      Finset (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    (hxLoc : IsValidAdaptiveLocalFeedback X wStar xLoc T) :
    let ρ := 51 * (d : ℝ) + (40 / Real.log (10 / 9)) * ((d : ℝ) * Real.log (2 * (T : ℝ)) + 1)
    (∀ (ω : LocalContextualSampleSpace X H T) (t : ℕ), t < T →
      (localRecList (shiftedCentroidRule d T) X xLoc ω t).card ≤ H) ∧
    uniformExpectation (fun ω : LocalContextualSampleSpace X H T ↦
      localRecRegret wStar xStar
        (fun t ↦
          (localRecList (shiftedCentroidRule d T) X xLoc ω t : Set (EuclideanSpace ℝ (Fin d))))
        T) ≤
      (2 * ρ * (A : ℝ)) / ((H : ℝ) - 1) := by
  intro ρ
  have hlog : 0 ≤ Real.log (2 * (T : ℝ)) := Real.log_nonneg (by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith)
  have hlog109 : 0 < Real.log (10 / 9 : ℝ) := Real.log_pos (by norm_num)
  have hpos : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hmain := reduction_to_cutting_plane_local hXne hXsub hXcard hH2 hHA hxStar
    (shiftedCentroidRule d T) hxLoc hpos fun T' hT' oracle horacle ↦ by
      have h := shifted_centroid_rule_cutting_plane_regret hd hT hwStar oracle horacle hT'
      have hq : cuttingPlaneQuery (shiftedCentroidRule d T) oracle =
          fun k ↦ shiftedCentroidRule d T
            (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k) :=
        funext fun k ↦ cuttingPlaneQuery_def _ _ k
      have hr : cuttingPlaneResponse (shiftedCentroidRule d T) oracle =
          fun k ↦ oracle (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k)
            (shiftedCentroidRule d T (cuttingPlaneHistory (shiftedCentroidRule d T) oracle k)) :=
        funext fun k ↦ by rw [cuttingPlaneResponse_def, cuttingPlaneQuery_def]
      rwa [hq, hr] at h
  exact ⟨hmain.1, hmain.2.2⟩

end LocalExpectationReduction

end Papers.arxiv_2106_04819
