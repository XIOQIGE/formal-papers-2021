module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. E. Beasley, "A discrete optimisation
   approach for target path planning whilst evading sensors", arXiv:2106.08826 (June 2021, rev.
   September 2021), https://arxiv.org/abs/2106.08826. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_08826.Movement

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Agent Action Time and Movement Restrictions

Formalization of the optional agent action restrictions from Section 6 of J. E. Beasley,
*A discrete optimisation approach for target path planning whilst evading sensors*
(`arXiv:2106.08826`, June 2021, rev. September 2021):

- **Time restrictions (Section 6.1)**: `SatisfiesKnockoutCooldown` and
  `SatisfiesConfusionCooldown`, bounding the total number of knockout or
  confusion initiations by each agent `a` within any rolling window `[t, t + Φ a]` (respectively
  `[t, t + Φc a]`) of consecutive positive time steps, together with exact binary inter-action
  spacing characterizations and parameter monotonicity.
- **Movement restrictions (Section 6.2)**: `SatisfiesKnockoutHold` and
  `SatisfiesConfusionHold`, forcing an agent `a` initiating a knockout or
  confusion action at a real vertex `v` at time `t ≥ 1` either to remain at `some v` or to exit
  to the absorbing vertex `none` throughout `[t, min (t + Ψ a) T]` (respectively
  `[t, min (t + Ψc a) T]`), together with exact movement-feasibility semantic characterizations,
  inactive-branch verification when `β a t = 0`, unique-vertex identification under
  `β a t ≤ 1 - x a t none`, and parameter monotonicity.

## Main declarations

- **Time restrictions**: `Papers.arxiv_2106_08826.SatisfiesKnockoutCooldown`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionCooldown`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutCooldown.mono`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutCooldown.eq_and_eq_or_lt_sub`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutCooldown.sum_vertex_le_one`,
  `Papers.arxiv_2106_08826.satisfiesKnockoutCooldown_iff_gap`,
  `Papers.arxiv_2106_08826.satisfiesKnockoutCooldown_iff_of_lt`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionCooldown.mono`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionCooldown.eq_or_lt_sub`,
  `Papers.arxiv_2106_08826.satisfiesConfusionCooldown_iff_gap`,
  `Papers.arxiv_2106_08826.satisfiesConfusionCooldown_iff_of_lt`.
- **Movement restrictions**: `Papers.arxiv_2106_08826.SatisfiesKnockoutHold`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutHold.mono`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutHold.eq_one_or_none_eq_one`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutHold.eq_one_of_none_eq_zero`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutHold.sum_eq_one`,
  `Papers.arxiv_2106_08826.SatisfiesKnockoutHold.eq_one_forall_le_of_none_eq_zero`,
  `Papers.arxiv_2106_08826.satisfiesKnockoutHold_iff_forall_eq_one`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.mono`,
  `Papers.arxiv_2106_08826.confusionHold_inactive_of_beta_eq_zero`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.eq_one_or_none_eq_one`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.eq_one_of_none_eq_zero`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.sum_eq_one`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.existsUnique_vertex_and_hold`,
  `Papers.arxiv_2106_08826.SatisfiesConfusionHold.eq_one_forall_le_of_none_eq_zero`,
  `Papers.arxiv_2106_08826.satisfiesConfusionHold_iff_forall_eq_one`.
- **Concrete witnesses**: `Papers.arxiv_2106_08826.pathGraph_three_restrictions_witness`,
  `Papers.arxiv_2106_08826.restrictions_sharpness_witnesses`.

## Source correspondence

Corresponds to Section 6 (`\label{sec6}`, lines 1652–1707) of `arXiv:2106.08826`:
- Section 6.1: `SatisfiesKnockoutCooldown` and
  `SatisfiesConfusionCooldown`.
- Section 6.2: `SatisfiesKnockoutHold` and
  `SatisfiesConfusionHold`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_08826

/-! ### Private helper lemmas for binary sums and time windows -/

section Helpers

private lemma sum_binary_eq_card_filter {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) :
    ∑ i ∈ s, f i = ((@Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s).card : ℝ) := by
  classical
  have hrew : ∑ i ∈ s, f i = ∑ i ∈ s, (if f i = 1 then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rcases hf i hi with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  rw [hrew, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_binary_le_one_iff {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, Optimization.IsBinary (f i)) :
    ∑ i ∈ s, f i ≤ 1 ↔ ∀ i ∈ s, ∀ j ∈ s, f i = 1 → f j = 1 → i = j := by
  classical
  rw [sum_binary_eq_card_filter s hf]
  let fs : Finset ι := @Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) s
  change (fs.card : ℝ) ≤ 1 ↔ _
  have hnat : (fs.card : ℝ) ≤ 1 ↔ fs.card ≤ 1 := by exact_mod_cast Iff.rfl
  rw [hnat, Finset.card_le_one]
  constructor
  · intro h i hi j hj hfi hfj
    have hiMem : i ∈ fs := Finset.mem_filter.mpr ⟨hi, hfi⟩
    have hjMem : j ∈ fs := Finset.mem_filter.mpr ⟨hj, hfj⟩
    exact h i hiMem j hjMem
  · intro h i hi j hj
    change i ∈ fs at hi
    change j ∈ fs at hj
    rw [Finset.mem_filter] at hi hj
    exact h i hi.1 j hj.1 hi.2 hj.2

private lemma existsUnique_of_sum_binary_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ i, Optimization.IsBinary (f i)) (hsum : ∑ i : ι, f i = 1) :
    ∃! i : ι, f i = 1 := by
  classical
  rw [sum_binary_eq_card_filter Finset.univ (fun i _ ↦ hf i)] at hsum
  have hcard : (@Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) Finset.univ).card = 1 := by
    exact_mod_cast hsum
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hiMem : i ∈ @Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) Finset.univ :=
    hi ▸ Finset.mem_singleton_self i
  rw [Finset.mem_filter] at hiMem
  refine ⟨i, hiMem.2, fun j hj ↦ ?_⟩
  have hjMem : j ∈ @Finset.filter ι (fun i ↦ f i = 1) (Classical.decPred _) Finset.univ :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  rw [hi, Finset.mem_singleton] at hjMem
  exact hjMem

private lemma exists_window_containing_pair {T d t₁ t₂ : ℕ}
    (hd : d < T) (ht₁ : 0 < t₁) (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) (hgap : t₂ - t₁ ≤ d) :
    ∃ t : ℕ, 1 ≤ t ∧ t + d ≤ T ∧ t ≤ t₁ ∧ t₂ ≤ t + d := by
  refine ⟨min t₁ (T - d), le_min ht₁ (by omega), ?_, min_le_left _ _, ?_⟩
  · have hmin : min t₁ (T - d) ≤ T - d := min_le_right _ _
    omega
  · by_cases hcase : t₁ ≤ T - d
    · rw [min_eq_left hcase]
      omega
    · rw [min_eq_right (le_of_not_ge hcase)]
      omega

private lemma eq_one_or_eq_one_of_one_le_add_binary {a b : ℝ}
    (ha : Optimization.IsBinary a) (hb : Optimization.IsBinary b) (hle : 1 ≤ a + b) :
    a = 1 ∨ b = 1 := by
  rcases ha with rfl | rfl
  · right
    exact hb.eq_one_of_ne_zero fun hb0 ↦ by linarith
  · left
    rfl

private lemma none_eq_one_of_le_of_isMovementFeasible {V α : Type*} [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {T : ℕ} {x : α → Fin (T + 1) → Option V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) {a : α} {s t : Fin (T + 1)} (hst : s ≤ t)
    (hs : x a s none = 1) : x a t none = 1 := by
  classical
  obtain ⟨pos, hwalk, rfl⟩ := isMovementFeasible_iff_exists_absorbingWalk.mp hfeas
  rw [indicatorOfWalk_eq_one_iff] at hs ⊢
  exact hwalk.eq_none_of_le hst hs

end Helpers

/-! ### Section 6.1: Time restrictions -/

section TimeRestrictions

variable {V α : Type*} {T : ℕ}

/-- Knockout time cooldown constraint: within every rolling window
`[t, t + Φ a] ⊆ [1, T]` (`1 ≤ t`, `t + Φ a ≤ T`), agent `a` initiates at most one knockout
action summed over all vertices `v : V` and times `τ ∈ [t, t + Φ a]`. -/
def SatisfiesKnockoutCooldown [Fintype V] (Φ : α → ℕ)
    (αVar : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∀ a (t : ℕ), 1 ≤ t → t + Φ a ≤ T →
    ∑ v : V,
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ a),
        αVar a τ v ≤ 1

lemma satisfiesKnockoutCooldown_def [Fintype V] (Φ : α → ℕ)
    (αVar : α → Fin (T + 1) → V → ℝ) :
    SatisfiesKnockoutCooldown Φ αVar =
      (∀ a (t : ℕ), 1 ≤ t → t + Φ a ≤ T →
        ∑ v : V,
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ a),
            αVar a τ v ≤ 1) := rfl

@[simp, grind =]
lemma satisfiesKnockoutCooldown_iff [Fintype V] {Φ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ} :
    SatisfiesKnockoutCooldown Φ αVar ↔
      ∀ a (t : ℕ), 1 ≤ t → t + Φ a ≤ T →
        ∑ v : V,
          ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ a),
            αVar a τ v ≤ 1 := Iff.rfl

/-- Confusion time cooldown constraint: within every rolling window
`[t, t + Φc a] ⊆ [1, T]` (`1 ≤ t`, `t + Φc a ≤ T`), agent `a` initiates at most one confusion
action over times `τ ∈ [t, t + Φc a]`. -/
def SatisfiesConfusionCooldown (Φc : α → ℕ) (β : α → Fin (T + 1) → ℝ) : Prop :=
  ∀ a (t : ℕ), 1 ≤ t → t + Φc a ≤ T →
    ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φc a), β a τ ≤ 1

lemma satisfiesConfusionCooldown_def (Φc : α → ℕ) (β : α → Fin (T + 1) → ℝ) :
    SatisfiesConfusionCooldown Φc β =
      (∀ a (t : ℕ), 1 ≤ t → t + Φc a ≤ T →
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φc a),
          β a τ ≤ 1) := rfl

@[simp, grind =]
lemma satisfiesConfusionCooldown_iff {Φc : α → ℕ} {β : α → Fin (T + 1) → ℝ} :
    SatisfiesConfusionCooldown Φc β ↔
      ∀ a (t : ℕ), 1 ≤ t → t + Φc a ≤ T →
        ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φc a),
          β a τ ≤ 1 := Iff.rfl

/-- Monotonicity of `SatisfiesKnockoutCooldown` in `Φ`: for nonnegative knockout variables and
`Φ₁ ≤ Φ₂ < T` (ensuring every `Φ₁`-window lies inside a valid `Φ₂`-window), larger cooldowns imply
smaller ones. -/
theorem SatisfiesKnockoutCooldown.mono [Fintype V] {Φ₁ Φ₂ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ}
    (hcd : SatisfiesKnockoutCooldown Φ₂ αVar) (hle : ∀ a, Φ₁ a ≤ Φ₂ a)
    (hPhi : ∀ a, Φ₂ a < T) (hnn : ∀ a τ v, 0 ≤ αVar a τ v) :
    SatisfiesKnockoutCooldown Φ₁ αVar := by
  intro a t ht₁ ht₂
  let t' : ℕ := min t (T - Φ₂ a)
  have ht'1 : 1 ≤ t' := le_min ht₁ (by have := hPhi a; omega)
  have ht'2 : t' + Φ₂ a ≤ T := by
    have hmin : t' ≤ T - Φ₂ a := min_le_right _ _
    have := hPhi a
    omega
  have ht'le : t' ≤ t := min_le_left _ _
  have ht_hi : t + Φ₁ a ≤ t' + Φ₂ a := by
    have hle_a := hle a
    by_cases hcase : t ≤ T - Φ₂ a
    · simp only [t', min_eq_left hcase]
      omega
    · have hge : T - Φ₂ a ≤ t := le_of_not_ge hcase
      have := hPhi a
      simp only [t', min_eq_right hge]
      omega
  have hsub : ∀ v : V,
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ₁ a),
        αVar a τ v ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin (T + 1) ↦ t' ≤ τ.val ∧ τ.val ≤ t' + Φ₂ a),
        αVar a τ v := by
    intro v
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ ?_) (fun τ _ _ ↦ hnn a τ v)
    rw [Finset.mem_filter] at hτ ⊢
    exact ⟨Finset.mem_univ τ, le_trans ht'le hτ.2.1, le_trans hτ.2.2 ht_hi⟩
  exact (Finset.sum_le_sum fun v _ ↦ hsub v).trans (hcd a t' ht'1 ht'2)

/-- Monotonicity of `SatisfiesConfusionCooldown` in `Φc`: for nonnegative confusion variables and
`Φc₁ ≤ Φc₂ < T`, larger cooldowns imply smaller ones. -/
theorem SatisfiesConfusionCooldown.mono {Φc₁ Φc₂ : α → ℕ} {β : α → Fin (T + 1) → ℝ}
    (hcd : SatisfiesConfusionCooldown Φc₂ β) (hle : ∀ a, Φc₁ a ≤ Φc₂ a)
    (hPhi : ∀ a, Φc₂ a < T) (hnn : ∀ a τ, 0 ≤ β a τ) :
    SatisfiesConfusionCooldown Φc₁ β := by
  intro a t ht₁ ht₂
  let t' : ℕ := min t (T - Φc₂ a)
  have ht'1 : 1 ≤ t' := le_min ht₁ (by have := hPhi a; omega)
  have ht'2 : t' + Φc₂ a ≤ T := by
    have hmin : t' ≤ T - Φc₂ a := min_le_right _ _
    have := hPhi a
    omega
  have ht'le : t' ≤ t := min_le_left _ _
  have ht_hi : t + Φc₁ a ≤ t' + Φc₂ a := by
    have hle_a := hle a
    by_cases hcase : t ≤ T - Φc₂ a
    · simp only [t', min_eq_left hcase]
      omega
    · have hge : T - Φc₂ a ≤ t := le_of_not_ge hcase
      have := hPhi a
      simp only [t', min_eq_right hge]
      omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun τ hτ ↦ ?_)
    (fun τ _ _ ↦ hnn a τ)).trans (hcd a t' ht'1 ht'2)
  rw [Finset.mem_filter] at hτ ⊢
  exact ⟨Finset.mem_univ τ, le_trans ht'le hτ.2.1, le_trans hτ.2.2 ht_hi⟩

/-- Exact characterization of `SatisfiesKnockoutCooldown` for binary knockout variables:
`SatisfiesKnockoutCooldown Φ αVar` holds if and only if for every agent `a` with `Φ a < T`, any
two positive-time knockout actions `(t₁, v₁)` and `(t₂, v₂)` with `t₁ ≤ t₂` either coincide or
satisfy `Φ a < t₂ - t₁`. -/
theorem satisfiesKnockoutCooldown_iff_gap [Fintype V] {Φ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ}
    (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v)) :
    SatisfiesKnockoutCooldown Φ αVar ↔
      ∀ a, Φ a < T →
        ∀ (t₁ t₂ : Fin (T + 1)) (v₁ v₂ : V),
          0 < t₁.val → 0 < t₂.val → t₁.val ≤ t₂.val →
          αVar a t₁ v₁ = 1 → αVar a t₂ v₂ = 1 →
          (t₁ = t₂ ∧ v₁ = v₂) ∨ Φ a < t₂.val - t₁.val := by
  constructor
  · intro hcd a hPhi t₁ t₂ v₁ v₂ ht₁ ht₂ hle h1 h2
    by_cases hgap : Φ a < t₂.val - t₁.val
    · exact Or.inr hgap
    · left
      have hgap_le : t₂.val - t₁.val ≤ Φ a := le_of_not_gt hgap
      obtain ⟨t, ht_ge, ht_hi, ht_t₁, ht₂_hi⟩ :=
        exists_window_containing_pair hPhi ht₁ hle (Nat.lt_succ_iff.mp t₂.isLt) hgap_le
      let S : Finset (Fin (T + 1)) :=
        Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ a)
      have hwin := hcd a t ht_ge ht_hi
      change ∑ v : V, ∑ τ ∈ S, αVar a τ v ≤ 1 at hwin
      rw [← Finset.sum_product'] at hwin
      have hpair := (sum_binary_le_one_iff (Finset.univ ×ˢ S)
        (fun p _ ↦ hbin a p.2 p.1)).mp hwin
      have ht₁Mem : t₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht_t₁, by omega⟩
      have ht₂Mem : t₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, le_trans ht_t₁ hle, ht₂_hi⟩
      have heq := hpair (v₁, t₁) (Finset.mem_product.mpr ⟨Finset.mem_univ v₁, ht₁Mem⟩)
        (v₂, t₂) (Finset.mem_product.mpr ⟨Finset.mem_univ v₂, ht₂Mem⟩) h1 h2
      exact ⟨congrArg Prod.snd heq, congrArg Prod.fst heq⟩
  · intro hgap a t ht₁ ht₂
    have hPhi : Φ a < T := by omega
    let S : Finset (Fin (T + 1)) :=
      Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φ a)
    change ∑ v : V, ∑ τ ∈ S, αVar a τ v ≤ 1
    rw [← Finset.sum_product']
    refine (sum_binary_le_one_iff (Finset.univ ×ˢ S) (fun p _ ↦ hbin a p.2 p.1)).mpr ?_
    rintro ⟨v₁, τ₁⟩ hp₁ ⟨v₂, τ₂⟩ hp₂ h1 h2
    rcases Finset.mem_product.mp hp₁ with ⟨_, hτ₁mem⟩
    rcases Finset.mem_product.mp hp₂ with ⟨_, hτ₂mem⟩
    dsimp only at hτ₁mem hτ₂mem
    rw [Finset.mem_filter] at hτ₁mem hτ₂mem
    have hτ₁pos : 0 < τ₁.val := lt_of_lt_of_le ht₁ hτ₁mem.2.1
    have hτ₂pos : 0 < τ₂.val := lt_of_lt_of_le ht₁ hτ₂mem.2.1
    rcases le_total τ₁.val τ₂.val with hle | hle
    · rcases hgap a hPhi τ₁ τ₂ v₁ v₂ hτ₁pos hτ₂pos hle h1 h2 with ⟨rfl, rfl⟩ | hlt
      · rfl
      · exfalso
        have := hτ₁mem.2.1
        have := hτ₂mem.2.2
        omega
    · rcases hgap a hPhi τ₂ τ₁ v₂ v₁ hτ₂pos hτ₁pos hle h2 h1 with ⟨rfl, rfl⟩ | hlt
      · rfl
      · exfalso
        have := hτ₂mem.2.1
        have := hτ₁mem.2.2
        omega

/-- Binary spacing characterization of `SatisfiesKnockoutCooldown` when `Φ a < T` for every agent
`a` (covering the paper's standing assumption `1 ≤ Φ a ≤ T - 1` as well as `Φ a = 0` for
`T ≥ 1`). -/
theorem satisfiesKnockoutCooldown_iff_of_lt [Fintype V] {Φ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ}
    (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v)) (hPhi : ∀ a, Φ a < T) :
    SatisfiesKnockoutCooldown Φ αVar ↔
      ∀ a (t₁ t₂ : Fin (T + 1)) (v₁ v₂ : V),
        0 < t₁.val → 0 < t₂.val → t₁.val ≤ t₂.val →
        αVar a t₁ v₁ = 1 → αVar a t₂ v₂ = 1 →
        (t₁ = t₂ ∧ v₁ = v₂) ∨ Φ a < t₂.val - t₁.val := by
  rw [satisfiesKnockoutCooldown_iff_gap hbin]
  exact ⟨fun h a ↦ h a (hPhi a), fun h a _ ↦ h a⟩

/-- Under `SatisfiesKnockoutCooldown` with `Φ a < T` and binary `αVar`, any two positive-time
knockout actions by agent `a` at `t₁ ≤ t₂` either coincide or are separated by `Φ a < t₂ - t₁`. -/
theorem SatisfiesKnockoutCooldown.eq_and_eq_or_lt_sub [Fintype V] {Φ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ} (hcd : SatisfiesKnockoutCooldown Φ αVar)
    (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v)) {a : α} (hPhi : Φ a < T)
    {t₁ t₂ : Fin (T + 1)} {v₁ v₂ : V} (ht₁ : 0 < t₁.val) (ht₂ : 0 < t₂.val)
    (hle : t₁.val ≤ t₂.val) (h1 : αVar a t₁ v₁ = 1) (h2 : αVar a t₂ v₂ = 1) :
    (t₁ = t₂ ∧ v₁ = v₂) ∨ Φ a < t₂.val - t₁.val :=
  (satisfiesKnockoutCooldown_iff_gap hbin).mp hcd a hPhi t₁ t₂ v₁ v₂ ht₁ ht₂ hle h1 h2

/-- Under `SatisfiesKnockoutCooldown` with `Φ a < T` and binary `αVar`, agent `a` initiates at
most one knockout across all vertices at any positive time step `t ≥ 1`. -/
theorem SatisfiesKnockoutCooldown.sum_vertex_le_one [Fintype V] {Φ : α → ℕ}
    {αVar : α → Fin (T + 1) → V → ℝ} (hcd : SatisfiesKnockoutCooldown Φ αVar)
    (hbin : ∀ a t v, Optimization.IsBinary (αVar a t v)) {a : α} (hPhi : Φ a < T)
    {t : Fin (T + 1)} (ht : 0 < t.val) :
    ∑ v : V, αVar a t v ≤ 1 := by
  refine (sum_binary_le_one_iff Finset.univ (fun v _ ↦ hbin a t v)).mpr fun v₁ _ v₂ _ h1 h2 ↦ ?_
  rcases hcd.eq_and_eq_or_lt_sub hbin hPhi ht ht le_rfl h1 h2 with ⟨_, hv⟩ | hlt
  · exact hv
  · simp at hlt

/-- Exact characterization of `SatisfiesConfusionCooldown` for binary confusion variables:
`SatisfiesConfusionCooldown Φc β` holds if and only if for every agent `a` with `Φc a < T`, any
two positive-time confusion actions at `t₁ ≤ t₂` either coincide or satisfy `Φc a < t₂ - t₁`. -/
theorem satisfiesConfusionCooldown_iff_gap {Φc : α → ℕ} {β : α → Fin (T + 1) → ℝ}
    (hbin : ∀ a t, Optimization.IsBinary (β a t)) :
    SatisfiesConfusionCooldown Φc β ↔
      ∀ a, Φc a < T →
        ∀ (t₁ t₂ : Fin (T + 1)),
          0 < t₁.val → 0 < t₂.val → t₁.val ≤ t₂.val →
          β a t₁ = 1 → β a t₂ = 1 →
          t₁ = t₂ ∨ Φc a < t₂.val - t₁.val := by
  constructor
  · intro hcd a hPhi t₁ t₂ ht₁ ht₂ hle h1 h2
    by_cases hgap : Φc a < t₂.val - t₁.val
    · exact Or.inr hgap
    · left
      have hgap_le : t₂.val - t₁.val ≤ Φc a := le_of_not_gt hgap
      obtain ⟨t, ht_ge, ht_hi, ht_t₁, ht₂_hi⟩ :=
        exists_window_containing_pair hPhi ht₁ hle (Nat.lt_succ_iff.mp t₂.isLt) hgap_le
      let S : Finset (Fin (T + 1)) :=
        Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φc a)
      have hwin := hcd a t ht_ge ht_hi
      change ∑ τ ∈ S, β a τ ≤ 1 at hwin
      have hpair := (sum_binary_le_one_iff S (fun τ _ ↦ hbin a τ)).mp hwin
      have ht₁Mem : t₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t₁, ht_t₁, by omega⟩
      have ht₂Mem : t₂ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ t₂, le_trans ht_t₁ hle, ht₂_hi⟩
      exact hpair t₁ ht₁Mem t₂ ht₂Mem h1 h2
  · intro hgap a t ht₁ ht₂
    have hPhi : Φc a < T := by omega
    let S : Finset (Fin (T + 1)) :=
      Finset.univ.filter (fun τ : Fin (T + 1) ↦ t ≤ τ.val ∧ τ.val ≤ t + Φc a)
    change ∑ τ ∈ S, β a τ ≤ 1
    refine (sum_binary_le_one_iff S (fun τ _ ↦ hbin a τ)).mpr fun τ₁ hτ₁ τ₂ hτ₂ h1 h2 ↦ ?_
    rw [Finset.mem_filter] at hτ₁ hτ₂
    have hτ₁pos : 0 < τ₁.val := lt_of_lt_of_le ht₁ hτ₁.2.1
    have hτ₂pos : 0 < τ₂.val := lt_of_lt_of_le ht₁ hτ₂.2.1
    rcases le_total τ₁.val τ₂.val with hle | hle
    · rcases hgap a hPhi τ₁ τ₂ hτ₁pos hτ₂pos hle h1 h2 with rfl | hlt
      · rfl
      · exfalso
        have := hτ₁.2.1
        have := hτ₂.2.2
        omega
    · rcases hgap a hPhi τ₂ τ₁ hτ₂pos hτ₁pos hle h2 h1 with rfl | hlt
      · rfl
      · exfalso
        have := hτ₂.2.1
        have := hτ₁.2.2
        omega

/-- Binary spacing characterization of `SatisfiesConfusionCooldown` when `Φc a < T` for every
agent `a` (covering `1 ≤ Φc a ≤ T - 1` and `Φc a = 0` for `T ≥ 1`). -/
theorem satisfiesConfusionCooldown_iff_of_lt {Φc : α → ℕ} {β : α → Fin (T + 1) → ℝ}
    (hbin : ∀ a t, Optimization.IsBinary (β a t)) (hPhi : ∀ a, Φc a < T) :
    SatisfiesConfusionCooldown Φc β ↔
      ∀ a (t₁ t₂ : Fin (T + 1)),
        0 < t₁.val → 0 < t₂.val → t₁.val ≤ t₂.val →
        β a t₁ = 1 → β a t₂ = 1 →
        t₁ = t₂ ∨ Φc a < t₂.val - t₁.val := by
  rw [satisfiesConfusionCooldown_iff_gap hbin]
  exact ⟨fun h a ↦ h a (hPhi a), fun h a _ ↦ h a⟩

/-- Under `SatisfiesConfusionCooldown` with `Φc a < T` and binary `β`, any two positive-time
confusion actions by agent `a` at `t₁ ≤ t₂` either coincide or are separated by `Φc a < t₂ - t₁`. -/
theorem SatisfiesConfusionCooldown.eq_or_lt_sub {Φc : α → ℕ} {β : α → Fin (T + 1) → ℝ}
    (hcd : SatisfiesConfusionCooldown Φc β) (hbin : ∀ a t, Optimization.IsBinary (β a t))
    {a : α} (hPhi : Φc a < T) {t₁ t₂ : Fin (T + 1)} (ht₁ : 0 < t₁.val) (ht₂ : 0 < t₂.val)
    (hle : t₁.val ≤ t₂.val) (h1 : β a t₁ = 1) (h2 : β a t₂ = 1) :
    t₁ = t₂ ∨ Φc a < t₂.val - t₁.val :=
  (satisfiesConfusionCooldown_iff_gap hbin).mp hcd a hPhi t₁ t₂ ht₁ ht₂ hle h1 h2

end TimeRestrictions

/-! ### Section 6.2: Movement restrictions -/

section MovementRestrictions

variable {V α : Type*} {T : ℕ}

/-- Knockout movement hold constraint: if agent `a` initiates a knockout
action from real vertex `v` at time `t ≥ 1`, then for every `τ` with `t ≤ τ ≤ min (t + Ψ a) T`,
either `a` remains at `some v` or `a` transitions to the absorbing vertex `none`. -/
def SatisfiesKnockoutHold (Ψ : α → ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (αVar : α → Fin (T + 1) → V → ℝ) : Prop :=
  ∀ a v (t τ : Fin (T + 1)),
    0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψ a) T →
    αVar a t v ≤ x a τ none + x a τ (some v)

lemma satisfiesKnockoutHold_def (Ψ : α → ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (αVar : α → Fin (T + 1) → V → ℝ) :
    SatisfiesKnockoutHold Ψ x αVar =
      (∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψ a) T →
        αVar a t v ≤ x a τ none + x a τ (some v)) := rfl

@[simp, grind =]
lemma satisfiesKnockoutHold_iff {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ} :
    SatisfiesKnockoutHold Ψ x αVar ↔
      ∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψ a) T →
        αVar a t v ≤ x a τ none + x a τ (some v) := Iff.rfl

/-- Confusion movement hold constraint: if agent `a` initiates a confusion
action at time `t ≥ 1` while at real vertex `v`, then for every `τ` with `t ≤ τ ≤ min (t + Ψc a) T`,
either `a` remains at `some v` or `a` transitions to the absorbing vertex `none`. -/
def SatisfiesConfusionHold (Ψc : α → ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (β : α → Fin (T + 1) → ℝ) : Prop :=
  ∀ a v (t τ : Fin (T + 1)),
    0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψc a) T →
    x a t (some v) - (1 - β a t) ≤ x a τ none + x a τ (some v)

lemma satisfiesConfusionHold_def (Ψc : α → ℕ)
    (x : α → Fin (T + 1) → Option V → ℝ) (β : α → Fin (T + 1) → ℝ) :
    SatisfiesConfusionHold Ψc x β =
      (∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψc a) T →
        x a t (some v) - (1 - β a t) ≤ x a τ none + x a τ (some v)) := rfl

@[simp, grind =]
lemma satisfiesConfusionHold_iff {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ} :
    SatisfiesConfusionHold Ψc x β ↔
      ∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψc a) T →
        x a t (some v) - (1 - β a t) ≤ x a τ none + x a τ (some v) := Iff.rfl

/-- Monotonicity of `SatisfiesKnockoutHold` in `Ψ`: longer hold times imply shorter ones. -/
theorem SatisfiesKnockoutHold.mono {Ψ₁ Ψ₂ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hhold : SatisfiesKnockoutHold Ψ₂ x αVar) (hle : ∀ a, Ψ₁ a ≤ Ψ₂ a) :
    SatisfiesKnockoutHold Ψ₁ x αVar :=
  fun a v t τ ht htτ hτ ↦
    hhold a v t τ ht htτ (le_trans hτ (min_le_min_right T (Nat.add_le_add_left (hle a) t.val)))

/-- Monotonicity of `SatisfiesConfusionHold` in `Ψc`: longer hold times imply shorter ones. -/
theorem SatisfiesConfusionHold.mono {Ψc₁ Ψc₂ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hhold : SatisfiesConfusionHold Ψc₂ x β) (hle : ∀ a, Ψc₁ a ≤ Ψc₂ a) :
    SatisfiesConfusionHold Ψc₁ x β :=
  fun a v t τ ht htτ hτ ↦
    hhold a v t τ ht htτ (le_trans hτ (min_le_min_right T (Nat.add_le_add_left (hle a) t.val)))

/-- Under `SatisfiesKnockoutHold` and binary movement variables, if `αVar a t v = 1` (`0 < t.val`),
then at every `τ` in `[t, min (t + Ψ a) T]`, either `x a τ (some v) = 1` or `x a τ none = 1`. -/
theorem SatisfiesKnockoutHold.eq_one_or_none_eq_one {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hhold : SatisfiesKnockoutHold Ψ x αVar) (hbin : IsBinaryMovementVars x)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val) (htτ : t.val ≤ τ.val)
    (hτ : τ.val ≤ min (t.val + Ψ a) T) (hα : αVar a t v = 1) :
    x a τ (some v) = 1 ∨ x a τ none = 1 := by
  have hle := hhold a v t τ ht htτ hτ
  rw [hα] at hle
  exact (eq_one_or_eq_one_of_one_le_add_binary (hbin a τ none) (hbin a τ (some v)) hle).symm

/-- Equivalently, under `SatisfiesKnockoutHold` and binary `x`, if `αVar a t v = 1` (`0 < t.val`)
and agent `a` has not exited to `none` at `τ ∈ [t, min (t + Ψ a) T]`, then `x a τ (some v) = 1`. -/
theorem SatisfiesKnockoutHold.eq_one_of_none_eq_zero {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hhold : SatisfiesKnockoutHold Ψ x αVar) (hbin : IsBinaryMovementVars x)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val) (htτ : t.val ≤ τ.val)
    (hτ : τ.val ≤ min (t.val + Ψ a) T) (hα : αVar a t v = 1) (hnone : x a τ none = 0) :
    x a τ (some v) = 1 :=
  (hhold.eq_one_or_none_eq_one hbin ht htτ hτ hα).resolve_right (by rw [hnone]; norm_num)

/-- Under `IsBinaryMovementVars`, `SatisfiesPosSum`, and `SatisfiesKnockoutHold`, initiating a
knockout at `(a, t, v)` forces `x a τ none + x a τ (some v) = 1` throughout
`[t, min (t + Ψ a) T]`. -/
theorem SatisfiesKnockoutHold.sum_eq_one [Fintype V] {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hhold : SatisfiesKnockoutHold Ψ x αVar) (hbin : IsBinaryMovementVars x)
    (hsum : SatisfiesPosSum x) {a : α} {v : V} {t τ : Fin (T + 1)}
    (ht : 0 < t.val) (htτ : t.val ≤ τ.val) (hτ : τ.val ≤ min (t.val + Ψ a) T)
    (hα : αVar a t v = 1) :
    x a τ none + x a τ (some v) = 1 := by
  have hle := hhold a v t τ ht htτ hτ
  rw [hα] at hle
  have hposSum : ∑ w : Option V, x a τ w = 1 := hsum a τ (lt_of_lt_of_le ht htτ)
  have hpair : x a τ none + x a τ (some v) ≤ ∑ w : Option V, x a τ w := by
    rw [Fintype.sum_option]
    exact add_le_add le_rfl (Finset.single_le_sum (fun w _ ↦ (hbin a τ (some w)).nonneg)
      (Finset.mem_univ v))
  linarith

/-- Under `IsMovementFeasible G γ T x` and `SatisfiesKnockoutHold`, if `αVar a t v = 1`
(`0 < t.val`) and agent `a` has not exited to `none` at `τ ∈ [t, min (t + Ψ a) T]`, then it
remains at `some v` throughout the entire sub-interval `[t, τ]`. -/
theorem SatisfiesKnockoutHold.eq_one_forall_le_of_none_eq_zero [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hhold : SatisfiesKnockoutHold Ψ x αVar)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val)
    (hτ : τ.val ≤ min (t.val + Ψ a) T) (hα : αVar a t v = 1) (hnone : x a τ none = 0) :
    ∀ τ' : Fin (T + 1), t.val ≤ τ'.val → τ'.val ≤ τ.val → x a τ' (some v) = 1 := by
  intro τ' htτ' hτ'τ
  refine hhold.eq_one_of_none_eq_zero hfeas.binary ht htτ' (le_trans hτ'τ hτ) hα ?_
  exact (hfeas.binary a τ' none).eq_zero_of_ne_one fun h1 ↦ by
    have hτ1 := none_eq_one_of_le_of_isMovementFeasible hfeas hτ'τ h1
    linarith

/-- Exact binary characterization of `SatisfiesKnockoutHold`: for binary `x` and `αVar`,
`SatisfiesKnockoutHold Ψ x αVar` holds if and only if whenever `αVar a t v = 1` (`0 < t.val`),
at every `τ ∈ [t, min (t + Ψ a) T]` either `x a τ (some v) = 1` or `x a τ none = 1`. -/
theorem satisfiesKnockoutHold_iff_forall_eq_one {Ψ : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {αVar : α → Fin (T + 1) → V → ℝ}
    (hbinX : IsBinaryMovementVars x) (hbinA : ∀ a t v, Optimization.IsBinary (αVar a t v)) :
    SatisfiesKnockoutHold Ψ x αVar ↔
      ∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψ a) T →
        αVar a t v = 1 → x a τ (some v) = 1 ∨ x a τ none = 1 := by
  refine ⟨fun hhold _ _ _ _ ht htτ hτ hα ↦ hhold.eq_one_or_none_eq_one hbinX ht htτ hτ hα, ?_⟩
  intro h a v t τ ht htτ hτ
  rcases hbinA a t v with h0 | h1
  · rw [h0]
    exact add_nonneg (hbinX a τ none).nonneg (hbinX a τ (some v)).nonneg
  · rw [h1]
    rcases h a v t τ ht htτ hτ h1 with hv | hn
    · rw [hv]
      linarith [(hbinX a τ none).nonneg]
    · rw [hn]
      linarith [(hbinX a τ (some v)).nonneg]

/-- Inactive branch of `SatisfiesConfusionHold`: when `β a t = 0` and `x` is binary, the
constraint `x a t (some v) - (1 - β a t) ≤ x a τ none + x a τ (some v)` is automatically
satisfied because its left-hand side is at most `0` and its right-hand side is nonnegative. -/
theorem confusionHold_inactive_of_beta_eq_zero {x : α → Fin (T + 1) → Option V → ℝ}
    (hbin : IsBinaryMovementVars x) {β : α → Fin (T + 1) → ℝ}
    {a : α} {v : V} {t τ : Fin (T + 1)} (hβ0 : β a t = 0) :
    x a t (some v) - (1 - β a t) ≤ x a τ none + x a τ (some v) := by
  rw [hβ0, sub_zero]
  have hx_le : x a t (some v) ≤ 1 := (hbin a t (some v)).le_one
  have hn_nn : 0 ≤ x a τ none := (hbin a τ none).nonneg
  have hv_nn : 0 ≤ x a τ (some v) := (hbin a τ (some v)).nonneg
  linarith

/-- Under `SatisfiesConfusionHold` and binary `x`, if `β a t = 1` (`0 < t.val`) and agent `a`
occupies `some v` at time `t`, then at every `τ ∈ [t, min (t + Ψc a) T]`, either
`x a τ (some v) = 1` or `x a τ none = 1`. -/
theorem SatisfiesConfusionHold.eq_one_or_none_eq_one {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hhold : SatisfiesConfusionHold Ψc x β) (hbin : IsBinaryMovementVars x)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val) (htτ : t.val ≤ τ.val)
    (hτ : τ.val ≤ min (t.val + Ψc a) T) (hβ : β a t = 1) (hx : x a t (some v) = 1) :
    x a τ (some v) = 1 ∨ x a τ none = 1 := by
  have hle := hhold a v t τ ht htτ hτ
  rw [hβ, hx, sub_self, sub_zero] at hle
  exact (eq_one_or_eq_one_of_one_le_add_binary (hbin a τ none) (hbin a τ (some v)) hle).symm

/-- Equivalently, under `SatisfiesConfusionHold` and binary `x`, if `β a t = 1`,
`x a t (some v) = 1`, and `x a τ none = 0` for `τ ∈ [t, min (t + Ψc a) T]`, then
`x a τ (some v) = 1`. -/
theorem SatisfiesConfusionHold.eq_one_of_none_eq_zero {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hhold : SatisfiesConfusionHold Ψc x β) (hbin : IsBinaryMovementVars x)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val) (htτ : t.val ≤ τ.val)
    (hτ : τ.val ≤ min (t.val + Ψc a) T) (hβ : β a t = 1) (hx : x a t (some v) = 1)
    (hnone : x a τ none = 0) :
    x a τ (some v) = 1 :=
  (hhold.eq_one_or_none_eq_one hbin ht htτ hτ hβ hx).resolve_right (by rw [hnone]; norm_num)

/-- Under `IsBinaryMovementVars`, `SatisfiesPosSum`, and `SatisfiesConfusionHold`, initiating a
confusion action at `(a, t)` while occupying `some v` forces `x a τ none + x a τ (some v) = 1`
throughout `[t, min (t + Ψc a) T]`. -/
theorem SatisfiesConfusionHold.sum_eq_one [Fintype V] {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hhold : SatisfiesConfusionHold Ψc x β) (hbin : IsBinaryMovementVars x)
    (hsum : SatisfiesPosSum x) {a : α} {v : V} {t τ : Fin (T + 1)}
    (ht : 0 < t.val) (htτ : t.val ≤ τ.val) (hτ : τ.val ≤ min (t.val + Ψc a) T)
    (hβ : β a t = 1) (hx : x a t (some v) = 1) :
    x a τ none + x a τ (some v) = 1 := by
  have hle := hhold a v t τ ht htτ hτ
  rw [hβ, hx, sub_self, sub_zero] at hle
  have hposSum : ∑ w : Option V, x a τ w = 1 := hsum a τ (lt_of_lt_of_le ht htτ)
  have hpair : x a τ none + x a τ (some v) ≤ ∑ w : Option V, x a τ w := by
    rw [Fintype.sum_option]
    exact add_le_add le_rfl (Finset.single_le_sum (fun w _ ↦ (hbin a τ (some w)).nonneg)
      (Finset.mem_univ v))
  linarith

/-- Under `IsBinaryMovementVars`, `SatisfiesPosSum`, `SatisfiesConfusionHold`, and the active-agent
constraint `β a t ≤ 1 - x a t none`, whenever `β a t = 1` (`0 < t.val`) there is a unique real
vertex `v : V` with `x a t (some v) = 1`, and for every `τ ∈ [t, min (t + Ψc a) T]` either
`x a τ (some v) = 1` or `x a τ none = 1` (and `x a τ none = 0 → x a τ (some v) = 1`). -/
theorem SatisfiesConfusionHold.existsUnique_vertex_and_hold [Fintype V] {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hhold : SatisfiesConfusionHold Ψc x β) (hbin : IsBinaryMovementVars x)
    (hsum : SatisfiesPosSum x) {a : α} {t : Fin (T + 1)} (ht : 0 < t.val)
    (hβ : β a t = 1) (hact : β a t ≤ 1 - x a t none) :
    (∃! v : V, x a t (some v) = 1) ∧
      ∀ v : V, x a t (some v) = 1 →
        ∀ τ : Fin (T + 1), t.val ≤ τ.val → τ.val ≤ min (t.val + Ψc a) T →
          (x a τ (some v) = 1 ∨ x a τ none = 1) ∧ (x a τ none = 0 → x a τ (some v) = 1) := by
  have hnone0 : x a t none = 0 := by
    have hn_nn : 0 ≤ x a t none := (hbin a t none).nonneg
    linarith
  have hposSum : ∑ w : Option V, x a t w = 1 := hsum a t ht
  rw [Fintype.sum_option, hnone0, zero_add] at hposSum
  refine ⟨existsUnique_of_sum_binary_eq_one (fun v ↦ hbin a t (some v)) hposSum, ?_⟩
  intro v hv τ htτ hτ
  exact ⟨hhold.eq_one_or_none_eq_one hbin ht htτ hτ hβ hv,
    hhold.eq_one_of_none_eq_zero hbin ht htτ hτ hβ hv⟩

/-- Under `IsMovementFeasible G γ T x` and `SatisfiesConfusionHold`, if `β a t = 1`,
`x a t (some v) = 1`, and `x a τ none = 0` at `τ ∈ [t, min (t + Ψc a) T]`, then agent `a`
remains at `some v` throughout `[t, τ]`. -/
theorem SatisfiesConfusionHold.eq_one_forall_le_of_none_eq_zero [Fintype V]
    {G : SimpleGraph V} {γ : α → V} {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hfeas : IsMovementFeasible G γ T x) (hhold : SatisfiesConfusionHold Ψc x β)
    {a : α} {v : V} {t τ : Fin (T + 1)} (ht : 0 < t.val)
    (hτ : τ.val ≤ min (t.val + Ψc a) T) (hβ : β a t = 1) (hx : x a t (some v) = 1)
    (hnone : x a τ none = 0) :
    ∀ τ' : Fin (T + 1), t.val ≤ τ'.val → τ'.val ≤ τ.val → x a τ' (some v) = 1 := by
  intro τ' htτ' hτ'τ
  refine hhold.eq_one_of_none_eq_zero hfeas.binary ht htτ' (le_trans hτ'τ hτ) hβ hx ?_
  exact (hfeas.binary a τ' none).eq_zero_of_ne_one fun h1 ↦ by
    have hτ1 := none_eq_one_of_le_of_isMovementFeasible hfeas hτ'τ h1
    linarith

/-- Exact binary characterization of `SatisfiesConfusionHold`: for binary `x` and `β`,
`SatisfiesConfusionHold Ψc x β` holds if and only if whenever `β a t = 1` (`0 < t.val`) and
`x a t (some v) = 1`, at every `τ ∈ [t, min (t + Ψc a) T]` either `x a τ (some v) = 1` or
`x a τ none = 1`. -/
theorem satisfiesConfusionHold_iff_forall_eq_one {Ψc : α → ℕ}
    {x : α → Fin (T + 1) → Option V → ℝ} {β : α → Fin (T + 1) → ℝ}
    (hbinX : IsBinaryMovementVars x) (hbinB : ∀ a t, Optimization.IsBinary (β a t)) :
    SatisfiesConfusionHold Ψc x β ↔
      ∀ a v (t τ : Fin (T + 1)),
        0 < t.val → t.val ≤ τ.val → τ.val ≤ min (t.val + Ψc a) T →
        β a t = 1 → x a t (some v) = 1 → x a τ (some v) = 1 ∨ x a τ none = 1 := by
  refine ⟨fun hhold _ _ _ _ ht htτ hτ hβ hx ↦
    hhold.eq_one_or_none_eq_one hbinX ht htτ hτ hβ hx, ?_⟩
  intro h a v t τ ht htτ hτ
  rcases hbinB a t with h0 | h1
  · exact confusionHold_inactive_of_beta_eq_zero hbinX h0
  · rcases hbinX a t (some v) with hx0 | hx1
    · rw [h1, hx0]
      have hn_nn : 0 ≤ x a τ none := (hbinX a τ none).nonneg
      have hv_nn : 0 ≤ x a τ (some v) := (hbinX a τ (some v)).nonneg
      linarith
    · rw [h1, hx1, sub_self, sub_zero]
      rcases h a v t τ ht htτ hτ h1 hx1 with hv | hn
      · rw [hv]
        linarith [(hbinX a τ none).nonneg]
      · rw [hn]
        linarith [(hbinX a τ (some v)).nonneg]

end MovementRestrictions

/-! ### Concrete non-vacuity and sharpness witnesses -/

section Witnesses

private def restrictStartFin2 (a : Fin 2) : Fin 3 := if a = 0 then 0 else 1

private def restrictWalkFin2 (a : Fin 2) (t : Fin 5) : Option (Fin 3) :=
  if a = 0 then
    match t.val with
    | 0 => some 0
    | 1 => some 1
    | 2 => some 1
    | 3 => some 2
    | _ => none
  else if t.val = 0 then some 1 else none

private def restrictAlphaFin2 (a : Fin 2) (t : Fin 5) (v : Fin 3) : ℝ :=
  if a = 0 ∧ ((t = 1 ∧ v = 1) ∨ (t = 3 ∧ v = 2)) then 1 else 0

private def restrictBetaFin2 (a : Fin 2) (t : Fin 5) : ℝ :=
  if a = 0 ∧ (t = 1 ∨ t = 3) then 1 else 0

private lemma restrictAlphaFin2_eq_one_iff {a : Fin 2} {t : Fin 5} {v : Fin 3} :
    restrictAlphaFin2 a t v = 1 ↔ a = 0 ∧ ((t = 1 ∧ v = 1) ∨ (t = 3 ∧ v = 2)) := by
  dsimp [restrictAlphaFin2]
  split_ifs with h <;> simp [h]

private lemma restrictBetaFin2_eq_one_iff {a : Fin 2} {t : Fin 5} :
    restrictBetaFin2 a t = 1 ↔ a = 0 ∧ (t = 1 ∨ t = 3) := by
  dsimp [restrictBetaFin2]
  split_ifs with h <;> simp [h]

/-- Concrete non-vacuity witness on `SimpleGraph.pathGraph 3` with `T = 4`, `Φ = Φc = 1`, and
`Ψ = Ψc = 1`: agent `0` walks `0 → 1 → 1 → 2 → none`, initiating both knockout and confusion
actions at `(t = 1, v = 1)` (holding at `1` at `t = 2`) and at `(t = 3, v = 2)` (exiting to
`none` at `t = 4`), while excess agent `1` exits directly to `none` at `t = 1`. Inhabits
movement feasibility, target reachability/exit, excess-agent elimination, binary action variables,
active-agent bounds, and all four cooldown and hold restriction predicates simultaneously. -/
theorem pathGraph_three_restrictions_witness :
    ∃ (γ : Fin 2 → Fin 3) (x : Fin 2 → Fin 5 → Option (Fin 3) → ℝ)
      (αVar : Fin 2 → Fin 5 → Fin 3 → ℝ) (β : Fin 2 → Fin 5 → ℝ),
      IsMovementFeasible (SimpleGraph.pathGraph 3) γ 4 x ∧
        SatisfiesHorizonTarget x 2 ∧
        SatisfiesTargetExit x 2 ∧
        SatisfiesExcessAgents x 2 ∧
        IsSingleUsedAgent x ∧
        (∀ a t v, Optimization.IsBinary (αVar a t v)) ∧
        (∀ a t, Optimization.IsBinary (β a t)) ∧
        (∀ a t v, 0 < t.val → αVar a t v ≤ x a t (some v)) ∧
        (∀ a t, 0 < t.val → β a t ≤ 1 - x a t none) ∧
        SatisfiesKnockoutCooldown (fun _ ↦ 1) αVar ∧
        SatisfiesConfusionCooldown (fun _ ↦ 1) β ∧
        SatisfiesKnockoutHold (fun _ ↦ 1) x αVar ∧
        SatisfiesConfusionHold (fun _ ↦ 1) x β ∧
        αVar 0 1 1 = 1 ∧ αVar 0 3 2 = 1 ∧ β 0 1 = 1 ∧ β 0 3 = 1 := by
  let x := indicatorOfWalk restrictWalkFin2
  have hwalk : IsAbsorbingWalk (SimpleGraph.pathGraph 3) restrictStartFin2 4 restrictWalkFin2 := by
    refine ⟨fun a ↦ ?_, fun a t ↦ ?_⟩
    · fin_cases a <;> rfl
    · fin_cases a <;> fin_cases t <;> simp [restrictWalkFin2, SimpleGraph.pathGraph_adj]
  have hfeas : IsMovementFeasible (SimpleGraph.pathGraph 3) restrictStartFin2 4 x :=
    isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
  have hbinA : ∀ a t v, Optimization.IsBinary (restrictAlphaFin2 a t v) := fun a t v ↦ by
    dsimp [restrictAlphaFin2]
    exact Optimization.isBinary_ite _
  have hbinB : ∀ a t, Optimization.IsBinary (restrictBetaFin2 a t) := fun a t ↦ by
    dsimp [restrictBetaFin2]
    exact Optimization.isBinary_ite _
  refine ⟨restrictStartFin2, x, restrictAlphaFin2, restrictBetaFin2, hfeas,
    ?_, ?_, ?_, ?_, hbinA, hbinB, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [satisfiesHorizonTarget_iff, Fin.sum_univ_two]
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
    norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · intro a t htpos
    fin_cases a <;> fin_cases t
    · exact absurd htpos (by decide)
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · exact absurd htpos (by decide)
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · intro a _
    fin_cases a <;>
      · simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero]
        norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · intro _
    rw [Fin.sum_univ_two]
    norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · intro a t v _
    rcases hbinA a t v with h0 | h1
    · rw [h0]
      exact (hfeas.binary a t (some v)).nonneg
    · rcases restrictAlphaFin2_eq_one_iff.mp h1 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
        norm_num [x, indicatorOfWalk_apply, restrictWalkFin2, restrictAlphaFin2]
  · intro a t _
    rcases hbinB a t with h0 | h1
    · rw [h0]
      linarith [(hfeas.binary a t none).le_one]
    · rcases restrictBetaFin2_eq_one_iff.mp h1 with ⟨rfl, rfl | rfl⟩ <;>
        norm_num [x, indicatorOfWalk_apply, restrictWalkFin2, restrictBetaFin2]
  · rw [satisfiesKnockoutCooldown_iff_of_lt hbinA (fun _ ↦ by decide)]
    intro a t₁ t₂ v₁ v₂ _ _ hle h1 h2
    rcases restrictAlphaFin2_eq_one_iff.mp h1 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      rcases restrictAlphaFin2_eq_one_iff.mp h2 with ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · left; exact ⟨rfl, rfl⟩
    · right; decide
    · exfalso; revert hle; decide
    · left; exact ⟨rfl, rfl⟩
  · rw [satisfiesConfusionCooldown_iff_of_lt hbinB (fun _ ↦ by decide)]
    intro a t₁ t₂ _ _ hle h1 h2
    rcases restrictBetaFin2_eq_one_iff.mp h1 with ⟨rfl, rfl | rfl⟩ <;>
      rcases restrictBetaFin2_eq_one_iff.mp h2 with ⟨_, rfl | rfl⟩
    · left; rfl
    · right; decide
    · exfalso; revert hle; decide
    · left; rfl
  · rw [satisfiesKnockoutHold_iff_forall_eq_one hfeas.binary hbinA]
    intro a v t τ _ htτ hτ hα
    rcases restrictAlphaFin2_eq_one_iff.mp hα with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
      fin_cases τ
    · exfalso; revert htτ; decide
    · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · exfalso; revert hτ; decide
    · exfalso; revert hτ; decide
    · exfalso; revert htτ; decide
    · exfalso; revert htτ; decide
    · exfalso; revert htτ; decide
    · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
    · right; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · rw [satisfiesConfusionHold_iff_forall_eq_one hfeas.binary hbinB]
    intro a v t τ _ htτ hτ hβ hx
    rcases restrictBetaFin2_eq_one_iff.mp hβ with ⟨rfl, rfl | rfl⟩ <;> fin_cases v
    · exfalso; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2] at hx
    · fin_cases τ
      · exfalso; revert htτ; decide
      · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
      · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
      · exfalso; revert hτ; decide
      · exfalso; revert hτ; decide
    · exfalso; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2] at hx
    · exfalso; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2] at hx
    · exfalso; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2] at hx
    · fin_cases τ
      · exfalso; revert htτ; decide
      · exfalso; revert htτ; decide
      · exfalso; revert htτ; decide
      · left; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
      · right; norm_num [x, indicatorOfWalk_apply, restrictWalkFin2]
  · simp [restrictAlphaFin2]
  · simp [restrictAlphaFin2]
  · simp [restrictBetaFin2]
  · simp [restrictBetaFin2]

/-- Sharpness benchmarks for Section 6 restrictions:
1. Consecutive actions at `t = 1` and `t = 2` violate `SatisfiesKnockoutCooldown` and
   `SatisfiesConfusionCooldown` for `T = 4, Φ = Φc = 1`.
2. When `Φ = T = 4` (violating `Φ a < T`), `SatisfiesKnockoutCooldown` holds vacuously even for
   consecutive actions at `t = 1` and `t = 2`.
3. Moving from `1` to `2` at `t = 2` after initiating a knockout or confusion at `(t = 1, v = 1)`
   violates `SatisfiesKnockoutHold` and `SatisfiesConfusionHold` for `Ψ = Ψc = 1`.
4. Without `β a t ≤ 1 - x a t none`, an agent already at `none` at `t = 1` with `β () 1 = 1`
   vacuously satisfies `SatisfiesConfusionHold` while occupying no real vertex at `t = 1`. -/
theorem restrictions_sharpness_witnesses :
    (let αBad : Unit → Fin 5 → Fin 3 → ℝ :=
        fun _ t v ↦ if (t = 1 ∨ t = 2) ∧ v = 1 then 1 else 0;
      ¬ SatisfiesKnockoutCooldown (fun _ ↦ 1) αBad ∧
        SatisfiesKnockoutCooldown (fun _ ↦ 4) αBad) ∧
    (let βBad : Unit → Fin 5 → ℝ := fun _ t ↦ if t = 1 ∨ t = 2 then 1 else 0;
      ¬ SatisfiesConfusionCooldown (fun _ ↦ 1) βBad) ∧
    (let posBad : Unit → Fin 5 → Option (Fin 3) := fun _ t ↦
        match t.val with
        | 0 => some 0
        | 1 => some 1
        | _ => some 2;
      let xBad := indicatorOfWalk posBad;
      let αBad : Unit → Fin 5 → Fin 3 → ℝ := fun _ t v ↦ if t = 1 ∧ v = 1 then 1 else 0;
      let βBad : Unit → Fin 5 → ℝ := fun _ t ↦ if t = 1 then 1 else 0;
      IsMovementFeasible (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 4 xBad ∧
        ¬ SatisfiesKnockoutHold (fun _ ↦ 1) xBad αBad ∧
        ¬ SatisfiesConfusionHold (fun _ ↦ 1) xBad βBad) ∧
    (let posExit : Unit → Fin 5 → Option (Fin 3) :=
        fun _ t ↦ if t.val = 0 then some 0 else none;
      let xExit := indicatorOfWalk posExit;
      let βExit : Unit → Fin 5 → ℝ := fun _ t ↦ if t = 1 then 1 else 0;
      IsMovementFeasible (SimpleGraph.pathGraph 3) (fun _ : Unit ↦ (0 : Fin 3)) 4 xExit ∧
        SatisfiesConfusionHold (fun _ ↦ 1) xExit βExit ∧
        βExit () 1 = 1 ∧
        ∀ v : Fin 3, xExit () 1 (some v) = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro αBad
    refine ⟨fun hcd ↦ ?_, fun _ t ht₁ ht₂ ↦ by dsimp at ht₂; omega⟩
    have hwin := hcd () 1 (by decide) (by decide)
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] at hwin
    norm_num [αBad] at hwin
  · intro βBad hcd
    have hwin := hcd () 1 (by decide) (by decide)
    simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero] at hwin
    norm_num [βBad] at hwin
  · intro posBad xBad αBad βBad
    have hwalk : IsAbsorbingWalk (SimpleGraph.pathGraph 3)
        (fun _ : Unit ↦ (0 : Fin 3)) 4 posBad := by
      refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
      fin_cases t <;> simp [posBad, SimpleGraph.pathGraph_adj]
    refine ⟨isMovementFeasible_indicatorOfWalk_iff.mpr hwalk, fun hkh ↦ ?_, fun hch ↦ ?_⟩
    · have hle := hkh () 1 1 2 (by decide) (by decide) (by decide)
      norm_num [xBad, indicatorOfWalk_apply, posBad, αBad] at hle
    · have hle := hch () 1 1 2 (by decide) (by decide) (by decide)
      norm_num [xBad, indicatorOfWalk_apply, posBad, βBad] at hle
  · intro posExit xExit βExit
    have hwalk : IsAbsorbingWalk (SimpleGraph.pathGraph 3)
        (fun _ : Unit ↦ (0 : Fin 3)) 4 posExit := by
      refine ⟨fun _ ↦ rfl, fun _ t ↦ ?_⟩
      fin_cases t <;> simp [posExit]
    have hfeas := isMovementFeasible_indicatorOfWalk_iff.mpr hwalk
    refine ⟨hfeas, ?_, by simp [βExit], ?_⟩
    · intro _ v t τ ht _ _
      have hx0 : xExit () t (some v) = 0 := by
        rw [indicatorOfWalk_eq_zero_iff]
        intro h
        dsimp [posExit] at h
        split_ifs at h with ht0
        exact absurd ht0 ht.ne'
      have hnn1 : 0 ≤ xExit () τ none := (hfeas.binary () τ none).nonneg
      have hnn2 : 0 ≤ xExit () τ (some v) := (hfeas.binary () τ (some v)).nonneg
      have hβ1 : βExit () t ≤ 1 := by dsimp [βExit]; split_ifs <;> norm_num
      linarith
    · intro v
      norm_num [xExit, indicatorOfWalk_apply, posExit]

end Witnesses

end Papers.arxiv_2106_08826
