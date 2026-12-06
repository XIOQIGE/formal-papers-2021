module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2021_37.Shapley
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shapley Value under Uniformly Random 2-to-1 Minors

Formalizes Section 4.1 (Lemmas 15, 16, 17, and 18):
- **Lemma 15**: Merging the first two coordinates (`π₁(i) = max(i - 1, 1)`, 0-indexed `i ↦ i - 1`)
  does not decrease the Shapley value of coordinate `0` (hence `Φ_{f'}(0) ≥ Φ_f(0) ≥ λ / 2`).
- **Lemma 16**: For monotone `f' : {0, 1}^{2n-1} → {0, 1}` with `Φ_{f'}(0) ≥ λ ≥ 1/n`, the average
  even-level density satisfies `(1/n) ∑_{j=0}^{n-1} μ'(2j) ≥ λ / 4` (proved via Local LYM on the
  upper-set decomposition `ℬ_{f'}(0) = 𝒰 \ 𝒱` and telescoping).
- **Lemma 17**: Under a uniformly random 2-to-1 pairing `π₂ : [2n-1] → [n]` fixing `0`,
  `𝔼_{π₂}[Φ_g(0)] ≥ λ / 4`.
- **Lemma 18**: Under a uniformly random 2-to-1 minor `π ∈ ℱ_{2→1}(n)`,
  `𝔼_π[Φ_g(π(0))] ≥ λ / 4`.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Cslib.BitString MeasureTheory
open scoped BigOperators

public section

/-- The merging map `π₁ : Fin (2 * n) → Fin (2 * n - 1)` mapping `0, 1 ↦ 0` and `k ↦ k - 1`
for `k ≥ 2` (0-indexed form of `i ↦ max(i - 1, 1)` in Lemma 15). -/
@[expose] def mergeFirstTwo (n : ℕ) (hn : 0 < n) (i : Fin (2 * n)) : Fin (2 * n - 1) :=
  ⟨i.1 - 1, by omega⟩

/-- Sharp form of Lemma 15: merging coordinates `0` and `1` of a monotone Boolean function cannot
decrease the Shapley value of coordinate `0`. -/
theorem shapleyValue_le_minorOf_mergeFirstTwo {n : ℕ} (hn : 0 < n)
    {f : (Fin (2 * n) → Bool) → Bool} (hf : Monotone f) :
    shapleyValue f ⟨0, by omega⟩ ≤
      shapleyValue (minorOf f (mergeFirstTwo n hn)) ⟨0, by omega⟩ := by
  let i0 : Fin (2 * n) := ⟨0, by omega⟩
  let j0 : Fin (2 * n - 1) := ⟨0, by omega⟩
  let f' := minorOf f (mergeFirstTwo n hn)
  rw [shapleyValue_eq_integral_pivotal, shapleyValue_eq_integral_pivotal]
  have hcont_f : Continuous (pivotalProb f i0) := by
    have : pivotalProb f i0 = fun p =>
        ∑ S ∈ boundary f i0, p ^ S.card * (1 - p) ^ (2 * n - 1 - S.card) := by
      funext p; exact pivotalProb_eq_sum_boundary f i0 p
    rw [this]; fun_prop
  have hcont_f' : Continuous (pivotalProb f' j0) := by
    have : pivotalProb f' j0 = fun p =>
        ∑ S ∈ boundary f' j0, p ^ S.card * (1 - p) ^ (2 * n - 1 - 1 - S.card) := by
      funext p; exact pivotalProb_eq_sum_boundary f' j0 p
    rw [this]; fun_prop
  refine intervalIntegral.integral_mono_on zero_le_one
    (hcont_f.intervalIntegrable 0 1) (hcont_f'.intervalIntegrable 0 1) fun p hp => ?_
  -- Express both `pivotalProb` values via `bernoulliAverage` on `Fin (2 * n)`.
  let drop0 : (Fin (2 * n) → Bool) → (Fin (2 * n - 1) → Bool) :=
    fun x j => x ⟨j.1 + 1, by omega⟩
  have hre : pivotalProb f' j0 p =
      bernoulliAverage p fun x : Fin (2 * n) → Bool =>
        if f' (Function.update (drop0 x) j0 false) = false ∧
            f' (Function.update (drop0 x) j0 true) = true then (1 : ℝ) else 0 := by
    let e : Fin (2 * n) ≃ Fin ((2 * n - 1) + 1) := finCongr (by omega)
    let h' : (Fin (2 * n - 1) → Bool) → ℝ := fun y =>
      if f' (Function.update y j0 false) = false ∧
          f' (Function.update y j0 true) = true then (1 : ℝ) else 0
    have hcons := bernoulliAverage_cons p (fun z : Fin ((2 * n - 1) + 1) → Bool =>
      h' (fun j => z j.succ))
    have hcons_eq : bernoulliAverage p (fun z : Fin ((2 * n - 1) + 1) → Bool =>
        h' (fun j => z j.succ)) = bernoulliAverage p h' := by
      rw [hcons]
      simp only [Fin.cons_succ]
      ring
    have hidx := bernoulliAverage_reindex e p (fun z : Fin ((2 * n - 1) + 1) → Bool =>
      h' (fun j => z j.succ))
    rw [pivotalProb_eq_bernoulliAverage]
    rw [← hcons_eq, ← hidx]
    congr 1
  rw [hre]
  rw [pivotalProb_eq_bernoulliAverage]
  refine bernoulliAverage_mono hp.1 hp.2 fun x => ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have hle0 : (Function.update (drop0 x) j0 false) ∘ mergeFirstTwo n hn ≤
        Function.update x i0 false := by
      intro k
      simp only [Function.comp_apply, mergeFirstTwo, j0, i0]
      by_cases hk0 : k.1 = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk]; simp
      · by_cases hk1 : k.1 = 1
        · have hsub : (⟨k.1 - 1, by omega⟩ : Fin (2 * n - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub, Function.update_self]
          exact Bool.false_le _
        · have hne0 : (⟨k.1 - 1, by omega⟩ : Fin (2 * n - 1)) ≠ ⟨0, by omega⟩ := by
            intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
          have hnek : k ≠ ⟨0, by omega⟩ := by intro h; exact hk0 (congrArg Fin.val h)
          rw [Function.update_of_ne hne0, Function.update_of_ne hnek]
          have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp only; omega)
          simp [drop0, hidx]
    have hle1 : Function.update x i0 true ≤
        (Function.update (drop0 x) j0 true) ∘ mergeFirstTwo n hn := by
      intro k
      simp only [Function.comp_apply, mergeFirstTwo, j0, i0]
      by_cases hk0 : k.1 = 0
      · have hk : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hk]; simp
      · by_cases hk1 : k.1 = 1
        · have hsub : (⟨k.1 - 1, by omega⟩ : Fin (2 * n - 1)) = ⟨0, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hsub, Function.update_self]
          exact Bool.le_true _
        · have hne0 : (⟨k.1 - 1, by omega⟩ : Fin (2 * n - 1)) ≠ ⟨0, by omega⟩ := by
            intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
          have hnek : k ≠ ⟨0, by omega⟩ := by intro h; exact hk0 (congrArg Fin.val h)
          rw [Function.update_of_ne hne0, Function.update_of_ne hnek]
          have hidx : (⟨k.1 - 1 + 1, by omega⟩ : Fin (2 * n)) = k := Fin.ext (by dsimp only; omega)
          simp [drop0, hidx]
    have hf0 := hf hle0
    have hf1 := hf hle1
    rw [h1.1] at hf0
    rw [h1.2] at hf1
    constructor
    · change f ((Function.update (drop0 x) j0 false) ∘ mergeFirstTwo n hn) = false
      cases hval : f ((Function.update (drop0 x) j0 false) ∘ mergeFirstTwo n hn)
      · rfl
      · rw [hval] at hf0; exact absurd hf0 (by decide)
    · change f ((Function.update (drop0 x) j0 true) ∘ mergeFirstTwo n hn) = true
      cases hval : f ((Function.update (drop0 x) j0 true) ∘ mergeFirstTwo n hn)
      · rw [hval] at hf1; exact absurd hf1 (by decide)
      · rfl
  · norm_num
  · exact le_rfl

/-- **Lemma 15.** Merging coordinates `0` and `1` of a monotone Boolean function `f` via
`π₁(i) = max(i - 1, 1)` (0-indexed `mergeFirstTwo n hn`) preserves at least half the Shapley
value of coordinate `0` (in fact `Φ_{f'}(0) ≥ Φ_f(0)`). -/
theorem lemma15_merge_two {n : ℕ} (hn : 0 < n) {f : (Fin (2 * n) → Bool) → Bool}
    (hf : Monotone f) {lam : ℝ} (hlam : lam ≤ shapleyValue f ⟨0, by omega⟩) :
    lam / 2 ≤ shapleyValue (minorOf f (mergeFirstTwo n hn)) ⟨0, by omega⟩ := by
  have hsharp := shapleyValue_le_minorOf_mergeFirstTwo hn hf
  have hnn := shapleyValue_nonneg f ⟨0, by omega⟩
  linarith

/-- **Local LYM inequality** on the subsets of a ground set `E : Finset α`: for any upward-closed
family `𝒰 ⊆ E.powerset`, the level density `|𝒰 ∩ (E choose k)| / C(|E|, k)` is nondecreasing in
`k` for `0 ≤ k ≤ |E|`. -/
private theorem local_lym_upset {α : Type*} {E : Finset α}
    {U : Finset (Finset α)} (hUE : ∀ S ∈ U, S ⊆ E)
    (hUp : ∀ S ∈ U, ∀ T, S ⊆ T → T ⊆ E → T ∈ U) {k : ℕ} (hk : k < E.card) :
    ((U.filter fun S => S.card = k).card : ℝ) / (E.card.choose k : ℝ) ≤
      ((U.filter fun T => T.card = k + 1).card : ℝ) / (E.card.choose (k + 1) : ℝ) := by
  classical
  let Uk := U.filter fun S => S.card = k
  let Uk1 := U.filter fun T => T.card = k + 1
  -- Double count pairs `(S, T) ∈ Uk ×ˢ Uk1` with `S ⊆ T`.
  let P := (Uk ×ˢ Uk1).filter fun p => p.1 ⊆ p.2
  have hlow : (E.card - k) * Uk.card ≤ P.card := by
    have hfib : P.card = ∑ S ∈ Uk, (Uk1.filter fun T => S ⊆ T).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Uk)
        (fun p hp => (mem_product.1 (mem_filter.1 hp).1).1)]
      refine sum_congr rfl fun S hS => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product] at hp
        exact mem_filter.2 ⟨hp.1.1.2, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (mem_filter.1 hp₁).2
        have h2 := (mem_filter.1 hp₂).2
        exact Prod.ext (h1.trans h2.symm) h
      · intro T hT
        simp only [mem_filter] at hT
        exact ⟨(S, T), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hS, hT.1⟩, hT.2⟩, rfl⟩, rfl⟩
    rw [hfib]
    have hge : ∀ S ∈ Uk, E.card - k ≤ (Uk1.filter fun T => S ⊆ T).card := fun S hS => by
      have hSU : S ∈ U := (mem_filter.1 hS).1
      have hSk : S.card = k := (mem_filter.1 hS).2
      have hSE : S ⊆ E := hUE S hSU
      have hcard : (E \ S).card = E.card - k := by
        rw [card_sdiff, Finset.inter_eq_left.2 hSE, hSk]
      rw [← hcard]
      refine Finset.card_le_card_of_injOn (fun a => insert a S) ?_ ?_
      · intro a ha
        simp only [mem_coe, mem_sdiff] at ha
        simp only [mem_coe, mem_filter, Uk1]
        refine ⟨⟨hUp S hSU (insert a S) (subset_insert a S) (insert_subset ha.1 hSE),
          by rw [card_insert_of_notMem ha.2, hSk]⟩, subset_insert a S⟩
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [mem_coe, mem_sdiff] at ha₁ ha₂
        dsimp only at heq
        have hmem : a₁ ∈ insert a₂ S := by rw [← heq]; exact mem_insert_self a₁ S
        rcases mem_insert.1 hmem with rfl | hS1
        · rfl
        · exact absurd hS1 ha₁.2
    calc (E.card - k) * Uk.card
        = ∑ _S ∈ Uk, (E.card - k) := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ Uk, (Uk1.filter fun T => S ⊆ T).card := sum_le_sum hge
  have hhigh : P.card ≤ (k + 1) * Uk1.card := by
    have hfib : P.card = ∑ T ∈ Uk1, (Uk.filter fun S => S ⊆ T).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Uk1)
        (fun p hp => (mem_product.1 (mem_filter.1 hp).1).2)]
      refine sum_congr rfl fun T hT => ?_
      rw [← Finset.card_eq_sum_ones]
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_product] at hp
        exact mem_filter.2 ⟨hp.1.1.1, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (mem_filter.1 hp₁).2
        have h2 := (mem_filter.1 hp₂).2
        exact Prod.ext h (h1.trans h2.symm)
      · intro S hS
        simp only [mem_filter] at hS
        exact ⟨(S, T), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨hS.1, hT⟩, hS.2⟩, rfl⟩, rfl⟩
    rw [hfib]
    have hle : ∀ T ∈ Uk1, (Uk.filter fun S => S ⊆ T).card ≤ k + 1 := fun T hT => by
      have hTk : T.card = k + 1 := (mem_filter.1 hT).2
      rw [← hTk]
      refine (Finset.card_le_card_of_injOn (t := T.powersetCard 1) (fun S => T \ S) ?_ ?_).trans ?_
      · intro S hS
        simp only [mem_coe, mem_filter] at hS
        have hSk : S.card = k := (mem_filter.1 hS.1).2
        have hc : (T \ S).card = 1 := by
          rw [card_sdiff, Finset.inter_eq_left.2 hS.2, hTk, hSk]; omega
        exact mem_coe.2 (mem_powersetCard.2 ⟨sdiff_subset, hc⟩)
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [mem_coe, mem_filter] at hS₁ hS₂
        dsimp only at heq
        ext x
        constructor
        · intro hx
          have hxT := hS₁.2 hx
          by_contra hx2
          have : x ∈ T \ S₂ := mem_sdiff.2 ⟨hxT, hx2⟩
          rw [← heq] at this
          exact (mem_sdiff.1 this).2 hx
        · intro hx
          have hxT := hS₂.2 hx
          by_contra hx1
          have : x ∈ T \ S₁ := mem_sdiff.2 ⟨hxT, hx1⟩
          rw [heq] at this
          exact (mem_sdiff.1 this).2 hx
      · rw [Finset.card_powersetCard, Nat.choose_one_right]
    calc ∑ T ∈ Uk1, (Uk.filter fun S => S ⊆ T).card
        ≤ ∑ _T ∈ Uk1, (k + 1) := sum_le_sum hle
      _ = (k + 1) * Uk1.card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hcomb : (E.card - k) * Uk.card ≤ (k + 1) * Uk1.card := hlow.trans hhigh
  have hchoose_id : (k + 1) * E.card.choose (k + 1) = (E.card - k) * E.card.choose k := by
    have := Nat.add_one_mul_choose_eq E.card k
    -- `Nat.choose_succ_right_eq`: `C(m, k+1) * (k+1) = C(m, k) * (m - k)`
    have h2 := Nat.choose_succ_right_eq E.card k
    linarith
  have hpos1 : (0 : ℝ) < (E.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk.le
  have hpos2 : (0 : ℝ) < (E.card.choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hcombR : ((E.card - k : ℕ) : ℝ) * (Uk.card : ℝ) ≤ (k + 1 : ℝ) * (Uk1.card : ℝ) := by
    exact_mod_cast hcomb
  have hcidR : (k + 1 : ℝ) * (E.card.choose (k + 1) : ℝ) =
      ((E.card - k : ℕ) : ℝ) * (E.card.choose k : ℝ) := by
    exact_mod_cast hchoose_id
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hmk : (0 : ℝ) < ((E.card - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hk
  nlinarith

/-- **Lemma 16.** For a monotone Boolean function `f' : (Fin (2 * n - 1) → Bool) → Bool` with
`Φ_{f'}(0) ≥ λ` and `λ ≥ 1 / n`, the average even-level density satisfies
`(∑_{j=0}^{n-1} μ'(2j)) / n ≥ λ / 4`. -/
theorem lemma16_even_levels {n : ℕ} (hn : 0 < n) {f' : (Fin (2 * n - 1) → Bool) → Bool}
    (hf' : Monotone f') {lam : ℝ} (hPhi : lam ≤ shapleyValue f' ⟨0, by omega⟩)
    (hlam : 1 / (n : ℝ) ≤ lam) :
    lam / 4 ≤ (∑ j ∈ Finset.range n, levelDensity f' ⟨0, by omega⟩ (2 * j)) / (n : ℝ) := by
  let i0 : Fin (2 * n - 1) := ⟨0, by omega⟩
  let E : Finset (Fin (2 * n - 1)) := Finset.univ.erase i0
  have hEcard : E.card = 2 * n - 2 := by
    rw [card_erase_of_mem (mem_univ i0), card_univ, Fintype.card_fin]; omega
  let U : Finset (Finset (Fin (2 * n - 1))) :=
    E.powerset.filter fun S => f' (indVec (insert i0 S)) = true
  let V : Finset (Finset (Fin (2 * n - 1))) :=
    E.powerset.filter fun S => f' (indVec S) = true
  have hU_sub : ∀ S ∈ U, S ⊆ E := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hV_sub : ∀ S ∈ V, S ⊆ E := fun S hS => mem_powerset.1 (mem_filter.1 hS).1
  have hU_up : ∀ S ∈ U, ∀ T, S ⊆ T → T ⊆ E → T ∈ U := fun S hS T hST hTE => by
    refine mem_filter.2 ⟨mem_powerset.2 hTE, ?_⟩
    have hle := hf' (monotone_indVec (insert_subset_insert i0 hST))
    rw [(mem_filter.1 hS).2] at hle
    cases h : f' (indVec (insert i0 T))
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  have hV_up : ∀ S ∈ V, ∀ T, S ⊆ T → T ⊆ E → T ∈ V := fun S hS T hST hTE => by
    refine mem_filter.2 ⟨mem_powerset.2 hTE, ?_⟩
    have hle := hf' (monotone_indVec hST)
    rw [(mem_filter.1 hS).2] at hle
    cases h : f' (indVec T)
    · rw [h] at hle; exact absurd hle (by decide)
    · rfl
  let u : ℕ → ℝ := fun k => ((U.filter fun S => S.card = k).card : ℝ) / ((2 * n - 2).choose k : ℝ)
  let v : ℕ → ℝ := fun k => ((V.filter fun S => S.card = k).card : ℝ) / ((2 * n - 2).choose k : ℝ)
  have hu_mono : ∀ k < 2 * n - 2, u k ≤ u (k + 1) := fun k hk => by
    simpa only [u, hEcard] using local_lym_upset hU_sub hU_up (hEcard.symm ▸ hk)
  have hv_mono : ∀ k < 2 * n - 2, v k ≤ v (k + 1) := fun k hk => by
    simpa only [v, hEcard] using local_lym_upset hV_sub hV_up (hEcard.symm ▸ hk)
  have hmu_eq : ∀ k ≤ 2 * n - 2, levelDensity f' i0 k = u k - v k := fun k hk => by
    rw [levelDensity_eq_div]
    unfold u v
    have hVsubU : V.filter (fun S => S.card = k) ⊆ U.filter (fun S => S.card = k) := by
      intro S hS
      simp only [mem_filter, V, U] at hS ⊢
      refine ⟨⟨hS.1.1, ?_⟩, hS.2⟩
      have hle := hf' (monotone_indVec (subset_insert i0 S))
      rw [hS.1.2] at hle
      cases h : f' (indVec (insert i0 S))
      · rw [h] at hle; exact absurd hle (by decide)
      · rfl
    have hB_eq : (boundary f' i0).filter (fun S => S.card = k) =
        (U.filter fun S => S.card = k) \ (V.filter fun S => S.card = k) := by
      ext S
      simp only [mem_filter, mem_sdiff, mem_boundary_iff, U, V, mem_powerset, E, subset_erase,
        subset_univ, true_and]
      constructor
      · rintro ⟨⟨hi, hf0, hf1⟩, hcard⟩
        exact ⟨⟨⟨hi, hf1⟩, hcard⟩, fun h => by rw [hf0] at h; exact absurd h.1.2 (by decide)⟩
      · rintro ⟨⟨⟨hi, hf1⟩, hcard⟩, hnotV⟩
        refine ⟨⟨hi, ?_, hf1⟩, hcard⟩
        cases h : f' (indVec S)
        · rfl
        · exfalso; exact hnotV ⟨⟨hi, h⟩, hcard⟩
    have hsub_idx : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    rw [hsub_idx, hB_eq, card_sdiff, Finset.inter_eq_left.2 hVsubU,
      Nat.cast_sub (card_le_card hVsubU), sub_div]
  have hv_bounds : ∀ k ≤ 2 * n - 2, 0 ≤ v k ∧ v k ≤ 1 := fun k hk => by
    constructor
    · unfold v; positivity
    · unfold v
      have hpos : (0 : ℝ) < ((2 * n - 2).choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
      rw [div_le_one hpos]
      have hsub : V.filter (fun S => S.card = k) ⊆ E.powersetCard k := fun S hS => by
        simp only [mem_filter, V, mem_powerset, mem_powersetCard] at hS ⊢
        exact ⟨hS.1.1, hS.2⟩
      have hle := card_le_card hsub
      rw [card_powersetCard, hEcard] at hle
      exact_mod_cast hle
  -- Relate `shapleyValue` to the sum of even and odd levels.
  have hPhi_eq := shapleyValue_eq_avg_levelDensity f' i0
  have htot : ((2 * n - 1 : ℕ) : ℝ) * lam ≤
      ∑ k ∈ Finset.range (2 * n - 1), levelDensity f' i0 k := by
    have hpos : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
    rw [hPhi_eq, le_div_iff₀ hpos] at hPhi
    linarith
  -- Case split on `n = 1` vs `n ≥ 2`.
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.mul_one, Nat.reduceSub, range_one, sum_singleton, Nat.cast_one, div_one,
      mul_zero] at htot ⊢
    have hnn : 0 ≤ lam := by linarith
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hsplit : ∑ k ∈ Finset.range (2 * n - 1), levelDensity f' i0 k =
        (∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j)) +
        (∑ j ∈ Finset.range (n - 1), levelDensity f' i0 (2 * j + 1)) := by
      -- Induction on `n` for `∑_{k < 2n-1} g k = ∑_{j < n} g (2j) + ∑_{j < n-1} g (2j+1)`.
      have hgen : ∀ m : ℕ, 1 ≤ m → ∀ g : ℕ → ℝ,
          ∑ k ∈ Finset.range (2 * m - 1), g k =
            (∑ j ∈ Finset.range m, g (2 * j)) + (∑ j ∈ Finset.range (m - 1), g (2 * j + 1)) := by
        intro m hm g
        induction m with
        | zero => omega
        | succ m ih =>
          cases m with
          | zero => simp
          | succ r =>
            have h1 : 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 2 := by omega
            have hsub1 : r + 1 - 1 = r := by omega
            have hsub2 : r + 2 - 1 = r + 1 := by omega
            have ha : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
            have hb : 2 * (r + 1) - 1 + 1 = 2 * (r + 1) := by omega
            rw [h1, sum_range_succ, sum_range_succ, ih (by omega), hsub1, hsub2, hb, ha,
              Finset.sum_range_succ (f := fun j => g (2 * j)) (r + 1),
              Finset.sum_range_succ (f := fun j => g (2 * j + 1)) r]
            ring
      exact hgen n hn (levelDensity f' i0)
    -- Bound each odd term `μ(2j + 1) ≤ μ(2j + 2) + (v(2j + 2) - v(2j))`.
    have hodd_le : ∀ j ∈ Finset.range (n - 1),
        levelDensity f' i0 (2 * j + 1) ≤
          levelDensity f' i0 (2 * (j + 1)) + (v (2 * (j + 1)) - v (2 * j)) := fun j hj => by
      rw [mem_range] at hj
      rw [hmu_eq (2 * j + 1) (by omega), hmu_eq (2 * (j + 1)) (by omega)]
      have hu1 := hu_mono (2 * j + 1) (by omega)
      have hv1 := hv_mono (2 * j) (by omega)
      have hidx : 2 * j + 1 + 1 = 2 * (j + 1) := by omega
      rw [hidx] at hu1
      linarith
    have htele : ∑ j ∈ Finset.range (n - 1), (v (2 * (j + 1)) - v (2 * j)) =
        v (2 * (n - 1)) - v 0 := by
      have hgen : ∀ m : ℕ, ∑ j ∈ Finset.range m, (v (2 * (j + 1)) - v (2 * j)) =
          v (2 * m) - v 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [sum_range_succ, ih]; ring
      exact hgen (n - 1)
    have hsum_odd : ∑ j ∈ Finset.range (n - 1), levelDensity f' i0 (2 * j + 1) ≤
        (∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j)) + 1 := by
      have h1 := sum_le_sum hodd_le
      rw [sum_add_distrib, htele] at h1
      have hshift : ∑ j ∈ Finset.range (n - 1), levelDensity f' i0 (2 * (j + 1)) ≤
          ∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j) := by
        have hEq : ∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j) =
            levelDensity f' i0 0 +
              ∑ j ∈ Finset.range (n - 1), levelDensity f' i0 (2 * (j + 1)) := by
          have hsr := sum_range_succ' (fun j => levelDensity f' i0 (2 * j)) (n - 1)
          rw [Nat.sub_add_cancel hn] at hsr
          simpa [add_comm] using hsr
        have h0nn : 0 ≤ levelDensity f' i0 0 := by rw [levelDensity_eq_div]; positivity
        linarith
      have hvhi := (hv_bounds (2 * (n - 1)) (by omega)).2
      have hvlo := (hv_bounds 0 (by omega)).1
      linarith
    have h2S : ((2 * n - 1 : ℕ) : ℝ) * lam ≤
        2 * (∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j)) + 1 := by
      linarith [htot, hsplit, hsum_odd]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hnl : 1 ≤ (n : ℝ) * lam := by
      rw [div_le_iff₀ hn_pos] at hlam
      linarith
    have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
      have : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub this]; push_cast; ring
    rw [hcast] at h2S
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlam_pos : 0 < lam := by
      have : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      linarith
    -- `2S ≥ (2n - 1)λ - 1 = (n - 1)λ + (nλ - 1) ≥ (n - 1)λ ≥ (n/2)λ`
    have hfinal : (n : ℝ) * lam / 2 ≤ 2 * (∑ j ∈ Finset.range n, levelDensity f' i0 (2 * j)) := by
      nlinarith
    rw [le_div_iff₀ hn_pos]
    linarith

/-- The finite set of 2-to-1 pairings `π₂ : Fin (2 * n - 1) → Fin n` fixing `0` uniquely
(so `|π₂⁻¹(0)| = 1` with `π₂(0) = 0`, and `|π₂⁻¹(i)| = 2` for all `i ≠ 0`), as in Lemma 17. -/
@[expose] def fixedZeroTwoToOne (n : ℕ) (hn : 0 < n) : Finset (Fin (2 * n - 1) → Fin n) :=
  Finset.univ.filter fun π₂ =>
    π₂ ⟨0, by omega⟩ = ⟨0, hn⟩ ∧
    (Finset.univ.filter fun j => π₂ j = ⟨0, hn⟩).card = 1 ∧
    ∀ i : Fin n, i ≠ ⟨0, hn⟩ → (Finset.univ.filter fun j => π₂ j = i).card = 2

/-- The canonical element of `fixedZeroTwoToOne n hn`: `0 ↦ 0` and `j ↦ (j + 1) / 2`. -/
@[expose] def canonicalFixedZeroTwoToOne (n : ℕ) (hn : 0 < n) (j : Fin (2 * n - 1)) : Fin n :=
  ⟨(j.1 + 1) / 2, by omega⟩

theorem canonicalFixedZeroTwoToOne_mem (n : ℕ) (hn : 0 < n) :
    canonicalFixedZeroTwoToOne n hn ∈ fixedZeroTwoToOne n hn := by
  simp only [fixedZeroTwoToOne, mem_filter, mem_univ, true_and]
  refine ⟨by ext; simp [canonicalFixedZeroTwoToOne], ?_, ?_⟩
  · have hEq : (Finset.univ.filter fun j : Fin (2 * n - 1) =>
        canonicalFixedZeroTwoToOne n hn j = ⟨0, hn⟩) = {⟨0, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
        canonicalFixedZeroTwoToOne]
      omega
    rw [hEq, card_singleton]
  · intro i hi
    have hi0 : 0 < i.1 := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
    have hEq : (Finset.univ.filter fun j : Fin (2 * n - 1) =>
        canonicalFixedZeroTwoToOne n hn j = i) =
        {⟨2 * i.1 - 1, by omega⟩, ⟨2 * i.1, by omega⟩} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff,
        canonicalFixedZeroTwoToOne]
      omega
    rw [hEq, card_pair]
    intro h
    have hval : 2 * i.1 - 1 = 2 * i.1 := congrArg Fin.val h
    omega

theorem fixedZeroTwoToOne_nonempty (n : ℕ) (hn : 0 < n) :
    (fixedZeroTwoToOne n hn).Nonempty :=
  ⟨canonicalFixedZeroTwoToOne n hn, canonicalFixedZeroTwoToOne_mem n hn⟩

/-- Preimage of a subset `S ⊆ Fin n \ {0}` under `π₂ ∈ fixedZeroTwoToOne n hn` has size `2 * |S|`
and avoids `0`. -/
private theorem preimage_fixedZeroTwoToOne {n : ℕ} (hn : 0 < n)
    {π₂ : Fin (2 * n - 1) → Fin n} (hπ : π₂ ∈ fixedZeroTwoToOne n hn)
    {S : Finset (Fin n)} (hS : ⟨0, hn⟩ ∉ S) :
    ⟨0, by omega⟩ ∉ (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S) ∧
    (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S).card = 2 * S.card := by
  simp only [fixedZeroTwoToOne, mem_filter, mem_univ, true_and] at hπ
  constructor
  · simp [hπ.1, hS]
  · have hEq : (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S) =
        S.biUnion fun i => Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x = i := by
      ext x; simp
    rw [hEq, card_biUnion]
    · rw [sum_congr rfl fun i hi => hπ.2.2 i (fun h => hS (h ▸ hi)), sum_const, smul_eq_mul,
        mul_comm]
    · intro i₁ _ i₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_filter, mem_univ, true_and] at hx1 hx2
      exact hne (hx1.symm.trans hx2)

/-- For `π₂ ∈ fixedZeroTwoToOne n hn` and `S ⊆ Fin n \ {0}`, `S ∈ ℬ_{minorOf f' π₂}(0)` iff
`π₂⁻¹(S) ∈ ℬ_{f'}(0)`. -/
private theorem mem_boundary_minorOf_fixedZero_iff {n : ℕ} (hn : 0 < n)
    (f' : (Fin (2 * n - 1) → Bool) → Bool) {π₂ : Fin (2 * n - 1) → Fin n}
    (hπ : π₂ ∈ fixedZeroTwoToOne n hn) {S : Finset (Fin n)} (hS : ⟨0, hn⟩ ∉ S) :
    S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩ ↔
      (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S) ∈ boundary f' ⟨0, by omega⟩ := by
  have hπ0 := (mem_filter.1 hπ).2
  have hpre0 := (preimage_fixedZeroTwoToOne hn hπ hS).1
  simp only [mem_boundary_iff, minorOf_apply, hS, hpre0]
  have hvec0 : indVec S ∘ π₂ = indVec (Finset.univ.filter fun x => π₂ x ∈ S) := by
    funext x; simp [indVec_apply]
  have hvec1 : indVec (insert ⟨0, hn⟩ S) ∘ π₂ =
      indVec (insert ⟨0, by omega⟩ (Finset.univ.filter fun x => π₂ x ∈ S)) := by
    funext x
    simp only [Function.comp_apply, indVec_apply, mem_insert, mem_filter, mem_univ, true_and]
    congr 1
    apply propext
    constructor
    · rintro (h0 | hmem)
      · left
        have hsing : (Finset.univ.filter fun j : Fin (2 * n - 1) => π₂ j = ⟨0, hn⟩) =
            {⟨0, by omega⟩} := by
          apply eq_singleton_iff_unique_mem.2
          refine ⟨mem_filter.2 ⟨mem_univ _, hπ0.1⟩, fun j hj => ?_⟩
          have hcard := hπ0.2.1
          have hmem0 : (⟨0, by omega⟩ : Fin (2 * n - 1)) ∈
              Finset.univ.filter fun j => π₂ j = ⟨0, hn⟩ := mem_filter.2 ⟨mem_univ _, hπ0.1⟩
          exact (Finset.card_le_one.1 hcard.le) _ hj _ hmem0
        have hxmem : x ∈ Finset.univ.filter fun j : Fin (2 * n - 1) => π₂ j = ⟨0, hn⟩ :=
          mem_filter.2 ⟨mem_univ _, h0⟩
        rw [hsing, mem_singleton] at hxmem
        exact hxmem
      · exact Or.inr hmem
    · rintro (rfl | hmem)
      · exact Or.inl hπ0.1
      · exact Or.inr hmem
  rw [hvec0, hvec1]

/-- Under a uniformly random `π₂ ∈ fixedZeroTwoToOne n hn`, the preimage `π₂⁻¹(S)` of any fixed
`S ⊆ Fin n \ {0}` of size `j` is uniformly distributed over all `2j`-subsets of `Fin (2n-1) \ {0}`.
-/
private theorem card_fixedZeroTwoToOne_preimage_eq {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n)} (hS : ⟨0, hn⟩ ∉ S) {T : Finset (Fin (2 * n - 1))}
    (hT0 : ⟨0, by omega⟩ ∉ T) (hTcard : T.card = 2 * S.card) :
    ((fixedZeroTwoToOne n hn).filter fun π₂ =>
        (Finset.univ.filter fun x => π₂ x ∈ S) = T).card * ((2 * n - 2).choose (2 * S.card)) =
      (fixedZeroTwoToOne n hn).card := by
  classical
  let E : Finset (Fin (2 * n - 1)) := Finset.univ.erase ⟨0, by omega⟩
  have hEcard : E.card = 2 * n - 2 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  let Sets := E.powersetCard (2 * S.card)
  have hSets_card : Sets.card = (2 * n - 2).choose (2 * S.card) := by
    rw [card_powersetCard, hEcard]
  have hTmem : T ∈ Sets := mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, hT0⟩, hTcard⟩
  -- For every `T' ∈ Sets`, construct a permutation `σ` of `Fin (2*n-1)` fixing `0` and sending
  -- `T` to `T'`, inducing a bijection between the fibers over `T` and `T'`.
  have hconst : ∀ T' ∈ Sets,
      ((fixedZeroTwoToOne n hn).filter fun π₂ =>
          (Finset.univ.filter fun x => π₂ x ∈ S) = T').card =
      ((fixedZeroTwoToOne n hn).filter fun π₂ =>
          (Finset.univ.filter fun x => π₂ x ∈ S) = T).card := fun T' hT' => by
    have hT'sub : T' ⊆ E := (mem_powersetCard.1 hT').1
    have hT'0 : ⟨0, by omega⟩ ∉ T' := (subset_erase.1 hT'sub).2
    have hT'card : T'.card = 2 * S.card := (mem_powersetCard.1 hT').2
    have hTsub : T ⊆ E := (mem_powersetCard.1 hTmem).1
    have hcomp_card : (E \ T).card = (E \ T').card := by
      rw [card_sdiff, card_sdiff, Finset.inter_eq_left.2 hTsub, Finset.inter_eq_left.2 hT'sub,
        hTcard, hT'card]
    let eT : ↥T ≃ ↥T' := Fintype.equivOfCardEq (by simp [hTcard, hT'card])
    let eC : ↥(E \ T) ≃ ↥(E \ T') :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcomp_card])
    -- Build `σ : Equiv.Perm (Fin (2 * n - 1))` fixing `0` and mapping `T` onto `T'`.
    let fwd : Fin (2 * n - 1) → Fin (2 * n - 1) := fun x =>
      if h1 : x = ⟨0, by omega⟩ then ⟨0, by omega⟩
      else if h2 : x ∈ T then (eT ⟨x, h2⟩).1
      else (eC ⟨x, mem_sdiff.2 ⟨mem_erase.2 ⟨h1, mem_univ _⟩, h2⟩⟩).1
    let bwd : Fin (2 * n - 1) → Fin (2 * n - 1) := fun y =>
      if h1 : y = ⟨0, by omega⟩ then ⟨0, by omega⟩
      else if h2 : y ∈ T' then (eT.symm ⟨y, h2⟩).1
      else (eC.symm ⟨y, mem_sdiff.2 ⟨mem_erase.2 ⟨h1, mem_univ _⟩, h2⟩⟩).1
    have hleft : Function.LeftInverse bwd fwd := by
      intro x
      dsimp only [fwd]
      by_cases h1 : x = ⟨0, by omega⟩
      · subst h1; simp [bwd]
      · simp only [dite_eq_right h1]
        by_cases h2 : x ∈ T
        · simp only [dite_eq_left h2]
          have hmem : (eT ⟨x, h2⟩).1 ∈ T' := (eT _).2
          have hne0 : (eT ⟨x, h2⟩).1 ≠ ⟨0, by omega⟩ := fun h => hT'0 (h ▸ hmem)
          simp only [bwd, dite_eq_right hne0, dite_eq_left hmem, Subtype.coe_eta,
            Equiv.symm_apply_apply]
        · simp only [dite_eq_right h2]
          have hmem : (eC ⟨x, mem_sdiff.2 ⟨mem_erase.2 ⟨h1, mem_univ _⟩, h2⟩⟩).1 ∈ E \ T' :=
            (eC _).2
          have hnotT' : (eC _).1 ∉ T' := (mem_sdiff.1 hmem).2
          have hne0 : (eC _).1 ≠ ⟨0, by omega⟩ := (mem_erase.1 (mem_sdiff.1 hmem).1).1
          simp only [bwd, dite_eq_right hne0, dite_eq_right hnotT', Subtype.coe_eta,
            Equiv.symm_apply_apply]
    have hright : Function.RightInverse bwd fwd := by
      intro y
      dsimp only [bwd]
      by_cases h1 : y = ⟨0, by omega⟩
      · subst h1; simp [fwd]
      · simp only [dite_eq_right h1]
        by_cases h2 : y ∈ T'
        · simp only [dite_eq_left h2]
          have hmem : (eT.symm ⟨y, h2⟩).1 ∈ T := (eT.symm _).2
          have hne0 : (eT.symm ⟨y, h2⟩).1 ≠ ⟨0, by omega⟩ := fun h => hT0 (h ▸ hmem)
          simp only [fwd, dite_eq_right hne0, dite_eq_left hmem, Subtype.coe_eta,
            Equiv.apply_symm_apply]
        · simp only [dite_eq_right h2]
          have hmem : (eC.symm ⟨y, mem_sdiff.2 ⟨mem_erase.2 ⟨h1, mem_univ _⟩, h2⟩⟩).1 ∈ E \ T :=
            (eC.symm _).2
          have hnotT : (eC.symm _).1 ∉ T := (mem_sdiff.1 hmem).2
          have hne0 : (eC.symm _).1 ≠ ⟨0, by omega⟩ := (mem_erase.1 (mem_sdiff.1 hmem).1).1
          simp only [fwd, dite_eq_right hne0, dite_eq_right hnotT, Subtype.coe_eta,
            Equiv.apply_symm_apply]
    let σ : Equiv.Perm (Fin (2 * n - 1)) := ⟨fwd, bwd, hleft, hright⟩
    have hσ0 : σ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by simp [σ, fwd]
    have hσT : ∀ x, σ x ∈ T' ↔ x ∈ T := fun x => by
      change fwd x ∈ T' ↔ x ∈ T
      dsimp only [fwd]
      by_cases h1 : x = ⟨0, by omega⟩
      · subst h1; simp [hT0, hT'0]
      · simp only [dite_eq_right h1]
        by_cases h2 : x ∈ T
        · simp only [dite_eq_left h2]; exact iff_of_true (eT _).2 h2
        · simp only [dite_eq_right h2]
          exact iff_of_false (mem_sdiff.1 (eC _).2).2 h2
    have hcomp_mem : ∀ π₂ ∈ fixedZeroTwoToOne n hn, (π₂ ∘ σ) ∈ fixedZeroTwoToOne n hn := by
      intro π₂ hπ₂
      simp only [fixedZeroTwoToOne, mem_filter, mem_univ, true_and] at hπ₂ ⊢
      refine ⟨by simp [hσ0, hπ₂.1], ?_, ?_⟩
      · have hbij : (Finset.univ.filter fun j => (π₂ ∘ σ) j = ⟨0, hn⟩).card =
            (Finset.univ.filter fun j => π₂ j = ⟨0, hn⟩).card :=
          Finset.card_bij (fun j _ => σ j) (fun _ hj => by simpa using hj)
            (fun _ _ _ _ h => σ.injective h)
            (fun k hk => ⟨σ.symm k, by simpa using hk, σ.apply_symm_apply k⟩)
        rw [hbij, hπ₂.2.1]
      · intro i hi
        have hbij : (Finset.univ.filter fun j => (π₂ ∘ σ) j = i).card =
            (Finset.univ.filter fun j => π₂ j = i).card :=
          Finset.card_bij (fun j _ => σ j) (fun _ hj => by simpa using hj)
            (fun _ _ _ _ h => σ.injective h)
            (fun k hk => ⟨σ.symm k, by simpa using hk, σ.apply_symm_apply k⟩)
        rw [hbij, hπ₂.2.2 i hi]
    refine Finset.card_bij (fun π₂ _ => π₂ ∘ σ) ?_ ?_ ?_
    · intro π₂ hπ₂
      simp only [mem_filter] at hπ₂ ⊢
      refine ⟨hcomp_mem π₂ hπ₂.1, ?_⟩
      ext x
      simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
      have hx : π₂ (σ x) ∈ S ↔ σ x ∈ T' := by
        rw [← hπ₂.2]; simp
      exact hx.trans (hσT x)
    · intro π₁ _ π₂ _ h
      funext y
      have := congrFun h (σ.symm y)
      simpa using this
    · intro π₂ hπ₂
      simp only [mem_filter] at hπ₂
      have hinv_mem : (π₂ ∘ σ.symm) ∈ fixedZeroTwoToOne n hn := by
        have hσs0 : σ.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
          rw [Equiv.symm_apply_eq]; exact hσ0.symm
        simp only [fixedZeroTwoToOne, mem_filter, mem_univ, true_and] at hπ₂ ⊢
        refine ⟨by simp [hσs0, hπ₂.1.1], ?_, ?_⟩
        · have hbij : (Finset.univ.filter fun j => (π₂ ∘ σ.symm) j = ⟨0, hn⟩).card =
              (Finset.univ.filter fun j => π₂ j = ⟨0, hn⟩).card :=
            Finset.card_bij (fun j _ => σ.symm j) (fun _ hj => by simpa using hj)
              (fun _ _ _ _ h => σ.symm.injective h)
              (fun k hk => ⟨σ k, by simpa using hk, σ.symm_apply_apply k⟩)
          rw [hbij, hπ₂.1.2.1]
        · intro i hi
          have hbij : (Finset.univ.filter fun j => (π₂ ∘ σ.symm) j = i).card =
              (Finset.univ.filter fun j => π₂ j = i).card :=
            Finset.card_bij (fun j _ => σ.symm j) (fun _ hj => by simpa using hj)
              (fun _ _ _ _ h => σ.symm.injective h)
              (fun k hk => ⟨σ k, by simpa using hk, σ.symm_apply_apply k⟩)
          rw [hbij, hπ₂.1.2.2 i hi]
      refine ⟨π₂ ∘ σ.symm, mem_filter.2 ⟨hinv_mem, ?_⟩, ?_⟩
      · ext y
        simp only [mem_filter, mem_univ, true_and, Function.comp_apply]
        have hy : π₂ (σ.symm y) ∈ S ↔ σ.symm y ∈ T := by
          rw [← hπ₂.2]; simp
        rw [hy, ← hσT (σ.symm y), σ.apply_symm_apply]
      · funext x; simp
  -- Partition `fixedZeroTwoToOne n hn` by `T' = π₂⁻¹(S) ∈ Sets`.
  have hmaps : ∀ π₂ ∈ fixedZeroTwoToOne n hn,
      (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S) ∈ Sets := fun π₂ hπ => by
    have hpre := preimage_fixedZeroTwoToOne hn hπ hS
    exact mem_powersetCard.2 ⟨subset_erase.2 ⟨subset_univ _, hpre.1⟩, hpre.2⟩
  have hsum : (fixedZeroTwoToOne n hn).card =
      ∑ T' ∈ Sets, ((fixedZeroTwoToOne n hn).filter fun π₂ =>
        (Finset.univ.filter fun x => π₂ x ∈ S) = T').card := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun T' _ => (Finset.card_eq_sum_ones _).symm
  rw [hsum, sum_congr rfl hconst, sum_const, smul_eq_mul, hSets_card, mul_comm]

/-- **Lemma 17.** For a monotone Boolean function `f' : (Fin (2 * n - 1) → Bool) → Bool` with
`Φ_{f'}(0) ≥ λ ≥ 1 / n`, under a uniformly random pairing `π₂ ∈ fixedZeroTwoToOne n hn`, the
expected Shapley value of coordinate `0` in `g = minorOf f' π₂` is at least `λ / 4`. -/
theorem lemma17_random_pairing {n : ℕ} (hn : 0 < n) {f' : (Fin (2 * n - 1) → Bool) → Bool}
    (hf' : Monotone f') {lam : ℝ} (hPhi : lam ≤ shapleyValue f' ⟨0, by omega⟩)
    (hlam : 1 / (n : ℝ) ≤ lam) :
    lam / 4 ≤
      (∑ π₂ ∈ fixedZeroTwoToOne n hn, shapleyValue (minorOf f' π₂) ⟨0, hn⟩) /
        ((fixedZeroTwoToOne n hn).card : ℝ) := by
  have hcard_pos : (0 : ℝ) < ((fixedZeroTwoToOne n hn).card : ℝ) :=
    Nat.cast_pos.2 (fixedZeroTwoToOne_nonempty n hn).card_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  -- Compute `𝔼_{π₂}[levelDensity (minorOf f' π₂) 0 j] = levelDensity f' 0 (2 * j)`.
  have hexp_level : ∀ j ∈ Finset.range n,
      (∑ π₂ ∈ fixedZeroTwoToOne n hn, levelDensity (minorOf f' π₂) ⟨0, hn⟩ j) /
        ((fixedZeroTwoToOne n hn).card : ℝ) = levelDensity f' ⟨0, by omega⟩ (2 * j) := by
    intro j hj
    rw [mem_range] at hj
    let Ssets := (Finset.univ.erase (⟨0, hn⟩ : Fin n)).powersetCard j
    have hSsets_card : Ssets.card = (n - 1).choose j := by
      rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have hchoose1_pos : (0 : ℝ) < ((n - 1).choose j : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : j ≤ n - 1)
    have hchoose2_pos : (0 : ℝ) < ((2 * n - 2).choose (2 * j) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : 2 * j ≤ 2 * n - 2)
    have hsum_num : ∑ π₂ ∈ fixedZeroTwoToOne n hn,
        (((boundary (minorOf f' π₂) ⟨0, hn⟩).filter fun S => S.card = j).card : ℝ) =
        ∑ S ∈ Ssets,
          (((fixedZeroTwoToOne n hn).filter fun π₂ =>
              S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩).card : ℝ) := by
      have hsub : ∀ π₂ ∈ fixedZeroTwoToOne n hn,
          (boundary (minorOf f' π₂) ⟨0, hn⟩).filter (fun S => S.card = j) =
            Ssets.filter fun S => S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩ := fun π₂ _ => by
        ext S
        simp only [mem_filter, Ssets, mem_powersetCard, subset_erase, subset_univ, true_and,
          mem_boundary_iff]
        tauto
      calc ∑ π₂ ∈ fixedZeroTwoToOne n hn,
            (((boundary (minorOf f' π₂) ⟨0, hn⟩).filter fun S => S.card = j).card : ℝ)
          = ∑ π₂ ∈ fixedZeroTwoToOne n hn,
              ∑ S ∈ Ssets, if S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩ then (1 : ℝ) else 0 := by
            refine sum_congr rfl fun π₂ hπ₂ => ?_
            rw [hsub π₂ hπ₂, Finset.card_filter, Nat.cast_sum]
            exact sum_congr rfl fun S _ => by split_ifs <;> simp
        _ = ∑ S ∈ Ssets, ∑ π₂ ∈ fixedZeroTwoToOne n hn,
              if S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩ then (1 : ℝ) else 0 := Finset.sum_comm
        _ = ∑ S ∈ Ssets, (((fixedZeroTwoToOne n hn).filter fun π₂ =>
              S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩).card : ℝ) := by
            refine sum_congr rfl fun S _ => ?_
            rw [Finset.card_filter, Nat.cast_sum]
            exact sum_congr rfl fun π₂ _ => by split_ifs <;> simp
    have hfiber_S : ∀ S ∈ Ssets,
        (((fixedZeroTwoToOne n hn).filter fun π₂ =>
            S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩).card : ℝ) =
        (((boundary f' ⟨0, by omega⟩).filter fun T => T.card = 2 * j).card : ℝ) *
          (((fixedZeroTwoToOne n hn).card : ℝ) / ((2 * n - 2).choose (2 * j) : ℝ)) := by
      intro S hS
      have hS0 : ⟨0, hn⟩ ∉ S := (subset_erase.1 (mem_powersetCard.1 hS).1).2
      have hScard : S.card = j := (mem_powersetCard.1 hS).2
      let B2j := (boundary f' ⟨0, by omega⟩).filter fun T => T.card = 2 * j
      have hmaps : ∀ π₂ ∈ (fixedZeroTwoToOne n hn).filter
          (fun π₂ => S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩),
          (Finset.univ.filter fun x : Fin (2 * n - 1) => π₂ x ∈ S) ∈ B2j := fun π₂ hπ => by
        have hπ1 := (mem_filter.1 hπ).1
        have hπ2 := (mem_filter.1 hπ).2
        refine mem_filter.2 ⟨(mem_boundary_minorOf_fixedZero_iff hn f' hπ1 hS0).1 hπ2, ?_⟩
        rw [(preimage_fixedZeroTwoToOne hn hπ1 hS0).2, hScard]
      have hpart : (((fixedZeroTwoToOne n hn).filter fun π₂ =>
            S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩).card : ℝ) =
          ∑ T ∈ B2j, (((fixedZeroTwoToOne n hn).filter fun π₂ =>
              (Finset.univ.filter fun x => π₂ x ∈ S) = T).card : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
        refine sum_congr rfl fun T hT => ?_
        have hTmem : T ∈ boundary f' ⟨0, by omega⟩ := (mem_filter.1 hT).1
        have hfilt_eq : (((fixedZeroTwoToOne n hn).filter fun π₂ =>
            S ∈ boundary (minorOf f' π₂) ⟨0, hn⟩).filter fun π₂ =>
              (Finset.univ.filter fun x => π₂ x ∈ S) = T) =
            (fixedZeroTwoToOne n hn).filter fun π₂ =>
              (Finset.univ.filter fun x => π₂ x ∈ S) = T := by
          ext π₂
          simp only [mem_filter]
          constructor
          · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
          · rintro ⟨h1, h3⟩
            exact ⟨⟨h1, (mem_boundary_minorOf_fixedZero_iff hn f' h1 hS0).2 (h3.symm ▸ hTmem)⟩, h3⟩
        rw [hfilt_eq, ← Nat.cast_sum, ← Finset.card_eq_sum_ones]
      rw [hpart]
      have hterm : ∀ T ∈ B2j,
          (((fixedZeroTwoToOne n hn).filter fun π₂ =>
              (Finset.univ.filter fun x => π₂ x ∈ S) = T).card : ℝ) =
          ((fixedZeroTwoToOne n hn).card : ℝ) / ((2 * n - 2).choose (2 * j) : ℝ) := fun T hT => by
        have hT0 : ⟨0, by omega⟩ ∉ T := (mem_boundary_iff.1 (mem_filter.1 hT).1).1
        have hTcard : T.card = 2 * S.card := by rw [(mem_filter.1 hT).2, hScard]
        have hmul := card_fixedZeroTwoToOne_preimage_eq hn hS0 hT0 hTcard
        rw [hScard] at hmul
        have hmulR : (((fixedZeroTwoToOne n hn).filter fun π₂ =>
            (Finset.univ.filter fun x => π₂ x ∈ S) = T).card : ℝ) *
            ((2 * n - 2).choose (2 * j) : ℝ) = ((fixedZeroTwoToOne n hn).card : ℝ) := by
          exact_mod_cast hmul
        exact eq_div_of_mul_eq hchoose2_pos.ne' hmulR
      rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul]
    simp only [levelDensity_eq_div]
    rw [← sum_div, hsum_num, sum_congr rfl hfiber_S, sum_const, nsmul_eq_mul, hSsets_card]
    have hsub_idx : 2 * n - 1 - 1 = 2 * n - 2 := by omega
    rw [hsub_idx]
    field_simp
  -- Average over `j ∈ range n` and apply Lemma 16.
  have havg : (∑ π₂ ∈ fixedZeroTwoToOne n hn, shapleyValue (minorOf f' π₂) ⟨0, hn⟩) /
        ((fixedZeroTwoToOne n hn).card : ℝ) =
      (∑ j ∈ Finset.range n, levelDensity f' ⟨0, by omega⟩ (2 * j)) / (n : ℝ) := by
    simp_rw [shapleyValue_eq_avg_levelDensity, ← sum_div]
    rw [Finset.sum_comm, div_right_comm, sum_div]
    congr 1
    exact sum_congr rfl hexp_level
  rw [havg]
  exact lemma16_even_levels hn hf' hPhi hlam

/-- **Lemma 18.** Let `f : (Fin (2 * n) → Bool) → Bool` be a monotone Boolean function with
`Φ_f(0) ≥ λ ≥ 1 / n`. Then over a uniformly random 2-to-1 function `π ∈ ℱ_{2 → 1}(n)`,
`𝔼_π[Φ_{minorOf f π}(π(0))] ≥ λ / 4`. -/
theorem lemma18_random_two_to_one {n : ℕ} (hn : 0 < n) {f : (Fin (2 * n) → Bool) → Bool}
    (hf : Monotone f) {lam : ℝ} (hPhi : lam ≤ shapleyValue f ⟨0, by omega⟩)
    (hlam : 1 / (n : ℝ) ≤ lam) :
    lam / 4 ≤
      (∑ π ∈ twoToOneFinset n, shapleyValue (minorOf f π) (π ⟨0, by omega⟩)) /
        ((twoToOneFinset n).card : ℝ) := by
  classical
  let z0 : Fin (2 * n) := ⟨0, by omega⟩
  let z1 : Fin (2 * n) := ⟨1, by omega⟩
  let c0 : Fin n := ⟨0, hn⟩
  let Partners : Finset (Fin (2 * n)) := Finset.univ.erase z0
  -- Each `π ∈ twoToOneFinset n` has a unique partner `p ∈ Partners` with `π p = π 0`.
  have hex_partner : ∀ π ∈ twoToOneFinset n,
      ∃! p : Fin (2 * n), p ≠ z0 ∧ π p = π z0 := fun π hπ => by
    have h2 : (Finset.univ.filter fun j : Fin (2 * n) => π j = π z0).card = 2 :=
      (mem_filter.1 hπ).2 (π z0)
    have hz0_mem : z0 ∈ Finset.univ.filter fun j : Fin (2 * n) => π j = π z0 := by simp
    have hcard1 : ((Finset.univ.filter fun j : Fin (2 * n) => π j = π z0).erase z0).card = 1 := by
      rw [card_erase_of_mem hz0_mem, h2]
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 hcard1
    refine ⟨p, ?_, ?_⟩
    · have hpmem : p ∈ (Finset.univ.filter fun j : Fin (2 * n) => π j = π z0).erase z0 := by
        rw [hp]; exact mem_singleton_self p
      exact ⟨(mem_erase.1 hpmem).1, (mem_filter.1 (mem_erase.1 hpmem).2).2⟩
    · intro q hq
      have hqmem : q ∈ (Finset.univ.filter fun j : Fin (2 * n) => π j = π z0).erase z0 :=
        mem_erase.2 ⟨hq.1, mem_filter.2 ⟨mem_univ _, hq.2⟩⟩
      rw [hp, mem_singleton] at hqmem
      exact hqmem
  let partner (π : Fin (2 * n) → Fin n) : Fin (2 * n) :=
    if h : π ∈ twoToOneFinset n then (hex_partner π h).choose else z1
  have hpartner_spec : ∀ π ∈ twoToOneFinset n,
      partner π ≠ z0 ∧ π (partner π) = π z0 := fun π hπ => by
    simp only [partner, dite_eq_left hπ]
    exact (hex_partner π hπ).choose_spec.1
  have hpartner_uniq : ∀ π ∈ twoToOneFinset n, ∀ p : Fin (2 * n),
      p ≠ z0 → π p = π z0 → partner π = p := fun π hπ p hp1 hp2 => by
    simp only [partner, dite_eq_left hπ]
    exact ((hex_partner π hπ).choose_spec.2 p ⟨hp1, hp2⟩).symm
  -- Partition `twoToOneFinset n` into fibers by `(partner π, π z0) ∈ Partners ×ˢ Finset.univ`.
  let Keys := Partners ×ˢ (Finset.univ : Finset (Fin n))
  let Fiber (k : Fin (2 * n) × Fin n) : Finset (Fin (2 * n) → Fin n) :=
    (twoToOneFinset n).filter fun π => partner π = k.1 ∧ π z0 = k.2
  have hmaps : ∀ π ∈ twoToOneFinset n, (partner π, π z0) ∈ Keys := fun π hπ =>
    mem_product.2 ⟨mem_erase.2 ⟨(hpartner_spec π hπ).1, mem_univ _⟩, mem_univ _⟩
  -- For each fiber `Fiber (p, c)`, show the average of `shapleyValue (minorOf f π) (π z0)` is
  -- at least `lam / 4`, via a bijection with `fixedZeroTwoToOne n hn`.
  have hfiber_bound : ∀ k ∈ Keys,
      (lam / 4) * ((Fiber k).card : ℝ) ≤
        ∑ π ∈ Fiber k, shapleyValue (minorOf f π) (π z0) := by
    intro ⟨p, c⟩ hk
    have hp : p ≠ z0 := (mem_erase.1 (mem_product.1 hk).1).1
    -- Swap `1` and `p` on `Fin (2 * n)` (fixing `0`), and swap `0` and `c` on `Fin n`.
    let τD : Equiv.Perm (Fin (2 * n)) := Equiv.swap z1 p
    let τC : Equiv.Perm (Fin n) := Equiv.swap c0 c
    have hτD0 : τD z0 = z0 := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
      · exact hp.symm
    have hτD1 : τD z1 = p := Equiv.swap_apply_left z1 p
    have hτDp : τD p = z1 := Equiv.swap_apply_right z1 p
    have hτC0 : τC c0 = c := Equiv.swap_apply_left c0 c
    have hτCc : τC c = c0 := Equiv.swap_apply_right c0 c
    let f_swapped : (Fin (2 * n) → Bool) → Bool := fun x => f (x ∘ τD)
    have hf_swapped_mono : Monotone f_swapped := fun _ _ hxy => hf fun i => hxy (τD i)
    have hPhi_swapped : lam ≤ shapleyValue f_swapped z0 := by
      have hperm := shapleyValue_comp_perm f τD z0
      have hsymm0 : τD.symm z0 = z0 := by rw [Equiv.symm_apply_eq]; exact hτD0.symm
      rw [hsymm0] at hperm
      exact hPhi.trans_eq hperm.symm
    let f' := minorOf f_swapped (mergeFirstTwo n hn)
    have hf'_mono : Monotone f' := monotone_minorOf hf_swapped_mono (mergeFirstTwo n hn)
    have hPhi' : lam ≤ shapleyValue f' ⟨0, by omega⟩ :=
      hPhi_swapped.trans (shapleyValue_le_minorOf_mergeFirstTwo hn hf_swapped_mono)
    have hL17 := lemma17_random_pairing hn hf'_mono hPhi' hlam
    -- Bijection `Φ : fixedZeroTwoToOne n hn → Fiber (p, c)` via `τC ∘ π₂ ∘ mergeFirstTwo ∘ τD`.
    let mapFn (π₂ : Fin (2 * n - 1) → Fin n) : Fin (2 * n) → Fin n :=
      fun j => τC (π₂ (mergeFirstTwo n hn (τD j)))
    have hmap_mem : ∀ π₂ ∈ fixedZeroTwoToOne n hn, mapFn π₂ ∈ Fiber (p, c) := fun π₂ hπ₂ => by
      have hspec := (mem_filter.1 hπ₂).2
      have hm0 : mergeFirstTwo n hn (τD z0) = ⟨0, by omega⟩ := by
        rw [hτD0]; ext; simp [mergeFirstTwo, z0]
      have hmp : mergeFirstTwo n hn (τD p) = ⟨0, by omega⟩ := by
        rw [hτDp]; ext; simp [mergeFirstTwo, z1]
      have h0eq : mapFn π₂ z0 = c := by
        simp only [mapFn, hm0, hspec.1]; exact hτC0
      have hpeq : mapFn π₂ p = c := by
        simp only [mapFn, hmp, hspec.1]; exact hτC0
      have h2to1 : IsTwoToOne (mapFn π₂) := by
        intro q
        by_cases hqc : q = c
        · subst hqc
          have hEq : (Finset.univ.filter fun j : Fin (2 * n) => mapFn π₂ j = q) = {z0, p} := by
            ext j
            simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, mapFn]
            constructor
            · intro hj
              have hπ2eq : π₂ (mergeFirstTwo n hn (τD j)) = ⟨0, hn⟩ := by
                apply τC.injective
                change τC (π₂ (mergeFirstTwo n hn (τD j))) = τC c0
                rw [hτC0]; exact hj
              have hm_eq : mergeFirstTwo n hn (τD j) = ⟨0, by omega⟩ := by
                have hmem1 : mergeFirstTwo n hn (τD j) ∈
                    Finset.univ.filter fun t => π₂ t = ⟨0, hn⟩ := mem_filter.2 ⟨mem_univ _, hπ2eq⟩
                have hmem0 : (⟨0, by omega⟩ : Fin (2 * n - 1)) ∈
                    Finset.univ.filter fun t => π₂ t = ⟨0, hn⟩ := mem_filter.2 ⟨mem_univ _, hspec.1⟩
                exact Finset.card_le_one.1 hspec.2.1.le _ hmem1 _ hmem0
              have hval : (τD j).1 - 1 = 0 := congrArg Fin.val hm_eq
              rcases (by omega : (τD j).1 = 0 ∨ (τD j).1 = 1) with h0 | h1
              · left; apply τD.injective; rw [hτD0]; exact Fin.ext h0
              · right; apply τD.injective; rw [hτDp]; exact Fin.ext h1
            · rintro (rfl | rfl)
              · exact h0eq
              · exact hpeq
          rw [hEq, card_pair hp.symm]
        · have hne0 : τC.symm q ≠ c0 := fun h => hqc (by rw [← hτC0, ← h, τC.apply_symm_apply])
          have hcard2 := hspec.2.2 (τC.symm q) hne0
          have hbij : (Finset.univ.filter fun j : Fin (2 * n) => mapFn π₂ j = q).card =
              (Finset.univ.filter fun t : Fin (2 * n - 1) => π₂ t = τC.symm q).card := by
            refine Finset.card_bij (fun j _ => mergeFirstTwo n hn (τD j)) ?_ ?_ ?_
            · intro j hj
              simp only [mem_filter, mem_univ, true_and, mapFn] at hj ⊢
              rw [← hj, τC.symm_apply_apply]
            · intro j₁ hj₁ j₂ hj₂ heq
              simp only [mem_filter, mem_univ, true_and, mapFn] at hj₁ hj₂
              have hne_m0 : mergeFirstTwo n hn (τD j₁) ≠ ⟨0, by omega⟩ := fun h => by
                rw [h, hspec.1] at hj₁
                exact hqc (hτC0.symm.trans hj₁).symm
              have hne_m0' : mergeFirstTwo n hn (τD j₂) ≠ ⟨0, by omega⟩ := fun h => by
                rw [h, hspec.1] at hj₂
                exact hqc (hτC0.symm.trans hj₂).symm
              have h1gt : 1 < (τD j₁).1 := by
                by_contra h
                exact hne_m0 (Fin.ext (by simp [mergeFirstTwo]; omega))
              have h2gt : 1 < (τD j₂).1 := by
                by_contra h
                exact hne_m0' (Fin.ext (by simp [mergeFirstTwo]; omega))
              have hveq : (τD j₁).1 - 1 = (τD j₂).1 - 1 := congrArg Fin.val heq
              exact τD.injective (Fin.ext (by omega))
            · intro t ht
              simp only [mem_filter, mem_univ, true_and] at ht
              have ht0 : t ≠ ⟨0, by omega⟩ := fun h => by
                rw [h, hspec.1] at ht; exact hne0 ht.symm
              have htpos : 0 < t.1 := Nat.pos_of_ne_zero fun h => ht0 (Fin.ext h)
              let u : Fin (2 * n) := ⟨t.1 + 1, by omega⟩
              refine ⟨τD.symm u, ?_, ?_⟩
              · simp only [mem_filter, mem_univ, true_and, mapFn, Equiv.apply_symm_apply]
                have hmu : mergeFirstTwo n hn u = t := Fin.ext (by simp [mergeFirstTwo, u])
                rw [hmu, ht, τC.apply_symm_apply]
              · simp only [Equiv.apply_symm_apply]
                exact Fin.ext (by simp [mergeFirstTwo, u])
          rw [hbij, hcard2]
      have hmem2 : mapFn π₂ ∈ twoToOneFinset n := mem_filter.2 ⟨mem_univ _, h2to1⟩
      exact mem_filter.2 ⟨hmem2, hpartner_uniq (mapFn π₂) hmem2 p hp (hpeq.trans h0eq.symm), h0eq⟩
    have hmap_inj : Set.InjOn mapFn (fixedZeroTwoToOne n hn : Set (Fin (2 * n - 1) → Fin n)) := by
      intro π₁ h₁ π₂ h₂ heq
      funext t
      by_cases ht0 : t = ⟨0, by omega⟩
      · subst ht0; rw [(mem_filter.1 h₁).2.1, (mem_filter.1 h₂).2.1]
      · have htpos : 0 < t.1 := Nat.pos_of_ne_zero fun h => ht0 (Fin.ext h)
        let u : Fin (2 * n) := ⟨t.1 + 1, by omega⟩
        have hmu : mergeFirstTwo n hn u = t := Fin.ext (by simp [mergeFirstTwo, u])
        have hval := congrFun heq (τD.symm u)
        simp only [mapFn, Equiv.apply_symm_apply, hmu] at hval
        exact τC.injective hval
    have hmap_surj : Set.SurjOn mapFn (fixedZeroTwoToOne n hn : Set (Fin (2 * n - 1) → Fin n))
        (Fiber (p, c) : Set (Fin (2 * n) → Fin n)) := by
      intro π hπ
      simp only [Fiber, mem_coe, mem_filter] at hπ
      have hπ2to1 : IsTwoToOne π := (mem_filter.1 hπ.1).2
      have hπ0 : π z0 = c := hπ.2.2
      have hπp : π p = c := by rw [← hπ.2.1, (hpartner_spec π hπ.1).2, hπ0]
      let π₂ : Fin (2 * n - 1) → Fin n := fun t =>
        if t.1 = 0 then c0 else τC.symm (π (τD.symm ⟨t.1 + 1, by omega⟩))
      have hπ₂_mem : π₂ ∈ fixedZeroTwoToOne n hn := by
        simp only [fixedZeroTwoToOne, mem_filter, mem_univ, true_and]
        refine ⟨by simp [π₂, c0], ?_, ?_⟩
        · have hEq : (Finset.univ.filter fun t : Fin (2 * n - 1) => π₂ t = c0) =
              {⟨0, by omega⟩} := by
            ext t
            simp only [mem_filter, mem_univ, true_and, mem_singleton, π₂]
            constructor
            · intro ht
              by_cases ht0 : t.1 = 0
              · exact Fin.ext ht0
              · rw [ite_eq_right ht0] at ht
                have hπeq : π (τD.symm ⟨t.1 + 1, by omega⟩) = c := by
                  rw [← hτC0, ← ht, τC.apply_symm_apply]
                have hpair : (Finset.univ.filter fun j : Fin (2 * n) => π j = c) = {z0, p} := by
                  have hsub : {z0, p} ⊆ Finset.univ.filter fun j : Fin (2 * n) => π j = c := by
                    intro j hj
                    simp only [mem_insert, mem_singleton] at hj
                    rcases hj with rfl | rfl <;> simp [hπ0, hπp]
                  exact (Finset.eq_of_subset_of_card_le hsub
                    (by rw [hπ2to1 c, card_pair hp.symm])).symm
                have hmem : τD.symm ⟨t.1 + 1, by omega⟩ ∈ ({z0, p} : Finset (Fin (2 * n))) := by
                  rw [← hpair]; exact mem_filter.2 ⟨mem_univ _, hπeq⟩
                simp only [mem_insert, mem_singleton] at hmem
                rcases hmem with h0 | hp'
                · have : (⟨t.1 + 1, by omega⟩ : Fin (2 * n)) = z0 := by
                    rw [← hτD0, ← h0, τD.apply_symm_apply]
                  have : t.1 + 1 = 0 := congrArg Fin.val this
                  omega
                · have : (⟨t.1 + 1, by omega⟩ : Fin (2 * n)) = z1 := by
                    rw [← hτDp, ← hp', τD.apply_symm_apply]
                  have : t.1 + 1 = 1 := congrArg Fin.val this
                  omega
            · rintro rfl; simp
          rw [hEq, card_singleton]
        · intro i hi
          have hτCi : τC i ≠ c := fun h => hi (τC.injective (h.trans hτC0.symm))
          have hbij : (Finset.univ.filter fun t : Fin (2 * n - 1) => π₂ t = i).card =
              (Finset.univ.filter fun j : Fin (2 * n) => π j = τC i).card := by
            refine Finset.card_bij (fun t _ => τD.symm ⟨t.1 + 1, by omega⟩) ?_ ?_ ?_
            · intro t ht
              simp only [mem_filter, mem_univ, true_and, π₂] at ht ⊢
              by_cases ht0 : t.1 = 0
              · rw [ite_eq_left ht0] at ht; exact absurd ht.symm hi
              · rw [ite_eq_right ht0] at ht
                rw [← ht, τC.apply_symm_apply]
            · intro t₁ _ t₂ _ heq
              have := τD.symm.injective heq
              have hval : t₁.1 + 1 = t₂.1 + 1 := congrArg Fin.val this
              exact Fin.ext (by omega)
            · intro j hj
              simp only [mem_filter, mem_univ, true_and] at hj
              have hne0 : j ≠ z0 := fun h => hτCi (by rw [← hj, h, hπ0])
              have hnep : j ≠ p := fun h => hτCi (by rw [← hj, h, hπp])
              have hgt1 : 1 < (τD j).1 := by
                by_contra h
                rcases (by omega : (τD j).1 = 0 ∨ (τD j).1 = 1) with h0 | h1
                · exact hne0 (τD.injective (by rw [hτD0]; exact Fin.ext h0))
                · exact hnep (τD.injective (by rw [hτDp]; exact Fin.ext h1))
              refine ⟨⟨(τD j).1 - 1, by omega⟩, ?_, ?_⟩
              · simp only [mem_filter, mem_univ, true_and, π₂]
                have hne : (τD j).1 - 1 ≠ 0 := by omega
                rw [ite_eq_right hne]
                have hidx : (⟨(τD j).1 - 1 + 1, by omega⟩ : Fin (2 * n)) = τD j :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx, τD.symm_apply_apply, hj, τC.symm_apply_apply]
              · have hidx : (⟨(τD j).1 - 1 + 1, by omega⟩ : Fin (2 * n)) = τD j :=
                  Fin.ext (by dsimp only; omega)
                rw [hidx, τD.symm_apply_apply]
          rw [hbij, hπ2to1 (τC i)]
      refine ⟨π₂, hπ₂_mem, ?_⟩
      funext j
      simp only [mapFn, π₂, mergeFirstTwo]
      by_cases hj : (τD j).1 - 1 = 0
      · rw [ite_eq_left hj, hτC0]
        rcases (by omega : (τD j).1 = 0 ∨ (τD j).1 = 1) with h0 | h1
        · have hj0 : j = z0 := τD.injective (by rw [hτD0]; exact Fin.ext h0)
          rw [hj0, hπ0]
        · have hjp : j = p := τD.injective (by rw [hτDp]; exact Fin.ext h1)
          rw [hjp, hπp]
      · rw [ite_eq_right hj, τC.apply_symm_apply]
        have hidx : (⟨(τD j).1 - 1 + 1, by omega⟩ : Fin (2 * n)) = τD j :=
          Fin.ext (by dsimp only; omega)
        rw [hidx, τD.symm_apply_apply]
    have hcard_eq : (Fiber (p, c)).card = (fixedZeroTwoToOne n hn).card := by
      symm
      refine Finset.card_bij (fun π₂ _ => mapFn π₂) (fun π₂ h => hmap_mem π₂ h)
        (fun a ha b hb h => hmap_inj ha hb h) fun π hπ => ?_
      obtain ⟨π₂, hπ₂, rfl⟩ := hmap_surj hπ
      exact ⟨π₂, hπ₂, rfl⟩
    have hsum_eq : ∑ π ∈ Fiber (p, c), shapleyValue (minorOf f π) (π z0) =
        ∑ π₂ ∈ fixedZeroTwoToOne n hn, shapleyValue (minorOf f' π₂) c0 := by
      symm
      refine Finset.sum_bij (fun π₂ _ => mapFn π₂) (fun π₂ h => hmap_mem π₂ h)
        (fun a ha b hb h => hmap_inj ha hb h)
        (fun π hπ => by obtain ⟨π₂, hπ₂, rfl⟩ := hmap_surj hπ; exact ⟨π₂, hπ₂, rfl⟩) ?_
      intro π₂ hπ₂
      have hm0 : mergeFirstTwo n hn (τD z0) = ⟨0, by omega⟩ := by
        rw [hτD0]; ext; simp [mergeFirstTwo, z0]
      have hval0 : mapFn π₂ z0 = c := by
        simp only [mapFn, hm0, (mem_filter.1 hπ₂).2.1]; exact hτC0
      rw [hval0]
      have hminor_eq : minorOf f' π₂ = fun x => minorOf f (mapFn π₂) (x ∘ τC.symm) := by
        funext x
        change f (((x ∘ π₂) ∘ mergeFirstTwo n hn) ∘ τD) = f ((x ∘ τC.symm) ∘ mapFn π₂)
        congr 1
        funext j
        simp [mapFn]
      rw [hminor_eq, shapleyValue_comp_perm (minorOf f (mapFn π₂)) τC.symm c0,
        Equiv.symm_symm, hτC0]
    rw [hcard_eq, hsum_eq]
    have hpos : (0 : ℝ) < ((fixedZeroTwoToOne n hn).card : ℝ) :=
      Nat.cast_pos.2 (fixedZeroTwoToOne_nonempty n hn).card_pos
    rw [le_div_iff₀ hpos] at hL17
    exact hL17
  -- Sum over all fibers `(p, c) ∈ Keys`.
  have hsum_fib : ∑ π ∈ twoToOneFinset n, shapleyValue (minorOf f π) (π z0) =
      ∑ k ∈ Keys, ∑ π ∈ Fiber k, shapleyValue (minorOf f π) (π z0) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun k _ => ?_
    refine sum_congr ?_ fun _ _ => rfl
    ext π; simp [Fiber, Prod.ext_iff]
  have hcard_fib : ((twoToOneFinset n).card : ℝ) = ∑ k ∈ Keys, ((Fiber k).card : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun k _ => ?_
    have hEq : (twoToOneFinset n).filter (fun π => (partner π, π z0) = k) = Fiber k := by
      ext π; simp [Fiber, Prod.ext_iff]
    rw [hEq, ← Nat.cast_sum, ← Finset.card_eq_sum_ones]
  have htot_pos : (0 : ℝ) < ((twoToOneFinset n).card : ℝ) :=
    Nat.cast_pos.2 (twoToOneFinset_nonempty n).card_pos
  rw [le_div_iff₀ htot_pos, hsum_fib, hcard_fib, mul_sum]
  exact sum_le_sum hfiber_bound

end

end Papers.lipics_icalp_2021_37
