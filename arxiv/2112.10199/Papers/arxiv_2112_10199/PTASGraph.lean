module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Edin Husić, Aniket Murhekar,
   László Végh, "Tractable Fragments of the Maximum Nash Welfare Problem", arXiv:2112.10199,
   https://arxiv.org/abs/2112.10199. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2112_10199.PTASRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1 (Part 4): Configuration Graph, Paths, Approximation, and Recovery

Formalizes Definition 5 (`def:config-graph`, `main.tex:300`), Definition 6
(`def:principalrepresentation`, `main.tex:307`), Lemma 6 (`lem:alloc-path`, `main.tex:313`),
Lemma 7 (`lem:approximation`, `main.tex:337`), step-counted sorting (`sortPerm`), and
full path-to-allocation recovery (`recoverFromPath`) for `arXiv:2112.10199`.
-/

public section

namespace Papers.arxiv_2112_10199

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Step-counted sorting of agent weights -/

/-- One adjacent-swap pass for bubble sorting a permutation `σ` so `η ∘ σ` becomes monotone. -/
private noncomputable def sortPass {n : ℕ} (η : Fin n → ℝ) :
    ℕ → Equiv.Perm (Fin n) → StepM (Equiv.Perm (Fin n))
  | 0, σ => StepM.tick 1 σ
  | k + 1, σ =>
    let r := sortPass η k σ
    if hk : k + 1 < n then
      let i : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
      let j : Fin n := ⟨k + 1, hk⟩
      if η (r.val j) < η (r.val i) then
        ⟨r.val * Equiv.swap i j, r.steps + 2⟩
      else
        ⟨r.val, r.steps + 2⟩
    else
      ⟨r.val, r.steps + 1⟩

private theorem sortPass_steps_le {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)), (sortPass η k σ).steps ≤ 2 * k + 1
  | 0, _ => by simp [sortPass]
  | k + 1, σ => by
    unfold sortPass
    have ih := sortPass_steps_le η k σ
    by_cases hk : k + 1 < n
    · rw [dite_eq_left hk]
      by_cases hlt : η ((sortPass η k σ).val ⟨k + 1, hk⟩) <
          η ((sortPass η k σ).val ⟨k, Nat.lt_of_succ_lt hk⟩)
      · rw [ite_eq_left hlt]; dsimp only; omega
      · rw [ite_eq_right hlt]; dsimp only; omega
    · rw [dite_eq_right hk]; dsimp only; omega

private theorem sortPass_max_prefix {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n) (σ : Equiv.Perm (Fin n)),
      ∀ i : Fin n, i.val ≤ k → η ((sortPass η k σ).val i) ≤ η ((sortPass η k σ).val ⟨k, hk⟩)
  | 0, hk, σ, i, hi => by
    have hi0 : i = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    subst hi0; exact le_rfl
  | k + 1, hk, σ, i, hi => by
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have ih := sortPass_max_prefix η k hk' σ
    unfold sortPass
    rw [dite_eq_left hk]
    set τ := (sortPass η k σ).val
    by_cases hlt : η (τ ⟨k + 1, hk⟩) < η (τ ⟨k, hk'⟩)
    · rw [ite_eq_left hlt]
      dsimp only
      by_cases hi_eq : i.val = k + 1
      · have : i = ⟨k + 1, hk⟩ := Fin.ext hi_eq
        subst this; exact le_rfl
      · by_cases hik : i.val = k
        · have : i = ⟨k, hk'⟩ := Fin.ext hik
          subst this
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
          exact hlt.le
        · have hne1 : i ≠ ⟨k, hk'⟩ := fun h => hik (congrArg Fin.val h)
          have hne2 : i ≠ ⟨k + 1, hk⟩ := fun h => hi_eq (congrArg Fin.val h)
          simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hne1 hne2]
          exact ih i (by omega)
    · rw [ite_eq_right hlt]
      dsimp only
      by_cases hi_eq : i.val = k + 1
      · have : i = ⟨k + 1, hk⟩ := Fin.ext hi_eq
        subst this; exact le_rfl
      · exact (ih i (by omega)).trans (not_lt.mp hlt)

private theorem sortPass_eq_of_gt {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), k < i.val →
      (sortPass η k σ).val i = σ i
  | 0, σ, i, _ => rfl
  | k + 1, σ, i, hi => by
    unfold sortPass
    by_cases hk : k + 1 < n
    · rw [dite_eq_left hk]
      by_cases hlt : η ((sortPass η k σ).val ⟨k + 1, hk⟩) <
          η ((sortPass η k σ).val ⟨k, Nat.lt_of_succ_lt hk⟩)
      · rw [ite_eq_left hlt]; dsimp only
        have hne1 : i ≠ ⟨k, Nat.lt_of_succ_lt hk⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : i ≠ ⟨k + 1, hk⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact sortPass_eq_of_gt η k σ i (by omega)
      · rw [ite_eq_right hlt]; exact sortPass_eq_of_gt η k σ i (by omega)
    · rw [dite_eq_right hk]; exact sortPass_eq_of_gt η k σ i (by omega)

private theorem sortPass_maps_prefix {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val ≤ k →
      ∃ j : Fin n, j.val ≤ k ∧ (sortPass η k σ).val i = σ j
  | 0, σ, i, hi => ⟨i, hi, rfl⟩
  | k + 1, σ, i, hi => by
    unfold sortPass
    by_cases hk : k + 1 < n
    · rw [dite_eq_left hk]
      by_cases hlt : η ((sortPass η k σ).val ⟨k + 1, hk⟩) <
          η ((sortPass η k σ).val ⟨k, Nat.lt_of_succ_lt hk⟩)
      · rw [ite_eq_left hlt]; dsimp only [Equiv.Perm.mul_apply]
        by_cases hi1 : i = ⟨k, Nat.lt_of_succ_lt hk⟩
        · subst hi1; simp only [Equiv.swap_apply_left]
          exact ⟨⟨k + 1, hk⟩, le_rfl, sortPass_eq_of_gt η k σ ⟨k + 1, hk⟩ (by dsimp; omega)⟩
        · by_cases hi2 : i = ⟨k + 1, hk⟩
          · subst hi2; simp only [Equiv.swap_apply_right]
            obtain ⟨j, hj, hjeq⟩ := sortPass_maps_prefix η k σ ⟨k, Nat.lt_of_succ_lt hk⟩ le_rfl
            exact ⟨j, by omega, hjeq⟩
          · simp only [Equiv.swap_apply_of_ne_of_ne hi1 hi2]
            have hlt_k : i.val ≤ k := by
              have : i.val ≠ k + 1 := fun h => hi2 (Fin.ext h)
              omega
            obtain ⟨j, hj, hjeq⟩ := sortPass_maps_prefix η k σ i hlt_k
            exact ⟨j, by omega, hjeq⟩
      · rw [ite_eq_right hlt]
        by_cases hi_eq : i.val = k + 1
        · exact ⟨i, hi, sortPass_eq_of_gt η k σ i (by omega)⟩
        · obtain ⟨j, hj, hjeq⟩ := sortPass_maps_prefix η k σ i (by omega)
          exact ⟨j, by omega, hjeq⟩
    · rw [dite_eq_right hk]
      by_cases hi_eq : i.val = k + 1
      · exact ⟨i, hi, sortPass_eq_of_gt η k σ i (by omega)⟩
      · obtain ⟨j, hj, hjeq⟩ := sortPass_maps_prefix η k σ i (by omega)
        exact ⟨j, by omega, hjeq⟩

/-- Repeatedly bubble the maximum element of `0..k` to index `k`, sorting `η` in `O(n^2)` steps. -/
private noncomputable def sortPermAux {n : ℕ} (η : Fin n → ℝ) :
    ℕ → Equiv.Perm (Fin n) → StepM (Equiv.Perm (Fin n))
  | 0, σ => StepM.tick 1 σ
  | k + 1, σ =>
    let r1 := sortPass η (k + 1) σ
    let r2 := sortPermAux η k r1.val
    ⟨r2.val, r1.steps + r2.steps + 1⟩

private theorem sortPermAux_steps_le {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)),
      (sortPermAux η k σ).steps ≤ (k + 1) * (k + 3) + 1
  | 0, _ => by simp [sortPermAux]
  | k + 1, σ => by
    unfold sortPermAux
    have h1 := sortPass_steps_le η (k + 1) σ
    have h2 := sortPermAux_steps_le η k (sortPass η (k + 1) σ).val
    nlinarith

private theorem sortPermAux_eq_of_gt {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), k < i.val →
      (sortPermAux η k σ).val i = σ i
  | 0, _, _, _ => rfl
  | k + 1, σ, i, hi => by
    unfold sortPermAux
    dsimp only
    rw [sortPermAux_eq_of_gt η k _ i (by omega), sortPass_eq_of_gt η (k + 1) σ i hi]

private theorem sortPermAux_maps_prefix {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin n)) (i : Fin n), i.val ≤ k →
      ∃ j : Fin n, j.val ≤ k ∧ (sortPermAux η k σ).val i = σ j
  | 0, σ, i, hi => ⟨i, hi, rfl⟩
  | k + 1, σ, i, hi => by
    unfold sortPermAux
    dsimp only
    by_cases hi_eq : i.val = k + 1
    · rw [sortPermAux_eq_of_gt η k _ i (by omega)]
      exact sortPass_maps_prefix η (k + 1) σ i hi
    · obtain ⟨j₁, hj₁, h1⟩ := sortPermAux_maps_prefix η k (sortPass η (k + 1) σ).val i (by omega)
      obtain ⟨j₂, hj₂, h2⟩ := sortPass_maps_prefix η (k + 1) σ j₁ (by omega)
      exact ⟨j₂, hj₂, h1.trans h2⟩

private theorem sortPermAux_mono {n : ℕ} (η : Fin n → ℝ) :
    ∀ (k : ℕ) (_hk : k < n) (σ : Equiv.Perm (Fin n)),
      ∀ i j : Fin n, i.val ≤ j.val → j.val ≤ k →
        η ((sortPermAux η k σ).val i) ≤ η ((sortPermAux η k σ).val j)
  | 0, _, _, i, j, hij, hjk => by
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  | k + 1, hk, σ, i, j, hij, hjk => by
    unfold sortPermAux
    dsimp only
    set τ := (sortPass η (k + 1) σ).val
    by_cases hj_eq : j.val = k + 1
    · have hj_fin : j = ⟨k + 1, hk⟩ := Fin.ext hj_eq
      subst hj_fin
      rw [sortPermAux_eq_of_gt η k τ ⟨k + 1, hk⟩ (by omega)]
      by_cases hi_eq : i.val = k + 1
      · have hi_fin : i = ⟨k + 1, hk⟩ := Fin.ext hi_eq
        subst hi_fin
        rw [sortPermAux_eq_of_gt η k τ ⟨k + 1, hk⟩ (by omega)]
      · obtain ⟨j₁, hj₁, h1⟩ := sortPermAux_maps_prefix η k τ i (by omega)
        rw [h1]
        exact sortPass_max_prefix η (k + 1) hk σ j₁ (by omega)
    · exact sortPermAux_mono η k (Nat.lt_of_succ_lt hk) τ i j hij (by omega)

/-- Step-counted sorting permutation `σ : Equiv.Perm (Fin n)` making `η ∘ σ` monotone. -/
noncomputable def sortPerm {n : ℕ} (η : Fin n → ℝ) : StepM (Equiv.Perm (Fin n)) :=
  if n = 0 then StepM.tick 1 (Equiv.refl _)
  else sortPermAux η (n - 1) (Equiv.refl _)

/-- `sortPerm η` produces a permutation making `η ∘ σ` monotone in `O(n^2)` steps. -/
theorem sortPerm_spec {n : ℕ} (η : Fin n → ℝ) :
    Monotone (η ∘ (sortPerm η).val) ∧ (sortPerm η).steps ≤ (n + 1) * (n + 3) + 1 := by
  unfold sortPerm
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    refine ⟨fun i => (hn ▸ i).elim0, by simp⟩
  · rw [ite_eq_right hn]
    refine ⟨fun i j hij => ?_, ?_⟩
    · exact sortPermAux_mono η (n - 1) (by omega) (Equiv.refl _) i j hij (by omega)
    · have h1 := sortPermAux_steps_le η (n - 1) (Equiv.refl _)
      have ha : n - 1 + 1 = n := by omega
      have hb : n - 1 + 3 = n + 2 := by omega
      rw [ha, hb] at h1
      nlinarith

/-! ### Definition 5 (`def:config-graph`, `main.tex:300`) & Definition 6 (`main.tex:307`) -/

/-- Marginal value `V(w', m' - m'')` along a transition from configuration `c₁` to `c₂`, where
`(w', m'') = scaleConfig s c₁ c₂.scale` (`def:config-graph`, `main.tex:304`). -/
@[expose] noncomputable def edgeDiffVal (s : ℕ) (c₁ c₂ : Config (2 ^ s)) : ℝ :=
  configDiffValue (2 ^ s) c₂.scale (scaleConfig s c₁ c₂.scale).counts c₂.counts

/-- Self-loop marginal value is `0`. -/
theorem edgeDiffVal_self (s : ℕ) (c : Config (2 ^ s)) : edgeDiffVal s c c = 0 := by
  unfold edgeDiffVal
  rw [scaleConfig_self, configDiffValue_self]

/-- **Definition 5** (`def:config-graph`, `main.tex:304`): Directed edge relation of the
configuration graph `G` between two principal configurations `c₁` and `c₂`:
either `c₁ = c₂` (corresponding to assigning `∅` to agent `i`), or `c₁.scale ≤ c₂.scale`,
`scaleConfig s c₁ c₂.scale ≤ c₂` coordinate-wise, and `edgeDiffVal s c₁ c₂ ≥ c₂.scale / 3`. -/
@[expose] def ConfigGraphEdge (s : ℕ) (c₁ c₂ : Config (2 ^ s)) : Prop :=
  c₁ = c₂ ∨
  (c₁.scale ≤ c₂.scale ∧
   (scaleConfig s c₁ c₂.scale).countsLe c₂ ∧
   scaleVal c₂.scale / 3 ≤ edgeDiffVal s c₁ c₂)

/-- Edge marginal value is nonnegative on every edge of `G`. -/
theorem edgeDiffVal_nonneg_of_edge {s : ℕ} {c₁ c₂ : Config (2 ^ s)}
    (he : ConfigGraphEdge s c₁ c₂) : 0 ≤ edgeDiffVal s c₁ c₂ := by
  rcases he with rfl | ⟨_, _, hge⟩
  · rw [edgeDiffVal_self]
  · exact (div_nonneg (scaleVal_nonneg _) (by norm_num)).trans hge

/-- Union of bundles assigned to the first `k` agents (`0 ≤ i < k`). -/
@[expose] def prefixGoods {n m : ℕ} (x : BundleAllocation n m) (k : ℕ) : Finset (Fin m) :=
  (Finset.univ.filter fun i : Fin n => i.val < k).biUnion x.bundle

/-- Membership characterization for `prefixGoods`. -/
@[simp] theorem mem_prefixGoods_iff {n m : ℕ} {x : BundleAllocation n m} {k : ℕ} {j : Fin m} :
    j ∈ prefixGoods x k ↔ ∃ i : Fin n, i.val < k ∧ j ∈ x.bundle i := by
  unfold prefixGoods
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `prefixGoods x 0 = ∅`. -/
theorem prefixGoods_zero {n m : ℕ} (x : BundleAllocation n m) : prefixGoods x 0 = ∅ := by
  ext j; simp [prefixGoods]

/-- For a complete allocation `x`, `prefixGoods x n = Finset.univ`. -/
theorem prefixGoods_all {n m : ℕ} {x : BundleAllocation n m} (hx : x.IsComplete) :
    prefixGoods x n = Finset.univ := by
  ext j
  simp only [prefixGoods, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  obtain ⟨i, hi⟩ := hx j
  exact ⟨i, i.isLt, hi⟩

/-- Inductive step for `prefixGoods`: adding agent `i` appends `x.bundle i` disjointly. -/
theorem prefixGoods_succ {n m : ℕ} (x : BundleAllocation n m) (i : Fin n) :
    prefixGoods x (i.val + 1) = prefixGoods x i.val ∪ x.bundle i := by
  ext j
  simp only [prefixGoods, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_union]
  constructor
  · rintro ⟨a, ha, hja⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | heq
    · exact Or.inl ⟨a, hlt, hja⟩
    · have : a = i := Fin.ext heq
      subst this; exact Or.inr hja
  · rintro (⟨a, ha, hja⟩ | hji)
    · exact ⟨a, Nat.lt_succ_of_lt ha, hja⟩
    · exact ⟨i, Nat.lt_succ_self i.val, hji⟩

/-- `prefixGoods x i.val` and `x.bundle i` are disjoint. -/
theorem disjoint_prefixGoods_bundle {n m : ℕ} (x : BundleAllocation n m) (i : Fin n) :
    Disjoint (prefixGoods x i.val) (x.bundle i) := by
  refine Finset.disjoint_left.mpr fun j hj1 hj2 => ?_
  simp only [prefixGoods, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hj1
  obtain ⟨a, ha, hja⟩ := hj1
  have hne : a ≠ i := fun h => by subst h; exact lt_irrefl _ ha
  exact Finset.disjoint_left.mp (x.pairwiseDisjoint hne) hja hj2

/-- `prefixGoods x (i.val + 1) \ prefixGoods x i.val = x.bundle i`. -/
theorem prefixGoods_succ_sdiff {n m : ℕ} (x : BundleAllocation n m) (i : Fin n) :
    prefixGoods x (i.val + 1) \ prefixGoods x i.val = x.bundle i := by
  rw [prefixGoods_succ, Finset.union_sdiff_cancel_left (disjoint_prefixGoods_bundle x i)]

/-- A valid path `p : Fin (n + 1) → Config (2 ^ s)` in the configuration graph `G` from
`(0, α(∅))` to `(n, α(M))` (`def:config-graph`, `main.tex:301-305`). -/
@[expose] def IsConfigPath {n m : ℕ} (s : ℕ) (u : Fin m → ℝ)
    (p : Fin (n + 1) → Config (2 ^ s)) : Prop :=
  p 0 = principalConfig (2 ^ s) u ∅ ∧
  p (Fin.last n) = principalConfig (2 ^ s) u Finset.univ ∧
  (∀ k : Fin (n + 1), IsPrincipalConfig (2 ^ s) u (p k)) ∧
  (∀ i : Fin n, ConfigGraphEdge s (p i.castSucc) (p i.succ))

/-- **Definition 6** (`def:principalrepresentation`, `main.tex:307-309`): A configuration path `p`
*represents* an allocation `x` if `p k` represents `⋃_{i < k} x_i` for every `0 ≤ k ≤ n`. -/
@[expose] def PathRepresents {n m : ℕ} (s : ℕ) (u : Fin m → ℝ)
    (p : Fin (n + 1) → Config (2 ^ s)) (x : BundleAllocation n m) : Prop :=
  ∀ k : Fin (n + 1), Represents (2 ^ s) u (p k) (prefixGoods x k.val)

/-- **Principal path** `{(k, α(⋃_{i < k} x_i))}_{k=0}^n` associated with an allocation `x`
(`def:principalrepresentation`, `main.tex:308`). -/
@[expose] noncomputable def principalPath {n m : ℕ} (s : ℕ) (u : Fin m → ℝ)
    (x : BundleAllocation n m) : Fin (n + 1) → Config (2 ^ s) :=
  fun k => principalConfig (2 ^ s) u (prefixGoods x k.val)

/-- Nash welfare (cost) of a path `p` in the configuration graph `G` (`main.tex:305,338`):
`(∏ i, edgeDiffVal(p i, p (i+1)) ^ η_i)^(1 / ∑ i, η_i)` for `0 < n`, and `0` for `n = 0`. -/
noncomputable def pathNashWelfare {n : ℕ} (s : ℕ) (η : Fin n → ℝ)
    (p : Fin (n + 1) → Config (2 ^ s)) : ℝ :=
  if _ : 0 < n then
    (∏ i : Fin n, (max (edgeDiffVal s (p i.castSucc) (p i.succ)) 0) ^ (η i)) ^
      (1 / ∑ i : Fin n, η i)
  else
    0

/-- Nonnegativity of `pathNashWelfare`. -/
theorem pathNashWelfare_nonneg {n : ℕ} (s : ℕ) (η : Fin n → ℝ)
    (p : Fin (n + 1) → Config (2 ^ s)) : 0 ≤ pathNashWelfare s η p := by
  unfold pathNashWelfare
  split_ifs with hn
  · exact Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_max_right _ _) _) _
  · exact le_rfl

/-- Monotonicity of `pathNashWelfare` in the weighted edge-value product. -/
theorem pathNashWelfare_le_of_prod_le {n : ℕ} (hn : 0 < n) {s : ℕ} {η : Fin n → ℝ}
    (hη : ∀ i, 0 < η i) {p₁ p₂ : Fin (n + 1) → Config (2 ^ s)}
    (hprod :
      ∏ i : Fin n, (max (edgeDiffVal s (p₁ i.castSucc) (p₁ i.succ)) 0) ^ (η i) ≤
      ∏ i : Fin n, (max (edgeDiffVal s (p₂ i.castSucc) (p₂ i.succ)) 0) ^ (η i)) :
    pathNashWelfare s η p₁ ≤ pathNashWelfare s η p₂ := by
  unfold pathNashWelfare
  rw [dite_eq_left hn, dite_eq_left hn]
  have hsum_pos : 0 < ∑ i : Fin n, η i :=
    Finset.sum_pos (fun i _ => hη i) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  exact Real.rpow_le_rpow
    (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (le_max_right _ _) _)
    hprod (by positivity)

/-! ### Lemma 6 (`lem:alloc-path`, `main.tex:313`): Allocations induce paths in `G` -/

/-- **Lemma 6** (`lem:alloc-path`, `main.tex:313`): For `λ = 2^s` with `s ≥ 4` (`δ ≤ 1/16 < 1/12`)
and positive item values `u_j > 0`, if `x` is a complete allocation with non-decreasing agent
utilities, then its principal representation `principalPath s u x` is a valid path in `G`. -/
theorem principalPath_isConfigPath {n m s : ℕ} (hs : 4 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) {x : BundleAllocation n m} (hx : x.IsComplete)
    (hmono : Monotone fun i : Fin n => setVal u (x.bundle i)) :
    IsConfigPath s u (principalPath s u x) := by
  have hs1 : 1 ≤ s := by omega
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge16 : 16 ≤ 2 ^ s := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  refine ⟨by simp [principalPath, prefixGoods_zero],
    by simp [principalPath, prefixGoods_all hx],
    fun k => ⟨prefixGoods x k.val, rfl⟩,
    fun i => ?_⟩
  set A := prefixGoods x i.val
  set B := prefixGoods x (i.val + 1)
  have hB_eq : B = A ∪ x.bundle i := prefixGoods_succ x i
  have hA_sub_B : A ⊆ B := by rw [hB_eq]; exact Finset.subset_union_left
  have hB_sdiff : B \ A = x.bundle i := prefixGoods_succ_sdiff x i
  by_cases hemp : x.bundle i = ∅
  · left
    change principalConfig (2 ^ s) u A = principalConfig (2 ^ s) u B
    rw [hB_eq, hemp, Finset.union_empty]
  · right
    have hxi_ne : (x.bundle i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    have hB_ne : B.Nonempty := hxi_ne.mono (by rw [hB_eq]; exact Finset.subset_union_right)
    have hAB_strict : A ⊂ B := Finset.ssubset_iff_subset_ne.mpr
      ⟨hA_sub_B, fun heq => by
        have : B \ A = ∅ := by rw [heq, Finset.sdiff_self]
        rw [hB_sdiff] at this
        exact hemp this⟩
    obtain ⟨tB, htB, hbddB, jMax, hjMax_B, hjMax_gt⟩ := principalScale_spec hu hB_ne
    have hscale_B : (principalConfig (2 ^ s) u B).scale = some tB := by
      rw [principalConfig_scale, htB]
    have hscale_le : (principalConfig (2 ^ s) u A).scale ≤ (principalConfig (2 ^ s) u B).scale := by
      rw [principalConfig_scale, principalConfig_scale]
      exact principalScale_mono hu hA_sub_B
    set c'' := scaleConfig s (principalConfig (2 ^ s) u A) (principalConfig (2 ^ s) u B).scale
    have hrep_c'' : Represents (2 ^ s) u c'' A :=
      represents_scaleConfig hs1 hu (represents_principalConfig hlam hu A) hscale_le
    have hscale_c'' : c''.scale = some tB := by
      rw [scaleConfig_scale s hscale_le, hscale_B]
    have hrep_B : Represents (2 ^ s) u (principalConfig (2 ^ s) u B) B :=
      represents_principalConfig hlam hu B
    -- Show `c''.countsLe (principalConfig (2^s) u B)`.
    have hcounts_le : c''.countsLe (principalConfig (2 ^ s) u B) := by
      intro idx
      obtain ⟨_, hbuckA, hsmallA⟩ := (represents_some_iff hscale_c'').mp hrep_c''
      obtain ⟨_, hbuckB, _⟩ := (represents_some_iff hscale_B).mp hrep_B
      by_cases hidx0 : idx.val = 0
      · have hidx_eq : idx = ⟨0, Nat.succ_pos _⟩ := Fin.ext hidx0
        subst hidx_eq
        have hB_cnt : (principalConfig (2 ^ s) u B).counts ⟨0, Nat.succ_pos _⟩ =
            ⌈setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) /
              (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ tB)⌉₊ := by
          rw [principalConfig_eq_upperConfigAt _ htB, upperConfigAt_counts_zero]
        rw [hB_cnt]
        set dw := ((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ tB
        have hdw_pos : 0 < dw := by positivity
        have hsmall_sub : smallGoods (2 ^ s) u tB A ⊆ smallGoods (2 ^ s) u tB B :=
          fun _ hj => mem_smallGoods_iff.mpr
            ⟨hA_sub_B (mem_smallGoods_iff.mp hj).1, (mem_smallGoods_iff.mp hj).2⟩
        have hVr_le : setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB A) ≤
            setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) :=
          setRoundedVal_mono hlam (fun j => (hu j).le) hsmall_sub
        have hlo := (abs_lt.mp hsmallA).1
        have hlt_real : (c''.counts ⟨0, Nat.succ_pos _⟩ : ℝ) <
            (⌈setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) / dw⌉₊ : ℝ) + 1 := by
          have h1 : (c''.counts ⟨0, Nat.succ_pos _⟩ : ℝ) * dw <
              setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) + dw := by linarith
          have h2 := (lt_div_iff₀ hdw_pos).mpr h1
          rw [add_div, div_self hdw_pos.ne'] at h2
          linarith [Nat.le_ceil (setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) / dw)]
        have hlt_nat : c''.counts ⟨0, Nat.succ_pos _⟩ <
            ⌈setRoundedVal (2 ^ s) u (smallGoods (2 ^ s) u tB B) / dw⌉₊ + 1 := by
          exact_mod_cast hlt_real
        omega
      · have hpos : 0 < idx.val := Nat.pos_of_ne_zero hidx0
        rw [hbuckA idx hpos, hbuckB idx hpos]
        exact Finset.card_le_card fun _ hj => mem_bucketGoods_iff.mpr
          ⟨hA_sub_B (mem_bucketGoods_iff.mp hj).1, (mem_bucketGoods_iff.mp hj).2⟩
    -- Show `edgeDiffVal ≥ 2^tB / 3` using `V(x_i) > 2^(tB - 1)` and Lemma 5.
    have hVi_gt : (2 : ℝ) ^ (tB - 1) < setVal u (B \ A) := by
      rw [hB_sdiff]
      simp only [B, prefixGoods, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and] at hjMax_B
      obtain ⟨i', hi'lt, hjMax_i'⟩ := hjMax_B
      have hi'_le : i' ≤ i := Fin.le_def.mpr (Nat.lt_succ_iff.mp hi'lt)
      have hsingle : u jMax ≤ setVal u (x.bundle i') :=
        Finset.single_le_sum (fun j _ => (hu j).le) hjMax_i'
      exact lt_of_lt_of_le hjMax_gt (hsingle.trans (hmono hi'_le))
    have hrep_c''_mk : Represents (2 ^ s) u ⟨some tB, c''.counts⟩ A := by
      have hmk : (⟨some tB, c''.counts⟩ : Config (2 ^ s)) = c'' :=
        Config.ext hscale_c''.symm rfl
      rw [hmk]; exact hrep_c''
    have hrep_B_mk : Represents (2 ^ s) u
        ⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ B := by
      have hmk : (⟨some tB, (principalConfig (2 ^ s) u B).counts⟩ : Config (2 ^ s)) =
          principalConfig (2 ^ s) u B :=
        Config.ext hscale_B.symm rfl
      rw [hmk]; exact hrep_B
    have hlem5 := (successive_error_bounds hs1 hu hAB_strict hrep_c''_mk hrep_B_mk).1
    have hhalf : (2 : ℝ) ^ (tB - 1) = (2 : ℝ) ^ tB / 2 := by
      rw [zpow_sub₀ two_ne_zero, zpow_one]
    have hdelta_le : ((2 ^ s : ℕ) : ℝ)⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div, one_div_le_one_div (Nat.cast_pos.mpr hlam) (by norm_num)]
      exact_mod_cast hlam_ge16
    have h2tB_pos : (0 : ℝ) < (2 : ℝ) ^ tB := zpow_pos two_pos tB
    refine ⟨hscale_le, hcounts_le, ?_⟩
    change scaleVal (principalConfig (2 ^ s) u B).scale / 3 ≤
      configDiffValue (2 ^ s) (principalConfig (2 ^ s) u B).scale c''.counts
        (principalConfig (2 ^ s) u B).counts
    rw [hscale_B, scaleVal_some]
    rw [scaleVal_some] at hlem5
    nlinarith

/-! ### Lemma 7 (`lem:approximation`, `main.tex:337`): Path-to-allocation approximation -/

/-- Per-agent approximation guarantee of **Lemma 7** (`lem:approximation`, `main.tex:341-343`):
for `s ≥ 4` (`δ ≤ 1/16 ≤ 1/12`), on any valid path `p` in `G` representing an allocation `x`
with `p i.castSucc = p i.succ → x.bundle i = ∅`, every agent `i` satisfies
`|(setVal u (x.bundle i)) - edgeDiffVal s (p i.castSucc) (p i.succ)| ≤ 8δ * edgeDiffVal`. -/
theorem per_agent_approx_of_path {n m s : ℕ} (hs : 4 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) {p : Fin (n + 1) → Config (2 ^ s)} {x : BundleAllocation n m}
    (hpath : IsConfigPath s u p)
    (hrep : PathRepresents s u p x)
    (hloop : ∀ i : Fin n, p i.castSucc = p i.succ → x.bundle i = ∅) (i : Fin n) :
    |setVal u (x.bundle i) - edgeDiffVal s (p i.castSucc) (p i.succ)| ≤
      8 * ((2 ^ s : ℕ) : ℝ)⁻¹ * edgeDiffVal s (p i.castSucc) (p i.succ) := by
  have hs1 : 1 ≤ s := by omega
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge16 : 16 ≤ 2 ^ s := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hdelta_le : ((2 ^ s : ℕ) : ℝ)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div, one_div_le_one_div (Nat.cast_pos.mpr hlam) (by norm_num)]
    exact_mod_cast hlam_ge16
  have hdelta_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ)⁻¹ := by positivity
  by_cases heq : p i.castSucc = p i.succ
  · rw [hloop i heq, ← heq, edgeDiffVal_self, setVal_empty]
    simp
  · have hedge := hpath.2.2.2 i
    rcases hedge with hsame | ⟨hscale_le, _, hge_third⟩
    · exact absurd hsame heq
    · set A := prefixGoods x i.val
      set B := prefixGoods x (i.val + 1)
      have hA_sub_B : A ⊆ B := by
        simp only [A, B, prefixGoods_succ]; exact Finset.subset_union_left
      have hB_sdiff : B \ A = x.bundle i := prefixGoods_succ_sdiff x i
      set c₁ := p i.castSucc
      set c₂ := p i.succ
      set c'' := scaleConfig s c₁ c₂.scale
      have hrep_c'' : Represents (2 ^ s) u c'' A :=
        represents_scaleConfig hs1 hu (hrep i.castSucc) hscale_le
      have hscale_c'' : c''.scale = c₂.scale := scaleConfig_scale s hscale_le
      have hrep_c₂ : Represents (2 ^ s) u c₂ B := hrep i.succ
      -- Since `c₁ ≠ c₂` and both are principal, `c₂.scale = some t₂`.
      cases hsc₂ : c₂.scale with
      | none =>
        exfalso
        have hsc₁ : c₁.scale = none := by
          rw [hsc₂] at hscale_le; cases h : c₁.scale <;> simp_all
        obtain ⟨A₁, hA₁⟩ := hpath.2.2.1 i.castSucc
        obtain ⟨A₂, hA₂⟩ := hpath.2.2.1 i.succ
        change c₁ = principalConfig (2 ^ s) u A₁ at hA₁
        change c₂ = principalConfig (2 ^ s) u A₂ at hA₂
        have hA₁0 : A₁ = ∅ := by
          by_contra hne
          obtain ⟨t, ht, _, _⟩ := principalScale_spec hu (Finset.nonempty_iff_ne_empty.mpr hne)
          have : c₁.scale = some t := by rw [hA₁, principalConfig_scale, ht]
          rw [hsc₁] at this; cases this
        have hA₂0 : A₂ = ∅ := by
          by_contra hne
          obtain ⟨t, ht, _, _⟩ := principalScale_spec hu (Finset.nonempty_iff_ne_empty.mpr hne)
          have : c₂.scale = some t := by rw [hA₂, principalConfig_scale, ht]
          rw [hsc₂] at this; cases this
        have : c₁ = c₂ := by rw [hA₁, hA₁0, hA₂, hA₂0]
        exact heq this
      | some t₂ =>
        have h2t₂_pos : (0 : ℝ) < (2 : ℝ) ^ t₂ := zpow_pos two_pos t₂
        -- Show `A ⊂ B` strictly (if `A = B`, then `edgeDiffVal < 2δ w₂ < w₂ / 3`).
        have hAB_strict : A ⊂ B := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub_B, fun hAB_eq => ?_⟩
          obtain ⟨_, hbuck1, hsmall1⟩ := (represents_some_iff (hscale_c''.trans hsc₂)).mp hrep_c''
          obtain ⟨_, hbuck2, hsmall2⟩ := (represents_some_iff hsc₂).mp hrep_c₂
          rw [hAB_eq] at hbuck1 hsmall1
          have hcnt_eq : ∀ idx : Fin (configDim (2 ^ s)), 0 < idx.val →
              c''.counts idx = c₂.counts idx := fun idx hidx => by
            rw [hbuck1 idx hidx, hbuck2 idx hidx]
          have hdiff_eq : edgeDiffVal s c₁ c₂ =
              ((c₂.counts ⟨0, Nat.succ_pos _⟩ : ℝ) - (c''.counts ⟨0, Nat.succ_pos _⟩ : ℝ)) *
                (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t₂) := by
            unfold edgeDiffVal
            change configDiffValue (2 ^ s) c₂.scale c''.counts c₂.counts = _
            rw [hsc₂, configDiffValue_some_split hlam t₂]
            have hrest :
                ∑ idx ∈ Finset.univ.erase (⟨0, configDim_pos (2 ^ s)⟩ : Fin (configDim (2 ^ s))),
                  ((c₂.counts idx : ℝ) - (c''.counts idx : ℝ)) * ((2 ^ s + idx.val : ℕ) : ℝ) *
                    (((2 ^ s : ℕ) : ℝ)⁻¹ ^ 2 * (2 : ℝ) ^ t₂) = 0 := by
              refine Finset.sum_eq_zero fun idx hidx => ?_
              have hpos : 0 < idx.val := Nat.pos_of_ne_zero fun h0 =>
                (Finset.mem_erase.mp hidx).1 (Fin.ext h0)
              rw [hcnt_eq idx hpos, sub_self, zero_mul, zero_mul]
            rw [hrest, add_zero]
          have hlt2dw : edgeDiffVal s c₁ c₂ < 2 * (((2 ^ s : ℕ) : ℝ)⁻¹ * (2 : ℝ) ^ t₂) := by
            rw [hdiff_eq]
            have h1 := (abs_lt.mp hsmall1).2
            have h2 := (abs_lt.mp hsmall2).1
            linarith
          rw [hsc₂, scaleVal_some] at hge_third
          nlinarith
        -- Now apply Lemma 5 (`successive_error_bounds`).
        have hrep_c''_mk : Represents (2 ^ s) u ⟨some t₂, c''.counts⟩ A := by
          have hmk : (⟨some t₂, c''.counts⟩ : Config (2 ^ s)) = c'' :=
            Config.ext (hscale_c''.trans hsc₂).symm rfl
          rw [hmk]; exact hrep_c''
        have hrep_c₂_mk : Represents (2 ^ s) u ⟨some t₂, c₂.counts⟩ B := by
          have hmk : (⟨some t₂, c₂.counts⟩ : Config (2 ^ s)) = c₂ :=
            Config.ext hsc₂.symm rfl
          rw [hmk]; exact hrep_c₂
        obtain ⟨hlo5, hhi5⟩ := successive_error_bounds hs1 hu hAB_strict hrep_c''_mk hrep_c₂_mk
        rw [hB_sdiff] at hlo5 hhi5
        have hedge_eq :
            edgeDiffVal s c₁ c₂ = configDiffValue (2 ^ s) (some t₂) c''.counts c₂.counts := by
          unfold edgeDiffVal; dsimp only [c'']; rw [hsc₂]
        rw [← hedge_eq] at hlo5 hhi5
        rw [hsc₂, scaleVal_some] at hge_third
        rw [scaleVal_some] at hlo5 hhi5
        set C_i := setVal u (x.bundle i)
        set C'_i := edgeDiffVal s c₁ c₂
        set δ := ((2 ^ s : ℕ) : ℝ)⁻¹
        set w₂ := (2 : ℝ) ^ t₂
        have hmul_lo : δ * (C_i - 2 * δ * w₂) < δ * C'_i :=
          mul_lt_mul_of_pos_left hlo5 hdelta_pos
        have hmul_d : δ * w₂ ≤ 3 * δ * C'_i := by nlinarith
        have hmul_d2 : δ * (δ * w₂) ≤ (1 / 16) * (δ * w₂) :=
          mul_le_mul_of_nonneg_right hdelta_le (by positivity)
        rw [abs_le]
        constructor <;> nlinarith

/-- **Lemma 7** (`lem:approximation`, `main.tex:337`): For `s ≥ 4`, if a path `p` in `G` represents
an allocation `x` (with `p i.castSucc = p i.succ → x.bundle i = ∅`), then the Nash welfare `C`
of `x` and the path cost `C'` satisfy `|C - C'| ≤ 8δ C'`. -/
theorem path_approx_nashWelfare {n m s : ℕ} (hs : 4 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (η : Fin n → ℝ) (hη : ∀ i, 0 < η i)
    {p : Fin (n + 1) → Config (2 ^ s)} {x : BundleAllocation n m}
    (hpath : IsConfigPath s u p)
    (hrep : PathRepresents s u p x)
    (hloop : ∀ i : Fin n, p i.castSucc = p i.succ → x.bundle i = ∅) :
    let I := WeightedInstance.ofIdentical u (fun j => (hu j).le) η hη
    |I.nashWelfare x - pathNashWelfare s η p| ≤
      8 * ((2 ^ s : ℕ) : ℝ)⁻¹ * pathNashWelfare s η p := by
  intro I
  have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hlam_ge16 : 16 ≤ 2 ^ s := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hdelta_le : ((2 ^ s : ℕ) : ℝ)⁻¹ ≤ 1 / 16 := by
    rw [inv_eq_one_div, one_div_le_one_div (Nat.cast_pos.mpr hlam) (by norm_num)]
    exact_mod_cast hlam_ge16
  set δ := ((2 ^ s : ℕ) : ℝ)⁻¹
  have h1m : 0 ≤ 1 - 8 * δ := by linarith
  have h1p : 0 ≤ 1 + 8 * δ := by positivity
  by_cases hn : 0 < n
  · have htw_pos : 0 < I.totalWeight := I.totalWeight_pos hn
    have htw_eq : I.totalWeight = ∑ i : Fin n, η i :=
      WeightedInstance.ofIdentical_totalWeight u (fun j => (hu j).le) η hη
    have hper : ∀ i : Fin n,
        (1 - 8 * δ) * edgeDiffVal s (p i.castSucc) (p i.succ) ≤ I.val.val i (x.bundle i) ∧
        I.val.val i (x.bundle i) ≤ (1 + 8 * δ) * edgeDiffVal s (p i.castSucc) (p i.succ) := by
      intro i
      have ha := abs_le.mp (per_agent_approx_of_path hs hu hpath hrep hloop i)
      simp only [I, WeightedInstance.ofIdentical_val]
      change _ ≤ setVal u (x.bundle i) ∧ setVal u (x.bundle i) ≤ _
      constructor <;> linarith
    have hedge_nn : ∀ i : Fin n, 0 ≤ edgeDiffVal s (p i.castSucc) (p i.succ) :=
      fun i => edgeDiffVal_nonneg_of_edge (hpath.2.2.2 i)
    -- Generic weighted-geometric-mean homogeneity helper for nonnegative vectors.
    have hgeom_le : ∀ {c : ℝ} (hc : 0 ≤ c) {a b : Fin n → ℝ}
        (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, c * a i ≤ b i),
        c * (∏ i : Fin n, (a i) ^ (η i)) ^ (1 / ∑ i : Fin n, η i) ≤
          (∏ i : Fin n, (b i) ^ (η i)) ^ (1 / ∑ i : Fin n, η i) := by
      intro c hc a b ha hb hle
      rcases hc.eq_or_lt with rfl | hcpos
      · rw [zero_mul]
        exact Real.rpow_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hb i) _) _
      · have hprod_le : ∏ i : Fin n, (c * a i) ^ (η i) ≤ ∏ i : Fin n, (b i) ^ (η i) := by
          have hsub : ∀ S : Finset (Fin n),
              ∏ i ∈ S, (c * a i) ^ (η i) ≤ ∏ i ∈ S, (b i) ^ (η i) := by
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert k S hk ih =>
              rw [Finset.prod_insert hk, Finset.prod_insert hk]
              exact mul_le_mul
                (Real.rpow_le_rpow (mul_nonneg hc (ha k)) (hle k) (hη k).le)
                ih
                (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (mul_nonneg hc (ha i)) _)
                (Real.rpow_nonneg (hb k) _)
          exact hsub Finset.univ
        have hfac : ∏ i : Fin n, (c * a i) ^ (η i) =
            c ^ (∑ i : Fin n, η i) * ∏ i : Fin n, (a i) ^ (η i) := by
          have hsplit : ∀ i : Fin n, (c * a i) ^ (η i) = c ^ (η i) * (a i) ^ (η i) :=
            fun i => Real.mul_rpow hc (ha i)
          simp_rw [hsplit, Finset.prod_mul_distrib]
          congr 1
          exact (Real.rpow_sum_of_pos hcpos η Finset.univ).symm
        rw [hfac] at hprod_le
        have hsum_pos : 0 < ∑ i : Fin n, η i := htw_eq ▸ htw_pos
        have hr := Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg hc _)
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ha i) _))
          hprod_le (by positivity : 0 ≤ 1 / ∑ i : Fin n, η i)
        rw [Real.mul_rpow (Real.rpow_nonneg hc _)
            (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ha i) _),
          ← Real.rpow_mul hc, mul_one_div_cancel hsum_pos.ne', Real.rpow_one] at hr
        exact hr
    have hmax_eq : ∀ i : Fin n, max (edgeDiffVal s (p i.castSucc) (p i.succ)) 0 =
        edgeDiffVal s (p i.castSucc) (p i.succ) := fun i => max_eq_left (hedge_nn i)
    have hC'_eq : pathNashWelfare s η p =
        (∏ i : Fin n, (edgeDiffVal s (p i.castSucc) (p i.succ)) ^ (η i)) ^
          (1 / ∑ i : Fin n, η i) := by
      unfold pathNashWelfare
      rw [dite_eq_left hn]
      simp_rw [hmax_eq]
    have hC_eq : I.nashWelfare x =
        (∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (η i)) ^ (1 / ∑ i : Fin n, η i) := by
      rw [I.nashWelfare_eq_of_pos hn x, htw_eq]
      simp only [I, WeightedInstance.ofIdentical_η]
    have hlo := hgeom_le h1m hedge_nn (fun i => I.val_nonneg i _) (fun i => (hper i).1)
    have hhi' : (∏ i : Fin n, (I.val.val i (x.bundle i)) ^ (η i)) ^ (1 / ∑ i : Fin n, η i) ≤
        (1 + 8 * δ) * (∏ i : Fin n, (edgeDiffVal s (p i.castSucc) (p i.succ)) ^ (η i)) ^
          (1 / ∑ i : Fin n, η i) := by
      have hpos1p : 0 < 1 + 8 * δ := by positivity
      have hinv := hgeom_le (by positivity : 0 ≤ (1 + 8 * δ)⁻¹)
        (fun i => I.val_nonneg i _) hedge_nn (fun i => by
          rw [inv_mul_le_iff₀ hpos1p]; exact (hper i).2)
      have := mul_le_mul_of_nonneg_left hinv hpos1p.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos1p.ne', one_mul] at this
    rw [hC_eq, hC'_eq, abs_le]
    constructor <;> linarith
  · rw [I.nashWelfare_eq_zero_of_not_pos hn x]
    unfold pathNashWelfare
    rw [dite_eq_right hn]
    simp


/-! ### Full path-to-allocation recovery (`alg:ptas`, line 4) -/

/-- Recover disjoint bundles `x_0, ..., x_{n-1}` from a configuration path `p` by iteratively
applying Lemma 4 (`extendSubset`) along `p` (`alg:ptas`, line 4, `main.tex:331`). -/
private noncomputable def recoverFromPathAux {n m : ℕ} (s : ℕ) (u : Fin m → ℝ)
    (p : Fin (n + 1) → Config (2 ^ s)) :
    (k : ℕ) → k ≤ n → StepM (Finset (Fin m) × (Fin k → Finset (Fin m)))
  | 0, _ => StepM.tick 1 (∅, Fin.elim0)
  | k + 1, hk =>
    let prev := recoverFromPathAux s u p k (Nat.le_of_succ_le hk)
    let cPrev := p ⟨k, by omega⟩
    let cCurr := p ⟨k + 1, by omega⟩
    let ext :=
      if cPrev = cCurr then StepM.tick 1 prev.val.1
      else extendSubset s u prev.val.1 cPrev cCurr
    let bundleK := ext.val \ prev.val.1
    let bundles : Fin (k + 1) → Finset (Fin m) :=
      Fin.snoc prev.val.2 bundleK
    ⟨(ext.val, bundles), prev.steps + ext.steps + m + 2⟩

/-- Specification of `recoverFromPathAux`: produces pairwise disjoint bundles whose prefix unions
are represented by `p`, with `p i.castSucc = p i.succ → bundle i = ∅`. -/
private theorem recoverFromPathAux_spec {n m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) {p : Fin (n + 1) → Config (2 ^ s)} (hpath : IsConfigPath s u p) :
    ∀ (k : ℕ) (hk : k ≤ n),
      let res := recoverFromPathAux s u p k hk
      let A := res.val.1
      let b := res.val.2
      (∀ i j : Fin k, i ≠ j → Disjoint (b i) (b j)) ∧
      (∀ r : ℕ, (hr : r ≤ k) →
        Represents (2 ^ s) u (p ⟨r, by omega⟩)
          ((Finset.univ.filter fun i : Fin k => i.val < r).biUnion b)) ∧
      A = (Finset.univ : Finset (Fin k)).biUnion b ∧
      (∀ i : Fin k, p ⟨i.val, by omega⟩ = p ⟨i.val + 1, by omega⟩ → b i = ∅) ∧
      res.steps ≤ k * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 1
  | 0, _ => by
    have hlam : 0 < 2 ^ s := Nat.pow_pos (by omega)
    refine ⟨fun i => i.elim0, fun r hr => ?_, by simp [recoverFromPathAux],
      fun i => i.elim0, by simp [recoverFromPathAux]⟩
    have hr0 : r = 0 := by omega
    subst hr0
    change Represents (2 ^ s) u (p 0) _
    rw [hpath.1]
    have hemp : (Finset.univ.filter fun i : Fin 0 => i.val < 0).biUnion
        (recoverFromPathAux s u p 0 (Nat.zero_le n)).val.2 = ∅ := by simp
    rw [hemp]
    exact represents_principalConfig hlam hu ∅
  | k + 1, hk => by
    have ih := recoverFromPathAux_spec hs hu hpath k (Nat.le_of_succ_le hk)
    obtain ⟨hdisj, hrep_prev, hA_eq, hloop_prev, hsteps_prev⟩ := ih
    set prev := recoverFromPathAux s u p k (Nat.le_of_succ_le hk)
    set A := prev.val.1
    set b := prev.val.2
    set cPrev := p ⟨k, by omega⟩
    set cCurr := p ⟨k + 1, by omega⟩
    have hrepA : Represents (2 ^ s) u cPrev A := by
      have := hrep_prev k le_rfl
      have hall : (Finset.univ.filter fun i : Fin k => i.val < k) = Finset.univ := by
        ext i; simp
      rw [hall, ← hA_eq] at this
      exact this
    have hedge : ConfigGraphEdge s cPrev cCurr := hpath.2.2.2 ⟨k, hk⟩
    set ext : StepM (Finset (Fin m)) :=
      if cPrev = cCurr then StepM.tick 1 A else extendSubset s u A cPrev cCurr
    have hext_spec : A ⊆ ext.val ∧ Represents (2 ^ s) u cCurr ext.val ∧
        ext.steps ≤ (configDim (2 ^ s) + 5) * (m + 3) + 3 ∧
        (cPrev = cCurr → ext.val = A) := by
      by_cases heq : cPrev = cCurr
      · simp only [ext, ite_eq_left heq, StepM.tick_val, StepM.tick_steps]
        refine ⟨Finset.Subset.rfl, heq ▸ hrepA, by omega, fun _ => trivial⟩
      · simp only [ext, ite_eq_right heq]
        rcases hedge with hsame | ⟨hw, hle, _⟩
        · exact absurd hsame heq
        · have hspec := extendSubset_spec hs hu hrepA hw (hpath.2.2.1 ⟨k + 1, by omega⟩) hle
          exact ⟨hspec.1, hspec.2.1, hspec.2.2, fun h => absurd h heq⟩
    obtain ⟨hA_sub, hrep_ext, hext_steps, hext_eq⟩ := hext_spec
    set bk := ext.val \ A
    set b' : Fin (k + 1) → Finset (Fin m) := Fin.snoc b bk
    have hdisj_bk : ∀ i : Fin k, Disjoint (b i) bk := fun i => by
      have hbi_A : b i ⊆ A := by
        rw [hA_eq]; exact Finset.subset_biUnion_of_mem b (Finset.mem_univ i)
      exact Finset.disjoint_of_subset_left hbi_A Finset.disjoint_sdiff
    have hdisj' : ∀ i j : Fin (k + 1), i ≠ j → Disjoint (b' i) (b' j) := by
      intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
        simp only [b', Fin.snoc_last, Fin.snoc_castSucc]
        exact (hdisj_bk j').symm
      · refine Fin.lastCases (fun _ => ?_) (fun j' h => ?_) j
        · simp only [b', Fin.snoc_last, Fin.snoc_castSucc]
          exact hdisj_bk i'
        · simp only [b', Fin.snoc_castSucc]
          exact hdisj i' j' fun he => h (congrArg Fin.castSucc he)
    have hbiUnion_lt : ∀ r : ℕ, r ≤ k →
        (Finset.univ.filter fun i : Fin (k + 1) => i.val < r).biUnion b' =
        (Finset.univ.filter fun i : Fin k => i.val < r).biUnion b := by
      intro r hr
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, hgi⟩
        refine ⟨⟨i.val, by omega⟩, hi, ?_⟩
        have hcast : i = (⟨i.val, by omega⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hcast] at hgi
        dsimp only [b'] at hgi
        rwa [Fin.snoc_castSucc] at hgi
      · rintro ⟨i, hi, hgi⟩
        exact ⟨i.castSucc, hi, by simpa [b'] using hgi⟩
    have hbiUnion_all : (Finset.univ : Finset (Fin (k + 1))).biUnion b' = ext.val := by
      ext g
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hgi⟩
        refine Fin.lastCases ?_ (fun i' => ?_) i hgi
        · simp only [b', Fin.snoc_last, bk, Finset.mem_sdiff]; exact fun h => h.1
        · simp only [b', Fin.snoc_castSucc]
          intro h
          apply hA_sub
          rw [hA_eq]
          exact Finset.mem_biUnion.mpr ⟨i', Finset.mem_univ i', h⟩
      · intro hg
        by_cases hgA : g ∈ A
        · rw [hA_eq] at hgA
          obtain ⟨i', _, hgi'⟩ := Finset.mem_biUnion.mp hgA
          exact ⟨i'.castSucc, by simpa [b'] using hgi'⟩
        · exact ⟨Fin.last k, by simp [b', bk, hg, hgA]⟩
    unfold recoverFromPathAux
    dsimp only
    refine ⟨hdisj', fun r hr => ?_, hbiUnion_all.symm, fun i heq => ?_, ?_⟩
    · by_cases hrk : r ≤ k
      · rw [hbiUnion_lt r hrk]
        exact hrep_prev r hrk
      · have hr_eq : r = k + 1 := by omega
        subst hr_eq
        have hall : (Finset.univ.filter fun i : Fin (k + 1) => i.val < k + 1) = Finset.univ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.isLt
        rw [hall, hbiUnion_all]
        exact hrep_ext
    · refine Fin.lastCases ?_ (fun i' => ?_) i heq
      · intro hsame
        simp only [Fin.snoc_last]
        rw [hext_eq hsame, Finset.sdiff_self]
      · intro hsame
        simp only [Fin.snoc_castSucc]
        exact hloop_prev i' hsame
    · change prev.steps + ext.steps + m + 2 ≤ _
      have hmul : (k + 1) * ((configDim (2 ^ s) + 6) * (m + 3) + 5) =
          k * ((configDim (2 ^ s) + 6) * (m + 3) + 5) +
            (configDim (2 ^ s) + 5) * (m + 3) + (m + 3) + 5 := by ring
      omega

/-- Build a `BundleAllocation n m` from a valid path `p` in `G`. -/
noncomputable def recoverFromPath {n m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) (p : Fin (n + 1) → Config (2 ^ s)) (hpath : IsConfigPath s u p) :
    StepM (BundleAllocation n m) :=
  let r := recoverFromPathAux s u p n le_rfl
  let alloc : BundleAllocation n m :=
    { bundle := r.val.2
      pairwiseDisjoint := fun {i j} hij =>
        (recoverFromPathAux_spec hs hu hpath n le_rfl).1 i j hij }
  ⟨alloc, r.steps⟩

/-- Specification of `recoverFromPath`: the recovered allocation is represented by `p`, respects
self-loops (`p i.castSucc = p i.succ → x_i = ∅`), and uses `O(n * λ^2 * m)` steps. -/
theorem recoverFromPath_spec {n m s : ℕ} (hs : 1 ≤ s) {u : Fin m → ℝ}
    (hu : ∀ j, 0 < u j) {p : Fin (n + 1) → Config (2 ^ s)} (hpath : IsConfigPath s u p) :
    let res := recoverFromPath hs hu p hpath
    PathRepresents s u p res.val ∧
    (∀ i : Fin n, p i.castSucc = p i.succ → res.val.bundle i = ∅) ∧
    res.steps ≤ n * ((configDim (2 ^ s) + 6) * (m + 3) + 5) + 1 := by
  have hspec := recoverFromPathAux_spec hs hu hpath n le_rfl
  refine ⟨fun k => ?_, fun i heq => hspec.2.2.2.1 i heq, hspec.2.2.2.2⟩
  exact hspec.2.1 k.val (Nat.le_of_lt_succ k.isLt)


end Papers.arxiv_2112_10199
