module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto Espuny Díaz, "Hamiltonicity of graphs perturbed by a random geometric graph",
arXiv:2102.02321, https://arxiv.org/abs/2102.02321. Original paper copyright (c) 2021-2022
Alberto Espuny Díaz, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Connected Component Bound in the Grid Friend Graph

This module proves an upper bound on the number of connected components of the subgraph induced by
the dense cells of the `d`-dimensional `m × ⋯ × m` grid friend graph, where two distinct cells are
friends when their coordinates differ by at most `1` in every dimension.

## Main declarations

- `Papers.arxiv_2102_02321.degree_le_three_pow_sub_one`: every cell in a grid
  friend graph has at most `3 ^ d - 1` friends.
- `Papers.arxiv_2102_02321.card_connectedComponents_nat_le`: exact natural-number
  bound on the number of connected components of the induced subgraph on `dense` cells in terms of
  `m ^ d / (m / 2 + 1)` and `2 ^ d * sparse.card`.
- `Papers.arxiv_2102_02321.card_connectedComponents_le`: real-valued upper bound
  `2 * (m : ℝ) ^ (d - 1) + (2 ^ d : ℝ) * (sparse.card : ℝ)` on the number of connected components.
- `Papers.arxiv_2102_02321.card_connectedComponents_le_exp_neg_div_three`:
  exponential component bound `Real.exp (-K / 3) * n` matching the paper's parameter regime.
- `Papers.arxiv_2102_02321.two_mul_pow_sub_one_le_exp_neg_div_three`:
  uniform-in-`d` bound `2 * (m : ℝ) ^ (d - 1) ≤ Real.exp (-K / 3) * n / 2` from `m ^ d = n / K`
  and `4 * Real.exp (K / 3) ≤ K * m`.

## Source correspondence

- ``: formalized as `card_connectedComponents_nat_le`,
  `card_connectedComponents_le`, and `card_connectedComponents_le_exp_neg_div_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_02321

open Finset

section GridHelpers

private lemma three_pow_sub_one_le_two_pow_mul {d : ℕ} (hd : 1 ≤ d) :
    3 ^ d - 1 ≤ 2 ^ d * (2 ^ d - 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ j =>
      have hk : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
      have hih := ih hk
      have h1 : 1 ≤ 3 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ 2 ^ (j + 1 + 1) := Nat.one_le_pow _ _ (by decide)
      have h4 : 1 ≤ 3 ^ (j + 1 + 1) := Nat.one_le_pow _ _ (by decide)
      zify [h1, h2, h3, h4] at hih ⊢
      have hpow2 : (2 : ℤ) ^ (j + 1) ≥ 2 := by
        have : (2 : ℤ) ^ 1 ≤ (2 : ℤ) ^ (j + 1) :=
          pow_le_pow_right₀ (by norm_num) hk
        simpa using this
      calc
        (3 : ℤ) ^ (j + 1 + 1) - 1 = 3 * ((3 : ℤ) ^ (j + 1) - 1) + 2 := by ring
        _ ≤ 3 * ((2 : ℤ) ^ (j + 1) * ((2 : ℤ) ^ (j + 1) - 1)) + 2 := by linarith
        _ ≤ (2 : ℤ) ^ (j + 1 + 1) * ((2 : ℤ) ^ (j + 1 + 1) - 1) := by
          have hexp : (2 : ℤ) ^ (j + 1 + 1) = 2 * (2 : ℤ) ^ (j + 1) := by ring
          rw [hexp]
          nlinarith

/-- In any grid friend graph on `Fin d → Fin m`, every cell has at most `3 ^ d - 1` neighbors. -/
theorem degree_le_three_pow_sub_one {d m : ℕ} {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    [DecidableRel G.Adj] (c : Fin d → Fin m) :
    G.degree c ≤ 3 ^ d - 1 := by
  classical
  let f : (Fin d → Fin m) → (Fin d → Fin 3) := fun c' i ↦
    if (c' i).val < (c i).val then 0
    else if (c' i).val = (c i).val then 1
    else 2
  have hinj : Set.InjOn f (G.neighborFinset c : Set (Fin d → Fin m)) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, hG] at ha hb
    funext i
    have hfi := congr_fun hab i
    have hai := ha.2 i
    have hbi := hb.2 i
    have hval : (a i).val = (b i).val := by
      simp only [f] at hfi
      split_ifs at hfi <;> omega
    exact Fin.ext hval
  have himg_sub : (G.neighborFinset c).image f ⊆
      (Finset.univ : Finset (Fin d → Fin 3)).erase (fun _ ↦ 1) := by
    intro y hy
    rw [Finset.mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    intro heq
    rw [SimpleGraph.mem_neighborFinset, hG] at ha
    apply ha.1
    funext i
    have hfi := congr_fun heq i
    have hval : (a i).val = (c i).val := by
      simp only [f] at hfi
      split_ifs at hfi
      · contradiction
      · assumption
      · contradiction
    exact Fin.ext hval.symm
  calc
    G.degree c = (G.neighborFinset c).card := rfl
    _ = ((G.neighborFinset c).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin d → Fin 3)).erase (fun _ ↦ 1)).card :=
      Finset.card_le_card himg_sub
    _ = 3 ^ d - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]

/-! ### Directional cubes and corner walk for small components -/

private def dirOf {d m : ℕ} (c₀ : Fin d → Fin m) (i : Fin d) : Bool :=
  decide (2 * (c₀ i).val < m)

private def progress {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m) (i : Fin d) : ℕ :=
  if dir i then (c i).val else m - 1 - (c i).val

private def totalProgress {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m) : ℕ :=
  ∑ i : Fin d, progress dir c i

private lemma progress_dirOf_le {d m : ℕ} (c₀ : Fin d → Fin m) (i : Fin d) :
    progress (dirOf c₀) c₀ i ≤ (m - 1) / 2 := by
  unfold progress dirOf
  have hlt := (c₀ i).isLt
  by_cases h : 2 * (c₀ i).val < m
  · simp only [decide_eq_true_eq, h, ↓reduceIte]
    omega
  · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
    omega

private def stepCell {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m)
    (hc : ∀ i : Fin d, progress dir c i < m - 1) (δ : Fin d → Bool) : Fin d → Fin m :=
  fun i ↦
    if δ i then
      if hdir : dir i then
        ⟨(c i).val + 1, by
          have hi := hc i
          unfold progress at hi
          simp only [hdir, ↓reduceIte] at hi
          omega⟩
      else
        ⟨(c i).val - 1, by
          have hlt := (c i).isLt
          omega⟩
    else c i

private lemma stepCell_val {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m)
    (hc : ∀ i : Fin d, progress dir c i < m - 1) (δ : Fin d → Bool) (i : Fin d) :
    (stepCell dir c hc δ i).val =
      if δ i then (if dir i then (c i).val + 1 else (c i).val - 1) else (c i).val := by
  unfold stepCell
  cases δ i <;> by_cases hdir : dir i <;> simp [hdir]

private lemma stepCell_injective {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m)
    (hc : ∀ i : Fin d, progress dir c i < m - 1) :
    Function.Injective (stepCell dir c hc) := by
  intro δ₁ δ₂ h
  funext i
  have hi := congr_arg Fin.val (congr_fun h i)
  rw [stepCell_val, stepCell_val] at hi
  have hpi := hc i
  unfold progress at hpi
  by_cases hdir : dir i
  · simp only [hdir, ↓reduceIte] at hi hpi
    cases h1 : δ₁ i <;> cases h2 : δ₂ i <;> simp only [h1, h2, ↓reduceIte,
      Bool.false_eq_true] at hi ⊢ <;> omega
  · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hi hpi
    have hpos : 0 < (c i).val := by omega
    cases h1 : δ₁ i <;> cases h2 : δ₂ i <;> simp only [h1, h2, ↓reduceIte,
      Bool.false_eq_true] at hi ⊢ <;> omega

private lemma stepCell_adj {d m : ℕ} {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dir : Fin d → Bool) (c : Fin d → Fin m)
    (hc : ∀ i : Fin d, progress dir c i < m - 1)
    {δ : Fin d → Bool} (hδ : δ ≠ fun _ ↦ false) :
    G.Adj c (stepCell dir c hc δ) := by
  rw [hG]
  refine ⟨?_, fun i ↦ ?_⟩
  · intro heq
    apply hδ
    apply stepCell_injective dir c hc
    have h0 : stepCell dir c hc (fun _ ↦ false) = c := by
      funext i
      exact Fin.ext (by simp [stepCell_val])
    exact heq.symm.trans h0.symm
  · have hpi := hc i
    unfold progress at hpi
    have hval := stepCell_val dir c hc δ i
    cases hδi : δ i
    · simp only [hδi, Bool.false_eq_true, ↓reduceIte] at hval
      omega
    · by_cases hdir : dir i
      · simp only [hdir, ↓reduceIte] at hpi
        simp only [hδi, hdir, ↓reduceIte] at hval
        omega
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hpi
        have hpos : 0 < (c i).val := by omega
        simp only [hδi, hdir, Bool.false_eq_true, ↓reduceIte] at hval
        omega

private lemma progress_stepCell {d m : ℕ} (dir : Fin d → Bool) (c : Fin d → Fin m)
    (hc : ∀ i : Fin d, progress dir c i < m - 1) (δ : Fin d → Bool) (i : Fin d) :
    progress dir (stepCell dir c hc δ) i = progress dir c i + if δ i then 1 else 0 := by
  have hpi := hc i
  have hval := stepCell_val dir c hc δ i
  unfold progress at hpi ⊢
  cases hδi : δ i
  · simp only [hδi, Bool.false_eq_true, ↓reduceIte] at hval ⊢
    by_cases hdir : dir i <;> simp only [hdir, Bool.false_eq_true, ↓reduceIte] <;> omega
  · by_cases hdir : dir i
    · simp only [hdir, ↓reduceIte] at hpi ⊢
      simp only [hδi, hdir, ↓reduceIte] at hval ⊢
      omega
    · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hpi ⊢
      simp only [hδi, hdir, Bool.false_eq_true, ↓reduceIte] at hval ⊢
      omega

private def progressStep {d m : ℕ} {G : SimpleGraph (Fin d → Fin m)}
    {dense : Finset (Fin d → Fin m)} (dir : Fin d → Bool)
    (γ : (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent)
    (u v : {x : Fin d → Fin m // x ∈ dense}) : Prop :=
  u ∈ γ.supp ∧ v ∈ γ.supp ∧ u ≠ v ∧
    ∀ i : Fin d, progress dir v.1 i = progress dir u.1 i ∨
      progress dir v.1 i = progress dir u.1 i + 1

private def hasProgressChain {d m : ℕ} {G : SimpleGraph (Fin d → Fin m)}
    {dense : Finset (Fin d → Fin m)} (dir : Fin d → Bool)
    (γ : (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent)
    (c₀ : {x : Fin d → Fin m // x ∈ dense}) (k : ℕ)
    (u : {x : Fin d → Fin m // x ∈ dense}) : Prop :=
  ∃ f : Fin (k + 1) → {x : Fin d → Fin m // x ∈ dense},
    f 0 = c₀ ∧ f ⟨k, Nat.lt_succ_self k⟩ = u ∧
    ∀ j : Fin k, progressStep dir γ (f j.castSucc) (f j.succ)

private lemma hasProgressChain_mem_and_bound {d m : ℕ}
    {G : SimpleGraph (Fin d → Fin m)}
    {dense : Finset (Fin d → Fin m)} (dir : Fin d → Bool)
    {γ : (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent}
    {c₀ : {x : Fin d → Fin m // x ∈ dense}} (hc₀ : c₀ ∈ γ.supp)
    (hc₀_prog : ∀ i : Fin d, progress dir c₀.1 i ≤ (m - 1) / 2)
    {k : ℕ} {u : {x : Fin d → Fin m // x ∈ dense}}
    (hchain : hasProgressChain dir γ c₀ k u) :
    u ∈ γ.supp ∧
      (∀ i : Fin d, progress dir u.1 i ≤ (m - 1) / 2 + k) ∧
      k < γ.supp.ncard := by
  classical
  obtain ⟨f, hf0, hfend, hfst⟩ := hchain
  have hmem : ∀ j : Fin (k + 1), f j ∈ γ.supp := by
    intro j
    cases hj : j.val with
    | zero =>
      rw [show j = 0 from Fin.ext hj, hf0]
      exact hc₀
    | succ j' =>
      have hlt : j' < k := by omega
      have hsucc : (⟨j', hlt⟩ : Fin k).succ = j := Fin.ext (by simp [hj])
      rw [← hsucc]
      exact (hfst ⟨j', hlt⟩).2.1
  have hu_mem : u ∈ γ.supp := by
    rw [← hfend]
    exact hmem ⟨k, Nat.lt_succ_self k⟩
  have hprog : ∀ i : Fin d, progress dir u.1 i ≤ (m - 1) / 2 + k := by
    intro i
    have haux : ∀ j : ℕ, (hj : j ≤ k) →
        progress dir (f ⟨j, by omega⟩).1 i ≤ (m - 1) / 2 + j := by
      intro j
      induction j with
      | zero =>
        intro _
        rw [show (⟨0, by omega⟩ : Fin (k + 1)) = 0 from rfl, hf0]
        simpa using hc₀_prog i
      | succ j' ih =>
        intro hj
        have hprev := ih (by omega)
        have hstep := (hfst ⟨j', by omega⟩).2.2.2 i
        have hcast : (⟨j', by omega⟩ : Fin k).castSucc = ⟨j', by omega⟩ := rfl
        have hsucc : (⟨j', by omega⟩ : Fin k).succ = ⟨j' + 1, by omega⟩ := rfl
        rw [hcast, hsucc] at hstep
        rcases hstep with h | h <;> omega
    rw [← hfend]
    exact haux k le_rfl
  have hstep_lt : ∀ {a b}, progressStep dir γ a b →
      totalProgress dir a.1 < totalProgress dir b.1 := by
    intro a b ⟨_, _, hne, hp⟩
    have hex : ∃ i : Fin d, progress dir a.1 i < progress dir b.1 i := by
      by_contra hall
      push Not at hall
      apply hne
      apply Subtype.ext
      funext i
      have hi := hp i
      have hle := hall i
      have heq : progress dir b.1 i = progress dir a.1 i := by omega
      unfold progress at heq
      have hla := (a.1 i).isLt
      have hlb := (b.1 i).isLt
      by_cases hdir : dir i
      · simp only [hdir, ↓reduceIte] at heq
        exact Fin.ext heq.symm
      · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at heq
        exact Fin.ext (by omega)
    obtain ⟨i₀, hi₀⟩ := hex
    unfold totalProgress
    apply Finset.sum_lt_sum
    · intro i _
      rcases hp i with h | h <;> omega
    · exact ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  have hmono : StrictMono fun j : Fin (k + 1) ↦ totalProgress dir (f j).1 := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    exact hstep_lt (hfst j)
  have hinj : Function.Injective f := fun a b hab ↦
    hmono.injective (by simp [hab])
  have hsub : (Finset.univ.image f) ⊆ γ.supp.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, _, rfl⟩ := hx
    rw [Set.mem_toFinset]
    exact hmem j
  have hcard : k + 1 ≤ γ.supp.ncard := by
    rw [Set.ncard_eq_toFinset_card']
    calc
      k + 1 = (Finset.univ : Finset (Fin (k + 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ γ.supp.toFinset.card := Finset.card_le_card hsub
  exact ⟨hu_mem, hprog, by omega⟩

private lemma exists_sparse_stepCell_vertex {d m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dense : Finset (Fin d → Fin m))
    (γ : (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent)
    (hsmall : γ.supp.ncard ≤ m / 2) :
    ∃ (dir : Fin d → Bool) (u : {x : Fin d → Fin m // x ∈ dense})
      (hu : ∀ i : Fin d, progress dir u.1 i < m - 1),
      u ∈ γ.supp ∧
      ∀ δ : Fin d → Bool, δ ≠ (fun _ ↦ false) → stepCell dir u.1 hu δ ∉ dense := by
  classical
  obtain ⟨c₀, hc₀⟩ := γ.nonempty_supp
  let dir : Fin d → Bool := dirOf c₀.1
  have hc₀_prog : ∀ i : Fin d, progress dir c₀.1 i ≤ (m - 1) / 2 := progress_dirOf_le c₀.1
  let Kset : Finset ℕ := (Finset.range (γ.supp.ncard + 1)).filter fun k ↦
    ∃ u, hasProgressChain dir γ c₀ k u
  have h0_mem : 0 ∈ Kset := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, c₀, fun _ ↦ c₀, rfl, rfl, fun j ↦ Fin.elim0 j⟩
  have hKne : Kset.Nonempty := ⟨0, h0_mem⟩
  let kmax := Kset.max' hKne
  have hkmax_mem : kmax ∈ Kset := Finset.max'_mem Kset hKne
  rw [Finset.mem_filter] at hkmax_mem
  obtain ⟨u, hchain_u⟩ := hkmax_mem.2
  have hspec_u := hasProgressChain_mem_and_bound dir hc₀ hc₀_prog hchain_u
  have hu_mem : u ∈ γ.supp := hspec_u.1
  have hkmax_lt : kmax < γ.supp.ncard := hspec_u.2.2
  have hu_bound : ∀ i : Fin d, progress dir u.1 i < m - 1 := by
    intro i
    have h1 : progress dir u.1 i ≤ (m - 1) / 2 + kmax := hspec_u.2.1 i
    omega
  refine ⟨dir, u, hu_bound, hu_mem, ?_⟩
  intro δ hδne hdense
  let v : {x : Fin d → Fin m // x ∈ dense} := ⟨stepCell dir u.1 hu_bound δ, hdense⟩
  have hadj : G.Adj u.1 v.1 := stepCell_adj hG dir u.1 hu_bound hδne
  have hv_mem : v ∈ γ.supp := γ.mem_supp_of_adj_mem_supp hu_mem hadj
  have hne : u ≠ v := fun heq ↦ G.ne_of_adj hadj (congr_arg Subtype.val heq)
  have hstep_uv : progressStep dir γ u v := by
    refine ⟨hu_mem, hv_mem, hne, fun i ↦ ?_⟩
    have hp := progress_stepCell dir u.1 hu_bound δ i
    cases hδi : δ i
    · left; simpa [v, hδi] using hp
    · right; simpa [v, hδi] using hp
  obtain ⟨f, hf0, hfend, hfst⟩ := hchain_u
  let f' : Fin (kmax + 1 + 1) → {x : Fin d → Fin m // x ∈ dense} :=
    fun j ↦ if hj : j.val < kmax + 1 then f ⟨j.val, hj⟩ else v
  have hchain_v : hasProgressChain dir γ c₀ (kmax + 1) v := by
    refine ⟨f', ?_, ?_, ?_⟩
    · simp [f', hf0]
    · simp [f']
    · intro j
      by_cases hj : j.val < kmax
      · have h1 : f' j.castSucc = f ⟨j.val, by omega⟩ :=
          dite_eq_left (show j.castSucc.val < kmax + 1 by simp; omega)
        have h2 : f' j.succ = f ⟨j.val + 1, by omega⟩ :=
          dite_eq_left (show j.succ.val < kmax + 1 by simp; omega)
        rw [h1, h2]
        exact hfst ⟨j.val, hj⟩
      · have hj_eq : j.val = kmax := by omega
        have h1 : f' j.castSucc = u := by
          have hlt : j.castSucc.val < kmax + 1 := by simp; omega
          rw [show f' j.castSucc = f ⟨j.castSucc.val, hlt⟩ from dite_eq_left hlt]
          have hidx : (⟨j.castSucc.val, hlt⟩ : Fin (kmax + 1)) =
              ⟨kmax, Nat.lt_succ_self kmax⟩ := Fin.ext (by simp [hj_eq])
          rw [hidx]
          exact hfend
        have h2 : f' j.succ = v :=
          dite_eq_right (show ¬ j.succ.val < kmax + 1 by simp [hj_eq])
        rw [h1, h2]
        exact hstep_uv
  have hk1_lt : kmax + 1 < γ.supp.ncard :=
    (hasProgressChain_mem_and_bound dir hc₀ hc₀_prog hchain_v).2.2
  have hk1_mem : kmax + 1 ∈ Kset := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, v, hchain_v⟩
  have hle : kmax + 1 ≤ kmax := Finset.le_max' Kset (kmax + 1) hk1_mem
  omega

/-- For every small connected component `γ` of the induced subgraph on `dense` cells
(having at most `m / 2` vertices), there is a cell in `γ` that is adjacent in `G` to at least
`2 ^ d - 1` distinct sparse cells. -/
private lemma small_component_sparse_neighbors {d m : ℕ} (hm : 2 ≤ m)
    {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dense : Finset (Fin d → Fin m))
    (γ : (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent)
    (hsmall : γ.supp.ncard ≤ m / 2)
    [DecidablePred fun s : Fin d → Fin m ↦
      ∃ c : {x : Fin d → Fin m // x ∈ dense}, c ∈ γ.supp ∧ G.Adj s c.1] :
    2 ^ d - 1 ≤
      ((Finset.univ \ dense).filter fun s ↦
        ∃ c : {x : Fin d → Fin m // x ∈ dense}, c ∈ γ.supp ∧ G.Adj s c.1).card := by
  classical
  obtain ⟨dir, u, hu_bound, hu_mem, hall_sparse⟩ :=
    exists_sparse_stepCell_vertex hm hG dense γ hsmall
  let NonZeroDelta : Finset (Fin d → Bool) := Finset.univ.erase (fun _ ↦ false)
  have hsub : NonZeroDelta.image (stepCell dir u.1 hu_bound) ⊆
      (Finset.univ \ dense).filter fun s ↦
        ∃ c : {x : Fin d → Fin m // x ∈ dense}, c ∈ γ.supp ∧ G.Adj s c.1 := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨δ, hδ, rfl⟩ := hs
    rw [Finset.mem_filter, Finset.mem_sdiff]
    have hδne : δ ≠ fun _ ↦ false := (Finset.mem_erase.mp hδ).1
    refine ⟨⟨Finset.mem_univ _, hall_sparse δ hδne⟩, u, hu_mem, ?_⟩
    exact (stepCell_adj hG dir u.1 hu_bound hδne).symm
  calc
    2 ^ d - 1 = NonZeroDelta.card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
    _ = (NonZeroDelta.image (stepCell dir u.1 hu_bound)).card :=
      (Finset.card_image_of_injective _ (stepCell_injective dir u.1 hu_bound)).symm
    _ ≤ ((Finset.univ \ dense).filter fun s ↦
          ∃ c : {x : Fin d → Fin m // x ∈ dense}, c ∈ γ.supp ∧ G.Adj s c.1).card :=
      Finset.card_le_card hsub

end GridHelpers

section MainBounds

/-- Exact natural-number upper bound on the number of connected components of the subgraph induced
by `dense` cells in a `d`-dimensional `m × ⋯ × m` grid friend graph (with `d ≥ 1` and `m ≥ 2`). -/
theorem card_connectedComponents_nat_le {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dense : Finset (Fin d → Fin m)) :
    Nat.card (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent ≤
      m ^ d / (m / 2 + 1) + 2 ^ d * (Finset.univ \ dense).card := by
  classical
  let Γ := G.induce (dense : Set (Fin d → Fin m))
  let _ : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let smallComps : Finset Γ.ConnectedComponent :=
    Finset.univ.filter fun γ ↦ γ.supp.ncard ≤ m / 2
  let largeComps : Finset Γ.ConnectedComponent :=
    Finset.univ.filter fun γ ↦ m / 2 < γ.supp.ncard
  have hpart : Fintype.card Γ.ConnectedComponent = largeComps.card + smallComps.card := by
    have hunion : largeComps ∪ smallComps = Finset.univ := by
      ext γ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, largeComps,
        smallComps]
      exact iff_true_intro (lt_or_ge (m / 2) γ.supp.ncard)
    have hdisj : Disjoint largeComps smallComps := by
      rw [Finset.disjoint_left]
      intro γ h1 h2
      rw [Finset.mem_filter] at h1 h2
      omega
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  -- Part A: Bound on large components.
  have hlarge : largeComps.card ≤ m ^ d / (m / 2 + 1) := by
    have hmul : largeComps.card * (m / 2 + 1) ≤ m ^ d := by
      have hsum_le : ∑ γ ∈ largeComps, (m / 2 + 1) ≤ ∑ γ ∈ largeComps, γ.supp.ncard := by
        apply Finset.sum_le_sum
        intro γ hγ
        rw [Finset.mem_filter] at hγ
        omega
      have hsum_all : ∑ γ ∈ largeComps, γ.supp.ncard ≤
          ∑ γ : Γ.ConnectedComponent, γ.supp.ncard :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have htot : ∑ γ : Γ.ConnectedComponent, γ.supp.ncard =
          Nat.card {x : Fin d → Fin m // x ∈ dense} :=
        Γ.sum_connectedComponent_ncard_supp
      have hdense_le : Nat.card {x : Fin d → Fin m // x ∈ dense} ≤ m ^ d := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
        calc
          dense.card ≤ (Finset.univ : Finset (Fin d → Fin m)).card :=
            Finset.card_le_univ dense
          _ = m ^ d := by simp
      calc
        largeComps.card * (m / 2 + 1) = ∑ _γ ∈ largeComps, (m / 2 + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ largeComps, γ.supp.ncard := hsum_le
        _ ≤ ∑ γ : Γ.ConnectedComponent, γ.supp.ncard := hsum_all
        _ = Nat.card {x : Fin d → Fin m // x ∈ dense} := htot
        _ ≤ m ^ d := hdense_le
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hmul
  -- Part B: Double counting sparse cells against small components.
  let sparse : Finset (Fin d → Fin m) := Finset.univ \ dense
  let R : (Fin d → Fin m) → Γ.ConnectedComponent → Prop :=
    fun s γ ↦ ∃ c : {x : Fin d → Fin m // x ∈ dense}, c ∈ γ.supp ∧ G.Adj s c.1
  have hsmall : smallComps.card ≤ 2 ^ d * sparse.card := by
    have hlower : smallComps.card * (2 ^ d - 1) ≤
        ∑ γ ∈ smallComps, (sparse.filter fun s ↦ R s γ).card := by
      calc
        smallComps.card * (2 ^ d - 1) = ∑ _γ ∈ smallComps, (2 ^ d - 1) := by
          rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ γ ∈ smallComps, (sparse.filter fun s ↦ R s γ).card := by
          apply Finset.sum_le_sum
          intro γ hγ
          rw [Finset.mem_filter] at hγ
          exact small_component_sparse_neighbors hm hG dense γ hγ.2
    have hdouble :
        ∑ γ ∈ smallComps, (sparse.filter fun s ↦ R s γ).card =
        ∑ s ∈ sparse, (smallComps.filter fun γ ↦ R s γ).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hupper : ∑ s ∈ sparse, (smallComps.filter fun γ ↦ R s γ).card ≤
        sparse.card * (3 ^ d - 1) := by
      calc
        ∑ s ∈ sparse, (smallComps.filter fun γ ↦ R s γ).card
          ≤ ∑ _s ∈ sparse, (3 ^ d - 1) := by
            apply Finset.sum_le_sum
            intro s _
            let pick : Γ.ConnectedComponent → Fin d → Fin m := fun γ ↦
              if h : R s γ then h.choose.1 else s
            have hinj : Set.InjOn pick ((smallComps.filter fun γ ↦ R s γ) :
                Set Γ.ConnectedComponent) := by
              intro γ₁ hγ₁ γ₂ hγ₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hγ₁ hγ₂
              simp only [pick, hγ₁.2, hγ₂.2, ↓reduceDIte] at heq
              have hc1 : hγ₁.2.choose ∈ γ₁.supp := hγ₁.2.choose_spec.1
              have hc2 : hγ₂.2.choose ∈ γ₂.supp := hγ₂.2.choose_spec.1
              have hsubeq : hγ₁.2.choose = hγ₂.2.choose := Subtype.ext heq
              rw [hsubeq] at hc1
              exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hc1 hc2
            have himg_sub : (smallComps.filter fun γ ↦ R s γ).image pick ⊆ G.neighborFinset s := by
              intro x hx
              rw [Finset.mem_image] at hx
              obtain ⟨γ, hγ, rfl⟩ := hx
              rw [Finset.mem_filter] at hγ
              simp only [pick, hγ.2, ↓reduceDIte, SimpleGraph.mem_neighborFinset]
              exact hγ.2.choose_spec.2
            calc
              (smallComps.filter fun γ ↦ R s γ).card
                = ((smallComps.filter fun γ ↦ R s γ).image pick).card :=
                  (Finset.card_image_of_injOn hinj).symm
              _ ≤ (G.neighborFinset s).card := Finset.card_le_card himg_sub
              _ = G.degree s := rfl
              _ ≤ 3 ^ d - 1 := degree_le_three_pow_sub_one hG s
        _ = sparse.card * (3 ^ d - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hcomb : smallComps.card * (2 ^ d - 1) ≤ (2 ^ d * sparse.card) * (2 ^ d - 1) := by
      calc
        smallComps.card * (2 ^ d - 1) ≤ sparse.card * (3 ^ d - 1) :=
          hlower.trans (hdouble.le.trans hupper)
        _ ≤ sparse.card * (2 ^ d * (2 ^ d - 1)) :=
          Nat.mul_le_mul_left _ (three_pow_sub_one_le_two_pow_mul hd)
        _ = (2 ^ d * sparse.card) * (2 ^ d - 1) := by ring
    have hpos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
      omega
    exact Nat.le_of_mul_le_mul_right hcomb hpos
  rw [hpart]
  exact Nat.add_le_add hlarge hsmall

/-- Real-valued upper bound on the number of connected components of the subgraph induced by
`dense` cells in a `d`-dimensional `m × ⋯ × m` grid friend graph (with `d ≥ 1` and `m ≥ 2`). -/
theorem card_connectedComponents_le {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dense : Finset (Fin d → Fin m)) :
    (Nat.card (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent : ℝ) ≤
      2 * (m : ℝ) ^ (d - 1) + (2 ^ d : ℝ) * ((Finset.univ \ dense).card : ℝ) := by
  have hnat := card_connectedComponents_nat_le hd hm hG dense
  have hreal : (Nat.card (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent : ℝ) ≤
      ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) +
        (2 ^ d : ℝ) * ((Finset.univ \ dense).card : ℝ) := by
    exact_mod_cast hnat
  have hdiv_le : ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) ≤ 2 * (m : ℝ) ^ (d - 1) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hdenom_pos : (0 : ℝ) < ((m / 2 + 1 : ℕ) : ℝ) := by positivity
    have hmul_nat : (m ^ d / (m / 2 + 1)) * (m / 2 + 1) ≤ m ^ d :=
      Nat.div_mul_le_self _ _
    have hmul_real : ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) * ((m / 2 + 1 : ℕ) : ℝ) ≤ (m : ℝ) ^ d := by
      exact_mod_cast hmul_nat
    have hhalf : (m : ℝ) / 2 ≤ ((m / 2 + 1 : ℕ) : ℝ) := by
      have : m ≤ 2 * (m / 2 + 1) := by omega
      have h2 : (m : ℝ) ≤ 2 * ((m / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hpow : (m : ℝ) ^ d = (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have h1 : ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) ^ (d - 1) * (m : ℝ) := by
      calc
        ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) * ((m : ℝ) / 2)
          ≤ ((m ^ d / (m / 2 + 1) : ℕ) : ℝ) * ((m / 2 + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg _)
        _ ≤ (m : ℝ) ^ d := hmul_real
        _ = (m : ℝ) ^ (d - 1) * (m : ℝ) := hpow
    nlinarith
  linarith

/-- Exponential upper bound on the number of connected components of the dense-cell friend graph
under the paper's parameter relations: when `sparse` has at most `Real.exp (-K / 2) * n` cells,
`2 ^ d * Real.exp (-K / 2) ≤ Real.exp (-K / 3) / 2`, and
`2 * (m : ℝ) ^ (d - 1) ≤ Real.exp (-K / 3) * n / 2`, the number of connected components is at most
`Real.exp (-K / 3) * n`. -/
theorem card_connectedComponents_le_exp_neg_div_three {d m : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m)
    {K n : ℝ} (hn : 0 ≤ n)
    {G : SimpleGraph (Fin d → Fin m)}
    (hG : ∀ c₁ c₂, G.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∀ i : Fin d, Int.natAbs ((c₁ i : ℤ) - (c₂ i : ℤ)) ≤ 1)
    (dense : Finset (Fin d → Fin m))
    (hsparse : ((Finset.univ \ dense).card : ℝ) ≤ Real.exp (-K / 2) * n)
    (hK : (2 ^ d : ℝ) * Real.exp (-K / 2) ≤ Real.exp (-K / 3) / 2)
    (hm_large : 2 * (m : ℝ) ^ (d - 1) ≤ Real.exp (-K / 3) * n / 2) :
    (Nat.card (G.induce (dense : Set (Fin d → Fin m))).ConnectedComponent : ℝ) ≤
      Real.exp (-K / 3) * n := by
  have hmain := card_connectedComponents_le hd hm hG dense
  have h2d_nonneg : (0 : ℝ) ≤ (2 ^ d : ℝ) := by positivity
  have hterm2 : (2 ^ d : ℝ) * ((Finset.univ \ dense).card : ℝ) ≤ Real.exp (-K / 3) * n / 2 := by
    calc
      (2 ^ d : ℝ) * ((Finset.univ \ dense).card : ℝ)
        ≤ (2 ^ d : ℝ) * (Real.exp (-K / 2) * n) :=
          mul_le_mul_of_nonneg_left hsparse h2d_nonneg
      _ = ((2 ^ d : ℝ) * Real.exp (-K / 2)) * n := by ring
      _ ≤ (Real.exp (-K / 3) / 2) * n := mul_le_mul_of_nonneg_right hK hn
      _ = Real.exp (-K / 3) * n / 2 := by ring
  linarith

/-- Uniform-in-`d` sufficient condition for the large-component term in
`card_connectedComponents_le_exp_neg_div_three`: when `(m : ℝ) ^ d = n / K` with `0 < K`,
`2 * (m : ℝ) ^ (d - 1) = 2 * n / (K * m)`, so `K * m ≥ 4 * Real.exp (K / 3)` implies
`2 * (m : ℝ) ^ (d - 1) ≤ Real.exp (-K / 3) * n / 2` for all `d ≥ 1`. -/
theorem two_mul_pow_sub_one_le_exp_neg_div_three {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    {K n : ℝ} (hK : 0 < K) (hn : 0 ≤ n)
    (hgrid : (m : ℝ) ^ d = n / K)
    (hKm : 4 * Real.exp (K / 3) ≤ K * (m : ℝ)) :
    2 * (m : ℝ) ^ (d - 1) ≤ Real.exp (-K / 3) * n / 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hpow : (m : ℝ) ^ (d - 1) = (m : ℝ) ^ d / (m : ℝ) := by
    rw [eq_div_iff hm_pos.ne', ← pow_succ, Nat.sub_add_cancel hd]
  have hKm_pos : 0 < K * (m : ℝ) := mul_pos hK hm_pos
  have hexp_pos : 0 < Real.exp (K / 3) := Real.exp_pos _
  have hneg_exp : Real.exp (-K / 3) = (Real.exp (K / 3))⁻¹ := by
    rw [← Real.exp_neg, neg_div]
  rw [hpow, hgrid, hneg_exp]
  have hinv : 4 / (K * (m : ℝ)) ≤ (Real.exp (K / 3))⁻¹ := by
    rw [div_le_iff₀ hKm_pos, inv_mul_eq_div, le_div_iff₀ hexp_pos]
    linarith
  have h1 : 2 * (n / K / (m : ℝ)) = (4 / (K * (m : ℝ))) * (n / 2) := by
    field_simp [hK.ne', hm_pos.ne']
    ring
  rw [h1]
  have h2 : (Real.exp (K / 3))⁻¹ * n / 2 = (Real.exp (K / 3))⁻¹ * (n / 2) := by ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right hinv (by linarith)

end MainBounds

end Papers.arxiv_2102_02321
