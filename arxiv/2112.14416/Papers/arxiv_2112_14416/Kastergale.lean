module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14416.EffectiveMLConstruction
public import Papers.arxiv_2112_14416.GameMultiCoordVariance
public import Papers.arxiv_2112_14416.GameVarianceReduction
public import Papers.arxiv_2112_14416.KastergaleUniversal
public import Papers.arxiv_2112_14416.SidedApproxClasses

import TauCeti.Computability.RE

/-!
# Irreducibility of Kastergales to Left-c.e. Supermartingales

Formalizes Section 3 of Barmpalias and Liu (`arXiv:2112.14416`), proving Theorem 1.3: there
exists a non-Martin-Löf-random binary sequence on which no kastergale succeeds.

1. **Base variance strategy (`kastergale_varianceWins_one`)**: for `k = 1`, Alice enumerates all
   strings of length `m` starting with `true` except `true^m`, branching if Baby commits a
   strict side preference at the root (`[false]` vs `[true]`) and otherwise forcing `M []`
   within `2⁻¹ ^ (m - 1)` of `1` while reserving half the measure.
2. **Game reduction chain**: lifts `ClassVarianceWins ![kastergaleApproxClass]` to `Fin k`
   tuples (`kastergale_varianceWins`), restricted dynamic games
   (`kastergale_restrictedDynamicWins`), strict dynamic games (`kastergale_dynamicWinsStrict`),
   `(1 - δ, 1 - aδ)` catching games (`kastergale_catchWins_delta`), and arbitrary `(c, ε)`
   catching games (`kastergale_catchWins`).
3. **Effective Martin-Löf test construction (`exists_nonRandom_not_succeedsOn_kastergale`)**:
   instantiates `exists_nonRandom_not_succeedsOn_of_stageRat` on `kasterStageRat` and
   `kastergaleApproxClass`, then scales any kastergale `M` to `M [] ≤ 1` and matches it to
   `enumCEKastergale e_d e_p`.

## Main declarations

- `Papers.arxiv_2112_14416.kastergale_varianceWins_one`
- `Papers.arxiv_2112_14416.kastergale_varianceWins`
- `Papers.arxiv_2112_14416.kastergale_restrictedDynamicWins`
- `Papers.arxiv_2112_14416.kastergale_dynamicWinsStrict`
- `Papers.arxiv_2112_14416.kastergale_catchWins_delta`
- `Papers.arxiv_2112_14416.kastergale_catchWins`
- `Papers.arxiv_2112_14416.exists_nonRandom_not_succeedsOn_kastergale`

## Source correspondence

Corresponds to `arXiv:2112.14416`:
- `partialsided5.tex`:
  - Strategy 3.16 (`\label{singstrategy0}`, lines 524–549): `kastergale_varianceWins_one`.
  - Lemma 3.15 (`\label{singlem966}`, lines 489–494): `kastergale_varianceWins`.
  - Lemma 3.11 (`\label{singlem943}`, lines 255–263): `kastergale_restrictedDynamicWins`.
  - Lemma 3.8 (`\label{singques960}`, lines 203–207): `kastergale_dynamicWinsStrict`.
  - Lemma 3.5 (`\label{singlem942}`, lines 151–158): `kastergale_catchWins_delta`.
  - Lemma 3.2 (`\label{singlem941}`, lines 58–63): `kastergale_catchWins`.
- `sidedcombine-main2.tex` (`\label{singth1}`, lines 388–392) and `partialsided5.tex` (lines
  106–108): `exists_nonRandom_not_succeedsOn_kastergale`.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability InformationTheory

/-! ### 1. Kastergale Locking Symmetry and Finite-Word Helpers -/

private lemma kastergaleApproxClass_lock_false {L : List (List Bool → ℝ)}
    (hL : L ∈ kastergaleApproxClass) {σ : List Bool}
    (hlt : ∃ M ∈ L, M (σ ++ [false]) < M (σ ++ [true])) :
    ∀ M ∈ L, M (σ ++ [false]) ≤ M (σ ++ [true]) := by
  intro M hM
  by_contra! hgt
  have hlock := (mem_kastergaleApproxClass_iff.mp hL).2.2.2 σ ⟨M, hM, hgt⟩
  obtain ⟨M₀, hM₀, hlt₀⟩ := hlt
  linarith [hlock M₀ hM₀]

private lemma vecL1Norm_finOne_eq {v : Fin 1 → ℝ} (hv : 0 ≤ v 0) :
    vecL1Norm v = v 0 := by
  simp [vecL1Norm_def, abs_of_nonneg hv]

private lemma dedup_length_eq_card_kaster (A : List (List Bool)) :
    A.dedup.length = A.toFinset.card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup A)]; congr 1; ext x; simp

private lemma wordListMeasure_lt_one_of_not_mem {m : ℕ} {A : List (List Bool)}
    (hA : ∀ σ ∈ A, σ.length = m) {τ₀ : List Bool} (hτ₀ : τ₀.length = m)
    (hnot : τ₀ ∉ A) : wordListMeasure m A < 1 := by
  have hsub : A.toFinset ⊂ stringsOfLength m := by
    rw [Finset.ssubset_iff_of_subset fun σ hσ ↦
      mem_stringsOfLength.mpr (hA σ (List.mem_toFinset.mp hσ))]
    exact ⟨τ₀, mem_stringsOfLength.mpr hτ₀, by simpa using hnot⟩
  have hcard : A.dedup.length < 2 ^ m := by
    rw [dedup_length_eq_card_kaster]
    exact (Finset.card_lt_card hsub).trans_eq (card_stringsOfLength m)
  rw [wordListMeasure_def]
  calc (A.dedup.length : ℝ) * (2 : ℝ)⁻¹ ^ m
      < ((2 ^ m : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ m :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma wordListMeasure_le_half_of_head_true {d' : ℕ} {A : List (List Bool)}
    (hA : ∀ τ ∈ A, ∃ u : List Bool, u.length = d' ∧ τ = [true] ++ u) :
    wordListMeasure (d' + 1) A ≤ 1 / 2 := by
  have hsub : A.toFinset ⊆ (stringsOfLength d').image ([true] ++ ·) := fun τ hτ ↦ by
    obtain ⟨u, hu, rfl⟩ := hA τ (List.mem_toFinset.mp hτ)
    exact Finset.mem_image.mpr ⟨u, mem_stringsOfLength.mpr hu, rfl⟩
  have hcard : A.dedup.length ≤ 2 ^ d' := by
    rw [dedup_length_eq_card_kaster]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (card_stringsOfLength d'))
  rw [wordListMeasure_def, pow_succ']
  calc (A.dedup.length : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ d')
      ≤ ((2 ^ d' : ℕ) : ℝ) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ d') :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = 1 / 2 := by
        have hp : ((2 ^ d' : ℕ) : ℝ) * (2 : ℝ)⁻¹ ^ d' = 1 := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
        linear_combination (2 : ℝ)⁻¹ * hp

private lemma supermartingale_child_ge_one {M : List Bool → ℝ} (hM : IsSupermartingale M)
    {d' : ℕ} {b : Bool} (hge : ∀ u ∈ stringsOfLength d', 1 ≤ M ([b] ++ u)) :
    1 ≤ M [b] := by
  have hsum := (isSupermartingale_shift hM [b]).sum_stringsOfLength_le d'
  simp only [List.append_nil] at hsum
  have hlow : (2 : ℝ) ^ d' ≤ ∑ u ∈ stringsOfLength d', M ([b] ++ u) := by
    calc (2 : ℝ) ^ d' = ∑ _u ∈ stringsOfLength d', (1 : ℝ) := by
          rw [Finset.sum_const, card_stringsOfLength, nsmul_eq_mul, mul_one,
            Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ ∑ u ∈ stringsOfLength d', M ([b] ++ u) := Finset.sum_le_sum hge
  have hpow : (0 : ℝ) < (2 : ℝ) ^ d' := by positivity
  nlinarith

private lemma supermartingale_child_ge_one_sub {M : List Bool → ℝ} (hM : IsSupermartingale M)
    {d' : ℕ}
    (hge : ∀ u ∈ (stringsOfLength d').erase (List.replicate d' true), 1 ≤ M ([true] ++ u)) :
    1 - (2 : ℝ)⁻¹ ^ d' ≤ M [true] := by
  let z₁ : List Bool := List.replicate d' true
  have hz₁ : z₁ ∈ stringsOfLength d' := mem_stringsOfLength.mpr (by simp [z₁])
  have hsum := (isSupermartingale_shift hM [true]).sum_stringsOfLength_le d'
  simp only [List.append_nil] at hsum
  have hsplit := Finset.add_sum_erase (stringsOfLength d') (fun u ↦ M ([true] ++ u)) hz₁
  have hcard : ((stringsOfLength d').erase z₁).card = 2 ^ d' - 1 := by
    rw [Finset.card_erase_of_mem hz₁, card_stringsOfLength]
  have hpos_pow : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
  have hlow : (2 : ℝ) ^ d' - 1 ≤ ∑ u ∈ stringsOfLength d', M ([true] ++ u) := by
    have h1 : (2 : ℝ) ^ d' - 1 = ∑ _u ∈ (stringsOfLength d').erase z₁, (1 : ℝ) := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one, Nat.cast_sub hpos_pow,
        Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2 : ∑ _u ∈ (stringsOfLength d').erase z₁, (1 : ℝ) ≤
        ∑ u ∈ (stringsOfLength d').erase z₁, M ([true] ++ u) := Finset.sum_le_sum hge
    linarith [hM.nonneg ([true] ++ z₁)]
  have hmul := mul_le_mul_of_nonneg_left (hlow.trans hsum)
    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ d')
  have hp : (2 : ℝ)⁻¹ ^ d' * (2 : ℝ) ^ d' = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  have hlhs : (2 : ℝ)⁻¹ ^ d' * ((2 : ℝ) ^ d' - 1) = 1 - (2 : ℝ)⁻¹ ^ d' := by
    linear_combination hp
  have hrhs : (2 : ℝ)⁻¹ ^ d' * ((2 : ℝ) ^ d' * M [true]) = M [true] := by
    linear_combination M [true] * hp
  linarith

/-! ### 2. Base Strategy for `k = 1` (`kastergale_varianceWins_one`) -/

private lemma canWinFrom_kastergale_playList {a Δ : ℝ} {m : ℕ}
    (orig : List (List Bool)) {τ₀ : List Bool} (hτ₀ : τ₀.length = m)
    {P : GameHistory 1 → Prop}
    (hP_step : ∀ h σ M, P h → σ.length = m → σ ∉ playedStrings h →
      (histCoord h M 0 ∈ kastergaleApproxClass ∧
        ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ)) →
      P (h ++ [(σ, M)]))
    (hEnd : ∀ h, P h → (∀ σ ∈ orig, σ ∈ playedStrings h) →
      wordListMeasure m (playedStrings h) < 1 →
      ∃ hne : h ≠ [],
        1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
          (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
        Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset) :
    ∀ (todo : List (List Bool)) (h_cur : GameHistory 1),
      todo.Nodup → (∀ σ ∈ todo, σ.length = m ∧ σ ∉ playedStrings h_cur) →
      τ₀ ∉ todo → τ₀ ∉ playedStrings h_cur →
      (∀ σ ∈ playedStrings h_cur, σ.length = m) →
      (∀ σ ∈ orig, σ ∈ todo ∨ σ ∈ playedStrings h_cur) → P h_cur →
      CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
        (fun h σ M ↦
          (∀ j : Fin 1, histCoord h M j ∈ (![kastergaleApproxClass] : Fin 1 → _) j) ∧
          ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
        (fun h ↦ ∃ hne : h ≠ [],
          1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
            (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
          Δ ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
        (fun A ↦ wordListMeasure m A < 1) h_cur := by
  intro todo
  induction todo with
  | nil =>
    intro h_cur _ _ _ hτ₀_h hlen hcov hP
    have hcost := wordListMeasure_lt_one_of_not_mem hlen hτ₀ hτ₀_h
    exact CanWinFrom.win
      (hEnd h_cur hP (fun σ hσ ↦ (hcov σ hσ).resolve_left List.not_mem_nil) hcost) hcost
  | cons σ₀ rest ih =>
    intro h_cur hnodup htodo hτ₀_todo hτ₀_h hlen hcov hP
    obtain ⟨hσ₀_len, hσ₀_not⟩ := htodo σ₀ List.mem_cons_self
    have hτ₀_cons : τ₀ ∉ σ₀ :: playedStrings h_cur := by
      rw [List.mem_cons]; push Not
      exact ⟨fun h ↦ hτ₀_todo (h ▸ List.mem_cons_self), hτ₀_h⟩
    have hlen_cons : ∀ τ ∈ σ₀ :: playedStrings h_cur, τ.length = m := fun τ hτ ↦
      (List.mem_cons.mp hτ).elim (· ▸ hσ₀_len) (hlen τ)
    have hcost_step : wordListMeasure m (σ₀ :: playedStrings h_cur) < 1 :=
      wordListMeasure_lt_one_of_not_mem hlen_cons hτ₀ hτ₀_cons
    refine CanWinFrom.step σ₀ ⟨hσ₀_len, hσ₀_not⟩ hcost_step fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    have h𝓜₀ : histCoord h_cur M 0 ∈ kastergaleApproxClass := by simpa using h𝓜 0
    have hps_next : playedStrings (h_cur ++ [(σ₀, M)]) = playedStrings h_cur ++ [σ₀] := by simp
    refine ih (h_cur ++ [(σ₀, M)]) (List.nodup_cons.mp hnodup).2 (fun σ hσ ↦ ?_)
      (fun h ↦ hτ₀_todo (List.mem_cons_of_mem _ h)) ?_ ?_ ?_
      (hP_step h_cur σ₀ M hP hσ₀_len hσ₀_not ⟨h𝓜₀, hcatch⟩)
    · obtain ⟨hl, hnot⟩ := htodo σ (List.mem_cons_of_mem _ hσ)
      refine ⟨hl, fun hm ↦ ?_⟩
      rw [hps_next, List.mem_append, List.mem_singleton] at hm
      exact hm.elim hnot fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hσ)
    · rw [hps_next, List.mem_append, List.mem_singleton]
      rintro (h | h)
      · exact hτ₀_h h
      · exact hτ₀_todo (h ▸ List.mem_cons_self)
    · intro τ hτ
      rw [hps_next, List.mem_append, List.mem_singleton] at hτ
      exact hτ.elim (hlen τ) (· ▸ hσ₀_len)
    · intro σ hσ
      rcases hcov σ hσ with hmem | hmem
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · exact Or.inr (by simp [hps_next])
        · exact Or.inl hrest
      · exact Or.inr (by simp [hps_next, hmem])

/-- **Strategy 3.16 (`singstrategy0`, `k = 1`)**: Alice wins
`ClassVarianceWins ![kastergaleApproxClass] a Δ m` for every `a > 0`. -/
theorem kastergale_varianceWins_one {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, ∃ Δ > 0, ClassVarianceWins ![kastergaleApproxClass] a Δ m := by
  classical
  obtain ⟨d₀, hd₀⟩ := exists_pow_lt_of_lt_one
    (by positivity : (0 : ℝ) < 1 / (2 * a)) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  let d' : ℕ := max d₀ 1
  have hd'_pos : 1 ≤ d' := le_max_right d₀ 1
  have hd'_bound : (2 : ℝ)⁻¹ ^ d' ≤ 1 / (2 * a) :=
    (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left d₀ 1)).trans hd₀.le
  let m : ℕ := d' + 1
  refine ⟨m, 1, one_pos, ?_⟩
  rw [classVarianceWins_iff]
  let z₀ : List Bool := List.replicate d' false
  let z₁ : List Bool := List.replicate d' true
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have hmem : false ∈ z₀ := List.mem_replicate.mpr ⟨by omega, rfl⟩
    rw [h] at hmem
    exact Bool.false_ne_true (List.mem_replicate.mp hmem).2
  let t₁ : List Bool := [true] ++ z₁
  let t₀ : List Bool := [false] ++ z₀
  have ht₁_len : t₁.length = m := by simp [t₁, z₁, m]
  have ht₀_len : t₀.length = m := by simp [t₀, z₀, m]
  let initU : List (List Bool) := (wordsOfLength d').erase z₁
  have hinitU_nodup : initU.Nodup := (nodup_wordsOfLength d').erase z₁
  let initList : List (List Bool) := initU.map ([true] ++ ·)
  have hinit_ne : initList ≠ [] := by
    refine List.ne_nil_of_mem (List.mem_map.mpr ⟨z₀, List.mem_erase_of_ne hz_ne |>.mpr
      (mem_wordsOfLength.mpr (by simp [z₀])), rfl⟩)
  obtain ⟨σ₀, rest, hinit_eq⟩ : ∃ σ₀ rest, initList = σ₀ :: rest := by
    cases h : initList with
    | nil => exact absurd h hinit_ne
    | cons σ₀ rest => exact ⟨σ₀, rest, rfl⟩
  have hinit_nodup : (σ₀ :: rest).Nodup := by
    rw [← hinit_eq]
    exact hinitU_nodup.map (fun _ _ h ↦ List.append_cancel_left h)
  let falseList : List (List Bool) := (wordsOfLength d').map ([false] ++ ·)
  let branch1Inv (h : GameHistory 1) : Prop :=
    ∃ hne : h ≠ [],
      (h.map fun p ↦ p.2 0) ∈ kastergaleApproxClass ∧
      (∃ M ∈ h.map fun p ↦ p.2 0, M [false] < M [true]) ∧
      (∀ τ ∈ playedStrings h, 1 ≤ (h.getLast hne).2 0 τ)
  let branch2Inv (h : GameHistory 1) : Prop :=
    ∃ hne : h ≠ [],
      (h.map fun p ↦ p.2 0) ∈ kastergaleApproxClass ∧
      (∃ M ∈ h.map fun p ↦ p.2 0, M [true] < M [false]) ∧
      (∀ τ ∈ playedStrings h, 1 ≤ (h.getLast hne).2 0 τ)
  have hbranch1 : ∀ h_cur : GameHistory 1,
      branch1Inv h_cur →
      (∀ τ ∈ playedStrings h_cur, τ.length = m) →
      t₁ ∉ playedStrings h_cur →
      CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
        (fun h σ M ↦
          (∀ j : Fin 1, histCoord h M j ∈ (![kastergaleApproxClass] : Fin 1 → _) j) ∧
          ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
        (fun h ↦ ∃ hne : h ≠ [],
          1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
            (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
          1 ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
        (fun A ↦ wordListMeasure m A < 1) h_cur := by
    intro h_cur hb1 hlen ht₁_not
    let todo₁ : List (List Bool) :=
      falseList.filter (fun σ ↦ !decide (σ ∈ playedStrings h_cur))
    have htodo₁_nodup : todo₁.Nodup :=
      ((nodup_wordsOfLength d').map (fun _ _ h ↦ List.append_cancel_left h)).filter _
    refine canWinFrom_kastergale_playList falseList ht₁_len (P := branch1Inv)
      (fun h σ M ⟨hne, hmem, ⟨M₀, hM₀, hlt₀⟩, _⟩ _ _ ⟨h𝓜, hcatch⟩ ↦ by
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_,
          ⟨M₀, by simp [hM₀], hlt₀⟩, fun τ hτ ↦ ?_⟩
        · simpa [histCoord_def] using h𝓜
        · have hτ' : τ ∈ σ :: playedStrings h := by
            simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
              List.mem_append, List.mem_singleton] at hτ
            exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
          have hsm_M : IsSupermartingale (M 0) :=
            (mem_kastergaleApproxClass_iff.mp h𝓜).2.1 (M 0) (by simp [histCoord_def])
          have h1 := hcatch τ hτ'
          rw [vecL1Norm_finOne_eq (v := fun j ↦ M j τ) (hsm_M.nonneg τ)] at h1
          simpa only [List.getLast_append_singleton] using h1)
      (fun h ⟨hne, hmem, hlt, hge⟩ hcov hcost ↦ by
        let M := (h.getLast hne).2
        have hM_mem : M 0 ∈ h.map fun p ↦ p.2 0 :=
          List.mem_map.mpr ⟨h.getLast hne, List.getLast_mem hne, rfl⟩
        have hsm_M : IsSupermartingale (M 0) :=
          (mem_kastergaleApproxClass_iff.mp hmem).2.1 (M 0) hM_mem
        have h0_ge : 1 ≤ M 0 [false] :=
          supermartingale_child_ge_one hsm_M fun v hv ↦ hge ([false] ++ v)
            (hcov ([false] ++ v) (List.mem_map.mpr ⟨v, mem_wordsOfLength.mpr
              (mem_stringsOfLength.mp hv), rfl⟩))
        have hlock : M 0 [false] ≤ M 0 [true] :=
          kastergaleApproxClass_lock_false hmem (σ := []) hlt (M 0) hM_mem
        have hstep := hsm_M.step_le []
        simp only [List.nil_append] at hstep
        have hnil_ge : 1 ≤ M 0 [] := by linarith
        refine ⟨hne, Or.inl ?_⟩
        rw [vecL1Norm_finOne_eq (hsm_M.nonneg [])]
        have hnn : 0 ≤ (1 / a) * (1 - wordListMeasure m (playedStrings h)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith)
      todo₁ h_cur htodo₁_nodup
      (fun σ hσ ↦ by
        simp only [todo₁, falseList, List.mem_filter, List.mem_map, mem_wordsOfLength,
          Bool.not_eq_true', decide_eq_false_iff_not] at hσ
        obtain ⟨⟨v, hv, rfl⟩, hnot⟩ := hσ
        exact ⟨by simp [hv, m], hnot⟩)
      (fun h ↦ by
        simp only [todo₁, falseList, List.mem_filter, List.mem_map, Bool.not_eq_true',
          decide_eq_false_iff_not] at h
        obtain ⟨⟨v, _, hv⟩, _⟩ := h
        simp [t₁] at hv)
      ht₁_not hlen
      (fun σ hσ ↦ by
        by_cases hm : σ ∈ playedStrings h_cur
        · exact Or.inr hm
        · exact Or.inl (List.mem_filter.mpr ⟨hσ, by simp [hm]⟩))
      hb1
  have hbranch2 : ∀ h_cur : GameHistory 1, ∀ todo₂ : List (List Bool),
      branch2Inv h_cur → todo₂.Nodup →
      (∀ σ ∈ todo₂,
        ∃ u : List Bool, u.length = d' ∧ σ = [true] ++ u ∧ σ ∉ playedStrings h_cur) →
      (∀ τ ∈ playedStrings h_cur, ∃ u : List Bool, u.length = d' ∧ τ = [true] ++ u) →
      (∀ u : List Bool,
        u.length = d' → [true] ++ u ∈ todo₂ ∨ [true] ++ u ∈ playedStrings h_cur) →
      CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
        (fun h σ M ↦
          (∀ j : Fin 1, histCoord h M j ∈ (![kastergaleApproxClass] : Fin 1 → _) j) ∧
          ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
        (fun h ↦ ∃ hne : h ≠ [],
          1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
            (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
          1 ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
        (fun A ↦ wordListMeasure m A < 1) h_cur := by
    intro h_cur todo₂ hb2 hnodup₂ htodo₂ hcur_head hcov₂
    let trueList : List (List Bool) := (wordsOfLength d').map ([true] ++ ·)
    refine canWinFrom_kastergale_playList trueList ht₀_len (P := branch2Inv)
      (fun h σ M ⟨hne, hmem, ⟨M₀, hM₀, hlt₀⟩, _⟩ _ _ ⟨h𝓜, hcatch⟩ ↦ by
        refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_,
          ⟨M₀, by simp [hM₀], hlt₀⟩, fun τ hτ ↦ ?_⟩
        · simpa [histCoord_def] using h𝓜
        · have hτ' : τ ∈ σ :: playedStrings h := by
            simp only [playedStrings_append, playedStrings_cons, playedStrings_nil,
              List.mem_append, List.mem_singleton] at hτ
            exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
          have hsm_M : IsSupermartingale (M 0) :=
            (mem_kastergaleApproxClass_iff.mp h𝓜).2.1 (M 0) (by simp [histCoord_def])
          have h1 := hcatch τ hτ'
          rw [vecL1Norm_finOne_eq (v := fun j ↦ M j τ) (hsm_M.nonneg τ)] at h1
          simpa only [List.getLast_append_singleton] using h1)
      (fun h ⟨hne, hmem, hlt, hge⟩ hcov hcost ↦ by
        let M := (h.getLast hne).2
        have hM_mem : M 0 ∈ h.map fun p ↦ p.2 0 :=
          List.mem_map.mpr ⟨h.getLast hne, List.getLast_mem hne, rfl⟩
        have hsm_M : IsSupermartingale (M 0) :=
          (mem_kastergaleApproxClass_iff.mp hmem).2.1 (M 0) hM_mem
        have h1_ge : 1 ≤ M 0 [true] :=
          supermartingale_child_ge_one hsm_M fun u hu ↦ hge ([true] ++ u)
            (hcov ([true] ++ u) (List.mem_map.mpr ⟨u, mem_wordsOfLength.mpr
              (mem_stringsOfLength.mp hu), rfl⟩))
        have hlock : M 0 [true] ≤ M 0 [false] :=
          (mem_kastergaleApproxClass_iff.mp hmem).2.2.2 [] hlt (M 0) hM_mem
        have hstep := hsm_M.step_le []
        simp only [List.nil_append] at hstep
        have hnil_ge : 1 ≤ M 0 [] := by linarith
        refine ⟨hne, Or.inl ?_⟩
        rw [vecL1Norm_finOne_eq (hsm_M.nonneg [])]
        have hnn : 0 ≤ (1 / a) * (1 - wordListMeasure m (playedStrings h)) :=
          mul_nonneg (by positivity) (by linarith)
        linarith)
      todo₂ h_cur hnodup₂
      (fun σ hσ ↦ by
        obtain ⟨u, hu, rfl, hnot⟩ := htodo₂ σ hσ
        exact ⟨by simp [hu, m], hnot⟩)
      (fun h ↦ by
        obtain ⟨u, _, hu, _⟩ := htodo₂ t₀ h
        simp [t₀] at hu)
      (fun h ↦ by
        obtain ⟨u, _, hu⟩ := hcur_head t₀ h
        simp [t₀] at hu)
      (fun τ hτ ↦ by
        obtain ⟨u, hu, rfl⟩ := hcur_head τ hτ
        simp [hu, m])
      (fun σ hσ ↦ by
        rw [List.mem_map] at hσ
        obtain ⟨u, hu, rfl⟩ := hσ
        exact hcov₂ u (mem_wordsOfLength.mp hu))
      hb2
  suffices ∀ rest' : List (List Bool), ∀ (σ₀' : List Bool) (h_cur : GameHistory 1),
      (σ₀' :: rest').Nodup →
      (∀ σ ∈ σ₀' :: rest', ∃ u ∈ initU, σ = [true] ++ u ∧ σ ∉ playedStrings h_cur) →
      (∀ τ ∈ playedStrings h_cur, ∃ u ∈ initU, τ = [true] ++ u) →
      (∀ u ∈ initU, [true] ++ u ∈ σ₀' :: rest' ∨ [true] ++ u ∈ playedStrings h_cur) →
      (h_cur ≠ [] → (h_cur.map fun p ↦ p.2 0) ∈ kastergaleApproxClass) →
      (∀ hne : h_cur ≠ [], ∀ τ ∈ playedStrings h_cur, 1 ≤ (h_cur.getLast hne).2 0 τ) →
      CanWinFrom (fun A σ ↦ σ.length = m ∧ σ ∉ A)
        (fun h σ M ↦
          (∀ j : Fin 1, histCoord h M j ∈ (![kastergaleApproxClass] : Fin 1 → _) j) ∧
          ∀ τ ∈ σ :: playedStrings h, 1 ≤ vecL1Norm (fun j ↦ M j τ))
        (fun h ↦ ∃ hne : h ≠ [],
          1 - vecL1Norm (fun j ↦ (h.getLast hne).2 j []) ≤
            (1 / a) * (1 - wordListMeasure m (playedStrings h)) ∨
          1 ≤ condVarVec (h.getLast hne).2 (playedStrings h).toFinset)
        (fun A ↦ wordListMeasure m A < 1) h_cur from
    this rest σ₀ [] hinit_nodup
      (fun σ hσ ↦ by
        have hmem : σ ∈ initList := hinit_eq ▸ hσ
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
        exact ⟨u, hu, rfl, by simp⟩)
      (fun _ h ↦ False.elim (by simp at h))
      (fun u hu ↦ Or.inl (hinit_eq ▸ List.mem_map.mpr ⟨u, hu, rfl⟩))
      (fun h ↦ False.elim (h rfl)) (fun h ↦ False.elim (h rfl))
  intro rest'
  induction rest' with
  | nil =>
    intro σ₀' h_cur hnodup htodo hcur_head hcov hmem _
    obtain ⟨u₀, hu₀, rfl, hnot⟩ := htodo σ₀' List.mem_cons_self
    have hu₀_len : u₀.length = d' := mem_wordsOfLength.mp (List.mem_of_mem_erase hu₀)
    have hσ₀_len : ([true] ++ u₀).length = m := by simp [hu₀_len, m]
    have ht₀_cons : t₀ ∉ ([true] ++ u₀) :: playedStrings h_cur := by
      rw [List.mem_cons]; push Not
      refine ⟨by simp [t₀], fun h ↦ by obtain ⟨u, _, hu⟩ := hcur_head t₀ h; simp [t₀] at hu⟩
    have hlen_cons : ∀ τ ∈ ([true] ++ u₀) :: playedStrings h_cur, τ.length = m := fun τ hτ ↦ by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hσ₀_len
      · obtain ⟨u, hu, rfl⟩ := hcur_head τ hτ
        simp [mem_wordsOfLength.mp (List.mem_of_mem_erase hu), m]
    refine CanWinFrom.step ([true] ++ u₀) ⟨hσ₀_len, hnot⟩
      (wordListMeasure_lt_one_of_not_mem hlen_cons ht₀_len ht₀_cons) fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    have h𝓜₀ : histCoord h_cur M 0 ∈ kastergaleApproxClass := by simpa using h𝓜 0
    have hsm_M : IsSupermartingale (M 0) :=
      (mem_kastergaleApproxClass_iff.mp h𝓜₀).2.1 (M 0) (by simp [histCoord_def])
    let h_fin := h_cur ++ [([true] ++ u₀, M)]
    have hne_fin : h_fin ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hps_fin : playedStrings h_fin = playedStrings h_cur ++ [[true] ++ u₀] := by simp [h_fin]
    have hmem_fin : (h_fin.map fun p ↦ p.2 0) ∈ kastergaleApproxClass := by
      simpa [h_fin, histCoord_def] using h𝓜₀
    have hge_fin : ∀ τ ∈ playedStrings h_fin, 1 ≤ (h_fin.getLast hne_fin).2 0 τ := fun τ hτ ↦ by
      have hτ' : τ ∈ ([true] ++ u₀) :: playedStrings h_cur := by
        rw [hps_fin, List.mem_append, List.mem_singleton] at hτ
        exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
      have h1 := hcatch τ hτ'
      rw [vecL1Norm_finOne_eq (v := fun j ↦ M j τ) (hsm_M.nonneg τ)] at h1
      simpa [h_fin, List.getLast_append_singleton] using h1
    have hfin_head : ∀ τ ∈ playedStrings h_fin, ∃ u ∈ initU, τ = [true] ++ u := fun τ hτ ↦ by
      rw [hps_fin, List.mem_append, List.mem_singleton] at hτ
      exact hτ.elim (hcur_head τ) (fun e ↦ ⟨u₀, hu₀, e⟩)
    rcases lt_trichotomy (M 0 [false]) (M 0 [true]) with hlt | heq | hgt
    · refine hbranch1 h_fin ⟨hne_fin, hmem_fin, ⟨M 0, by simp [h_fin], hlt⟩, hge_fin⟩
        (fun τ hτ ↦ ?_) ?_
      · obtain ⟨u, hu, rfl⟩ := hfin_head τ hτ
        simp [mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2, m]
      · intro hm; obtain ⟨u, hu, heq⟩ := hfin_head t₁ hm
        have huz : z₁ = u := List.append_cancel_left heq
        exact ((nodup_wordsOfLength d').mem_erase_iff.mp hu).1 huz.symm
    · have hmeas_le : wordListMeasure m (playedStrings h_fin) ≤ 1 / 2 :=
        wordListMeasure_le_half_of_head_true fun τ hτ ↦ by
          obtain ⟨u, hu, rfl⟩ := hfin_head τ hτ
          exact ⟨u, mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2, rfl⟩
      have hcost_fin : wordListMeasure m (playedStrings h_fin) < 1 := by linarith
      refine CanWinFrom.win ⟨hne_fin, Or.inl ?_⟩ hcost_fin
      have h1_ge : 1 - (2 : ℝ)⁻¹ ^ d' ≤ M 0 [true] :=
        supermartingale_child_ge_one_sub hsm_M fun u hu ↦ by
          obtain ⟨hne_u, hu_s⟩ := Finset.mem_erase.mp hu
          have hu_init : u ∈ initU := List.mem_erase_of_ne hne_u |>.mpr
            (mem_wordsOfLength.mpr (mem_stringsOfLength.mp hu_s))
          have hmem_u : [true] ++ u ∈ playedStrings h_fin := by
            rcases hcov u hu_init with hm | hm
            · rw [List.mem_singleton] at hm
              rw [hps_fin, List.mem_append, List.mem_singleton]
              exact Or.inr hm
            · rw [hps_fin, List.mem_append]; exact Or.inl hm
          simpa [h_fin] using hge_fin ([true] ++ u) hmem_u
      have hstep := hsm_M.step_le []
      simp only [List.nil_append] at hstep
      have hnil_ge : 1 - (2 : ℝ)⁻¹ ^ d' ≤ M 0 [] := by linarith
      have hnorm_eq : vecL1Norm (fun j ↦ (h_fin.getLast hne_fin).2 j []) = M 0 [] := by
        have hv : vecL1Norm (fun j ↦ M j []) = M 0 [] :=
          vecL1Norm_finOne_eq (v := fun j ↦ M j []) (hsm_M.nonneg [])
        simpa [h_fin] using hv
      have hgap : (2 : ℝ)⁻¹ ^ d' ≤ (1 / a) * (1 - wordListMeasure m (playedStrings h_fin)) := by
        calc (2 : ℝ)⁻¹ ^ d' ≤ 1 / (2 * a) := hd'_bound
          _ = (1 / a) * (1 / 2) := by ring
          _ ≤ (1 / a) * (1 - wordListMeasure m (playedStrings h_fin)) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    · refine hbranch2 h_fin [t₁] ⟨hne_fin, hmem_fin, ⟨M 0, by simp [h_fin], hgt⟩, hge_fin⟩
        (List.nodup_singleton t₁)
        (fun σ hσ ↦ by
          rw [List.mem_singleton.mp hσ]
          refine ⟨z₁, by simp [z₁], rfl, fun hm ↦ ?_⟩
          obtain ⟨u, hu, heq⟩ := hfin_head t₁ hm
          exact ((nodup_wordsOfLength d').mem_erase_iff.mp hu).1
            (List.append_cancel_left heq).symm)
        (fun τ hτ ↦ by
          obtain ⟨u, hu, rfl⟩ := hfin_head τ hτ
          exact ⟨u, mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2, rfl⟩)
        (fun u hu ↦ by
          by_cases huz : u = z₁
          · left; simp [huz, t₁]
          · right
            have hu_init : u ∈ initU :=
              List.mem_erase_of_ne huz |>.mpr (mem_wordsOfLength.mpr hu)
            rcases hcov u hu_init with hm | hm
            · rw [List.mem_singleton.mp hm]
              simp [hps_fin]
            · simp only [hps_fin, List.mem_append, List.mem_singleton]
              exact Or.inl hm)
  | cons σ₁ rest' ih =>
    intro σ₀' h_cur hnodup htodo hcur_head hcov hmem _
    obtain ⟨u₀, hu₀, rfl, hnot⟩ := htodo σ₀' List.mem_cons_self
    have hu₀_len : u₀.length = d' :=
      mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu₀).2
    have hσ₀_len : ([true] ++ u₀).length = m := by simp [hu₀_len, m]
    have ht₀_cons : t₀ ∉ ([true] ++ u₀) :: playedStrings h_cur := by
      rw [List.mem_cons]; push Not
      refine ⟨by simp [t₀], fun h ↦ by obtain ⟨u, _, hu⟩ := hcur_head t₀ h; simp [t₀] at hu⟩
    have hlen_cons : ∀ τ ∈ ([true] ++ u₀) :: playedStrings h_cur, τ.length = m := fun τ hτ ↦ by
      rcases List.mem_cons.mp hτ with rfl | hτ
      · exact hσ₀_len
      · obtain ⟨u, hu, rfl⟩ := hcur_head τ hτ
        simp [mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2, m]
    refine CanWinFrom.step ([true] ++ u₀) ⟨hσ₀_len, hnot⟩
      (wordListMeasure_lt_one_of_not_mem hlen_cons ht₀_len ht₀_cons) fun M ⟨h𝓜, hcatch⟩ ↦ ?_
    have h𝓜₀ : histCoord h_cur M 0 ∈ kastergaleApproxClass := by simpa using h𝓜 0
    have hsm_M : IsSupermartingale (M 0) :=
      (mem_kastergaleApproxClass_iff.mp h𝓜₀).2.1 (M 0) (by simp [histCoord_def])
    let h_next := h_cur ++ [([true] ++ u₀, M)]
    have hne_next : h_next ≠ [] := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hps_next : playedStrings h_next = playedStrings h_cur ++ [[true] ++ u₀] := by simp [h_next]
    have hmem_next : (h_next.map fun p ↦ p.2 0) ∈ kastergaleApproxClass := by
      simpa [h_next, histCoord_def] using h𝓜₀
    have hge_next : ∀ τ ∈ playedStrings h_next, 1 ≤ (h_next.getLast hne_next).2 0 τ :=
      fun τ hτ ↦ by
        have hτ' : τ ∈ ([true] ++ u₀) :: playedStrings h_cur := by
          rw [hps_next, List.mem_append, List.mem_singleton] at hτ
          exact hτ.elim (List.mem_cons_of_mem _) (fun e ↦ e ▸ List.mem_cons_self)
        have h1 := hcatch τ hτ'
        rw [vecL1Norm_finOne_eq (v := fun j ↦ M j τ) (hsm_M.nonneg τ)] at h1
        simpa [h_next, List.getLast_append_singleton] using h1
    have hnext_head : ∀ τ ∈ playedStrings h_next, ∃ u ∈ initU, τ = [true] ++ u := fun τ hτ ↦ by
      rw [hps_next, List.mem_append, List.mem_singleton] at hτ
      exact hτ.elim (hcur_head τ) (fun e ↦ ⟨u₀, hu₀, e⟩)
    by_cases hlt1 : M 0 [false] < M 0 [true]
    · refine hbranch1 h_next ⟨hne_next, hmem_next, ⟨M 0, by simp [h_next], hlt1⟩, hge_next⟩
        (fun τ hτ ↦ ?_) ?_
      · obtain ⟨u, hu, rfl⟩ := hnext_head τ hτ
        simp [mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2, m]
      · intro hm; obtain ⟨u, hu, heq⟩ := hnext_head t₁ hm
        exact ((nodup_wordsOfLength d').mem_erase_iff.mp hu).1 (List.append_cancel_left heq).symm
    · by_cases hlt2 : M 0 [true] < M 0 [false]
      · let todo₂ : List (List Bool) := (σ₁ :: rest') ++ [t₁]
        have ht₁_not_tail : t₁ ∉ σ₁ :: rest' := fun hm ↦ by
          obtain ⟨u, hu, heq, _⟩ := htodo t₁ (List.mem_cons_of_mem _ hm)
          exact ((nodup_wordsOfLength d').mem_erase_iff.mp hu).1
            (List.append_cancel_left heq).symm
        have hnodup₂ : todo₂.Nodup :=
          (List.nodup_cons.mp hnodup).2.append (List.nodup_singleton t₁)
            (fun x hx hy ↦ by rw [List.mem_singleton.mp hy] at hx; exact ht₁_not_tail hx)
        refine hbranch2 h_next todo₂
          ⟨hne_next, hmem_next, ⟨M 0, by simp [h_next], hlt2⟩, hge_next⟩ hnodup₂
          (fun σ hσ ↦ ?_)
          (fun τ hτ ↦ by
            obtain ⟨u, hu, rfl⟩ := hnext_head τ hτ
            exact ⟨u, mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2,
              rfl⟩)
          (fun u hu ↦ by
            by_cases huz : u = z₁
            · left; simp [todo₂, huz, t₁]
            · have hu_init : u ∈ initU :=
                List.mem_erase_of_ne huz |>.mpr (mem_wordsOfLength.mpr hu)
              rcases hcov u hu_init with hm | hm
              · rcases List.mem_cons.mp hm with heq | hrest
                · right; simp [hps_next, heq]
                · left; exact List.mem_append_left _ hrest
              · right
                simp only [hps_next, List.mem_append, List.mem_singleton]
                exact Or.inl hm)
        · rw [List.mem_append, List.mem_singleton] at hσ
          rcases hσ with hmem_r | rfl
          · obtain ⟨u, hu, heq, hnot_c⟩ := htodo σ (List.mem_cons_of_mem _ hmem_r)
            refine ⟨u, mem_wordsOfLength.mp ((nodup_wordsOfLength d').mem_erase_iff.mp hu).2,
              heq, fun hm ↦ ?_⟩
            rw [hps_next, List.mem_append, List.mem_singleton] at hm
            exact hm.elim hnot_c fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hmem_r)
          · refine ⟨z₁, by simp [z₁], rfl, fun hm ↦ ?_⟩
            obtain ⟨u, hu, heq⟩ := hnext_head t₁ hm
            exact ((nodup_wordsOfLength d').mem_erase_iff.mp hu).1
              (List.append_cancel_left heq).symm
      · refine ih σ₁ h_next (List.nodup_cons.mp hnodup).2 (fun σ hσ ↦ ?_) hnext_head
          (fun u hu ↦ ?_) (fun _ ↦ hmem_next) (fun _ ↦ hge_next)
        · obtain ⟨u, hu, heq, hnot_c⟩ := htodo σ (List.mem_cons_of_mem _ hσ)
          refine ⟨u, hu, heq, fun hm ↦ ?_⟩
          rw [hps_next, List.mem_append, List.mem_singleton] at hm
          exact hm.elim hnot_c fun hEq ↦ (List.nodup_cons.mp hnodup).1 (hEq ▸ hσ)
        · rcases hcov u hu with hm | hm
          · rcases List.mem_cons.mp hm with heq | hrest
            · right; simp [hps_next, heq]
            · left; exact hrest
          · right
            simp only [hps_next, List.mem_append, List.mem_singleton]
            exact Or.inl hm

/-! ### 3. Game Reduction Chain for `kastergaleApproxClass` -/

private lemma kastergale_approxClass_closures (k : ℕ) :
    (∀ _ : Fin k, IsSupermartingaleClass kastergaleApproxClass) ∧
    (∀ _ : Fin k, IsNondecreasingClass kastergaleApproxClass) ∧
    (∀ _ : Fin k, IsHomogeneousClass kastergaleApproxClass) ∧
    (∀ _ : Fin k, IsScaleClosedClass kastergaleApproxClass) ∧
    (∀ _ : Fin k, IsSubsequenceClosedClass kastergaleApproxClass) :=
  ⟨fun _ ↦ isSupermartingaleClass_kastergaleApproxClass,
    fun _ ↦ isNondecreasingClass_kastergaleApproxClass,
    fun _ ↦ isHomogeneousClass_kastergaleApproxClass,
    fun _ ↦ isScaleClosedClass_kastergaleApproxClass,
    fun _ ↦ isSubsequenceClosedClass_kastergaleApproxClass⟩

/-- **Lemma 3.15 (`singlem966`)**: for every `k : ℕ` and `a > 0`, Alice wins
`ClassVarianceWins (fun _ : Fin k ↦ kastergaleApproxClass) a Δ m` for some `m : ℕ` and
`Δ > 0`. -/
theorem kastergale_varianceWins {k : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ, ∃ Δ > 0,
      ClassVarianceWins (fun _ : Fin k ↦ kastergaleApproxClass) a Δ m := by
  obtain ⟨hsm, hnd, hhom, hsc, hsub⟩ := kastergale_approxClass_closures k
  exact classVarianceWins_of_fin_one hsm hnd hhom hsc hsub
    (fun _ _ hb ↦ kastergale_varianceWins_one hb) a ha

/-- **Lemma 3.11 (`singlem943`)**: for every `k : ℕ` and `a > 0`, Alice wins the restricted
dynamic game `ClassRestrictedDynamicWins (fun _ : Fin k ↦ kastergaleApproxClass) a δ n` for some
`n : ℕ` and `δ > 0`. -/
theorem kastergale_restrictedDynamicWins {k : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ∃ δ > 0,
      ClassRestrictedDynamicWins (fun _ : Fin k ↦ kastergaleApproxClass) a δ n := by
  obtain ⟨hsm, hnd, hhom, _, hsub⟩ := kastergale_approxClass_closures k
  obtain ⟨m, Δ, hΔ, hwin⟩ := kastergale_varianceWins (k := k) ha
  exact classRestrictedDynamicWins_of_classVarianceWins hsm hnd hhom hsub ha hΔ hwin

/-- **Lemma 3.8 (`singques960`)**: for every `k : ℕ` and `a > 0`, Alice wins
`ClassDynamicWinsStrict (fun _ : Fin k ↦ kastergaleApproxClass) a n` for some `n : ℕ`. -/
theorem kastergale_dynamicWinsStrict {k : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ n : ℕ, ClassDynamicWinsStrict (fun _ : Fin k ↦ kastergaleApproxClass) a n := by
  obtain ⟨hsm, hnd, _, hsc, hsub⟩ := kastergale_approxClass_closures k
  obtain ⟨nTilde, δ, hδ, hwin⟩ :=
    kastergale_restrictedDynamicWins (k := k) (show 0 < 2 * a by positivity)
  obtain ⟨n, hstrict⟩ :=
    classDynamicWinsStrict_of_restricted hsm hnd hsc hsub (by positivity) hδ hwin
  exact ⟨n, by simpa [show (2 * a) / 2 = a by ring] using hstrict⟩

/-- **Lemma 3.5 (`singlem942`)**: for every `k : ℕ` and `a > 0`, there exists `ε > 0` such that
for all `0 < δ ≤ ε`, there exists `n : ℕ` for which Alice wins
`ClassCatchWins (fun _ : Fin k ↦ kastergaleApproxClass) (1 - δ) 1 n (1 - a * δ)`. -/
theorem kastergale_catchWins_delta {k : ℕ} {a : ℝ} (ha : 0 < a) :
    ∃ ε > 0, ∀ δ > 0, δ ≤ ε → ∃ n : ℕ,
      ClassCatchWins (fun _ : Fin k ↦ kastergaleApproxClass) (1 - δ) 1 n (1 - a * δ) := by
  obtain ⟨hsm, hnd, hhom, _, hsub⟩ := kastergale_approxClass_closures k
  obtain ⟨nHat, hstrict⟩ := kastergale_dynamicWinsStrict (k := k) (a := 2 * a) (by positivity)
  have hdyn := classDynamicWins_of_strict hstrict
  refine ⟨(2 : ℝ)⁻¹ ^ nHat / (2 * a), by positivity, fun δ hδ₀ hδ₁ ↦ ?_⟩
  obtain ⟨n, hwin⟩ := classCatchWins_of_classDynamicWins hsm hnd hhom hsub
    (by positivity : 0 < 2 * a) hdyn (by positivity : 0 < δ / 2)
    (by linarith [show (2 : ℝ)⁻¹ ^ nHat / (2 * a) / 2 =
      (2 : ℝ)⁻¹ ^ nHat / (2 * (2 * a)) by rw [div_div, mul_comm (2 * a) 2]])
  refine ⟨n, ?_⟩
  simpa [show 1 - 2 * (δ / 2) = 1 - δ by ring,
    show 1 - (2 * a) * (δ / 2) = 1 - a * δ by ring] using hwin

/-- **Lemma 3.2 (`singlem941`)**: for every `k : ℕ`, `c < 1`, and `ε > 0`, there exists `n : ℕ`
such that Alice wins `ClassCatchWins (fun _ : Fin k ↦ kastergaleApproxClass) c 1 n ε`. -/
theorem kastergale_catchWins {k : ℕ} {c ε : ℝ} (hc : c < 1) (hε : 0 < ε) :
    ∃ n : ℕ, ClassCatchWins (fun _ : Fin k ↦ kastergaleApproxClass) c 1 n ε := by
  obtain ⟨hsm, hnd, hhom, hsc, hsub⟩ := kastergale_approxClass_closures k
  exact classCatchWins_of_fin_one hsm hnd hhom hsc hsub
    (fun _ _ hb ↦ kastergale_varianceWins_one hb) c ε hc hε

/-! ### 4. Main Irreducibility Theorem for Kastergales (`singth1`) -/

/-- **Theorem 1.3 (`singth1`)**: there exists a non-Martin-Löf-random sequence `X : ℕ → Bool` on
which no kastergale succeeds. -/
theorem exists_nonRandom_not_succeedsOn_kastergale :
    ∃ X : ℕ → Bool, ¬ IsMartinLofRandom X ∧
      ∀ M : List Bool → ℝ, IsKastergale M → ¬ SucceedsOn M X := by
  obtain ⟨_, R₀, hR₀, hR₀_spec⟩ :=
    isUniformPi01ApproxClass_iff.mp isUniformPi01ApproxClass_kastergaleApproxClass
  let g : ℕ → ℕ → List Bool → ℚ := fun m s σ ↦ kasterStageRat m.unpair.1 m.unpair.2 s σ
  have hg : Computable (fun p : (ℕ × ℕ) × List Bool ↦ g p.1.1 p.1.2 p.2) := by
    have hcomp := computable_kasterStageRat.comp
      ((Primrec.unpair.to_comp.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.snd.comp Computable.fst).pair Computable.snd))
    exact hcomp.of_eq fun _ ↦ rfl
  let R : ℕ × ℕ × ℕ × RatBox (ℕ × List Bool) → Prop := fun z ↦ R₀ (z.2.2.1, z.2.2.2)
  have hR : REPred R := Partrec.comp hR₀ (Computable.snd.comp Computable.snd)
  obtain ⟨X, hX_not_mlr, hX_not_succ⟩ := exists_nonRandom_not_succeedsOn_of_stageRat
    (lvlOf := fun _ ↦ 0) (Computable.const 0) hg
    (fun m σ ↦ monotone_kasterStageRat m.unpair.1 m.unpair.2 σ)
    (fun m s ↦ kasterStageRat_nil_le_one m.unpair.1 m.unpair.2 s)
    (𝓜 := fun _ _ ↦ kastergaleApproxClass)
    (fun _ _ ↦ isSupermartingaleClass_kastergaleApproxClass)
    (fun _ _ ↦ isNondecreasingClass_kastergaleApproxClass)
    (fun _ _ ↦ isHomogeneousClass_kastergaleApproxClass)
    (fun _ _ ↦ isScaleClosedClass_kastergaleApproxClass)
    (fun _ _ ↦ isSubsequenceClosedClass_kastergaleApproxClass)
    (fun _ j s ↦ list_ofFn_kasterStageRat_mem_kastergaleApproxClass j.1.unpair.1 j.1.unpair.2 s)
    hR (fun _ _ t L hlen ↦ hR₀_spec t L hlen)
    (fun r c ε hc hε ↦ kastergale_catchWins (k := r + 1)
      (by exact_mod_cast hc) (by exact_mod_cast hε))
  refine ⟨X, hX_not_mlr, fun M hM hsucc ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max (M []) 0)
  let c_q : ℚ := ((n + 1 : ℕ) : ℚ)⁻¹
  have hc_q_pos : (0 : ℚ) < c_q := by dsimp only [c_q]; positivity
  have hc_pos : (0 : ℝ) < (c_q : ℝ) := Rat.cast_pos.mpr hc_q_pos
  let M' : List Bool → ℝ := fun σ ↦ (c_q : ℝ) * M σ
  have hM'_ce : IsCESupermartingale M' := (isKastergale_iff.mp hM).1.rat_mul_of_pos hc_q_pos
  have hM'_ps : IsPartiallyComputablySided M' := by
    obtain ⟨p, hp_part, hp_sided⟩ := isPartiallyComputablySided_iff.mp (isKastergale_iff.mp hM).2
    exact isPartiallyComputablySided_iff.mpr ⟨p, hp_part, hp_sided.const_mul hc_pos.le⟩
  have hM'_nil : M' [] ≤ 1 := by
    have hM_le : M [] ≤ ((n + 1 : ℕ) : ℝ) :=
      (le_max_left (M []) 0).trans (hn.le.trans (by push_cast; linarith))
    have hc_eq : (c_q : ℝ) = (((n + 1 : ℕ) : ℝ))⁻¹ := by dsimp only [c_q]; push_cast; rfl
    dsimp only [M']; rw [hc_eq]
    calc (((n + 1 : ℕ) : ℝ))⁻¹ * M []
        ≤ (((n + 1 : ℕ) : ℝ))⁻¹ * ((n + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  obtain ⟨e_d, e_p, heq⟩ :=
    exists_enumCEKastergale_eq_of_nil_le_one (isKastergale_iff.mpr ⟨hM'_ce, hM'_ps⟩) hM'_nil
  let m : ℕ := Nat.pair e_d e_p
  have htend : ∀ σ : List Bool,
      Filter.Tendsto (fun s ↦ (g m s σ : ℝ)) Filter.atTop (nhds (M' σ)) := fun σ ↦ by
    simpa only [g, m, Nat.unpair_pair, heq σ] using tendsto_kasterStageRat e_d e_p σ
  exact hX_not_succ m M' htend (hsucc.mono_const_mul hc_pos fun _ ↦ le_rfl)

end Papers.arxiv_2112_14416
