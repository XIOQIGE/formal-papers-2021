module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Cao, Felix Christian Clemen, Sean
   English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, Weian Yin, "Chasing the Threshold Bias of
   the 3-AP Game", arXiv:2109.03083, https://arxiv.org/abs/2109.03083. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.SzemerediBounds
public import PaperLib.Combinatorics.PositionalGame.BiasedMakerBreaker
public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions and Game Hypergraphs for the 3-AP Positional Game

Core definitions, hypergraph carriers, threshold biases, threat sets, and algebraic constants for
Albert Cao, Felix Christian Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, and
Weian Yin, *Chasing the Threshold Bias of the 3-AP Game* (`arXiv:2109.03083v2`).

## Main declarations

- **Board and `k`-AP hypergraphs**:
  `Papers.arxiv_2109_03083.board`, `Papers.arxiv_2109_03083.kAPHypergraph`,
  `Papers.arxiv_2109_03083.threeAPHypergraph`,
  `Papers.arxiv_2109_03083.kAPThresholdBias`, `Papers.arxiv_2109_03083.threeAPThresholdBias`,
  `Papers.arxiv_2109_03083.not_mem_makerFamily_kAPHypergraph_iff_isAPFreeOfLength`,
  `Papers.arxiv_2109_03083.not_mem_makerFamily_threeAPHypergraph_iff_threeAPFree`.
- **Threats in the `3`-AP game**:
  `Papers.arxiv_2109_03083.threeAPThreats`,
  `Papers.arxiv_2109_03083.biasedMakerWinsAfterBreaker_of_card_threeAPThreats_gt`.
- **Cyclic `3`-AP and Schur game variants**:
  `Papers.arxiv_2109_03083.cyclicThreeAPFinset`,
  `Papers.arxiv_2109_03083.cyclicThreeAPHypergraph`,
  `Papers.arxiv_2109_03083.cyclicThreeAPThresholdBias`,
  `Papers.arxiv_2109_03083.schurTriples`, `Papers.arxiv_2109_03083.schurHypergraph`,
  `Papers.arxiv_2109_03083.schurThresholdBias`.
- **Lower-bound optimization constants**:
  `Papers.arxiv_2109_03083.lowerBoundConst`, `Papers.arxiv_2109_03083.lowerBoundParam`,
  `Papers.arxiv_2109_03083.lowerBoundConst_eq_opt`,
  `Papers.arxiv_2109_03083.lowerBoundConst_le_of_gt_half`.

## Source correspondence

- `main.tex`, Section 1 (lines 76–102), Section 2 (lines 110–115),
  and Section 4 (lines 410–429). See `README.md#formalization-notes` for Section 4 remark notes.
-/

public section

namespace Papers.arxiv_2109_03083

open Combinatorics

/-! ### 1. Integer Interval Board `[n]` -/

/-- The board `[n] = {1, …, n}` on which the `k`-AP and Schur Maker–Breaker games are played. -/
def board (n : ℕ) : Finset ℕ := Finset.Icc 1 n

/-- Definitional unfolding of `board`. -/
theorem board_def (n : ℕ) : board n = Finset.Icc 1 n := by rfl

@[simp]
theorem mem_board_iff {n x : ℕ} : x ∈ board n ↔ 1 ≤ x ∧ x ≤ n := by
  rw [board_def, Finset.mem_Icc]

@[simp]
theorem card_board (n : ℕ) : (board n).card = n := by
  simp [board]

@[simp]
theorem board_zero : board 0 = ∅ := by
  simp [board]

/-- Monotonicity of `board` in `n`. -/
theorem board_mono {m n : ℕ} (h : m ≤ n) : board m ⊆ board n := by
  rw [board_def, board_def]
  exact Finset.Icc_subset_Icc_right h

/-! ### 2. `k`-AP and `3`-AP Hypergraphs and Threshold Biases -/

/-- The `k`-AP hypergraph on `[n]` with vertex set `[n]` and hyperedges given by all `k`-term
arithmetic progressions contained in `[n]`. -/
def kAPHypergraph (k n : ℕ) : Hypergraph ℕ where
  vertexSet := (board n : Set ℕ)
  edgeSet := {e : Set ℕ | ∃ S ∈ Finset.arithProgs n k, (S : Set ℕ) = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨S, hS, rfl⟩
    rw [board_def]
    exact Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hS)

/-- Definitional unfolding of `kAPHypergraph`. -/
theorem kAPHypergraph_def (k n : ℕ) :
    kAPHypergraph k n =
      ⟨(board n : Set ℕ), {e : Set ℕ | ∃ S ∈ Finset.arithProgs n k, (S : Set ℕ) = e},
        by
          rintro e ⟨S, hS, rfl⟩
          rw [board_def]
          exact Finset.coe_subset.mpr (Finset.subset_Icc_of_mem_arithProgs hS)⟩ := by rfl

@[simp]
theorem vertexSet_kAPHypergraph (k n : ℕ) :
    (kAPHypergraph k n).vertexSet = (board n : Set ℕ) := by rfl

@[simp]
theorem mem_edgeSet_kAPHypergraph_iff {k n : ℕ} {e : Set ℕ} :
    e ∈ (kAPHypergraph k n).edgeSet ↔ ∃ S ∈ Finset.arithProgs n k, (S : Set ℕ) = e := by rfl

/-- `kAPHypergraph k n` is `k`-uniform. -/
theorem isUniform_kAPHypergraph {k n : ℕ} : (kAPHypergraph k n).IsUniform k := by
  rw [Hypergraph.isUniform_def]
  rintro e ⟨S, hS, rfl⟩
  exact ⟨S.finite_toSet, by rw [Set.ncard_coe_finset, Finset.card_mem_arithProgs hS]⟩

/-- Membership in `(kAPHypergraph k n).makerFamily` via `Finset.arithProgs n k`. -/
theorem mem_makerFamily_kAPHypergraph_iff {k n : ℕ} {D : Finset ℕ} :
    D ∈ (kAPHypergraph k n).makerFamily ↔ ∃ S ∈ Finset.arithProgs n k, S ⊆ D := by
  simp only [Hypergraph.mem_makerFamily_iff, mem_edgeSet_kAPHypergraph_iff]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, _, hSub⟩
    exact ⟨S, hS, Finset.coe_subset.mp hSub⟩
  · rintro ⟨S, hS, hSub⟩
    exact ⟨(S : Set ℕ), ⟨S, hS, rfl⟩, S.finite_toSet, Finset.coe_subset.mpr hSub⟩

/-- Upward closure of the `k`-AP Maker winning family. -/
theorem isUpperSet_makerFamily_kAPHypergraph (k n : ℕ) :
    IsUpperSet (kAPHypergraph k n).makerFamily :=
  (kAPHypergraph k n).isUpperSet_makerFamily

/-- Equivalence between `Finset.arithProgs n k` (`1 ≤ k`) and integer progressions
`{a, a + d, …, a + (k - 1) d} ⊆ [n]` with `a ∈ ℤ` and `d > 0`. -/
theorem mem_arithProgs_iff_int_prog {n k : ℕ} (hk : 1 ≤ k) {S : Finset ℕ} :
    S ∈ Finset.arithProgs n k ↔
      S ⊆ board n ∧ ∃ a d : ℤ, 0 < d ∧
        S.image (Nat.cast : ℕ → ℤ) = (Finset.range k).image (fun j : ℕ ↦ a + (j : ℤ) * d) := by
  rw [Finset.mem_arithProgs]
  constructor
  · rintro ⟨_, a, d, ha, hd, hhi, rfl⟩
    refine ⟨by rw [board_def]; exact Finset.arithProg_subset_Icc ha hhi,
      (a : ℤ), (d : ℤ), by exact_mod_cast hd, ?_⟩
    rw [Finset.arithProg_def, Finset.image_image]
    ext z
    simp only [Finset.mem_image, Function.comp_apply, Nat.cast_add, Nat.cast_mul]
  · rintro ⟨hSub, a, d, hd, hImg⟩
    have h0mem : a ∈ S.image (Nat.cast : ℕ → ℤ) := by
      rw [hImg]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, by simp⟩
    obtain ⟨a₀, ha₀S, ha₀Eq⟩ := Finset.mem_image.mp h0mem
    have ha₀B := mem_board_iff.mp (hSub ha₀S)
    have hdNat : 1 ≤ d.toNat := by omega
    have hdEq : ((d.toNat : ℕ) : ℤ) = d := Int.toNat_of_nonneg (by omega)
    have hLastMem : a + ((k - 1 : ℕ) : ℤ) * d ∈ S.image (Nat.cast : ℕ → ℤ) := by
      rw [hImg]
      exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩
    obtain ⟨m, hmS, hmEq⟩ := Finset.mem_image.mp hLastMem
    have hmB := mem_board_iff.mp (hSub hmS)
    have hhi : a₀ + (k - 1) * d.toNat ≤ n := by
      have hCast : ((a₀ + (k - 1) * d.toNat : ℕ) : ℤ) = (m : ℤ) := by
        push_cast
        rw [ha₀Eq, hdEq, hmEq]
      exact ((Nat.cast_inj (R := ℤ)).mp hCast).trans_le hmB.2
    refine ⟨hk, a₀, d.toNat, ha₀B.1, hdNat, hhi, ?_⟩
    apply Finset.image_injective (Nat.cast_injective (R := ℤ))
    rw [hImg, Finset.arithProg_def, Finset.image_image]
    ext z
    simp only [Finset.mem_image, Function.comp_apply, Nat.cast_add, Nat.cast_mul, ha₀Eq, hdEq]

/-- For `2 ≤ k` and `D ⊆ [n]`, `D` avoids `(kAPHypergraph k n).makerFamily` iff `(D : Set ℕ)` is
`k`-AP-free (`Set.IsAPFreeOfLength k`). -/
theorem not_mem_makerFamily_kAPHypergraph_iff_isAPFreeOfLength {k n : ℕ} (hk : 2 ≤ k)
    {D : Finset ℕ} (hD : D ⊆ board n) :
    D ∉ (kAPHypergraph k n).makerFamily ↔ Set.IsAPFreeOfLength k (D : Set ℕ) := by
  rw [mem_makerFamily_kAPHypergraph_iff, Nat.isAPFreeOfLength_iff_pos_step hk]
  constructor
  · intro hNot a d hd hAll
    have haMem : a ∈ D := by simpa using hAll 0 (by omega)
    have hLastMem : a + (k - 1) * d ∈ D := by simpa using hAll (k - 1) (by omega)
    have haB := mem_board_iff.mp (hD haMem)
    have hLastB := mem_board_iff.mp (hD hLastMem)
    refine hNot ⟨Finset.arithProg a d k, Finset.mem_arithProgs.mpr ⟨by omega, a, d, haB.1, hd,
      hLastB.2, rfl⟩, fun x hx ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_arithProg.mp hx
    exact hAll t ht
  · intro hFree ⟨S, hS, hSD⟩
    obtain ⟨_, a, d, _, hd, _, rfl⟩ := Finset.mem_arithProgs.mp hS
    exact hFree a d hd fun i hi ↦ hSD (Finset.mem_arithProg.mpr ⟨i, hi, rfl⟩)

/-- The `3`-AP hypergraph on `[n]`. -/
def threeAPHypergraph (n : ℕ) : Hypergraph ℕ := kAPHypergraph 3 n

/-- Definitional unfolding of `threeAPHypergraph`. -/
theorem threeAPHypergraph_def (n : ℕ) : threeAPHypergraph n = kAPHypergraph 3 n := by rfl

@[simp]
theorem vertexSet_threeAPHypergraph (n : ℕ) :
    (threeAPHypergraph n).vertexSet = (board n : Set ℕ) := by rfl

@[simp]
theorem mem_edgeSet_threeAPHypergraph_iff {n : ℕ} {e : Set ℕ} :
    e ∈ (threeAPHypergraph n).edgeSet ↔ ∃ S ∈ Finset.arithProgs n 3, (S : Set ℕ) = e := by rfl

/-- Membership in `(threeAPHypergraph n).makerFamily` via `Finset.arithProgs n 3`. -/
theorem mem_makerFamily_threeAPHypergraph_iff {n : ℕ} {D : Finset ℕ} :
    D ∈ (threeAPHypergraph n).makerFamily ↔ ∃ S ∈ Finset.arithProgs n 3, S ⊆ D := by
  rw [threeAPHypergraph_def]
  exact mem_makerFamily_kAPHypergraph_iff

/-- Upward closure of the `3`-AP Maker winning family. -/
theorem isUpperSet_makerFamily_threeAPHypergraph (n : ℕ) :
    IsUpperSet (threeAPHypergraph n).makerFamily := by
  rw [threeAPHypergraph_def]
  exact isUpperSet_makerFamily_kAPHypergraph 3 n

private lemma arithProg_three_eq_triple (a d : ℕ) :
    Finset.arithProg a d 3 = {a, a + d, a + 2 * d} := by
  rw [Finset.arithProg_def]
  ext x
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases t with _ | _ | _ | t <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩

/-- Explicit three-term characterization of `Finset.arithProgs n 3`. -/
theorem mem_arithProgs_three_iff {n : ℕ} {T : Finset ℕ} :
    T ∈ Finset.arithProgs n 3 ↔
      ∃ a d : ℕ, 1 ≤ a ∧ 1 ≤ d ∧ a + 2 * d ≤ n ∧ T = {a, a + d, a + 2 * d} := by
  rw [Finset.mem_arithProgs]
  constructor
  · rintro ⟨_, a, d, ha, hd, hhi, rfl⟩
    exact ⟨a, d, ha, hd, by omega, arithProg_three_eq_triple a d⟩
  · rintro ⟨a, d, ha, hd, hhi, rfl⟩
    exact ⟨by decide, a, d, ha, hd, by omega, (arithProg_three_eq_triple a d).symm⟩

/-- Constructing a member of `Finset.arithProgs n 3` from `1 ≤ a`, `1 ≤ d`, `a + 2 * d ≤ n`. -/
theorem triple_mem_arithProgs_three {n a d : ℕ} (ha : 1 ≤ a) (hd : 1 ≤ d) (hhi : a + 2 * d ≤ n) :
    ({a, a + d, a + 2 * d} : Finset ℕ) ∈ Finset.arithProgs n 3 :=
  mem_arithProgs_three_iff.mpr ⟨a, d, ha, hd, hhi, rfl⟩

/-- For `D ⊆ [n]`, `D` avoids `(threeAPHypergraph n).makerFamily` iff `(D : Set ℕ)` is `3`-AP-free
(`ThreeAPFree`). -/
theorem not_mem_makerFamily_threeAPHypergraph_iff_threeAPFree {n : ℕ} {D : Finset ℕ}
    (hD : D ⊆ board n) :
    D ∉ (threeAPHypergraph n).makerFamily ↔ ThreeAPFree (D : Set ℕ) := by
  rw [threeAPHypergraph_def,
    not_mem_makerFamily_kAPHypergraph_iff_isAPFreeOfLength (by decide) hD,
    Nat.isAPFreeOfLength_three_iff_threeAPFree]

/-- For `2 ≤ k`, the threshold bias of the `k`-AP game on `[n]` is finite. -/
theorem thresholdBias_kAP_lt_top {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    thresholdBias (board n) (kAPHypergraph k n).makerFamily < ⊤ := by
  refine thresholdBias_lt_top_of_two_le_card fun W hW ↦ ?_
  obtain ⟨S, hS, hSW⟩ := mem_makerFamily_kAPHypergraph_iff.mp hW
  exact hk.trans ((Finset.card_mem_arithProgs hS).symm.trans_le (Finset.card_le_card hSW))

/-- The threshold bias `q_k*(n) : ℕ` of the `(1, q)`-biased `k`-AP Maker–Breaker game on `[n]`. -/
noncomputable def kAPThresholdBias (k n : ℕ) : ℕ :=
  (thresholdBias (board n) (kAPHypergraph k n).makerFamily).toNat

/-- Definitional unfolding of `kAPThresholdBias`. -/
theorem kAPThresholdBias_def (k n : ℕ) :
    kAPThresholdBias k n =
      (thresholdBias (board n) (kAPHypergraph k n).makerFamily).toNat := by rfl

/-- Coercion of `kAPThresholdBias k n` (`2 ≤ k`) back to `ℕ∞` recovers `thresholdBias`. -/
theorem coe_kAPThresholdBias {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (kAPThresholdBias k n : ℕ∞) = thresholdBias (board n) (kAPHypergraph k n).makerFamily := by
  rw [kAPThresholdBias_def]
  exact ENat.natCast_toNat (thresholdBias_kAP_lt_top hk n).ne

/-- For `2 ≤ k`, `1 ≤ kAPThresholdBias k n`. -/
theorem one_le_kAPThresholdBias {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : 1 ≤ kAPThresholdBias k n := by
  have h := one_le_thresholdBias (board n) (kAPHypergraph k n).makerFamily
  rw [← coe_kAPThresholdBias hk n] at h
  exact_mod_cast h

/-- Characterization `kAPThresholdBias k n ≤ q ↔ BreakerWinsBiased` for `2 ≤ k` and `1 ≤ q`. -/
theorem kAPThresholdBias_le_iff {k : ℕ} (hk : 2 ≤ k) {n q : ℕ} (hq : 1 ≤ q) :
    kAPThresholdBias k n ≤ q ↔
      BreakerWinsBiased 1 q (board n) (kAPHypergraph k n).makerFamily := by
  rw [← ENat.natCast_le_natCast, coe_kAPThresholdBias hk n,
    thresholdBias_le_iff (isUpperSet_makerFamily_kAPHypergraph k n) hq]

/-- Characterization `q < kAPThresholdBias k n ↔ MakerWinsBiased` for `2 ≤ k` and `1 ≤ q`. -/
theorem lt_kAPThresholdBias_iff {k : ℕ} (hk : 2 ≤ k) {n q : ℕ} (hq : 1 ≤ q) :
    q < kAPThresholdBias k n ↔
      MakerWinsBiased 1 q (board n) (kAPHypergraph k n).makerFamily := by
  rw [← ENat.natCast_lt_natCast, coe_kAPThresholdBias hk n,
    lt_thresholdBias_iff (isUpperSet_makerFamily_kAPHypergraph k n) hq]

/-- Breaker wins the `k`-AP game (`2 ≤ k`) at the threshold bias `kAPThresholdBias k n`. -/
theorem breakerWins_kAPThresholdBias {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    BreakerWinsBiased 1 (kAPThresholdBias k n) (board n) (kAPHypergraph k n).makerFamily :=
  (kAPThresholdBias_le_iff hk (one_le_kAPThresholdBias hk n)).mp le_rfl

private lemma breakerWinsBiased_empty_family {X : Type*} [DecidableEq X] (p q : ℕ)
    (B : Finset X) : BreakerWinsBiased p q B ∅ := by
  intro k hk
  refine not_biasedMakerWins_of_invariant (fun _ _ ↦ True) trivial (by simp)
    (fun D S P _ _ _ _ ↦ ⟨by simp, fun _ ↦ ?_⟩) k hk
  obtain ⟨Q, hQsub, hQcard⟩ :=
    Finset.exists_subset_card_eq (Nat.min_le_right q (B \ (D ∪ P ∪ S)).card)
  exact ⟨Q, hQsub, hQcard, trivial⟩

/-- When `n < k` (`2 ≤ k`), no `k`-AP fits in `[n]`, so `kAPThresholdBias k n = 1`. -/
theorem kAPThresholdBias_eq_one_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn : n < k) :
    kAPThresholdBias k n = 1 := by
  refine le_antisymm ((kAPThresholdBias_le_iff hk le_rfl).mpr ?_) (one_le_kAPThresholdBias hk n)
  have hEmpty : (kAPHypergraph k n).makerFamily = ∅ := by
    ext D
    simp only [mem_makerFamily_kAPHypergraph_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro S hS _
    obtain ⟨_, a, d, ha, hd, hhi, _⟩ := Finset.mem_arithProgs.mp hS
    have hmul : k - 1 ≤ (k - 1) * d := Nat.le_mul_of_pos_right _ hd
    omega
  rw [hEmpty]
  exact breakerWinsBiased_empty_family 1 1 (board n)

/-- The threshold bias `q*(n) : ℕ` of the `(1, q)`-biased `3`-AP Maker–Breaker game on `[n]`. -/
noncomputable def threeAPThresholdBias (n : ℕ) : ℕ := kAPThresholdBias 3 n

/-- Definitional unfolding of `threeAPThresholdBias`. -/
theorem threeAPThresholdBias_def (n : ℕ) : threeAPThresholdBias n = kAPThresholdBias 3 n := by rfl

@[simp]
theorem coe_threeAPThresholdBias (n : ℕ) :
    (threeAPThresholdBias n : ℕ∞) = thresholdBias (board n) (threeAPHypergraph n).makerFamily := by
  rw [threeAPThresholdBias_def, threeAPHypergraph_def]
  exact coe_kAPThresholdBias (by decide) n

/-- Always `1 ≤ threeAPThresholdBias n`. -/
theorem one_le_threeAPThresholdBias (n : ℕ) : 1 ≤ threeAPThresholdBias n := by
  rw [threeAPThresholdBias_def]
  exact one_le_kAPThresholdBias (by decide) n

/-- Characterization `threeAPThresholdBias n ≤ q ↔ BreakerWinsBiased` for `1 ≤ q`. -/
theorem threeAPThresholdBias_le_iff {n q : ℕ} (hq : 1 ≤ q) :
    threeAPThresholdBias n ≤ q ↔
      BreakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily := by
  rw [threeAPThresholdBias_def, threeAPHypergraph_def]
  exact kAPThresholdBias_le_iff (by decide) hq

/-- Characterization `q < threeAPThresholdBias n ↔ MakerWinsBiased` for `1 ≤ q`. -/
theorem lt_threeAPThresholdBias_iff {n q : ℕ} (hq : 1 ≤ q) :
    q < threeAPThresholdBias n ↔
      MakerWinsBiased 1 q (board n) (threeAPHypergraph n).makerFamily := by
  rw [threeAPThresholdBias_def, threeAPHypergraph_def]
  exact lt_kAPThresholdBias_iff (by decide) hq

/-- Breaker wins the `3`-AP game at `threeAPThresholdBias n`. -/
theorem breakerWins_threeAPThresholdBias (n : ℕ) :
    BreakerWinsBiased 1 (threeAPThresholdBias n) (board n) (threeAPHypergraph n).makerFamily := by
  rw [threeAPThresholdBias_def, threeAPHypergraph_def]
  exact breakerWins_kAPThresholdBias (by decide) n

/-- For `n < 3`, `threeAPThresholdBias n = 1`. -/
theorem threeAPThresholdBias_eq_one_of_lt_three {n : ℕ} (hn : n < 3) :
    threeAPThresholdBias n = 1 := by
  rw [threeAPThresholdBias_def]
  exact kAPThresholdBias_eq_one_of_lt (by decide) hn

/-! ### 3. Threats in the `3`-AP Game -/

/-- The set of unclaimed integers in `[n] \ (D ∪ S)` that complete a `3`-AP with two already
claimed Maker integers in `D` (Section 2, line 110). -/
def threeAPThreats (n : ℕ) (D S : Finset ℕ) : Finset ℕ :=
  (board n \ (D ∪ S)).filter fun w ↦ ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ D

/-- Definitional unfolding of `threeAPThreats`. -/
theorem threeAPThreats_def (n : ℕ) (D S : Finset ℕ) :
    threeAPThreats n D S =
      (board n \ (D ∪ S)).filter fun w ↦
        ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ D := by rfl

@[simp]
theorem mem_threeAPThreats_iff {n : ℕ} {D S : Finset ℕ} {w : ℕ} :
    w ∈ threeAPThreats n D S ↔
      w ∈ board n \ (D ∪ S) ∧ ∃ T ∈ Finset.arithProgs n 3, w ∈ T ∧ T \ {w} ⊆ D := by
  rw [threeAPThreats_def, Finset.mem_filter]

/-- Every `3`-AP threat is an unclaimed board element. -/
theorem threeAPThreats_subset_sdiff (n : ℕ) (D S : Finset ℕ) :
    threeAPThreats n D S ⊆ board n \ (D ∪ S) := by
  rw [threeAPThreats_def]
  exact Finset.filter_subset _ _

/-- If there are strictly more `3`-AP threats on the board than Breaker's bias `q`, then on
Breaker's turn Maker wins in at most `1` additional Maker move (Section 2, line 110). -/
theorem biasedMakerWinsAfterBreaker_of_card_threeAPThreats_gt {n q : ℕ} {D S : Finset ℕ}
    (hGt : q < (threeAPThreats n D S).card) :
    BiasedMakerWinsAfterBreaker 1 q (board n) (threeAPHypergraph n).makerFamily 1 D S := by
  have hSub := threeAPThreats_subset_sdiff n D S
  have hThPos : 0 < (threeAPThreats n D S).card := by omega
  have hne : (board n \ (D ∪ S)).Nonempty :=
    (Finset.card_pos.mp hThPos).mono hSub
  refine BiasedMakerWinsAfterBreaker.step hne fun Q hQsub hQcard ↦ ?_
  have hQle : Q.card ≤ q := hQcard ▸ min_le_left _ _
  have hDiffPos : 0 < (threeAPThreats n D S \ Q).card := by
    have := Finset.card_sdiff_add_card_inter (threeAPThreats n D S) Q
    have hInter : (threeAPThreats n D S ∩ Q).card ≤ Q.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨w, hwMem⟩ := Finset.card_pos.mp hDiffPos
  obtain ⟨hwTh, hwNotQ⟩ := Finset.mem_sdiff.mp hwMem
  obtain ⟨hwU, T, hT, hwT, hTD⟩ := mem_threeAPThreats_iff.mp hwTh
  have hwU' : w ∈ board n \ (D ∪ (S ∪ Q)) := by
    obtain ⟨hwB, hwDS⟩ := Finset.mem_sdiff.mp hwU
    refine Finset.mem_sdiff.mpr ⟨hwB, fun hU ↦ ?_⟩
    rcases Finset.mem_union.mp hU with hD | hSQ
    · exact hwDS (Finset.mem_union_left _ hD)
    · rcases Finset.mem_union.mp hSQ with hS | hQ
      · exact hwDS (Finset.mem_union_right _ hS)
      · exact hwNotQ hQ
  have hCard1 : ({w} : Finset ℕ).card = min 1 (board n \ (D ∪ (S ∪ Q))).card := by
    rw [Finset.card_singleton]
    exact (min_eq_left (Finset.card_pos.mpr ⟨w, hwU'⟩)).symm
  refine BiasedMakerWins.step {w} (Finset.singleton_subset_iff.mpr hwU') hCard1 ⟨w, hwU'⟩
    (BiasedMakerWinsAfterBreaker.done ?_)
  refine mem_makerFamily_threeAPHypergraph_iff.mpr ⟨T, hT, fun x hx ↦ ?_⟩
  by_cases hxw : x = w
  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr hxw)
  · exact Finset.mem_union_left _
      (hTD (Finset.mem_sdiff.mpr ⟨hx, Finset.notMem_singleton.mpr hxw⟩))

/-! ### 4. Cyclic `3`-AP Game on `ZMod n` and Schur Game on `[n]` -/

/-- All `3`-element subsets of `ZMod n` (`[NeZero n]`) forming a `3`-term arithmetic progression
`{a, a + d, a + 2 * d}` in the cyclic group `ℤ/nℤ` (Section 4, line 410). -/
def cyclicThreeAPFinset (n : ℕ) [NeZero n] : Finset (Finset (ZMod n)) :=
  ((Finset.univ : Finset (ZMod n)).powersetCard 3).filter fun T ↦
    ∃ a d : ZMod n, T = {a, a + d, a + 2 * d}

/-- Definitional unfolding of `cyclicThreeAPFinset`. -/
theorem cyclicThreeAPFinset_def (n : ℕ) [NeZero n] :
    cyclicThreeAPFinset n =
      ((Finset.univ : Finset (ZMod n)).powersetCard 3).filter fun T ↦
        ∃ a d : ZMod n, T = {a, a + d, a + 2 * d} := by rfl

@[simp]
theorem mem_cyclicThreeAPFinset_iff {n : ℕ} [NeZero n] {T : Finset (ZMod n)} :
    T ∈ cyclicThreeAPFinset n ↔
      T.card = 3 ∧ ∃ a d : ZMod n, T = {a, a + d, a + 2 * d} := by
  simp [cyclicThreeAPFinset, Finset.mem_powersetCard]

/-- Every cyclic `3`-AP edge has cardinality `3`. -/
theorem card_of_mem_cyclicThreeAPFinset {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hT : T ∈ cyclicThreeAPFinset n) : T.card = 3 :=
  (mem_cyclicThreeAPFinset_iff.mp hT).1

/-- The cyclic `3`-AP hypergraph on `ZMod n` (`[NeZero n]`). -/
def cyclicThreeAPHypergraph (n : ℕ) [NeZero n] : Hypergraph (ZMod n) where
  vertexSet := Set.univ
  edgeSet := {e : Set (ZMod n) | ∃ T ∈ cyclicThreeAPFinset n, (T : Set (ZMod n)) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ _ _ ↦ trivial

/-- Definitional unfolding of `cyclicThreeAPHypergraph`. -/
theorem cyclicThreeAPHypergraph_def (n : ℕ) [NeZero n] :
    cyclicThreeAPHypergraph n =
      ⟨Set.univ, {e : Set (ZMod n) | ∃ T ∈ cyclicThreeAPFinset n, (T : Set (ZMod n)) = e},
        fun _ _ _ _ ↦ trivial⟩ := by rfl

@[simp]
theorem mem_edgeSet_cyclicThreeAPHypergraph_iff {n : ℕ} [NeZero n] {e : Set (ZMod n)} :
    e ∈ (cyclicThreeAPHypergraph n).edgeSet ↔
      ∃ T ∈ cyclicThreeAPFinset n, (T : Set (ZMod n)) = e := by rfl

/-- Membership in `(cyclicThreeAPHypergraph n).makerFamily` via `cyclicThreeAPFinset n`. -/
theorem mem_makerFamily_cyclicThreeAPHypergraph_iff {n : ℕ} [NeZero n] {D : Finset (ZMod n)} :
    D ∈ (cyclicThreeAPHypergraph n).makerFamily ↔ ∃ T ∈ cyclicThreeAPFinset n, T ⊆ D := by
  simp only [Hypergraph.mem_makerFamily_iff, mem_edgeSet_cyclicThreeAPHypergraph_iff]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, _, hSub⟩
    exact ⟨T, hT, Finset.coe_subset.mp hSub⟩
  · rintro ⟨T, hT, hSub⟩
    exact ⟨(T : Set (ZMod n)), ⟨T, hT, rfl⟩, T.finite_toSet, Finset.coe_subset.mpr hSub⟩

/-- Finiteness of the threshold bias of the cyclic `3`-AP game on `ZMod n`. -/
theorem thresholdBias_cyclicThreeAP_lt_top (n : ℕ) [NeZero n] :
    thresholdBias (Finset.univ : Finset (ZMod n)) (cyclicThreeAPHypergraph n).makerFamily < ⊤ := by
  refine thresholdBias_lt_top_of_two_le_card fun W hW ↦ ?_
  obtain ⟨T, hT, hTW⟩ := mem_makerFamily_cyclicThreeAPHypergraph_iff.mp hW
  have h3 := card_of_mem_cyclicThreeAPFinset hT
  have hLe := Finset.card_le_card hTW
  omega

/-- The threshold bias `q_c*(n) : ℕ` of the cyclic `3`-AP game on `ZMod n` (`[NeZero n]`). -/
noncomputable def cyclicThreeAPThresholdBias (n : ℕ) [NeZero n] : ℕ :=
  (thresholdBias (Finset.univ : Finset (ZMod n)) (cyclicThreeAPHypergraph n).makerFamily).toNat

/-- Definitional unfolding of `cyclicThreeAPThresholdBias`. -/
theorem cyclicThreeAPThresholdBias_def (n : ℕ) [NeZero n] :
    cyclicThreeAPThresholdBias n =
      (thresholdBias (Finset.univ : Finset (ZMod n))
        (cyclicThreeAPHypergraph n).makerFamily).toNat := by rfl

@[simp]
theorem coe_cyclicThreeAPThresholdBias (n : ℕ) [NeZero n] :
    (cyclicThreeAPThresholdBias n : ℕ∞) =
      thresholdBias (Finset.univ : Finset (ZMod n)) (cyclicThreeAPHypergraph n).makerFamily := by
  rw [cyclicThreeAPThresholdBias_def]
  exact ENat.natCast_toNat (thresholdBias_cyclicThreeAP_lt_top n).ne

/-- Always `1 ≤ cyclicThreeAPThresholdBias n`. -/
theorem one_le_cyclicThreeAPThresholdBias (n : ℕ) [NeZero n] :
    1 ≤ cyclicThreeAPThresholdBias n := by
  have h := one_le_thresholdBias (Finset.univ : Finset (ZMod n))
    (cyclicThreeAPHypergraph n).makerFamily
  rw [← coe_cyclicThreeAPThresholdBias n] at h
  exact_mod_cast h

/-- Characterization `cyclicThreeAPThresholdBias n ≤ q ↔ BreakerWinsBiased` (`1 ≤ q`). -/
theorem cyclicThreeAPThresholdBias_le_iff {n q : ℕ} [NeZero n] (hq : 1 ≤ q) :
    cyclicThreeAPThresholdBias n ≤ q ↔
      BreakerWinsBiased 1 q (Finset.univ : Finset (ZMod n))
        (cyclicThreeAPHypergraph n).makerFamily := by
  rw [← ENat.natCast_le_natCast, coe_cyclicThreeAPThresholdBias n,
    thresholdBias_le_iff (cyclicThreeAPHypergraph n).isUpperSet_makerFamily hq]

/-- Characterization `q < cyclicThreeAPThresholdBias n ↔ MakerWinsBiased` (`1 ≤ q`). -/
theorem lt_cyclicThreeAPThresholdBias_iff {n q : ℕ} [NeZero n] (hq : 1 ≤ q) :
    q < cyclicThreeAPThresholdBias n ↔
      MakerWinsBiased 1 q (Finset.univ : Finset (ZMod n))
        (cyclicThreeAPHypergraph n).makerFamily := by
  rw [← ENat.natCast_lt_natCast, coe_cyclicThreeAPThresholdBias n,
    lt_thresholdBias_iff (cyclicThreeAPHypergraph n).isUpperSet_makerFamily hq]

/-- All Schur triples in `[n]`: `3`-element subsets `{a, b, c} ⊆ [n]` of distinct integers
satisfying `a + b = c` (Section 4, line 424). -/
def schurTriples (n : ℕ) : Finset (Finset ℕ) :=
  ((board n).powersetCard 3).filter fun T ↦
    ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a + b = c

/-- Definitional unfolding of `schurTriples`. -/
theorem schurTriples_def (n : ℕ) :
    schurTriples n =
      ((board n).powersetCard 3).filter fun T ↦
        ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a + b = c := by rfl

@[simp]
theorem mem_schurTriples_iff {n : ℕ} {T : Finset ℕ} :
    T ∈ schurTriples n ↔
      ∃ a b c : ℕ, a ∈ board n ∧ b ∈ board n ∧ c ∈ board n ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c ∧ T = {a, b, c} := by
  simp only [schurTriples, Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hSub, hCard⟩, a, haT, b, hbT, c, hcT, hab, habc⟩
    have haB := mem_board_iff.mp (hSub haT)
    have hbB := mem_board_iff.mp (hSub hbT)
    have hac : a ≠ c := by omega
    have hbc : b ≠ c := by omega
    have hPairSub : ({a, b, c} : Finset ℕ) ⊆ T := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haT
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hbT
        · exact (Finset.mem_singleton.mp hx'') ▸ hcT
    have hCard3 : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    have hEq : ({a, b, c} : Finset ℕ) = T :=
      Finset.eq_of_subset_of_card_le hPairSub (by omega)
    exact ⟨a, b, c, hSub haT, hSub hbT, hSub hcT, hab, hac, hbc, habc, hEq.symm⟩
  · rintro ⟨a, b, c, haB, hbB, hcB, hab, hac, hbc, habc, rfl⟩
    have hSub : ({a, b, c} : Finset ℕ) ⊆ board n := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haB
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hbB
        · exact (Finset.mem_singleton.mp hx'') ▸ hcB
    have hCard : ({a, b, c} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
    refine ⟨⟨hSub, hCard⟩, a, by simp, b, by simp, c, by simp, hab, habc⟩

/-- Every Schur triple has cardinality `3`. -/
theorem card_of_mem_schurTriples {n : ℕ} {T : Finset ℕ} (hT : T ∈ schurTriples n) :
    T.card = 3 := by
  rw [schurTriples_def] at hT
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2

/-- Every Schur triple is contained in `board n`. -/
theorem subset_board_of_mem_schurTriples {n : ℕ} {T : Finset ℕ} (hT : T ∈ schurTriples n) :
    T ⊆ board n := by
  rw [schurTriples_def] at hT
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1

/-- The Schur hypergraph on `[n]`. -/
def schurHypergraph (n : ℕ) : Hypergraph ℕ where
  vertexSet := (board n : Set ℕ)
  edgeSet := {e : Set ℕ | ∃ T ∈ schurTriples n, (T : Set ℕ) = e}
  subset_vertexSet_of_mem_edgeSet' := by
    rintro e ⟨T, hT, rfl⟩
    exact Finset.coe_subset.mpr (subset_board_of_mem_schurTriples hT)

/-- Definitional unfolding of `schurHypergraph`. -/
theorem schurHypergraph_def (n : ℕ) :
    schurHypergraph n =
      ⟨(board n : Set ℕ), {e : Set ℕ | ∃ T ∈ schurTriples n, (T : Set ℕ) = e},
        fun _ ⟨_, hT, hEq⟩ ↦ hEq ▸ Finset.coe_subset.mpr
          (subset_board_of_mem_schurTriples hT)⟩ := by rfl

@[simp]
theorem mem_edgeSet_schurHypergraph_iff {n : ℕ} {e : Set ℕ} :
    e ∈ (schurHypergraph n).edgeSet ↔ ∃ T ∈ schurTriples n, (T : Set ℕ) = e := by rfl

/-- Membership in `(schurHypergraph n).makerFamily` via `schurTriples n`. -/
theorem mem_makerFamily_schurHypergraph_iff {n : ℕ} {D : Finset ℕ} :
    D ∈ (schurHypergraph n).makerFamily ↔ ∃ T ∈ schurTriples n, T ⊆ D := by
  simp only [Hypergraph.mem_makerFamily_iff, mem_edgeSet_schurHypergraph_iff]
  constructor
  · rintro ⟨_, ⟨T, hT, rfl⟩, _, hSub⟩
    exact ⟨T, hT, Finset.coe_subset.mp hSub⟩
  · rintro ⟨T, hT, hSub⟩
    exact ⟨(T : Set ℕ), ⟨T, hT, rfl⟩, T.finite_toSet, Finset.coe_subset.mpr hSub⟩

/-- Finiteness of the threshold bias of the Schur game on `[n]`. -/
theorem thresholdBias_schur_lt_top (n : ℕ) :
    thresholdBias (board n) (schurHypergraph n).makerFamily < ⊤ := by
  refine thresholdBias_lt_top_of_two_le_card fun W hW ↦ ?_
  obtain ⟨T, hT, hTW⟩ := mem_makerFamily_schurHypergraph_iff.mp hW
  have h3 := card_of_mem_schurTriples hT
  have hLe := Finset.card_le_card hTW
  omega

/-- The threshold bias `q_s*(n) : ℕ` of the `(1, q)`-biased Schur game on `[n]`. -/
noncomputable def schurThresholdBias (n : ℕ) : ℕ :=
  (thresholdBias (board n) (schurHypergraph n).makerFamily).toNat

/-- Definitional unfolding of `schurThresholdBias`. -/
theorem schurThresholdBias_def (n : ℕ) :
    schurThresholdBias n =
      (thresholdBias (board n) (schurHypergraph n).makerFamily).toNat := by rfl

@[simp]
theorem coe_schurThresholdBias (n : ℕ) :
    (schurThresholdBias n : ℕ∞) = thresholdBias (board n) (schurHypergraph n).makerFamily := by
  rw [schurThresholdBias_def]
  exact ENat.natCast_toNat (thresholdBias_schur_lt_top n).ne

/-- Always `1 ≤ schurThresholdBias n`. -/
theorem one_le_schurThresholdBias (n : ℕ) : 1 ≤ schurThresholdBias n := by
  have h := one_le_thresholdBias (board n) (schurHypergraph n).makerFamily
  rw [← coe_schurThresholdBias n] at h
  exact_mod_cast h

/-- Characterization `schurThresholdBias n ≤ q ↔ BreakerWinsBiased` (`1 ≤ q`). -/
theorem schurThresholdBias_le_iff {n q : ℕ} (hq : 1 ≤ q) :
    schurThresholdBias n ≤ q ↔
      BreakerWinsBiased 1 q (board n) (schurHypergraph n).makerFamily := by
  rw [← ENat.natCast_le_natCast, coe_schurThresholdBias n,
    thresholdBias_le_iff (schurHypergraph n).isUpperSet_makerFamily hq]

/-- Characterization `q < schurThresholdBias n ↔ MakerWinsBiased` (`1 ≤ q`). -/
theorem lt_schurThresholdBias_iff {n q : ℕ} (hq : 1 ≤ q) :
    q < schurThresholdBias n ↔
      MakerWinsBiased 1 q (board n) (schurHypergraph n).makerFamily := by
  rw [← ENat.natCast_lt_natCast, coe_schurThresholdBias n,
    lt_thresholdBias_iff (schurHypergraph n).isUpperSet_makerFamily hq]

/-! ### 5. Lower-Bound Constants `3 + (3 / 2) * √3` and `1 / 2 + 1 / (2 * √3)` -/

/-- The denominator constant `3 + (3 / 2) * √3 ≈ 5.598` in the lower bound of Theorem 1.1. -/
noncomputable def lowerBoundConst : ℝ := 3 + (3 / 2 : ℝ) * Real.sqrt 3

/-- Definitional unfolding of `lowerBoundConst`. -/
theorem lowerBoundConst_def : lowerBoundConst = 3 + (3 / 2 : ℝ) * Real.sqrt 3 := by rfl

/-- The optimal round-fraction parameter `x = 1 / 2 + 1 / (2 * √3)` in Section 2. -/
noncomputable def lowerBoundParam : ℝ := (1 / 2 : ℝ) + 1 / (2 * Real.sqrt 3)

/-- Definitional unfolding of `lowerBoundParam`. -/
theorem lowerBoundParam_def : lowerBoundParam = (1 / 2 : ℝ) + 1 / (2 * Real.sqrt 3) := by rfl

/-- `lowerBoundConst` is strictly positive. -/
theorem lowerBoundConst_pos : 0 < lowerBoundConst := by
  rw [lowerBoundConst_def]
  positivity

/-- Numerical upper bound `lowerBoundConst < 5.6` noted in the abstract and after Theorem 1.1. -/
theorem lowerBoundConst_lt_five_point_six : lowerBoundConst < (28 / 5 : ℝ) := by
  rw [lowerBoundConst_def]
  have hSq : Real.sqrt 3 < (26 / 15 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 26 / 15)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `1 / 2 < lowerBoundParam`, ensuring `2 * lowerBoundParam - 1 > 0`. -/
theorem lowerBoundParam_gt_half : (1 / 2 : ℝ) < lowerBoundParam := by
  rw [lowerBoundParam_def]
  have : 0 < 1 / (2 * Real.sqrt 3) := by positivity
  linarith

/-- `2 * lowerBoundParam - 1 = 1 / √3`. -/
theorem two_mul_lowerBoundParam_sub_one :
    2 * lowerBoundParam - 1 = 1 / Real.sqrt 3 := by
  rw [lowerBoundParam_def]
  have h3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  field_simp
  ring

/-- `lowerBoundParam < 1`. -/
theorem lowerBoundParam_lt_one : lowerBoundParam < 1 := by
  rw [lowerBoundParam_def]
  have hGt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hInv : 1 / (2 * Real.sqrt 3) < (1 / 2 : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith

/-- Exact evaluation `3 * x + 3 * x^2 / (2 * x - 1) = 3 + (3 / 2) * √3` at `x = lowerBoundParam`. -/
theorem lowerBoundConst_eq_opt :
    3 * lowerBoundParam + 3 * lowerBoundParam ^ 2 / (2 * lowerBoundParam - 1) =
      lowerBoundConst := by
  rw [lowerBoundParam_def, lowerBoundConst_def]
  have hSq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hDen : 2 * ((1 / 2 : ℝ) + 1 / (2 * Real.sqrt 3)) - 1 = 1 / Real.sqrt 3 := by
    field_simp
    ring
  rw [hDen]
  field_simp
  nlinarith [hSq]

/-- Optimality of `lowerBoundParam`: for every `y > 1 / 2`,
`lowerBoundConst ≤ 3 * y + 3 * y^2 / (2 * y - 1)`. -/
theorem lowerBoundConst_le_of_gt_half {y : ℝ} (hy : (1 / 2 : ℝ) < y) :
    lowerBoundConst ≤ 3 * y + 3 * y ^ 2 / (2 * y - 1) := by
  have hDen : 0 < 2 * y - 1 := by linarith
  have hSq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hNe : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hProd : (2 * y - 1) * (3 * y + 3 * y ^ 2 / (2 * y - 1) - lowerBoundConst) =
      9 * (y - lowerBoundParam) ^ 2 := by
    have hCancel : (2 * y - 1) * (3 * y ^ 2 / (2 * y - 1)) = 3 * y ^ 2 :=
      mul_div_cancel₀ _ hDen.ne'
    have hStep : 9 * y ^ 2 - (9 + 3 * Real.sqrt 3) * y + (3 + (3 / 2 : ℝ) * Real.sqrt 3) =
        9 * (y - ((1 / 2 : ℝ) + 1 / (2 * Real.sqrt 3))) ^ 2 := by
      have hCube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
        calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
          _ = 3 * Real.sqrt 3 := by rw [hSq]
      field_simp [hNe]
      ring_nf
      rw [hCube, hSq]
      ring
    calc (2 * y - 1) * (3 * y + 3 * y ^ 2 / (2 * y - 1) - lowerBoundConst)
        = (2 * y - 1) * (3 * y) + (2 * y - 1) * (3 * y ^ 2 / (2 * y - 1)) -
            (2 * y - 1) * lowerBoundConst := by ring
      _ = (2 * y - 1) * (3 * y) + 3 * y ^ 2 - (2 * y - 1) * lowerBoundConst := by rw [hCancel]
      _ = 9 * y ^ 2 - (9 + 3 * Real.sqrt 3) * y + (3 + (3 / 2 : ℝ) * Real.sqrt 3) := by
          rw [lowerBoundConst_def]; ring
      _ = 9 * (y - ((1 / 2 : ℝ) + 1 / (2 * Real.sqrt 3))) ^ 2 := hStep
      _ = 9 * (y - lowerBoundParam) ^ 2 := by rw [← lowerBoundParam_def]
  have hNonneg : 0 ≤ (2 * y - 1) * (3 * y + 3 * y ^ 2 / (2 * y - 1) - lowerBoundConst) := by
    rw [hProd]; positivity
  have hSubNonneg : 0 ≤ 3 * y + 3 * y ^ 2 / (2 * y - 1) - lowerBoundConst :=
    nonneg_of_mul_nonneg_right hNonneg hDen
  linarith

end Papers.arxiv_2109_03083
