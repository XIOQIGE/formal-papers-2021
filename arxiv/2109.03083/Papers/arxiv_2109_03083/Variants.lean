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

public import PaperLib.Combinatorics.PositionalGame.BiasedCriteria
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2109_03083.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concluding Remarks, Game Variants, and Finite Evaluations

Formalization of the Section 4 game variants, asymptotic and finite threshold-bias bounds,
sharpness counterexamples, and concrete small-board evaluations for Albert Cao, Felix Christian
Clemen, Sean English, Xiaojian Li, Tatum Schmidt, Leeann Xoubi, and Weian Yin, *Chasing the
Threshold Bias of the 3-AP Game* (`arXiv:2109.03083`):

- **Cyclic `3`-AP game on `ZMod n`**: monotonicity `threeAPThresholdBias n ≤
  cyclicThreeAPThresholdBias n` via board embedding, pair-degree `≤ 3` and upper bound `√(3 n)`
  for odd `n`, general pair-degree `≤ 4` and upper bound `2 √n` for all `n ≥ 1`, and the `ZMod 8`
  pair-degree-`4` witness.
- **General `k`-AP game on `[n]`**: pair-degree bound `k.choose 2`, exact hyperedge count,
  asymptotic `(1 + o(1))`-adjusted Beck lower bound for `2 ≤ k`, and the `(k, n) = (24, 12697)`
  Erdős–Selfridge counterexample to the unadjusted inequality without the `(1 + o(1))` factor.
- **Schur game on `[n]`**: pair-degree `≤ 2`, upper bound `√(2 n)`, exact Schur-triple count and
  quadratic lower bound, and asymptotic `(1 + o(1)) √(n / 8)` lower bound.
- **Concrete finite evaluations**: `threeAPThresholdBias 3 = 1`, `threeAPThresholdBias 5 = 2`,
  `schurThresholdBias 3 = 1`, and `2 ≤ schurThresholdBias 11`.

## Main declarations

- `Papers.arxiv_2109_03083.threeAPThresholdBias_le_cyclicThreeAPThresholdBias`
- `Papers.arxiv_2109_03083.pairDegree_cyclicThreeAP_le_three_of_odd`
- `Papers.arxiv_2109_03083.cyclicThreeAPThresholdBias_le_sqrt_three_mul_of_odd`
- `Papers.arxiv_2109_03083.pairDegree_cyclicThreeAP_le_four`
- `Papers.arxiv_2109_03083.cyclicThreeAPThresholdBias_le_two_mul_sqrt`
- `Papers.arxiv_2109_03083.cyclicThreeAP_pairDegree_eight_eq_four`
- `Papers.arxiv_2109_03083.pairDegree_arithProgs_le`
- `Papers.arxiv_2109_03083.card_arithProgs`
- `Papers.arxiv_2109_03083.kAPThresholdBias_lower_asymptotic`
- `Papers.arxiv_2109_03083.kAPThresholdBias_counterexample_unadjusted`
- `Papers.arxiv_2109_03083.pairDegree_schurTriples_le_two`
- `Papers.arxiv_2109_03083.schurThresholdBias_le_sqrt_two_mul`
- `Papers.arxiv_2109_03083.card_schurTriples`
- `Papers.arxiv_2109_03083.four_mul_card_schurTriples_ge`
- `Papers.arxiv_2109_03083.schurThresholdBias_lower_asymptotic`
- `Papers.arxiv_2109_03083.threeAPThresholdBias_three`
- `Papers.arxiv_2109_03083.threeAPThresholdBias_five`
- `Papers.arxiv_2109_03083.schurThresholdBias_three`
- `Papers.arxiv_2109_03083.two_le_schurThresholdBias_eleven`

## Source correspondence

- `main.tex`, Section 4 (lines 407–430), equations `\eqref{3APZnz}`
  and `\eqref{Schurgame}`.

## Formalization Notes

Section 4 contains two minor boundary remarks documented in `README.md#formalization-notes`:
1. Line 416 states that every pair of elements in `ℤ/nℤ` lies in at most three `3`-APs; for even
   `n ≥ 8` (for instance `n = 8`, witnessed by `cyclicThreeAP_pairDegree_eight_eq_four`),
   solving `2 w = u + v` in `ℤ/nℤ` yields two midpoint progressions in addition to the two
   endpoint progressions, giving pair-degree `4` (while odd `n` satisfies pair-degree `≤ 3`).
2. Line 420 writes the Beck lower bound for the `k`-AP threshold bias without an asymptotic
   `(1 + o(1))` factor; `kAPThresholdBias_counterexample_unadjusted` verifies at `(k, n) =
   (24, 12697)` that `q_24*(12697) = 1 < (12697 / (24 * 23^2))^(1 / 23)`, while
   `kAPThresholdBias_lower_asymptotic` establishes the sharp `(1 + o(1))` formulation.
-/

public section

namespace Papers.arxiv_2109_03083

open Combinatorics

/-! ### 1. Cyclic `3`-AP Game on `ZMod n` -/

private lemma natCast_zmod_injOn_board (n : ℕ) [NeZero n] :
    Set.InjOn (Nat.cast : ℕ → ZMod n) (board n : Set ℕ) := by
  intro x hx y hy hxy
  obtain ⟨hx1, hxn⟩ := mem_board_iff.mp hx
  obtain ⟨hy1, hyn⟩ := mem_board_iff.mp hy
  have hMod : x % n = y % n := (ZMod.natCast_eq_natCast_iff' x y n).mp hxy
  rcases eq_or_lt_of_le hxn with rfl | hlt_x <;> rcases eq_or_lt_of_le hyn with rfl | hlt_y
  · rfl
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hlt_y] at hMod; omega
  · rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_self] at hMod; omega
  · rw [Nat.mod_eq_of_lt hlt_x, Nat.mod_eq_of_lt hlt_y] at hMod; exact hMod

private lemma image_natCast_board (n : ℕ) [NeZero n] :
    (board n).image (Nat.cast : ℕ → ZMod n) = Finset.univ := by
  refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
  rw [Finset.card_image_of_injOn (natCast_zmod_injOn_board n), card_board, Finset.card_univ,
    ZMod.card]

private lemma image_sdiff_of_injOn_board {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {B A : Finset X} {g : X → Y} (hg : Set.InjOn g (B : Set X)) (hAB : A ⊆ B) :
    (B \ A).image g = B.image g \ A.image g := by
  ext y
  simp only [Finset.mem_image, Finset.mem_sdiff]
  exact ⟨fun ⟨x, ⟨hxB, hxA⟩, hxy⟩ ↦ ⟨⟨x, hxB, hxy⟩, fun ⟨x', hx'A, hx'y⟩ ↦
    hxA (hg (hAB hx'A) hxB (hx'y.trans hxy.symm) ▸ hx'A)⟩,
    fun ⟨⟨x, hxB, hxy⟩, hyNot⟩ ↦ ⟨x, ⟨hxB, fun hxA ↦ hyNot ⟨x, hxA, hxy⟩⟩, hxy⟩⟩

private lemma biasedMakerWins_image_of_bij {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    {p q : ℕ} {B₁ : Finset X} {B₂ : Finset Y} {ℱ₁ : Set (Finset X)} {ℱ₂ : Set (Finset Y)}
    {g : X → Y} (hg : Set.InjOn g (B₁ : Set X)) (hB : B₁.image g = B₂)
    (hMap : ∀ D ⊆ B₁, D ∈ ℱ₁ → D.image g ∈ ℱ₂) :
    ∀ k : ℕ,
      (∀ {D S : Finset X}, D ⊆ B₁ → S ⊆ B₁ → BiasedMakerWins p q B₁ ℱ₁ k D S →
        BiasedMakerWins p q B₂ ℱ₂ k (D.image g) (S.image g)) ∧
      (∀ {D S : Finset X}, D ⊆ B₁ → S ⊆ B₁ → BiasedMakerWinsAfterBreaker p q B₁ ℱ₁ k D S →
        BiasedMakerWinsAfterBreaker p q B₂ ℱ₂ k (D.image g) (S.image g)) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun hD _ hW ↦ BiasedMakerWins.done (hMap _ hD (biasedMakerWins_zero_iff.mp hW)),
      fun hD _ hW ↦
        BiasedMakerWinsAfterBreaker.done (hMap _ hD (biasedMakerWinsAfterBreaker_zero_iff.mp hW))⟩
  | succ k ih =>
    have hM : ∀ {D S : Finset X}, D ⊆ B₁ → S ⊆ B₁ → BiasedMakerWins p q B₁ ℱ₁ (k + 1) D S →
        BiasedMakerWins p q B₂ ℱ₂ (k + 1) (D.image g) (S.image g) := by
      intro D S hD hS hW
      rcases biasedMakerWins_succ_iff.mp hW with hDone | ⟨P, hP, hPcard, hne, hNext⟩
      · exact BiasedMakerWins.done (hMap _ hD hDone)
      · have hUeq : (B₁ \ (D ∪ S)).image g = B₂ \ (D.image g ∪ S.image g) := by
          rw [image_sdiff_of_injOn_board hg (Finset.union_subset hD hS), hB, Finset.image_union]
        have hPB₁ : P ⊆ B₁ := hP.trans Finset.sdiff_subset
        have hP'card : (P.image g).card = min p (B₂ \ (D.image g ∪ S.image g)).card := by
          rw [← hUeq, Finset.card_image_of_injOn (hg.mono hPB₁),
            Finset.card_image_of_injOn (hg.mono Finset.sdiff_subset), hPcard]
        have hNext' := ih.2 (Finset.union_subset hD hPB₁) hS hNext
        rw [Finset.image_union] at hNext'
        exact BiasedMakerWins.step (P.image g) (hUeq ▸ Finset.image_subset_image hP) hP'card
          (hUeq ▸ hne.image g) hNext'
    have hBr : ∀ {D S : Finset X}, D ⊆ B₁ → S ⊆ B₁ →
        BiasedMakerWinsAfterBreaker p q B₁ ℱ₁ (k + 1) D S →
        BiasedMakerWinsAfterBreaker p q B₂ ℱ₂ (k + 1) (D.image g) (S.image g) := by
      intro D S hD hS hW
      rcases biasedMakerWinsAfterBreaker_iff.mp hW with hDone | ⟨hne, hNext⟩
      · exact BiasedMakerWinsAfterBreaker.done (hMap _ hD hDone)
      · have hUeq : (B₁ \ (D ∪ S)).image g = B₂ \ (D.image g ∪ S.image g) := by
          rw [image_sdiff_of_injOn_board hg (Finset.union_subset hD hS), hB, Finset.image_union]
        refine BiasedMakerWinsAfterBreaker.step (hUeq ▸ hne.image g) fun Q' hQ'sub hQ'card ↦ ?_
        let Q : Finset X := (B₁ \ (D ∪ S)).filter fun x ↦ g x ∈ Q'
        have hQsub : Q ⊆ B₁ \ (D ∪ S) := Finset.filter_subset _ _
        have hQB₁ : Q ⊆ B₁ := hQsub.trans Finset.sdiff_subset
        have hQimg : Q.image g = Q' := by
          ext y
          simp only [Q, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨_, ⟨_, hy⟩, rfl⟩; exact hy
          · intro hy
            obtain ⟨x, hxU, rfl⟩ := Finset.mem_image.mp (hUeq.symm ▸ hQ'sub hy)
            exact ⟨x, ⟨hxU, hy⟩, rfl⟩
        have hQcard : Q.card = min q (B₁ \ (D ∪ S)).card := by
          rw [← Finset.card_image_of_injOn (hg.mono hQB₁), hQimg, hQ'card, ← hUeq,
            Finset.card_image_of_injOn (hg.mono Finset.sdiff_subset)]
        have hStep := hM hD (Finset.union_subset hS hQB₁) (hNext Q hQsub hQcard)
        rwa [Finset.image_union, hQimg] at hStep
    exact ⟨hM, hBr⟩

/-- Monotonicity between the integer `3`-AP game on `[n]` and the cyclic `3`-AP game on `ZMod n`:
embedding `[n]` into `ZMod n` sends every `3`-AP in `[n]` to a cyclic `3`-AP, so
`threeAPThresholdBias n ≤ cyclicThreeAPThresholdBias n`. -/
theorem threeAPThresholdBias_le_cyclicThreeAPThresholdBias (n : ℕ) [NeZero n] :
    threeAPThresholdBias n ≤ cyclicThreeAPThresholdBias n := by
  have hq : 1 ≤ cyclicThreeAPThresholdBias n := one_le_cyclicThreeAPThresholdBias n
  rw [threeAPThresholdBias_le_iff hq, breakerWinsBiased_iff_not_makerWinsBiased]
  intro ⟨k, hk⟩
  have hBreaker := breakerWinsBiased_iff_not_makerWinsBiased.mp
    ((cyclicThreeAPThresholdBias_le_iff hq).mp le_rfl)
  refine hBreaker ?_
  have hMap : ∀ D ⊆ board n, D ∈ (threeAPHypergraph n).makerFamily →
      D.image (Nat.cast : ℕ → ZMod n) ∈ (cyclicThreeAPHypergraph n).makerFamily := by
    intro D _ hD
    obtain ⟨S, hS, hSD⟩ := mem_makerFamily_threeAPHypergraph_iff.mp hD
    have hSboard : S ⊆ board n := board_def n ▸ Finset.subset_Icc_of_mem_arithProgs hS
    have hScard : S.card = 3 := Finset.card_mem_arithProgs hS
    obtain ⟨a, d, _, _, _, rfl⟩ := mem_arithProgs_three_iff.mp hS
    refine mem_makerFamily_cyclicThreeAPHypergraph_iff.mpr
      ⟨({a, a + d, a + 2 * d} : Finset ℕ).image (Nat.cast : ℕ → ZMod n), ?_,
        Finset.image_subset_image hSD⟩
    rw [mem_cyclicThreeAPFinset_iff]
    refine ⟨by rw [Finset.card_image_of_injOn ((natCast_zmod_injOn_board n).mono hSboard), hScard],
      (a : ZMod n), (d : ZMod n), ?_⟩
    simp only [Finset.image_insert, Finset.image_singleton, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
  have hWin := (biasedMakerWins_image_of_bij (natCast_zmod_injOn_board n)
    (image_natCast_board n) hMap k).1 (Finset.empty_subset _) (Finset.empty_subset _) hk
  simp only [Finset.image_empty] at hWin
  exact ⟨k, hWin⟩

private lemma cyclicThreeAP_third_elem {n : ℕ} [NeZero n] {T : Finset (ZMod n)}
    (hT : T ∈ cyclicThreeAPFinset n) {u v : ZMod n} (huv : u ≠ v) (hu : u ∈ T) (hv : v ∈ T) :
    ∃ w : ZMod n, T = {u, v, w} ∧ (w = 2 * v - u ∨ w = 2 * u - v ∨ 2 * w = u + v) := by
  obtain ⟨_, a, d, rfl⟩ := mem_cyclicThreeAPFinset_iff.mp hT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu0 | hu1 | hu2 <;> rcases hv with hv0 | hv1 | hv2
  · exact absurd (hu0.trans hv0.symm) huv
  · refine ⟨a + 2 * d, by rw [hu0, hv1], Or.inl (by rw [hu0, hv1]; ring)⟩
  · refine ⟨a + d, ?_, Or.inr (Or.inr (by rw [hu0, hv2]; ring))⟩
    rw [hu0, hv2]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨a + 2 * d, ?_, Or.inr (Or.inl (by rw [hu1, hv0]; ring))⟩
    rw [hu1, hv0]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd (hu1.trans hv1.symm) huv
  · refine ⟨a, ?_, Or.inr (Or.inl (by rw [hu1, hv2]; ring))⟩
    rw [hu1, hv2]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨a + d, ?_, Or.inr (Or.inr (by rw [hu2, hv0]; ring))⟩
    rw [hu2, hv0]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · refine ⟨a, ?_, Or.inl (by rw [hu2, hv1]; ring)⟩
    rw [hu2, hv1]; ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  · exact absurd (hu2.trans hv2.symm) huv

/-- When `n` is odd, every pair of distinct elements in `ZMod n` lies in at most `3` cyclic
`3`-term arithmetic progressions. -/
theorem pairDegree_cyclicThreeAP_le_three_of_odd {n : ℕ} [NeZero n] (hOdd : Odd n)
    (u v : ZMod n) (huv : u ≠ v) :
    ((cyclicThreeAPFinset n).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 3 := by
  obtain ⟨m, hm⟩ := hOdd
  let inv2 : ZMod n := ((m + 1 : ℕ) : ZMod n)
  have hInv2 : (2 : ZMod n) * inv2 = 1 := by
    have hCast : ((2 * (m + 1) : ℕ) : ZMod n) = ((n + 1 : ℕ) : ZMod n) := by congr 1; omega
    calc (2 : ZMod n) * inv2 = ((2 * (m + 1) : ℕ) : ZMod n) := by push_cast [inv2]; ring
      _ = ((n + 1 : ℕ) : ZMod n) := hCast
      _ = (n : ZMod n) + 1 := by push_cast; ring
      _ = 1 := by simp
  let cand : Finset (Finset (ZMod n)) :=
    {{u, v, 2 * v - u}, {u, v, 2 * u - v}, {u, v, inv2 * (u + v)}}
  have hSub : ((cyclicThreeAPFinset n).filter fun T ↦ u ∈ T ∧ v ∈ T) ⊆ cand := by
    intro T hT
    obtain ⟨hTc, hu, hv⟩ := Finset.mem_filter.mp hT
    obtain ⟨w, rfl, hw⟩ := cyclicThreeAP_third_elem hTc huv hu hv
    simp only [cand, Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | rfl | hw2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hEq : w = inv2 * (u + v) := by
        calc w = ((2 : ZMod n) * inv2) * w := by rw [hInv2, one_mul]
          _ = inv2 * (2 * w) := by ring
          _ = inv2 * (u + v) := by rw [hw2]
      rw [hEq]
  exact (Finset.card_le_card hSub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1))

/-- For arbitrary `n ≥ 1`, every pair of distinct elements in `ZMod n` lies in at most `4` cyclic
`3`-term arithmetic progressions (`2 * w = u + v` has at most `2` solutions in `ZMod n`). -/
theorem pairDegree_cyclicThreeAP_le_four {n : ℕ} [NeZero n] (u v : ZMod n) (huv : u ≠ v) :
    ((cyclicThreeAPFinset n).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 4 := by
  let c : ℕ := (u + v).val
  let w₁ : ZMod n := ((c / 2 : ℕ) : ZMod n)
  let w₂ : ZMod n := (((n + c) / 2 : ℕ) : ZMod n)
  let cand : Finset (Finset (ZMod n)) :=
    {{u, v, 2 * v - u}, {u, v, 2 * u - v}, {u, v, w₁}, {u, v, w₂}}
  have hSub : ((cyclicThreeAPFinset n).filter fun T ↦ u ∈ T ∧ v ∈ T) ⊆ cand := by
    intro T hT
    obtain ⟨hTc, hu, hv⟩ := Finset.mem_filter.mp hT
    obtain ⟨w, rfl, hw⟩ := cyclicThreeAP_third_elem hTc huv hu hv
    simp only [cand, Finset.mem_insert, Finset.mem_singleton]
    rcases hw with rfl | rfl | hw2
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · right; right
      have hwCast : ((2 * w.val : ℕ) : ZMod n) = (c : ZMod n) := by
        calc ((2 * w.val : ℕ) : ZMod n) = 2 * (w.val : ZMod n) := by push_cast; ring
          _ = 2 * w := by rw [ZMod.natCast_zmod_val]
          _ = u + v := hw2
          _ = (c : ZMod n) := (ZMod.natCast_zmod_val (u + v)).symm
      have hMod : (2 * w.val) % n = c % n :=
        (ZMod.natCast_eq_natCast_iff' (2 * w.val) c n).mp hwCast
      have hcLt : c < n := ZMod.val_lt (u + v)
      have hwLt : w.val < n := ZMod.val_lt w
      rw [Nat.mod_eq_of_lt hcLt] at hMod
      have hDiv := Nat.div_add_mod (2 * w.val) n
      have hLt2 : (2 * w.val) / n < 2 := Nat.div_lt_of_lt_mul (by omega)
      have hQuot : (2 * w.val) / n = 0 ∨ (2 * w.val) / n = 1 := by
        rcases hq : (2 * w.val) / n with _ | _ | t
        · exact Or.inl rfl
        · exact Or.inr rfl
        · rw [hq] at hLt2; omega
      rcases hQuot with hq0 | hq1
      · left
        rw [hq0, hMod, Nat.mul_zero, Nat.zero_add] at hDiv
        have hwVal : w.val = c / 2 := by omega
        rw [← ZMod.natCast_zmod_val w, hwVal]
      · right
        rw [hq1, hMod, Nat.mul_one] at hDiv
        have hwVal : w.val = (n + c) / 2 := by omega
        rw [← ZMod.natCast_zmod_val w, hwVal]
  exact (Finset.card_le_card hSub).trans
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1))

private lemma breakerWins_floor_sqrt_of_pairDegree {X : Type*} [DecidableEq X] {d₂ : ℕ}
    (hd₂ : 1 ≤ d₂) {B : Finset X} (hB : 1 ≤ B.card) {ℱ : Set (Finset X)}
    {𝒢 : Finset (Finset X)} (hSub : ∀ T ∈ 𝒢, T ⊆ B) (hCard : ∀ T ∈ 𝒢, 3 ≤ T.card)
    (hCov : ℱ ⊆ {D : Finset X | ∃ T ∈ 𝒢, T ⊆ D})
    (hPair : ∀ u v : X, u ≠ v → (𝒢.filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ d₂) :
    1 ≤ Nat.floor (Real.sqrt ((d₂ : ℝ) * (B.card : ℝ))) ∧
      BreakerWinsBiased 1 (Nat.floor (Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)))) B ℱ := by
  let q : ℕ := Nat.floor (Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)))
  have hProd1 : (1 : ℝ) ≤ (d₂ : ℝ) * (B.card : ℝ) := by
    have hdR : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    have hbR : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB
    nlinarith
  have hSqrt1 : ((1 : ℕ) : ℝ) ≤ Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)) := by
    rw [Nat.cast_one, ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hProd1
  have hq1 : 1 ≤ q := Nat.le_floor hSqrt1
  have hLt : Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hSqLt : (d₂ : ℝ) * (B.card : ℝ) < ((q : ℝ) + 1) ^ 2 := by
    have hnn : 0 ≤ Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)) := Real.sqrt_nonneg _
    have hSq : Real.sqrt ((d₂ : ℝ) * (B.card : ℝ)) ^ 2 = (d₂ : ℝ) * (B.card : ℝ) :=
      Real.sq_sqrt (by positivity)
    nlinarith
  have hNatLt : d₂ * B.card < (q + 1) ^ 2 := by exact_mod_cast hSqLt
  exact ⟨hq1, breakerWinsBiased_of_pairDegree_mul_lt_sq_succ hq1 hSub hCard hCov hPair hNatLt⟩

/-- Upper bound `q_c*(n) ≤ √(3 n)` on the cyclic `3`-AP threshold bias for odd `n`. -/
theorem cyclicThreeAPThresholdBias_le_sqrt_three_mul_of_odd {n : ℕ} [NeZero n] (hOdd : Odd n) :
    (cyclicThreeAPThresholdBias n : ℝ) ≤ Real.sqrt (3 * (n : ℝ)) := by
  have hCard : (Finset.univ : Finset (ZMod n)).card = n := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨hq1, hWin⟩ := breakerWins_floor_sqrt_of_pairDegree (d₂ := 3) (by decide)
    (by rw [hCard]; exact NeZero.one_le) (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun _ hT ↦ (card_of_mem_cyclicThreeAPFinset hT).ge)
    (fun _ hD ↦ mem_makerFamily_cyclicThreeAPHypergraph_iff.mp hD)
    (pairDegree_cyclicThreeAP_le_three_of_odd hOdd)
  have hLe := ((Nat.cast_le (α := ℝ)).mpr ((cyclicThreeAPThresholdBias_le_iff hq1).mpr hWin)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))
  simpa [hCard] using hLe

/-- General upper bound `q_c*(n) ≤ 2 √n` on the cyclic `3`-AP threshold bias for all `n ≥ 1`
(including even `n`). -/
theorem cyclicThreeAPThresholdBias_le_two_mul_sqrt (n : ℕ) [NeZero n] :
    (cyclicThreeAPThresholdBias n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hCard : (Finset.univ : Finset (ZMod n)).card = n := by rw [Finset.card_univ, ZMod.card]
  obtain ⟨hq1, hWin⟩ := breakerWins_floor_sqrt_of_pairDegree (d₂ := 4) (by decide)
    (by rw [hCard]; exact NeZero.one_le) (fun _ _ _ _ ↦ Finset.mem_univ _)
    (fun _ hT ↦ (card_of_mem_cyclicThreeAPFinset hT).ge)
    (fun _ hD ↦ mem_makerFamily_cyclicThreeAPHypergraph_iff.mp hD)
    pairDegree_cyclicThreeAP_le_four
  have hLe := ((Nat.cast_le (α := ℝ)).mpr ((cyclicThreeAPThresholdBias_le_iff hq1).mpr hWin)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))
  rw [hCard] at hLe
  push_cast at hLe
  have hSqrt : Real.sqrt (4 * (n : ℝ)) = 2 * Real.sqrt (n : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rwa [hSqrt] at hLe

/-- In `ZMod 8`, the distinct elements `0` and `2` belong to exactly `4` cyclic `3`-term
arithmetic progressions (`{0, 1, 2}`, `{0, 2, 4}`, `{0, 2, 5}`, and `{0, 2, 6}`), showing that the
oddness hypothesis in `pairDegree_cyclicThreeAP_le_three_of_odd` cannot be omitted. -/
theorem cyclicThreeAP_pairDegree_eight_eq_four :
    ((cyclicThreeAPFinset 8).filter fun T ↦ (0 : ZMod 8) ∈ T ∧ (2 : ZMod 8) ∈ T).card = 4 := by
  refine le_antisymm (pairDegree_cyclicThreeAP_le_four 0 2 (by decide)) ?_
  let fourSet : Finset (Finset (ZMod 8)) := {{0, 1, 2}, {0, 2, 4}, {0, 5, 2}, {6, 0, 2}}
  have hSub : fourSet ⊆ (cyclicThreeAPFinset 8).filter
      fun T ↦ (0 : ZMod 8) ∈ T ∧ (2 : ZMod 8) ∈ T := by
    intro T hT
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hT
    rw [Finset.mem_filter, mem_cyclicThreeAPFinset_iff]
    rcases hT with rfl | rfl | rfl | rfl
    · exact ⟨⟨by decide, 0, 1, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨by decide, 0, 2, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨by decide, 0, 5, by decide⟩, by decide, by decide⟩
    · exact ⟨⟨by decide, 6, 2, by decide⟩, by decide, by decide⟩
  have hCard4 : fourSet.card = 4 := by decide
  exact hCard4 ▸ Finset.card_le_card hSub

/-! ### 2. General `k`-AP Game Lower Bound and Unadjusted Counterexample -/

/-- Every pair of distinct integers lies in at most `k.choose 2` progressions in
`Finset.arithProgs n k`. -/
theorem pairDegree_arithProgs_le {n k : ℕ} {u v : ℕ} (huv : u ≠ v) :
    ((Finset.arithProgs n k).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ k.choose 2 := by
  suffices hLt : ∀ {x y : ℕ}, x < y →
      ((Finset.arithProgs n k).filter fun T ↦ x ∈ T ∧ y ∈ T).card ≤ k.choose 2 by
    rcases lt_or_gt_of_ne huv with hxy | hyx
    · exact hLt hxy
    · have hSymm : ((Finset.arithProgs n k).filter fun T ↦ u ∈ T ∧ v ∈ T) =
          ((Finset.arithProgs n k).filter fun T ↦ v ∈ T ∧ u ∈ T) := by
        ext T; simp only [Finset.mem_filter]; tauto
      rw [hSymm]
      exact hLt hyx
  intro x y hxy
  let pairs : Finset (Finset ℕ) := (Finset.range k).powersetCard 2
  let recover : Finset ℕ → Finset ℕ := fun P ↦
    if hP : P.Nonempty then
      let i := P.min' hP
      let j := P.max' hP
      let d := (y - x) / (j - i)
      Finset.arithProg (x - i * d) d k
    else ∅
  have hSub : ((Finset.arithProgs n k).filter fun T ↦ x ∈ T ∧ y ∈ T) ⊆ pairs.image recover := by
    intro T hT
    obtain ⟨hTa, hxT, hyT⟩ := Finset.mem_filter.mp hT
    obtain ⟨_, a, d, _, _, _, rfl⟩ := Finset.mem_arithProgs.mp hTa
    obtain ⟨i, hi, rfl⟩ := Finset.mem_arithProg.mp hxT
    obtain ⟨j, hj, hyEq⟩ := Finset.mem_arithProg.mp hyT
    have hij : i < j := by
      by_contra hNotLt
      have hle : j * d ≤ i * d := Nat.mul_le_mul_right d (by omega)
      omega
    let P : Finset ℕ := {i, j}
    have hPmem : P ∈ pairs := by
      rw [Finset.mem_powersetCard]
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Finset.mem_range.mpr hi
        · exact Finset.mem_range.mpr ((Finset.mem_singleton.mp ht') ▸ hj)
      · rw [Finset.card_insert_of_notMem (by simp [hij.ne]), Finset.card_singleton]
    refine Finset.mem_image.mpr ⟨P, hPmem, ?_⟩
    have hPne : P.Nonempty := ⟨i, by simp [P]⟩
    have hMin : P.min' hPne = i := by
      refine le_antisymm (Finset.min'_le P i (by simp [P])) (Finset.le_min' P hPne i fun t ht ↦ ?_)
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact le_rfl
      · have := Finset.mem_singleton.mp ht'; omega
    have hMax : P.max' hPne = j := by
      refine le_antisymm (Finset.max'_le P hPne j fun t ht ↦ ?_) (Finset.le_max' P j (by simp [P]))
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · omega
      · have := Finset.mem_singleton.mp ht'; omega
    have hdRec : (y - (a + i * d)) / (j - i) = d := by
      have hDiff : y - (a + i * d) = (j - i) * d := by
        rw [hyEq, Nat.sub_mul]
        have : i * d ≤ j * d := Nat.mul_le_mul_right d hij.le
        omega
      rw [hDiff, Nat.mul_div_right d (by omega)]
    have haRec : a + i * d - i * d = a := Nat.add_sub_cancel _ _
    simp only [recover, hPne, ↓reduceDIte, hMin, hMax, hdRec, haRec]
  calc ((Finset.arithProgs n k).filter fun T ↦ x ∈ T ∧ y ∈ T).card
      ≤ (pairs.image recover).card := Finset.card_le_card hSub
    _ ≤ pairs.card := Finset.card_image_le
    _ = k.choose 2 := by simp [pairs]

private lemma arithProg_inj_of_two_le {a₁ d₁ a₂ d₂ k : ℕ} (hk : 2 ≤ k)
    (hEq : Finset.arithProg a₁ d₁ k = Finset.arithProg a₂ d₂ k) :
    a₁ = a₂ ∧ d₁ = d₂ := by
  have ha₁Mem : a₁ ∈ Finset.arithProg a₂ d₂ k :=
    hEq ▸ Finset.mem_arithProg.mpr ⟨0, by omega, by simp⟩
  have ha₂Mem : a₂ ∈ Finset.arithProg a₁ d₁ k :=
    hEq.symm ▸ Finset.mem_arithProg.mpr ⟨0, by omega, by simp⟩
  obtain ⟨t₁, _, ht₁⟩ := Finset.mem_arithProg.mp ha₁Mem
  obtain ⟨t₂, _, ht₂⟩ := Finset.mem_arithProg.mp ha₂Mem
  have haEq : a₁ = a₂ := by omega
  subst haEq
  have hLast₁ : a₁ + (k - 1) * d₁ ∈ Finset.arithProg a₁ d₂ k :=
    hEq ▸ Finset.mem_arithProg.mpr ⟨k - 1, by omega, rfl⟩
  have hLast₂ : a₁ + (k - 1) * d₂ ∈ Finset.arithProg a₁ d₁ k :=
    hEq.symm ▸ Finset.mem_arithProg.mpr ⟨k - 1, by omega, rfl⟩
  obtain ⟨s₁, hs₁, hs₁Eq⟩ := Finset.mem_arithProg.mp hLast₁
  obtain ⟨s₂, hs₂, hs₂Eq⟩ := Finset.mem_arithProg.mp hLast₂
  have hLe₁ : (k - 1) * d₁ ≤ (k - 1) * d₂ := by
    have : s₁ * d₂ ≤ (k - 1) * d₂ := Nat.mul_le_mul_right d₂ (by omega)
    omega
  have hLe₂ : (k - 1) * d₂ ≤ (k - 1) * d₁ := by
    have : s₂ * d₁ ≤ (k - 1) * d₁ := Nat.mul_le_mul_right d₁ (by omega)
    omega
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (le_antisymm hLe₁ hLe₂)⟩

/-- Exact cardinality of `Finset.arithProgs n k` for `2 ≤ k`: summing `n - (k - 1) * d` over common
differences `1 ≤ d ≤ (n - 1) / (k - 1)`. -/
theorem card_arithProgs {n k : ℕ} (hk : 2 ≤ k) :
    (Finset.arithProgs n k).card =
      ∑ d ∈ Finset.Icc 1 ((n - 1) / (k - 1)), (n - (k - 1) * d) := by
  let M := (n - 1) / (k - 1)
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p ↦ p.1 + (k - 1) * p.2 ≤ n
  have hk0 : k ≠ 0 := by omega
  have hDef : Finset.arithProgs n k = P.image (fun p ↦ Finset.arithProg p.1 p.2 k) := by
    rw [Finset.arithProgs_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
  have hInj : Set.InjOn (fun p : ℕ × ℕ ↦ Finset.arithProg p.1 p.2 k) (P : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, d₁⟩ _ ⟨a₂, d₂⟩ _ hEq
    obtain ⟨rfl, rfl⟩ := arithProg_inj_of_two_le hk hEq
    rfl
  rw [hDef, Finset.card_image_of_injOn hInj]
  let fiber : ℕ → Finset (ℕ × ℕ) := fun d ↦
    (Finset.Icc 1 (n - (k - 1) * d)).image fun a ↦ (a, d)
  have hBiu : P = (Finset.Icc 1 M).biUnion fiber := by
    ext ⟨a, d⟩
    simp only [P, fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨ha1, _⟩, ⟨hd1, _⟩⟩, hhi⟩
      have hdM : d ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; omega)
      exact ⟨d, ⟨hd1, hdM⟩, a, ⟨ha1, by omega⟩, rfl, rfl⟩
    · rintro ⟨d', ⟨hd1, hdM⟩, a', ⟨ha1, hahi⟩, rfl, rfl⟩
      have hMulLe : (k - 1) * d' ≤ n - 1 := by
        have := Nat.mul_div_le (n - 1) (k - 1)
        have h1 : (k - 1) * d' ≤ (k - 1) * M := Nat.mul_le_mul_left (k - 1) hdM
        omega
      have hd'Le : d' ≤ (k - 1) * d' := Nat.le_mul_of_pos_left d' (by omega)
      exact ⟨⟨⟨ha1, by omega⟩, ⟨hd1, by omega⟩⟩, by omega⟩
  have hDisj : (Finset.Icc 1 M : Set ℕ).PairwiseDisjoint fiber := by
    intro d₁ _ d₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp₂
    exact (Prod.mk.inj hEq).2.symm
  rw [hBiu, Finset.card_biUnion hDisj]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1, Nat.card_Icc]
  omega

private lemma two_mul_sum_Icc_one (M : ℕ) :
    2 * (∑ d ∈ Finset.Icc 1 M, d) = M * (M + 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hIns : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIns, Finset.sum_insert (by simp), Nat.mul_add]
    linarith

private lemma quadratic_le_card_arithProgs {n k : ℕ} (hk : 2 ≤ k) :
    (n : ℝ) ^ 2 - ((k : ℝ) - 1) * (n : ℝ) ≤
      2 * ((k : ℝ) - 1) * ((Finset.arithProgs n k).card : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [card_arithProgs hk]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  let M := (n - 1) / (k - 1)
  let r := (n - 1) % (k - 1)
  have hDivMod : (k - 1) * M + r = n - 1 := Nat.div_add_mod (n - 1) (k - 1)
  have hrLt : r < k - 1 := Nat.mod_lt (n - 1) (by omega)
  have hSumEq : (∑ d ∈ Finset.Icc 1 M, (n - (k - 1) * d)) +
      (k - 1) * (∑ d ∈ Finset.Icc 1 M, d) = M * n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hCong : ∀ d ∈ Finset.Icc 1 M, n - (k - 1) * d + (k - 1) * d = n := fun d hd ↦ by
      have hle : (k - 1) * d ≤ (k - 1) * M := Nat.mul_le_mul_left (k - 1) (Finset.mem_Icc.mp hd).2
      omega
    rw [Finset.sum_congr rfl hCong, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  have hCard2 : 2 * (Finset.arithProgs n k).card + (k - 1) * (M * (M + 1)) = 2 * M * n := by
    rw [card_arithProgs hk, ← two_mul_sum_Icc_one M]
    linarith [hSumEq]
  have hkCast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hR : (2 : ℝ) * ((Finset.arithProgs n k).card : ℝ) +
      ((k : ℝ) - 1) * ((M : ℝ) * ((M : ℝ) + 1)) = 2 * (M : ℝ) * (n : ℝ) := by
    have h0 : (2 : ℝ) * ((Finset.arithProgs n k).card : ℝ) +
        ((k - 1 : ℕ) : ℝ) * ((M : ℝ) * ((M : ℝ) + 1)) = 2 * (M : ℝ) * (n : ℝ) := by
      exact_mod_cast hCard2
    rwa [hkCast] at h0
  let L : ℝ := ((k : ℝ) - 1) * (M : ℝ)
  let s : ℝ := 1 + (r : ℝ)
  have hL : L = (n : ℝ) - s := by
    have hN : ((k - 1 : ℕ) : ℝ) * (M : ℝ) + (r : ℝ) + 1 = (n : ℝ) := by
      have : (k - 1) * M + r + 1 = n := by omega
      exact_mod_cast this
    rw [hkCast] at hN
    dsimp [L, s]; linarith
  have hsLe : s ≤ (k : ℝ) - 1 := by
    have hRle : (r : ℝ) + 1 ≤ ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show r + 1 ≤ k - 1 by omega)
    rw [hkCast] at hRle
    dsimp [s]; linarith
  have hAlg : 2 * ((k : ℝ) - 1) * ((Finset.arithProgs n k).card : ℝ) -
      ((n : ℝ) ^ 2 - ((k : ℝ) - 1) * (n : ℝ)) = s * ((k : ℝ) - 1 - s) := by
    have h1 : 2 * ((k : ℝ) - 1) * ((Finset.arithProgs n k).card : ℝ) =
        2 * L * (n : ℝ) - L * (L + ((k : ℝ) - 1)) := by
      dsimp [L]
      linear_combination ((k : ℝ) - 1) * hR
    rw [h1, hL]
    ring
  have hNonneg : 0 ≤ s * ((k : ℝ) - 1 - s) := mul_nonneg (by dsimp [s]; positivity) (by linarith)
  linarith

private lemma kAPThresholdBias_lower_explicit {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    (((n : ℝ) - ((k : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) ^ (1 / ((k : ℝ) - 1)) - 1 ≤
      (kAPThresholdBias k n : ℝ) := by
  let q := kAPThresholdBias k n
  let d₂ := k.choose 2
  have hq1 : 1 ≤ q := one_le_kAPThresholdBias hk n
  have hd₂Pos : 1 ≤ d₂ := Nat.choose_pos hk
  have hd₂Cast : (d₂ : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hChoose : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
    have h0 : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * (((k - 1 : ℕ) : ℝ)) := by
      exact_mod_cast hChoose
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h0
    dsimp [d₂]; linarith
  have hNotWin : ¬ MakerWinsBiased 1 q (board n) (kAPHypergraph k n).makerFamily :=
    breakerWinsBiased_iff_not_makerWinsBiased.mp (breakerWins_kAPThresholdBias hk n)
  have hBound : ((Finset.arithProgs n k).card : ℝ) ≤
      (d₂ : ℝ) * (n : ℝ) * ((q : ℝ) + 1) ^ (k - 1) := by
    by_contra hGt
    push Not at hGt
    apply hNotWin
    refine makerWinsBiased_of_pairDegree (k := k) (d₂ := d₂) hq1
      (fun T hT ↦ board_def n ▸ Finset.subset_Icc_of_mem_arithProgs hT)
      (fun T hT ↦ Finset.card_mem_arithProgs hT)
      (fun _ ⟨T, hT, hTD⟩ ↦ mem_makerFamily_kAPHypergraph_iff.mpr ⟨T, hT, hTD⟩)
      (fun _ _ huv ↦ pairDegree_arithProgs_le huv) ?_
    rw [card_board]
    have hPowEq : ((q : ℝ) + 1) ^ (k - 1) * ((q : ℝ) + 1) ^ 3 =
        ((q : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hqSqLt : (q : ℝ) ^ 2 < ((q : ℝ) + 1) ^ 2 := by nlinarith
    have hdnPos : 0 < (d₂ : ℝ) * (n : ℝ) := by
      have : 1 ≤ n := by omega
      positivity
    have hStep1 : (d₂ : ℝ) * (n : ℝ) * (q : ℝ) ^ 2 * ((q : ℝ) + 1) ^ k <
        (d₂ : ℝ) * (n : ℝ) * ((q : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ^ k :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hqSqLt hdnPos) (by positivity)
    have hStep2 : (d₂ : ℝ) * (n : ℝ) * ((q : ℝ) + 1) ^ (k - 1) * ((q : ℝ) + 1) ^ 3 <
        ((Finset.arithProgs n k).card : ℝ) * ((q : ℝ) + 1) ^ 3 :=
      mul_lt_mul_of_pos_right hGt (by positivity)
    linarith [
      show (d₂ : ℝ) * (n : ℝ) * ((q : ℝ) + 1) ^ 2 * ((q : ℝ) + 1) ^ k =
        (d₂ : ℝ) * (n : ℝ) * ((q : ℝ) + 1) ^ (k - 1) * ((q : ℝ) + 1) ^ 3 by
        linear_combination (d₂ : ℝ) * (n : ℝ) * hPowEq.symm]
  have hk1Pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by omega
    positivity
  have hQuad := quadratic_le_card_arithProgs (n := n) hk
  have hMulIneq : (n : ℝ) * ((n : ℝ) - ((k : ℝ) - 1)) ≤
      (k : ℝ) * ((k : ℝ) - 1) ^ 2 * (n : ℝ) * ((q : ℝ) + 1) ^ (k - 1) := by
    have h1 := mul_le_mul_of_nonneg_left hBound (by positivity : 0 ≤ 2 * ((k : ℝ) - 1))
    rw [hd₂Cast] at h1
    nlinarith [hQuad, h1]
  have hDivIneq : ((n : ℝ) - ((k : ℝ) - 1)) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2) ≤
      ((q : ℝ) + 1) ^ (k - 1) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hMulIneq, hnPos]
  have hSubNonneg : 0 ≤ (n : ℝ) - ((k : ℝ) - 1) := by
    have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hRpow := Real.rpow_le_rpow (div_nonneg hSubNonneg (by positivity)) hDivIneq (by positivity)
    (z := 1 / ((k : ℝ) - 1))
  have hRhs : (((q : ℝ) + 1) ^ (k - 1)) ^ (1 / ((k : ℝ) - 1)) = (q : ℝ) + 1 := by
    rw [← Real.rpow_natCast ((q : ℝ) + 1) (k - 1), ← Real.rpow_mul (by positivity)]
    have hkCast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hkCast, mul_one_div_cancel hk1Pos.ne', Real.rpow_one]
  rw [hRhs] at hRpow
  linarith

/-- Asymptotic Beck lower bound on the threshold bias of the `k`-AP game (`2 ≤ k`):
`q_k*(n) ≥ (1 + o(1)) (n / (k (k - 1)^2))^(1 / (k - 1))`. -/
theorem kAPThresholdBias_lower_asymptotic {k : ℕ} (hk : 2 ≤ k) :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ,
        (1 + o n) * ((n : ℝ) / ((k : ℝ) * ((k : ℝ) - 1) ^ 2)) ^ (1 / ((k : ℝ) - 1)) ≤
          (kAPThresholdBias k n : ℝ) := by
  let p : ℝ := 1 / ((k : ℝ) - 1)
  let c : ℝ := (k : ℝ) * ((k : ℝ) - 1) ^ 2
  let g : ℕ → ℝ := fun n ↦ ((n : ℝ) / c) ^ p
  let err : ℕ → ℝ := fun n ↦ (1 - ((k : ℝ) - 1) / (n : ℝ)) ^ p - 1 - (g n)⁻¹
  let o : ℕ → ℝ := fun n ↦ if n < k then -1 else err n
  have hk1Pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpPos : 0 < p := div_pos one_pos hk1Pos
  have hcPos : 0 < c := by dsimp [c]; positivity
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · rw [Pi.one_def, Asymptotics.isLittleO_one_iff ℝ]
    have hDiv0 : Filter.Tendsto (fun n : ℕ ↦ ((k : ℝ) - 1) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hBase1 : Filter.Tendsto (fun n : ℕ ↦ 1 - ((k : ℝ) - 1) / (n : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hDiv0
    have hRpow1 : Filter.Tendsto (fun n : ℕ ↦ (1 - ((k : ℝ) - 1) / (n : ℝ)) ^ p)
        Filter.atTop (nhds 1) := by
      have hCont := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at hCont
      exact hCont.comp hBase1
    have hgTop : Filter.Tendsto g Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hpPos).comp
        (Filter.Tendsto.atTop_div_const hcPos tendsto_natCast_atTop_atTop)
    have hInv0 : Filter.Tendsto (fun n : ℕ ↦ (g n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hgTop
    have hErr0 : Filter.Tendsto err Filter.atTop (nhds 0) := by
      simpa [err] using (hRpow1.sub (tendsto_const_nhds (x := (1 : ℝ)))).sub hInv0
    refine hErr0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hn)).symm
  · simp only [o]
    split_ifs with hnk
    · norm_num
    · have hn : k ≤ n := Nat.not_lt.mp hnk
      have hnPos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := by omega
        positivity
      have hgPos : 0 < g n := Real.rpow_pos_of_pos (div_pos hnPos hcPos) p
      have h1SubNonneg : 0 ≤ 1 - ((k : ℝ) - 1) / (n : ℝ) := by
        have : (k : ℝ) - 1 ≤ (n : ℝ) := by
          have : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        exact sub_nonneg.mpr ((div_le_one hnPos).mpr this)
      have hEq : (1 + err n) * g n = (((n : ℝ) - ((k : ℝ) - 1)) / c) ^ p - 1 := by
        dsimp only [err]
        have hAdd : 1 + ((1 - ((k : ℝ) - 1) / (n : ℝ)) ^ p - 1 - (g n)⁻¹) =
            (1 - ((k : ℝ) - 1) / (n : ℝ)) ^ p - (g n)⁻¹ := by ring
        rw [hAdd, sub_mul, inv_mul_cancel₀ hgPos.ne', ← Real.mul_rpow h1SubNonneg (by positivity)]
        congr 2
        field_simp
      dsimp only [g, c, p] at hEq
      rw [hEq]
      exact kAPThresholdBias_lower_explicit hk hn

private lemma kAPThresholdBias_le_of_card_lt {k n q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q)
    (hLt : (Finset.arithProgs n k).card < (q + 1) ^ (k - 1)) :
    kAPThresholdBias k n ≤ q := by
  refine (kAPThresholdBias_le_iff hk hq).mpr ?_
  refine breakerWinsBiased_of_sum_lt (𝒢 := Finset.arithProgs n k)
    (fun _ hD ↦ mem_makerFamily_kAPHypergraph_iff.mp hD) ?_
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [Finset.card_mem_arithProgs hT],
    Finset.sum_const, nsmul_eq_mul]
  have hq1Pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hInvPos : (0 : ℝ) < (((q : ℝ) + 1)⁻¹) ^ k := by positivity
  have hCastLt : ((Finset.arithProgs n k).card : ℝ) < ((q : ℝ) + 1) ^ (k - 1) := by
    exact_mod_cast hLt
  have hPowCancel : ((q : ℝ) + 1) ^ (k - 1) * (((q : ℝ) + 1)⁻¹) ^ k = ((q : ℝ) + 1)⁻¹ := by
    conv_lhs => arg 2; rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hq1Pos.ne', one_pow, one_mul]
  calc ((Finset.arithProgs n k).card : ℝ) * (((q : ℝ) + 1)⁻¹) ^ k
      < ((q : ℝ) + 1) ^ (k - 1) * (((q : ℝ) + 1)⁻¹) ^ k := mul_lt_mul_of_pos_right hCastLt hInvPos
    _ = ((q : ℝ) + 1)⁻¹ := hPowCancel

private lemma card_arithProgs_le_mul {n k : ℕ} (hk : 2 ≤ k) :
    (Finset.arithProgs n k).card ≤ ((n - 1) / (k - 1)) * n := by
  rw [card_arithProgs hk]
  calc ∑ d ∈ Finset.Icc 1 ((n - 1) / (k - 1)), (n - (k - 1) * d)
      ≤ ∑ _d ∈ Finset.Icc 1 ((n - 1) / (k - 1)), n := Finset.sum_le_sum fun _ _ ↦ Nat.sub_le _ _
    _ = ((n - 1) / (k - 1)) * n := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

/-- Concrete counterexample at `(k, n) = (24, 12697)` showing that the unadjusted inequality
`q_k*(n) ≥ (n / (k (k - 1)^2))^(1 / (k - 1))` fails without the `(1 + o(1))` asymptotic factor:
by the Erdős–Selfridge criterion Breaker wins at bias `q = 1`, so `kAPThresholdBias 24 12697 = 1`,
whereas `(12697 / (24 * 23^2))^(1 / 23) = (12697 / 12696)^(1 / 23) > 1`. -/
theorem kAPThresholdBias_counterexample_unadjusted :
    kAPThresholdBias 24 12697 = 1 ∧
      (kAPThresholdBias 24 12697 : ℝ) <
        ((12697 : ℝ) / ((24 : ℝ) * (23 : ℝ) ^ 2)) ^ (1 / (23 : ℝ)) := by
  have hCardLt : (Finset.arithProgs 12697 24).card < (1 + 1) ^ (24 - 1) :=
    (card_arithProgs_le_mul (n := 12697) (k := 24) (by decide)).trans_lt (by norm_num)
  have hEq1 : kAPThresholdBias 24 12697 = 1 :=
    le_antisymm (kAPThresholdBias_le_of_card_lt (by decide) le_rfl hCardLt)
      (one_le_kAPThresholdBias (by decide) 12697)
  refine ⟨hEq1, ?_⟩
  rw [hEq1, Nat.cast_one]
  exact Real.one_lt_rpow (by norm_num) (by norm_num)

/-! ### 3. The Schur Game on `[n]` -/

/-- Every pair of distinct integers lies in at most `2` Schur triples in `[n]`. -/
theorem pairDegree_schurTriples_le_two {n u v : ℕ} (huv : u ≠ v) :
    ((schurTriples n).filter fun T ↦ u ∈ T ∧ v ∈ T).card ≤ 2 := by
  suffices hLt : ∀ {x y : ℕ}, x < y →
      ((schurTriples n).filter fun T ↦ x ∈ T ∧ y ∈ T).card ≤ 2 by
    rcases lt_or_gt_of_ne huv with hxy | hyx
    · exact hLt hxy
    · have hSymm : ((schurTriples n).filter fun T ↦ u ∈ T ∧ v ∈ T) =
          ((schurTriples n).filter fun T ↦ v ∈ T ∧ u ∈ T) := by
        ext T; simp only [Finset.mem_filter]; tauto
      rw [hSymm]
      exact hLt hyx
  intro x y hxy
  let cand : Finset (Finset ℕ) := {{x, y, y - x}, {x, y, x + y}}
  have hSub : ((schurTriples n).filter fun T ↦ x ∈ T ∧ y ∈ T) ⊆ cand := by
    intro T hT
    obtain ⟨hTs, hxT, hyT⟩ := Finset.mem_filter.mp hT
    obtain ⟨a, b, c, haB, hbB, _, _, _, _, habc, rfl⟩ := mem_schurTriples_iff.mp hTs
    have ha1 : 1 ≤ a := (mem_board_iff.mp haB).1
    have hb1 : 1 ≤ b := (mem_board_iff.mp hbB).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT hyT
    simp only [cand, Finset.mem_insert, Finset.mem_singleton]
    rcases hxT with hxa | hxb | hxc <;> rcases hyT with hya | hyb | hyc
    · omega
    · right
      rw [← habc, ← hxa, ← hyb]
    · left
      have hbEq : y - x = b := by omega
      rw [← hxa, ← hyc, hbEq]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · right
      rw [← habc, ← hxb, ← hya, Nat.add_comm y x]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · omega
    · left
      have haEq : y - x = a := by omega
      rw [← hxb, ← hyc, haEq]
      ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    · omega
    · omega
    · omega
  exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans (by simp))

/-- Upper bound `q_s*(n) ≤ √(2 n)` on the threshold bias of the Schur game for `1 ≤ n`. -/
theorem schurThresholdBias_le_sqrt_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (schurThresholdBias n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
  obtain ⟨hq1, hWin⟩ := breakerWins_floor_sqrt_of_pairDegree (d₂ := 2) (by decide)
    ((card_board n).symm ▸ hn)
    (fun _ hT ↦ subset_board_of_mem_schurTriples hT)
    (fun _ hT ↦ (card_of_mem_schurTriples hT).ge)
    (fun _ hD ↦ mem_makerFamily_schurHypergraph_iff.mp hD)
    (fun _ _ huv ↦ pairDegree_schurTriples_le_two huv)
  have hLe := ((Nat.cast_le (α := ℝ)).mpr ((schurThresholdBias_le_iff hq1).mpr hWin)).trans
    (Nat.floor_le (Real.sqrt_nonneg _))
  simpa [card_board] using hLe

/-- Exact cardinality of `schurTriples n`: `((n - 1) / 2) * (n - 1 - (n - 1) / 2)`. -/
theorem card_schurTriples (n : ℕ) :
    (schurTriples n).card = ((n - 1) / 2) * (n - 1 - (n - 1) / 2) := by
  let m := (n - 1) / 2
  let pairs : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 m).biUnion fun a ↦ (Finset.Icc (a + 1) (n - a)).image fun b ↦ (a, b)
  let mkTriple : ℕ × ℕ → Finset ℕ := fun p ↦ {p.1, p.2, p.1 + p.2}
  have hImg : pairs.image mkTriple = schurTriples n := by
    ext T
    simp only [pairs, mkTriple, Finset.mem_image, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨a, ⟨ha1, ham⟩, b, ⟨hba, hbn⟩, habEq⟩, rfl⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj habEq
      have h2a : 2 * a ≤ n - 1 := (Nat.mul_le_mul_left 2 ham).trans (Nat.mul_div_le (n - 1) 2)
      exact mem_schurTriples_iff.mpr ⟨a, b, a + b,
        mem_board_iff.mpr ⟨ha1, by omega⟩, mem_board_iff.mpr ⟨by omega, by omega⟩,
        mem_board_iff.mpr ⟨by omega, by omega⟩, by omega, by omega, by omega, rfl, rfl⟩
    · intro hT
      obtain ⟨a, b, c, haB, hbB, hcB, hab, _, _, habc, rfl⟩ := mem_schurTriples_iff.mp hT
      obtain ⟨ha1, _⟩ := mem_board_iff.mp haB
      obtain ⟨hb1, _⟩ := mem_board_iff.mp hbB
      obtain ⟨_, hcn⟩ := mem_board_iff.mp hcB
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have ham : a ≤ m := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        exact ⟨(a, b), ⟨a, ⟨ha1, ham⟩, b, ⟨by omega, by omega⟩, rfl⟩, by rw [habc]⟩
      · have hbm : b ≤ m := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
        refine ⟨(b, a), ⟨b, ⟨hb1, hbm⟩, a, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        dsimp only
        rw [Nat.add_comm b a, habc]
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hInj : Set.InjOn mkTriple (pairs : Set (ℕ × ℕ)) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ hEq
    simp only [pairs, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image] at h₁ h₂
    obtain ⟨a₁, ⟨ha₁, _⟩, b₁, ⟨hb₁, _⟩, heq₁⟩ := h₁
    obtain ⟨a₂, ⟨ha₂, _⟩, b₂, ⟨hb₂, _⟩, heq₂⟩ := h₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq₂
    dsimp only [mkTriple] at hEq
    have hMemA₁ : a₁ ∈ ({a₂, b₂, a₂ + b₂} : Finset ℕ) := by rw [← hEq]; simp
    have hMemA₂ : a₂ ∈ ({a₁, b₁, a₁ + b₁} : Finset ℕ) := by rw [hEq]; simp
    have hMemC₁ : a₁ + b₁ ∈ ({a₂, b₂, a₂ + b₂} : Finset ℕ) := by rw [← hEq]; simp
    have hMemC₂ : a₂ + b₂ ∈ ({a₁, b₁, a₁ + b₁} : Finset ℕ) := by rw [hEq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hMemA₁ hMemA₂ hMemC₁ hMemC₂
    ext <;> omega
  rw [← hImg, Finset.card_image_of_injOn hInj]
  have hDisj : (Finset.Icc 1 m : Set ℕ).PairwiseDisjoint
      (fun a ↦ (Finset.Icc (a + 1) (n - a)).image fun b ↦ (a, b)) := by
    intro a₁ _ a₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hne ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp₂
    exact (Prod.mk.inj hEq).1.symm
  rw [Finset.card_biUnion hDisj]
  have hCardFib : ∀ a ∈ Finset.Icc 1 m,
      ((Finset.Icc (a + 1) (n - a)).image fun b ↦ (a, b)).card = n - 2 * a := fun a ha ↦ by
    have h2a : 2 * a ≤ n - 1 :=
      (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp ha).2).trans (Nat.mul_div_le (n - 1) 2)
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hCardFib]
  have hSumAdd : (∑ a ∈ Finset.Icc 1 m, (n - 2 * a)) + 2 * (∑ a ∈ Finset.Icc 1 m, a) =
      m * n := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hCong : ∀ a ∈ Finset.Icc 1 m, n - 2 * a + 2 * a = n := fun a ha ↦ by
      have h2a : 2 * a ≤ n - 1 :=
        (Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp ha).2).trans (Nat.mul_div_le (n - 1) 2)
      omega
    rw [Finset.sum_congr rfl hCong, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
  rw [two_mul_sum_Icc_one m] at hSumAdd
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [m]
  · have h2m : 2 * m ≤ n - 1 := Nat.mul_div_le (n - 1) 2
    have hRhs : m * (n - 1 - m) + m * (m + 1) = m * n := by
      have : n - 1 - m + (m + 1) = n := by omega
      calc m * (n - 1 - m) + m * (m + 1) = m * (n - 1 - m + (m + 1)) := (Nat.mul_add _ _ _).symm
        _ = m * n := by rw [this]
    exact Nat.add_right_cancel (hSumAdd.trans hRhs.symm)

private lemma sq_le_four_mul_card_schurTriples_add (n : ℕ) :
    n ^ 2 ≤ 4 * (schurTriples n).card + 2 * n := by
  rw [card_schurTriples]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · let m := (n - 1) / 2
    let r := (n - 1) % 2
    have hDiv : 2 * m + r = n - 1 := Nat.div_add_mod (n - 1) 2
    have hr : r = 0 ∨ r = 1 := by
      have := Nat.mod_lt (n - 1) (by decide : 0 < 2)
      omega
    rcases hr with hr0 | hr1
    · have hnEq : n = 2 * m + 1 := by omega
      have hSub : n - 1 - m = m := by omega
      change n ^ 2 ≤ 4 * (m * (n - 1 - m)) + 2 * n
      rw [hSub, hnEq]; nlinarith
    · have hnEq : n = 2 * m + 2 := by omega
      have hSub : n - 1 - m = m + 1 := by omega
      change n ^ 2 ≤ 4 * (m * (n - 1 - m)) + 2 * n
      rw [hSub, hnEq]; nlinarith

/-- Quadratic lower bound `(n - 2) * (n - 4) ≤ 4 * (schurTriples n).card` on the number of Schur
triples in `[n]`. -/
theorem four_mul_card_schurTriples_ge (n : ℕ) :
    (n - 2) * (n - 4) ≤ 4 * (schurTriples n).card := by
  by_cases hn : n ≤ 4
  · simp [show n - 4 = 0 by omega]
  · have hSq := sq_le_four_mul_card_schurTriples_add n
    have hProd : (n - 2) * (n - 4) + 2 * n ≤ n ^ 2 := by
      have hn4 : 4 ≤ n := by omega
      zify [hn4, (by omega : 2 ≤ n)]
      nlinarith
    omega

/-- Asymptotic Beck lower bound on the threshold bias of the Schur game:
`q_s*(n) ≥ (1 + o(1)) √(n / 8)`. -/
theorem schurThresholdBias_lower_asymptotic :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧
      ∀ n : ℕ, (1 + o n) * Real.sqrt ((n : ℝ) / 8) ≤ (schurThresholdBias n : ℝ) := by
  let o : ℕ → ℝ := fun n ↦ if n < 2 then -1 else Real.sqrt (1 - 2 / (n : ℝ)) - 1
  refine ⟨o, ?_, fun n ↦ ?_⟩
  · rw [Pi.one_def, Asymptotics.isLittleO_one_iff ℝ]
    have hDiv0 : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hSub1 : Filter.Tendsto (fun n : ℕ ↦ 1 - (2 : ℝ) / (n : ℝ)) Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hDiv0
    have hSqrt1 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (2 : ℝ) / (n : ℝ)))
        Filter.atTop (nhds 1) := by
      have h := (Real.continuous_sqrt.continuousAt (x := 1)).tendsto.comp hSub1
      rwa [Real.sqrt_one] at h
    have hErr0 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (2 : ℝ) / (n : ℝ)) - 1)
        Filter.atTop (nhds 0) := by
      simpa using hSqrt1.sub (tendsto_const_nhds (x := (1 : ℝ)))
    refine hErr0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    exact (ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hn)).symm
  · simp only [o]
    split_ifs with hn2
    · norm_num
    · have hnGe : 2 ≤ n := Nat.not_lt.mp hn2
      have hnPos : (0 : ℝ) < (n : ℝ) := by positivity
      let q := schurThresholdBias n
      have hq1 : 1 ≤ q := one_le_schurThresholdBias n
      have hNotWin : ¬ MakerWinsBiased 1 q (board n) (schurHypergraph n).makerFamily :=
        breakerWinsBiased_iff_not_makerWinsBiased.mp ((schurThresholdBias_le_iff hq1).mp le_rfl)
      have hCardLe : ((schurTriples n).card : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) ^ 2 := by
        by_contra hGt
        push Not at hGt
        apply hNotWin
        refine makerWinsBiased_of_pairDegree (k := 3) (d₂ := 2) hq1
          (fun _ hT ↦ subset_board_of_mem_schurTriples hT)
          (fun _ hT ↦ card_of_mem_schurTriples hT)
          (fun _ ⟨T, hT, hTD⟩ ↦ mem_makerFamily_schurHypergraph_iff.mpr ⟨T, hT, hTD⟩)
          (fun _ _ huv ↦ pairDegree_schurTriples_le_two huv) ?_
        rw [card_board]
        push_cast
        exact mul_lt_mul_of_pos_right hGt (by positivity)
      have hSqR : (n : ℝ) ^ 2 ≤ 4 * ((schurTriples n).card : ℝ) + 2 * (n : ℝ) := by
        exact_mod_cast sq_le_four_mul_card_schurTriples_add n
      have hMul8 : (n : ℝ) * ((n : ℝ) - 2) ≤ 8 * (n : ℝ) * (q : ℝ) ^ 2 := by
        nlinarith [hSqR, hCardLe]
      have hDiv8 : ((n : ℝ) - 2) / 8 ≤ (q : ℝ) ^ 2 := by
        rw [div_le_iff₀ (by norm_num)]
        nlinarith [hMul8, hnPos]
      have hSqrtLe : Real.sqrt (((n : ℝ) - 2) / 8) ≤ (q : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (q : ℝ))]
        exact Real.sqrt_le_sqrt hDiv8
      have h1SubNonneg : 0 ≤ 1 - 2 / (n : ℝ) := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnGe
        exact sub_nonneg.mpr ((div_le_one hnPos).mpr this)
      have hProdEq : (1 + (Real.sqrt (1 - 2 / (n : ℝ)) - 1)) * Real.sqrt ((n : ℝ) / 8) =
          Real.sqrt (((n : ℝ) - 2) / 8) := by
        have hAdd : 1 + (Real.sqrt (1 - 2 / (n : ℝ)) - 1) = Real.sqrt (1 - 2 / (n : ℝ)) := by
          ring
        rw [hAdd, ← Real.sqrt_mul h1SubNonneg]
        congr 1
        field_simp
      rw [hProdEq]
      exact hSqrtLe

/-! ### 4. Concrete Finite Threshold-Bias Evaluations -/

/-- On `[3]`, the unique `3`-AP is `{1, 2, 3}`, so Breaker wins the unbiased `(1, 1)`-game and
`threeAPThresholdBias 3 = 1`. -/
theorem threeAPThresholdBias_three : threeAPThresholdBias 3 = 1 := by
  rw [threeAPThresholdBias_def]
  refine le_antisymm (kAPThresholdBias_le_of_card_lt (by decide) le_rfl ?_)
    (one_le_kAPThresholdBias (by decide) 3)
  rw [card_arithProgs (by decide)]
  decide

private lemma maker_second_move_five {s : ℕ} (hs : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5) :
    BiasedMakerWins 1 1 (board 5) (threeAPHypergraph 5).makerFamily 2 {3} {s} := by
  have step_with : ∀ m w₁ w₂ : ℕ, m ∈ board 5 \ ({3} ∪ {s}) → w₁ ≠ w₂ →
      w₁ ∈ threeAPThreats 5 ({3} ∪ {m}) {s} →
      w₂ ∈ threeAPThreats 5 ({3} ∪ {m}) {s} →
      BiasedMakerWins 1 1 (board 5) (threeAPHypergraph 5).makerFamily 2 {3} {s} := by
    intro m w₁ w₂ hm hwNe hw₁ hw₂
    have hCard : ({m} : Finset ℕ).card = min 1 (board 5 \ ({3} ∪ {s})).card := by
      rw [Finset.card_singleton]
      exact (min_eq_left (Finset.card_pos.mpr ⟨m, hm⟩)).symm
    refine BiasedMakerWins.step {m} (Finset.singleton_subset_iff.mpr hm) hCard ⟨m, hm⟩ ?_
    refine biasedMakerWinsAfterBreaker_of_card_threeAPThreats_gt ?_
    have hSub : ({w₁, w₂} : Finset ℕ) ⊆ threeAPThreats 5 ({3} ∪ {m}) {s} := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw₁
      · exact (Finset.mem_singleton.mp hx') ▸ hw₂
    have hPairCard : ({w₁, w₂} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hwNe]), Finset.card_singleton]
    have := Finset.card_le_card hSub
    omega
  rcases hs with rfl | rfl | rfl | rfl
  · refine step_with 4 2 5 (by simp [mem_board_iff]) (by decide) ?_ ?_
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {2, 3, 4},
        triple_mem_arithProgs_three (a := 2) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {3, 4, 5},
        triple_mem_arithProgs_three (a := 3) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩
  · refine step_with 5 1 4 (by simp [mem_board_iff]) (by decide) ?_ ?_
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {1, 3, 5},
        triple_mem_arithProgs_three (a := 1) (d := 2) (by decide) (by decide) (by decide),
        by decide, by decide⟩
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {3, 4, 5},
        triple_mem_arithProgs_three (a := 3) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩
  · refine step_with 1 2 5 (by simp [mem_board_iff]) (by decide) ?_ ?_
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {1, 2, 3},
        triple_mem_arithProgs_three (a := 1) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {1, 3, 5},
        triple_mem_arithProgs_three (a := 1) (d := 2) (by decide) (by decide) (by decide),
        by decide, by decide⟩
  · refine step_with 2 1 4 (by simp [mem_board_iff]) (by decide) ?_ ?_
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {1, 2, 3},
        triple_mem_arithProgs_three (a := 1) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩
    · exact mem_threeAPThreats_iff.mpr ⟨by simp [mem_board_iff], {2, 3, 4},
        triple_mem_arithProgs_three (a := 2) (d := 1) (by decide) (by decide) (by decide),
        by decide, by decide⟩

/-- On `[5]`, Maker wins the `(1, 1)`-game by claiming `3` first and creating a double `3`-AP
threat on Round 2, while Breaker wins the `(1, 2)`-game, so `threeAPThresholdBias 5 = 2`. -/
theorem threeAPThresholdBias_five : threeAPThresholdBias 5 = 2 := by
  have hLe : threeAPThresholdBias 5 ≤ 2 := by
    rw [threeAPThresholdBias_def]
    refine kAPThresholdBias_le_of_card_lt (by decide) (by decide) ?_
    rw [card_arithProgs (by decide)]
    decide
  have hGt : 1 < threeAPThresholdBias 5 := by
    rw [lt_threeAPThresholdBias_iff le_rfl]
    refine ⟨3, ?_⟩
    have h3mem : 3 ∈ board 5 \ (∅ ∪ ∅) := by simp [mem_board_iff]
    have hCard3 : ({3} : Finset ℕ).card = min 1 (board 5 \ (∅ ∪ ∅)).card := by simp [card_board]
    refine BiasedMakerWins.step {3} (Finset.singleton_subset_iff.mpr h3mem) hCard3 ⟨3, h3mem⟩ ?_
    have hRem : (board 5 \ (∅ ∪ {3} ∪ ∅)).Nonempty := ⟨1, by simp [mem_board_iff]⟩
    refine BiasedMakerWinsAfterBreaker.step hRem fun Q hQsub hQcard ↦ ?_
    have hUcard : (board 5 \ (∅ ∪ {3} ∪ ∅)).card = 4 := by
      have hSub3 : ({3} : Finset ℕ) ⊆ board 5 :=
        Finset.singleton_subset_iff.mpr (mem_board_iff.mpr ⟨by decide, by decide⟩)
      simp [Finset.card_sdiff_of_subset hSub3, card_board]
    rw [hUcard] at hQcard
    obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hQcard
    have hsMem : s ∈ board 5 \ ({3} : Finset ℕ) := by
      simpa using hQsub (Finset.mem_singleton_self s)
    obtain ⟨hsB, hsNe3⟩ := Finset.mem_sdiff.mp hsMem
    obtain ⟨hs1, hs5⟩ := mem_board_iff.mp hsB
    have hsCases : s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 := by
      have : s ≠ 3 := Finset.notMem_singleton.mp hsNe3
      omega
    simpa using maker_second_move_five hsCases
  omega

/-- On `[3]`, the unique Schur triple is `{1, 2, 3}`, so Breaker wins at bias `1` and
`schurThresholdBias 3 = 1`. -/
theorem schurThresholdBias_three : schurThresholdBias 3 = 1 := by
  refine le_antisymm ((schurThresholdBias_le_iff le_rfl).mpr ?_) (one_le_schurThresholdBias 3)
  refine breakerWinsBiased_of_sum_lt (𝒢 := schurTriples 3)
    (fun _ hD ↦ mem_makerFamily_schurHypergraph_iff.mp hD) ?_
  have hCard : (schurTriples 3).card = 1 := by rw [card_schurTriples]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [card_of_mem_schurTriples hT],
    Finset.sum_const, hCard, one_smul]
  norm_num

/-- On `[11]`, there are `25 > 2 * 11` Schur triples, so Maker wins the unbiased `(1, 1)` Schur
game by Beck's pair-degree criterion and `2 ≤ schurThresholdBias 11`. -/
theorem two_le_schurThresholdBias_eleven : 2 ≤ schurThresholdBias 11 := by
  have hLt : 1 < schurThresholdBias 11 := by
    rw [lt_schurThresholdBias_iff le_rfl]
    refine makerWinsBiased_of_pairDegree (k := 3) (d₂ := 2) le_rfl
      (fun _ hT ↦ subset_board_of_mem_schurTriples hT)
      (fun _ hT ↦ card_of_mem_schurTriples hT)
      (fun _ ⟨T, hT, hTD⟩ ↦ mem_makerFamily_schurHypergraph_iff.mpr ⟨T, hT, hTD⟩)
      (fun _ _ huv ↦ pairDegree_schurTriples_le_two huv) ?_
    rw [card_schurTriples, card_board]
    norm_num
  omega

end Papers.arxiv_2109_03083
