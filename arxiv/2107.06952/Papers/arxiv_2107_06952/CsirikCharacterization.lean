module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06952.ConwayAlgorithm

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Csirik's Characterization of Optimal Player I Strategies

Formalizes Csirik's characterization (``, Csirik 1992, Corollary 4)
of optimal Player I strategies for `n ≥ 5`, the worst-case winning probability
(``), the `IsCsirikCore (n - 1)` bridge, and `pOptOpt`
(``).

## Main declarations

- `prop_csirik_optimal_strategies`, `isCsirikCore_iff`, `isOptimalPlayerIStrategy_iff_csirikCore`,
  `prop_csirik_winning_probability`, `poptopt_formula`, `poptopt_formula_sub`.

## Source correspondence

`penney-ante-final.tex` (`arXiv:2107.06952`):
`` (L912-928) and `` (L1655-1657).
-/

public section

namespace Papers.arxiv_2107_06952

open Finset

section PrefixPrependSymmetry

private def bitAt {n : ℕ} (A : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then A ⟨i, h⟩ else false
private lemma bitAt_of_lt {n : ℕ} (A : Fin n → Bool) {i : ℕ} (hi : i < n) :
    bitAt A i = A ⟨i, hi⟩ := by simp [bitAt, hi]
private lemma conwayMatch_iff_bitAt {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayMatch A B i ↔ ∀ j : ℕ, i.1 + j < n → bitAt A (i.1 + j) = bitAt B j := by
  rw [conwayMatch_iff]; refine ⟨fun h j hj ↦ ?_, fun h j ↦ ?_⟩
  · rw [bitAt_of_lt A hj, bitAt_of_lt B (by omega)]; exact h ⟨j, by omega⟩
  · have hj := j.isLt; have h' := h j.1 (by omega)
    rwa [bitAt_of_lt A (by omega), bitAt_of_lt B (by omega : j.1 < n)] at h'
private def pref {n : ℕ} (A : Fin n → Bool) : Fin (n - 1) → Bool := fun i ↦ A ⟨i.1, by omega⟩
private lemma pref_comp_not {n : ℕ} (A : Fin n → Bool) : pref (not ∘ A) = not ∘ pref A := rfl
private lemma bitAt_pref {n : ℕ} (A : Fin n → Bool) {i : ℕ} (hi : i < n - 1) :
    bitAt (pref A) i = bitAt A i := by rw [bitAt_of_lt _ hi, bitAt_of_lt _ (by omega)]; rfl
private def prepend {n : ℕ} (b : Bool) (A : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ if _ : i.1 = 0 then b else A ⟨i.1 - 1, by omega⟩
private lemma bitAt_prepend_zero {n : ℕ} (hn : 1 ≤ n) (b : Bool) (A : Fin n → Bool) :
    bitAt (prepend b A) 0 = b := by rw [bitAt_of_lt _ (by omega : 0 < n)]; simp [prepend]
private lemma bitAt_prepend_pos {n : ℕ} (b : Bool) (A : Fin n → Bool) {i : ℕ}
    (hi0 : 1 ≤ i) (hi : i < n) : bitAt (prepend b A) i = bitAt A (i - 1) := by
  rw [bitAt_of_lt _ hi, bitAt_of_lt _ (by omega)]; simp [prepend, show i ≠ 0 by omega]
private lemma bitAt_prepend_succ {n : ℕ} (b : Bool) (A : Fin n → Bool) {t : ℕ}
    (ht : t < n - 1) : bitAt (prepend b A) (t + 1) = bitAt (pref A) t := by
  rw [bitAt_prepend_pos _ _ (by omega) (by omega), Nat.add_sub_cancel, bitAt_pref A ht]

private lemma prepend_ne_of_nonconst {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false) (b : Bool) : prepend b A ≠ A := by
  intro heq
  have hstep : ∀ k < n, bitAt A k = b := fun k hk ↦ by
    induction k with
    | zero => rw [← heq, bitAt_prepend_zero (by omega)]
    | succ k ih =>
      have hk' := congrFun heq ⟨k + 1, hk⟩
      rw [← bitAt_of_lt (prepend b A) hk, ← bitAt_of_lt A hk,
        bitAt_prepend_pos _ _ (by omega) hk] at hk'; exact hk'.symm.trans (ih (by omega))
  have hconst : A = fun _ ↦ b :=
    funext fun i ↦ (bitAt_of_lt A i.isLt).symm.trans (hstep i.1 i.isLt)
  cases b <;> [exact hF hconst; exact hT hconst]

private lemma playerIWorstWinProb_comp_not {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    playerIWorstWinProb hn (not ∘ A) = playerIWorstWinProb hn A := by
  have hle : ∀ W : Fin n → Bool, playerIWorstWinProb hn W ≤ playerIWorstWinProb hn (not ∘ W) := by
    intro W; rw [le_playerIWorstWinProb_iff]; intro B hne
    have hne' : not ∘ B ≠ W := fun h ↦ hne (funext fun i ↦ by
      simpa [Function.comp_apply] using congrArg Bool.not (congrFun h i))
    have h := playerIWorstWinProb_le hn hne'
    have hwin : penneyAnteWinProb (not ∘ W) B = penneyAnteWinProb W (not ∘ B) := by
      have hne'' : not ∘ W ≠ B := fun h ↦ hne'.symm (funext fun i ↦ by
        simpa [Function.comp_apply] using congrArg Bool.not (congrFun h i))
      rw [penneyAnteWinProb_eq_conway hn hne'', penneyAnteWinProb_eq_conway hn hne'.symm]
      have hBB : B = not ∘ (not ∘ B) := funext fun i ↦ by simp [Function.comp_apply]
      conv_lhs => rw [hBB]
      rw [autocorrelation_comp_not W, autocorrelation_comp_not (not ∘ B),
        conwayNumber_comp_not, conwayNumber_comp_not]
    linarith
  refine le_antisymm ?_ (hle A)
  have h := hle (not ∘ A)
  rwa [show not ∘ (not ∘ A) = A from funext fun i ↦ by simp [Function.comp_apply]] at h

end PrefixPrependSymmetry

section FinSumHelpers

private lemma sum_fin_succ_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = f ⟨0, hn⟩ + ∑ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr (by omega : n = (n - 1) + 1)) f
    (fun i ↦ f ⟨i.1, by omega⟩) (fun _ ↦ rfl), Fin.sum_univ_succ]; rfl
private lemma sum_fin_castSucc_eq {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → M) :
    ∑ i : Fin n, f i = (∑ i : Fin (n - 1), f ⟨i.1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  rw [Fintype.sum_equiv (finCongr (by omega : n = (n - 1) + 1)) f
    (fun i ↦ f ⟨i.1, by omega⟩) (fun _ ↦ rfl), Fin.sum_univ_castSucc]; rfl
private lemma sum_fin_split_first_last {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → M) : ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + (∑ i : Fin (n - 2), f ⟨i.1 + 1, by omega⟩) + f ⟨n - 1, by omega⟩ := by
  rw [sum_fin_castSucc_eq (by omega) f, sum_fin_succ_eq (by omega : 1 ≤ n - 1)]; rfl
private lemma sum_fin_split_two_first {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    (f : Fin n → M) : ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + ∑ i : Fin (n - 2), f ⟨i.1 + 2, by omega⟩ := by
  rw [sum_fin_succ_eq (by omega) f, sum_fin_succ_eq (by omega : 1 ≤ n - 1), ← add_assoc]; rfl
private lemma sum_fin_range_congr {M : Type*} [AddCommMonoid M] (m : ℕ) (f : Fin m → M)
    (g : ℕ → M) (hfg : ∀ i : Fin m, f i = g i.1) :
    ∑ i : Fin m, f i = ∑ k ∈ Finset.range m, g k := by
  rw [Fintype.sum_equiv (Equiv.refl _) f (fun i ↦ g i.1) hfg, Fin.sum_univ_eq_sum_range]
private lemma sum_range_split_first {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) : ∑ i ∈ Finset.range m, f i = f 0 + ∑ i ∈ Finset.range (m - 1), f (i + 1) := by
  cases m with | zero => omega | succ m => rw [Finset.sum_range_succ']; simp [add_comm]
private lemma sum_range_split_last {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : 1 ≤ m)
    (f : ℕ → M) : ∑ i ∈ Finset.range m, f i = (∑ i ∈ Finset.range (m - 1), f i) + f (m - 1) := by
  rw [← Nat.sub_add_cancel hm, Finset.sum_range_succ]; rfl
private lemma sum_range_split_mid {M : Type*} [AddCommMonoid M] {a b : ℕ} (ha : 1 ≤ a)
    (hab : a ≤ b) (f : ℕ → M) : ∑ j ∈ Finset.range b, f j =
      (∑ j ∈ Finset.range (a - 1), f j) + f (a - 1) + ∑ j ∈ Finset.Ico a b, f j := by
  have hsp : Finset.range b = Finset.range (a - 1) ∪ Finset.Ico (a - 1) b := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hdj : Disjoint (Finset.range (a - 1)) (Finset.Ico (a - 1) b) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hico : Finset.Ico (a - 1) b = insert (a - 1) (Finset.Ico a b) := by
    ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsp, Finset.sum_union hdj, hico, Finset.sum_insert (by simp; omega), add_assoc]
private lemma sum_range_two_pow_sub (m : ℕ) :
    ∑ k ∈ Finset.range m, 2 ^ (m - 1 - k) = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', Nat.add_sub_cancel, Nat.sub_zero,
      show ∑ x ∈ Finset.range m, 2 ^ (m - (x + 1)) = ∑ x ∈ Finset.range m, 2 ^ (m - 1 - x) from
        Finset.sum_congr rfl fun x _ ↦ by congr 1; omega, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
private lemma sum_Ico_two_pow_sub (a k M : ℕ) (hk : a + k ≤ M + 1) :
    ∑ j ∈ Finset.Ico a (a + k), (2 : ℤ) ^ (M - j) =
      (2 : ℤ) ^ (M + 1 - a) - (2 : ℤ) ^ (M + 1 - (a + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih (by omega),
      show M + 1 - (a + k) = (M - (a + k)) + 1 by omega, pow_succ',
      show M + 1 - (a + k + 1) = M - (a + k) by omega]; ring
private lemma two_pow_eq_two_mul_pred {k : ℕ} (hk : 1 ≤ k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
private lemma conwayDelta_self_zero {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    conwayDelta A A ⟨0, hn⟩ = 1 :=
  (conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_zero_iff hn _ _).mpr rfl)
private lemma conwayDelta_ne_zero {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    conwayDelta A B ⟨0, hn⟩ = 0 :=
  (conwayDelta_eq_zero_iff _ _ _).mpr (by rw [conwayMatch_zero_iff hn]; exact hne)
private lemma conwayDelta_eq_congr {n₁ n₂ : ℕ} {A₁ B₁ : Fin n₁ → Bool} {i₁ : Fin n₁}
    {A₂ B₂ : Fin n₂ → Bool} {i₂ : Fin n₂} (h : conwayMatch A₁ B₁ i₁ ↔ conwayMatch A₂ B₂ i₂) :
    conwayDelta A₁ B₁ i₁ = conwayDelta A₂ B₂ i₂ := by
  by_cases hm : conwayMatch A₁ B₁ i₁
  · rw [(conwayDelta_eq_one_iff _ _ _).mpr hm, (conwayDelta_eq_one_iff _ _ _).mpr (h.mp hm)]
  · rw [(conwayDelta_eq_zero_iff _ _ _).mpr hm, (conwayDelta_eq_zero_iff _ _ _).mpr (mt h.mpr hm)]
private lemma conwayDelta_bool_add {n₁ n₂ n₃ : ℕ} {P Q : Fin n₁ → Bool} {i₁ : Fin n₁}
    {R S : Fin n₂ → Bool} {i₂ : Fin n₂} {A B : Fin n₃ → Bool} {j : Fin n₃} (b : Bool)
    (hT : conwayMatch P Q i₁ ↔ b = true ∧ conwayMatch A B j)
    (hF : conwayMatch R S i₂ ↔ b = false ∧ conwayMatch A B j) :
    conwayDelta P Q i₁ + conwayDelta R S i₂ = conwayDelta A B j := by
  by_cases hm : conwayMatch A B j
  · rw [(conwayDelta_eq_one_iff _ _ _).mpr hm]; cases b
    · rw [(conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hT]; simp),
        (conwayDelta_eq_one_iff _ _ _).mpr (hF.mpr ⟨rfl, hm⟩)]
    · rw [(conwayDelta_eq_one_iff _ _ _).mpr (hT.mpr ⟨rfl, hm⟩),
        (conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hF]; simp)]
  · rw [(conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hT]; exact fun ⟨_, h⟩ ↦ hm h),
      (conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hF]; exact fun ⟨_, h⟩ ↦ hm h),
      (conwayDelta_eq_zero_iff _ _ _).mpr hm]
private lemma conwayNumber_mod_two {n : ℕ} (hn : 1 ≤ n) (X Y : Fin n → Bool) :
    conwayNumber X Y % 2 = conwayDelta X Y ⟨n - 1, by omega⟩ := by
  rw [conwayNumber_def, sum_fin_castSucc_eq hn]
  have ⟨q, hq⟩ : 2 ∣ ∑ i : Fin (n - 1), conwayDelta X Y ⟨i.1, by omega⟩ * 2 ^ (n - 1 - i.1) :=
    Finset.dvd_sum fun i _ ↦
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega : 1 ≤ n - 1 - i.1)) _
  dsimp only [Fin.val_mk]; rw [hq, Nat.sub_self, pow_zero, mul_one, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (conwayDelta_le_one X Y _) (by norm_num))
private lemma autocorrelation_eq_two_pow_add_one {m : ℕ} (hm : 2 ≤ m) {w : Fin m → Bool}
    (hmid : ∀ i : Fin (m - 2), ¬ conwayMatch w w ⟨i.1 + 1, by omega⟩)
    (hlast : conwayMatch w w ⟨m - 1, by omega⟩) : autocorrelation w = 2 ^ (m - 1) + 1 := by
  rw [autocorrelation_def, conwayNumber_def, sum_fin_split_first_last hm,
    conwayDelta_self_zero (by omega), (conwayDelta_eq_one_iff _ _ _).mpr hlast, one_mul, one_mul,
    Finset.sum_eq_zero (fun i _ ↦ by rw [(conwayDelta_eq_zero_iff _ _ _).mpr (hmid i), zero_mul])]
  simp

end FinSumHelpers

section MatchBitIdentities

private lemma conwayMatch_pref_of_conwayMatch {n : ℕ} {A : Fin n → Bool} {i : ℕ}
    (hi : i < n - 1) (hm : conwayMatch A A ⟨i, by omega⟩) :
    conwayMatch (pref A) (pref A) ⟨i, hi⟩ := by
  rw [conwayMatch_iff_bitAt] at hm ⊢; dsimp only [Fin.val_mk] at hm ⊢
  intro j hj; rw [bitAt_pref A hj, bitAt_pref A (by omega)]; exact hm j (by omega)
private lemma conwayMatch_last_gen_iff {n : ℕ} (hn : 1 ≤ n) (X Y : Fin n → Bool) :
    conwayMatch X Y ⟨n - 1, by omega⟩ ↔ X ⟨n - 1, by omega⟩ = Y ⟨0, by omega⟩ := by
  rw [conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]
  refine ⟨fun h ↦ ?_, fun h j hj ↦ ?_⟩
  · have h0 := h 0 (by omega); rwa [Nat.add_zero, bitAt_of_lt X, bitAt_of_lt Y] at h0
  · obtain rfl : j = 0 := by omega
    rwa [Nat.add_zero, bitAt_of_lt X, bitAt_of_lt Y]
private lemma conwayMatch_last_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    conwayMatch A A ⟨n - 1, by omega⟩ ↔ A ⟨n - 1, by omega⟩ = A ⟨0, by omega⟩ :=
  conwayMatch_last_gen_iff hn A A
private lemma conwayMatch_pref_last_iff {n : ℕ} (hn : 2 ≤ n) (A : Fin n → Bool) :
    conwayMatch (pref A) (pref A) ⟨n - 2, by omega⟩ ↔ A ⟨n - 2, by omega⟩ = A ⟨0, by omega⟩ := by
  have h := conwayMatch_last_gen_iff (by omega : 1 ≤ n - 1) (pref A) (pref A)
  rwa [show (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from
    Fin.ext (by dsimp; omega)] at h
private lemma conwayMatch_penult_iff {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (h0 : A ⟨0, by omega⟩ = A ⟨n - 2, by omega⟩) :
    conwayMatch A A ⟨n - 2, by omega⟩ ↔ A ⟨n - 1, by omega⟩ = A ⟨1, by omega⟩ := by
  rw [conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]
  refine ⟨fun h ↦ by have h1 := h 1 (by omega); rwa [show n - 2 + 1 = n - 1 by omega,
    bitAt_of_lt A, bitAt_of_lt A] at h1, fun h j hj ↦ ?_⟩
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · rw [Nat.add_zero, bitAt_of_lt A, bitAt_of_lt A]; exact h0.symm
  · rw [show n - 2 + 1 = n - 1 by omega, bitAt_of_lt A, bitAt_of_lt A]; exact h
private lemma conwayMatch_prepend_left_iff {n : ℕ} {A : Fin n → Bool} (b : Bool)
    (i : Fin (n - 1)) :
    conwayMatch (prepend b A) A ⟨i.1 + 1, by omega⟩ ↔ conwayMatch (pref A) (pref A) i := by
  rw [conwayMatch_iff_bitAt, conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have h' := h j (by omega)
    rwa [show i.1 + 1 + j = (i.1 + j) + 1 by omega, bitAt_prepend_succ _ _ (by omega),
      ← bitAt_pref A (by omega : j < n - 1)] at h'
  · rw [show i.1 + 1 + j = (i.1 + j) + 1 by omega, bitAt_prepend_succ _ _ (by omega),
      ← bitAt_pref A (by omega : j < n - 1)]; exact h j (by omega)
private lemma conwayNumber_prepend_left_eq {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool} (b : Bool)
    (hne : prepend b A ≠ A) : conwayNumber (prepend b A) A = autocorrelation (pref A) := by
  rw [conwayNumber_def, autocorrelation_def, conwayNumber_def, sum_fin_succ_eq (by omega),
    conwayDelta_ne_zero (by omega) hne, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conwayDelta_eq_congr (conwayMatch_prepend_left_iff (A := A) b i)]
  dsimp only [Fin.val_mk]; rw [show n - 1 - (i.1 + 1) = n - 1 - 1 - i.1 by omega]
private lemma conwayMatch_prepend_self_mid_iff {n : ℕ} {A : Fin n → Bool} (b : Bool)
    {k : Fin n} (hk1 : 1 ≤ k.1) (hk2 : k.1 < n - 1) :
    conwayMatch (prepend b A) (prepend b A) k ↔
      A ⟨k.1 - 1, by omega⟩ = b ∧ conwayMatch (pref A) (pref A) ⟨k.1, hk2⟩ := by
  rw [conwayMatch_iff_bitAt, conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hb, hm⟩ j hj ↦ ?_⟩
  · have h0 := h 0 (by omega)
    rwa [Nat.add_zero, bitAt_prepend_pos _ _ hk1 k.isLt, bitAt_prepend_zero (by omega),
      bitAt_of_lt A (by omega)] at h0
  · have hj' := h (j + 1) (by omega)
    rwa [show k.1 + (j + 1) = (k.1 + j) + 1 by omega, bitAt_prepend_succ _ _ (by omega),
      bitAt_prepend_succ _ _ (by omega)] at hj'
  · cases j with
    | zero => rwa [Nat.add_zero, bitAt_prepend_pos _ _ hk1 k.isLt, bitAt_prepend_zero (by omega),
        bitAt_of_lt A (by omega)]
    | succ j =>
      rw [show k.1 + (j + 1) = (k.1 + j) + 1 by omega, bitAt_prepend_succ _ _ (by omega),
        bitAt_prepend_succ _ _ (by omega)]; exact hm j (by omega)
private lemma conwayMatch_prepend_self_last_iff {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (b : Bool) : conwayMatch (prepend b A) (prepend b A) ⟨n - 1, by omega⟩ ↔
      A ⟨n - 2, by omega⟩ = b := by
  have h1 : prepend b A ⟨n - 1, by omega⟩ = A ⟨n - 2, by omega⟩ := by
    dsimp only [prepend]; split_ifs with h
    · omega
    · exact congrArg A (Fin.ext (by dsimp; omega))
  rw [conwayMatch_last_gen_iff (by omega), h1]; rfl
private lemma conwayMatch_right_prepend_mid_iff {n : ℕ} {A : Fin n → Bool} (b : Bool)
    {k : Fin n} (hk1 : 1 ≤ k.1) (hk2 : k.1 < n - 1) :
    conwayMatch A (prepend b A) k ↔ A k = b ∧ conwayMatch A A ⟨k.1 + 1, by omega⟩ := by
  rw [conwayMatch_iff_bitAt, conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]
  refine ⟨fun h ↦ ⟨?_, fun j hj ↦ ?_⟩, fun ⟨hb, hm⟩ j hj ↦ ?_⟩
  · have h0 := h 0 (by omega)
    rwa [Nat.add_zero, bitAt_prepend_zero (by omega), bitAt_of_lt A k.isLt] at h0
  · have hj' := h (j + 1) (by omega)
    rwa [show k.1 + (j + 1) = k.1 + 1 + j by omega, bitAt_prepend_pos _ _ (by omega) (by omega),
      Nat.add_sub_cancel] at hj'
  · cases j with
    | zero => rwa [Nat.add_zero, bitAt_prepend_zero (by omega), bitAt_of_lt A k.isLt]
    | succ j => rw [show k.1 + (j + 1) = k.1 + 1 + j by omega,
        bitAt_prepend_pos _ _ (by omega) (by omega), Nat.add_sub_cancel]; exact hm j (by omega)
private lemma conwayMatch_right_prepend_last_iff {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Bool}
    (b : Bool) : conwayMatch A (prepend b A) ⟨n - 1, by omega⟩ ↔ A ⟨n - 1, by omega⟩ = b := by
  rw [conwayMatch_last_gen_iff hn]; simp [prepend]
private lemma not_conwayMatch_one_of_nonconst {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false) : ¬ conwayMatch A A ⟨1, by omega⟩ := by
  rw [conwayMatch_iff_bitAt]; dsimp only [Fin.val_mk]; intro h
  have hconst : ∀ k < n, bitAt A k = bitAt A 0 := fun k hk ↦ by
    induction k with
    | zero => rfl
    | succ k ih => rw [← ih (by omega), show k + 1 = 1 + k by omega]; exact h k (by omega)
  have hall : A = fun _ ↦ bitAt A 0 :=
    funext fun i ↦ by rw [← bitAt_of_lt A i.isLt]; exact hconst i.1 i.isLt
  cases hb : bitAt A 0 <;> [exact hF (by rw [hall, hb]); exact hT (by rw [hall, hb])]

private lemma sum_conwayNumber_prepend_diff {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false) :
    (autocorrelation (prepend true A) - conwayNumber (prepend true A) A) +
      (autocorrelation (prepend false A) - conwayNumber (prepend false A) A) =
        2 ^ (n - 1) + 1 := by
  have hneT := prepend_ne_of_nonconst (by omega) hT hF true
  have hneF := prepend_ne_of_nonconst (by omega) hT hF false
  have hltT := conwayNumber_lt_autocorrelation (by omega) hneT
  have hltF := conwayNumber_lt_autocorrelation (by omega) hneF
  rw [conwayNumber_prepend_left_eq hn true hneT] at hltT ⊢
  rw [conwayNumber_prepend_left_eq hn false hneF] at hltF ⊢
  have hlast : conwayDelta (prepend true A) (prepend true A) ⟨n - 1, by omega⟩ +
      conwayDelta (prepend false A) (prepend false A) ⟨n - 1, by omega⟩ = 1 := by
    rw [conwayDelta_bool_add (A := pref A) (B := pref A) (j := ⟨0, by omega⟩)
      (A ⟨n - 2, by omega⟩)
      (by rw [conwayMatch_prepend_self_last_iff hn true, conwayMatch_zero_iff (by omega)]; simp)
      (by rw [conwayMatch_prepend_self_last_iff hn false, conwayMatch_zero_iff (by omega)]; simp)]
    exact conwayDelta_self_zero (by omega) _
  have hmid : (∑ i : Fin (n - 2), conwayDelta (prepend true A) (prepend true A)
        ⟨i.1 + 1, by omega⟩ * 2 ^ (n - 1 - (i.1 + 1))) + (∑ i : Fin (n - 2),
        conwayDelta (prepend false A) (prepend false A) ⟨i.1 + 1, by omega⟩ *
        2 ^ (n - 1 - (i.1 + 1))) = ∑ i : Fin (n - 1 - 1),
      2 * (conwayDelta (pref A) (pref A) ⟨i.1 + 1, by omega⟩ * 2 ^ (n - 1 - 1 - (i.1 + 1))) := by
    rw [← Finset.sum_add_distrib, ← Fintype.sum_equiv (finCongr (by omega : n - 1 - 1 = n - 2))
      _ _ (fun _ ↦ rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := conwayDelta_bool_add (A ⟨i.1, by omega⟩)
      (conwayMatch_prepend_self_mid_iff true (A := A) (k := ⟨i.1 + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega))
      (conwayMatch_prepend_self_mid_iff false (A := A) (k := ⟨i.1 + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega))
    dsimp only [Fin.val_mk, Nat.add_sub_cancel] at hd
    rw [← add_mul, hd, show n - 1 - (i.1 + 1) = ((n - 1) - 1 - (i.1 + 1)) + 1 by omega, pow_succ']
    ring
  have hsum : autocorrelation (prepend true A) + autocorrelation (prepend false A) =
      2 * autocorrelation (pref A) + 2 ^ (n - 1) + 1 := by
    rw [autocorrelation_def, conwayNumber_def, autocorrelation_def, conwayNumber_def,
      autocorrelation_def, conwayNumber_def, sum_fin_split_first_last hn,
      sum_fin_split_first_last hn, conwayDelta_self_zero (by omega),
      conwayDelta_self_zero (by omega), one_mul, sum_fin_succ_eq (by omega : 1 ≤ n - 1),
      conwayDelta_self_zero (by omega), one_mul, mul_add, Finset.mul_sum, ← hmid]
    dsimp only [Fin.val_mk]; simp only [Nat.sub_zero, Nat.sub_self, pow_zero, mul_one]
    have hpow0 : 2 * 2 ^ (n - 1 - 1) = 2 ^ (n - 1) := (two_pow_eq_two_mul_pred (by omega)).symm
    linarith
  omega

private lemma sum_right_prepend_diff {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false) :
    (autocorrelation A - conwayNumber A (prepend true A)) +
      (autocorrelation A - conwayNumber A (prepend false A)) = 2 ^ n - 1 := by
  have hneT := prepend_ne_of_nonconst (by omega) hT hF true
  have hneF := prepend_ne_of_nonconst (by omega) hT hF false
  have hltT := conwayNumber_lt_autocorrelation (by omega) hneT.symm
  have hltF := conwayNumber_lt_autocorrelation (by omega) hneF.symm
  have hlast : conwayDelta A (prepend true A) ⟨n - 1, by omega⟩ +
      conwayDelta A (prepend false A) ⟨n - 1, by omega⟩ = 1 := by
    rw [conwayDelta_bool_add (A := A) (B := A) (j := ⟨0, by omega⟩) (A ⟨n - 1, by omega⟩)
      (by rw [conwayMatch_right_prepend_last_iff (by omega) true,
        conwayMatch_zero_iff (by omega)]; simp)
      (by rw [conwayMatch_right_prepend_last_iff (by omega) false,
        conwayMatch_zero_iff (by omega)]; simp)]
    exact conwayDelta_self_zero (by omega) _
  have hmid : (∑ i : Fin (n - 2), conwayDelta A (prepend true A) ⟨i.1 + 1, by omega⟩ *
        2 ^ (n - 1 - (i.1 + 1))) + (∑ i : Fin (n - 2), conwayDelta A (prepend false A)
        ⟨i.1 + 1, by omega⟩ * 2 ^ (n - 1 - (i.1 + 1))) =
      ∑ i : Fin (n - 2), 2 * (conwayDelta A A ⟨i.1 + 2, by omega⟩ * 2 ^ (n - 1 - (i.1 + 2))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hd := conwayDelta_bool_add (A ⟨i.1 + 1, by omega⟩)
      (conwayMatch_right_prepend_mid_iff true (A := A) (k := ⟨i.1 + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega))
      (conwayMatch_right_prepend_mid_iff false (A := A) (k := ⟨i.1 + 1, by omega⟩)
        (by dsimp; omega) (by dsimp; omega))
    dsimp only [Fin.val_mk] at hd
    rw [← add_mul, hd, show n - 1 - (i.1 + 1) = (n - 1 - (i.1 + 2)) + 1 by omega, pow_succ']; ring
  have hsum : conwayNumber A (prepend true A) + conwayNumber A (prepend false A) + (2 ^ n - 1) =
      2 * autocorrelation A := by
    rw [conwayNumber_def, conwayNumber_def, autocorrelation_def, conwayNumber_def,
      sum_fin_split_first_last hn, sum_fin_split_first_last hn,
      conwayDelta_ne_zero (by omega) hneT.symm, conwayDelta_ne_zero (by omega) hneF.symm,
      zero_mul, zero_add, zero_add, sum_fin_split_two_first hn, conwayDelta_self_zero (by omega),
      (conwayDelta_eq_zero_iff _ _ _).mpr (not_conwayMatch_one_of_nonconst hn hT hF),
      one_mul, zero_mul, add_zero]
    dsimp only [Fin.val_mk]; rw [Nat.sub_self, pow_zero, mul_one, mul_one, Nat.sub_zero, mul_add,
      Finset.mul_sum]
    have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := (two_pow_eq_two_mul_pred (by omega)).symm
    have hpowpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
  omega

end MatchBitIdentities

section Sufficiency

private def IsCsirikBranch1 {n : ℕ} (A : Fin n → Bool) : Prop :=
  ∃ _ : 5 ≤ n, A ⟨0, by omega⟩ = true ∧ A ⟨1, by omega⟩ = false ∧
    A ⟨n - 3, by omega⟩ = false ∧ A ⟨n - 2, by omega⟩ = true ∧
    A ⟨n - 1, by omega⟩ = true ∧ autocorrelation (pref A) = 2 ^ (n - 2) + 1
private def IsCsirikForm {n : ℕ} (A : Fin n → Bool) : Prop :=
  IsCsirikBranch1 A ∨ IsCsirikBranch1 (not ∘ A)

private lemma autocorr_eq_two_pow_add_one_iff {m : ℕ} (hm : 2 ≤ m) {w : Fin m → Bool}
    (hw : autocorrelation w = 2 ^ (m - 1) + 1) (i : Fin m) :
    conwayMatch w w i ↔ i.1 = 0 ∨ i.1 = m - 1 := by
  refine ⟨fun hm' ↦ ?_, ?_⟩
  · by_contra hne; push Not at hne
    have h0 : (⟨0, by omega⟩ : Fin m) ≠ i := fun h ↦ hne.1 (congrArg Fin.val h).symm
    have hsub := Finset.sum_le_sum_of_subset
      (f := fun j : Fin m ↦ conwayDelta w w j * 2 ^ (m - 1 - j.1))
      (Finset.subset_univ ({⟨0, by omega⟩, i} : Finset (Fin m)))
    rw [Finset.sum_pair h0, conwayDelta_self_zero (by omega),
      (conwayDelta_eq_one_iff w w i).mpr hm', one_mul, one_mul,
      ← conwayNumber_def, ← autocorrelation_def] at hsub
    have hpow : 2 ≤ 2 ^ (m - 1 - i.1) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ m - 1 - i.1)
    dsimp at hsub; omega
  · rintro (hi0 | hilast)
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, conwayMatch_zero_iff (by omega)]
    · have hmod := conwayNumber_mod_two (by omega) w w
      conv_lhs at hmod =>
        rw [← autocorrelation_def, hw, show m - 1 = (m - 2) + 1 by omega, pow_succ']
      exact (Fin.ext hilast : i = ⟨m - 1, by omega⟩) ▸
        (conwayDelta_eq_one_iff _ _ _).mp (by omega)

private lemma csirikBranch1_match_self {n : ℕ} {A : Fin n → Bool} (h : IsCsirikBranch1 A)
    (i : Fin n) : conwayMatch A A i ↔ i.1 = 0 ∨ i.1 = n - 1 := by
  rcases h with ⟨hn, h0, h1, _, _, h3, hauto⟩; refine ⟨fun hm ↦ ?_, ?_⟩
  · by_cases hi0 : i.1 = 0; · exact Or.inl hi0
    by_cases hil : i.1 = n - 1; · exact Or.inr hil
    exfalso; by_cases hip : i.1 ≤ n - 3
    · have heq := (autocorr_eq_two_pow_add_one_iff (by omega) hauto ⟨i.1, by omega⟩).mp
        (conwayMatch_pref_of_conwayMatch (by omega : i.1 < n - 1) hm); dsimp at heq; omega
    · have hj := (conwayMatch_iff_bitAt A A i).mp hm 1 (by omega)
      rw [show i.1 + 1 = n - 1 by omega, bitAt_of_lt A (by omega), bitAt_of_lt A (by omega),
        h3, h1] at hj; simp at hj
  · rintro (hi0 | hilast)
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, conwayMatch_zero_iff (by omega)]
    · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hilast, conwayMatch_last_iff (by omega)]
      exact h3.trans h0.symm

private lemma csirikBranch1_autocorrelation {n : ℕ} {A : Fin n → Bool} (h : IsCsirikBranch1 A) :
    autocorrelation A = 2 ^ (n - 1) + 1 := by
  have hn := h.1
  exact autocorrelation_eq_two_pow_add_one (by omega)
    (fun i ↦ by rw [csirikBranch1_match_self h]; dsimp; omega)
    ((csirikBranch1_match_self h ⟨n - 1, by omega⟩).mpr (Or.inr rfl))

private lemma csirikBranch1_nonconst {n : ℕ} {A : Fin n → Bool} (h : IsCsirikBranch1 A) :
    (A ≠ fun _ ↦ true) ∧ (A ≠ fun _ ↦ false) := by
  rcases h with ⟨hn, h0, h1, _⟩
  exact ⟨fun hT ↦ by have := congrFun hT ⟨1, by omega⟩; rw [h1] at this; simp at this,
    fun hF ↦ by have := congrFun hF ⟨0, by omega⟩; rw [h0] at this; simp at this⟩

private lemma csirikBranch1_prepend_vals {n : ℕ} {A : Fin n → Bool} (h : IsCsirikBranch1 A) :
    prepend true A ≠ A ∧ prepend false A ≠ A ∧
    autocorrelation (prepend true A) - conwayNumber (prepend true A) A = 2 ^ (n - 2) ∧
    autocorrelation A - conwayNumber A (prepend true A) = 2 ^ (n - 1) - 2 ∧
    autocorrelation (prepend false A) - conwayNumber (prepend false A) A = 2 ^ (n - 2) + 1 ∧
    autocorrelation A - conwayNumber A (prepend false A) = 2 ^ (n - 1) + 1 := by
  have ⟨hn, h0, h1, h3', h2', h3, hauto⟩ := h
  obtain ⟨hT, hF⟩ := csirikBranch1_nonconst h
  have hneH := prepend_ne_of_nonconst (by omega) hT hF true
  have hneF := prepend_ne_of_nonconst (by omega) hT hF false
  have hC_BA : conwayNumber (prepend true A) A = 2 ^ (n - 2) + 1 := by
    rw [conwayNumber_prepend_left_eq (by omega) true hneH, hauto]
  have hauto_B : autocorrelation (prepend true A) = 2 ^ (n - 1) + 1 := by
    refine autocorrelation_eq_two_pow_add_one (by omega) (fun i ↦ ?_)
      ((conwayMatch_prepend_self_last_iff (by omega) true).mpr h2')
    rw [conwayMatch_prepend_self_mid_iff true (by dsimp; omega) (by dsimp; omega)]
    rintro ⟨hb, hm'⟩
    rcases (autocorr_eq_two_pow_add_one_iff (by omega) hauto ⟨i.1 + 1, by omega⟩).mp hm' with
      h' | h'
    · dsimp at h'; omega
    · dsimp at h'; rw [show (⟨i.1 + 1 - 1, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ from
        Fin.ext (by dsimp; omega), h3'] at hb; simp at hb
  have hC_AB : conwayNumber A (prepend true A) = 3 := by
    have he2 : (⟨(⟨n - 2 - 1, by omega⟩ : Fin (n - 2)).1 + 1, by omega⟩ : Fin n) =
        ⟨n - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [conwayNumber_def, sum_fin_split_first_last (by omega : 2 ≤ n),
      conwayDelta_ne_zero (by omega) hneH.symm, zero_mul, zero_add,
      (conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_right_prepend_last_iff (by omega) true).mpr
        h3), one_mul, sum_fin_castSucc_eq (by omega : 1 ≤ n - 2), Finset.sum_eq_zero (fun i _ ↦ by
        rw [(conwayDelta_eq_zero_iff _ _ _).mpr (by
          rw [conwayMatch_right_prepend_mid_iff true (by dsimp; omega) (by dsimp; omega)]
          rintro ⟨_, hm⟩; rw [csirikBranch1_match_self h] at hm; dsimp at hm; omega), zero_mul]),
      zero_add, (conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_right_prepend_mid_iff true
        (by dsimp; omega) (by dsimp; omega)).mpr ⟨by rw [he2, h2'], by
          rw [csirikBranch1_match_self h]; dsimp; omega⟩), one_mul]
    dsimp only [Fin.val_mk]
    rw [show n - 1 - (n - 2 - 1 + 1) = 1 by omega, Nat.sub_self, pow_one, pow_zero]; norm_num
  have hauto_A := csirikBranch1_autocorrelation h
  have hsumN := sum_conwayNumber_prepend_diff (by omega) hT hF
  have hsumD := sum_right_prepend_diff (by omega) hT hF
  have hpow1 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := two_pow_eq_two_mul_pred (by omega)
  have hpow2 : 2 ^ n = 2 * 2 ^ (n - 1) := two_pow_eq_two_mul_pred (by omega)
  have h2 : 2 ≤ 2 ^ (n - 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ n - 1)
  refine ⟨hneH, hneF, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma conwayNumber_le_of_ne_prepend {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Bool}
    (hneA : B ≠ A) (hneH : B ≠ prepend true A) (hneT : B ≠ prepend false A) :
    conwayNumber B A ≤ 2 ^ (n - 2) - 1 := by
  have h1 : conwayDelta B A ⟨1, by omega⟩ = 0 := by
    rw [conwayDelta_eq_zero_iff, conwayMatch_iff_bitAt]; intro hm
    have heq : B = prepend (B ⟨0, by omega⟩) A := by
      ext i; by_cases hi0 : i.1 = 0
      · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, ← bitAt_of_lt B (by omega),
          ← bitAt_of_lt (prepend _ _) (by omega), bitAt_prepend_zero (by omega),
          bitAt_of_lt B (by omega)]
      · rw [← bitAt_of_lt B i.isLt, ← bitAt_of_lt (prepend _ _) i.isLt,
          bitAt_prepend_pos _ _ (by omega) i.isLt]
        have hj := hm (i.1 - 1) (by dsimp; omega)
        dsimp only [Fin.val_mk] at hj; rwa [show 1 + (i.1 - 1) = i.1 by omega] at hj
    cases hb : B ⟨0, by omega⟩ <;> [exact hneT (by rw [heq, hb]); exact hneH (by rw [heq, hb])]
  rw [conwayNumber_def, sum_fin_split_two_first (by omega), conwayDelta_ne_zero (by omega) hneA,
    h1, zero_mul, zero_mul, zero_add, zero_add]
  calc ∑ i : Fin (n - 2), conwayDelta B A ⟨i.1 + 2, by omega⟩ * 2 ^ (n - 1 - (i.1 + 2))
      ≤ ∑ i : Fin (n - 2), 2 ^ (n - 1 - (i.1 + 2)) := Finset.sum_le_sum fun i _ ↦ by
        nlinarith [conwayDelta_le_one B A ⟨i.1 + 2, by omega⟩,
          Nat.one_le_two_pow (n := n - 1 - (i.1 + 2))]
    _ = ∑ k ∈ Finset.range (n - 2), 2 ^ (n - 2 - 1 - k) := sum_fin_range_congr (n - 2) _ _
          (fun i ↦ by rw [show n - 1 - (i.1 + 2) = n - 2 - 1 - i.1 by omega])
    _ = 2 ^ (n - 2) - 1 := sum_range_two_pow_sub (n - 2)

private lemma playerIWorstWinProb_eq_csirik_of_branch1 {n : ℕ} {A : Fin n → Bool}
    (h : IsCsirikBranch1 A) : playerIWorstWinProb (by rcases h with ⟨hn, _⟩; omega) A =
      ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) := by
  have hn := h.1; have hn1 : 1 ≤ n := by omega
  have hauto_A := csirikBranch1_autocorrelation h
  obtain ⟨hneH, hneF, hNH, hDH, hNT, hDT⟩ := csirikBranch1_prepend_vals h
  have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := two_pow_eq_two_mul_pred (by omega)
  have hwinT : penneyAnteWinProb A (prepend false A) =
      ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) := by
    rw [penneyAnteWinProb_eq_conway hn1 hneF.symm, hNT, hDT, hpow]; congr 1; push_cast; ring
  refine le_antisymm (hwinT ▸ playerIWorstWinProb_le hn1 hneF) ?_
  rw [le_playerIWorstWinProb_iff]; intro B hneA
  by_cases hBH : B = prepend true A
  · subst hBH
    have h4 : 4 ≤ 2 ^ (n - 2) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 2 ≤ n - 2)
    rw [penneyAnteWinProb_eq_conway hn1 hneH.symm, hNH, hDH,
      div_le_div_iff₀ (by positivity) (by norm_cast; omega)]
    exact_mod_cast (by
      have hle2 : 2 ≤ 2 * 2 ^ (n - 2) := by omega
      rw [hpow]; zify [hle2]; nlinarith :
      (2 ^ (n - 2) + 1) * (2 ^ (n - 2) + (2 ^ (n - 1) - 2)) ≤ 2 ^ (n - 2) * (3 * 2 ^ (n - 2) + 2))
  · by_cases hBT : B = prepend false A
    · subst hBT; exact hwinT.symm.le
    · have hBA := conwayNumber_le_of_ne_prepend (by omega) hneA hBH hBT
      have hBB := two_pow_pred_le_autocorrelation hn1 B
      have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
      have hN_ge : 2 ^ (n - 2) + 1 ≤ autocorrelation B - conwayNumber B A := by omega
      have hD_le : autocorrelation A - conwayNumber A B ≤ 2 ^ (n - 1) + 1 :=
        hauto_A ▸ Nat.sub_le _ _
      have hD_pos : 0 < autocorrelation A - conwayNumber A B :=
        Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation hn1 hneA.symm)
      rw [penneyAnteWinProb_eq_conway hn1 hneA.symm,
        div_le_div_iff₀ (by positivity) (by norm_cast; omega)]
      exact_mod_cast (by
        have h3 : 3 * 2 ^ (n - 2) + 2 = (2 ^ (n - 2) + 1) + (2 ^ (n - 1) + 1) := by omega
        rw [h3]; nlinarith :
        (2 ^ (n - 2) + 1) * ((autocorrelation B - conwayNumber B A) +
          (autocorrelation A - conwayNumber A B)) ≤
          (autocorrelation B - conwayNumber B A) * (3 * 2 ^ (n - 2) + 2))

private lemma playerIWorstWinProb_eq_csirik_of_form {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (h : IsCsirikForm A) : playerIWorstWinProb (by omega : 1 ≤ n) A =
      ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) := by
  rcases h with h1 | h2
  · exact playerIWorstWinProb_eq_csirik_of_branch1 h1
  · rw [← playerIWorstWinProb_comp_not (by omega) A]
    exact playerIWorstWinProb_eq_csirik_of_branch1 h2

end Sufficiency

section Necessity

private def sgnBit (b : Bool) : ℤ := if b then 1 else -1
private lemma sgnBit_true : sgnBit true = 1 := rfl
private lemma sgnBit_false : sgnBit false = -1 := rfl
private def cBit {m : ℕ} (X Y : Fin m → Bool) (i : ℕ) : ℤ :=
  if h : i < m then (conwayDelta X Y ⟨i, h⟩ : ℤ) else 0
private lemma cBit_of_lt {m : ℕ} (X Y : Fin m → Bool) {i : ℕ} (hi : i < m) :
    cBit X Y i = (conwayDelta X Y ⟨i, hi⟩ : ℤ) := by simp [cBit, hi]
private lemma cBit_range {m : ℕ} (X Y : Fin m → Bool) (i : ℕ) :
    cBit X Y i = 0 ∨ cBit X Y i = 1 := by
  by_cases hi : i < m
  · rw [cBit_of_lt X Y hi]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (conwayDelta_le_one X Y ⟨i, hi⟩) with h | h <;>
      [left; right] <;> exact_mod_cast h
  · left; simp [cBit, hi]
private lemma cBit_nonneg {m : ℕ} (X Y : Fin m → Bool) (i : ℕ) : 0 ≤ cBit X Y i := by
  rcases cBit_range X Y i with h | h <;> omega
private lemma cBit_le_one {m : ℕ} (X Y : Fin m → Bool) (i : ℕ) : cBit X Y i ≤ 1 := by
  rcases cBit_range X Y i with h | h <;> omega
private lemma cBit_self_zero {m : ℕ} (hm : 1 ≤ m) (X : Fin m → Bool) : cBit X X 0 = 1 := by
  rw [cBit_of_lt _ _ hm, conwayDelta_self_zero hm]; rfl
private lemma cBit_ne_zero {m : ℕ} (hm : 1 ≤ m) {X Y : Fin m → Bool} (h : X ≠ Y) :
    cBit X Y 0 = 0 := by rw [cBit_of_lt _ _ hm, conwayDelta_ne_zero hm h]; rfl
private lemma conwayMatch_of_cBit_one {m : ℕ} {X Y : Fin m → Bool} {i : ℕ} (hi : i < m)
    (h : cBit X Y i = 1) : conwayMatch X Y ⟨i, hi⟩ := by
  rw [cBit_of_lt _ _ hi] at h; exact (conwayDelta_eq_one_iff _ _ _).mp (by exact_mod_cast h)
private lemma not_conwayMatch_of_cBit_zero {m : ℕ} {X Y : Fin m → Bool} {i : ℕ} (hi : i < m)
    (h : cBit X Y i = 0) : ¬ conwayMatch X Y ⟨i, hi⟩ := by
  rw [cBit_of_lt _ _ hi] at h; exact (conwayDelta_eq_zero_iff _ _ _).mp (by exact_mod_cast h)
private lemma cBit_eq_of_iff {m₁ m₂ : ℕ} {X₁ Y₁ : Fin m₁ → Bool} {X₂ Y₂ : Fin m₂ → Bool}
    {i₁ i₂ : ℕ} (h₁ : i₁ < m₁) (h₂ : i₂ < m₂)
    (hiff : conwayMatch X₁ Y₁ ⟨i₁, h₁⟩ ↔ conwayMatch X₂ Y₂ ⟨i₂, h₂⟩) :
    cBit X₁ Y₁ i₁ = cBit X₂ Y₂ i₂ := by
  rw [cBit_of_lt _ _ h₁, cBit_of_lt _ _ h₂]; exact congrArg Nat.cast (conwayDelta_eq_congr hiff)
private lemma sgnBit_mul_cBit_le_one {m : ℕ} (X Y : Fin m → Bool) (b : Bool) (i : ℕ) :
    sgnBit b * cBit X Y i ≤ 1 := by
  cases b <;> rcases cBit_range X Y i with h | h <;> simp [sgnBit, h]
private lemma neg_two_le_sgnBit_mul_add {m₁ m₂ : ℕ} (X₁ Y₁ : Fin m₁ → Bool)
    (X₂ Y₂ : Fin m₂ → Bool) (b : Bool) (i : ℕ) :
    -2 ≤ sgnBit b * (cBit X₁ Y₁ i + cBit X₂ Y₂ i) := by
  cases b <;> rcases cBit_range X₁ Y₁ i with h | h <;>
    rcases cBit_range X₂ Y₂ i with h' | h' <;> simp [sgnBit, h, h']
private lemma dBit_le_mBit {n : ℕ} (A : Fin n → Bool) {i : ℕ} (hi : i < n - 1) :
    cBit A A i ≤ cBit (pref A) (pref A) i := by
  rw [cBit_of_lt A A (by omega), cBit_of_lt _ _ hi]
  by_cases hm : conwayMatch A A ⟨i, by omega⟩
  · rw [(conwayDelta_eq_one_iff _ _ _).mpr hm,
      (conwayDelta_eq_one_iff _ _ _).mpr (conwayMatch_pref_of_conwayMatch hi hm)]
  · rw [(conwayDelta_eq_zero_iff _ _ _).mpr hm]; positivity
private lemma conwayNumber_int_eq {m : ℕ} (X Y : Fin m → Bool) :
    (conwayNumber X Y : ℤ) = ∑ i ∈ Finset.range m, cBit X Y i * (2 : ℤ) ^ (m - 1 - i) := by
  rw [conwayNumber_def]; push_cast
  exact sum_fin_range_congr m _ _ (fun i ↦ by rw [cBit_of_lt X Y i.isLt])
private lemma cBit_BH_eq {n : ℕ} {A : Fin n → Bool} {j : ℕ} (hj2 : j + 1 < n - 1) :
    cBit (prepend true A) (prepend true A) (j + 1) =
      if bitAt A j then cBit (pref A) (pref A) (j + 1) else 0 := by
  rw [cBit_of_lt _ _ (by omega), cBit_of_lt _ _ hj2, bitAt_of_lt A (by omega)]
  have hm := conwayMatch_prepend_self_mid_iff (A := A) true (k := ⟨j + 1, by omega⟩)
    (by dsimp; omega) (by dsimp; exact hj2)
  rw [show (⟨(⟨j + 1, by omega⟩ : Fin n).1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ from rfl] at hm
  cases hAj : A ⟨j, by omega⟩
  · simp [(conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hm, hAj]; simp)]
  · simp [conwayDelta_eq_congr (by simpa [hAj] using hm)]
private lemma cBit_ABH_eq {n : ℕ} {A : Fin n → Bool} {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < n - 1) :
    cBit A (prepend true A) j = if bitAt A j then cBit A A (j + 1) else 0 := by
  rw [cBit_of_lt _ _ (by omega), cBit_of_lt _ _ (by omega), bitAt_of_lt A (by omega)]
  have hm := conwayMatch_right_prepend_mid_iff (A := A) true (k := ⟨j, by omega⟩) hj1 hj2
  dsimp only [Fin.val_mk] at hm
  cases hAj : A ⟨j, by omega⟩
  · simp [(conwayDelta_eq_zero_iff _ _ _).mpr (by rw [hm, hAj]; simp)]
  · simp [conwayDelta_eq_congr (by simpa [hAj] using hm)]
private lemma cBit_pref_last_eq_BH {n : ℕ} (hn : 2 ≤ n) {A : Fin n → Bool}
    (hA0 : A ⟨0, by omega⟩ = true) :
    cBit (pref A) (pref A) (n - 2) = cBit (prepend true A) (prepend true A) (n - 1) :=
  cBit_eq_of_iff (by omega) (by omega)
    (by rw [conwayMatch_pref_last_iff hn, conwayMatch_prepend_self_last_iff hn, hA0])

private lemma nh_int_formula {n : ℕ} (hn : 4 ≤ n) {A : Fin n → Bool} (hne : prepend true A ≠ A) :
    ((autocorrelation (prepend true A) - conwayNumber (prepend true A) A : ℕ) : ℤ) -
        (2 : ℤ) ^ (n - 2) =
      ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) *
        (2 : ℤ) ^ (n - 3 - j) + cBit (prepend true A) (prepend true A) (n - 1) := by
  have hlt : autocorrelation (pref A) < autocorrelation (prepend true A) := by
    rw [← conwayNumber_prepend_left_eq (by omega) true hne]
    exact conwayNumber_lt_autocorrelation (by omega) hne
  rw [conwayNumber_prepend_left_eq (by omega) true hne, Int.ofNat_sub hlt.le,
    autocorrelation_def, autocorrelation_def, conwayNumber_int_eq, conwayNumber_int_eq,
    sum_range_split_last (by omega : 1 ≤ n), sum_range_split_first (by omega : 1 ≤ n - 1),
    sum_range_split_first (by omega : 1 ≤ n - 1), cBit_self_zero (by omega),
    cBit_self_zero (by omega), Nat.sub_zero, Nat.sub_zero, Nat.sub_self, pow_zero, one_mul,
    one_mul, mul_one, show n - 1 - 1 = n - 2 by omega]
  have hpow0 : (2 : ℤ) ^ (n - 1) - (2 : ℤ) ^ (n - 2) - (2 : ℤ) ^ (n - 2) = 0 := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']; ring
  have hsub : (∑ x ∈ Finset.range (n - 2),
        cBit (prepend true A) (prepend true A) (x + 1) * (2 : ℤ) ^ (n - 1 - (x + 1))) -
      (∑ x ∈ Finset.range (n - 2), cBit (pref A) (pref A) (x + 1) * (2 : ℤ) ^ (n - 2 - (x + 1))) =
      ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) *
        (2 : ℤ) ^ (n - 3 - j) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show n - 1 - (j + 1) = (n - 3 - j) + 1 by omega, pow_succ',
      show n - 2 - (j + 1) = n - 3 - j by omega, cBit_BH_eq (by omega)]
    cases bitAt A j <;> simp [sgnBit]; ring
  linarith

private lemma kh_int_formula {n : ℕ} (hn : 4 ≤ n) {A : Fin n → Bool}
    (hA0 : A ⟨0, by omega⟩ = true) (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false) :
    2 * ((autocorrelation (prepend true A) - conwayNumber (prepend true A) A : ℕ) : ℤ) -
        ((autocorrelation A - conwayNumber A (prepend true A) : ℕ) : ℤ) =
      ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) *
        (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j) +
      2 * (cBit (prepend true A) (prepend true A) (n - 1) + cBit A (prepend true A) (n - 2)) := by
  have hne := prepend_ne_of_nonconst (by omega) hT hF true
  have hNH := nh_int_formula hn hne
  have hltA := conwayNumber_lt_autocorrelation (by omega) hne.symm
  have hclast : cBit A (prepend true A) (n - 1) = cBit A A (n - 1) := cBit_eq_of_iff (by omega)
    (by omega) (by rw [conwayMatch_right_prepend_last_iff (by omega),
      conwayMatch_last_iff (by omega), hA0])
  have hd1 : cBit A A 1 = 0 := by
    rw [cBit_of_lt A A (by omega),
      (conwayDelta_eq_zero_iff _ _ _).mpr (not_conwayMatch_one_of_nonconst (by omega) hT hF)]; rfl
  have hc0 : cBit A (prepend true A) 0 = 0 := cBit_ne_zero (by omega) hne.symm
  have hA_split : (autocorrelation A : ℤ) = (2 : ℤ) ^ (n - 1) + (∑ j ∈ Finset.range (n - 2),
      cBit A A (j + 1) * (2 : ℤ) ^ (n - 2 - j)) + cBit A A (n - 1) := by
    rw [autocorrelation_def, conwayNumber_int_eq, sum_range_split_first (by omega : 1 ≤ n),
      sum_range_split_last (by omega : 1 ≤ n - 1), cBit_self_zero (by omega), one_mul,
      Nat.sub_zero, show n - 1 - 1 = n - 2 by omega, show n - 2 + 1 = n - 1 by omega,
      Nat.sub_self, pow_zero, mul_one,
      Finset.sum_congr rfl (fun j _ ↦ by rw [show n - 1 - (j + 1) = n - 2 - j by omega])]; ring
  have hC_split : (conwayNumber A (prepend true A) : ℤ) = (∑ j ∈ Finset.range (n - 2),
      2 * cBit A (prepend true A) j * (2 : ℤ) ^ (n - 2 - j)) +
      2 * cBit A (prepend true A) (n - 2) + cBit A (prepend true A) (n - 1) := by
    rw [conwayNumber_int_eq, sum_range_split_last (by omega : 1 ≤ n),
      sum_range_split_last (by omega : 1 ≤ n - 1), Nat.sub_self, pow_zero, mul_one,
      show n - 1 - 1 = n - 2 by omega, show n - 1 - (n - 2) = 1 by omega, pow_one,
      show ∑ j ∈ Finset.range (n - 2), cBit A (prepend true A) j * (2 : ℤ) ^ (n - 1 - j) =
        ∑ j ∈ Finset.range (n - 2), 2 * cBit A (prepend true A) j * (2 : ℤ) ^ (n - 2 - j) from
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_range] at hj; rw [show n - 1 - j = (n - 2 - j) + 1 by omega, pow_succ']
          ring]
    ring
  have hmul : 2 * (∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) *
        cBit (pref A) (pref A) (j + 1) * (2 : ℤ) ^ (n - 3 - j)) = ∑ j ∈ Finset.range (n - 2),
      sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) * (2 : ℤ) ^ (n - 2 - j) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; rw [show n - 2 - j = (n - 3 - j) + 1 by omega, pow_succ']; ring
  have hpow2 : 2 * (2 : ℤ) ^ (n - 2) = (2 : ℤ) ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
  have hcomb : (∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) *
        (2 : ℤ) ^ (n - 2 - j)) - ((∑ j ∈ Finset.range (n - 2), cBit A A (j + 1) *
        (2 : ℤ) ^ (n - 2 - j)) - ∑ j ∈ Finset.range (n - 2), 2 * cBit A (prepend true A) j *
        (2 : ℤ) ^ (n - 2 - j)) = ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) *
      (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · subst hj0; rw [hc0, hd1]; ring
    · rw [cBit_ABH_eq (by omega) (by omega)]; cases bitAt A j <;> (simp [sgnBit]; ring)
  rw [Int.ofNat_sub hltA.le]; linarith

private lemma necessity_const_absurd {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (hconst : A = (fun _ ↦ true) ∨ A = (fun _ ↦ false))
    (hle : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) ≤
      playerIWorstWinProb (by omega : 1 ≤ n) A) : False := by
  have htrue : ∀ A₀ : Fin n → Bool, A₀ = (fun _ ↦ true) →
      ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) ≤
        playerIWorstWinProb (by omega : 1 ≤ n) A₀ → False := by
    intro A₀ hA₀ hle₀; let B : Fin n → Bool := fun i ↦ decide (0 < i.1)
    have hne : B ≠ A₀ := fun h ↦ by
      have h0 := congrFun h ⟨0, by omega⟩; rw [hA₀] at h0; simp [B] at h0
    have hB_auto : autocorrelation B = 2 ^ (n - 1) := by
      rw [autocorrelation_def, conwayNumber_def, sum_fin_succ_eq (by omega),
        conwayDelta_self_zero (by omega), one_mul, Finset.sum_eq_zero (fun i _ ↦ by
          have hnot : ¬ conwayMatch B B ⟨i.1 + 1, by omega⟩ := by
            rw [conwayMatch_iff]; intro h; have h0 := h ⟨0, by dsimp; omega⟩; simp [B] at h0
          rw [(conwayDelta_eq_zero_iff _ _ _).mpr hnot, zero_mul]), add_zero]; rfl
    have hBA : conwayNumber B A₀ = 2 ^ (n - 1) - 1 := by
      rw [conwayNumber_def, sum_fin_succ_eq (by omega), conwayDelta_ne_zero (by omega) hne,
        zero_mul, zero_add, Finset.sum_congr rfl (fun i _ ↦ by
          rw [(conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_iff _ _ _).mpr fun j ↦ by
            rw [hA₀]; simp [B]), one_mul]), sum_fin_range_congr (n - 1) _
          (fun k ↦ 2 ^ (n - 1 - 1 - k)) (fun i ↦ by rw [show n - 1 - (i.1 + 1) = n - 1 - 1 - i.1
          by omega]), sum_range_two_pow_sub (n - 1)]
    have hA_auto : autocorrelation A₀ = 2 ^ n - 1 := by
      rw [autocorrelation_def, conwayNumber_def, sum_fin_range_congr n _ (fun k ↦ 2 ^ (n - 1 - k))
        (fun i ↦ by rw [(conwayDelta_eq_one_iff _ _ _).mpr ((conwayMatch_iff _ _ _).mpr
          fun j ↦ by rw [hA₀]), one_mul]), sum_range_two_pow_sub n]
    have hAB : conwayNumber A₀ B = 0 := by
      rw [conwayNumber_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : ¬ conwayMatch A₀ B i := by
        rw [conwayMatch_iff]; intro h; have h0 := h ⟨0, by omega⟩; rw [hA₀] at h0; simp [B] at h0
      rw [(conwayDelta_eq_zero_iff _ _ _).mpr hnot, zero_mul]
    have hprob := hle₀.trans (playerIWorstWinProb_le (by omega) hne)
    rw [penneyAnteWinProb_eq_conway (by omega) hne.symm, hB_auto, hBA, hA_auto, hAB,
      Nat.sub_zero] at hprob
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow; have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [show 2 ^ (n - 1) - (2 ^ (n - 1) - 1) = 1 by omega, ← Nat.cast_add,
      show 1 + (2 ^ n - 1) = 2 ^ n by omega, div_le_div_iff₀ (by positivity) (by positivity)]
      at hprob
    have : (2 ^ (n - 2) + 1) * 2 ^ n ≤ 1 * (3 * 2 ^ (n - 2) + 2) := by exact_mod_cast hprob
    have h4 : 2 ^ n = 4 * 2 ^ (n - 2) := by
      have h1 := two_pow_eq_two_mul_pred (k := n) (by omega)
      have h2 := two_pow_eq_two_mul_pred (k := n - 1) (by omega)
      rw [show n - 1 - 1 = n - 2 by omega] at h2; omega
    have h8 : 8 ≤ 2 ^ (n - 2) := by
      simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 3 ≤ n - 2)
    nlinarith
  rcases hconst with hT | hF
  · exact htrue A hT hle
  · refine htrue (not ∘ A) (funext fun i ↦ by rw [Function.comp_apply, hF]; rfl) ?_
    rwa [playerIWorstWinProb_comp_not (by omega)]

private lemma necessity_mBit_zero {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (hA0 : A ⟨0, by omega⟩ = true)
    (hNH_nonneg : 0 ≤ ∑ j ∈ Finset.range (n - 2),
      sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) * (2 : ℤ) ^ (n - 3 - j) +
      cBit (prepend true A) (prepend true A) (n - 1))
    (hkH_two : ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) *
        (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j) +
      2 * (cBit (prepend true A) (prepend true A) (n - 1) +
        cBit A (prepend true A) (n - 2)) = 2) :
    ∀ r : ℕ, 1 ≤ r → r ≤ n - 3 → cBit (pref A) (pref A) r = 0 := by
  let f : ℕ → ℤ := fun j ↦
    sgnBit (bitAt A j) * cBit (pref A) (pref A) (j + 1) * (2 : ℤ) ^ (n - 3 - j)
  let g : ℕ → ℤ := fun j ↦ sgnBit (bitAt A j) *
    (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j)
  change 0 ≤ ∑ j ∈ Finset.range (n - 2), f j +
    cBit (prepend true A) (prepend true A) (n - 1) at hNH_nonneg
  change ∑ j ∈ Finset.range (n - 2), g j + 2 * (cBit (prepend true A) (prepend true A) (n - 1) +
    cBit A (prepend true A) (n - 2)) = 2 at hkH_two
  intro r; induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr1 hr2; by_contra hne0
    have hm1 : cBit (pref A) (pref A) r = 1 := by
      rcases cBit_range (pref A) (pref A) r with h0 | h1 <;> [exact absurd h0 hne0; exact h1]
    have hm_prev : ∀ i : ℕ, 1 ≤ i → i < r → cBit (pref A) (pref A) i = 0 :=
      fun i hi1 hir ↦ ih i hir hi1 (by omega)
    have hd_prev : ∀ i : ℕ, 1 ≤ i → i < r → cBit A A i = 0 := fun i hi1 hir ↦ by
      have := dBit_le_mBit A (i := i) (by omega); have := hm_prev i hi1 hir
      rcases cBit_range A A i with h | h <;> omega
    have hAr : bitAt A r = true := by
      have hm_r := (conwayMatch_iff_bitAt _ _ ⟨r, by omega⟩).mp
        (conwayMatch_of_cBit_one (by omega : r < n - 1) hm1) 0 (by dsimp; omega)
      dsimp only [Fin.val_mk] at hm_r
      rwa [Nat.add_zero, bitAt_pref A (by omega), bitAt_pref A (by omega),
        bitAt_of_lt A (by omega : 0 < n), hA0] at hm_r
    have hkH_init : ∑ j ∈ Finset.range (r - 1), g j = 0 := Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; dsimp only [g]
      rw [hm_prev (j + 1) (by omega) (by omega), hd_prev (j + 1) (by omega) (by omega),
        add_zero, mul_zero, zero_mul]
    cases hAr_prev : bitAt A (r - 1)
    · have hNH_init : ∑ j ∈ Finset.range (r - 1), f j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [f]
        rw [hm_prev (j + 1) (by omega) (by omega), mul_zero, zero_mul]
      have hNH_split : ∑ j ∈ Finset.range (n - 2), f j =
          -(2 : ℤ) ^ (n - 2 - r) + ∑ j ∈ Finset.Ico r (n - 2), f j := by
        rw [sum_range_split_mid hr1 (by omega : r ≤ n - 2), hNH_init, zero_add]
        dsimp only [f]; rw [hAr_prev, sgnBit, show r - 1 + 1 = r by omega, hm1,
          show n - 3 - (r - 1) = n - 2 - r by omega]; simp
      have hf_le : ∀ j ∈ Finset.Ico r (n - 2), f j ≤ (2 : ℤ) ^ (n - 3 - j) := fun j hj ↦ by
        rw [Finset.mem_Ico] at hj; dsimp only [f]
        nlinarith [sgnBit_mul_cBit_le_one (pref A) (pref A) (bitAt A j) (j + 1),
          show (0 : ℤ) < (2 : ℤ) ^ (n - 3 - j) by positivity]
      have hNH_geom := sum_Ico_two_pow_sub r (n - 2 - r) (n - 3) (by omega)
      rw [show r + (n - 2 - r) = n - 2 by omega, show n - 3 + 1 - r = n - 2 - r by omega,
        show n - 3 + 1 - (n - 2) = 0 by omega, pow_zero] at hNH_geom
      have hle_sum := Finset.sum_le_sum hf_le
      have hb_le := cBit_le_one (prepend true A) (prepend true A) (n - 1)
      have hNH_tail_eq : ∑ j ∈ Finset.Ico r (n - 2), f j =
          ∑ j ∈ Finset.Ico r (n - 2), (2 : ℤ) ^ (n - 3 - j) := by linarith
      have hb_eq : cBit (prepend true A) (prepend true A) (n - 1) = 1 := by linarith
      have hm_n3 : cBit (pref A) (pref A) (n - 3) = 1 := by
        by_cases hr_n3 : r = n - 3
        · exact hr_n3 ▸ hm1
        · have htj := ((Finset.sum_eq_sum_iff_of_le hf_le).mp hNH_tail_eq) (n - 4)
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          dsimp only [f] at htj; rw [show n - 4 + 1 = n - 3 by omega] at htj
          have hcoef : sgnBit (bitAt A (n - 4)) * cBit (pref A) (pref A) (n - 3) = 1 := by
            nlinarith [show (0 : ℤ) < (2 : ℤ) ^ (n - 3 - (n - 4)) by positivity]
          cases hAj : bitAt A (n - 4) <;>
            rcases cBit_range (pref A) (pref A) (n - 3) with h | h <;>
            simp [sgnBit, hAj, h] at hcoef; exact h
      have hAn2 : A ⟨n - 2, by omega⟩ = true :=
        (conwayMatch_prepend_self_last_iff (by omega) true).mp
          (conwayMatch_of_cBit_one (by omega : n - 1 < n) hb_eq)
      have hA1 : A ⟨1, by omega⟩ = true := by
        have hm' := (conwayMatch_iff_bitAt _ _ ⟨n - 3, by omega⟩).mp
          (conwayMatch_of_cBit_one (by omega : n - 3 < n - 1) hm_n3) 1 (by dsimp; omega)
        dsimp only [Fin.val_mk] at hm'
        rwa [show n - 3 + 1 = n - 2 by omega, bitAt_pref A (by omega), bitAt_pref A (by omega),
          bitAt_of_lt A (by omega), bitAt_of_lt A (by omega), hAn2, eq_comm] at hm'
      have hd_n2_eq : cBit A A (n - 2) = cBit A A (n - 1) := cBit_eq_of_iff (by omega) (by omega)
        (by rw [conwayMatch_penult_iff (by omega) (hA0.trans hAn2.symm),
          conwayMatch_last_iff (by omega), hA0, hA1])
      have hc_n2_eq : cBit A (prepend true A) (n - 2) = cBit A A (n - 1) := by
        rw [cBit_ABH_eq (by omega) (by omega), bitAt_of_lt A (by omega), hAn2]
        simp [show n - 2 + 1 = n - 1 by omega]
      have hm_n2_eq := (cBit_pref_last_eq_BH (by omega) hA0).trans hb_eq
      rw [sum_range_split_last (by omega : 1 ≤ n - 2), show n - 2 - 1 = n - 3 by omega] at hkH_two
      have hdvd_init : (4 : ℤ) ∣ ∑ j ∈ Finset.range (n - 3), g j := Finset.dvd_sum fun j hj ↦ by
        rw [Finset.mem_range] at hj; dsimp only [g]
        have hd : 2 ^ 2 ∣ 2 ^ (n - 2 - j) := Nat.pow_dvd_pow 2 (by omega)
        exact dvd_mul_of_dvd_right (by exact_mod_cast hd) _
      have hdvd_tail : (4 : ℤ) ∣ g (n - 3) + 2 * (cBit (prepend true A) (prepend true A) (n - 1) +
            cBit A (prepend true A) (n - 2)) := by
        dsimp only [g]; rw [show n - 3 + 1 = n - 2 by omega, show n - 2 - (n - 3) = 1 by omega,
          pow_one, hm_n2_eq, hd_n2_eq, hb_eq, hc_n2_eq]
        cases bitAt A (n - 3)
        · rw [sgnBit_false]; exact ⟨0, by ring⟩
        · rw [sgnBit_true]; exact ⟨1 + cBit A A (n - 1), by ring⟩
      have hdvd4 : (4 : ℤ) ∣ 2 := by rw [← hkH_two, add_assoc]; exact dvd_add hdvd_init hdvd_tail
      omega
    · have hkH_term_r : 0 ≤ g r := by
        dsimp only [g]; rw [hAr, sgnBit_true, one_mul]
        exact mul_nonneg (add_nonneg (cBit_nonneg _ _ _) (cBit_nonneg _ _ _)) (by positivity)
      have hkH_tail_ge : -(∑ j ∈ Finset.Ico (r + 1) (n - 2), (2 : ℤ) ^ (n - 1 - j)) ≤
          ∑ j ∈ Finset.Ico (r + 1) (n - 2), g j := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj; dsimp only [g]
        have hpow : (2 : ℤ) ^ (n - 1 - j) = 2 * (2 : ℤ) ^ (n - 2 - j) := by
          rw [show n - 1 - j = (n - 2 - j) + 1 by omega, pow_succ']
        nlinarith [neg_two_le_sgnBit_mul_add (pref A) (pref A) A A (bitAt A j) (j + 1),
          show (0 : ℤ) < (2 : ℤ) ^ (n - 2 - j) by positivity]
      have hgeom_tail := sum_Ico_two_pow_sub (r + 1) (n - 2 - (r + 1)) (n - 1) (by omega)
      rw [show r + 1 + (n - 2 - (r + 1)) = n - 2 by omega,
        show n - 1 + 1 - (r + 1) = n - 1 - r by omega,
        show n - 1 + 1 - (n - 2) = 2 by omega] at hgeom_tail
      norm_num at hgeom_tail
      have hkH_prev_ge : (2 : ℤ) ^ (n - 1 - r) ≤ g (r - 1) := by
        dsimp only [g]; rw [hAr_prev, sgnBit_true, one_mul, show r - 1 + 1 = r by omega, hm1,
          show n - 2 - (r - 1) = n - 1 - r by omega]
        nlinarith [cBit_nonneg A A r, show (0 : ℤ) < (2 : ℤ) ^ (n - 1 - r) by positivity]
      have hIco_r : Finset.Ico r (n - 2) = insert r (Finset.Ico (r + 1) (n - 2)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [sum_range_split_mid hr1 (by omega : r ≤ n - 2), hkH_init, zero_add, hIco_r,
        Finset.sum_insert (by simp)] at hkH_two
      linarith [cBit_nonneg (prepend true A) (prepend true A) (n - 1),
        cBit_nonneg A (prepend true A) (n - 2)]

private lemma csirikBranch1_of_le_A0_true {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (hA0 : A ⟨0, by omega⟩ = true) (hT : A ≠ fun _ ↦ true) (hF : A ≠ fun _ ↦ false)
    (hle : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) ≤
      playerIWorstWinProb (by omega : 1 ≤ n) A) : IsCsirikBranch1 A := by
  have hneH := prepend_ne_of_nonconst (by omega) hT hF true
  have hneF := prepend_ne_of_nonconst (by omega) hT hF false
  set NH : ℕ := autocorrelation (prepend true A) - conwayNumber (prepend true A) A
  set DH : ℕ := autocorrelation A - conwayNumber A (prepend true A)
  set NT : ℕ := autocorrelation (prepend false A) - conwayNumber (prepend false A) A
  set DT : ℕ := autocorrelation A - conwayNumber A (prepend false A)
  set kH : ℤ := 2 * (NH : ℤ) - (DH : ℤ); set kT : ℤ := 2 * (NT : ℤ) - (DT : ℤ)
  have hk_step : ∀ {B : Fin n → Bool}, B ≠ A →
      let N := autocorrelation B - conwayNumber B A; let D := autocorrelation A - conwayNumber A B
      (1 : ℤ) ≤ 2 * (N : ℤ) - (D : ℤ) ∧
        (N : ℤ) ≤ ((2 ^ (n - 2) + 1 : ℕ) : ℤ) * (2 * (N : ℤ) - (D : ℤ)) := by
    intro B hne N D
    have hN_pos : 0 < N := Nat.sub_pos_of_lt (conwayNumber_lt_autocorrelation (by omega) hne)
    have hprob := hle.trans (playerIWorstWinProb_le (by omega) hne)
    rw [penneyAnteWinProb_eq_conway (by omega) hne.symm,
      div_le_div_iff₀ (by positivity) (by norm_cast; omega)] at hprob
    have hint : ((2 ^ (n - 2) + 1 : ℕ) : ℤ) * ((N : ℤ) + (D : ℤ)) ≤
        (N : ℤ) * ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℤ) := by exact_mod_cast hprob
    have hbd : (N : ℤ) ≤ ((2 ^ (n - 2) + 1 : ℕ) : ℤ) * (2 * (N : ℤ) - (D : ℤ)) := by
      push_cast at hint ⊢; linarith
    exact ⟨by nlinarith [show (0 : ℤ) < N by exact_mod_cast hN_pos], hbd⟩
  obtain ⟨_, hkH_bound⟩ := hk_step hneH; obtain ⟨_, hkT_bound⟩ := hk_step hneF
  have hsumN := sum_conwayNumber_prepend_diff (by omega) hT hF
  have hsum_k : kH + kT = 3 := by
    have hN_int : (NH : ℤ) + (NT : ℤ) = (2 : ℤ) ^ (n - 1) + 1 := by exact_mod_cast hsumN
    have hD_int : (DH : ℤ) + (DT : ℤ) = (2 : ℤ) ^ n - 1 := by
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      exact_mod_cast sum_right_prepend_diff (by omega) hT hF
    have hpow : (2 : ℤ) ^ n = 2 * (2 : ℤ) ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
    dsimp [kH, kT]; linarith
  have hDH_even : 2 ∣ DH := by
    have hmA := conwayNumber_mod_two (by omega) A A
    have hmAB := conwayNumber_mod_two (by omega) A (prepend true A)
    have hlt := (conwayNumber_lt_autocorrelation (by omega) hneH.symm).le
    rw [← autocorrelation_def] at hmA
    rw [conwayDelta_eq_congr (by rw [conwayMatch_right_prepend_last_iff (by omega),
      conwayMatch_last_iff (by omega), hA0] : conwayMatch A (prepend true A) ⟨n - 1, by omega⟩ ↔
        conwayMatch A A ⟨n - 1, by omega⟩)] at hmAB; omega
  have hkH_eq : kH = 2 := by
    obtain ⟨m, hm⟩ := hDH_even
    have hkH_even : (2 : ℤ) ∣ kH := ⟨(NH : ℤ) - (m : ℤ), by dsimp [kH]; omega⟩
    obtain ⟨q, hq⟩ := hkH_even; omega
  have hNT_le : NT ≤ 2 ^ (n - 2) + 1 := by
    have hkT_eq : 2 * (NT : ℤ) - (DT : ℤ) = 1 := by change kT = 1; omega
    rw [hkT_eq, mul_one] at hkT_bound; exact_mod_cast hkT_bound
  have hNH_ge : 2 ^ (n - 2) ≤ NH := by
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := two_pow_eq_two_mul_pred (by omega)
    omega
  have hkH_two : ∑ j ∈ Finset.range (n - 2), sgnBit (bitAt A j) *
        (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j) +
      2 * (cBit (prepend true A) (prepend true A) (n - 1) +
        cBit A (prepend true A) (n - 2)) = 2 := by
    have hkH_form := kh_int_formula (by omega) hA0 hT hF; change kH = _ at hkH_form; linarith
  have hm_zero := necessity_mBit_zero hn hA0
    (by have hNH_eq := nh_int_formula (by omega) hneH
        have hNH_int : (2 : ℤ) ^ (n - 2) ≤ (NH : ℤ) := by exact_mod_cast hNH_ge
        change (NH : ℤ) - (2 : ℤ) ^ (n - 2) = _ at hNH_eq; linarith) hkH_two
  have hd_zero : ∀ r : ℕ, 1 ≤ r → r ≤ n - 3 → cBit A A r = 0 := fun r hr1 hr2 ↦ by
    have := dBit_le_mBit A (i := r) (by omega); have := hm_zero r hr1 hr2
    rcases cBit_range A A r with h | h <;> omega
  have hkH_init : ∑ j ∈ Finset.range (n - 3), sgnBit (bitAt A j) *
      (cBit (pref A) (pref A) (j + 1) + cBit A A (j + 1)) * (2 : ℤ) ^ (n - 2 - j) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [hm_zero (j + 1) (by omega) (by omega),
        hd_zero (j + 1) (by omega) (by omega), add_zero, mul_zero, zero_mul]
  rw [sum_range_split_last (by omega : 1 ≤ n - 2), show n - 2 - 1 = n - 3 by omega, hkH_init,
    zero_add, bitAt_of_lt A (by omega), show n - 3 + 1 = n - 2 by omega,
    show n - 2 - (n - 3) = 1 by omega, pow_one] at hkH_two
  have hm_n2_eq := cBit_pref_last_eq_BH (by omega) hA0
  have hdiv2 : sgnBit (A ⟨n - 3, by omega⟩) *
        (cBit (pref A) (pref A) (n - 2) + cBit A A (n - 2)) +
      cBit (prepend true A) (prepend true A) (n - 1) + cBit A (prepend true A) (n - 2) = 1 := by
    linarith
  have hb_n1 : cBit (prepend true A) (prepend true A) (n - 1) = 1 := by
    rcases cBit_range (prepend true A) (prepend true A) (n - 1) with hb0 | hb1
    · have hm0 : cBit (pref A) (pref A) (n - 2) = 0 := by linarith
      have hd0 : cBit A A (n - 2) = 0 := by
        have := dBit_le_mBit A (i := n - 2) (by omega)
        rcases cBit_range A A (n - 2) with h | h <;> omega
      have hAn2_false : A ⟨n - 2, by omega⟩ = false := by
        have hnot := not_conwayMatch_of_cBit_zero (by omega : n - 1 < n) hb0
        rw [conwayMatch_prepend_self_last_iff (by omega)] at hnot
        exact Bool.eq_false_iff.mpr hnot
      have hc0 : cBit A (prepend true A) (n - 2) = 0 := by
        rw [cBit_ABH_eq (by omega) (by omega), bitAt_of_lt A (by omega), hAn2_false]; rfl
      rw [hb0, hm0, hd0, hc0] at hdiv2; simp at hdiv2
    · exact hb1
  have hAn2 : A ⟨n - 2, by omega⟩ = true := (conwayMatch_prepend_self_last_iff (by omega) true).mp
    (conwayMatch_of_cBit_one (by omega : n - 1 < n) hb_n1)
  have hm_n2 : cBit (pref A) (pref A) (n - 2) = 1 := by linarith
  have hc_n2 : cBit A (prepend true A) (n - 2) = cBit A A (n - 1) := by
    rw [cBit_ABH_eq (by omega) (by omega), bitAt_of_lt A (by omega), hAn2]
    simp [show n - 2 + 1 = n - 1 by omega]
  rw [hb_n1, hm_n2, hc_n2] at hdiv2
  have hAn3 : A ⟨n - 3, by omega⟩ = false := by
    cases h3 : A ⟨n - 3, by omega⟩
    · rfl
    · rw [h3, sgnBit_true, one_mul] at hdiv2
      rcases cBit_range A A (n - 2) with h | h <;>
        rcases cBit_range A A (n - 1) with h' | h' <;> omega
  rw [hAn3, sgnBit_false, neg_mul] at hdiv2
  have hd_n2 : cBit A A (n - 2) = 0 := by
    rcases cBit_range A A (n - 2) with h | h <;>
      rcases cBit_range A A (n - 1) with h' | h' <;> omega
  have hAn1 : A ⟨n - 1, by omega⟩ = true := ((conwayMatch_last_iff (by omega) A).mp
    (conwayMatch_of_cBit_one (by omega : n - 1 < n) (by linarith))).trans hA0
  have hA1 : A ⟨1, by omega⟩ = false := by
    have hnot := not_conwayMatch_of_cBit_zero (by omega : n - 2 < n) hd_n2
    rw [conwayMatch_penult_iff (by omega) (hA0.trans hAn2.symm), hAn1] at hnot
    exact Bool.eq_false_iff.mpr fun h ↦ hnot h.symm
  refine ⟨hn, hA0, hA1, hAn3, hAn2, hAn1, ?_⟩
  rw [show n - 2 = (n - 1) - 1 by omega]
  refine autocorrelation_eq_two_pow_add_one (by omega) (fun i ↦ not_conwayMatch_of_cBit_zero
    (by omega : i.1 + 1 < n - 1) (hm_zero (i.1 + 1) (by omega) (by omega))) ?_
  rw [show (⟨n - 1 - 1, by omega⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ from
    Fin.ext (by dsimp; omega)]
  exact conwayMatch_of_cBit_one (by omega : n - 2 < n - 1) hm_n2

private lemma csirikForm_of_le_worstWinProb {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (hle : ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) ≤
      playerIWorstWinProb (by omega : 1 ≤ n) A) : IsCsirikForm A := by
  by_cases hconst : A = (fun _ ↦ true) ∨ A = (fun _ ↦ false)
  · exact False.elim (necessity_const_absurd hn hconst hle)
  · push Not at hconst; cases h0 : A ⟨0, by omega⟩
    · right; exact csirikBranch1_of_le_A0_true hn (by simp [Function.comp_apply, h0])
        (fun h ↦ hconst.2 (funext fun i ↦ by simpa using congrFun h i))
        (fun h ↦ hconst.1 (funext fun i ↦ by simpa using congrFun h i))
        (by rwa [playerIWorstWinProb_comp_not (by omega)])
    · left; exact csirikBranch1_of_le_A0_true hn h0 hconst.1 hconst.2 hle

end Necessity

section WitnessAndCharacterization

private def csirikWitness (n : ℕ) : Fin n → Bool :=
  fun i ↦ decide (i.1 = 0 ∨ i.1 = n - 2 ∨ i.1 = n - 1)
private lemma csirikWitness_isCsirikBranch1 {n : ℕ} (hn : 5 ≤ n) :
    IsCsirikBranch1 (csirikWitness n) := by
  refine ⟨hn, by simp [csirikWitness], by simp [csirikWitness]; omega,
    by simp [csirikWitness]; omega, by simp [csirikWitness], by simp [csirikWitness], ?_⟩
  rw [show n - 2 = (n - 1) - 1 by omega]
  refine autocorrelation_eq_two_pow_add_one (by omega) (fun i ↦ ?_) ?_ <;>
    rw [conwayMatch_iff_bitAt]
  · intro h; have h0 := h 0 (by dsimp; omega); dsimp only [Fin.val_mk] at h0
    rw [Nat.add_zero, bitAt_pref _ (by omega), bitAt_pref _ (by omega),
      bitAt_of_lt _ (by omega), bitAt_of_lt _ (by omega)] at h0
    simp [csirikWitness] at h0; omega
  · intro j hj; dsimp only [Fin.val_mk] at hj; obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, bitAt_pref _ (by omega), bitAt_pref _ (by omega),
      bitAt_of_lt _ (by omega), bitAt_of_lt _ (by omega)]
    simp [csirikWitness]; omega

private lemma isCsirikForm_iff {n : ℕ} (hn : 5 ≤ n) (A : Fin n → Bool) :
    IsCsirikForm A ↔
      ((A ⟨0, by omega⟩ = true ∧ A ⟨1, by omega⟩ = false ∧ A ⟨n - 3, by omega⟩ = false ∧
        A ⟨n - 2, by omega⟩ = true ∧ A ⟨n - 1, by omega⟩ = true) ∨
       (A ⟨0, by omega⟩ = false ∧ A ⟨1, by omega⟩ = true ∧ A ⟨n - 3, by omega⟩ = true ∧
        A ⟨n - 2, by omega⟩ = false ∧ A ⟨n - 1, by omega⟩ = false)) ∧
      autocorrelation (fun i : Fin (n - 1) ↦ A ⟨i.1, by omega⟩) = 2 ^ (n - 2) + 1 := by
  refine ⟨?_, ?_⟩
  · rintro (⟨_, h0, h1, h3', h2', h3, ha⟩ | ⟨_, h0, h1, h3', h2', h3, ha⟩)
    · exact ⟨Or.inl ⟨h0, h1, h3', h2', h3⟩, ha⟩
    · simp only [Function.comp_apply, Bool.not_eq_true', Bool.not_eq_false'] at h0 h1 h3' h2' h3
      rw [pref_comp_not, autocorrelation_comp_not] at ha
      exact ⟨Or.inr ⟨h0, h1, h3', h2', h3⟩, ha⟩
  · rintro ⟨⟨h0, h1, h3', h2', h3⟩ | ⟨h0, h1, h3', h2', h3⟩, ha⟩
    · exact Or.inl ⟨hn, h0, h1, h3', h2', h3, ha⟩
    · exact Or.inr ⟨hn, by simp [h0], by simp [h1], by simp [h3'], by simp [h2'], by simp [h3],
        by rw [pref_comp_not, autocorrelation_comp_not]; exact ha⟩

/-- Characterization of optimal Player I strategies for length `n ≥ 5`
(``, Csirik 1992 Corollary 4). -/
theorem prop_csirik_optimal_strategies {n : ℕ} (hn : 5 ≤ n) (A : Fin n → Bool) :
    IsOptimalPlayerIStrategy n A ↔
      ((A ⟨0, by omega⟩ = true ∧ A ⟨1, by omega⟩ = false ∧
        A ⟨n - 3, by omega⟩ = false ∧ A ⟨n - 2, by omega⟩ = true ∧
        A ⟨n - 1, by omega⟩ = true) ∨
       (A ⟨0, by omega⟩ = false ∧ A ⟨1, by omega⟩ = true ∧
        A ⟨n - 3, by omega⟩ = true ∧ A ⟨n - 2, by omega⟩ = false ∧
        A ⟨n - 1, by omega⟩ = false)) ∧
      autocorrelation (fun i : Fin (n - 1) ↦ A ⟨i.1, by omega⟩) = 2 ^ (n - 2) + 1 := by
  rw [← isCsirikForm_iff hn A, isOptimalPlayerIStrategy_iff (by omega : 1 ≤ n) A]
  let q : ℝ := ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ)
  have hwit : playerIWorstWinProb (by omega : 1 ≤ n) (csirikWitness n) = q :=
    playerIWorstWinProb_eq_csirik_of_branch1 (csirikWitness_isCsirikBranch1 hn)
  refine ⟨fun hopt ↦ csirikForm_of_le_worstWinProb hn
    (by change q ≤ _; rw [← hwit]; exact hopt _), fun hform A' ↦ ?_⟩
  rw [playerIWorstWinProb_eq_csirik_of_form hn hform]
  by_cases hA' : IsCsirikForm A'
  · exact (playerIWorstWinProb_eq_csirik_of_form hn hA').le
  · by_contra hgt; push Not at hgt; exact hA' (csirikForm_of_le_worstWinProb hn hgt.le)

/-- Unfolded characterization of `IsCsirikCore` for `m ≥ 2`. -/
lemma isCsirikCore_iff {m : ℕ} (hm : 2 ≤ m) (A : Fin m → Bool) :
    IsCsirikCore m A ↔
      A ⟨0, by omega⟩ = true ∧ A ⟨1, by omega⟩ = false ∧
      A ⟨m - 2, by omega⟩ = false ∧ A ⟨m - 1, by omega⟩ = true ∧
      autocorrelation A = 2 ^ (m - 1) + 1 := by
  rw [isCsirikCore_def]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hm, h⟩⟩

/-- Bridge equivalence connecting optimal Player I strategies of length `n ≥ 5` to
`IsCsirikCore (n - 1)` on the `(n - 1)`-bit prefix (or its bitwise negation). -/
theorem isOptimalPlayerIStrategy_iff_csirikCore {n : ℕ} (hn : 5 ≤ n) (A : Fin n → Bool) :
    IsOptimalPlayerIStrategy n A ↔
      (IsCsirikCore (n - 1) (fun i : Fin (n - 1) ↦ A ⟨i.1, by omega⟩) ∧
        A ⟨n - 1, by omega⟩ = true) ∨
      (IsCsirikCore (n - 1) (fun i : Fin (n - 1) ↦ !A ⟨i.1, by omega⟩) ∧
        A ⟨n - 1, by omega⟩ = false) := by
  rw [prop_csirik_optimal_strategies hn A, isCsirikCore_iff (by omega : 2 ≤ n - 1),
    isCsirikCore_iff (by omega : 2 ≤ n - 1)]
  have ha : autocorrelation (fun i : Fin (n - 1) ↦ !A ⟨i.1, by omega⟩) =
      autocorrelation (fun i : Fin (n - 1) ↦ A ⟨i.1, by omega⟩) :=
    autocorrelation_comp_not (fun i : Fin (n - 1) ↦ A ⟨i.1, by omega⟩)
  have e1 : (⟨n - 1 - 2, by omega⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext (by dsimp; omega)
  dsimp only [Fin.val_mk]
  simp only [e1, show n - 1 - 1 = n - 2 by omega, ha, Bool.not_eq_true', Bool.not_eq_false']
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨h0, h1, h3', h2', h3⟩ | ⟨h0, h1, h3', h2', h3⟩), hauto⟩
    · exact Or.inl ⟨⟨h0, h1, h3', h2', hauto⟩, h3⟩
    · exact Or.inr ⟨⟨h0, h1, h3', h2', hauto⟩, h3⟩
  · rintro (⟨⟨h0, h1, h3', h2', hauto⟩, h3⟩ | ⟨⟨h0, h1, h3', h2', hauto⟩, h3⟩)
    · exact ⟨Or.inl ⟨h0, h1, h3', h2', h3⟩, hauto⟩
    · exact ⟨Or.inr ⟨h0, h1, h3', h2', h3⟩, hauto⟩

/-- Exact worst-case winning probability of an optimal Player I strategy for `n ≥ 5`
(``). -/
theorem prop_csirik_winning_probability {n : ℕ} (hn : 5 ≤ n) {A : Fin n → Bool}
    (hopt : IsOptimalPlayerIStrategy n A) :
    playerIWorstWinProb (by omega : 1 ≤ n) A =
      ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) :=
  playerIWorstWinProb_eq_csirik_of_form hn
    ((isCsirikForm_iff hn A).mpr ((prop_csirik_optimal_strategies hn A).mp hopt))

/-- Player II's winning probability under optimal play by both players for `n ≥ 5`
(``). -/
theorem poptopt_formula {n : ℕ} (hn : 5 ≤ n) :
    pOptOpt (by omega : 1 ≤ n) =
      ((2 ^ (n - 1) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) := by
  rw [pOptOpt_def]
  have hdiff : 1 - ((2 ^ (n - 2) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) =
      ((2 ^ (n - 1) + 1 : ℕ) : ℝ) / ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ) := by
    push_cast; rw [show (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']]
    field_simp; ring
  have hwit_opt : IsOptimalPlayerIStrategy n (csirikWitness n) :=
    (prop_csirik_optimal_strategies hn (csirikWitness n)).mpr
      ((isCsirikForm_iff hn (csirikWitness n)).mp (Or.inl (csirikWitness_isCsirikBranch1 hn)))
  have hprob := prop_csirik_winning_probability hn hwit_opt
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun A _ ↦ ?_)
  · have := playerIWorstWinProb_add_playerIIBestWinProb (by omega : 1 ≤ n) (csirikWitness n)
    have := Finset.inf'_le (playerIIBestWinProb (by omega : 1 ≤ n))
      (Finset.mem_univ (csirikWitness n)); linarith
  · have := ((isOptimalPlayerIStrategy_iff (by omega : 1 ≤ n) (csirikWitness n)).mp hwit_opt) A
    have := playerIWorstWinProb_add_playerIIBestWinProb (by omega : 1 ≤ n) A; linarith

/-- Alternate form of `pOptOpt` showing convergence to `2 / 3` from below
(``). -/
theorem poptopt_formula_sub {n : ℕ} (hn : 5 ≤ n) :
    pOptOpt (by omega : 1 ≤ n) = 2 / 3 - 1 / (3 * ((3 * 2 ^ (n - 2) + 2 : ℕ) : ℝ)) := by
  rw [poptopt_formula hn]; push_cast
  rw [show (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']]
  field_simp; ring

end WitnessAndCharacterization

end Papers.arxiv_2107_06952
