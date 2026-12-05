module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.PrimalRefinement
public import Papers.arxiv_2112_14272.SymmetryFactorization

import Mathlib.Data.List.Perm.Basic

/-!
# Unique Factorization without Cancellation and Entry-Count Bounds

This module completes the formalization of Section 5.6 of Seung-Yeal Ha, Dohyun Kim, and Hansol
Park, *An algebraic approach for the weak coupling of multiple Lohe tensor models*
(`arXiv:2112.14272v1`). Using `CharSymbolQuot.primal_refinement`, we deduce that irreducibles in
`CharSymbolQuot N` coincide with monoid primes and that multiplication cancels up to units
(`Associated`), establish existence and uniqueness of prime factorizations up to permutation and
units without `IsCancelMul`, and prove the entry-count and cost-reduction bounds of Remark 2
together with a sharpness counterexample under standing normalization `d_i ≥ 2` when `1 ≤ rank`
is omitted.

## Main declarations

- `Papers.arxiv_2112_14272.CharSymbolQuot.irreducible_iff_isMonoidPrime`:
  equivalence of `Irreducible` and `IsMonoidPrime` in `CharSymbolQuot N`.
- `Papers.arxiv_2112_14272.CharSymbolQuot.associated_of_irreducible_mul`,
  `Papers.arxiv_2112_14272.CharSymbolQuot.associated_of_mul_eq_mul`:
  cancellation up to units (`a * b = a * c → Associated b c`) without `IsCancelMul`.
- `Papers.arxiv_2112_14272.CharSymbolQuot.exists_irreducible_factorization`,
  `Papers.arxiv_2112_14272.CharSymbolQuot.unique_prime_factorization`,
  `Papers.arxiv_2112_14272.charSymbolQuot_unique_factorization`:
  existence and uniqueness of factorization up to order and units.
- `Papers.arxiv_2112_14272.prod_ge_two_pow_sum_le`,
  `Papers.arxiv_2112_14272.prod_ge_two_pow_sum_le_real`,
  `Papers.arxiv_2112_14272.CharSymbol.size_prod_listProd`,
  `Papers.arxiv_2112_14272.CharSymbol.entryCount_sum_le`,
  `Papers.arxiv_2112_14272.CharSymbol.entryCount_sum_le_real`,
  `Papers.arxiv_2112_14272.CharSymbol.entryCount_ratio_le`:
  entry-count and cost-reduction bounds of Remark 2.
- `Papers.arxiv_2112_14272.entryCountBound_false_without_rank_pos`:
  sharpness counterexample under standing `d_i ≥ 2` showing Remark 2 fails when rank-0
  units (`size = []`, `#([]) = 1`) are allowed.

## Source correspondence

- `main.tex` Section 5.6 (lines 1887–1937).

## Source discrepancy notes

- In Section 5.6 (`main.tex` lines 1898–1908), the unique-factorization corollary invokes
  Lemma 5.5, which assumes cancellativity, whereas `CharSymbolQuot 1` is not
  cancellative via index-shuffling symmetries on positive-rank factors
  (`charSymbolQuot_not_isCancelMul`). Unique factorization up to permutation and units is proved
  unconditionally here via `CharSymbolQuot.primal_refinement`.
- In Remark 2 (`main.tex` lines 1918–1936), under the standing convention `d_i ≥ 2`
  (`CharSymbol.IsNormalized`, `main.tex:401–406`), rank-0 normalized units (`size = []`) have
  entry count `1`, so positive rank (`1 ≤ rank`) is also necessary for the entry-count and ratio
  bounds (`entryCountBound_false_without_rank_pos`).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

noncomputable section

namespace Papers.arxiv_2112_14272

namespace CharSymbolQuot

/-- In `CharSymbolQuot N`, irreducible elements coincide with monoid primes (`IsMonoidPrime`). -/
theorem irreducible_iff_isMonoidPrime {N : ℕ} (p : CharSymbolQuot N) :
    Irreducible p ↔ IsMonoidPrime p := by
  constructor
  · intro hp
    refine ⟨hp.not_isUnit, fun a b ⟨c, hc⟩ ↦ ?_⟩
    obtain ⟨x, y, z, w, rfl, rfl, hpx, _⟩ := primal_refinement a b p c hc
    rcases hp.isUnit_or_isUnit hpx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · refine Or.inr ⟨↑u⁻¹ * w, ?_⟩
      calc
        z * w = (↑u⁻¹ * (↑u * z)) * w := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (↑u⁻¹ * p) * w := by rw [← hpx]
        _ = p * (↑u⁻¹ * w) := by rw [mul_comm (↑u⁻¹) p, mul_assoc]
    · refine Or.inl ⟨↑u⁻¹ * y, ?_⟩
      calc
        x * y = (x * (↑u * ↑u⁻¹)) * y := by rw [Units.mul_inv, mul_one]
        _ = ((x * ↑u) * ↑u⁻¹) * y := by rw [← mul_assoc x (↑u) (↑u⁻¹)]
        _ = p * (↑u⁻¹ * y) := by rw [← hpx, mul_assoc]
  · intro hp
    refine ⟨hp.not_isUnit, fun a b hab ↦ ?_⟩
    have hdvd : p ∣ a * b := ⟨1, by rw [hab, mul_one]⟩
    rcases hp.dvd_or_dvd hdvd with ⟨c, hc⟩ | ⟨c, hc⟩
    · have hrank := congrArg rank hab; rw [rank_mul, hc, rank_mul] at hrank
      exact Or.inr ((isUnit_iff_rank_eq_zero b).mpr (by omega))
    · have hrank := congrArg rank hab; rw [rank_mul, hc, rank_mul] at hrank
      exact Or.inl ((isUnit_iff_rank_eq_zero a).mpr (by omega))

/-- Cancellation up to units for an irreducible left factor in `CharSymbolQuot N`. -/
theorem associated_of_irreducible_mul {N : ℕ} {p b c : CharSymbolQuot N}
    (hp : Irreducible p) (h : p * b = p * c) : Associated b c := by
  obtain ⟨x, y, z, w, hpx, hbw, hpz, hcw⟩ := primal_refinement p b p c h
  rcases hp.isUnit_or_isUnit hpx with ⟨u, rfl⟩ | hy
  · have hyz : y = z := by
      calc y = ↑u⁻¹ * (↑u * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u⁻¹ * (↑u * z) := by rw [← hpx, hpz]
        _ = z := by rw [← mul_assoc, Units.inv_mul, one_mul]
    rw [hbw, hcw, hyz]
  · rcases hp.isUnit_or_isUnit hpz with ⟨u, rfl⟩ | hz
    · have hyz : y = z := by
        calc y = ↑u⁻¹ * (↑u * y) := by rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = ↑u⁻¹ * (↑u * z) := by rw [← hpx, hpz]
          _ = z := by rw [← mul_assoc, Units.inv_mul, one_mul]
      rw [hbw, hcw, hyz]
    · rw [hbw, hcw]
      exact (associated_unit_mul_left w z hz).trans (associated_unit_mul_left w y hy).symm

/-- Every non-unit element of `CharSymbolQuot N` factors as a non-empty product of primes. -/
theorem exists_irreducible_factorization {N : ℕ} (x : CharSymbolQuot N) (hx : ¬ IsUnit x) :
    ∃ L : List (CharSymbolQuot N), L ≠ [] ∧ (∀ p ∈ L, IsMonoidPrime p) ∧ x = L.prod := by
  suffices hmain : ∀ n : ℕ, ∀ x : CharSymbolQuot N, rank x ≤ n → ¬ IsUnit x →
      ∃ L : List (CharSymbolQuot N), L ≠ [] ∧ (∀ p ∈ L, IsMonoidPrime p) ∧ x = L.prod from
    hmain (rank x) x le_rfl hx
  intro n; induction n with
  | zero =>
    intro x hrx hux
    exact absurd ((isUnit_iff_rank_eq_zero x).mpr (Nat.eq_zero_of_le_zero hrx)) hux
  | succ n ih =>
    intro x hrx hux
    rcases irreducible_or_factor hux with hirr | ⟨a, b, ha, hb, hab⟩
    · refine ⟨[x], List.cons_ne_nil _ _, fun p hp ↦ ?_, (List.prod_singleton).symm⟩
      rcases List.mem_singleton.mp hp with rfl
      exact (irreducible_iff_isMonoidPrime p).mp hirr
    · have hra : 0 < rank a := Nat.pos_of_ne_zero (mt (isUnit_iff_rank_eq_zero a).mpr ha)
      have hrb : 0 < rank b := Nat.pos_of_ne_zero (mt (isUnit_iff_rank_eq_zero b).mpr hb)
      have hsum : rank x = rank a + rank b := by rw [hab, rank_mul]
      obtain ⟨L₁, hL₁_ne, hL₁_p, rfl⟩ := ih a (by omega) ha
      obtain ⟨L₂, _, hL₂_p, rfl⟩ := ih b (by omega) hb
      exact ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil hL₁_ne _,
        fun p hp ↦ (List.mem_append.mp hp).elim (hL₁_p p) (hL₂_p p),
        by rw [List.prod_append, hab]⟩

private lemma associated_of_listProd_mul_eq_mul {N : ℕ} (L : List (CharSymbolQuot N))
    (hL : ∀ p ∈ L, Irreducible p) (b c : CharSymbolQuot N) (h : L.prod * b = L.prod * c) :
    Associated b c := by
  induction L generalizing b c with
  | nil => rw [List.prod_nil, one_mul, one_mul] at h; exact Associated.of_eq h
  | cons p rest ih =>
    rw [List.prod_cons, mul_assoc, mul_assoc] at h
    obtain ⟨u, hu⟩ := associated_of_irreducible_mul (hL p List.mem_cons_self) h
    exact (associated_mul_unit_right b (↑u) u.isUnit).trans
      (ih (fun q hq ↦ hL q (List.mem_cons_of_mem p hq)) (b * ↑u) c (by rw [← mul_assoc, hu]))

/-- Cancellation up to units in `CharSymbolQuot N` without `IsCancelMul`:
`a * b = a * c → Associated b c`. -/
theorem associated_of_mul_eq_mul {N : ℕ} (a b c : CharSymbolQuot N) (h : a * b = a * c) :
    Associated b c := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    refine Associated.of_eq ?_
    calc b = ↑u⁻¹ * (↑u * b) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = ↑u⁻¹ * (↑u * c) := by rw [h]
      _ = c := by rw [← mul_assoc, Units.inv_mul, one_mul]
  · obtain ⟨L, _, hLp, rfl⟩ := exists_irreducible_factorization a ha
    exact associated_of_listProd_mul_eq_mul L
      (fun p hp ↦ (irreducible_iff_isMonoidPrime p).mpr (hLp p hp)) b c h

/-- Uniqueness of prime factorization in `CharSymbolQuot N` up to permutation and `Associated`,
proved unconditionally without `IsCancelMul`. -/
theorem unique_prime_factorization {N : ℕ} {L₁ L₂ : List (CharSymbolQuot N)}
    (h₁ : ∀ p ∈ L₁, IsMonoidPrime p) (h₂ : ∀ q ∈ L₂, IsMonoidPrime q)
    (hprod : Associated L₁.prod L₂.prod) :
    L₁.length = L₂.length ∧
      ∃ L₁' : List (CharSymbolQuot N), L₁'.Perm L₁ ∧ List.Forall₂ Associated L₁' L₂ :=
  perm_forall₂_associated_of_associated_prod associated_of_mul_eq_mul h₁ h₂ hprod

end CharSymbolQuot

private lemma exists_perm_map_eq {α β : Type*} {f : α → β} {Q : List β} {L : List α}
    (hperm : Q.Perm (L.map f)) :
    ∃ L' : List α, L'.Perm L ∧ L'.map f = Q := by
  suffices hmain : ∀ {Q₁ Q₂ : List β}, Q₁.Perm Q₂ →
      ∀ L : List α, L.map f = Q₂ → ∃ L' : List α, L'.Perm L ∧ L'.map f = Q₁ from
    hmain hperm L rfl
  intro Q₁ Q₂ hp; induction hp with
  | nil => intro L hL; cases L with | nil => exact ⟨[], .nil, rfl⟩ | cons _ _ => simp at hL
  | cons x _ ih =>
    intro L hL; cases L with
    | nil => simp at hL
    | cons a rest =>
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨rest', hp_r, hm_r⟩ := ih rest hL.2
      exact ⟨a :: rest', List.Perm.cons a hp_r, by simp [hL.1, hm_r]⟩
  | swap x y _ =>
    intro L hL
    rcases L with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hL
    · simp at hL
    · simp only [List.map_cons, List.cons.injEq] at hL
      exact ⟨b :: a :: rest, List.Perm.swap a b rest, by simp [hL.1, hL.2.1, hL.2.2]⟩
  | trans _ _ ih₁ ih₂ =>
    intro L hL
    obtain ⟨L₂, hp₂, hm₂⟩ := ih₂ L hL
    obtain ⟨L₁, hp₁, hm₁⟩ := ih₁ L₂ hm₂
    exact ⟨L₁, hp₁.trans hp₂, hm₁⟩

/-- Unique factorization corollary in `CharSymbolQuot N` (Section 5.6, unconditionally without
`IsCancelMul`): every characteristic symbol `[C]` factors as a non-empty product of characteristic
symbols with at most one unit (`L = [C]` if `[C]` is a unit, and zero units otherwise), unique up
to permutation and `Associated`; if `L.length = 1` with a non-unit factor, `[C]` is prime. -/
theorem charSymbolQuot_unique_factorization {N : ℕ} (C : CharSymbol N) :
    (IsUnit (CharSymbolQuot.mk C) →
      ∃ L : List (CharSymbol N), L = [C] ∧
        CharSymbolQuot.mk C = (L.map CharSymbolQuot.mk).prod ∧
        ∀ D ∈ L, IsUnit (CharSymbolQuot.mk D)) ∧
    (¬ IsUnit (CharSymbolQuot.mk C) →
      ∃ L : List (CharSymbol N), L ≠ [] ∧
        (∀ D ∈ L, IsMonoidPrime (CharSymbolQuot.mk D)) ∧
        CharSymbolQuot.mk C = (L.map CharSymbolQuot.mk).prod ∧
        (L.length = 1 → IsMonoidPrime (CharSymbolQuot.mk C))) ∧
    (∀ {L₁ L₂ : List (CharSymbol N)},
      (∀ D ∈ L₁, IsMonoidPrime (CharSymbolQuot.mk D)) →
      (∀ D ∈ L₂, IsMonoidPrime (CharSymbolQuot.mk D)) →
      CharSymbolQuot.mk C = (L₁.map CharSymbolQuot.mk).prod →
      CharSymbolQuot.mk C = (L₂.map CharSymbolQuot.mk).prod →
      L₁.length = L₂.length ∧
        ∃ L₁' : List (CharSymbol N), L₁'.Perm L₁ ∧
          List.Forall₂ (fun X Y ↦ Associated (CharSymbolQuot.mk X) (CharSymbolQuot.mk Y))
            L₁' L₂) := by
  refine ⟨fun hu ↦ ⟨[C], rfl, (List.prod_singleton).symm, fun D hD ↦ ?_⟩, fun hnu ↦ ?_, ?_⟩
  · rcases List.mem_singleton.mp hD with rfl; exact hu
  · obtain ⟨Q, hQ_ne, hQ_p, hQ_prod⟩ := CharSymbolQuot.exists_irreducible_factorization _ hnu
    let L : List (CharSymbol N) := Q.map Quotient.out
    have hL_map : L.map CharSymbolQuot.mk = Q := by
      rw [List.map_map]
      have hid : (CharSymbolQuot.mk ∘ Quotient.out : CharSymbolQuot N → CharSymbolQuot N) = id :=
        funext Quotient.out_eq
      rw [hid, List.map_id]
    refine ⟨L, by simpa [L] using hQ_ne,
      fun D hD ↦ hQ_p _ (hL_map ▸ List.mem_map.mpr ⟨D, hD, rfl⟩),
      hL_map.symm ▸ hQ_prod, fun hlen ↦ ?_⟩
    rcases L with _ | ⟨D, _ | ⟨E, rest⟩⟩
    · simp at hlen
    · have hp : IsMonoidPrime (CharSymbolQuot.mk D) :=
        hQ_p _ (hL_map ▸ List.mem_map.mpr ⟨D, List.mem_cons_self, rfl⟩)
      have hprod : CharSymbolQuot.mk C = CharSymbolQuot.mk D := by
        rw [hQ_prod, ← hL_map, List.map_singleton, List.prod_singleton]
      rwa [hprod]
    · simp at hlen
  · intro L₁ L₂ h₁ h₂ hp₁ hp₂
    have h₁' : ∀ p ∈ L₁.map CharSymbolQuot.mk, IsMonoidPrime p := by
      intro p hp; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hp; exact h₁ D hD
    have h₂' : ∀ q ∈ L₂.map CharSymbolQuot.mk, IsMonoidPrime q := by
      intro q hq; obtain ⟨D, hD, rfl⟩ := List.mem_map.mp hq; exact h₂ D hD
    obtain ⟨hlen, Q₁', hperm, hfa⟩ := CharSymbolQuot.unique_prime_factorization h₁' h₂'
      (Associated.of_eq (hp₁.symm.trans hp₂))
    obtain ⟨L₁', hL₁'_perm, rfl⟩ := exists_perm_map_eq hperm
    exact ⟨by simpa using hlen, L₁', hL₁'_perm,
      List.forall₂_map_left_iff.mp (List.forall₂_map_right_iff.mp hfa)⟩

/-! ### 3. Remark 2: Entry-Count & Cost-Reduction Bounds + Counterexample -/

private lemma add_le_two_add_mul_div_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ 2 + (a * b) / 2 := by
  have hmul : 2 * (a + b) ≤ 4 + a * b := by
    have : (a - 2) * (b - 2) ≥ 0 := Nat.zero_le _; nlinarith
  have hdiv : a + b ≤ (4 + a * b) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  omega

private lemma two_pow_le_prod {n : ℕ} (d : Fin n → ℕ) (hd : ∀ j, 2 ≤ d j) :
    2 ^ n ≤ ∏ j : Fin n, d j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, pow_succ]
    exact Nat.mul_le_mul (ih (fun j ↦ d j.castSucc) fun j ↦ hd j.castSucc) (hd (Fin.last n))

/-- Elementary entry-count inequality in `ℕ` (Remark 2): for `n ≥ 1` and `d j ≥ 2`,
`∑ j, d j ≤ 2 * (n - 1) + (∏ j, d j) / 2 ^ (n - 1)`. -/
theorem prod_ge_two_pow_sum_le {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ) (hd : ∀ j, 2 ≤ d j) :
    ∑ j : Fin n, d j ≤ 2 * (n - 1) + (∏ j : Fin n, d j) / 2 ^ (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k with
  | zero => simp
  | succ k ih =>
    let d' : Fin (k + 1) → ℕ := fun j ↦ d j.castSucc
    have hd' : ∀ j, 2 ≤ d' j := fun j ↦ hd j.castSucc
    have hih := ih d' hd'
    let P := ∏ j : Fin (k + 1), d' j
    let a := d (Fin.last (k + 1))
    have hP_ge : 2 * 2 ^ k ≤ P := by simpa [pow_succ', P] using two_pow_le_prod d' hd'
    have hq_ge : 2 ≤ P / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr hP_ge
    have h2 : P / 2 ^ k + a ≤ 2 + (P / 2 ^ k * a) / 2 :=
      add_le_two_add_mul_div_two hq_ge (hd (Fin.last (k + 1)))
    have hdiv_step : (P / 2 ^ k * a) / 2 ≤ (P * a) / 2 ^ (k + 1) := by
      have h1 : P / 2 ^ k * a ≤ (P * a) / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr <|
        calc P / 2 ^ k * a * 2 ^ k = (P / 2 ^ k * 2 ^ k) * a := by ring
          _ ≤ P * a := Nat.mul_le_mul_right a (Nat.div_mul_le_self P (2 ^ k))
      rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.div_le_div_right h1
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    simp only [Nat.add_sub_cancel] at hih ⊢
    calc
      (∑ j : Fin (k + 1), d' j) + a ≤ (2 * k + P / 2 ^ k) + a := Nat.add_le_add_right hih a
      _ = 2 * k + (P / 2 ^ k + a) := by ring
      _ ≤ 2 * k + (2 + (P / 2 ^ k * a) / 2) := Nat.add_le_add_left h2 (2 * k)
      _ = 2 * (k + 1) + (P / 2 ^ k * a) / 2 := by ring
      _ ≤ 2 * (k + 1) + (P * a) / 2 ^ (k + 1) := Nat.add_le_add_left hdiv_step (2 * (k + 1))

/-- Exact real entry-count inequality (Remark 2): for `n ≥ 1` and `d j ≥ 2`,
`∑ j, (d j : ℝ) ≤ 2 * ((n : ℝ) - 1) + (∏ j, (d j : ℝ)) / 2 ^ (n - 1)`. -/
theorem prod_ge_two_pow_sum_le_real {n : ℕ} (hn : 1 ≤ n) (d : Fin n → ℕ)
    (hd : ∀ j, 2 ≤ d j) :
    ∑ j : Fin n, (d j : ℝ) ≤ 2 * ((n : ℝ) - 1) + (∏ j : Fin n, (d j : ℝ)) / 2 ^ (n - 1) := by
  have hnat : ((∑ j : Fin n, d j : ℕ) : ℝ) ≤
      ((2 * (n - 1) + (∏ j : Fin n, d j) / 2 ^ (n - 1) : ℕ) : ℝ) := by
    exact_mod_cast prod_ge_two_pow_sum_le hn d hd
  have hdiv : (((∏ j : Fin n, d j) / 2 ^ (n - 1) : ℕ) : ℝ) ≤
      (∏ j : Fin n, (d j : ℝ)) / (2 : ℝ) ^ (n - 1) := by
    calc (((∏ j : Fin n, d j) / 2 ^ (n - 1) : ℕ) : ℝ) ≤
          ((∏ j : Fin n, d j : ℕ) : ℝ) / ((2 ^ (n - 1) : ℕ) : ℝ) := Nat.cast_div_le
      _ = (∏ j : Fin n, (d j : ℝ)) / (2 : ℝ) ^ (n - 1) := by push_cast; rfl
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  push_cast at hnat; rw [hsub] at hnat; linarith

namespace CharSymbol

/-- Total entry count `#(d)` of a list product of characteristic symbols equals the product of
individual factor entry counts. -/
theorem size_prod_listProd {N : ℕ} (L : List (CharSymbol N)) :
    L.prod.size.prod = (L.map fun C ↦ C.size.prod).prod := by
  induction L with
  | nil => simp [size_one]
  | cons C rest ih => simp [size_mul, List.prod_append, ih]

private lemma prod_ge_two_of_normalized_of_rank_pos {N : ℕ} {C : CharSymbol N}
    (hnorm : C.IsNormalized) (hrank : 1 ≤ C.rank) : 2 ≤ C.size.prod := by
  cases hs : C.size with
  | nil => have h0 : C.rank = 0 := by rw [rank_def, hs]; rfl
           omega
  | cons d₀ rest =>
    have hd₀ : 2 ≤ d₀ := hnorm.le_of_mem (hs ▸ List.mem_cons_self)
    have hrest : 1 ≤ rest.prod := Nat.succ_le_of_lt <| List.prod_pos fun x hx ↦
      Nat.lt_of_lt_of_le (by omega) (hnorm.le_of_mem (hs ▸ List.mem_cons_of_mem d₀ hx))
    rw [List.prod_cons]; exact Nat.mul_le_mul hd₀ hrest

private lemma size_prod_ofFn_eq {N n : ℕ} (C : Fin n → CharSymbol N) :
    (List.ofFn C).prod.size.prod = ∏ j : Fin n, (C j).size.prod := by
  rw [size_prod_listProd, List.map_ofFn, List.prod_ofFn]; rfl

/-- Entry-count bound in `ℕ` for a decomposition of characteristic symbols (Remark 2). -/
theorem entryCount_sum_le {N n : ℕ} (hn : 1 ≤ n) (C : Fin n → CharSymbol N)
    (hnorm : ∀ j, (C j).IsNormalized) (hrank : ∀ j, 1 ≤ (C j).rank) :
    ∑ j : Fin n, (C j).size.prod ≤
      2 * (n - 1) + (List.ofFn C).prod.size.prod / 2 ^ (n - 1) := by
  rw [size_prod_ofFn_eq]
  exact prod_ge_two_pow_sum_le hn (fun j ↦ (C j).size.prod) fun j ↦
    prod_ge_two_of_normalized_of_rank_pos (hnorm j) (hrank j)

/-- Exact real entry-count bound for a decomposition of characteristic symbols (Remark 2). -/
theorem entryCount_sum_le_real {N n : ℕ} (hn : 1 ≤ n) (C : Fin n → CharSymbol N)
    (hnorm : ∀ j, (C j).IsNormalized) (hrank : ∀ j, 1 ≤ (C j).rank) :
    ∑ j : Fin n, ((C j).size.prod : ℝ) ≤
      2 * ((n : ℝ) - 1) + ((List.ofFn C).prod.size.prod : ℝ) / 2 ^ (n - 1) := by
  rw [size_prod_ofFn_eq]
  simpa using prod_ge_two_pow_sum_le_real hn (fun j ↦ (C j).size.prod) fun j ↦
    prod_ge_two_of_normalized_of_rank_pos (hnorm j) (hrank j)

/-- Computational cost-reduction ratio inequality in `ℝ` (Remark 2):
`(∑ j, #(d^j)) / #(d) ≤ 2(n - 1) / #(d) + 1 / 2^(n - 1)`. -/
theorem entryCount_ratio_le {N n : ℕ} (hn : 1 ≤ n) (C : Fin n → CharSymbol N)
    (hnorm : ∀ j, (C j).IsNormalized) (hrank : ∀ j, 1 ≤ (C j).rank) :
    (∑ j : Fin n, ((C j).size.prod : ℝ)) / ((List.ofFn C).prod.size.prod : ℝ) ≤
      2 * ((n : ℝ) - 1) / ((List.ofFn C).prod.size.prod : ℝ) + 1 / 2 ^ (n - 1) := by
  have hpos_nat : 0 < (List.ofFn C).prod.size.prod := by
    rw [size_prod_ofFn_eq]
    exact Finset.prod_pos fun j _ ↦
      Nat.lt_of_lt_of_le (by omega) (prod_ge_two_of_normalized_of_rank_pos (hnorm j) (hrank j))
  have hpos : (0 : ℝ) < ((List.ofFn C).prod.size.prod : ℝ) := by exact_mod_cast hpos_nat
  calc
    (∑ j : Fin n, ((C j).size.prod : ℝ)) / ((List.ofFn C).prod.size.prod : ℝ) ≤
        (2 * ((n : ℝ) - 1) + ((List.ofFn C).prod.size.prod : ℝ) / 2 ^ (n - 1)) /
          ((List.ofFn C).prod.size.prod : ℝ) :=
      div_le_div_of_nonneg_right (entryCount_sum_le_real hn C hnorm hrank) hpos.le
    _ = 2 * ((n : ℝ) - 1) / ((List.ofFn C).prod.size.prod : ℝ) + 1 / 2 ^ (n - 1) := by
        rw [add_div, div_div, mul_comm ((2 : ℝ) ^ (n - 1)) _, ← div_div, div_self hpos.ne']

end CharSymbol

private def rankOneBasisSymbol (N : ℕ) {d : ℕ} (hd : 0 < d) : CharSymbol N where
  size := [d]
  coupling := 0
  freq := 0
  init := fun _ ↦ WithLp.toLp 2 fun α ↦ if (TensorIdx.finEquiv d α).1 = 0 then (1 : ℂ) else 0
  init_norm := fun _ ↦ by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ α : TensorIdx [d],
        ‖(WithLp.toLp 2 fun β : TensorIdx [d] ↦
          if (TensorIdx.finEquiv d β).1 = 0 then (1 : ℂ) else 0) α‖ ^ 2 =
        ∑ i : Fin d, ‖if i.1 = 0 then (1 : ℂ) else 0‖ ^ 2 :=
      Fintype.sum_equiv (TensorIdx.finEquiv d) _ _ fun α ↦ by simp
    rw [hsum, Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi; simp [show i.1 ≠ 0 from fun h0 ↦ hi (Fin.ext h0)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Sharpness counterexample showing Remark 2 fails under standing normalization `d_i ≥ 2`
(`IsNormalized`) when `1 ≤ rank` is omitted: a rank-0 normalized unit `C 0 = 1` (`size = []`)
paired with `C 1` of `size = [10]` violates the entry-count bound (`11 > 7`) and the ratio bound
(`1.1 > 0.7`). -/
theorem entryCountBound_false_without_rank_pos (N : ℕ) :
    ∃ C : Fin 2 → CharSymbol N,
      (C 0).size = [] ∧ (C 1).size = [10] ∧ (∀ j, (C j).IsNormalized) ∧
      2 * (2 - 1) + (List.ofFn C).prod.size.prod / 2 ^ (2 - 1) <
        ∑ j : Fin 2, (C j).size.prod ∧
      2 * ((2 : ℝ) - 1) + ((List.ofFn C).prod.size.prod : ℝ) / 2 ^ (2 - 1) <
        ∑ j : Fin 2, ((C j).size.prod : ℝ) ∧
      2 * ((2 : ℝ) - 1) / ((List.ofFn C).prod.size.prod : ℝ) + 1 / 2 ^ (2 - 1) <
        (∑ j : Fin 2, ((C j).size.prod : ℝ)) / ((List.ofFn C).prod.size.prod : ℝ) := by
  let C₀ : CharSymbol N := 1
  let C₁ := rankOneBasisSymbol N (d := 10) (by omega)
  let C : Fin 2 → CharSymbol N := ![C₀, C₁]
  have hnorm : ∀ j : Fin 2, (C j).IsNormalized := fun j d hd ↦ by
    fin_cases j
    · simp [C, C₀] at hd
    · have : d = 10 := by simpa [C, C₁, rankOneBasisSymbol] using hd
      omega
  have hprod : (List.ofFn C).prod.size.prod = 10 := by
    rw [CharSymbol.size_prod_listProd, List.map_ofFn, List.prod_ofFn]
    simp [C, C₀, C₁, rankOneBasisSymbol, Fin.prod_univ_two]
  have hsum : ∑ j : Fin 2, (C j).size.prod = 11 := by
    simp [C, C₀, C₁, rankOneBasisSymbol, Fin.sum_univ_two]
  have hsumR : ∑ j : Fin 2, ((C j).size.prod : ℝ) = 11 := by
    simp [C, C₀, C₁, rankOneBasisSymbol, Fin.sum_univ_two]
    norm_num
  refine ⟨C, rfl, rfl, hnorm, ?_, ?_, ?_⟩ <;> [rw [hprod, hsum]; rw [hprod, hsumR];
    rw [hprod, hsumR]] <;> norm_num

end Papers.arxiv_2112_14272
