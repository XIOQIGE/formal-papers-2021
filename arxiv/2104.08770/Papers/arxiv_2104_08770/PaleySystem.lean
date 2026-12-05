module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cizma, Nati Linial, "Irreducible
   nonmetrizable path systems in graphs", arXiv:2104.08770, https://arxiv.org/abs/2104.08770,
   DOI: https://doi.org/10.1002/jgt.22854. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LegendreSymbol.PaleyClique
public import Papers.arxiv_2104_08770.PathSystem

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.FinCases

/-!
# The Paley Path System and Its Irreducibility

This module formalizes the Paley path system `\mathcal{P}_p` from Section 1 and the first part
of Section 2 of Cizma and Linial (`arXiv:2104.08770`):

1. **Paley primes `p ≡ 5 (mod 24)`**: equivalence between `-1 ∈ R`, `2, 3 ∈ N` and `p % 24 = 5`
   for primes `p > 5`, the lower bound `29 ≤ p`, and Dirichlet infinitude of Paley primes.
2. **The path system `paleyPathSystem`**: the explicit symmetric path system `\mathcal{P}_p` on
   `FiniteField.paleyGraph (ZMod p)`, together with support and `walkWeight` characterization
   lemmas, consistency (`paleyPathSystem_isConsistent`), and cyclic shift invariance
   (`paleyShiftIso`, `paleyPathSystem_shift`).
3. **Irreducibility (`` and `p = 29`)**: proofs that `paleyPathSystem`
   admits no reduction for `30 ≤ p` (`paleyPathSystem_isIrreducible_of_ge_30`), for `p = 29`
   (`paleyPathSystem_isIrreducible_29`), and for all primes `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`
   (`paleyPathSystem_isIrreducible`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_08770.paleyCardModFour`
- `Papers.arxiv_2104_08770.paleyPrime_mod_24_eq_5_iff`
- `Papers.arxiv_2104_08770.paleyPrime_ge_29`
- `Papers.arxiv_2104_08770.exists_paleyPrime_gt`
- `Papers.arxiv_2104_08770.paleyPathSystem`
- `Papers.arxiv_2104_08770.paleyPathSystem_support_of_isSquare`
- `Papers.arxiv_2104_08770.paleyPathSystem_support_of_sub_eq_three`
- `Papers.arxiv_2104_08770.paleyPathSystem_support_of_sub_eq_neg_three`
- `Papers.arxiv_2104_08770.paleyPathSystem_support_of_nonSquare`
- `Papers.arxiv_2104_08770.paleyPathSystem_isConsistent`
- `Papers.arxiv_2104_08770.paleyShiftIso`
- `Papers.arxiv_2104_08770.paleyPathSystem_shift`
- `Papers.arxiv_2104_08770.paleyPathSystem_isIrreducible_of_ge_30`
- `Papers.arxiv_2104_08770.paleyPathSystem_isIrreducible_29`
- `Papers.arxiv_2104_08770.paleyPathSystem_isIrreducible`

## Source correspondence

- `PaleySystems.tex`:
  - Section 1: quadratic residue conditions `p ≡ 5 (mod 24)` (`paleyPrime_mod_24_eq_5_iff`,
    `exists_paleyPrime_gt`) and definition of `\mathcal{P}_p` (`paleyPathSystem`).
  - Section 2 (``): cyclic shift invariance (`paleyShiftIso`,
    `paleyPathSystem_shift`) and irreducibility (`paleyPathSystem_isIrreducible_of_ge_30`,
    `paleyPathSystem_isIrreducible_29`, `paleyPathSystem_isIrreducible`).

## Formalization Notes

None for the results in this module (`` requires `p ≥ 30` as stated, and
we additionally establish `p = 29` in `paleyPathSystem_isIrreducible_29` so `thm:main` holds
unconditionally for all `p > 5` with `-1 ∈ R` and `2, 3 ∈ N`).
-/

public section

open SimpleGraph

namespace Papers.arxiv_2104_08770

section Arithmetic

private lemma prime_mod_two_eq_one {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) : p % 2 = 1 :=
  (Nat.Prime.eq_two_or_odd Fact.out).resolve_left (by omega)

private lemma prime_ge_seven {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) : 7 ≤ p := by
  have := prime_mod_two_eq_one hp5
  omega

private lemma natCast_ne_zero_of_lt {p : ℕ} [Fact p.Prime] (n : ℕ) (hn0 : 0 < n) (hnp : n < p) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hn0 hnp

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) : (2 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt 2 (by omega) (by omega)

private lemma five_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) : (5 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt 5 (by omega) (by omega)

private lemma six_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) : (6 : ZMod p) ≠ 0 :=
  natCast_ne_zero_of_lt 6 (by omega) (by have := prime_ge_seven hp5; omega)

/-- For a prime `p > 5` such that `-1` is a square modulo `p`, `Fintype.card (ZMod p) % 4 = 1`. -/
theorem paleyCardModFour {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) : Fintype.card (ZMod p) % 4 = 1 := by
  rw [ZMod.card]
  have hne3 : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp hneg1
  have hmod2 : p % 2 = 1 := prime_mod_two_eq_one hp5
  omega

private lemma not_isSquare_zmod_three_of_mod_three_eq_two {p : ℕ} (hp3 : p % 3 = 2) :
    ¬ IsSquare (p : ZMod 3) := by
  have hcast : (p : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, hp3]; rfl
  rw [hcast]
  rintro ⟨r, hr⟩
  fin_cases r <;> cases hr

private lemma isSquare_zmod_three_of_mod_three_eq_one {p : ℕ} (hp3 : p % 3 = 1) :
    IsSquare (p : ZMod 3) := by
  have hcast : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod, hp3]; rfl
  rw [hcast]
  exact ⟨1, rfl⟩

/-- For any prime `p > 5`, `-1 ∈ R` and `2, 3 ∈ N` modulo `p` hold if and only if
`p % 24 = 5`. -/
theorem paleyPrime_mod_24_eq_5_iff {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    (IsSquare (-1 : ZMod p) ∧ ¬ IsSquare (2 : ZMod p) ∧ ¬ IsSquare (3 : ZMod p)) ↔
      p % 24 = 5 := by
  have hp2 : p ≠ 2 := by omega
  have hp3_ne : ¬ 3 ∣ p := fun h ↦ by
    have := Nat.Prime.eq_one_or_self_of_dvd Fact.out 3 h
    omega
  have hp3_mod_ne : p % 3 ≠ 0 := fun h ↦ hp3_ne (Nat.dvd_of_mod_eq_zero h)
  have hmod2 : p % 2 = 1 := prime_mod_two_eq_one hp5
  have hmod1_iff : IsSquare (-1 : ZMod p) ↔ p % 4 = 1 := by
    rw [ZMod.exists_sq_eq_neg_one_iff]; omega
  have hmod2_iff : ¬ IsSquare (2 : ZMod p) ↔ p % 8 ≠ 1 ∧ p % 8 ≠ 7 := by
    rw [ZMod.exists_sq_eq_two_iff hp2]; push Not; rfl
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hqr3 : IsSquare ((3 : ℕ) : ZMod p) ↔ IsSquare (3 : ZMod p) := by norm_num
  constructor
  · rintro ⟨hneg1, h2, h3⟩
    have hp4 : p % 4 = 1 := hmod1_iff.mp hneg1
    have hp8 : p % 8 ≠ 1 ∧ p % 8 ≠ 7 := hmod2_iff.mp h2
    have h3' : ¬ IsSquare (p : ZMod 3) := by
      rw [← ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hp4
        (by decide : 3 ≠ 2), hqr3]
      exact h3
    have hp3 : p % 3 = 2 := by
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h | h
      · exact False.elim (h3' (isSquare_zmod_three_of_mod_three_eq_one h))
      · exact h
    omega
  · intro hmod24
    have hp4 : p % 4 = 1 := by omega
    have hp8 : p % 8 = 5 := by omega
    have hp3 : p % 3 = 2 := by omega
    refine ⟨hmod1_iff.mpr hp4, hmod2_iff.mpr (by omega), ?_⟩
    rw [← hqr3, ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := p) (q := 3) hp4
      (by decide : 3 ≠ 2)]
    exact not_isSquare_zmod_three_of_mod_three_eq_two hp3

/-- Any prime `p > 5` satisfying `-1 ∈ R` and `2, 3 ∈ N` satisfies `29 ≤ p`. -/
theorem paleyPrime_ge_29 {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) : 29 ≤ p := by
  have hmod : p % 24 = 5 := (paleyPrime_mod_24_eq_5_iff hp5).mp ⟨hneg1, h2, h3⟩
  omega

/-- By Dirichlet's theorem on primes in arithmetic progressions, there exist arbitrarily large
primes `p > N` with `5 < p`, `-1 ∈ R`, and `2, 3 ∈ N` modulo `p`. -/
theorem exists_paleyPrime_gt (N : ℕ) :
    ∃ p > N, p.Prime ∧ 5 < p ∧ IsSquare (-1 : ZMod p) ∧
      ¬ IsSquare (2 : ZMod p) ∧ ¬ IsSquare (3 : ZMod p) := by
  obtain ⟨p, hgt, hp_prime, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N 5) (by decide : (24 : ℕ) ≠ 0)
      (by decide : Nat.Coprime 5 24)
  have hN : N < p := lt_of_le_of_lt (le_max_left _ _) hgt
  have hp5 : 5 < p := lt_of_le_of_lt (le_max_right _ _) hgt
  have : Fact p.Prime := ⟨hp_prime⟩
  have hmod24 : p % 24 = 5 := by simpa [Nat.ModEq] using hmod
  obtain ⟨hneg1, h2, h3⟩ := (paleyPrime_mod_24_eq_5_iff hp5).mpr hmod24
  exact ⟨p, hN, hp_prime, hp5, hneg1, h2, h3⟩

end Arithmetic

section WalkHelpers

private def walkOfListAux {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (t : List V) (v : V),
      (u :: t).IsChain G.Adj → (u :: t).getLast (List.cons_ne_nil u t) = v → G.Walk u v
  | u, [], _v, _, hlast => (List.getLast_singleton (List.cons_ne_nil u []) ▸ hlast) ▸ Walk.nil
  | _u, w :: t, v, hchain, hlast =>
    Walk.cons (List.isChain_cons_cons.mp hchain).1
      (walkOfListAux w t v (List.isChain_cons_cons.mp hchain).2 hlast)

private lemma walkOfListAux_support {V : Type*} {G : SimpleGraph V} :
    ∀ (u : V) (t : List V) (v : V) (hchain : (u :: t).IsChain G.Adj)
      (hlast : (u :: t).getLast (List.cons_ne_nil u t) = v),
      (walkOfListAux u t v hchain hlast).support = u :: t
  | u, [], v, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast; rfl
  | u, w :: t, v, hchain, hlast => by
    unfold walkOfListAux
    rw [Walk.support_cons]
    congr 1
    exact walkOfListAux_support w t v (List.isChain_cons_cons.mp hchain).2 hlast

private def walkOfList {V : Type*} {G : SimpleGraph V} (l : List V) (u v : V)
    (hne : l ≠ []) (hhead : l.head hne = u) (hlast : l.getLast hne = v)
    (hchain : l.IsChain G.Adj) : G.Walk u v :=
  match l, hne, hhead, hlast, hchain with
  | x :: t, _, hhead, hlast, hchain =>
    (hhead : x = u) ▸ walkOfListAux x t v hchain hlast

private lemma walkOfList_support {V : Type*} {G : SimpleGraph V} (l : List V) (u v : V)
    (hne : l ≠ []) (hhead : l.head hne = u) (hlast : l.getLast hne = v)
    (hchain : l.IsChain G.Adj) :
    (walkOfList l u v hne hhead hlast hchain).support = l := by
  cases l with
  | nil => contradiction
  | cons x t =>
    simp only [List.head_cons] at hhead
    subst hhead
    exact walkOfListAux_support x t v hchain hlast

/-- `walkWeight` of a 1-edge walk characterized by its 2-element support list `[u, v]`. -/
lemma walkWeight_of_support_two {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) (hp : p.support = [u, v]) :
    walkWeight w p = w s(u, v) := by
  cases p with
  | nil => simp at hp
  | cons _ q =>
    cases q with
    | nil => simp [walkWeight_cons]
    | cons _ _ => simp at hp

/-- `walkWeight` of a 2-edge walk characterized by its 3-element support list `[u, m, v]`. -/
lemma walkWeight_of_support_three {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u m v : V} (p : G.Walk u v) (hp : p.support = [u, m, v]) :
    walkWeight w p = w s(u, m) + w s(m, v) := by
  cases p with
  | nil => simp at hp
  | cons _ q =>
    cases q with
    | nil => simp at hp
    | cons _ r =>
      cases r with
      | nil =>
        simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq, true_and] at hp
        rcases hp with ⟨rfl, rfl, _⟩
        simp [walkWeight_cons]
      | cons _ _ => simp at hp

/-- `walkWeight` of a 3-edge walk characterized by its 4-element support list `[u, x, y, v]`. -/
lemma walkWeight_of_support_four {V : Type*} {G : SimpleGraph V} (w : Sym2 V → ℝ)
    {u x y v : V} (p : G.Walk u v) (hp : p.support = [u, x, y, v]) :
    walkWeight w p = w s(u, x) + w s(x, y) + w s(y, v) := by
  cases p with
  | nil => simp at hp
  | cons _ q =>
    cases q with
    | nil => simp at hp
    | cons _ r =>
      cases r with
      | nil => simp at hp
      | cons _ s =>
        cases s with
        | nil =>
          simp only [Walk.support_cons, Walk.support_nil, List.cons.injEq, true_and] at hp
          rcases hp with ⟨rfl, rfl, rfl, _⟩
          simp [walkWeight_cons, add_assoc]
        | cons _ _ => simp at hp

end WalkHelpers

section PaleyPathSystem

private lemma isSquare_neg_iff {p : ℕ} [Fact p.Prime] (hneg1 : IsSquare (-1 : ZMod p))
    (x : ZMod p) : IsSquare (-x) ↔ IsSquare x :=
  ⟨fun h ↦ by simpa only [neg_neg, neg_one_mul] using hneg1.mul h,
   fun h ↦ by simpa only [neg_one_mul] using hneg1.mul h⟩

private lemma quadraticChar_inv_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {x : F} (hx : x ≠ 0) : quadraticChar F x⁻¹ = quadraticChar F x := by
  have hmul : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rcases quadraticChar_dichotomy hx with h | h <;> rw [h] at hmul <;> omega

private lemma isSquare_div_two_of_not_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (h2 : ¬ IsSquare (2 : ZMod p)) {x : ZMod p} (hx : x ≠ 0) (hx_nsq : ¬ IsSquare x) :
    IsSquare (x / 2) := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have hdiv_ne : x / 2 ≠ 0 := div_ne_zero hx h2ne
  rw [← quadraticChar_one_iff_isSquare hdiv_ne, div_eq_mul_inv, map_mul,
    quadraticChar_inv_eq h2ne, quadraticChar_neg_one_iff_not_isSquare.mpr hx_nsq,
    quadraticChar_neg_one_iff_not_isSquare.mpr h2]
  norm_num

private noncomputable def paleySupport {p : ℕ} [Fact p.Prime] (a b : ZMod p) : List (ZMod p) := by
  classical
  exact if a = b then [a]
    else if IsSquare (b - a) then [a, b]
    else if b - a = 3 then [a, a + 1, a + 2, b]
    else if a - b = 3 then [a, a - 1, a - 2, b]
    else [a, (a + b) / 2, b]

private lemma paleySupport_ne_nil {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    paleySupport a b ≠ [] := by
  classical
  unfold paleySupport
  split_ifs <;> simp

private lemma paleySupport_head {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (paleySupport a b).head (paleySupport_ne_nil a b) = a := by
  classical
  unfold paleySupport
  split_ifs <;> rfl

private lemma paleySupport_getLast {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    (paleySupport a b).getLast (paleySupport_ne_nil a b) = b := by
  classical
  unfold paleySupport
  split_ifs with h1 <;> simp [h1]

private lemma paleySupport_self {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    paleySupport a a = [a] := by
  classical
  unfold paleySupport
  simp

private lemma paleySupport_of_isSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a ≠ b) (hsq : IsSquare (b - a)) : paleySupport a b = [a, b] := by
  classical
  unfold paleySupport
  rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hsq).elim)]

private lemma paleySupport_of_sub_eq_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p} (hba : b - a = 3) :
    paleySupport a b = [a, a + 1, a + 2, b] := by
  classical
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  have hab : a ≠ b := fun h ↦ h3ne (by simpa [h, sub_self] using hba.symm)
  have hnsq : ¬ IsSquare (b - a) := by rwa [hba]
  unfold paleySupport
  rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnsq h).elim), ite_eq_left_iff.mpr (fun h ↦ (h hba).elim)]

private lemma paleySupport_of_sub_eq_neg_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p}
    (hab3 : a - b = 3) : paleySupport a b = [a, a - 1, a - 2, b] := by
  classical
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  have hab : a ≠ b := fun h ↦ h3ne (by simpa [h, sub_self] using hab3.symm)
  have hnsq : ¬ IsSquare (b - a) := by
    rw [← neg_sub a b, hab3, isSquare_neg_iff hneg1]; exact h3
  have hba3 : b - a ≠ 3 := fun h ↦ six_ne_zero_zmod hp5 (by
    calc (6 : ZMod p) = (a - b) + (b - a) := by rw [hab3, h]; norm_num
      _ = 0 := by ring)
  unfold paleySupport
  rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnsq h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hba3 h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hab3).elim)]

private lemma paleySupport_of_nonSquare {p : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hab : a ≠ b) (hnsq : ¬ IsSquare (b - a)) (hba3 : b - a ≠ 3) (hab3 : a - b ≠ 3) :
    paleySupport a b = [a, (a + b) / 2, b] := by
  classical
  unfold paleySupport
  rw [ite_eq_right_iff.mpr (fun h ↦ (hab h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnsq h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hba3 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hab3 h).elim)]

private lemma paleySupport_symm {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h3 : ¬ IsSquare (3 : ZMod p)) (a b : ZMod p) :
    paleySupport b a = (paleySupport a b).reverse := by
  by_cases hab : a = b
  · subst hab; simp [paleySupport_self]
  · by_cases hsq : IsSquare (b - a)
    · have hsq' : IsSquare (a - b) := (isSquare_neg_iff hneg1 _).mp (by simpa [neg_sub] using hsq)
      rw [paleySupport_of_isSquare (Ne.symm hab) hsq', paleySupport_of_isSquare hab hsq]
      simp
    · by_cases hba3 : b - a = 3
      · have ha : a = b - 3 := eq_sub_of_add_eq (by rw [← hba3]; ring)
        rw [paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hba3,
          paleySupport_of_sub_eq_three hp5 h3 hba3]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
          List.cons.injEq, true_and, and_true]
        refine ⟨?_, ?_⟩ <;> rw [ha] <;> ring
      · by_cases hab3 : a - b = 3
        · have hb : b = a - 3 := eq_sub_of_add_eq (by rw [← hab3]; ring)
          rw [paleySupport_of_sub_eq_three hp5 h3 hab3,
            paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hab3]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
            List.cons.injEq, true_and, and_true]
          refine ⟨?_, ?_⟩ <;> rw [hb] <;> ring
        · have hnsq' : ¬ IsSquare (a - b) := by
            rwa [← neg_sub b a, isSquare_neg_iff hneg1]
          rw [paleySupport_of_nonSquare (Ne.symm hab) hnsq' hab3 hba3,
            paleySupport_of_nonSquare hab hsq hba3 hab3]
          simp [add_comm]

private lemma adj_add_one {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (x : ZMod p) :
    (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj x (x + 1) := by
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  rw [FiniteField.paleyGraph_adj_iff]
  refine ⟨fun h ↦ h1ne (by calc (1 : ZMod p) = (x + 1) - x := by ring
    _ = 0 := by rw [← h, sub_self]), ?_⟩
  simpa only [sub_add_cancel_left] using hneg1

private lemma adj_sub_one {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (x : ZMod p) :
    (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj x (x - 1) := by
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  rw [FiniteField.paleyGraph_adj_iff]
  refine ⟨fun h ↦ h1ne (by calc (1 : ZMod p) = x - (x - 1) := by ring
    _ = 0 := by rw [← h, sub_self]), ?_⟩
  simpa only [sub_sub_cancel] using IsSquare.one

private lemma paleySupport_isChain {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (a b : ZMod p) :
    (paleySupport a b).IsChain
      (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj := by
  by_cases hab : a = b
  · subst hab; rw [paleySupport_self]; simp
  · by_cases hsq : IsSquare (b - a)
    · rw [paleySupport_of_isSquare hab hsq]
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
      rw [FiniteField.paleyGraph_adj_iff]
      exact ⟨hab, (isSquare_neg_iff hneg1 _).mp (by simpa only [neg_sub] using hsq)⟩
    · by_cases hba3 : b - a = 3
      · have hb : b = a + 3 := eq_add_of_sub_eq' hba3
        rw [paleySupport_of_sub_eq_three hp5 h3 hba3]
        have h1 := adj_add_one hp5 hneg1 a
        have h2' := adj_add_one hp5 hneg1 (a + 1)
        have h3' := adj_add_one hp5 hneg1 (a + 2)
        rw [add_assoc, one_add_one_eq_two] at h2'
        rw [add_assoc, show (2 : ZMod p) + 1 = 3 by ring, ← hb] at h3'
        exact List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨h2',
          List.isChain_cons_cons.mpr ⟨h3', List.isChain_singleton _⟩⟩⟩
      · by_cases hab3 : a - b = 3
        · have hb : b = a - 3 := eq_sub_of_add_eq (by rw [← hab3]; ring)
          rw [paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hab3]
          have h1 := adj_sub_one hp5 hneg1 a
          have h2' := adj_sub_one hp5 hneg1 (a - 1)
          have h3' := adj_sub_one hp5 hneg1 (a - 2)
          rw [sub_sub, one_add_one_eq_two] at h2'
          rw [sub_sub, show (2 : ZMod p) + 1 = 3 by ring, ← hb] at h3'
          exact List.isChain_cons_cons.mpr ⟨h1, List.isChain_cons_cons.mpr ⟨h2',
            List.isChain_cons_cons.mpr ⟨h3', List.isChain_singleton _⟩⟩⟩
        · rw [paleySupport_of_nonSquare hab hsq hba3 hab3]
          have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
          have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
          have hnsq_ab : ¬ IsSquare (a - b) := by rwa [← neg_sub b a, isSquare_neg_iff hneg1]
          have hsq_half := isSquare_div_two_of_not_isSquare hp5 h2 hab_ne hnsq_ab
          have hhalf_ne : (a - b) / 2 ≠ 0 := div_ne_zero hab_ne h2ne
          have hdiff1 : a - (a + b) / 2 = (a - b) / 2 :=
            calc a - (a + b) / 2 = (2 * a) / 2 - (a + b) / 2 := by
                  rw [mul_div_cancel_left₀ a h2ne]
              _ = (a - b) / 2 := by rw [← sub_div]; congr 1; ring
          have hdiff2 : (a + b) / 2 - b = (a - b) / 2 :=
            calc (a + b) / 2 - b = (a + b) / 2 - (2 * b) / 2 := by
                  rw [mul_div_cancel_left₀ b h2ne]
              _ = (a - b) / 2 := by rw [← sub_div]; congr 1; ring
          have hadj1 : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj
              a ((a + b) / 2) := by
            rw [FiniteField.paleyGraph_adj_iff]
            exact ⟨sub_ne_zero.mp (hdiff1 ▸ hhalf_ne), hdiff1 ▸ hsq_half⟩
          have hadj2 : (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Adj
              ((a + b) / 2) b := by
            rw [FiniteField.paleyGraph_adj_iff]
            exact ⟨sub_ne_zero.mp (hdiff2 ▸ hhalf_ne), hdiff2 ▸ hsq_half⟩
          exact List.isChain_cons_cons.mpr ⟨hadj1, List.isChain_cons_cons.mpr
            ⟨hadj2, List.isChain_singleton _⟩⟩

private lemma paleySupport_nodup {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (a b : ZMod p) :
    (paleySupport a b).Nodup := by
  classical
  have hp7 : 7 ≤ p := prime_ge_seven hp5
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using natCast_ne_zero_of_lt (p := p) 3 (by omega) (by omega)
  unfold paleySupport
  split_ifs with hab _hsq h3 h3'
  · exact List.nodup_singleton a
  · simp [hab]
  · have hb : b = a + 3 := eq_add_of_sub_eq' h3
    subst hb
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_self, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
      first | (apply h1ne; linear_combination -h) | (apply h2ne; linear_combination -h) |
        (apply h3ne; linear_combination -h)
  · have hb : b = a - 3 := eq_sub_of_add_eq (by rw [← h3']; ring)
    subst hb
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true,
      List.nodup_nil, and_self, and_true, not_or]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro h <;>
      first | (apply h1ne; linear_combination h) | (apply h2ne; linear_combination h) |
        (apply h3ne; linear_combination h)
  · have hhalf : (a - b) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hab) h2ne
    have hne1 : a ≠ (a + b) / 2 := sub_ne_zero.mp (by
      calc a - (a + b) / 2 = (2 * a) / 2 - (a + b) / 2 := by rw [mul_div_cancel_left₀ a h2ne]
        _ = (a - b) / 2 := by rw [← sub_div]; congr 1; ring
        _ ≠ 0 := hhalf)
    have hne2 : (a + b) / 2 ≠ b := sub_ne_zero.mp (by
      calc (a + b) / 2 - b = (a + b) / 2 - (2 * b) / 2 := by rw [mul_div_cancel_left₀ b h2ne]
        _ = (a - b) / 2 := by rw [← sub_div]; congr 1; ring
        _ ≠ 0 := hhalf)
    simp [hne1, hab, hne2]

private noncomputable def paleyWalk {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (a b : ZMod p) :
    (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)).Walk a b :=
  walkOfList (paleySupport a b) a b (paleySupport_ne_nil a b)
    (paleySupport_head a b) (paleySupport_getLast a b) (paleySupport_isChain hp5 hneg1 h2 h3 a b)

private lemma paleyWalk_support {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (a b : ZMod p) :
    (paleyWalk hp5 hneg1 h2 h3 a b).support = paleySupport a b :=
  walkOfList_support _ _ _ _ _ _ _

/-- The Paley path system `\mathcal{P}_p` on `FiniteField.paleyGraph (ZMod p)` for a prime
`p > 5` with `-1 ∈ R` and `2, 3 ∈ N`. Pairs with `b - a ∈ R` take the direct edge `(a, b)`;
pairs with `b - a = 3` (resp. `a - b = 3`) take `(a, a + 1, a + 2, b)` (resp.
`(a, a - 1, a - 2, b)`); all remaining pairs take `(a, (a + b) / 2, b)`. -/
noncomputable def paleyPathSystem {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    PathSystem (FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1)) where
  path a b :=
    ⟨paleyWalk hp5 hneg1 h2 h3 a b, (Walk.isPath_def _).mpr (by
      rw [paleyWalk_support]; exact paleySupport_nodup hp5 a b)⟩
  path_self a := Subtype.ext (Walk.ext_support (by
    change (paleyWalk hp5 hneg1 h2 h3 a a).support = _
    rw [paleyWalk_support, paleySupport_self]; rfl))
  path_symm a b := Subtype.ext (Walk.ext_support (by
    change (paleyWalk hp5 hneg1 h2 h3 b a).support =
      (paleyWalk hp5 hneg1 h2 h3 a b).reverse.support
    rw [Walk.support_reverse, paleyWalk_support, paleyWalk_support,
      paleySupport_symm hp5 hneg1 h3]))

private lemma paleyPathSystem_path_support {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (a b : ZMod p) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.support = paleySupport a b :=
  paleyWalk_support hp5 hneg1 h2 h3 a b

/-- Support of the designated path `P_{a,b}` in `paleyPathSystem` when `a ≠ b` and
`IsSquare (b - a)`. -/
theorem paleyPathSystem_support_of_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p} (hab : a ≠ b) (hsq : IsSquare (b - a)) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.support = [a, b] := by
  rw [paleyPathSystem_path_support, paleySupport_of_isSquare hab hsq]

/-- Support of the designated path `P_{a,b}` in `paleyPathSystem` when `b - a = 3`. -/
theorem paleyPathSystem_support_of_sub_eq_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p} (hba : b - a = 3) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.support = [a, a + 1, a + 2, b] := by
  rw [paleyPathSystem_path_support, paleySupport_of_sub_eq_three hp5 h3 hba]

/-- Support of the designated path `P_{a,b}` in `paleyPathSystem` when `a - b = 3`. -/
theorem paleyPathSystem_support_of_sub_eq_neg_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p} (hab3 : a - b = 3) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.support = [a, a - 1, a - 2, b] := by
  rw [paleyPathSystem_path_support, paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hab3]

/-- Support of the designated path `P_{a,b}` in `paleyPathSystem` when `a ≠ b`, `b - a` is a
non-square, and `b - a ≠ ±3`. -/
theorem paleyPathSystem_support_of_nonSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {a b : ZMod p} (hab : a ≠ b) (hnsq : ¬ IsSquare (b - a))
    (hba3 : b - a ≠ 3) (hab3 : a - b ≠ 3) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.support = [a, (a + b) / 2, b] := by
  rw [paleyPathSystem_path_support, paleySupport_of_nonSquare hab hnsq hba3 hab3]

/-- Edge weight of `P_{a,b}` in `paleyPathSystem` when `a ≠ b` and `IsSquare (b - a)`. -/
theorem paleyPathSystem_walkWeight_of_isSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) {a b : ZMod p}
    (hab : a ≠ b) (hsq : IsSquare (b - a)) :
    walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1 = w s(a, b) :=
  walkWeight_of_support_two w _ (paleyPathSystem_support_of_isSquare hp5 hneg1 h2 h3 hab hsq)

/-- Edge weight of `P_{a,b}` in `paleyPathSystem` when `b - a = 3`. -/
theorem paleyPathSystem_walkWeight_of_sub_eq_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) {a b : ZMod p}
    (hba : b - a = 3) :
    walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1 =
      w s(a, a + 1) + w s(a + 1, a + 2) + w s(a + 2, b) :=
  walkWeight_of_support_four w _ (paleyPathSystem_support_of_sub_eq_three hp5 hneg1 h2 h3 hba)

/-- Edge weight of `P_{a,b}` in `paleyPathSystem` when `a - b = 3`. -/
theorem paleyPathSystem_walkWeight_of_sub_eq_neg_three {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) {a b : ZMod p}
    (hab3 : a - b = 3) :
    walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1 =
      w s(a, a - 1) + w s(a - 1, a - 2) + w s(a - 2, b) :=
  walkWeight_of_support_four w _
    (paleyPathSystem_support_of_sub_eq_neg_three hp5 hneg1 h2 h3 hab3)

/-- Edge weight of `P_{a,b}` in `paleyPathSystem` when `a ≠ b`, `b - a` is a non-square, and
`b - a ≠ ±3`. -/
theorem paleyPathSystem_walkWeight_of_nonSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (w : Sym2 (ZMod p) → ℝ) {a b : ZMod p}
    (hab : a ≠ b) (hnsq : ¬ IsSquare (b - a)) (hba3 : b - a ≠ 3) (hab3 : a - b ≠ 3) :
    walkWeight w ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1 =
      w s(a, (a + b) / 2) + w s((a + b) / 2, b) :=
  walkWeight_of_support_three w _
    (paleyPathSystem_support_of_nonSquare hp5 hneg1 h2 h3 hab hnsq hba3 hab3)

private lemma paleySupport_step_two {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (h2 : ¬ IsSquare (2 : ZMod p)) (x : ZMod p) :
    paleySupport x (x + 2) = [x, x + 1, x + 2] := by
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h5ne : (5 : ZMod p) ≠ 0 := by simp [five_ne_zero_zmod hp5]
  have hdiff : (x + 2) - x = 2 := by ring
  have hdiff' : x - (x + 2) = -2 := by ring
  rw [paleySupport_of_nonSquare (fun h ↦ h2ne (by rw [← hdiff, ← h, sub_self]))
    (by rwa [hdiff]) (fun h ↦ h1ne (by rw [hdiff] at h; linear_combination -h))
    (fun h ↦ h5ne (by rw [hdiff'] at h; linear_combination -h))]
  congr 2
  calc (x + (x + 2)) / 2 = (2 * (x + 1)) / 2 := by ring_nf
    _ = x + 1 := mul_div_cancel_left₀ _ h2ne

private lemma paleySupport_substep_neg_two {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p)) (x : ZMod p) :
    paleySupport x (x - 2) = [x, x - 1, x - 2] := by
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h5ne : (5 : ZMod p) ≠ 0 := by simp [five_ne_zero_zmod hp5]
  have hdiff : (x - 2) - x = -2 := by ring
  have hdiff' : x - (x - 2) = 2 := by ring
  rw [paleySupport_of_nonSquare (fun h ↦ h2ne (by rw [← hdiff', ← h, sub_self]))
    (by rw [hdiff, isSquare_neg_iff hneg1]; exact h2)
    (fun h ↦ h5ne (by rw [hdiff] at h; linear_combination -h))
    (fun h ↦ h1ne (by rw [hdiff'] at h; linear_combination -h))]
  congr 2
  calc (x + (x - 2)) / 2 = (2 * (x - 1)) / 2 := by ring_nf
    _ = x - 1 := mul_div_cancel_left₀ _ h2ne

private lemma paleySupport_subpath {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (u v : ZMod p) (i j : ℕ) (hij : i ≤ j)
    (hj : j ≤ (paleySupport u v).length - 1) :
    ((paleySupport u v).take (j + 1)).drop i =
      paleySupport ((paleySupport u v).getD i u) ((paleySupport u v).getD j u) := by
  have h1ne : (1 : ZMod p) ≠ 0 := by simp
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h_step1 : ∀ x : ZMod p, paleySupport x (x + 1) = [x, x + 1] := fun x ↦
    paleySupport_of_isSquare (fun h ↦ h1ne (by linear_combination -h))
      (by simpa only [add_sub_cancel_left] using IsSquare.one)
  have h_stepm1 : ∀ x : ZMod p, paleySupport x (x - 1) = [x, x - 1] := fun x ↦
    paleySupport_of_isSquare (fun h ↦ h1ne (by linear_combination h))
      (by simpa only [sub_sub_cancel_left] using hneg1)
  by_cases huv : u = v
  · subst huv; rw [paleySupport_self] at hj ⊢; simp at hj
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [paleySupport_self]
  · by_cases hsq : IsSquare (v - u)
    · rw [paleySupport_of_isSquare huv hsq] at hj ⊢; simp at hj
      interval_cases j <;> interval_cases i <;> try omega
      · simp [paleySupport_self]
      · simp [paleySupport_of_isSquare huv hsq]
      · simp [paleySupport_self]
    · by_cases hba3 : v - u = 3
      · have hv : v = u + 3 := eq_add_of_sub_eq' hba3
        rw [paleySupport_of_sub_eq_three hp5 h3 hba3] at hj ⊢; subst hv; simp at hj
        interval_cases j <;> interval_cases i <;> try omega
        · simp [paleySupport_self]
        · simp [h_step1]
        · simp [paleySupport_self]
        · simp [paleySupport_step_two hp5 h2 u]
        · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          rw [show u + 2 = (u + 1) + 1 by ring, h_step1 (u + 1)]
        · simp [paleySupport_self]
        · simp [paleySupport_of_sub_eq_three hp5 h3 hba3]
        · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          rw [show u + 3 = (u + 1) + 2 by ring, show u + 2 = (u + 1) + 1 by ring,
            paleySupport_step_two hp5 h2 (u + 1)]
        · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
            List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.getD_some]
          rw [show u + 3 = (u + 2) + 1 by ring, h_step1 (u + 2)]
        · simp [paleySupport_self]
      · by_cases hab3 : u - v = 3
        · have hv : v = u - 3 := eq_sub_of_add_eq (by rw [← hab3]; ring)
          rw [paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hab3] at hj ⊢; subst hv; simp at hj
          interval_cases j <;> interval_cases i <;> try omega
          · simp [paleySupport_self]
          · simp [h_stepm1]
          · simp [paleySupport_self]
          · simp [paleySupport_substep_neg_two hp5 hneg1 h2 u]
          · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            rw [show u - 2 = (u - 1) - 1 by ring, h_stepm1 (u - 1)]
          · simp [paleySupport_self]
          · simp [paleySupport_of_sub_eq_neg_three hp5 hneg1 h3 hab3]
          · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            rw [show u - 3 = (u - 1) - 2 by ring, show u - 2 = (u - 1) - 1 by ring,
              paleySupport_substep_neg_two hp5 hneg1 h2 (u - 1)]
          · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD_some]
            rw [show u - 3 = (u - 2) - 1 by ring, h_stepm1 (u - 2)]
          · simp [paleySupport_self]
        · rw [paleySupport_of_nonSquare huv hsq hba3 hab3] at hj ⊢
          change j ≤ 2 at hj
          have hvu_ne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
          have hsq_half := isSquare_div_two_of_not_isSquare hp5 h2 hvu_ne hsq
          have hhalf_ne : (v - u) / 2 ≠ 0 := div_ne_zero hvu_ne h2ne
          have hm1 : (u + v) / 2 - u = (v - u) / 2 :=
            calc (u + v) / 2 - u = (u + v) / 2 - (2 * u) / 2 := by
                  rw [mul_div_cancel_left₀ u h2ne]
              _ = (v - u) / 2 := by rw [← sub_div]; congr 1; ring
          have hm2 : v - (u + v) / 2 = (v - u) / 2 :=
            calc v - (u + v) / 2 = (2 * v) / 2 - (u + v) / 2 := by
                  rw [mul_div_cancel_left₀ v h2ne]
              _ = (v - u) / 2 := by rw [← sub_div]; congr 1; ring
          have hne1 : u ≠ (u + v) / 2 := Ne.symm (sub_ne_zero.mp (hm1 ▸ hhalf_ne))
          have hne2 : (u + v) / 2 ≠ v := Ne.symm (sub_ne_zero.mp (hm2 ▸ hhalf_ne))
          interval_cases j <;> interval_cases i <;> try omega
          · simp [paleySupport_self]
          · simp [paleySupport_of_isSquare hne1 (hm1 ▸ hsq_half)]
          · simp [paleySupport_self]
          · simp [paleySupport_of_nonSquare huv hsq hba3 hab3]
          · simp [paleySupport_of_isSquare hne2 (hm2 ▸ hsq_half)]
          · simp [paleySupport_self]

/-- The Paley path system `paleyPathSystem` is consistent: every subpath of `P_{a,b}` agrees
with `P_{x,y}` between its endpoints. -/
theorem paleyPathSystem_isConsistent {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyPathSystem hp5 hneg1 h2 h3).IsConsistent := by
  intro u v i j hij hj
  set w := ((paleyPathSystem hp5 hneg1 h2 h3).path u v).1
  have hsupp : w.support = paleySupport u v := paleyPathSystem_path_support hp5 hneg1 h2 h3 u v
  apply Walk.ext_support
  have hlen : w.length + 1 = (paleySupport u v).length := by rw [← Walk.length_support, hsupp]
  have hj' : j ≤ (paleySupport u v).length - 1 := by omega
  have htake_drop : ((w.take j).drop i).support = ((paleySupport u v).take (j + 1)).drop i := by
    rw [Walk.drop_support_eq_support_drop_min, Walk.support_take, Walk.take_length, hsupp,
      min_eq_left hj, min_eq_left hij]
  have hi_vert : (w.take j).getVert i = (paleySupport u v).getD i u := by
    have hlt : i < (paleySupport u v).length := by omega
    rw [Walk.take_getVert, Nat.min_eq_right hij, Walk.getVert_eq_support_getElem _ (hij.trans hj)]
    simp only [hsupp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  have hj_vert : w.getVert j = (paleySupport u v).getD j u := by
    have hlt : j < (paleySupport u v).length := by omega
    rw [Walk.getVert_eq_support_getElem _ hj]
    simp only [hsupp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [htake_drop, paleyPathSystem_path_support, hi_vert, hj_vert]
  exact paleySupport_subpath hp5 hneg1 h2 h3 u v i j hij hj'

/-- Translation by `x : ZMod p` as a graph automorphism of `FiniteField.paleyGraph (ZMod p)`. -/
@[expose]
def paleyShiftIso {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (hneg1 : IsSquare (-1 : ZMod p))
    (x : ZMod p) :
    FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1) ≃g
      FiniteField.paleyGraph (ZMod p) (paleyCardModFour hp5 hneg1) where
  toFun a := a + x
  invFun a := a - x
  left_inv a := add_sub_cancel_right a x
  right_inv a := sub_add_cancel a x
  map_rel_iff' {a b} := by
    change (FiniteField.paleyGraph (ZMod p) _).Adj (a + x) (b + x) ↔
      (FiniteField.paleyGraph (ZMod p) _).Adj a b
    simp [FiniteField.paleyGraph_adj_iff]

@[simp]
lemma paleyShiftIso_apply {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (hneg1 : IsSquare (-1 : ZMod p))
    (x a : ZMod p) : paleyShiftIso hp5 hneg1 x a = a + x := rfl

@[simp]
lemma paleyShiftIso_symm_apply {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (x a : ZMod p) :
    (paleyShiftIso hp5 hneg1 x).symm a = a - x := rfl

private lemma paleySupport_shift {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) (a b x : ZMod p) :
    (paleySupport a b).map (· + x) = paleySupport (a + x) (b + x) := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  unfold paleySupport
  simp only [add_left_inj x, add_sub_add_right_eq_sub]
  split_ifs <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, true_and, and_true]
  · exact ⟨add_right_comm a 1 x, add_right_comm a 2 x⟩
  · exact ⟨sub_add_eq_add_sub a 1 x, sub_add_eq_add_sub a 2 x⟩
  · calc (a + b) / 2 + x = (a + b) / 2 + (2 * x) / 2 := by rw [mul_div_cancel_left₀ x h2ne]
      _ = (a + x + (b + x)) / 2 := by rw [← add_div]; congr 1; ring

/-- Cyclic shift invariance of `paleyPathSystem`: translating every vertex of `P_{a,b}` by `x`
produces `P_{a + x, b + x}`. -/
theorem paleyPathSystem_shift {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) (a b x : ZMod p) :
    ((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.map (paleyShiftIso hp5 hneg1 x).toHom =
      ((paleyPathSystem hp5 hneg1 h2 h3).path (a + x) (b + x)).1 := by
  refine Walk.ext_support ?_
  change (((paleyPathSystem hp5 hneg1 h2 h3).path a b).1.map
    (paleyShiftIso hp5 hneg1 x).toHom).support =
      ((paleyPathSystem hp5 hneg1 h2 h3).path (a + x) (b + x)).1.support
  rw [Walk.support_map, paleyPathSystem_path_support, paleyPathSystem_path_support]
  have hf : ⇑(paleyShiftIso hp5 hneg1 x).toHom = (· + x) := rfl
  rw [hf]
  exact paleySupport_shift hp5 a b x

end PaleyPathSystem

section Irreducibility

private lemma isReduction_symm {V : Type*} {G : SimpleGraph V} {P : PathSystem G}
    {A B : Set V} (h : P.IsReduction A B) : P.IsReduction B A :=
  ⟨h.1.symm, Set.union_comm A B ▸ h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩

private lemma isReduction_shift {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {A B : Set (ZMod p)}
    (h : (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A B) (c : ZMod p) :
    (paleyPathSystem hp5 hneg1 h2 h3).IsReduction ((· + c) ⁻¹' A) ((· + c) ⁻¹' B) := by
  rcases h with ⟨hdisj, hunion, ⟨a, ha⟩, ⟨b, hb⟩, hA, hB⟩
  refine ⟨hdisj.preimage _, by rw [← Set.preimage_union, hunion, Set.preimage_univ],
    ⟨a - c, by simpa using ha⟩, ⟨b - c, by simpa using hb⟩, ?_, ?_⟩
  · intro u hu v hv x hx
    have hmem : x + c ∈ ((paleyPathSystem hp5 hneg1 h2 h3).path u v).1.support.map
        (paleyShiftIso hp5 hneg1 c).toHom := List.mem_map_of_mem hx
    rw [← Walk.support_map, paleyPathSystem_shift] at hmem
    exact hA (u + c) hu (v + c) hv (x + c) hmem
  · intro u hu v hv x hx
    have hmem : x + c ∈ ((paleyPathSystem hp5 hneg1 h2 h3).path u v).1.support.map
        (paleyShiftIso hp5 hneg1 c).toHom := List.mem_map_of_mem hx
    rw [← Walk.support_map, paleyPathSystem_shift] at hmem
    exact hB (u + c) hu (v + c) hv (x + c) hmem

private lemma not_mem_left_iff_mem_right {V : Type*} {G : SimpleGraph V} {P : PathSystem G}
    {A B : Set V} (h : P.IsReduction A B) (x : V) : x ∉ A ↔ x ∈ B :=
  ⟨fun hx ↦ (h.2.1 ▸ Set.mem_univ x).resolve_left hx,
   fun hx hxA ↦ Set.disjoint_left.mp h.1 hxA hx⟩

private lemma not_mem_right_iff_mem_left {V : Type*} {G : SimpleGraph V} {P : PathSystem G}
    {A B : Set V} (h : P.IsReduction A B) (x : V) : x ∉ B ↔ x ∈ A :=
  not_mem_left_iff_mem_right (isReduction_symm h) x

private def HasMonoArc {p : ℕ} (S : Set (ZMod p)) (x : ZMod p) (L : ℕ) : Prop :=
  1 ≤ L ∧ L < p ∧ (x - 1) ∉ S ∧ (∀ k : ℕ, k < L → (x + (k : ZMod p)) ∈ S) ∧
    (x + (L : ZMod p)) ∉ S

private lemma exists_hasMonoArc {p : ℕ} [Fact p.Prime] (S : Set (ZMod p))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) : ∃ x L, HasMonoArc S x L := by
  classical
  have hstart : ∃ x : ZMod p, x ∈ S ∧ x - 1 ∉ S := by
    by_contra h
    push Not at h
    obtain ⟨x₀, hx₀⟩ := hS
    have hsub : ∀ n : ℕ, x₀ - (n : ZMod p) ∈ S := fun n ↦ by
      induction n with
      | zero => simpa using hx₀
      | succ n ih => simpa only [Nat.cast_succ, sub_add_eq_sub_sub] using h _ ih
    obtain ⟨y, hy⟩ := hSc
    have hval := hsub (x₀ - y).val
    rw [ZMod.natCast_zmod_val, show x₀ - (x₀ - y) = y by ring] at hval
    exact hy hval
  obtain ⟨x, hx, hx1⟩ := hstart
  obtain ⟨y, hy⟩ := hSc
  have hne : y - x ≠ 0 := sub_ne_zero.mpr (fun heq ↦ hy (heq ▸ hx))
  set k₀ : ℕ := (y - x).val
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    apply hne
    rw [← ZMod.natCast_zmod_val (y - x), show (y - x).val = 0 from hz, Nat.cast_zero]
  have hk₀_lt : k₀ < p := ZMod.val_lt (y - x)
  have hk₀_out : (x + (k₀ : ZMod p)) ∉ S := by
    rw [show (k₀ : ZMod p) = y - x from ZMod.natCast_zmod_val _, add_sub_cancel]; exact hy
  let Q : ℕ → Prop := fun k ↦ 1 ≤ k ∧ (x + (k : ZMod p)) ∉ S
  have hQ : ∃ k, Q k := ⟨k₀, hk₀_pos, hk₀_out⟩
  let L := Nat.find hQ
  refine ⟨x, L, (Nat.find_spec hQ).1, lt_of_le_of_lt (Nat.find_min' hQ ⟨hk₀_pos, hk₀_out⟩) hk₀_lt,
    hx1, fun k hk ↦ ?_, (Nat.find_spec hQ).2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simpa using hx
  · by_contra hk_out; exact Nat.find_min hQ hk ⟨hkpos, hk_out⟩

private lemma int_interval_mem_of_nat_arc {p : ℕ} (S : Set (ZMod p)) (a : ℤ) (N : ℕ)
    (h : ∀ k : ℕ, k < N → ((a : ZMod p) + (k : ZMod p)) ∈ S) :
    ∀ i : ℤ, a ≤ i → i ≤ a + N - 1 → (i : ZMod p) ∈ S := by
  intro i hi1 hi2
  have hmem := h (i - a).toNat (by omega)
  have hi_eq : a + ((i - a).toNat : ℤ) = i := by omega
  rwa [← Int.cast_natCast, ← Int.cast_add, hi_eq] at hmem

private lemma exists_minimal_arc_configuration {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {A B : Set (ZMod p)}
    (hred : (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A B) :
    ∃ (A₀ B₀ : Set (ZMod p)) (L : ℕ),
      1 ≤ L ∧ 2 * L ≤ p ∧
      (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A₀ B₀ ∧
      (∀ i : ℤ, -(((L - 1) / 2 : ℕ) : ℤ) ≤ i → i ≤ ((L / 2 : ℕ) : ℤ) → (i : ZMod p) ∈ A₀) ∧
      (∀ i : ℤ, ((L / 2 + 1 : ℕ) : ℤ) ≤ i → i ≤ ((L / 2 + L : ℕ) : ℤ) → (i : ZMod p) ∈ B₀) ∧
      (∀ i : ℤ, -(((L - 1) / 2 + L : ℕ) : ℤ) ≤ i → i ≤ -(((L - 1) / 2 + 1 : ℕ) : ℤ) →
        (i : ZMod p) ∈ B₀) ∧
      (p < 4 * L →
        ∀ i : ℤ, ((L / 2 + 1 : ℕ) : ℤ) ≤ i → i ≤ ((p - (L - 1) / 2 - 1 : ℕ) : ℤ) →
        (i : ZMod p) ∈ B₀) := by
  classical
  set P := paleyPathSystem hp5 hneg1 h2 h3
  let HasLen : ℕ → Prop := fun L ↦
    ∃ A' B' : Set (ZMod p), P.IsReduction A' B' ∧ ∃ x, HasMonoArc A' x L
  have hAc : Aᶜ.Nonempty := by
    obtain ⟨b, hb⟩ := hred.2.2.2.1
    exact ⟨b, fun hba ↦ Set.disjoint_left.mp hred.1 hba hb⟩
  have hEx : ∃ L, HasLen L := by
    obtain ⟨x, L₀, hL₀⟩ := exists_hasMonoArc A hred.2.2.1 hAc
    exact ⟨L₀, A, B, hred, x, hL₀⟩
  let L := Nat.find hEx
  have hL_min : ∀ A' B' x L', P.IsReduction A' B' → HasMonoArc A' x L' → L ≤ L' :=
    fun A' B' x L' hR' hM' ↦ Nat.find_min' hEx ⟨A', B', hR', x, hM'⟩
  obtain ⟨A', B', hred', x, hL1, hLp, hx1, hxarc, hxL⟩ := Nat.find_spec hEx
  set u : ℕ := (L - 1) / 2
  set v : ℕ := L / 2
  have huv : u + v + 1 = L := by omega
  let c : ZMod p := x + (u : ZMod p)
  let A₀ : Set (ZMod p) := (· + c) ⁻¹' A'
  let B₀ : Set (ZMod p) := (· + c) ⁻¹' B'
  have hred0 : P.IsReduction A₀ B₀ := isReduction_shift hp5 hneg1 h2 h3 hred' c
  have hA₀_nat : ∀ k : ℕ, k < L → (((-(u : ℤ) : ℤ) : ZMod p) + (k : ZMod p)) ∈ A₀ := by
    intro k hk
    change (((-(u : ℤ) : ℤ) : ZMod p) + (k : ZMod p) + (x + (u : ZMod p))) ∈ A'
    have heq : (((-(u : ℤ) : ℤ) : ZMod p) + (k : ZMod p) + (x + (u : ZMod p))) =
        x + (k : ZMod p) := by push_cast; ring
    rw [heq]; exact hxarc k hk
  have hA₀ : ∀ i : ℤ, -(u : ℤ) ≤ i → i ≤ (v : ℤ) → (i : ZMod p) ∈ A₀ :=
    fun i hi1 hi2 ↦ int_interval_mem_of_nat_arc A₀ (-u) L hA₀_nat i hi1 (by omega)
  let yR : ZMod p := ((v + 1 : ℤ) : ZMod p)
  let yL : ZMod p := (-(u + 1 : ℤ) : ZMod p)
  have hv1_in_B : yR ∈ B₀ := by
    rw [← not_mem_left_iff_mem_right hred0]
    change yR + (x + (u : ZMod p)) ∉ A'
    have heq : yR + (x + (u : ZMod p)) = x + (L : ZMod p) := by
      rw [← huv]; push_cast [yR]; ring
    rwa [heq]
  have hu1_in_B : yL ∈ B₀ := by
    rw [← not_mem_left_iff_mem_right hred0]
    change yL + (x + (u : ZMod p)) ∉ A'
    have heq : yL + (x + (u : ZMod p)) = x - 1 := by push_cast [yL]; ring
    rwa [heq]
  have hyR1_out : yR - 1 ∉ B₀ := by
    rw [not_mem_right_iff_mem_left hred0]
    have heq : yR - 1 = ((v : ℤ) : ZMod p) := by push_cast [yR]; ring
    rw [heq]; exact hA₀ v (by omega) le_rfl
  have hpL_pos : 1 ≤ p - L := by omega
  have hypL_out : (yR + ((p - L : ℕ) : ZMod p)) ∉ B₀ := by
    rw [not_mem_right_iff_mem_left hred0]
    have hsum : ((v + 1 + (p - L) + u : ℕ) : ZMod p) = 0 := by
      rw [show v + 1 + (p - L) + u = p by omega, ZMod.natCast_self]
    have heq : yR + ((p - L : ℕ) : ZMod p) = ((-(u : ℤ) : ℤ) : ZMod p) := by
      calc yR + ((p - L : ℕ) : ZMod p)
          = ((v + 1 + (p - L) + u : ℕ) : ZMod p) - (u : ZMod p) := by push_cast [yR]; ring
        _ = ((-(u : ℤ) : ℤ) : ZMod p) := by rw [hsum]; push_cast; ring
    rw [heq]; exact hA₀ (-u) le_rfl (by omega)
  let QR : ℕ → Prop := fun k ↦ 1 ≤ k ∧ (yR + (k : ZMod p)) ∉ B₀
  have hQR : ∃ k, QR k := ⟨p - L, hpL_pos, hypL_out⟩
  let LR := Nat.find hQR
  have hLR_spec : QR LR := Nat.find_spec hQR
  have hLR_le : LR ≤ p - L := Nat.find_min' hQR ⟨hpL_pos, hypL_out⟩
  have hLR_arc : HasMonoArc B₀ yR LR := by
    refine ⟨hLR_spec.1, by omega, hyR1_out, fun k hk ↦ ?_, hLR_spec.2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hv1_in_B
    · by_contra hk_out; exact Nat.find_min hQR hk ⟨hkpos, hk_out⟩
  have hL_le_LR : L ≤ LR := hL_min B₀ A₀ yR LR (isReduction_symm hred0) hLR_arc
  have h2Lp : 2 * L ≤ p := by omega
  have hB_right : ∀ i : ℤ, ((v + 1 : ℕ) : ℤ) ≤ i → i ≤ ((v + L : ℕ) : ℤ) → (i : ZMod p) ∈ B₀ :=
    fun i hi1 hi2 ↦ int_interval_mem_of_nat_arc B₀ (v + 1) LR hLR_arc.2.2.2.1 i
      (by omega) (by omega)
  have hyLp_out : (yL - ((p - L : ℕ) : ZMod p)) ∉ B₀ := by
    rw [not_mem_right_iff_mem_left hred0]
    have hsum : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have heq : yL - ((p - L : ℕ) : ZMod p) = ((v : ℤ) : ZMod p) := by
      have hInt : -(u + 1 : ℤ) - ((p - L : ℕ) : ℤ) + (p : ℤ) = (v : ℤ) := by omega
      calc yL - ((p - L : ℕ) : ZMod p)
          = yL - ((p - L : ℕ) : ZMod p) + ((p : ℕ) : ZMod p) := by rw [hsum, add_zero]
        _ = (((-(u + 1 : ℤ) - ((p - L : ℕ) : ℤ) + (p : ℤ) : ℤ)) : ZMod p) := by
            push_cast [yL]; ring
        _ = ((v : ℤ) : ZMod p) := by rw [hInt]
    rw [heq]; exact hA₀ v (by omega) le_rfl
  let QL : ℕ → Prop := fun k ↦ 1 ≤ k ∧ (yL - (k : ZMod p)) ∉ B₀
  have hQL : ∃ k, QL k := ⟨p - L, hpL_pos, hyLp_out⟩
  let LL := Nat.find hQL
  have hLL_spec : QL LL := Nat.find_spec hQL
  have hLL_le : LL ≤ p - L := Nat.find_min' hQL ⟨hpL_pos, hyLp_out⟩
  have hLL_mem : ∀ k : ℕ, k < LL → (yL - (k : ZMod p)) ∈ B₀ := fun k hk ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simpa using hu1_in_B
    · by_contra hk_out; exact Nat.find_min hQL hk ⟨hkpos, hk_out⟩
  let xL : ZMod p := yL - ((LL - 1 : ℕ) : ZMod p)
  have hxL_arc : HasMonoArc B₀ xL LL := by
    refine ⟨hLL_spec.1, by omega, ?_, ?_, ?_⟩
    · have h1 : (LL - 1 : ℕ) + 1 = LL := by omega
      have heq : xL - 1 = yL - (LL : ZMod p) := by
        calc xL - 1 = yL - (((LL - 1 : ℕ) + 1 : ℕ) : ZMod p) := by push_cast [xL]; ring
          _ = yL - (LL : ZMod p) := by rw [h1]
      rw [heq]; exact hLL_spec.2
    · intro j hj
      have hmem := hLL_mem (LL - 1 - j) (by omega)
      have h1 : (LL - 1 - j : ℕ) + j = LL - 1 := by omega
      have heq : xL + (j : ZMod p) = yL - ((LL - 1 - j : ℕ) : ZMod p) :=
        calc xL + (j : ZMod p)
            = yL - (((LL - 1 - j : ℕ) + j : ℕ) : ZMod p) + (j : ZMod p) := by rw [h1]
          _ = yL - ((LL - 1 - j : ℕ) : ZMod p) := by push_cast; ring
      rwa [heq]
    · rw [not_mem_right_iff_mem_left hred0]
      have h1 : (LL - 1 : ℕ) + 1 = LL := by omega
      have heq : xL + (LL : ZMod p) = ((-(u : ℤ) : ℤ) : ZMod p) :=
        calc xL + (LL : ZMod p)
            = yL - ((LL - 1 : ℕ) : ZMod p) + (((LL - 1 : ℕ) + 1 : ℕ) : ZMod p) := by rw [h1]
          _ = ((-(u : ℤ) : ℤ) : ZMod p) := by push_cast [yL]; ring
      rw [heq]; exact hA₀ (-u) le_rfl (by omega)
  have hL_le_LL : L ≤ LL := hL_min B₀ A₀ xL LL (isReduction_symm hred0) hxL_arc
  have hB_left : ∀ i : ℤ, -((u + L : ℕ) : ℤ) ≤ i → i ≤ -((u + 1 : ℕ) : ℤ) →
      (i : ZMod p) ∈ B₀ := fun i hi1 hi2 ↦ by
    have hmem := hLL_mem (-(u + 1 : ℤ) - i).toNat (by omega)
    have hi_eq : -(u + 1 : ℤ) - ((-(u + 1 : ℤ) - i).toNat : ℤ) = i := by omega
    have heq : yL - ((-(u + 1 : ℤ) - i).toNat : ZMod p) = (i : ZMod p) := by
      calc yL - ((-(u + 1 : ℤ) - i).toNat : ZMod p)
          = ((-(u + 1 : ℤ) - ((-(u + 1 : ℤ) - i).toNat : ℤ) : ℤ) : ZMod p) := by
            push_cast [yL]; ring
        _ = (i : ZMod p) := by rw [hi_eq]
    rwa [heq] at hmem
  refine ⟨A₀, B₀, L, hL1, h2Lp, hred0, hA₀, hB_right, hB_left, fun h4L i hi1 hi2 ↦ ?_⟩
  have hLR_eq : LR = p - L := by
    by_contra hne
    have hLR_lt : LR < p - L := lt_of_le_of_ne hLR_le hne
    let z : ZMod p := yR + (LR : ZMod p)
    have hz_in_A : z ∈ A₀ := (not_mem_right_iff_mem_left hred0 z).mp hLR_spec.2
    have hz1_out : z - 1 ∉ A₀ := by
      rw [not_mem_left_iff_mem_right hred0]
      have hmem := hLR_arc.2.2.2.1 (LR - 1) (by omega)
      have h1 : (LR - 1 : ℕ) + 1 = LR := by omega
      have heq : z - 1 = yR + ((LR - 1 : ℕ) : ZMod p) := by
        calc z - 1 = yR + (((LR - 1 : ℕ) + 1 : ℕ) : ZMod p) - 1 := by rw [h1]
          _ = yR + ((LR - 1 : ℕ) : ZMod p) := by push_cast; ring
      rwa [heq]
    have hz_lt : L + LR < p - LL := by
      by_contra hge
      let m := p - (L + LR)
      have hm_in_B : (yL - ((m - 1 : ℕ) : ZMod p)) ∈ B₀ := hLL_mem (m - 1) (by omega)
      have hsum : ((m + (L + LR) : ℕ) : ZMod p) = 0 := by
        rw [show m + (L + LR) = p by omega, ZMod.natCast_self]
      have hm1 : (m - 1 : ℕ) + 1 = m := by omega
      have heq : yL - ((m - 1 : ℕ) : ZMod p) = z := by
        calc yL - ((m - 1 : ℕ) : ZMod p)
            = (-(u : ℤ) : ZMod p) - (((m - 1 : ℕ) + 1 : ℕ) : ZMod p) := by push_cast [yL]; ring
          _ = (-(u : ℤ) : ZMod p) - (m : ZMod p) + ((m + (L + LR) : ℕ) : ZMod p) := by
              rw [hm1, hsum, add_zero]
          _ = ((u + v + 1 : ℕ) : ZMod p) + (LR : ZMod p) - (u : ZMod p) := by
              rw [huv]; push_cast; ring
          _ = z := by push_cast [z, yR]; ring
      rw [heq] at hm_in_B
      exact Set.disjoint_left.mp hred0.1 hz_in_A hm_in_B
    let k₂ : ℕ := p - LL - (L + LR)
    have hk₂_out : (z + (k₂ : ZMod p)) ∉ A₀ := by
      rw [not_mem_left_iff_mem_right hred0]
      have hmem := hLL_mem (LL - 1) (by omega)
      have hsum : ((L + LR + k₂ + LL : ℕ) : ZMod p) = 0 := by
        rw [show L + LR + k₂ + LL = p by omega, ZMod.natCast_self]
      have hLL1 : (LL - 1 : ℕ) + 1 = LL := by omega
      have hnat_eq : (v + 1 + LR + k₂) + (u + LL) = L + LR + k₂ + LL := by omega
      have heq : z + (k₂ : ZMod p) = yL - ((LL - 1 : ℕ) : ZMod p) := by
        calc z + (k₂ : ZMod p)
            = ((v + 1 + LR + k₂ : ℕ) : ZMod p) := by push_cast [z, yR]; ring
          _ = ((v + 1 + LR + k₂ : ℕ) : ZMod p) + ((u + LL : ℕ) : ZMod p) -
                ((u + LL : ℕ) : ZMod p) := by ring
          _ = ((L + LR + k₂ + LL : ℕ) : ZMod p) - ((u : ℕ) : ZMod p) -
                (((LL - 1 : ℕ) + 1 : ℕ) : ZMod p) := by
              rw [← Nat.cast_add, hnat_eq, hLL1]; push_cast; ring
          _ = yL - ((LL - 1 : ℕ) : ZMod p) := by rw [hsum]; push_cast [yL]; ring
      rwa [heq]
    let Q₂ : ℕ → Prop := fun m ↦ 1 ≤ m ∧ (z + (m : ZMod p)) ∉ A₀
    have hQ₂ : ∃ m, Q₂ m := ⟨k₂, by omega, hk₂_out⟩
    let L₂ := Nat.find hQ₂
    have hL₂_le : L₂ ≤ k₂ := Nat.find_min' hQ₂ ⟨by omega, hk₂_out⟩
    have hL₂_arc : HasMonoArc A₀ z L₂ := by
      refine ⟨(Nat.find_spec hQ₂).1, by omega, hz1_out, fun m hm ↦ ?_, (Nat.find_spec hQ₂).2⟩
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simpa using hz_in_A
      · by_contra hm_out; exact Nat.find_min hQ₂ hm ⟨hmpos, hm_out⟩
    have hL_le_L₂ : L ≤ L₂ := hL_min A₀ B₀ z L₂ hred0 hL₂_arc
    omega
  exact int_interval_mem_of_nat_arc B₀ (v + 1) LR hLR_arc.2.2.2.1 i
    (by omega) (by omega)

private lemma mem_mid_of_nonSquare {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {A B : Set (ZMod p)}
    (hred : (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A B)
    {x y m : ZMod p} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hnsq : ¬ IsSquare (y - x)) (hne3 : y - x ≠ 3) (hne3' : x - y ≠ 3)
    (hm : (x + y) / 2 = m) : m ∈ A := by
  have hsupp := paleyPathSystem_support_of_nonSquare hp5 hneg1 h2 h3 hxy hnsq hne3 hne3'
  have hmem : m ∈ ((paleyPathSystem hp5 hneg1 h2 h3).path x y).1.support := by
    rw [hsupp, hm]; simp
  exact hred.2.2.2.2.1 x hx y hy m hmem

private lemma irreducible_core_reduction {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) {A B : Set (ZMod p)}
    (hred : (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A B) :
    ∃ (A₀ B₀ : Set (ZMod p)) (L : ℕ),
      8 ≤ L ∧ 2 * L ≤ p ∧ p < 4 * L ∧
      (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A₀ B₀ ∧
      (∀ i : ℤ, -(((L - 1) / 2 : ℕ) : ℤ) ≤ i → i ≤ ((L / 2 : ℕ) : ℤ) → (i : ZMod p) ∈ A₀) ∧
      (∀ i : ℤ, ((L / 2 + 1 : ℕ) : ℤ) ≤ i → i ≤ ((p - (L - 1) / 2 - 1 : ℕ) : ℤ) →
        (i : ZMod p) ∈ B₀) := by
  have hp29 : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
  obtain ⟨A₀, B₀, L, hL1, h2Lp, hred0, hA, hBR, hBL, hLarge⟩ :=
    exists_minimal_arc_configuration hp5 hneg1 h2 h3 hred
  set u := (L - 1) / 2
  set v := L / 2
  by_cases hL1_eq : L = 1
  · exfalso
    have h0A : (0 : ZMod p) ∈ A₀ := by simpa using hA 0 (by omega) (by omega)
    have h1B : (1 : ZMod p) ∈ B₀ := by simpa using hBR 1 (by omega) (by omega)
    have hm1B : (-1 : ZMod p) ∈ B₀ := by simpa using hBL (-1) (by omega) (by omega)
    have h1ne : (1 : ZMod p) ≠ 0 := by simp
    have h5ne : (5 : ZMod p) ≠ 0 := by simp [five_ne_zero_zmod hp5]
    have h0B : (0 : ZMod p) ∈ B₀ := mem_mid_of_nonSquare hp5 hneg1 h2 h3 (isReduction_symm hred0)
      hm1B h1B (fun h ↦ two_ne_zero_zmod hp5 (by linear_combination -h))
      (by rw [show (1 : ZMod p) - (-1) = 2 by ring]; exact h2)
      (fun h ↦ h1ne (by linear_combination -h))
      (fun h ↦ h5ne (by linear_combination -h)) (by simp)
    exact Set.disjoint_left.mp hred0.1 h0A h0B
  · by_cases hL2_eq : L = 2
    · exfalso
      have h0A : (0 : ZMod p) ∈ A₀ := by simpa using hA 0 (by omega) (by omega)
      have hm1B : (-1 : ZMod p) ∈ B₀ := by simpa using hBL (-1) (by omega) (by omega)
      have h2B : (2 : ZMod p) ∈ B₀ := by simpa using hBR 2 (by omega) (by omega)
      have hsupp := paleyPathSystem_support_of_sub_eq_three hp5 hneg1 h2 h3
        (show (2 : ZMod p) - (-1) = 3 by ring)
      have h0B : (0 : ZMod p) ∈ B₀ := hred0.2.2.2.2.2 (-1) hm1B 2 h2B 0 (by rw [hsupp]; simp)
      exact Set.disjoint_left.mp hred0.1 h0A h0B
    · have hL3 : 3 ≤ L := by omega
      by_cases h4L : 4 * L ≤ p
      · exfalso
        have h0A : (0 : ZMod p) ∈ A₀ := by simpa using hA 0 (by omega) (by omega)
        have h_mid : ∀ b : ℕ, v + 1 ≤ b → b ≤ u + L → IsSquare (b : ZMod p) →
            2 * b + 3 < p → False := fun b hb1 hb2 hbsq hb_lt ↦ by
          have hbB : (b : ZMod p) ∈ B₀ := by simpa using hBR (b : ℤ) (by omega) (by omega)
          have hmbB : (-(b : ℤ) : ZMod p) ∈ B₀ := by
            simpa using hBL (-(b : ℤ)) (by omega) (by omega)
          have h2b_lt : 2 * b < p := by omega
          have h2b_ne : ((2 * b : ℕ) : ZMod p) ≠ 0 :=
            natCast_ne_zero_of_lt (2 * b) (by omega) h2b_lt
          have hne_mb : (-(b : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h ↦
            h2b_ne (by
              push_cast at h ⊢
              calc 2 * (b : ZMod p) = (b : ZMod p) - (-(b : ZMod p)) := by ring
                _ = 0 := by rw [h, sub_self])
          have h2b_nsq : ¬ IsSquare ((b : ZMod p) - (-(b : ℤ) : ZMod p)) := by
            rw [show (b : ZMod p) - (-(b : ℤ) : ZMod p) = (2 : ZMod p) * (b : ZMod p) by
              push_cast; ring]
            have hne_b : (b : ZMod p) ≠ 0 := natCast_ne_zero_of_lt b (by omega) (by omega)
            rw [← quadraticChar_neg_one_iff_not_isSquare, map_mul,
              quadraticChar_neg_one_iff_not_isSquare.mpr h2,
              (quadraticChar_one_iff_isSquare hne_b).mpr hbsq]
            norm_num
          have hne3 : (b : ZMod p) - (-(b : ℤ) : ZMod p) ≠ 3 := fun h ↦ by
            have h2b_eq3 : ((2 * b : ℕ) : ZMod p) = ((3 : ℕ) : ZMod p) := by
              push_cast at h ⊢
              calc 2 * (b : ZMod p) = (b : ZMod p) - (-(b : ZMod p)) := by ring
                _ = 3 := h
            rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt h2b_lt,
              Nat.mod_eq_of_lt (by omega)] at h2b_eq3
            omega
          have hne3' : (-(b : ℤ) : ZMod p) - (b : ZMod p) ≠ 3 := fun h ↦
            natCast_ne_zero_of_lt (2 * b + 3) (by omega) hb_lt (by
              push_cast at h ⊢
              calc 2 * (b : ZMod p) + 3 = 3 - ((-(b : ZMod p)) - (b : ZMod p)) := by ring
                _ = 0 := by rw [h, sub_self])
          have h0B : (0 : ZMod p) ∈ B₀ := mem_mid_of_nonSquare hp5 hneg1 h2 h3
            (isReduction_symm hred0) hmbB hbB hne_mb h2b_nsq hne3 hne3' (by push_cast; simp)
          exact Set.disjoint_left.mp hred0.1 h0A h0B
        by_cases hL4 : L = 4
        · exact h_mid 4 (by omega) (by omega) ⟨2, by norm_num⟩ (by omega)
        · have hv1_ne : ((v + 1 : ℕ) : ZMod p) ≠ 0 :=
            natCast_ne_zero_of_lt (v + 1) (by omega) (by omega)
          by_cases hsq1 : IsSquare ((v + 1 : ℕ) : ZMod p)
          · exact h_mid (v + 1) le_rfl (by omega) hsq1 (by omega)
          · have hmul_ne : ((2 * (v + 1) : ℕ) : ZMod p) ≠ 0 :=
              natCast_ne_zero_of_lt (2 * (v + 1)) (by omega) (by omega)
            have hsq2 : IsSquare ((2 * (v + 1) : ℕ) : ZMod p) := by
              rw [← quadraticChar_one_iff_isSquare hmul_ne]
              have hsq1' : ¬ IsSquare ((v : ZMod p) + 1) := by simpa using hsq1
              push_cast
              rw [map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr h2,
                quadraticChar_neg_one_iff_not_isSquare.mpr hsq1']
              norm_num
            exact h_mid (2 * (v + 1)) (by omega) (by omega) hsq2 (by omega)
      · have hp_lt_4L : p < 4 * L := by omega
        exact ⟨A₀, B₀, L, by omega, h2Lp, hp_lt_4L, hred0, hA, hLarge hp_lt_4L⟩

private lemma two_inv_eq_half_add_one {p : ℕ} [Fact p.Prime] (hp5 : 5 < p) :
    (2 : ZMod p)⁻¹ = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have hodd : p % 2 = 1 := prime_mod_two_eq_one hp5
  have hmul : (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p) = 1 := by
    have h2 : 2 * ((p + 1) / 2) = p + 1 := by omega
    calc (2 : ZMod p) * (((p + 1) / 2 : ℕ) : ZMod p)
        = ((2 * ((p + 1) / 2) : ℕ) : ZMod p) := by push_cast; rfl
      _ = ((p + 1 : ℕ) : ZMod p) := by rw [h2]
      _ = ((p : ℕ) : ZMod p) + 1 := by push_cast; rfl
      _ = 1 := by simp
  exact (eq_inv_of_mul_eq_one_right hmul).symm

private lemma not_isSquare_53_zmod_5 : ¬ IsSquare (53 : ZMod 5) := by
  have : (53 : ZMod 5) = 3 := by decide
  rw [this]
  rintro ⟨r, hr⟩
  fin_cases r <;> cases hr

private lemma not_isSquare_eleven_zmod_29 : ¬ IsSquare (11 : ZMod 29) := by
  rintro ⟨r, hr⟩
  fin_cases r <;> cases hr

/-- **Irreducibility for `p ≥ 30` (``)**: for every prime `p ≥ 30` with
`-1 ∈ R` and `2, 3 ∈ N`, `paleyPathSystem` is irreducible. -/
theorem paleyPathSystem_isIrreducible_of_ge_30 {p : ℕ} [Fact p.Prime] (hp30 : 30 ≤ p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyPathSystem (by omega : 5 < p) hneg1 h2 h3).IsIrreducible := by
  intro ⟨A, B, hred⟩
  have hp5 : 5 < p := by omega
  obtain ⟨A₀, B₀, L, hL8, h2Lp, hp4L, hred0, hA, hB⟩ :=
    irreducible_core_reduction hp5 hneg1 h2 h3 hred
  have hodd : p % 2 = 1 := prime_mod_two_eq_one hp5
  have hhalf_B : (2 : ZMod p)⁻¹ ∈ B₀ := by
    rw [two_inv_eq_half_add_one hp5, ← Int.cast_natCast]
    exact hB (((p + 1) / 2 : ℕ) : ℤ) (by omega) (by omega)
  have h_mid : ∀ a : ℕ, 1 < a → a ≤ (L - 1) / 2 → a + 1 ≤ L / 2 →
      ¬ IsSquare ((2 * a + 1 : ℕ) : ZMod p) → 2 * a + 4 < p → False :=
    fun a ha_gt ha1 ha2 hnsq hlt ↦ by
    have hma_A : (-(a : ℤ) : ZMod p) ∈ A₀ := by simpa using hA (-(a : ℤ)) (by omega) (by omega)
    have ha1_A : ((a + 1 : ℤ) : ZMod p) ∈ A₀ := hA (a + 1 : ℤ) (by omega) (by omega)
    have hdiff :
        ((a + 1 : ℤ) : ZMod p) - (-(a : ℤ) : ZMod p) = ((2 * a + 1 : ℕ) : ZMod p) := by
      push_cast; ring
    have h2a1_ne : ((2 * a + 1 : ℕ) : ZMod p) ≠ 0 :=
      natCast_ne_zero_of_lt (2 * a + 1) (by omega) (by omega)
    have hne : (-(a : ℤ) : ZMod p) ≠ ((a + 1 : ℤ) : ZMod p) := fun h ↦
      h2a1_ne (by rw [← hdiff, h, sub_self])
    have hne3 : ((a + 1 : ℤ) : ZMod p) - (-(a : ℤ) : ZMod p) ≠ 3 := fun h ↦ by
      have heq : ((2 * a + 1 : ℕ) : ZMod p) = ((3 : ℕ) : ZMod p) := by
        rw [← hdiff, h]; norm_num
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at heq
      omega
    have hne3' : (-(a : ℤ) : ZMod p) - ((a + 1 : ℤ) : ZMod p) ≠ 3 := fun h ↦
      natCast_ne_zero_of_lt (2 * a + 4) (by omega) hlt (by
        push_cast at h ⊢
        calc 2 * (a : ZMod p) + 4 = 3 - ((-(a : ZMod p)) - ((a : ZMod p) + 1)) := by ring
          _ = 0 := by rw [h, sub_self])
    have h_in_A : (2 : ZMod p)⁻¹ ∈ A₀ := mem_mid_of_nonSquare hp5 hneg1 h2 h3 hred0
      hma_A ha1_A hne (by rwa [hdiff]) hne3 hne3' (by
        calc ((-(a : ℤ) : ZMod p) + ((a + 1 : ℤ) : ZMod p)) / 2 = (1 : ZMod p) / 2 := by
              push_cast; ring_nf
          _ = (2 : ZMod p)⁻¹ := one_div _)
    exact Set.disjoint_left.mp hred0.1 h_in_A hhalf_B
  by_cases h5 : IsSquare (5 : ZMod p)
  · have hmod24 : p % 24 = 5 := (paleyPrime_mod_24_eq_5_iff hp5).mp ⟨hneg1, h2, h3⟩
    have hp61 : 61 ≤ p := by
      rcases (by omega : p = 53 ∨ 61 ≤ p) with rfl | h
      · exfalso
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        have h5' : IsSquare ((5 : ℕ) : ZMod 53) := by norm_num; exact h5
        rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 53) (q := 5)
          (by decide : 53 % 4 = 1) (by decide : 5 ≠ 2)] at h5'
        exact not_isSquare_53_zmod_5 h5'
      · exact h
    have hL16 : 16 ≤ L := by omega
    have h15_nsq : ¬ IsSquare ((15 : ℕ) : ZMod p) := by
      have h5ne : (5 : ZMod p) ≠ 0 := by simpa using natCast_ne_zero_of_lt 5 (by omega) (by omega)
      rw [← quadraticChar_neg_one_iff_not_isSquare, show ((15 : ℕ) : ZMod p) = 3 * 5 by norm_num,
        map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr h3,
        (quadraticChar_one_iff_isSquare h5ne).mpr h5]
      norm_num
    exact h_mid 7 (by omega) (by omega) (by omega) h15_nsq (by omega)
  · exact h_mid 2 (by omega) (by omega) (by omega) (by simpa using h5) (by omega)

/-- Irreducibility of `paleyPathSystem` for the smallest Paley prime `p = 29`. -/
theorem paleyPathSystem_isIrreducible_29 :
    have : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∀ (hneg1 : IsSquare (-1 : ZMod 29)) (h2 : ¬ IsSquare (2 : ZMod 29))
      (h3 : ¬ IsSquare (3 : ZMod 29)),
      (paleyPathSystem (by decide : 5 < 29) hneg1 h2 h3).IsIrreducible := by
  intro _ hneg1 h2 h3 ⟨A, B, hred⟩
  have hp5 : 5 < 29 := by decide
  obtain ⟨A₀, B₀, L, hL8, h2Lp, hp4L, hred0, hA, hB⟩ :=
    irreducible_core_reduction hp5 hneg1 h2 h3 hred
  set u := (L - 1) / 2
  set v := L / 2
  set M := 29 - L
  set uB := (M - 1) / 2
  set vB := M / 2
  let cB : ZMod 29 := ((v + 1 : ℕ) : ZMod 29) + (uB : ZMod 29)
  let A₁ : Set (ZMod 29) := (· + cB) ⁻¹' B₀
  let B₁ : Set (ZMod 29) := (· + cB) ⁻¹' A₀
  have hred1 : (paleyPathSystem hp5 hneg1 h2 h3).IsReduction A₁ B₁ :=
    isReduction_shift hp5 hneg1 h2 h3 (isReduction_symm hred0) cB
  have hm7_A1 : (-7 : ZMod 29) ∈ A₁ := by
    change (-7 : ZMod 29) + cB ∈ B₀
    rw [show (-7 : ZMod 29) + cB = (((-7 : ℤ) + (v + 1 : ℤ) + (uB : ℤ) : ℤ) : ZMod 29) by
      push_cast [cB]; ring]
    exact hB _ (by omega) (by omega)
  have h4_A1 : (4 : ZMod 29) ∈ A₁ := by
    change (4 : ZMod 29) + cB ∈ B₀
    rw [show (4 : ZMod 29) + cB = (((4 : ℤ) + (v + 1 : ℤ) + (uB : ℤ) : ℤ) : ZMod 29) by
      push_cast [cB]; ring]
    exact hB _ (by omega) (by omega)
  have h13_B1 : (13 : ZMod 29) ∈ B₁ := by
    change (13 : ZMod 29) + cB ∈ A₀
    have h29 : (29 : ZMod 29) = 0 := rfl
    rw [show (13 : ZMod 29) + cB = (((13 : ℤ) + (v + 1 : ℤ) + (uB : ℤ) - 29 : ℤ) : ZMod 29) by
      push_cast [cB]; rw [h29]; ring]
    exact hA _ (by omega) (by omega)
  have hmid : (((-7 : ZMod 29) + 4) / 2 : ZMod 29) = 13 :=
    calc ((-7 : ZMod 29) + 4) / 2 = (13 * 2) / 2 := by congr 1
      _ = 13 := mul_div_cancel_right₀ 13 (by decide : (2 : ZMod 29) ≠ 0)
  have h13_A1 : (13 : ZMod 29) ∈ A₁ := mem_mid_of_nonSquare hp5 hneg1 h2 h3 hred1
    hm7_A1 h4_A1 (by decide)
    (by rw [show (4 : ZMod 29) - (-7) = 11 by ring]; exact not_isSquare_eleven_zmod_29)
    (by decide) (by decide) hmid
  exact Set.disjoint_left.mp hred1.1 h13_A1 h13_B1

/-- Unconditional irreducibility of `paleyPathSystem` for all primes `p > 5` with `-1 ∈ R` and
`2, 3 ∈ N`. -/
theorem paleyPathSystem_isIrreducible {p : ℕ} [Fact p.Prime] (hp5 : 5 < p)
    (hneg1 : IsSquare (-1 : ZMod p)) (h2 : ¬ IsSquare (2 : ZMod p))
    (h3 : ¬ IsSquare (3 : ZMod p)) :
    (paleyPathSystem hp5 hneg1 h2 h3).IsIrreducible := by
  by_cases hp30 : 30 ≤ p
  · exact paleyPathSystem_isIrreducible_of_ge_30 hp30 hneg1 h2 h3
  · have hp29_ge : 29 ≤ p := paleyPrime_ge_29 hp5 hneg1 h2 h3
    have hp29 : p = 29 := by omega
    subst hp29
    exact paleyPathSystem_isIrreducible_29 hneg1 h2 h3

end Irreducibility

end Papers.arxiv_2104_08770
