module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu Mondal, Krishnendu Paul, Shameek
   Paul, "Zero-sum constants related to the Jacobi symbol", arXiv:2111.14477,
   https://arxiv.org/abs/2111.14477. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_14477.Defs

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 1 Consecutive Zero-Sum Constants for `arXiv:2111.14477v3`

This module formalizes the consecutive zero-sum constants `C_{U(n)}(n) = 2 ^ Ω(n)` for odd `n`
and `C_{Q_p}(p) = 3` for odd primes `p`, together with their combined statements `\label{un}` and
`\label{q}` from Section 1 of `main.tex` (`arXiv:2111.14477v3`).

## Main declarations

- **Infix lifting**: `exists_infix_of_infix_map`.
- **Unit consecutive zero-sum constant**: `cun`, `un`.
- **Quadratic-residue consecutive zero-sum constant**: `cq`, `q`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 1 (`main.tex:112-114`, Theorem `\label{un}`): `cun`, `un`.
- Section 1 (`main.tex:118-120`, Theorem `\label{q}`): `cq`, `q`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-! ### 1. List Infix Lifting -/

/-- Lift a contiguous infix of `S.map f` back to a contiguous infix of `S`. -/
theorem exists_infix_of_infix_map {α β : Type*} (f : α → β) {S : List α} {T' : List β}
    (h : T' <:+: S.map f) : ∃ T : List α, T <:+: S ∧ T.map f = T' := by
  rcases h with ⟨L', R', hLR⟩
  refine ⟨(S.drop L'.length).take T'.length, ?_, ?_⟩
  · exact List.infix_iff_prefix_suffix.mpr
      ⟨S.drop L'.length, List.take_prefix _ _, List.drop_suffix _ _⟩
  · rw [List.map_take, List.map_drop, ← hLR, List.append_assoc, List.drop_left, List.take_left]

/-! ### 2. Consecutive Zero-Sum Constant for `U(n)` -/

private lemma cun_le : ∀ (k n : ℕ), Odd n → Ω n = k →
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) ≤ 2 ^ k
  | 0, n, hn, hΩ => by
    have hn1 : n = 1 :=
      (ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp hΩ).resolve_left hn.pos.ne'
    subst hn1
    rw [pow_zero]
    exact (Module.weightedConsecZeroSum_le_card (ZMod 1) (ZMod 1)
      (ZMod.unitPowSet_nonempty 1 1)).trans_eq (Nat.card_zmod 1)
  | k + 1, n, hn, hΩ => by
    have hn0 : n ≠ 0 := hn.pos.ne'
    have : NeZero n := ⟨hn0⟩
    rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty n 1)]
    refine ⟨Nat.pow_pos (by decide), fun S hS ↦ ?_⟩
    by_cases hcnt : ∀ p ∈ n.primeFactors, 2 ≤ S.countP (fun x ↦ decide (x.val.Coprime p))
    · have hSne : S ≠ [] := List.ne_nil_of_length_pos (by rw [hS]; exact Nat.pow_pos (by decide))
      refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum hSne (obs2 hn0 fun p hp ↦ ?_)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact absurd (hn.of_dvd_nat hp_dvd) (by decide)
      have hr_pos : 0 < n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd hp_prime hn0 hp_dvd
      have : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
      let φ := ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p))
      have hcount : (S.map φ).countP (fun y ↦ decide (y.val.Coprime p)) =
          S.countP (fun x ↦ decide (x.val.Coprime p)) := by
        rw [List.countP_map]
        congr 1
        ext x
        rw [Function.comp_apply, decide_eq_decide]
        have hval : (φ x).val = x.val % p ^ n.factorization p := by
          dsimp only [φ]
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          rw [ZMod.castHom_apply, ZMod.cast_natCast (Nat.ordProj_dvd n p), ZMod.val_natCast]
        rw [hval, Nat.coprime_comm, hp_prime.coprime_iff_not_dvd,
          Nat.dvd_mod_iff (dvd_pow_self p hr_pos.ne'), ← hp_prime.coprime_iff_not_dvd,
          Nat.coprime_comm]
      exact ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow_coprime hp_prime hp2
        (n.factorization p) (hcount ▸ hcnt p hp)
    · push Not at hcnt
      rcases hcnt with ⟨p, hp, hlt⟩
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hn'_ne : n / p ≠ 0 :=
        Nat.div_ne_zero_iff.mpr ⟨hp_prime.ne_zero, Nat.le_of_dvd hn.pos hpd⟩
      have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
      have hΩ' : Ω (n / p) = k := by
        have h1 : Ω n = 1 + Ω (n / p) := by
          conv_lhs => rw [← hmul]
          rw [ArithmeticFunction.cardFactors_mul hp_prime.ne_zero hn'_ne,
            ArithmeticFunction.cardFactors_apply_prime hp_prime]
        omega
      have hcnt' : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) < 2 := by
        have heq : S.countP (fun x : ZMod n ↦ decide (¬ p ∣ x.val)) =
            S.countP (fun x ↦ decide (x.val.Coprime p)) := by
          congr 1
          ext x
          rw [decide_eq_decide, Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
        omega
      have hlen' : S.length = 2 * 2 ^ k := by rw [hS, pow_succ']
      obtain ⟨T, hT_len, hT_inf, hT_not⟩ :=
        List.exists_infix_forall_not_of_countP_lt (fun x : ZMod n ↦ ¬ p ∣ x.val) (d := 2)
          (q := 2 ^ k) (by decide) hlen' hcnt'
      have hT_dvd : ∀ x ∈ T, p ∣ x.val := fun x hx ↦ not_not.mp (hT_not x hx)
      have hn' : Odd (n / p) := hn.of_dvd_nat (Nat.div_dvd_of_dvd hpd)
      have hih := cun_le k (n / p) hn' hΩ'
      have : NeZero (n / p) := ⟨hn'_ne⟩
      let T' : List (ZMod (n / p)) := T.map (fun x ↦ ((x.val / p : ℕ) : ZMod (n / p)))
      have hT'_consec : T'.HasWeightedConsecZeroSum (ZMod.unitPowSet (n / p) 1) :=
        Module.hasWeightedConsecZeroSum_of_weightedConsecZeroSum_le
          (ZMod.unitPowSet_nonempty (n / p) 1) (by simpa [T', hT_len] using hih)
      exact (ZMod.hasWeightedConsecZeroSum_unitPowSet_of_dvd_val hn0 hpd hT_dvd
        hT'_consec).mono hT_inf

/-- For every odd natural number `n`, `C_{U(n)}(n) = 2 ^ Ω(n)`. -/
theorem cun {n : ℕ} (hn : Odd n) :
    Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = 2 ^ Ω n :=
  le_antisymm (cun_le (Ω n) n hn rfl)
    (ZMod.weightedConsecZeroSum_unitPowSet_one_ge_two_pow n hn.pos.ne')

/-- For every odd natural number `n`, `D_{U(n)}(n) = Ω(n) + 1` and `C_{U(n)}(n) = 2 ^ Ω(n)`. -/
theorem un {n : ℕ} (hn : Odd n) :
    Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = Ω n + 1 ∧
      Module.weightedConsecZeroSum (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = 2 ^ Ω n := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  exact ⟨dun n, cun hn⟩

/-! ### 3. Consecutive Zero-Sum Constant for `Q_p` -/

private lemma zmod3_nonzero_consec :
    ∀ x y z : ZMod 3, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      x + y = 0 ∨ y + z = 0 ∨ x + y + z = 0 := by
  decide

private lemma zmod5_nonzero_consec :
    ∀ x y z : ZMod 5, x ≠ 0 → y ≠ 0 → z ≠ 0 →
      (x + y = 0 ∨ 4 * x + y = 0) ∨
      (y + z = 0 ∨ 4 * y + z = 0) ∨
      (x + y + z = 0 ∨ x + 4 * y + z = 0 ∨ x + y + 4 * z = 0 ∨ 4 * x + y + z = 0) := by
  decide

private lemma zmod5_four_mem_unitPowSet_two : (4 : ZMod 5) ∈ ZMod.unitPowSet 5 2 :=
  ⟨ZMod.unitOfCoprime 2 (by decide), by decide⟩

/-- For every odd prime `p`, `C_{Q_p}(p) = 3`. -/
theorem cq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  apply le_antisymm
  · rw [Module.weightedConsecZeroSum_le_iff (ZMod.unitPowSet_nonempty p 2)]
    refine ⟨by decide, fun S hS ↦ ?_⟩
    rcases S with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩
    · simp only [List.length_nil] at hS; omega
    · simp only [List.length_cons, List.length_nil] at hS; omega
    · simp only [List.length_cons, List.length_nil] at hS; omega
    · by_cases hz : x = 0 ∨ y = 0 ∨ z = 0
      · rcases hz with rfl | rfl | rfl
        · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 2) (by simp)
        · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 2) (by simp)
        · exact List.hasWeightedConsecZeroSum_of_zero_mem (ZMod.unitPowSet_nonempty p 2) (by simp)
      · push Not at hz
        rcases hz with ⟨hx, hy, hz⟩
        by_cases hp7 : 7 ≤ p
        · let e : ZMod p ≃+* ZMod (p ^ 1) := ZMod.ringEquivCongr (pow_one p).symm
          have hunits : 3 ≤ Nat.card {i : Fin ([x, y, z].map e).length //
              IsUnit ([x, y, z].map e)[i]} := by
            have hcard3 : Fintype.card (Fin 3) ≤
                Nat.card {i : Fin ([x, y, z].map e).length // IsUnit ([x, y, z].map e)[i]} := by
              rw [Nat.card_eq_fintype_card]
              refine Fintype.card_le_of_injective
                (fun j : Fin 3 ↦ ⟨⟨j.1, by simp⟩, ?_⟩) (fun j₁ j₂ h ↦ ?_)
              · fin_cases j <;> simp [isUnit_iff_ne_zero, hx, hy, hz]
              · exact Fin.ext (Fin.ext_iff.mp (congrArg Subtype.val h))
            simpa using hcard3
          have hp1 := ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 1 hunits
          have hback := (List.isWeightedZeroSum_map_ringEquiv_iff e.symm).mpr hp1
          have hmap_id : ([x, y, z].map e).map e.symm = [x, y, z] := by simp
          have hpow_eq : e.symm '' ZMod.unitPowSet (p ^ 1) 2 = ZMod.unitPowSet p 2 := by
            have hsub : (e.symm : ZMod (p ^ 1) →+* ZMod p) =
                ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) := Subsingleton.elim _ _
            have : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.ne_zero⟩
            change (e.symm : ZMod (p ^ 1) →+* ZMod p) '' ZMod.unitPowSet (p ^ 1) 2 =
              ZMod.unitPowSet p 2
            rw [hsub]
            exact ZMod.castHom_image_unitPowSet_eq (m := p) (n := p ^ 1) (j := 2)
              (dvd_pow_self p one_ne_zero)
          rw [hmap_id, hpow_eq] at hback
          exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) hback
        · have hp35 : p = 3 ∨ p = 5 := by
            have := hp.two_le
            rcases eq_or_ne p 3 with rfl | h3
            · left; rfl
            · right
              have h4 : p ≠ 4 := fun h4 ↦ by subst h4; exact absurd hp (by decide)
              have h6 : p ≠ 6 := fun h6 ↦ by subst h6; exact absurd hp (by decide)
              omega
          rcases hp35 with rfl | rfl
          · have h1_mem : (1 : ZMod 3) ∈ ZMod.unitPowSet 3 2 := ZMod.one_mem_unitPowSet 3 2
            rcases zmod3_nonzero_consec x y z hx hy hz with h | h | h
            · exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
                (List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa using h⟩)).mono
                ⟨[], [z], rfl⟩
            · exact (List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
                (List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa using h⟩)).mono
                ⟨[x], [], rfl⟩
            · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
                (List.isWeightedZeroSum_triple.mpr
                  ⟨1, h1_mem, 1, h1_mem, 1, h1_mem, by simpa using h⟩)
          · have h1_mem : (1 : ZMod 5) ∈ ZMod.unitPowSet 5 2 := ZMod.one_mem_unitPowSet 5 2
            have h4_mem : (4 : ZMod 5) ∈ ZMod.unitPowSet 5 2 := zmod5_four_mem_unitPowSet_two
            have hpair : ∀ u v : ZMod 5, (u + v = 0 ∨ 4 * u + v = 0) →
                ([u, v] : List (ZMod 5)).HasWeightedConsecZeroSum (ZMod.unitPowSet 5 2) := by
              rintro u v (huv | huv)
              · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
                  (List.isWeightedZeroSum_pair.mpr ⟨1, h1_mem, 1, h1_mem, by simpa using huv⟩)
              · exact List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp)
                  (List.isWeightedZeroSum_pair.mpr ⟨4, h4_mem, 1, h1_mem, by simpa using huv⟩)
            rcases zmod5_nonzero_consec x y z hx hy hz with hxy | hyz | hxyz
            · exact (hpair x y hxy).mono ⟨[], [z], rfl⟩
            · exact (hpair y z hyz).mono ⟨[x], [], rfl⟩
            · refine List.HasWeightedConsecZeroSum.of_isWeightedZeroSum (by simp) ?_
              rcases hxyz with h | h | h | h
              · exact List.isWeightedZeroSum_triple.mpr
                  ⟨1, h1_mem, 1, h1_mem, 1, h1_mem, by simpa using h⟩
              · exact List.isWeightedZeroSum_triple.mpr
                  ⟨1, h1_mem, 4, h4_mem, 1, h1_mem, by simpa using h⟩
              · exact List.isWeightedZeroSum_triple.mpr
                  ⟨1, h1_mem, 1, h1_mem, 4, h4_mem, by simpa using h⟩
              · exact List.isWeightedZeroSum_triple.mpr
                  ⟨4, h4_mem, 1, h1_mem, 1, h1_mem, by simpa using h⟩
    · simp only [List.length_cons] at hS; omega
  · rw [← dq hp hp2]
    exact Module.weightedDavenport_le_weightedConsecZeroSum (ZMod p) (ZMod p)
      (ZMod.unitPowSet_nonempty p 2)

/-- For every odd prime `p`, `C_{Q_p}(p) = D_{Q_p}(p) = 3`. -/
theorem q {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedConsecZeroSum (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 ∧
      Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 :=
  ⟨cq hp hp2, dq hp hp2⟩

end Papers.arxiv_2111_14477

end
