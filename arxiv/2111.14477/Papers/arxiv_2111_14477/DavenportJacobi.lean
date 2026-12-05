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

public import Papers.arxiv_2111_14477.JacobiLifting

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Davenport Constants for `S(n)` over Squarefree Moduli (`arXiv:2111.14477v3`, Sections 2–3)

This module establishes the subgroup-index proposition `\label{indexs}`, the prime-power
zero-sum lemmas `\label{gri}`, `\label{cm}` (with small-prime
remark), the squarefree Jacobi-kernel zero-sum lemmas `\label{gs}` and `\label{gs'}`, and Theorem
`\label{dsn}` evaluating `D_{S(n)}(n)`.

## Main declarations

- **Subgroup index & prime-power tools**: `indexs`, `indexs_squarefree`, `gri`, `cm'`, `kneser`,
  `cm`, `cm_small_prime_remark`.
- **Squarefree weighted zero-sum & Davenport constant**: `gs`,
  `isWeightedZeroSum_jacobiKernel_of_three_coprime`, `gs'`, `dsn_omega_one`, `dsn_squarefree`,
  `dsn`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Proposition `\label{indexs}` and remark (`main.tex:179-189`): `indexs`, `indexs_squarefree`.
- Lemmas `\label{gri}`, Corollary `\label{cm}`, and small-prime
  remark (`main.tex:217-245`): `gri`, `cm'`, `kneser`, `cm`, `cm_small_prime_remark`.
- Lemmas `\label{gs}` and `\label{gs'}` (`main.tex:257-285`): `gs`,
  `isWeightedZeroSum_jacobiKernel_of_three_coprime`, `gs'`.
- Theorem `\label{dsn}` (`main.tex:287-313`): `dsn_omega_one`, `dsn_squarefree`, `dsn`.

## Formalization notes

None in this module (the Section 5 `\label{gl}` omitted `7 ≤ p` condition in the second disjunct
is handled in `DavenportAlt`).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega Pointwise NumberTheorySymbols

/-! ### 1. Subgroup Index and Prime-Power Building Blocks -/

/-- Proposition `\label{indexs}` (`main.tex:179-181`): for odd `n`, `S(n) = U(n)` when `n` is a
square, and otherwise `S(n)` has index `2` in `U(n)`. -/
theorem indexs {n : ℕ} (hn : Odd n) :
    (IsSquare n → jacobiKernel n = ZMod.unitPowSet n 1 ∧ (jacobiUnitHom n hn).ker = ⊤) ∧
    (¬ IsSquare n → (jacobiUnitHom n hn).ker.index = 2) := by
  constructor
  · intro hsq
    refine ⟨jacobiKernel_of_isSquare hn hsq, ?_⟩
    rw [eq_top_iff]
    intro u _
    rw [← coe_mem_jacobiKernel_iff_ker hn u, jacobiKernel_of_isSquare hn hsq,
      ZMod.unitPowSet_one_exponent]
    exact u.isUnit
  · intro hnsq
    have hsurj : Function.Surjective (jacobiUnitHom n hn) := by
      intro y
      rcases Int.units_eq_one_or y with rfl | rfl
      · exact ⟨1, map_one _⟩
      · obtain ⟨b, hb⟩ := exists_unit_jacobiSym_neg_one hn hnsq
        refine ⟨b, Units.ext ?_⟩
        simpa [jacobiUnitHom_apply] using hb
    let e := QuotientGroup.quotientKerEquivOfSurjective (jacobiUnitHom n hn) hsurj
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    decide

/-- Remark (`main.tex:187-189`): if `n > 1` is odd and squarefree, then `S(n)` has index `2` in
`U(n)`. -/
theorem indexs_squarefree {n : ℕ} (hn : Odd n) (hsq : Squarefree n) (hn1 : 1 < n) :
    (jacobiUnitHom n hn).ker.index = 2 := by
  refine (indexs hn).2 ?_
  rintro ⟨k, rfl⟩
  have hk1 : 1 < k := by nlinarith
  obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd hk1.ne'
  exact hp.not_isUnit (hsq p (mul_dvd_mul hpk hpk))

/-- Griffiths' lemma: for an odd prime `p`, if a sequence `S` over `ZMod (p ^ r)`
has at least two terms coprime to `p`, then `S` is a `U(p ^ r)`-weighted zero-sum sequence. -/
theorem gri {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (r : ℕ) {S : List (ZMod (p ^ r))}
    (h : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 1) := by
  classical
  rw [List.natCard_subtype_eq_countP (fun x : ZMod (p ^ r) ↦ x.val.Coprime p) S] at h
  exact ZMod.isWeightedZeroSum_unitPowSet_one_of_primePow_coprime hp hp2 r h

/-- Lemma `\label{cm'}`: for prime `p ≥ 7`, `r : ℕ`, and `x₁, x₂, x₃ ∈ U(p ^ r)`,
`U(p^r)^2 * x₁ + U(p^r)^2 * x₂ + U(p^r)^2 * x₃ = ZMod (p ^ r)`. -/
theorem cm' {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (x₁ x₂ x₃ : (ZMod (p ^ r))ˣ) :
    ((fun a ↦ a * (x₁ : ZMod (p ^ r))) '' ZMod.unitPowSet (p ^ r) 2) +
      ((fun a ↦ a * (x₂ : ZMod (p ^ r))) '' ZMod.unitPowSet (p ^ r) 2) +
      ((fun a ↦ a * (x₃ : ZMod (p ^ r))) '' ZMod.unitPowSet (p ^ r) 2) = Set.univ := by
  have h := ZMod.three_unitPowSet_two_smul_add_eq_univ_primePow hp hp7 x₁ x₂ x₃
  simpa only [mul_comm] using h

/-- Corollary `\label{cm}`: for prime `p ≥ 7` and `r : ℕ`, any sequence over `ZMod (p ^ r)` with
at least three unit entries is `U(p ^ r)^2`-weighted zero-sum. -/
theorem cm {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {S : List (ZMod (p ^ r))}
    (h : 3 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    S.IsWeightedZeroSum (ZMod.unitPowSet (p ^ r) 2) :=
  ZMod.isWeightedZeroSum_unitPowSet_two_of_primePow hp hp7 r h

/-- Remark (`main.tex:243-245`): Corollary `\label{cm}` fails for primes `< 7`: `[1, 1, 1]` over
`ZMod 2` and `ZMod 5`, and `[1, 2, 1]` over `ZMod 3`, are not `U(n)^2`-weighted zero-sum. -/
theorem cm_small_prime_remark :
    ¬ ([1, 1, 1] : List (ZMod 2)).IsWeightedZeroSum (ZMod.unitPowSet 2 2) ∧
      ¬ ([1, 2, 1] : List (ZMod 3)).IsWeightedZeroSum (ZMod.unitPowSet 3 2) ∧
      ¬ ([1, 1, 1] : List (ZMod 5)).IsWeightedZeroSum (ZMod.unitPowSet 5 2) :=
  ZMod.quadratic_unitPowSet_small_prime_sharpness

/-- Lemma `\label{kneser}`: for prime `p ≥ 7`, `1 ≤ r`, units `x₁, x₂, x₃ ∈ U(p ^ r)`, and any
selector `f : Fin 3 → Bool` choosing `U(p^r)^2` or `U(p^r) \ U(p^r)^2`, we have
`A_{f 0} * x₁ + A_{f 1} * x₂ + A_{f 2} * x₃ = ZMod (p ^ r)`. -/
theorem kneser {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : 1 ≤ r)
    (x₁ x₂ x₃ : (ZMod (p ^ r))ˣ) (f : Fin 3 → Bool) :
    let A₁ : Set (ZMod (p ^ r)) := ZMod.unitPowSet (p ^ r) 2
    let A₂ : Set (ZMod (p ^ r)) := {x : ZMod (p ^ r) | IsUnit x} \ ZMod.unitPowSet (p ^ r) 2
    let pick : Bool → Set (ZMod (p ^ r)) := fun b ↦ if b then A₁ else A₂
    ((fun a ↦ a * (x₁ : ZMod (p ^ r))) '' pick (f 0)) +
      ((fun a ↦ a * (x₂ : ZMod (p ^ r))) '' pick (f 1)) +
      ((fun a ↦ a * (x₃ : ZMod (p ^ r))) '' pick (f 2)) = Set.univ :=
  ZMod.three_coset_unitPowSet_two_add_eq_univ_primePow hp hp7 hr x₁ x₂ x₃ f

/-! ### 2. Squarefree CRT Helpers, Lemma `\label{gs}`, and Theorem `\label{dsn}` -/

private lemma odd_of_forall_primeFactors_seven_le {n : ℕ} (hn : n ≠ 0)
    (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p) : Odd n := by
  by_contra heven
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at heven
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  have := hp7 2 h2
  omega

private lemma isWeightedZeroSum_castHom_prime_unitPowSet_one {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hpd : p ∣ n) {S : List (ZMod n)}
    (h2 : 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    (S.map (ZMod.castHom hpd (ZMod p))).IsWeightedZeroSum (ZMod.unitPowSet p 1) := by
  classical
  have : NeZero n := ⟨hn⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hpd1 : p ^ 1 ∣ n := by simpa using hpd
  let S₁ : List (ZMod (p ^ 1)) := S.map (ZMod.castHom hpd1 (ZMod (p ^ 1)))
  have hcop_eq : ∀ i : Fin S.length,
      (S₁[i.1]'(by simp [S₁])).val.Coprime p ↔ S[i].val.Coprime p := fun i ↦ by
    have hval : (S₁[i.1]'(by simp [S₁])).val = S[i].val % p := by
      simp only [S₁, List.getElem_map]
      conv_lhs => rw [← ZMod.natCast_zmod_val S[i.1]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpd1, ZMod.val_natCast, pow_one, Fin.getElem_fin]
    rw [hval, Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.coprime_comm,
      hp.coprime_iff_not_dvd, Nat.dvd_mod_iff (dvd_refl p)]
  have hcard1 : 2 ≤ Nat.card {i : Fin S₁.length // S₁[i].val.Coprime p} := by
    refine le_trans h2 (le_of_eq ?_)
    refine Nat.card_congr (Equiv.subtypeEquiv (finCongr (by simp [S₁])) fun i ↦ ?_)
    exact (hcop_eq i).symm
  have h1 : S₁.IsWeightedZeroSum (ZMod.unitPowSet (p ^ 1) 1) := gri hp hp2 1 hcard1
  have hmap_eq : S₁.map e = S.map (ZMod.castHom hpd (ZMod p)) := by
    rw [List.map_map]
    have hcomp : RingHom.comp e.toRingHom (ZMod.castHom hpd1 (ZMod (p ^ 1))) =
        ZMod.castHom hpd (ZMod p) := Subsingleton.elim _ _
    congr 1
    exact congrArg DFunLike.coe hcomp
  have himg : e.toRingHom '' ZMod.unitPowSet (p ^ 1) 1 ⊆ ZMod.unitPowSet p 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [ZMod.unitPowSet_one_exponent] at hx ⊢
    exact hx.map e.toRingHom
  rw [← hmap_eq]
  exact h1.map_ringHom e.toRingHom himg

private noncomputable def squarefreeEquivPi {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    ZMod n ≃+* (∀ p : n.primeFactors, ZMod p.1) :=
  (ZMod.equivPi n hn).trans
    (RingEquiv.piCongrRight fun p ↦ ZMod.ringEquivCongr (by
      rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors p.2)
        (Nat.dvd_of_mem_primeFactors p.2), pow_one]))

private lemma squarefreeEquivPi_eval {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    (p : n.primeFactors) (x : ZMod n) :
    squarefreeEquivPi hn hsq x p = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) x :=
  congrArg (fun φ : ZMod n →+* ZMod p.1 ↦ φ x)
    (Subsingleton.elim ((Pi.evalRingHom _ p).comp (squarefreeEquivPi hn hsq).toRingHom)
      (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)))

private lemma liftUnits_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    (b : ∀ p : n.primeFactors, (ZMod p.1)ˣ) :
    ∃ u : (ZMod n)ˣ, ∀ p : n.primeFactors,
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u : ZMod n) =
        (b p : ZMod p.1) := by
  let e := squarefreeEquivPi hn hsq
  let u : (ZMod n)ˣ :=
    { val := e.symm fun p ↦ (b p : ZMod p.1)
      inv := e.symm fun p ↦ ((b p)⁻¹ : (ZMod p.1)ˣ)
      val_inv := by
        rw [← map_mul, ← map_one e.symm]
        congr 1; ext p; simp [Units.mul_inv]
      inv_val := by
        rw [← map_mul, ← map_one e.symm]
        congr 1; ext p; simp [Units.inv_mul] }
  refine ⟨u, fun p ↦ ?_⟩
  rw [← squarefreeEquivPi_eval hn hsq p (u : ZMod n)]
  change e (e.symm fun q ↦ (b q : ZMod q.1)) p = (b p : ZMod p.1)
  rw [e.apply_symm_apply]

private lemma coe_mem_jacobiKernel_iff_prod_primeFactors {n : ℕ} (hn : Odd n) (hsq : Squarefree n)
    (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiKernel n ↔
      ∏ p : n.primeFactors,
        J(((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u : ZMod n)).val : ℤ) |
          p.1) = 1 := by
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  rw [coe_mem_jacobiKernel_iff, jacobiSym_eq_prod_primeFactors hn0]
  have hprod :
      ∏ p ∈ n.primeFactors, J(((u : ZMod n).val : ℤ) | p) ^ n.factorization p =
        ∏ p : n.primeFactors,
          J(((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u : ZMod n)).val : ℤ) |
            p.1) := by
    rw [← Finset.prod_coe_sort n.primeFactors]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors p.2)
      (Nat.dvd_of_mem_primeFactors p.2), pow_one,
      jacobiSym_castHom_eq (Nat.dvd_of_mem_primeFactors p.2) (u : ZMod n)]
  rw [hprod]

private lemma prime_jacobiSym_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ g : (ZMod p)ˣ, J((g : ZMod p).val | p) = -1 :=
  exists_unit_jacobiSym_neg_one (hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr)
    hp.not_isSquare

private lemma jacobiSym_unit_eq_one_or_neg_one {p : ℕ} (hp : p.Prime) (u : (ZMod p)ˣ) :
    J((u : ZMod p).val | p) = 1 ∨ J((u : ZMod p).val | p) = -1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcop : ((u : ZMod p).val : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime u
  exact jacobiSym.eq_one_or_neg_one hcop

private lemma prod_int_pm_one {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ x ∈ s, f x = 1 ∨ f x = -1) :
    (∏ x ∈ s, f x) = 1 ∨ (∏ x ∈ s, f x) = -1 := by
  have hsq : (∏ x ∈ s, f x) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun x hx ↦ by rcases hf x hx with h | h <;> rw [h] <;> norm_num
  exact sq_eq_one_iff.mp hsq

private lemma squarefree_prime_weights {n : ℕ} (hn0 : n ≠ 0)
    (hprime_odd : ∀ p : n.primeFactors, p.1 ≠ 2) {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}) :
    ∀ p : n.primeFactors, ∃ a : Fin S.length → (ZMod p.1)ˣ,
      ∑ j : Fin S.length,
        (a j : ZMod p.1) * ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] = 0 := by
  classical
  intro p
  have hp_prime := Nat.prime_of_mem_primeFactors p.2
  have hw := isWeightedZeroSum_castHom_prime_unitPowSet_one hn0 hp_prime (hprime_odd p)
    (Nat.dvd_of_mem_primeFactors p.2) (h2 p.1 p.2)
  rcases hw with ⟨w, hw, hsum⟩
  have hlen : (S.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1))).length =
      S.length := List.length_map _
  have hex : ∀ j : Fin S.length,
      ∃ u : (ZMod p.1)ˣ, (u : ZMod p.1) = w (j.cast hlen.symm) := fun j ↦ by
    have hm := hw (j.cast hlen.symm)
    rw [ZMod.unitPowSet_one_exponent] at hm
    exact ⟨hm.unit, hm.unit_spec⟩
  choose u hu using hex
  refine ⟨u, ?_⟩
  calc
    ∑ j : Fin S.length,
        (u j : ZMod p.1) * ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j]
        = ∑ j : Fin S.length,
            w (j.cast hlen.symm) •
              (S.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)))[j.1] := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hu j, smul_eq_mul, List.getElem_map, Fin.getElem_fin]
    _ = ∑ k : Fin (S.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1))).length,
          w k • (S.map (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)))[k] :=
        Fintype.sum_equiv (finCongr hlen.symm) _ _ fun k ↦ by simp
    _ = 0 := hsum

/-- Lemma `\label{gs}`: when `n` is odd and squarefree, if every prime divisor `p ∣ n` has at
least two terms of `S` coprime to `p`, and at most one term of `S` is a unit, then `S` is
`S(n)`-weighted zero-sum. -/
theorem gs {n : ℕ} (hn : Odd n) (hsq : Squarefree n) {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})
    (h1 : Nat.card {i : Fin S.length // IsUnit S[i]} ≤ 1) :
    S.IsWeightedZeroSum (jacobiKernel n) := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · refine ⟨fun _ ↦ 1, fun _ ↦ one_mem_jacobiKernel 1, ?_⟩
    exact Finset.sum_eq_zero fun i _ ↦ Subsingleton.elim _ 0
  · obtain ⟨p₁, hp₁_prime, hp₁_dvd⟩ := Nat.exists_prime_and_dvd hn1
    have hp₁_mem : p₁ ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₁_prime, hp₁_dvd, hn0⟩
    have hprime_odd : ∀ p : n.primeFactors, p.1 ≠ 2 := fun p h2eq ↦ by
      have hdvd : 2 ∣ n := h2eq ▸ Nat.dvd_of_mem_primeFactors p.2
      exact absurd hn (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd))
    choose a₀ ha₀ using squarefree_prime_weights hn0 hprime_odd h2
    have hg_ex : ∀ p : n.primeFactors, ∃ g : (ZMod p.1)ˣ, J((g : ZMod p.1).val | p.1) = -1 :=
      fun p ↦ prime_jacobiSym_neg_one (Nat.prime_of_mem_primeFactors p.2) (hprime_odd p)
    choose g hg using hg_ex
    let p₁_sub : n.primeFactors := ⟨p₁, hp₁_mem⟩
    let flip₁ : (ZMod p₁_sub.1)ˣ :=
      if hex : ∃ j₀ : Fin S.length, IsUnit S[j₀] then
        if ∏ p : n.primeFactors, J((a₀ p hex.choose : ZMod p.1).val | p.1) = 1 then 1
        else g p₁_sub
      else 1
    let a₁ : ∀ p : n.primeFactors, Fin S.length → (ZMod p.1)ˣ := fun p j ↦
      if hp : p = p₁_sub then hp ▸ (flip₁ * a₀ p₁_sub j) else a₀ p j
    have ha₁_sum : ∀ p : n.primeFactors,
        ∑ j : Fin S.length,
          (a₁ p j : ZMod p.1) * ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] =
          0 := by
      intro p
      by_cases hp : p = p₁_sub
      · subst hp
        simp only [a₁, ↓reduceDIte, Units.val_mul, mul_assoc, ← Finset.mul_sum]
        rw [ha₀ p₁_sub, mul_zero]
      · simp only [a₁, hp, ↓reduceDIte]
        exact ha₀ p
    have ha₁_unit : ∀ j₀ : Fin S.length, IsUnit S[j₀] →
        ∏ p : n.primeFactors, J((a₁ p j₀ : ZMod p.1).val | p.1) = 1 := by
      intro j₀ hj₀
      have hex : ∃ j : Fin S.length, IsUnit S[j] := ⟨j₀, hj₀⟩
      have hjeq : j₀ = hex.choose := by
        have hcard_pos : Nat.card {i : Fin S.length // IsUnit S[i]} ≤ 1 := h1
        have hsub : Subsingleton {i : Fin S.length // IsUnit S[i]} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hcard_pos
          exact hcard_pos
        exact congrArg Subtype.val
          (@Subsingleton.elim _ hsub ⟨j₀, hj₀⟩ ⟨hex.choose, hex.choose_spec⟩)
      have hprod_pm : (∏ p : n.primeFactors, J((a₀ p j₀ : ZMod p.1).val | p.1)) = 1 ∨
          (∏ p : n.primeFactors, J((a₀ p j₀ : ZMod p.1).val | p.1)) = -1 :=
        prod_int_pm_one Finset.univ _ fun p _ ↦
          jacobiSym_unit_eq_one_or_neg_one (Nat.prime_of_mem_primeFactors p.2) _
      have hsplit1 :
          ∏ p : n.primeFactors, J((a₁ p j₀ : ZMod p.1).val | p.1) =
            J((a₁ p₁_sub j₀ : ZMod p₁_sub.1).val | p₁_sub.1) *
              ∏ p ∈ Finset.univ.erase p₁_sub, J((a₁ p j₀ : ZMod p.1).val | p.1) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁_sub)).symm
      have hsplit0 :
          ∏ p : n.primeFactors, J((a₀ p j₀ : ZMod p.1).val | p.1) =
            J((a₀ p₁_sub j₀ : ZMod p₁_sub.1).val | p₁_sub.1) *
              ∏ p ∈ Finset.univ.erase p₁_sub, J((a₀ p j₀ : ZMod p.1).val | p.1) :=
        (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₁_sub)).symm
      have hrest :
          ∏ p ∈ Finset.univ.erase p₁_sub, J((a₁ p j₀ : ZMod p.1).val | p.1) =
            ∏ p ∈ Finset.univ.erase p₁_sub, J((a₀ p j₀ : ZMod p.1).val | p.1) := by
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        simp only [a₁, (Finset.mem_erase.mp hp).1, ↓reduceDIte]
      have hflip : J((a₁ p₁_sub j₀ : ZMod p₁_sub.1).val | p₁_sub.1) =
          J((flip₁ : ZMod p₁_sub.1).val | p₁_sub.1) *
            J((a₀ p₁_sub j₀ : ZMod p₁_sub.1).val | p₁_sub.1) := by
        have : NeZero p₁_sub.1 := ⟨hp₁_prime.ne_zero⟩
        have ha1eq : a₁ p₁_sub j₀ = flip₁ * a₀ p₁_sub j₀ := by simp [a₁]
        rw [ha1eq, Units.val_mul, ZMod.val_mul, Int.natCast_emod, Nat.cast_mul,
          ← jacobiSym.mod_left, jacobiSym.mul_left]
      rw [hsplit1, hrest, hflip, mul_assoc, ← hsplit0]
      rcases hprod_pm with hp1 | hpm1
      · have hf1 : flip₁ = 1 := by simp only [flip₁, hex, ↓reduceDIte, ← hjeq, hp1, ↓reduceIte]
        have : NeZero p₁_sub.1 := ⟨hp₁_prime.ne_zero⟩
        rw [hf1, Units.val_one, ZMod.val_one'' hp₁_prime.ne_one, Nat.cast_one, jacobiSym.one_left,
          hp1, mul_one]
      · have hne1 : ∏ p : n.primeFactors, J((a₀ p j₀ : ZMod p.1).val | p.1) ≠ 1 := by
          rw [hpm1]; decide
        have hf1 : flip₁ = g p₁_sub := by
          simp only [flip₁, hex, ↓reduceDIte, ← hjeq, hne1, ↓reduceIte]
        rw [hf1, hg p₁_sub, hpm1]; norm_num
    have hnot_unit_zero : ∀ j : Fin S.length, ¬ IsUnit S[j] →
        ∃ pz : n.primeFactors,
          ZMod.castHom (Nat.dvd_of_mem_primeFactors pz.2) (ZMod pz.1) S[j] = 0 := by
      intro j hnot
      have hncop : ¬ Nat.Coprime S[j].val n := fun hcop ↦ hnot ((by
        have h1 : IsUnit (S[j].val : ZMod n) := (ZMod.isUnit_iff_coprime S[j].val n).mpr hcop
        rwa [ZMod.natCast_zmod_val] at h1))
      have hgne : Nat.gcd S[j].val n ≠ 1 := fun h1 ↦ hncop h1
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hgne
      have hps : p ∣ S[j].val := dvd_trans hpg (Nat.gcd_dvd_left _ _)
      have hpn : p ∣ n := dvd_trans hpg (Nat.gcd_dvd_right _ _)
      refine ⟨⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩⟩, ?_⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      conv_lhs => rw [← ZMod.natCast_zmod_val S[j]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hpn, ZMod.natCast_eq_zero_iff]
      exact hps
    have hcol : ∀ j : Fin S.length, ∃ b : ∀ p : n.primeFactors, (ZMod p.1)ˣ,
        (∏ p : n.primeFactors, J((b p : ZMod p.1).val | p.1) = 1) ∧
        (∀ p : n.primeFactors,
          (b p : ZMod p.1) * ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] =
            (a₁ p j : ZMod p.1) *
              ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j]) := by
      intro j
      by_cases hj : IsUnit S[j]
      · exact ⟨fun p ↦ a₁ p j, ha₁_unit j hj, fun _ ↦ rfl⟩
      · obtain ⟨pz, hpz⟩ := hnot_unit_zero j hj
        let prodOther : ℤ := ∏ p ∈ Finset.univ.erase pz, J((a₁ p j : ZMod p.1).val | p.1)
        let bpz : (ZMod pz.1)ˣ := if prodOther = 1 then 1 else g pz
        let b : ∀ p : n.primeFactors, (ZMod p.1)ˣ := fun p ↦
          if hp : p = pz then hp ▸ bpz else a₁ p j
        refine ⟨b, ?_, ?_⟩
        · have hsplit :
              ∏ p : n.primeFactors, J((b p : ZMod p.1).val | p.1) =
                J((b pz : ZMod pz.1).val | pz.1) *
                  ∏ p ∈ Finset.univ.erase pz, J((b p : ZMod p.1).val | p.1) :=
            (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ pz)).symm
          have hrest :
              ∏ p ∈ Finset.univ.erase pz, J((b p : ZMod p.1).val | p.1) = prodOther := by
            refine Finset.prod_congr rfl fun p hp ↦ ?_
            simp only [b, (Finset.mem_erase.mp hp).1, ↓reduceDIte]
          have hbpz : b pz = bpz := by simp [b]
          have hpm : prodOther = 1 ∨ prodOther = -1 :=
            prod_int_pm_one (Finset.univ.erase pz) _ fun p _ ↦
              jacobiSym_unit_eq_one_or_neg_one (Nat.prime_of_mem_primeFactors p.2) _
          rw [hsplit, hrest, hbpz]
          have hpz_prime := Nat.prime_of_mem_primeFactors pz.2
          have : NeZero pz.1 := ⟨hpz_prime.ne_zero⟩
          rcases hpm with hpo | hpo
          · have h1 : bpz = 1 := by simp [bpz, hpo]
            rw [h1, Units.val_one, ZMod.val_one'' hpz_prime.ne_one, Nat.cast_one,
              jacobiSym.one_left, hpo, mul_one]
          · have hne1 : prodOther ≠ 1 := by rw [hpo]; decide
            have hg1 : bpz = g pz := by simp [bpz, hne1]
            rw [hg1, hg pz, hpo]; norm_num
        · intro p
          by_cases hp : p = pz
          · subst hp; rw [hpz, mul_zero, mul_zero]
          · simp only [b, hp, ↓reduceDIte]
    choose b hb_jac hb_mul using hcol
    have hu_ex : ∀ j : Fin S.length, ∃ u : (ZMod n)ˣ, ∀ p : n.primeFactors,
        ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u : ZMod n) =
          (b j p : ZMod p.1) := fun j ↦ liftUnits_squarefree hn0 hsq (b j)
    choose u hu using hu_ex
    refine ⟨fun j ↦ (u j : ZMod n), fun j ↦ ?_, ?_⟩
    · rw [coe_mem_jacobiKernel_iff_prod_primeFactors hn hsq]
      calc
        ∏ p : n.primeFactors,
            J(((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u j : ZMod n)).val :
              ℤ) | p.1)
            = ∏ p : n.primeFactors, J(((b j p : ZMod p.1).val : ℤ) | p.1) :=
              Finset.prod_congr rfl fun p _ ↦ by rw [hu j p]
        _ = 1 := hb_jac j
    · apply (squarefreeEquivPi hn0 hsq).injective
      rw [map_zero]
      ext p
      rw [Pi.zero_apply, map_sum, Finset.sum_apply]
      calc
        ∑ j : Fin S.length, squarefreeEquivPi hn0 hsq ((u j : ZMod n) • S[j]) p
            = ∑ j : Fin S.length,
                (b j p : ZMod p.1) *
                  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [squarefreeEquivPi_eval, smul_eq_mul, map_mul, hu j p]
        _ = ∑ j : Fin S.length,
              (a₁ p j : ZMod p.1) *
                ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] :=
            Finset.sum_congr rfl fun j _ ↦ hb_mul j p
        _ = 0 := ha₁_sum p

/-- Shared three-coprime completion lemma (`\label{gs'}` / `\label{dsn}` / `\label{csn}` /
`\label{ld}` / `\label{lc}`): for odd squarefree `n`, if every prime divisor has `≥ 2` terms
of `S` coprime to it and some prime divisor `p₀ ≥ 7` has `≥ 3` terms of `S` coprime to `p₀`,
then `S` is `S(n)`-weighted zero-sum. -/
theorem isWeightedZeroSum_jacobiKernel_of_three_coprime {n p₀ : ℕ} (hn : Odd n)
    (hsq : Squarefree n) (hp₀ : p₀ ∈ n.primeFactors) (hp₀7 : 7 ≤ p₀)
    {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})
    (h3 : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p₀}) :
    S.IsWeightedZeroSum (jacobiKernel n) := by
  classical
  have hn0 : n ≠ 0 := hn.pos.ne'
  have : NeZero n := ⟨hn0⟩
  have hp₀_prime : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀
  have hp₀_dvd : p₀ ∣ n := Nat.dvd_of_mem_primeFactors hp₀
  have hp₀_2 : p₀ ≠ 2 := by omega
  have : NeZero p₀ := ⟨hp₀_prime.ne_zero⟩
  have hprime_odd : ∀ p : n.primeFactors, p.1 ≠ 2 := fun p h2eq ↦
    absurd hn (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr
      (h2eq ▸ Nat.dvd_of_mem_primeFactors p.2)))
  choose a₀ ha₀ using squarefree_prime_weights hn0 hprime_odd h2
  let C : Finset (Fin S.length) := Finset.univ.filter fun j ↦ S[j].val.Coprime p₀
  have hC_card : 3 ≤ C.card := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h3
  obtain ⟨J, hJC, hJcard⟩ := Finset.exists_subset_card_eq hC_card
  let eJ : Fin 3 ≃ J := (J.equivFinOfCardEq hJcard).symm
  let idx : Fin 3 → Fin S.length := fun r ↦ (eJ r).1
  have hidx_inj : Function.Injective idx := fun r₁ r₂ h ↦ eJ.injective (Subtype.ext h)
  have hidx_cop : ∀ r : Fin 3, S[idx r].val.Coprime p₀ := fun r ↦
    (Finset.mem_filter.mp (hJC (eJ r).2)).2
  let p₀_sub : n.primeFactors := ⟨p₀, hp₀⟩
  obtain ⟨g₀, hg₀⟩ := prime_jacobiSym_neg_one hp₀_prime hp₀_2
  let P_other : Fin S.length → ℤ := fun j ↦
    ∏ p ∈ Finset.univ.erase p₀_sub, J((a₀ p j : ZMod p.1).val | p.1)
  have hP_pm : ∀ j, P_other j = 1 ∨ P_other j = -1 := fun j ↦
    prod_int_pm_one _ _ fun p _ ↦
      jacobiSym_unit_eq_one_or_neg_one (Nat.prime_of_mem_primeFactors p.2) _
  let b_rest : Fin S.length → (ZMod p₀)ˣ := fun j ↦
    if P_other j = 1 then 1 else g₀
  let restSum : ZMod p₀ :=
    ∑ j ∈ Finset.univ \ J,
      (b_rest j : ZMod p₀) * ZMod.castHom hp₀_dvd (ZMod p₀) S[j]
  let e₁ : ZMod p₀ ≃+* ZMod (p₀ ^ 1) := ZMod.ringEquivCongr (pow_one p₀).symm
  have hunit_x : ∀ r : Fin 3, IsUnit (ZMod.castHom hp₀_dvd (ZMod p₀) S[idx r]) := fun r ↦ by
    have hcop := hidx_cop r
    have hcast : ZMod.castHom hp₀_dvd (ZMod p₀) S[idx r] = (S[idx r].val : ZMod p₀) := by
      conv_lhs => rw [← ZMod.natCast_zmod_val S[idx r]]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hp₀_dvd]
    rw [hcast]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
  let x_u : Fin 3 → (ZMod (p₀ ^ 1))ˣ := fun r ↦ Units.map e₁.toMonoidHom (hunit_x r).unit
  let f_bool : Fin 3 → Bool := fun r ↦ decide (P_other (idx r) = 1)
  have hcov := kneser hp₀_prime hp₀7 (le_refl 1) (x_u 0) (x_u 1) (x_u 2) f_bool
  have hmem : e₁ (-restSum) ∈ _ := hcov.symm ▸ Set.mem_univ (e₁ (-restSum))
  rcases Set.mem_add.mp hmem with ⟨s01, hs01, s2, hs2, hsum2⟩
  rcases Set.mem_add.mp hs01 with ⟨s0, hs0, s1, hs1, hsum01⟩
  rcases hs0 with ⟨c₀, hc₀, rfl⟩
  rcases hs1 with ⟨c₁, hc₁, rfl⟩
  rcases hs2 with ⟨c₂, hc₂, rfl⟩
  have hpick_unit : ∀ (b : Bool) {c : ZMod (p₀ ^ 1)},
      c ∈ (if b then ZMod.unitPowSet (p₀ ^ 1) 2
        else {x : ZMod (p₀ ^ 1) | IsUnit x} \ ZMod.unitPowSet (p₀ ^ 1) 2) →
      ∃ u : (ZMod p₀)ˣ,
        (u : ZMod p₀) = e₁.symm c ∧
        J((u : ZMod p₀).val | p₀) = (if b then 1 else -1) := by
    intro b c hc
    cases b with
    | true =>
      simp only [↓reduceIte] at hc ⊢
      have hc' : e₁.symm c ∈ ZMod.unitPowSet p₀ 2 := by
        rcases hc with ⟨w, rfl⟩
        exact ⟨Units.map e₁.symm.toMonoidHom w, by simp [← map_pow]⟩
      rw [← jacobiKernel_prime hp₀_prime] at hc'
      rcases mem_jacobiKernel_iff.mp hc' with ⟨u, hu, hj⟩
      exact ⟨u, hu, hj⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_sdiff, Set.mem_ofPred_eq] at hc ⊢
      have hu_unit : IsUnit (e₁.symm c) := hc.1.map e₁.symm.toRingHom
      refine ⟨hu_unit.unit, hu_unit.unit_spec, ?_⟩
      rcases jacobiSym_unit_eq_one_or_neg_one hp₀_prime hu_unit.unit with h1 | hm1
      · exfalso; apply hc.2
        have hm : (hu_unit.unit : ZMod p₀) ∈ ZMod.unitPowSet p₀ 2 := by
          rw [← jacobiKernel_prime hp₀_prime]
          exact (coe_mem_jacobiKernel_iff _).mpr h1
        rcases hm with ⟨w, hw⟩
        refine ⟨Units.map e₁.toMonoidHom w, ?_⟩
        have heq := congrArg e₁ (hw.trans hu_unit.unit_spec)
        simpa [← map_pow] using heq
      · exact hm1
  obtain ⟨w₀, hw₀_eq, hw₀_sym⟩ := hpick_unit (f_bool 0) hc₀
  obtain ⟨w₁, hw₁_eq, hw₁_sym⟩ := hpick_unit (f_bool 1) hc₁
  obtain ⟨w₂, hw₂_eq, hw₂_sym⟩ := hpick_unit (f_bool 2) hc₂
  let w_fin : Fin 3 → (ZMod p₀)ˣ := ![w₀, w₁, w₂]
  have hw_sym : ∀ r : Fin 3, J((w_fin r : ZMod p₀).val | p₀) * P_other (idx r) = 1 := fun r ↦ by
    have hj : J((w_fin r : ZMod p₀).val | p₀) = if f_bool r then 1 else -1 := by
      fin_cases r
      · exact hw₀_sym
      · exact hw₁_sym
      · exact hw₂_sym
    rcases hP_pm (idx r) with hP1 | hPm1
    · have hfr : f_bool r = true := decide_eq_true hP1
      simp only [hj, hfr, ↓reduceIte, hP1, mul_one]
    · have hfr : f_bool r = false := decide_eq_false (by rw [hPm1]; decide)
      simp only [hj, hfr, Bool.false_eq_true, ↓reduceIte, hPm1]; norm_num
  let bp₀ : Fin S.length → (ZMod p₀)ˣ := fun j ↦
    if hj : ∃ r : Fin 3, idx r = j then w_fin hj.choose else b_rest j
  have hbp₀_idx : ∀ r : Fin 3, bp₀ (idx r) = w_fin r := fun r ↦ by
    have hex : ∃ r', idx r' = idx r := ⟨r, rfl⟩
    have hch : hex.choose = r := hidx_inj hex.choose_spec
    simp [bp₀, hex, hch]
  have hbp₀_rest : ∀ j ∉ J, bp₀ j = b_rest j := fun j hj ↦ by
    have hnot : ¬ ∃ r : Fin 3, idx r = j := by
      rintro ⟨r, rfl⟩
      exact hj (eJ r).2
    simp [bp₀, hnot]
  let b : Fin S.length → ∀ p : n.primeFactors, (ZMod p.1)ˣ := fun j p ↦
    if hp : p = p₀_sub then hp ▸ bp₀ j else a₀ p j
  have hu_ex : ∀ j : Fin S.length, ∃ u : (ZMod n)ˣ, ∀ p : n.primeFactors,
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u : ZMod n) =
        (b j p : ZMod p.1) := fun j ↦ liftUnits_squarefree hn0 hsq (b j)
  choose u hu using hu_ex
  refine ⟨fun j ↦ (u j : ZMod n), fun j ↦ ?_, ?_⟩
  · rw [coe_mem_jacobiKernel_iff_prod_primeFactors hn hsq]
    have hprod : ∏ p : n.primeFactors,
        J(((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) (u j : ZMod n)).val : ℤ) |
          p.1) = J((bp₀ j : ZMod p₀).val | p₀) * P_other j := by
      have h1 := (Finset.mul_prod_erase Finset.univ
        (fun p : n.primeFactors ↦ J(((ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1)
          (u j : ZMod n)).val : ℤ) | p.1)) (Finset.mem_univ p₀_sub)).symm
      rw [h1]
      congr 1
      · rw [hu j p₀_sub]; simp [b, p₀_sub]
      · refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [hu j p]; simp [b, (Finset.mem_erase.mp hp).1]
    rw [hprod]
    by_cases hj : ∃ r : Fin 3, idx r = j
    · rcases hj with ⟨r, rfl⟩
      rw [hbp₀_idx r]
      exact hw_sym r
    · have hjJ : j ∉ J := fun hm ↦ by
        let r := eJ.symm ⟨j, hm⟩
        exact hj ⟨r, by simp [idx, r]⟩
      rw [hbp₀_rest j hjJ]
      rcases hP_pm j with h1 | hm1
      · have hbr : b_rest j = 1 := by simp [b_rest, h1]
        rw [hbr, Units.val_one, ZMod.val_one'' hp₀_prime.ne_one, Nat.cast_one,
          jacobiSym.one_left, h1, mul_one]
      · have hne1 : P_other j ≠ 1 := by rw [hm1]; decide
        have hbr : b_rest j = g₀ := by simp [b_rest, hne1]
        rw [hbr, hg₀, hm1]; norm_num
  · apply (squarefreeEquivPi hn0 hsq).injective
    rw [map_zero]
    ext p
    rw [Pi.zero_apply, map_sum, Finset.sum_apply]
    by_cases hp : p = p₀_sub
    · subst hp
      have hj_img : Finset.univ.image idx = J := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, idx]
        exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eJ r).2, fun hj ↦ ⟨eJ.symm ⟨j, hj⟩, by simp⟩⟩
      rw [← Finset.sum_sdiff (Finset.subset_univ J)]
      have hJ_sum : ∑ j ∈ J,
          squarefreeEquivPi hn0 hsq ((u j : ZMod n) • S[j]) p₀_sub =
            e₁.symm (c₀ * (x_u 0 : ZMod (p₀ ^ 1)) + c₁ * (x_u 1 : ZMod (p₀ ^ 1)) +
              c₂ * (x_u 2 : ZMod (p₀ ^ 1))) := by
        refine (Finset.sum_congr hj_img.symm fun _ _ ↦ rfl).trans ?_
        rw [Finset.sum_image (f := fun j ↦
          squarefreeEquivPi hn0 hsq ((u j : ZMod n) • S[j]) p₀_sub)
            (fun r₁ _ r₂ _ h ↦ hidx_inj h)]
        rw [Fin.sum_univ_three, map_add, map_add, map_mul, map_mul, map_mul]
        have hterm : ∀ r : Fin 3,
            squarefreeEquivPi hn0 hsq ((u (idx r) : ZMod n) • S[idx r]) p₀_sub =
              (w_fin r : ZMod p₀) * ZMod.castHom hp₀_dvd (ZMod p₀) S[idx r] := fun r ↦ by
          rw [squarefreeEquivPi_eval, smul_eq_mul, map_mul, hu (idx r) p₀_sub]
          simp only [b, ↓reduceDIte, hbp₀_idx r]
          rfl
        rw [hterm 0, hterm 1, hterm 2]
        have hx_eq : ∀ r : Fin 3, e₁.symm (x_u r : ZMod (p₀ ^ 1)) =
            ZMod.castHom hp₀_dvd (ZMod p₀) S[idx r] := fun r ↦ by
          simp [x_u, IsUnit.unit_spec]
        rw [← hw₀_eq, ← hw₁_eq, ← hw₂_eq, hx_eq 0, hx_eq 1, hx_eq 2]
        rfl
      have hrest_sum : ∑ j ∈ Finset.univ \ J,
          squarefreeEquivPi hn0 hsq ((u j : ZMod n) • S[j]) p₀_sub = restSum := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [squarefreeEquivPi_eval, smul_eq_mul, map_mul, hu j p₀_sub]
        simp only [b, ↓reduceDIte, hbp₀_rest j (Finset.mem_sdiff.mp hj).2]
        rfl
      have hJ_val : e₁.symm (c₀ * (x_u 0 : ZMod (p₀ ^ 1)) + c₁ * (x_u 1 : ZMod (p₀ ^ 1)) +
          c₂ * (x_u 2 : ZMod (p₀ ^ 1))) = -restSum := by
        have hsum_eq : c₀ * (x_u 0 : ZMod (p₀ ^ 1)) + c₁ * (x_u 1 : ZMod (p₀ ^ 1)) +
            c₂ * (x_u 2 : ZMod (p₀ ^ 1)) = e₁ (-restSum) := by
          calc
            c₀ * (x_u 0 : ZMod (p₀ ^ 1)) + c₁ * (x_u 1 : ZMod (p₀ ^ 1)) +
                c₂ * (x_u 2 : ZMod (p₀ ^ 1)) = s01 + c₂ * (x_u 2 : ZMod (p₀ ^ 1)) := by
                  rw [← hsum01]
            _ = e₁ (-restSum) := hsum2
        rw [hsum_eq, e₁.symm_apply_apply]
      rw [hJ_sum, hrest_sum, hJ_val, add_neg_cancel]
    · calc
        ∑ j : Fin S.length, squarefreeEquivPi hn0 hsq ((u j : ZMod n) • S[j]) p
            = ∑ j : Fin S.length,
                (a₀ p j : ZMod p.1) *
                  ZMod.castHom (Nat.dvd_of_mem_primeFactors p.2) (ZMod p.1) S[j] := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [squarefreeEquivPi_eval, smul_eq_mul, map_mul, hu j p]
              simp only [b, hp, ↓reduceDIte]
        _ = 0 := ha₀ p

/-- Lemma `\label{gs'}` (`main.tex:273-275`): for squarefree `n` with every prime divisor `≥ 7`,
if every prime divisor of `n` has at least two terms of `S` coprime to it and some prime divisor
`p₀` has at least three terms of `S` coprime to `p₀`, then `S` is `S(n)`-weighted zero-sum. -/
theorem gs' {n p₀ : ℕ} (hsq : Squarefree n) (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p)
    (hp₀ : p₀ ∈ n.primeFactors) {S : List (ZMod n)}
    (h2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p})
    (h3 : 3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p₀}) :
    S.IsWeightedZeroSum (jacobiKernel n) :=
  isWeightedZeroSum_jacobiKernel_of_three_coprime
    (odd_of_forall_primeFactors_seven_le hsq.ne_zero hp7) hsq hp₀ (hp7 p₀ hp₀) h2 h3

/-- Theorem `\label{dsn}` (Part 1): if `n` is odd with `Ω(n) = 1`, then `D_{S(n)}(n) = 3`. -/
theorem dsn_omega_one {n : ℕ} (hn : Odd n) (hΩ : Ω n = 1) :
    Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) = 3 := by
  have hp : n.Prime := ArithmeticFunction.cardFactors_eq_one_iff_prime.mp hΩ
  have hp2 : n ≠ 2 := fun h ↦ by subst h; exact absurd hn (by decide)
  rw [jacobiKernel_prime hp, dq hp hp2]

private lemma cardFactors_squarefree_sub_one {n p : ℕ} (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) (hΩ : 2 ≤ Ω n) : 1 ≤ Ω (n / p) ∧ Ω (n / p) + 1 = Ω n := by
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hdiv0 : n / p ≠ 0 := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd)
    hp_prime.pos |>.ne'
  have hmul : (n / p) * p = n := Nat.div_mul_cancel hpd
  have hadd : Ω (n / p) + 1 = Ω n := by
    calc
      Ω (n / p) + 1 = Ω (n / p) + Ω p := by rw [ArithmeticFunction.cardFactors_apply_prime hp_prime]
      _ = Ω ((n / p) * p) := (ArithmeticFunction.cardFactors_mul hdiv0 hp_prime.ne_zero).symm
      _ = Ω n := by rw [hmul]
  exact ⟨by omega, hadd⟩

private lemma exists_sublist_of_sublist_map {α β : Type*} (f : α → β) :
    ∀ {S : List α} {T' : List β}, List.Sublist T' (S.map f) → ∃ T, List.Sublist T S ∧ T.map f = T'
  | [], _, h => by obtain rfl := List.sublist_nil.mp h; exact ⟨[], List.Sublist.refl [], rfl⟩
  | _ :: _, [], _ => ⟨[], List.nil_sublist _, rfl⟩
  | a :: S, _ :: _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons _ h_drop =>
      rcases exists_sublist_of_sublist_map f h_drop with ⟨T, hTS, hmap⟩
      exact ⟨T, List.Sublist.cons a hTS, hmap⟩
    | cons_cons _ h_keep =>
      rcases exists_sublist_of_sublist_map f h_keep with ⟨T, hTS, hmap⟩
      exact ⟨a :: T, List.Sublist.cons_cons a hTS, by simp [hmap]⟩

private lemma zero_mem_of_squarefree_two_units_two_coprime {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {S : List (ZMod n)} (hlen : 3 ≤ S.length)
    (h_two : ∀ p ∈ n.primeFactors, Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2)
    (h_units : 2 ≤ Nat.card {i : Fin S.length // IsUnit S[i]}) :
    (0 : ZMod n) ∈ S := by
  classical
  have : NeZero n := ⟨hn⟩
  let U : Finset (Fin S.length) := Finset.univ.filter fun i ↦ IsUnit S[i]
  have hU_ge : 2 ≤ U.card := by
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h_units
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < U.card)
  have hu₁ : IsUnit S[j₁] := (Finset.mem_filter.mp hj₁).2
  have hu₂ : IsUnit S[j₂] := (Finset.mem_filter.mp hj₂).2
  have hother : ∃ j₃ : Fin S.length, j₃ ≠ j₁ ∧ j₃ ≠ j₂ := by
    have hcard : ({j₁, j₂} : Finset (Fin S.length)).card <
        (Finset.univ : Finset (Fin S.length)).card := by
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_of_lt_of_le (by omega) hlen
    obtain ⟨j₃, _, hjnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
    exact ⟨j₃, hjnot.1, hjnot.2⟩
  obtain ⟨j₃, hj₃₁, hj₃₂⟩ := hother
  have hdvd_all : ∀ p ∈ n.primeFactors, p ∣ S[j₃].val := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hcop_iff : ∀ i : Fin S.length, IsUnit S[i] → S[i].val.Coprime p := fun i hi ↦ by
      have hcn : S[i].val.Coprime n := by
        have h1 : IsUnit (S[i].val : ZMod n) := by rwa [ZMod.natCast_zmod_val]
        exact (ZMod.isUnit_iff_coprime S[i].val n).mp h1
      exact hcn.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp)
    let Cp : Finset (Fin S.length) := Finset.univ.filter fun i ↦ S[i].val.Coprime p
    have hCp_card : Cp.card = 2 := by
      have h := h_two p hp
      rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    have hsub : {j₁, j₂} ⊆ Cp := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₁ hu₁⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hcop_iff j₂ hu₂⟩
    have hCp_eq : {j₁, j₂} = Cp :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne, hCp_card])
    by_contra hndvd
    have hj₃_mem : j₃ ∈ Cp :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Nat.coprime_comm.mpr (hp_prime.coprime_iff_not_dvd.mpr hndvd))⟩
    rw [← hCp_eq] at hj₃_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj₃_mem
    rcases hj₃_mem with h | h <;> [exact hj₃₁ h; exact hj₃₂ h]
  have hn_dvd : n ∣ S[j₃].val := by
    have hprod : ∏ p ∈ n.primeFactors, p = n := by
      calc
        ∏ p ∈ n.primeFactors, p = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
          Finset.prod_congr rfl fun p hp ↦ by
            rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
              (Nat.dvd_of_mem_primeFactors hp), pow_one]
        _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
    have hpdvd : (∏ p ∈ n.primeFactors, p) ∣ S[j₃].val :=
      Finset.prod_primes_dvd _ (fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).prime) hdvd_all
    exact Nat.dvd_trans (dvd_of_eq hprod.symm) hpdvd
  have hzero : S[j₃] = 0 := by
    rw [← ZMod.natCast_zmod_val S[j₃], ZMod.natCast_eq_zero_iff]
    exact hn_dvd
  exact hzero ▸ List.getElem_mem _

/-- Theorem `\label{dsn}` (Part 2): for squarefree `n` with every prime divisor `≥ 7` and
`Ω(n) ≥ 2`, `D_{S(n)}(n) = Ω(n) + 1`. -/
theorem dsn_squarefree {n : ℕ} (hsq : Squarefree n) (hp7 : ∀ p ∈ n.primeFactors, 7 ≤ p)
    (hΩ : 2 ≤ Ω n) :
    Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) = Ω n + 1 := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have hn : Odd n := odd_of_forall_primeFactors_seven_le hn0 hp7
  have : NeZero n := ⟨hn0⟩
  apply le_antisymm
  · rw [Module.weightedDavenport_le_iff (jacobiKernel_nonempty n)]
    refine ⟨Nat.succ_pos _, fun S hS ↦ ?_⟩
    by_cases h0 : (0 : ZMod n) ∈ S
    · exact List.hasWeightedZeroSumSubseq_of_zero_mem (jacobiKernel_nonempty n) h0
    · have hne : S ≠ [] := List.ne_nil_of_length_eq_add_one hS
      by_cases hall2 : ∀ p ∈ n.primeFactors, 2 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
      · by_cases hex3 : ∃ p ∈ n.primeFactors,
            3 ≤ Nat.card {i : Fin S.length // S[i].val.Coprime p}
        · obtain ⟨p₀, hp₀, h3⟩ := hex3
          exact ⟨S, hne, List.Sublist.refl S,
            isWeightedZeroSum_jacobiKernel_of_three_coprime hn hsq hp₀ (hp7 p₀ hp₀) hall2 h3⟩
        · push Not at hex3
          by_cases hu1 : Nat.card {i : Fin S.length // IsUnit S[i]} ≤ 1
          · exact ⟨S, hne, List.Sublist.refl S, gs hn hsq hall2 hu1⟩
          · push Not at hu1
            have h_two : ∀ p ∈ n.primeFactors,
                Nat.card {i : Fin S.length // S[i].val.Coprime p} = 2 := fun p hp ↦
              le_antisymm (Nat.lt_succ_iff.mp (hex3 p hp)) (hall2 p hp)
            exact absurd (zero_mem_of_squarefree_two_units_two_coprime hn0 hsq (by omega) h_two hu1)
              h0
      · push Not at hall2
        obtain ⟨p, hp, hlt2⟩ := hall2
        have hp_prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        let T := S.filter fun x ↦ decide (p ∣ x.val)
        have hT_sub : List.Sublist T S := List.filter_sublist
        have hT_div : ∀ x ∈ T, p ∣ x.val := fun x hx ↦
          decide_eq_true_eq.mp (List.mem_filter.mp hx).2
        have hcop_count : S.countP (fun x ↦ decide (x.val.Coprime p)) ≤ 1 := by
          rw [← List.natCard_subtype_eq_countP (fun x : ZMod n ↦ x.val.Coprime p) S]; omega
        have hT_len : Ω (n / p) + 1 ≤ T.length := by
          have hlen_sum : T.length + S.countP (fun x ↦ decide (x.val.Coprime p)) = S.length := by
            have hcp : S.length = S.countP (fun x : ZMod n ↦ decide (p ∣ x.val)) +
                S.countP (fun x : ZMod n ↦ decide (¬ decide (p ∣ x.val) = true)) :=
              List.length_eq_countP_add_countP (fun x : ZMod n ↦ decide (p ∣ x.val))
            have heq_filter : T.length = S.countP (fun x : ZMod n ↦ decide (p ∣ x.val)) :=
              List.countP_eq_length_filter.symm
            have h2 : S.countP (fun x : ZMod n ↦ decide (x.val.Coprime p)) =
                S.countP (fun x : ZMod n ↦ decide (¬ decide (p ∣ x.val) = true)) := by
              congr 1; ext x
              by_cases hdiv : p ∣ x.val <;>
                simp [hdiv, Nat.coprime_comm, hp_prime.coprime_iff_not_dvd]
            omega
          have hΩ_sub := cardFactors_squarefree_sub_one hsq hp hΩ
          omega
        let n' := n / p
        have hdiv_pos : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn.pos hpd) hp_prime.pos
        have : NeZero n' := ⟨hdiv_pos.ne'⟩
        let f := ZMod.castHom (Nat.div_dvd_of_dvd hpd) (ZMod n')
        let T' := T.map f
        have hT'_len : Module.weightedDavenport (ZMod n') (ZMod n') (ZMod.unitPowSet n' 1) ≤
            T'.length := by
          rw [dun n']; simp only [T', List.length_map]; exact hT_len
        obtain ⟨U', hU'ne, hU'sub, hU'wzs⟩ :=
          Module.hasWeightedZeroSumSubseq_of_weightedDavenport_le (ZMod.unitPowSet_nonempty n' 1)
            hT'_len
        obtain ⟨U, hUT, hUmap⟩ := exists_sublist_of_sublist_map f hU'sub
        have hUne : U ≠ [] := fun h ↦ hU'ne (by rw [← hUmap, h, List.map_nil])
        have hU_div : ∀ x ∈ U, p ∣ x.val := fun x hx ↦ hT_div x (hUT.subset hx)
        have hcop_p : p.Coprime n' := hp_prime.coprime_iff_not_dvd.mpr fun hdiv ↦
          hp_prime.not_isUnit (hsq p (by
            calc
              p * p ∣ p * n' := mul_dvd_mul_left p hdiv
              _ = n := Nat.mul_div_cancel' hpd))
        have hu2s := u2s hn hpd hp_prime.not_isSquare hcop_p
        have hUwzs : U.IsWeightedZeroSum (jacobiKernel n) :=
          lifts' hn0 hpd hcop_p hU_div hu2s (hUmap.symm ▸ hU'wzs)
        exact ⟨U, hUne, hUT.trans hT_sub, hUwzs⟩
  · calc
      Ω n + 1 = Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) := (dun n).symm
      _ ≤ Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) :=
          Module.weightedDavenport_antitone (ZMod n) (ZMod n) (jacobiKernel_nonempty n)
            (jacobiKernel_subset_unitPowSet_one n)

/-- Theorem `\label{dsn}` (`main.tex:287-289`): for odd squarefree `n`, `D_{S(n)}(n) = 3` when
`n` is prime, and `D_{S(n)}(n) = Ω(n) + 1` when `n` is not prime and every prime divisor of `n`
is `≥ 7`. -/
theorem dsn {n : ℕ} (hn : Odd n) (hsq : Squarefree n) :
    (n.Prime → Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) = 3) ∧
    (¬ n.Prime → (∀ p ∈ n.primeFactors, 7 ≤ p) →
      Module.weightedDavenport (ZMod n) (ZMod n) (jacobiKernel n) = Ω n + 1) := by
  refine ⟨fun hp ↦ dsn_omega_one hn (ArithmeticFunction.cardFactors_apply_prime hp), ?_⟩
  intro hnp hp7
  rcases eq_or_ne n 1 with rfl | hn1
  · have : NeZero (1 : ℕ) := ⟨one_ne_zero⟩
    rw [jacobiKernel_of_isSquare hn ⟨1, rfl⟩, dun 1]
  · have hΩ_ne0 : Ω n ≠ 0 := fun h ↦ by
      rcases ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one.mp h with rfl | rfl
      · exact hn.pos.ne' rfl
      · exact hn1 rfl
    have hΩ_ne1 : Ω n ≠ 1 := fun h ↦
      hnp (ArithmeticFunction.cardFactors_eq_one_iff_prime.mp h)
    exact dsn_squarefree hsq hp7 (by omega)

end Papers.arxiv_2111_14477

end
