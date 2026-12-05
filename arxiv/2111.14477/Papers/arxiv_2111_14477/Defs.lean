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

public import PaperLib.Combinatorics.Additive.UnitDavenport
public import PaperLib.Combinatorics.Additive.QuadraticDavenport
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.Ring

/-!
# Section 1 Preliminaries and Jacobi Weight Sets for `arXiv:2111.14477v3`

This module re-exports the Section 1 preliminaries on canonical `PaperLib` weighted zero-sum
carriers (`D_A(n)` and `C_A(n)`) and defines the paper's Jacobi-symbol homomorphisms and weight
sets `S(n)` and `L(n; p')` over `ZMod n`, along with their membership, subgroup, prime (`Q_p`),
and square APIs.

## Main declarations

- **Section 1 preliminaries**: `obs2`, `dun`, `dq`, `clb`, `dadd`.
- **Jacobi weight sets**: `jacobiSym_castHom_eq`, `jacobiSym_eq_prod_primeFactors`,
  `jacobiUnitHom`, `jacobiKernel` (`S(n)`), `jacobiAltUnitHom`, `jacobiAltKernel` (`L(n; p')`),
  `jacobiKernel_prime`, `jacobiKernel_of_isSquare`, `jacobiAltKernel_prime`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.14477v3`):
- Section 1 (`main.tex:61-147`): `obs2`, `dun`, `dq`, `clb`, `dadd`.
- Definition `\label{jacobi}` (`main.tex:163-175`): `jacobiUnitHom`, `jacobiKernel`,
  `jacobiSym_eq_prod_primeFactors`.
- Section 4 Definition (`main.tex:358-361`): `jacobiAltUnitHom`, `jacobiAltKernel`.

## Formalization notes

None in this module (the Section 5 `\label{gl}` omitted `7 ≤ p` condition in the second
disjunct is handled in `DavenportAlt`).
-/

public section

namespace Papers.arxiv_2111_14477

open scoped BigOperators ArithmeticFunction.Omega NumberTheorySymbols

/-! ### 1. Section 1 Preliminaries on Canonical Weighted Zero-Sum Carriers -/

/-- Prime-power CRT characterization of `U(n)`-weighted zero-sums. -/
theorem obs2 {n : ℕ} (hn : n ≠ 0) {S : List (ZMod n)}
    (h : ∀ p ∈ n.primeFactors,
      (S.map (ZMod.castHom (Nat.ordProj_dvd n p) (ZMod (p ^ n.factorization p)))).IsWeightedZeroSum
        (ZMod.unitPowSet (p ^ n.factorization p) 1)) :
    S.IsWeightedZeroSum (ZMod.unitPowSet n 1) :=
  (ZMod.isWeightedZeroSum_unitPowSet_one_iff_forall_primeFactors hn).mpr h

/-- Luca's evaluation `D_{U(n)}(n) = Ω(n) + 1` for every `n ≠ 0`. -/
theorem dun (n : ℕ) [NeZero n] :
    Module.weightedDavenport (ZMod n) (ZMod n) (ZMod.unitPowSet n 1) = Ω n + 1 :=
  ZMod.weightedDavenport_unitPowSet_one n

/-- Adhikari–Rath theorem `D_{Q_p}(p) = 3` for every odd prime `p`. -/
theorem dq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Module.weightedDavenport (ZMod p) (ZMod p) (ZMod.unitPowSet p 2) = 3 :=
  ZMod.weightedDavenport_unitPowSet_two_prime hp hp2

/-- Multiplicative supermultiplicativity for `C_A(n)`. -/
theorem clb {m q : ℕ} [NeZero m] [NeZero q]
    {A : Set (ZMod (m * q))} (hA : A.Nonempty)
    {B : Set (ZMod m)} {C : Set (ZMod q)}
    (hf₁ : ZMod.castHom (dvd_mul_right m q) (ZMod m) '' A ⊆ B)
    (hf₂ : ZMod.castHom (dvd_mul_left q m) (ZMod q) '' A ⊆ C) :
    Module.weightedConsecZeroSum (ZMod m) (ZMod m) B *
        Module.weightedConsecZeroSum (ZMod q) (ZMod q) C ≤
      Module.weightedConsecZeroSum (ZMod (m * q)) (ZMod (m * q)) A :=
  ZMod.weightedConsecZeroSum_mul_ge hA (hA.image _ |>.mono hf₁) (hA.image _ |>.mono hf₂) hf₁ hf₂

/-- Multiplicative superadditivity for `D_A(n)`. -/
theorem dadd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    {A : Set (ZMod (m₁ * m₂))} (hA : A.Nonempty)
    {A₁ : Set (ZMod m₁)} {A₂ : Set (ZMod m₂)}
    (hf₁ : ZMod.castHom (dvd_mul_right m₁ m₂) (ZMod m₁) '' A ⊆ A₁)
    (hf₂ : ZMod.castHom (dvd_mul_left m₂ m₁) (ZMod m₂) '' A ⊆ A₂) :
    Module.weightedDavenport (ZMod m₁) (ZMod m₁) A₁ +
        Module.weightedDavenport (ZMod m₂) (ZMod m₂) A₂ - 1 ≤
      Module.weightedDavenport (ZMod (m₁ * m₂)) (ZMod (m₁ * m₂)) A :=
  ZMod.weightedDavenport_mul_ge hA hf₁ hf₂

/-! ### 2. Jacobi Symbol Agreement and the Weight Set `S(n)` -/

theorem jacobiSym_mul_of_eq {n m₁ m₂ : ℕ} (hmul : m₁ * m₂ = n) (hm₁ : m₁ ≠ 0)
    (hm₂ : m₂ ≠ 0) (a : ℤ) : J(a | n) = J(a | m₁) * J(a | m₂) := by
  subst hmul
  exact jacobiSym.mul_right' a hm₁ hm₂

/-- Natural projection preserves `J(a.val | m)` when `m ∣ n` and `n ≠ 0`. -/
theorem jacobiSym_castHom_eq {n m : ℕ} [NeZero n] (hm : m ∣ n) (a : ZMod n) :
    J(((ZMod.castHom hm (ZMod m) a).val : ℤ) | m) = J((a.val : ℤ) | m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd (zero_dvd_iff.mp hm) (NeZero.ne n)
  · have : NeZero m := ⟨hm0⟩
    have hcast : (ZMod.castHom hm (ZMod m) a).val = a.val % m := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      rw [ZMod.castHom_apply, ZMod.cast_natCast hm, ZMod.val_natCast]
    rw [hcast]
    symm
    convert jacobiSym.mod_left (a.val : ℤ) m using 2
    exact Int.natCast_emod a.val m

/-- For `n ≠ 0`, `J(a | n)` equals the prime-power product `∏ p ∈ n.primeFactors, J(a | p)^v_p(n)`,
matching `\label{jacobi}`. -/
theorem jacobiSym_eq_prod_primeFactors {n : ℕ} (hn : n ≠ 0) (a : ℤ) :
    J(a | n) = ∏ p ∈ n.primeFactors, J(a | p) ^ n.factorization p := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  have hgen : ∀ s : Finset ℕ, (∀ p ∈ s, p ^ n.factorization p ≠ 0) →
      J(a | ∏ p ∈ s, p ^ n.factorization p) = ∏ p ∈ s, J(a | p) ^ n.factorization p := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert p s' hp ih =>
      have hprod_ne : ∏ q ∈ s', q ^ n.factorization q ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
      have hp_ne : p ^ n.factorization p ≠ 0 := hs p (Finset.mem_insert_self p s')
      rw [Finset.prod_insert hp, Finset.prod_insert hp, jacobiSym.mul_right' a hp_ne hprod_ne,
        jacobiSym.pow_right, ih (fun q hq ↦ hs q (Finset.mem_insert_of_mem hq))]
  exact hgen n.primeFactors fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem jacobiSym_unit_sq_one {n : ℕ} (hn : n ≠ 0) (u : (ZMod n)ˣ) :
    J((u : ZMod n).val | n) ^ 2 = 1 := by
  have : NeZero n := ⟨hn⟩
  have hcop : ((u : ZMod n).val : ℤ).gcd n = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact ZMod.val_coe_unit_coprime u
  exact jacobiSym.sq_one hcop

/-- The Jacobi-symbol homomorphism `U(n) →* ℤˣ` sending `u` to `J(u.val | n)`. -/
@[expose] def jacobiUnitHom (n : ℕ) (hn : Odd n) : (ZMod n)ˣ →* ℤˣ where
  toFun u :=
    { val := J((u : ZMod n).val | n)
      inv := J((u : ZMod n).val | n)
      val_inv := by rw [← sq]; exact jacobiSym_unit_sq_one hn.pos.ne' u
      inv_val := by rw [← sq]; exact jacobiSym_unit_sq_one hn.pos.ne' u }
  map_one' := by
    have : NeZero n := ⟨hn.pos.ne'⟩
    ext
    rcases eq_or_ne n 1 with rfl | hn1
    · simp [Subsingleton.elim (1 : ZMod 1) 0]
    · have h1 : (1 : ZMod n).val = 1 := ZMod.val_one'' hn1
      simp [h1]
  map_mul' u v := by
    have : NeZero n := ⟨hn.pos.ne'⟩
    ext
    change J(((u * v : (ZMod n)ˣ) : ZMod n).val | n) =
      J((u : ZMod n).val | n) * J((v : ZMod n).val | n)
    have hval : ((u * v : (ZMod n)ˣ) : ZMod n).val =
        ((u : ZMod n).val * (v : ZMod n).val) % n := by
      rw [Units.val_mul, ZMod.val_mul]
    rw [hval, Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left, jacobiSym.mul_left]

@[simp]
theorem jacobiUnitHom_apply (n : ℕ) (hn : Odd n) (u : (ZMod n)ˣ) :
    ((jacobiUnitHom n hn u : ℤˣ) : ℤ) = J((u : ZMod n).val | n) := rfl

/-- The weight set `S(n) ⊆ ZMod n`: the kernel of the Jacobi symbol on `U(n)`. -/
@[expose] def jacobiKernel (n : ℕ) : Set (ZMod n) :=
  {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧ J((u : ZMod n).val | n) = 1}

theorem jacobiKernel_def (n : ℕ) :
    jacobiKernel n =
      {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧ J((u : ZMod n).val | n) = 1} := rfl

theorem mem_jacobiKernel_iff {n : ℕ} {a : ZMod n} :
    a ∈ jacobiKernel n ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧ J((u : ZMod n).val | n) = 1 :=
  Iff.rfl

@[simp]
theorem coe_mem_jacobiKernel_iff {n : ℕ} (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiKernel n ↔ J((u : ZMod n).val | n) = 1 := by
  simp only [mem_jacobiKernel_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ (Units.ext hv) ▸ h, fun h ↦ ⟨u, rfl, h⟩⟩

theorem coe_mem_jacobiKernel_iff_ker {n : ℕ} (hn : Odd n) (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiKernel n ↔ u ∈ (jacobiUnitHom n hn).ker := by
  rw [coe_mem_jacobiKernel_iff, MonoidHom.mem_ker, Units.ext_iff, jacobiUnitHom_apply]
  rfl

theorem one_mem_jacobiKernel (n : ℕ) : (1 : ZMod n) ∈ jacobiKernel n := by
  refine ⟨1, rfl, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · simp
    · have : NeZero n := ⟨hn0⟩
      rw [Units.val_one, ZMod.val_one'' hn1, Nat.cast_one, jacobiSym.one_left]

theorem jacobiKernel_nonempty (n : ℕ) : (jacobiKernel n).Nonempty :=
  ⟨1, one_mem_jacobiKernel n⟩

theorem zero_notMem_jacobiKernel {n : ℕ} [Nontrivial (ZMod n)] :
    (0 : ZMod n) ∉ jacobiKernel n := by
  rintro ⟨u, hu, _⟩
  exact absurd hu u.ne_zero

theorem mul_mem_jacobiKernel {n : ℕ} (hn : Odd n) {a b : ZMod n}
    (ha : a ∈ jacobiKernel n) (hb : b ∈ jacobiKernel n) : a * b ∈ jacobiKernel n := by
  rcases mem_jacobiKernel_iff.mp ha with ⟨ua, rfl, ha1⟩
  rcases mem_jacobiKernel_iff.mp hb with ⟨ub, rfl, hb1⟩
  rw [← Units.val_mul, coe_mem_jacobiKernel_iff_ker hn]
  have hua : ua ∈ (jacobiUnitHom n hn).ker :=
    (coe_mem_jacobiKernel_iff_ker hn ua).mp ((coe_mem_jacobiKernel_iff ua).mpr ha1)
  have hub : ub ∈ (jacobiUnitHom n hn).ker :=
    (coe_mem_jacobiKernel_iff_ker hn ub).mp ((coe_mem_jacobiKernel_iff ub).mpr hb1)
  exact Subgroup.mul_mem _ hua hub

theorem inv_mem_jacobiKernel {n : ℕ} (hn : Odd n) {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) ∈ jacobiKernel n) : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ∈ jacobiKernel n := by
  rw [coe_mem_jacobiKernel_iff_ker hn]
  have hu' : u ∈ (jacobiUnitHom n hn).ker := (coe_mem_jacobiKernel_iff_ker hn u).mp hu
  exact Subgroup.inv_mem _ hu'

theorem isUnit_inv_mem_jacobiKernel {n : ℕ} (hn : Odd n) {a : ZMod n}
    (ha : a ∈ jacobiKernel n) : IsUnit a ∧ ∃ b ∈ jacobiKernel n, b * a = 1 := by
  rcases mem_jacobiKernel_iff.mp ha with ⟨u, rfl, ha1⟩
  exact ⟨u.isUnit, _, inv_mem_jacobiKernel hn ((coe_mem_jacobiKernel_iff u).mpr ha1),
    by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩

theorem jacobiKernel_subset_unitPowSet_one (n : ℕ) : jacobiKernel n ⊆ ZMod.unitPowSet n 1 := by
  rintro a ha
  rcases mem_jacobiKernel_iff.mp ha with ⟨u, rfl, _⟩
  exact ZMod.unitPowSet_one_exponent n ▸ u.isUnit

/-- When `p` is prime, `S(p) = Q_p` (`U(p)^2`). -/
theorem jacobiKernel_prime {p : ℕ} (hp : p.Prime) :
    jacobiKernel p = ZMod.unitPowSet p 2 := by
  have : Fact p.Prime := ⟨hp⟩
  ext a
  constructor
  · intro ha
    rcases mem_jacobiKernel_iff.mp ha with ⟨u, rfl, hj⟩
    have hsq : IsSquare (((u : ZMod p).val : ℤ) : ZMod p) := ZMod.isSquare_of_jacobiSym_eq_one hj
    have hcast : (((u : ZMod p).val : ℤ) : ZMod p) = (u : ZMod p) := by simp
    rw [hcast] at hsq
    rcases hsq with ⟨r, hr⟩
    have hr_unit : IsUnit r := isUnit_iff_exists_inv.mpr ⟨r * ((u⁻¹ : (ZMod p)ˣ) : ZMod p), by
      rw [← mul_assoc, ← hr, Units.mul_inv]⟩
    exact ZMod.mem_unitPowSet_iff.mpr ⟨hr_unit.unit, by rw [sq, hr_unit.unit_spec, hr]⟩
  · intro ha
    rcases ZMod.mem_unitPowSet_iff.mp ha with ⟨v, rfl⟩
    rw [← Units.val_pow_eq_pow_val, coe_mem_jacobiKernel_iff]
    have heq : ((((v ^ 2 : (ZMod p)ˣ) : ZMod p).val : ℤ) : ZMod p) =
        ((((v : ZMod p).val : ℤ) ^ 2 : ℤ) : ZMod p) := by
      simp [Units.val_pow_eq_pow_val]
    have hmod : (((v ^ 2 : (ZMod p)ˣ) : ZMod p).val : ℤ) % p =
        ((v : ZMod p).val : ℤ) ^ 2 % p :=
      (ZMod.intCast_eq_intCast_iff' _ _ p).mp heq
    rw [jacobiSym.mod_left' hmod]
    have hcop : ((v : ZMod p).val : ℤ).gcd p = 1 := by
      rw [Int.gcd_natCast_natCast]; exact ZMod.val_coe_unit_coprime v
    exact jacobiSym.sq_one' hcop

/-- When `n` is an odd square, `S(n) = U(n)`. -/
theorem jacobiKernel_of_isSquare {n : ℕ} (hn : Odd n) (hsq : IsSquare n) :
    jacobiKernel n = ZMod.unitPowSet n 1 := by
  apply Set.Subset.antisymm (jacobiKernel_subset_unitPowSet_one n)
  intro a ha
  rcases ZMod.unitPowSet_one_exponent n ▸ ha with ⟨u, rfl⟩
  rw [coe_mem_jacobiKernel_iff]
  rcases hsq with ⟨k, rfl⟩
  have hcop : ((u : ZMod (k * k)).val : ℤ).gcd k = 1 := by
    rw [Int.gcd_natCast_natCast]
    have : NeZero (k * k) := ⟨hn.pos.ne'⟩
    exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right (dvd_mul_right k k)
  conv_lhs => arg 2; rw [← sq]
  rw [jacobiSym.pow_right, jacobiSym.sq_one hcop]

/-! ### 3. The Weight Set `L(n; p')` -/

/-- The auxiliary homomorphism `ϕ : U(n) →* ℤˣ` sending `u` to `J(u.val | n) * J(u.val | p')`. -/
@[expose] def jacobiAltUnitHom (n p' : ℕ) (hn : Odd n) (hp' : p' ∣ n) : (ZMod n)ˣ →* ℤˣ where
  toFun u :=
    jacobiUnitHom n hn u *
      { val := J((u : ZMod n).val | p')
        inv := J((u : ZMod n).val | p')
        val_inv := by
          rw [← sq]
          have : NeZero n := ⟨hn.pos.ne'⟩
          have hcop : ((u : ZMod n).val : ℤ).gcd p' = 1 := by
            rw [Int.gcd_natCast_natCast]
            exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hp'
          exact jacobiSym.sq_one hcop
        inv_val := by
          rw [← sq]
          have : NeZero n := ⟨hn.pos.ne'⟩
          have hcop : ((u : ZMod n).val : ℤ).gcd p' = 1 := by
            rw [Int.gcd_natCast_natCast]
            exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hp'
          exact jacobiSym.sq_one hcop }
  map_one' := by
    have : NeZero n := ⟨hn.pos.ne'⟩
    ext
    change J((((1 : (ZMod n)ˣ) : ZMod n).val : ℤ) | n) *
      J((((1 : (ZMod n)ˣ) : ZMod n).val : ℤ) | p') = 1
    rcases eq_or_ne n 1 with rfl | hn1
    · rcases Nat.dvd_one.mp hp' with rfl; simp [Subsingleton.elim (1 : ZMod 1) 0]
    · rw [Units.val_one, ZMod.val_one'' hn1, Nat.cast_one, jacobiSym.one_left,
        jacobiSym.one_left, mul_one]
  map_mul' u v := by
    have : NeZero n := ⟨hn.pos.ne'⟩
    ext
    change J(((u * v : (ZMod n)ˣ) : ZMod n).val | n) *
        J(((u * v : (ZMod n)ˣ) : ZMod n).val | p') =
      (J((u : ZMod n).val | n) * J((u : ZMod n).val | p')) *
        (J((v : ZMod n).val | n) * J((v : ZMod n).val | p'))
    have hval : ((u * v : (ZMod n)ˣ) : ZMod n).val =
        ((u : ZMod n).val * (v : ZMod n).val) % n := by
      rw [Units.val_mul, ZMod.val_mul]
    have hm_n : J((((u * v : (ZMod n)ˣ) : ZMod n).val : ℤ) | n) =
        J(((u : ZMod n).val : ℤ) | n) * J(((v : ZMod n).val : ℤ) | n) := by
      rw [hval, Int.natCast_emod, Nat.cast_mul, ← jacobiSym.mod_left, jacobiSym.mul_left]
    have hm_p : J((((u * v : (ZMod n)ˣ) : ZMod n).val : ℤ) | p') =
        J(((u : ZMod n).val : ℤ) | p') * J(((v : ZMod n).val : ℤ) | p') := by
      rw [hval, Int.natCast_emod, Nat.cast_mul]
      have hmod : ((u : ZMod n).val : ℤ) * (v : ZMod n).val % n % p' =
          ((u : ZMod n).val : ℤ) * (v : ZMod n).val % p' :=
        Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr hp')
      rw [jacobiSym.mod_left' hmod, jacobiSym.mul_left]
    rw [hm_n, hm_p]; ring

@[simp]
theorem jacobiAltUnitHom_apply (n p' : ℕ) (hn : Odd n) (hp' : p' ∣ n) (u : (ZMod n)ˣ) :
    ((jacobiAltUnitHom n p' hn hp' u : ℤˣ) : ℤ) =
      J((u : ZMod n).val | n) * J((u : ZMod n).val | p') := rfl

/-- The weight set `L(n; p') = {a ∈ U(n) | J(a | n) = J(a | p')}` (Section 4). -/
@[expose] def jacobiAltKernel (n p' : ℕ) : Set (ZMod n) :=
  {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧
    J((u : ZMod n).val | n) = J((u : ZMod n).val | p')}

theorem jacobiAltKernel_def (n p' : ℕ) :
    jacobiAltKernel n p' =
      {a : ZMod n | ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧
        J((u : ZMod n).val | n) = J((u : ZMod n).val | p')} := rfl

theorem mem_jacobiAltKernel_iff {n p' : ℕ} {a : ZMod n} :
    a ∈ jacobiAltKernel n p' ↔
      ∃ u : (ZMod n)ˣ, (u : ZMod n) = a ∧ J((u : ZMod n).val | n) = J((u : ZMod n).val | p') :=
  Iff.rfl

@[simp]
theorem coe_mem_jacobiAltKernel_iff {n p' : ℕ} (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiAltKernel n p' ↔
      J((u : ZMod n).val | n) = J((u : ZMod n).val | p') := by
  simp only [mem_jacobiAltKernel_iff]
  exact ⟨fun ⟨v, hv, h⟩ ↦ (Units.ext hv) ▸ h, fun h ↦ ⟨u, rfl, h⟩⟩

theorem coe_mem_jacobiAltKernel_iff_ker {n p' : ℕ} (hn : Odd n) (hp' : p' ∣ n)
    (u : (ZMod n)ˣ) :
    (u : ZMod n) ∈ jacobiAltKernel n p' ↔ u ∈ (jacobiAltUnitHom n p' hn hp').ker := by
  rw [coe_mem_jacobiAltKernel_iff, MonoidHom.mem_ker, Units.ext_iff, jacobiAltUnitHom_apply]
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hn_sq : J((u : ZMod n).val | n) ^ 2 = 1 := jacobiSym_unit_sq_one hn.pos.ne' u
  have hp_sq : J((u : ZMod n).val | p') ^ 2 = 1 := by
    have hcop : ((u : ZMod n).val : ℤ).gcd p' = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact (ZMod.val_coe_unit_coprime u).coprime_dvd_right hp'
    exact jacobiSym.sq_one hcop
  simp only [Units.val_one]
  constructor
  · intro heq; rw [← heq, ← sq]; exact hn_sq
  · intro hmul
    have := congrArg (· * J((u : ZMod n).val | p')) hmul
    rw [mul_assoc, ← sq, hp_sq, mul_one, one_mul] at this
    exact this

theorem one_mem_jacobiAltKernel {n p' : ℕ} (hp' : p' ∣ n) :
    (1 : ZMod n) ∈ jacobiAltKernel n p' := by
  refine ⟨1, rfl, ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rcases eq_or_ne n 1 with rfl | hn1
    · rcases Nat.dvd_one.mp hp' with rfl; rfl
    · have : NeZero n := ⟨hn0⟩
      rw [Units.val_one, ZMod.val_one'' hn1, Nat.cast_one, jacobiSym.one_left,
        jacobiSym.one_left]

theorem jacobiAltKernel_nonempty {n p' : ℕ} (hp' : p' ∣ n) : (jacobiAltKernel n p').Nonempty :=
  ⟨1, one_mem_jacobiAltKernel hp'⟩

theorem zero_notMem_jacobiAltKernel {n : ℕ} (p' : ℕ) [Nontrivial (ZMod n)] :
    (0 : ZMod n) ∉ jacobiAltKernel n p' := by
  rintro ⟨u, hu, _⟩
  exact absurd hu u.ne_zero

theorem mul_mem_jacobiAltKernel {n p' : ℕ} (hn : Odd n) (hp' : p' ∣ n) {a b : ZMod n}
    (ha : a ∈ jacobiAltKernel n p') (hb : b ∈ jacobiAltKernel n p') :
    a * b ∈ jacobiAltKernel n p' := by
  rcases mem_jacobiAltKernel_iff.mp ha with ⟨ua, rfl, ha1⟩
  rcases mem_jacobiAltKernel_iff.mp hb with ⟨ub, rfl, hb1⟩
  rw [← Units.val_mul, coe_mem_jacobiAltKernel_iff_ker hn hp']
  have hua : ua ∈ (jacobiAltUnitHom n p' hn hp').ker :=
    (coe_mem_jacobiAltKernel_iff_ker hn hp' ua).mp ((coe_mem_jacobiAltKernel_iff ua).mpr ha1)
  have hub : ub ∈ (jacobiAltUnitHom n p' hn hp').ker :=
    (coe_mem_jacobiAltKernel_iff_ker hn hp' ub).mp ((coe_mem_jacobiAltKernel_iff ub).mpr hb1)
  exact Subgroup.mul_mem _ hua hub

theorem inv_mem_jacobiAltKernel {n p' : ℕ} (hn : Odd n) (hp' : p' ∣ n) {u : (ZMod n)ˣ}
    (hu : (u : ZMod n) ∈ jacobiAltKernel n p') :
    ((u⁻¹ : (ZMod n)ˣ) : ZMod n) ∈ jacobiAltKernel n p' := by
  rw [coe_mem_jacobiAltKernel_iff_ker hn hp']
  have hu' : u ∈ (jacobiAltUnitHom n p' hn hp').ker :=
    (coe_mem_jacobiAltKernel_iff_ker hn hp' u).mp hu
  exact Subgroup.inv_mem _ hu'

theorem isUnit_inv_mem_jacobiAltKernel {n p' : ℕ} (hn : Odd n) (hp' : p' ∣ n) {a : ZMod n}
    (ha : a ∈ jacobiAltKernel n p') : IsUnit a ∧ ∃ b ∈ jacobiAltKernel n p', b * a = 1 := by
  rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, ha1⟩
  exact ⟨u.isUnit, _, inv_mem_jacobiAltKernel hn hp' ((coe_mem_jacobiAltKernel_iff u).mpr ha1),
    by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]⟩

theorem jacobiAltKernel_subset_unitPowSet_one (n p' : ℕ) :
    jacobiAltKernel n p' ⊆ ZMod.unitPowSet n 1 := by
  rintro a ha
  rcases mem_jacobiAltKernel_iff.mp ha with ⟨u, rfl, _⟩
  exact ZMod.unitPowSet_one_exponent n ▸ u.isUnit

theorem jacobiAltKernel_prime (p : ℕ) : jacobiAltKernel p p = ZMod.unitPowSet p 1 := by
  apply Set.Subset.antisymm (jacobiAltKernel_subset_unitPowSet_one p p)
  intro a ha
  rcases ZMod.unitPowSet_one_exponent p ▸ ha with ⟨u, rfl⟩
  exact (coe_mem_jacobiAltKernel_iff u).mpr rfl

end Papers.arxiv_2111_14477

end
