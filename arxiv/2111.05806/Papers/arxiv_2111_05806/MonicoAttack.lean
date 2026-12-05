module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Dylan Tailor, Siamak F. Shahandashti, "On the efficiency of a general attack against the MOBS
   cryptosystem", arXiv:2111.05806, https://arxiv.org/abs/2111.05806. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05806.Decomposition
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Monico's Key-Recovery Attack and Generalized Automorphism Attack

This module formalizes the mathematical claims of Section 6.2 (`main.tex:298-302`) of Battarbee,
Kahrobaei, Tailor, and Shahandashti (`arXiv:2111.05806`):

1. **Generalized Monico Automorphism Attack (`main.tex:301`)**: For any semigroup or monoid `S`,
   public element `g ∈ S`, public automorphism `φ ∈ Aut(S)`, and commuting automorphism
   `ψ ∈ Aut(S)` satisfying `ψ(g) * A = φ(A) * g`, we have `ψ(B) * A = φ^y(A) * B` for every
   `B = revProd g φ y`, recovering the shared secret key `K`.
2. **Monico Exponent Attack (`main.tex:299`)**: Specializing to `ψ = h^a` for any `a : ℕ` or
   `a : ℤ` satisfying `h^a(M) * A = h(A) * M` (which always exists by the telescoping equality),
   we have `h^a(B) * A = h^y(A) * B = K`.
3. **MOBS Prime-Cycle CRT Assembly (`main.tex:299`)**: When `σ` is a product of disjoint cycles
   of pairwise coprime lengths `len j` (such as distinct primes), solving the bit-decomposed
   Monico equation locally on each cycle block `j` with residue `aLoc j` yields, via the Chinese
   Remainder Theorem, a global exponent `a < ∏ j, len j` recovering the exact shared secret key
   `K` for every Bob exponent `y`.

## Main results

- `monico_generalized_attack_semigroup`, `monico_generalized_key_recovery_semigroup`: generalized
  automorphism attack in any semigroup (`main.tex:301`).
- `monico_generalized_attack`, `monico_generalized_key_recovery`: generalized automorphism attack
  in any monoid (`main.tex:301`).
- `monico_attack_nat`, `monico_attack_int`, `exists_monico_exponent`: Monico's exponent attack
  for `a : ℕ` and `a : ℤ`, and existence of an admissible exponent (`main.tex:299`).
- `mobs_monico_eq_iff_pull`, `mobs_monico_crt_key_recovery`: bit-slice decomposition and
  prime-cycle CRT key recovery for MOBS (`main.tex:299`).
- `exists_mobs_monico_crt_witness`: concrete non-degenerate `n = 3, k = 5 = 2 + 3` MOBS witness
  jointly inhabiting all hypotheses of `mobs_monico_crt_key_recovery` and
  `mobs_recover_key_of_distinct_slices`.
-/

public section

namespace Papers.arxiv_2111_05806

universe u

/-! ### Generalized Monico automorphism attack (Section 6.2, `main.tex:301`) -/

/-- Generalized Monico automorphism attack in an arbitrary semigroup (`main.tex:301`):
if `ψ ∈ Aut(S)` commutes with `φ` and `ψ(g) * A = φ(A) * g`, then for every positive Bob
exponent `y : ℕ+`, `ψ(B) * A = φ^y(A) * B`. -/
theorem monico_generalized_attack_semigroup {S : Type u} [Semigroup S] {g A : S} {φ ψ : MulAut S}
    (hcomm : Commute ψ φ) (heq : ψ g * A = φ A * g) (y : ℕ+) :
    ψ (revProdPos g φ y) * A = (φ ^ (y : ℕ)) A * revProdPos g φ y := by
  have hcomm_apply : ∀ s : S, ψ (φ s) = φ (ψ s) := fun s ↦ by
    have := congrArg (fun f : MulAut S ↦ f s) hcomm.eq
    simpa only [MulAut.mul_apply] using this
  induction y using PNat.recOn with
  | one =>
    rw [revProdPos_one]
    simpa only [PNat.val_ofNat, pow_one] using heq
  | succ y ih =>
    rw [revProdPos_succ, map_mul, mul_assoc, heq, ← mul_assoc, hcomm_apply, ← map_mul, ih,
      map_mul, mul_assoc, ← revProdPos_succ]
    congr 1
    change φ ((φ ^ (y : ℕ)) A) = (φ ^ ((y : ℕ) + 1)) A
    rw [pow_succ' φ (y : ℕ), MulAut.mul_apply]

/-- Key recovery via the generalized Monico attack in an arbitrary semigroup (`main.tex:301`):
when `A = revProdPos g φ x` and `B = revProdPos g φ y`, `ψ(B) * A` recovers the exact shared
secret key `K = φ^x(B) * A = φ^y(A) * B`. -/
theorem monico_generalized_key_recovery_semigroup {S : Type u} [Semigroup S] {g : S}
    {φ ψ : MulAut S} {x : ℕ+}
    (hcomm : Commute ψ φ)
    (heq : ψ g * revProdPos g φ x = φ (revProdPos g φ x) * g) (y : ℕ+) :
    ψ (revProdPos g φ y) * revProdPos g φ x =
      (φ ^ (x : ℕ)) (revProdPos g φ y) * revProdPos g φ x := by
  rw [monico_generalized_attack_semigroup hcomm heq y, revProdPos_key_agreement]

/-- Generalized Monico automorphism attack in an arbitrary monoid (`main.tex:301`):
if `ψ ∈ Aut(S)` commutes with `φ` and `ψ(g) * A = φ(A) * g`, then for every `y : ℕ`,
`ψ(revProd g φ y) * A = φ^y(A) * revProd g φ y`. -/
theorem monico_generalized_attack {S : Type u} [Monoid S] {g A : S} {φ ψ : MulAut S}
    (hcomm : Commute ψ φ) (heq : ψ g * A = φ A * g) (y : ℕ) :
    ψ (revProd g φ y) * A = (φ ^ y) A * revProd g φ y := by
  have hcomm_apply : ∀ s : S, ψ (φ s) = φ (ψ s) := fun s ↦ by
    have := congrArg (fun f : MulAut S ↦ f s) hcomm.eq
    simpa only [MulAut.mul_apply] using this
  induction y with
  | zero =>
    simp only [revProd_zero, map_one, one_mul, pow_zero, MulAut.one_apply, mul_one]
  | succ y ih =>
    rw [revProd_succ, map_mul, mul_assoc, heq, ← mul_assoc, hcomm_apply, ← map_mul, ih,
      map_mul, mul_assoc, ← revProd_succ]
    congr 1
    rw [pow_succ' φ y, MulAut.mul_apply]

/-- Key recovery via the generalized Monico attack in an arbitrary monoid (`main.tex:301`):
when `A = revProd g φ x` and `B = revProd g φ y`, `ψ(B) * A` recovers the exact shared secret
key `K = φ^x(B) * A = φ^y(A) * B`. -/
theorem monico_generalized_key_recovery {S : Type u} [Monoid S] {g : S} {φ ψ : MulAut S} {x : ℕ}
    (hcomm : Commute ψ φ) (heq : ψ g * revProd g φ x = φ (revProd g φ x) * g) (y : ℕ) :
    ψ (revProd g φ y) * revProd g φ x = (φ ^ x) (revProd g φ y) * revProd g φ x := by
  rw [monico_generalized_attack hcomm heq y, revProd_key_agreement]

/-! ### Monico exponent attack (Section 6.2, `main.tex:299`) -/

/-- Existence of a Monico exponent (`main.tex:299`): by the telescoping equality, there always
exists `a : ℕ` (namely `a = x`) satisfying `h^a(M) * A = h(A) * M`. -/
theorem exists_monico_exponent {S : Type u} [Monoid S] (M : S) (h : MulAut S) (x : ℕ) :
    ∃ a : ℕ, (h ^ a) M * revProd M h x = h (revProd M h x) * M :=
  ⟨x, (telescoping_equality M h x).symm⟩

/-- Monico exponent attack for natural exponents `a : ℕ` (`main.tex:299`):
any `a : ℕ` satisfying `h^a(M) * A = h(A) * M` satisfies `h^a(B) * A = h^y(A) * B = K` for
every Bob exponent `y : ℕ`. -/
theorem monico_attack_nat {S : Type u} [Monoid S] {M : S} {h : MulAut S} {x a : ℕ}
    (heq : (h ^ a) M * revProd M h x = h (revProd M h x) * M) (y : ℕ) :
    (h ^ a) (revProd M h y) * revProd M h x = (h ^ y) (revProd M h x) * revProd M h y :=
  monico_generalized_attack (Commute.pow_self h a) heq y

/-- Monico exponent attack for integer exponents `a : ℤ` (`main.tex:299`):
any `a : ℤ` satisfying `h^a(M) * A = h(A) * M` satisfies `h^a(B) * A = h^y(A) * B = K` for
every Bob exponent `y : ℕ`. -/
theorem monico_attack_int {S : Type u} [Monoid S] {M : S} {h : MulAut S} {x : ℕ} {a : ℤ}
    (heq : (h ^ a) M * revProd M h x = h (revProd M h x) * M) (y : ℕ) :
    (h ^ a) (revProd M h y) * revProd M h x = (h ^ y) (revProd M h x) * revProd M h y :=
  monico_generalized_attack (Commute.zpow_self h a) heq y

/-- Semigroup version of Monico's exponent attack (`main.tex:299`) for `x, y : ℕ+` and `a : ℤ`. -/
theorem monico_attack_semigroup_int {S : Type u} [Semigroup S] {M : S} {h : MulAut S}
    {x : ℕ+} {a : ℤ}
    (heq : (h ^ a) M * revProdPos M h x = h (revProdPos M h x) * M) (y : ℕ+) :
    (h ^ a) (revProdPos M h y) * revProdPos M h x =
      (h ^ (y : ℕ)) (revProdPos M h x) * revProdPos M h y :=
  monico_generalized_attack_semigroup (Commute.zpow_self h a) heq y

/-! ### MOBS bit-slice decomposition and prime-cycle CRT assembly (`main.tex:299`) -/

/-- Bit-slice characterization of Monico's equation in MOBS (`main.tex:299`):
`h_σ^a(M) * A = h_σ(A) * M` holds iff for every bit position `i : Fin k`,
`pull ((σ⁻¹ ^ a) i) M * pull i A = pull (σ⁻¹ i) A * pull i M`. -/
theorem mobs_monico_eq_iff_pull {n k : ℕ} (M A : MOBSMatrix n k) (σ : Equiv.Perm (Fin k))
    (a : ℕ) :
    (mobsPermMulAut n σ ^ a) M * A = mobsPermMulAut n σ A * M ↔
      ∀ i : Fin k, pull ((σ⁻¹ ^ a) i) M * pull i A = pull (σ⁻¹ i) A * pull i M := by
  constructor
  · intro heq i
    have hi := congrArg (pull i) heq
    simpa only [pull_mul, pull_mobsPermMulAut_pow, pull_mobsPermMulAut] using hi
  · intro hall
    apply mobsMatrix_ext_pull
    intro i
    simpa only [pull_mul, pull_mobsPermMulAut_pow, pull_mobsPermMulAut] using hall i

/-- Prime-cycle Chinese Remainder Theorem assembly for Monico's attack on MOBS (`main.tex:299`):
when `σ = blockCyclePerm len hlen` consists of disjoint cycles of pairwise coprime lengths
`len j` (in particular, distinct primes), finding a local residue `aLoc j` solving the
bit-sliced Monico equation on each cycle `j` independently yields a global exponent
`a < ∏ j, len j` satisfying `h_σ^a(M) * A = h_σ(A) * M` and recovering the shared secret key
`h_σ^a(B) * A = K` for every Bob exponent `y`. -/
theorem mobs_monico_crt_key_recovery {n r : ℕ} (len : Fin r → ℕ) (hlen : ∀ j, 0 < len j)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (len i) (len j))
    (M : MOBSMatrix n (∑ j : Fin r, len j)) (x : ℕ) (aLoc : Fin r → ℕ)
    (hloc : ∀ (j : Fin r) (t : Fin (len j)),
      let σ := blockCyclePerm len hlen
      let idx := blockIndexEquiv len ⟨j, t⟩
      let A := revProd M (mobsPermMulAut n σ) x
      pull ((σ⁻¹ ^ aLoc j) idx) M * pull idx A = pull (σ⁻¹ idx) A * pull idx M) :
    let σ := blockCyclePerm len hlen
    let h := mobsPermMulAut n σ
    let A := revProd M h x
    ∃ a : ℕ, a < ∏ j : Fin r, len j ∧ (∀ j : Fin r, a ≡ aLoc j [MOD len j]) ∧
      (h ^ a) M * A = h A * M ∧
      ∀ y : ℕ, (h ^ a) (revProd M h y) * A = (h ^ y) A * revProd M h y := by
  let σ := blockCyclePerm len hlen
  let h := mobsPermMulAut n σ
  let A := revProd M h x
  have hne0 : ∀ j ∈ (Finset.univ : Finset (Fin r)), len j ≠ 0 := fun j _ ↦ (hlen j).ne'
  have hpp : Set.Pairwise (↑(Finset.univ : Finset (Fin r)) : Set (Fin r))
      (Function.onFun Nat.Coprime len) :=
    fun i _ j _ hij ↦ hcop i j hij
  let crt := Nat.chineseRemainderOfFinset aLoc len Finset.univ hne0 hpp
  have hglobal : (h ^ crt.1) M * A = h A * M := by
    rw [mobs_monico_eq_iff_pull]
    intro i
    obtain ⟨⟨j, t⟩, rfl⟩ := (blockIndexEquiv len).surjective i
    have hmod : crt.1 ≡ aLoc j [MOD len j] := crt.2 j (Finset.mem_univ j)
    have hidx : (σ⁻¹ ^ crt.1) (blockIndexEquiv len ⟨j, t⟩) =
        (σ⁻¹ ^ aLoc j) (blockIndexEquiv len ⟨j, t⟩) :=
      blockCyclePerm_inv_pow_eq_of_modEq len hlen j t hmod
    rw [hidx]
    exact hloc j t
  refine ⟨crt.1, Nat.chineseRemainderOfFinset_lt_prod aLoc len hne0 hpp,
    fun j ↦ crt.2 j (Finset.mem_univ j), hglobal, fun y ↦ monico_attack_nat hglobal y⟩

/-! ### Non-degenerate joint witness on `n = 3, k = 5 = 2 + 3` prime-cycle MOBS -/

/-- Prime cycle lengths `![2, 3]` summing to `5` with order `6`. -/
private def twoThreePrimes : Fin 2 → ℕ :=
  ![2, 3]

private theorem twoThreePrimes_prime (j : Fin 2) : (twoThreePrimes j).Prime := by
  fin_cases j <;> decide

private theorem twoThreePrimes_pos (j : Fin 2) : 0 < twoThreePrimes j :=
  (twoThreePrimes_prime j).pos

private theorem twoThreePrimes_coprime :
    ∀ i j : Fin 2, i ≠ j → Nat.Coprime (twoThreePrimes i) (twoThreePrimes j) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Five pairwise distinct `3 × 3` single-bit Boolean matrices indexed by `Fin 5`. -/
private def distinctSlice5 (i : Fin 5) : BoolMatrix 3 :=
  Matrix.of fun r c ↦
    ⟨(r.val == 0 && c.val == 0 && (i.val % 2 == 1)) ||
      (r.val == 0 && c.val == 1 && ((i.val / 2) % 2 == 1)) ||
      (r.val == 0 && c.val == 2 && ((i.val / 4) % 2 == 1)) ||
      (r.val == 1 && c.val == 1)⟩

private theorem distinctSlice5_injective : Function.Injective distinctSlice5 := by
  intro i j hij
  have h0 : (distinctSlice5 i 0 0).val = (distinctSlice5 j 0 0).val :=
    congrArg BoolSemiring.val (congrFun (congrFun hij 0) 0)
  have h1 : (distinctSlice5 i 0 1).val = (distinctSlice5 j 0 1).val :=
    congrArg BoolSemiring.val (congrFun (congrFun hij 0) 1)
  have h2 : (distinctSlice5 i 0 2).val = (distinctSlice5 j 0 2).val :=
    congrArg BoolSemiring.val (congrFun (congrFun hij 0) 2)
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (exfalso; revert h0; decide)
    | (exfalso; revert h1; decide)
    | (exfalso; revert h2; decide)

/-- Joint non-vacuity witness for `mobs_monico_crt_key_recovery` and
`mobs_recover_key_of_distinct_slices`: on `n = 3` and `k = 2 + 3 = 5` with disjoint prime cycles
of lengths `2` and `3` (order `6`), there exist cycle lengths `len`, a concrete MOBS matrix `M`
with pairwise distinct single-bit slices, an exponent `x = 5`, and local residues `aLoc`
satisfying all hypotheses of the prime-cycle CRT Monico attack and key-recovery theorems
simultaneously. -/
theorem exists_mobs_monico_crt_witness :
    ∃ (len : Fin 2 → ℕ) (hlen : ∀ j, 0 < len j)
      (M : MOBSMatrix 3 (∑ j : Fin 2, len j)) (x : ℕ) (aLoc : Fin 2 → ℕ),
      (∀ j, (len j).Prime) ∧
      (∑ j : Fin 2, len j = 5) ∧
      orderOf (blockCyclePerm len hlen) = 6 ∧
      Function.Injective (fun i ↦ pull i M) ∧
      (∀ (j : Fin 2) (t : Fin (len j)),
        let σ := blockCyclePerm len hlen
        let h := mobsPermMulAut 3 σ
        let idx := blockIndexEquiv len ⟨j, t⟩
        let A := revProd M h x
        pull ((σ⁻¹ ^ aLoc j) idx) M * pull idx A = pull (σ⁻¹ idx) A * pull idx M) ∧
      ∃ a : ℕ, a < ∏ j : Fin 2, len j ∧ (∀ j : Fin 2, a ≡ aLoc j [MOD len j]) ∧
        let σ := blockCyclePerm len hlen
        let h := mobsPermMulAut 3 σ
        (h ^ a) M * revProd M h x = h (revProd M h x) * M ∧
        ∀ y : ℕ, (h ^ a) (revProd M h y) * revProd M h x =
          (h ^ y) (revProd M h x) * revProd M h y := by
  let len := twoThreePrimes
  let hlen := twoThreePrimes_pos
  let σ := blockCyclePerm len hlen
  let h := mobsPermMulAut 3 σ
  have hsum : ∑ j : Fin 2, len j = 5 := by decide
  let M : MOBSMatrix 3 (∑ j : Fin 2, len j) :=
    reassemble fun i ↦ distinctSlice5 (finCongr hsum i)
  have hdist : Function.Injective (fun i ↦ pull i M) := by
    intro i₁ i₂ heq
    simp only [M, pull_reassemble] at heq
    exact (finCongr hsum).injective (distinctSlice5_injective heq)
  have hord : orderOf σ = 6 := by
    rw [orderOf_blockCyclePerm len hlen twoThreePrimes_coprime]
    decide
  let x : ℕ := 5
  let aLoc : Fin 2 → ℕ := fun j ↦ x % len j
  have hloc : ∀ (j : Fin 2) (t : Fin (len j)),
      let idx := blockIndexEquiv len ⟨j, t⟩
      let A := revProd M h x
      pull ((σ⁻¹ ^ aLoc j) idx) M * pull idx A = pull (σ⁻¹ idx) A * pull idx M := by
    intro j t
    have htel := (mobs_monico_eq_iff_pull M (revProd M h x) σ x).mp
      (mobs_telescoping_equality M σ x).symm (blockIndexEquiv len ⟨j, t⟩)
    have hmod : aLoc j ≡ x [MOD len j] := Nat.mod_modEq x (len j)
    have hidx : (σ⁻¹ ^ aLoc j) (blockIndexEquiv len ⟨j, t⟩) =
        (σ⁻¹ ^ x) (blockIndexEquiv len ⟨j, t⟩) :=
      blockCyclePerm_inv_pow_eq_of_modEq len hlen j t hmod
    dsimp only
    rw [hidx]
    exact htel
  refine ⟨len, hlen, M, x, aLoc, twoThreePrimes_prime, hsum, hord, hdist, hloc, ?_⟩
  exact mobs_monico_crt_key_recovery len hlen twoThreePrimes_coprime M x aLoc hloc

end Papers.arxiv_2111_05806

end
