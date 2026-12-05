module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
   "Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302,
   https://arxiv.org/abs/2109.08302. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Wang, Dabin Zheng, Shenghua Li,
"Rack-Aware MSR Codes with Multiple Erasure Tolerance", arXiv:2109.08302 (v1),
https://arxiv.org/abs/2109.08302.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_08302.BlockVandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# Section 2 Rack-Aware MSR Array Codes: Definitions and MDS Property

This module formalizes the array-code construction and MDS theorem in Section 2 (``)
of `arXiv:2109.08302v1` (*Rack-Aware MSR Codes with Multiple Erasure Tolerance* by Jiaojiao Wang,
Dabin Zheng, and Shenghua Li):

1. Base-`s_bar` digit expansion, modular digit addition, and digit update on the subpacket
   coordinate space `Subpacket n_bar s_bar` of cardinality `ℓ = s_bar ^ n_bar`.
2. Scalar weights `λ_{i, b}`, product scalars `Λ_{i, b, t}`, rack transition matrices `A_i`,
   node parity-check matrices `A_{i, g} = γ ^ g • A_i`, and the linear array code
   `msrrArrayCode ξ γ n_bar u s_bar r`.
3. **Proposition 2.1**: the MDS property `isMDSArrayCode_msrrArrayCode`, together with
   multiplicative-order (`isMDSArrayCode_msrrArrayCode_of_orderOf`) and finite-field
   primitive-element (`isMDSArrayCode_msrrArrayCode_of_isPrimitiveRoot`) corollaries.

## Main declarations

* `Papers.arxiv_2109_08302.Subpacket`, `Papers.arxiv_2109_08302.baseSDigit`,
  `Papers.arxiv_2109_08302.subpacketEquivFin`, `Papers.arxiv_2109_08302.addModS`,
  `Papers.arxiv_2109_08302.subpacketUpdate`
* `Papers.arxiv_2109_08302.msrrLambda`, `Papers.arxiv_2109_08302.msrrCapLambda`,
  `Papers.arxiv_2109_08302.msrrMatrixA`, `Papers.arxiv_2109_08302.msrrMatrixAig`,
  `Papers.arxiv_2109_08302.msrrParityMatrix`, `Papers.arxiv_2109_08302.msrrArrayCode`
* `Papers.arxiv_2109_08302.isMDSArrayCode_msrrArrayCode`,
  `Papers.arxiv_2109_08302.isMDSArrayCode_msrrArrayCode_of_orderOf`,
  `Papers.arxiv_2109_08302.isMDSArrayCode_msrrArrayCode_of_isPrimitiveRoot`

## Source correspondence

* `main.tex` (`arXiv:2109.08302v1`): Section 2 setup and
  Eqs. (3)–(4) (``, ``, lines 179–191), Proposition 2.1
  (lines 193–195), and coordinate-wise parity-check identities (``–
  ``, lines 223–241).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_08302

/-! ### 1. Base-`s_bar` digit expansion and subpacket coordinate space -/

/-- Subpacket coordinate space of length `ℓ = s_bar ^ n_bar` (`Fin n_bar → Fin s_bar`). -/
abbrev Subpacket (n_bar s_bar : ℕ) : Type := Fin n_bar → Fin s_bar

/-- The cardinality of `Subpacket n_bar s_bar` is `s_bar ^ n_bar`. -/
theorem card_subpacket (n_bar s_bar : ℕ) :
    Fintype.card (Subpacket n_bar s_bar) = s_bar ^ n_bar := by simp [Subpacket]

/-- The `i`-th base-`s_bar` digit `(j / s_bar ^ i) % s_bar` of a natural number `j`. -/
def baseSDigit (s_bar j i : ℕ) : ℕ := (j / s_bar ^ i) % s_bar

/-- Defining equation for `baseSDigit`. -/
theorem baseSDigit_def (s_bar j i : ℕ) :
    baseSDigit s_bar j i = (j / s_bar ^ i) % s_bar := by rfl

/-- Natural number value `∑ i : Fin n_bar, (j i : ℕ) * s_bar ^ (i : ℕ)` of `j`. -/
def subpacketToNat {n_bar s_bar : ℕ} (j : Subpacket n_bar s_bar) : ℕ :=
  ∑ i : Fin n_bar, (j i : ℕ) * s_bar ^ (i : ℕ)

/-- Defining equation for `subpacketToNat`. -/
theorem subpacketToNat_def {n_bar s_bar : ℕ} (j : Subpacket n_bar s_bar) :
    subpacketToNat j = ∑ i : Fin n_bar, (j i : ℕ) * s_bar ^ (i : ℕ) := by rfl

/-- The base-`s_bar` evaluation `subpacketToNat j` is strictly less than `s_bar ^ n_bar`. -/
theorem subpacketToNat_lt {n_bar s_bar : ℕ} (j : Subpacket n_bar s_bar) :
    subpacketToNat j < s_bar ^ n_bar := by
  induction n_bar with
  | zero => simp [subpacketToNat_def]
  | succ n ih =>
    rw [subpacketToNat_def, Fin.sum_univ_castSucc]
    have hinit : (∑ i : Fin n, (j i.castSucc : ℕ) * s_bar ^ (i.castSucc : ℕ)) < s_bar ^ n :=
      ih (fun i ↦ j i.castSucc)
    have hmul := Nat.mul_le_mul_right (s_bar ^ n) (j (Fin.last n)).2
    calc (∑ i : Fin n, (j i.castSucc : ℕ) * s_bar ^ (i.castSucc : ℕ)) +
          (j (Fin.last n) : ℕ) * s_bar ^ (Fin.last n : ℕ)
        < s_bar ^ n + (j (Fin.last n) : ℕ) * s_bar ^ n := by simp only [Fin.val_last]; omega
      _ = ((j (Fin.last n) : ℕ) + 1) * s_bar ^ n := by ring
      _ ≤ s_bar * s_bar ^ n := hmul
      _ = s_bar ^ (n + 1) := by rw [pow_succ']

/-- Extracting the `i`-th base-`s_bar` digit of `subpacketToNat j` recovers `(j i : ℕ)`. -/
@[simp, grind =]
theorem baseSDigit_subpacketToNat {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) :
    baseSDigit s_bar (subpacketToNat j) (i : ℕ) = (j i : ℕ) := by
  induction n_bar with
  | zero => exact i.elim0
  | succ n ih =>
    have hs_pos : 0 < s_bar := lt_of_le_of_lt (Nat.zero_le _) (j i).2
    rw [baseSDigit_def, subpacketToNat_def, Fin.sum_univ_castSucc, Fin.val_last]
    let init := ∑ k : Fin n, (j k.castSucc : ℕ) * s_bar ^ (k : ℕ)
    have hinit_lt : init < s_bar ^ n := subpacketToNat_lt (fun k ↦ j k.castSucc)
    change ((init + (j (Fin.last n) : ℕ) * s_bar ^ n) / s_bar ^ (i : ℕ)) % s_bar = (j i : ℕ)
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp only [Fin.val_last]
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hs_pos),
        Nat.div_eq_zero_iff.mpr (Or.inr hinit_lt), zero_add,
        Nat.mod_eq_of_lt (j (Fin.last n)).2]
    · simp only [Fin.val_castSucc]
      have hle : (i' : ℕ) + 1 ≤ n := i'.2
      have hsplit : s_bar ^ n = (s_bar * s_bar ^ (n - ((i' : ℕ) + 1))) * s_bar ^ (i' : ℕ) := by
        calc s_bar ^ n = s_bar ^ ((i' : ℕ) + 1 + (n - ((i' : ℕ) + 1))) := by congr 1; omega
          _ = s_bar ^ (i' : ℕ) * s_bar * s_bar ^ (n - ((i' : ℕ) + 1)) := by
                rw [pow_add, pow_succ]
          _ = (s_bar * s_bar ^ (n - ((i' : ℕ) + 1))) * s_bar ^ (i' : ℕ) := by ring
      have hmul_eq : (j (Fin.last n) : ℕ) * s_bar ^ n =
          ((j (Fin.last n) : ℕ) * s_bar ^ (n - ((i' : ℕ) + 1)) * s_bar) * s_bar ^ (i' : ℕ) := by
        rw [hsplit]; ring
      rw [hmul_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos hs_pos), Nat.add_mul_mod_self_right]
      exact ih (fun k ↦ j k.castSucc) i'

/-- Canonical base-`s_bar` equivalence `Subpacket n_bar s_bar ≃ Fin (s_bar ^ n_bar)`. -/
def subpacketEquivFin (n_bar s_bar : ℕ) : Subpacket n_bar s_bar ≃ Fin (s_bar ^ n_bar) :=
  let toF : Subpacket n_bar s_bar → Fin (s_bar ^ n_bar) :=
    fun j ↦ ⟨subpacketToNat j, subpacketToNat_lt j⟩
  let invF : Fin (s_bar ^ n_bar) → Subpacket n_bar s_bar := fun m i ↦
    ⟨baseSDigit s_bar (m : ℕ) (i : ℕ), by
      have hs_pos : 0 < s_bar := by
        by_contra h0
        have hs0 : s_bar = 0 := Nat.le_zero.mp (not_lt.mp h0)
        have hn : n_bar ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.2)
        have hpow0 : s_bar ^ n_bar = 0 := by rw [hs0, zero_pow hn]
        exact Nat.not_lt_zero m.1 (hpow0 ▸ m.2)
      exact Nat.mod_lt _ hs_pos⟩
  have hleft : Function.LeftInverse invF toF := fun j ↦ by
    ext i; exact baseSDigit_subpacketToNat j i
  have hbij : Function.Bijective toF :=
    (Fintype.bijective_iff_injective_and_card toF).mpr ⟨hleft.injective, by simp [Subpacket]⟩
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := fun m ↦ by obtain ⟨j, rfl⟩ := hbij.2 m; exact congrArg toF (hleft j) }

/-- Defining forward evaluation of `subpacketEquivFin`. -/
@[simp, grind =]
theorem subpacketEquivFin_apply {n_bar s_bar : ℕ} (j : Subpacket n_bar s_bar) :
    (subpacketEquivFin n_bar s_bar j : ℕ) =
      ∑ i : Fin n_bar, (j i : ℕ) * s_bar ^ (i : ℕ) := by rfl

/-- Defining inverse evaluation of `subpacketEquivFin` in terms of `baseSDigit`. -/
@[simp, grind =]
theorem subpacketEquivFin_symm_apply {n_bar s_bar : ℕ}
    (m : Fin (s_bar ^ n_bar)) (i : Fin n_bar) :
    ((subpacketEquivFin n_bar s_bar).symm m i : ℕ) = baseSDigit s_bar (m : ℕ) (i : ℕ) := by rfl

/-- Modular digit addition `j_i ⊕ t = (a + t) mod s_bar` on `Fin s_bar`. -/
def addModS {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (t : ℕ) : Fin s_bar :=
  ⟨(a.1 + t) % s_bar, Nat.mod_lt _ (NeZero.pos s_bar)⟩

/-- Defining equation for `addModS`. -/
theorem addModS_def {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (t : ℕ) :
    addModS a t = ⟨(a.1 + t) % s_bar, Nat.mod_lt _ (NeZero.pos s_bar)⟩ := by rfl

/-- Coercion to `ℕ` of `addModS a t`. -/
@[simp, grind =]
theorem val_addModS {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (t : ℕ) :
    (addModS a t : ℕ) = (a.1 + t) % s_bar := by rfl

/-- Adding `0` modulo `s_bar` is the identity on `Fin s_bar`. -/
@[simp, grind =]
theorem addModS_zero {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) :
    addModS a 0 = a := by ext; simp [Nat.mod_eq_of_lt a.2]

/-- Associativity of `addModS` with natural number addition: `(a ⊕ t₁) ⊕ t₂ = a ⊕ (t₁ + t₂)`. -/
@[simp, grind =]
theorem addModS_add {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (t₁ t₂ : ℕ) :
    addModS (addModS a t₁) t₂ = addModS a (t₁ + t₂) := by ext; simp [add_assoc]

/-- Adding a multiple `m * s_bar` modulo `s_bar` leaves `a : Fin s_bar` unchanged. -/
@[simp, grind =]
theorem addModS_self_mul {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (m : ℕ) :
    addModS a (m * s_bar) = a := by ext; simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.2]

/-- Adding a multiple `s_bar * m` modulo `s_bar` leaves `a : Fin s_bar` unchanged. -/
@[simp, grind =]
theorem addModS_mul_self {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) (m : ℕ) :
    addModS a (s_bar * m) = a := by rw [mul_comm, addModS_self_mul]

/-- Adding `s_bar` modulo `s_bar` leaves `a : Fin s_bar` unchanged. -/
@[simp, grind =]
theorem addModS_s_bar {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) :
    addModS a s_bar = a := by simpa using addModS_self_mul a 1

/-- When `Nat.Coprime u s_bar`, `w ↦ a ⊕ (w * u + m)` is a bijection on `Fin s_bar`. -/
theorem bijective_addModS_mul_add_of_coprime {s_bar u : ℕ} [NeZero s_bar]
    (hu : Nat.Coprime u s_bar) (a : Fin s_bar) (m : ℕ) :
    Function.Bijective (fun w : Fin s_bar ↦ addModS a (w.1 * u + m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro w₁ w₂ heq
  have hmod : (a.1 + (w₁.1 * u + m)) % s_bar = (a.1 + (w₂.1 * u + m)) % s_bar :=
    congrArg Fin.val heq
  have hmeq : (a.1 + m) + w₁.1 * u ≡ (a.1 + m) + w₂.1 * u [MOD s_bar] := by
    change ((a.1 + m) + w₁.1 * u) % s_bar = ((a.1 + m) + w₂.1 * u) % s_bar
    simpa [add_assoc, add_left_comm, add_comm] using hmod
  have hmul_mod := Nat.ModEq.add_left_cancel' (a.1 + m) hmeq
  have key : ∀ x y : Fin s_bar, x.1 ≤ y.1 → x.1 * u ≡ y.1 * u [MOD s_bar] → x = y := by
    intro x y hle hm
    have hdvd : s_bar ∣ (y.1 - x.1) * u := by
      rw [Nat.sub_mul]
      exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right u hle)).mp hm
    have hsub0 : y.1 - x.1 = 0 :=
      Nat.eq_zero_of_dvd_of_lt (hu.symm.dvd_of_dvd_mul_right hdvd)
        (lt_of_le_of_lt (Nat.sub_le _ _) y.2)
    exact Fin.ext (le_antisymm hle (Nat.le_of_sub_eq_zero hsub0))
  rcases le_total w₁.1 w₂.1 with hle | hle
  · exact key w₁ w₂ hle hmul_mod
  · exact (key w₂ w₁ hle hmul_mod.symm).symm

/-- Bijectivity of `c ↦ a ⊕ c` on `Fin s_bar`. -/
theorem bijective_addModS {s_bar : ℕ} [NeZero s_bar] (a : Fin s_bar) :
    Function.Bijective (fun c : Fin s_bar ↦ addModS a c.1) := by
  simpa using bijective_addModS_mul_add_of_coprime (Nat.coprime_one_left s_bar) a 0

/-- Digit replacement `j(i, b)` in a subpacket coordinate `j : Subpacket n_bar s_bar`. -/
def subpacketUpdate {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) (b : Fin s_bar) : Subpacket n_bar s_bar :=
  Function.update j i b

/-- Defining equation for `subpacketUpdate`. -/
theorem subpacketUpdate_def {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) (b : Fin s_bar) :
    subpacketUpdate j i b = Function.update j i b := by rfl

/-- Evaluating `subpacketUpdate j i b` at `i` gives `b`. -/
@[simp, grind =]
theorem subpacketUpdate_same {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) (b : Fin s_bar) :
    subpacketUpdate j i b i = b := by simp [subpacketUpdate_def]

/-- Evaluating `subpacketUpdate j i b` at `i' ≠ i` gives `j i'`. -/
@[simp, grind =]
theorem subpacketUpdate_of_ne {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) {i i' : Fin n_bar} (b : Fin s_bar) (h : i' ≠ i) :
    subpacketUpdate j i b i' = j i' := by simp [subpacketUpdate_def, h]

/-- Replacing the `i`-th digit of `j` with `j i` returns `j`. -/
@[simp, grind =]
theorem subpacketUpdate_self {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) :
    subpacketUpdate j i (j i) = j := by simp [subpacketUpdate_def]

/-- Updating the `i`-th digit twice keeps the second update. -/
@[simp, grind =]
theorem subpacketUpdate_idem {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) (i : Fin n_bar) (b₁ b₂ : Fin s_bar) :
    subpacketUpdate (subpacketUpdate j i b₁) i b₂ = subpacketUpdate j i b₂ := by
  simp [subpacketUpdate_def]

/-- Updating digits at distinct positions `i₁ ≠ i₂` commutes. -/
theorem subpacketUpdate_comm {n_bar s_bar : ℕ}
    (j : Subpacket n_bar s_bar) {i₁ i₂ : Fin n_bar} (h : i₁ ≠ i₂) (b₁ b₂ : Fin s_bar) :
    subpacketUpdate (subpacketUpdate j i₁ b₁) i₂ b₂ =
      subpacketUpdate (subpacketUpdate j i₂ b₂) i₁ b₁ := by
  simp [subpacketUpdate_def, Function.update_comm h]

/-! ### 2. Parity-check matrices `A_i`, `A_{i,g}`, product scalars `Λ`, and array code `C` -/

/-- Scalar weight `λ_{i, b}`: equal to `ξ ^ (i : ℕ)` when `b = 0` and `1` otherwise. -/
def msrrLambda {F : Type*} [Semiring F] {n_bar s_bar : ℕ}
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) : F :=
  if b.1 = 0 then ξ ^ (i : ℕ) else 1

/-- Defining equation for `msrrLambda`. -/
theorem msrrLambda_def {F : Type*} [Semiring F] {n_bar s_bar : ℕ}
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) :
    msrrLambda ξ i b = if b.1 = 0 then ξ ^ (i : ℕ) else 1 := by rfl

/-- Evaluation of `msrrLambda` when `(b : ℕ) = 0`. -/
@[simp, grind =]
theorem msrrLambda_of_val_eq_zero {F : Type*} [Semiring F] {n_bar s_bar : ℕ}
    (ξ : F) (i : Fin n_bar) {b : Fin s_bar} (hb : b.1 = 0) :
    msrrLambda ξ i b = ξ ^ (i : ℕ) := by simp [msrrLambda_def, hb]

/-- Evaluation of `msrrLambda` when `(b : ℕ) ≠ 0`. -/
@[simp, grind =]
theorem msrrLambda_of_val_ne_zero {F : Type*} [Semiring F] {n_bar s_bar : ℕ}
    (ξ : F) (i : Fin n_bar) {b : Fin s_bar} (hb : b.1 ≠ 0) :
    msrrLambda ξ i b = 1 := by simp [msrrLambda_def, hb]

/-- Over a domain with `ξ ≠ 0`, `msrrLambda ξ i b` is nonzero. -/
theorem msrrLambda_ne_zero {F : Type*} [Semiring F] [NoZeroDivisors F] [Nontrivial F]
    {n_bar s_bar : ℕ} {ξ : F} (hξ : ξ ≠ 0) (i : Fin n_bar) (b : Fin s_bar) :
    msrrLambda ξ i b ≠ 0 := by
  rw [msrrLambda_def]; split_ifs; exacts [pow_ne_zero _ hξ, one_ne_zero]

/-- Product scalar `Λ_{i, b, t} = ∏ c ∈ Finset.range t, λ_{i, b ⊕ c}`. -/
def msrrCapLambda {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) (t : ℕ) : F :=
  ∏ c ∈ Finset.range t, msrrLambda ξ i (addModS b c)

/-- Defining equation for `msrrCapLambda`. -/
theorem msrrCapLambda_def {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) (t : ℕ) :
    msrrCapLambda ξ i b t = ∏ c ∈ Finset.range t, msrrLambda ξ i (addModS b c) := by rfl

/-- At `t = 0`, `Λ_{i, b, 0} = 1`. -/
@[simp, grind =]
theorem msrrCapLambda_zero {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) (b : Fin s_bar) :
    msrrCapLambda ξ i b 0 = 1 := by simp [msrrCapLambda_def]

/-- At `t = 1`, `Λ_{i, b, 1} = λ_{i, b}`. -/
@[simp, grind =]
theorem msrrCapLambda_one {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) (b : Fin s_bar) :
    msrrCapLambda ξ i b 1 = msrrLambda ξ i b := by simp [msrrCapLambda_def]

/-- Multiplicative cocycle law `Λ_{i, b, t₁ + t₂} = Λ_{i, b, t₁} * Λ_{i, b ⊕ t₁, t₂}`. -/
theorem msrrCapLambda_add {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) (t₁ t₂ : ℕ) :
    msrrCapLambda ξ i b (t₁ + t₂) =
      msrrCapLambda ξ i b t₁ * msrrCapLambda ξ i (addModS b t₁) t₂ := by
  simp only [msrrCapLambda_def, Finset.prod_range_add, addModS_add]

/-- Step relation `Λ_{i, b, t + 1} = λ_{i, b} * Λ_{i, b ⊕ 1, t}`. -/
theorem msrrCapLambda_succ_left {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (b : Fin s_bar) (t : ℕ) :
    msrrCapLambda ξ i b (t + 1) = msrrLambda ξ i b * msrrCapLambda ξ i (addModS b 1) t := by
  rw [add_comm t 1, msrrCapLambda_add, msrrCapLambda_one]

/-- Over a domain with `ξ ≠ 0`, `msrrCapLambda ξ i b t` is nonzero. -/
theorem msrrCapLambda_ne_zero {F : Type*} [CommSemiring F] [NoZeroDivisors F] [Nontrivial F]
    {n_bar s_bar : ℕ} [NeZero s_bar] {ξ : F} (hξ : ξ ≠ 0)
    (i : Fin n_bar) (b : Fin s_bar) (t : ℕ) : msrrCapLambda ξ i b t ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ ↦ msrrLambda_ne_zero hξ i (addModS b c)

/-- Periodicity over a full cycle of length `s_bar`: `Λ_{i, b, s_bar} = ξ ^ (i : ℕ)`. -/
@[simp, grind =]
theorem msrrCapLambda_s_bar {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) (b : Fin s_bar) :
    msrrCapLambda ξ i b s_bar = ξ ^ (i : ℕ) := by
  rw [msrrCapLambda_def, ← Fin.prod_univ_eq_prod_range (fun c ↦ msrrLambda ξ i (addModS b c))]
  let e : Fin s_bar ≃ Fin s_bar := Equiv.ofBijective _ (bijective_addModS b)
  rw [Fintype.prod_equiv e (fun c ↦ msrrLambda ξ i (addModS b c.1)) (fun x ↦ msrrLambda ξ i x)
    (fun _ ↦ rfl), Fintype.prod_eq_single ⟨0, NeZero.pos s_bar⟩]
  · exact msrrLambda_of_val_eq_zero ξ i rfl
  · exact fun x hx ↦ msrrLambda_of_val_ne_zero ξ i (fun h0 ↦ hx (Fin.ext h0))

/-- Product scalar over `u` full cycles of length `s_bar`: `Λ_{i, b, u * s_bar} = ξ ^ (i * u)`. -/
@[simp, grind =]
theorem msrrCapLambda_mul_s_bar {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) (b : Fin s_bar) (u : ℕ) :
    msrrCapLambda ξ i b (u * s_bar) = ξ ^ ((i : ℕ) * u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [Nat.succ_mul, msrrCapLambda_add, ih, addModS_self_mul, msrrCapLambda_s_bar,
      ← pow_add, Nat.mul_succ]

/-- Rack transition matrix `A_i = ∑_{j=0}^{ℓ-1} λ_{i, j_i} e_j e_{j(i, j_i ⊕ 1)}^T`. -/
def msrrMatrixA {F : Type*} [Semiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) : Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F :=
  Matrix.of fun j k ↦
    if k = subpacketUpdate j i (addModS (j i) 1) then msrrLambda ξ i (j i) else 0

/-- Defining equation for `msrrMatrixA`. -/
theorem msrrMatrixA_def {F : Type*} [Semiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) :
    msrrMatrixA (s_bar := s_bar) ξ i = Matrix.of fun j k ↦
      if k = subpacketUpdate j i (addModS (j i) 1) then msrrLambda ξ i (j i) else 0 := by rfl

/-- Entrywise evaluation of `msrrMatrixA`. -/
@[simp, grind =]
theorem msrrMatrixA_apply {F : Type*} [Semiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (j k : Subpacket n_bar s_bar) :
    msrrMatrixA ξ i j k =
      if k = subpacketUpdate j i (addModS (j i) 1) then msrrLambda ξ i (j i) else 0 := by rfl

/-- Action of `msrrMatrixA ξ i` on a subpacket vector `v`. -/
@[simp, grind =]
theorem msrrMatrixA_mulVec_apply {F : Type*} [Semiring F] {n_bar s_bar : ℕ}
    [NeZero s_bar] (ξ : F) (i : Fin n_bar) (v : Subpacket n_bar s_bar → F)
    (j : Subpacket n_bar s_bar) :
    (msrrMatrixA ξ i *ᵥ v) j =
      msrrLambda ξ i (j i) * v (subpacketUpdate j i (addModS (j i) 1)) := by
  simp [Matrix.mulVec, dotProduct, msrrMatrixA_apply]

/-- Action of `msrrMatrixA ξ i ^ t` on a subpacket vector `v`. -/
@[simp, grind =]
theorem msrrMatrixA_pow_mulVec_apply {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ}
    [NeZero s_bar] (ξ : F) (i : Fin n_bar) (t : ℕ) (v : Subpacket n_bar s_bar → F)
    (j : Subpacket n_bar s_bar) :
    ((msrrMatrixA ξ i ^ t) *ᵥ v) j =
      msrrCapLambda ξ i (j i) t * v (subpacketUpdate j i (addModS (j i) t)) := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, msrrMatrixA_mulVec_apply, ih, subpacketUpdate_same,
      subpacketUpdate_idem, addModS_add, add_comm 1 t, ← mul_assoc, ← msrrCapLambda_succ_left]

/-- Entrywise formula for `msrrMatrixA ξ i ^ t`. -/
theorem msrrMatrixA_pow_apply {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i : Fin n_bar) (t : ℕ) (j k : Subpacket n_bar s_bar) :
    (msrrMatrixA ξ i ^ t) j k =
      if k = subpacketUpdate j i (addModS (j i) t) then msrrCapLambda ξ i (j i) t else 0 := by
  have h := msrrMatrixA_pow_mulVec_apply ξ i t (Pi.single k 1) j
  have hcol : ((msrrMatrixA ξ i ^ t) *ᵥ Pi.single k 1) j = (msrrMatrixA ξ i ^ t) j k := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [← hcol, h, Pi.single_apply]
  by_cases heq : k = subpacketUpdate j i (addModS (j i) t) <;> simp [heq, Ne.symm]

/-- Power identity `(A_i) ^ (u * s_bar) = ξ ^ (i * u) • I_ℓ`. -/
@[simp, grind =]
theorem msrrMatrixA_pow_mul_s_bar {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) (u : ℕ) :
    msrrMatrixA (s_bar := s_bar) ξ i ^ (u * s_bar) =
      (ξ ^ ((i : ℕ) * u)) • (1 : Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F) := by
  ext j k
  rw [msrrMatrixA_pow_apply, addModS_self_mul, subpacketUpdate_self,
    msrrCapLambda_mul_s_bar, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  by_cases h : j = k <;> simp [h, eq_comm]

/-- Power identity `(A_i) ^ s_bar = ξ ^ i • I_ℓ`. -/
@[simp, grind =]
theorem msrrMatrixA_pow_s_bar {F : Type*} [CommSemiring F]
    {n_bar s_bar : ℕ} [NeZero s_bar] (ξ : F) (i : Fin n_bar) :
    msrrMatrixA (s_bar := s_bar) ξ i ^ s_bar =
      (ξ ^ (i : ℕ)) • (1 : Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F) := by
  simpa using msrrMatrixA_pow_mul_s_bar ξ i 1

/-- Node parity-check matrix `A_{i, g} = γ ^ g • A_i`. -/
def msrrMatrixAig {F : Type*} [Semiring F] {n_bar u s_bar : ℕ} [NeZero s_bar]
    (ξ γ : F) (i : Fin n_bar) (g : Fin u) :
    Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F :=
  (γ ^ (g : ℕ)) • msrrMatrixA ξ i

/-- Defining equation for `msrrMatrixAig`. -/
theorem msrrMatrixAig_def {F : Type*} [Semiring F] {n_bar u s_bar : ℕ} [NeZero s_bar]
    (ξ γ : F) (i : Fin n_bar) (g : Fin u) :
    msrrMatrixAig (s_bar := s_bar) ξ γ i g = (γ ^ (g : ℕ)) • msrrMatrixA ξ i := by rfl

/-- Power identity `A_{i, g} ^ t = (γ ^ (g * t)) • (A_i ^ t)`. -/
theorem msrrMatrixAig_pow {F : Type*} [CommSemiring F] {n_bar u s_bar : ℕ} [NeZero s_bar]
    (ξ γ : F) (i : Fin n_bar) (g : Fin u) (t : ℕ) :
    msrrMatrixAig (s_bar := s_bar) ξ γ i g ^ t =
      (γ ^ ((g : ℕ) * t)) • (msrrMatrixA ξ i ^ t) := by
  rw [msrrMatrixAig_def, smul_pow, ← pow_mul]

/-- Action of `msrrMatrixAig ξ γ i g ^ t` on a subpacket vector `v`. -/
@[simp, grind =]
theorem msrrMatrixAig_pow_mulVec_apply {F : Type*} [CommSemiring F]
    {n_bar u s_bar : ℕ} [NeZero s_bar] (ξ γ : F) (i : Fin n_bar) (g : Fin u) (t : ℕ)
    (v : Subpacket n_bar s_bar → F) (j : Subpacket n_bar s_bar) :
    ((msrrMatrixAig ξ γ i g ^ t) *ᵥ v) j = (γ ^ ((g : ℕ) * t)) * msrrCapLambda ξ i (j i) t *
        v (subpacketUpdate j i (addModS (j i) t)) := by
  rw [msrrMatrixAig_pow, Matrix.smul_mulVec, Pi.smul_apply, msrrMatrixA_pow_mulVec_apply,
    smul_eq_mul, mul_assoc]

/-- When `γ ^ u = 1`, `(A_{i, g}) ^ (u * s_bar) = ξ ^ (i * u) • I_ℓ`. -/
theorem msrrMatrixAig_pow_mul_s_bar {F : Type*} [CommSemiring F] {n_bar u s_bar : ℕ}
    [NeZero s_bar] (ξ : F) {γ : F} (hγ : γ ^ u = 1) (i : Fin n_bar) (g : Fin u) :
    msrrMatrixAig (s_bar := s_bar) ξ γ i g ^ (u * s_bar) =
      (ξ ^ ((i : ℕ) * u)) • (1 : Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F) := by
  rw [msrrMatrixAig_pow, msrrMatrixA_pow_mul_s_bar]
  have hγ1 : γ ^ ((g : ℕ) * (u * s_bar)) = 1 := by
    calc γ ^ ((g : ℕ) * (u * s_bar)) = (γ ^ u) ^ ((g : ℕ) * s_bar) := by
          rw [← pow_mul]; congr 1; ring
      _ = 1 := by rw [hγ, one_pow]
  rw [hγ1, one_smul]

/-- The rack matrices `A_{i₁}` and `A_{i₂}` commute pairwise for all `i₁, i₂ : Fin n_bar`. -/
theorem msrrMatrixA_comm {F : Type*} [CommSemiring F] {n_bar s_bar : ℕ} [NeZero s_bar]
    (ξ : F) (i₁ i₂ : Fin n_bar) :
    msrrMatrixA (s_bar := s_bar) ξ i₁ * msrrMatrixA ξ i₂ =
      msrrMatrixA ξ i₂ * msrrMatrixA ξ i₁ := by
  by_cases h : i₁ = i₂
  · subst h; rfl
  · refine Matrix.ext_of_mulVec_single fun k ↦ ?_; ext j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    simp only [msrrMatrixA_mulVec_apply, subpacketUpdate_of_ne _ _ h,
      subpacketUpdate_of_ne _ _ (Ne.symm h), subpacketUpdate_comm _ h]; ring

/-- The node matrices `A_{i₁, g₁}` and `A_{i₂, g₂}` commute pairwise. -/
theorem msrrMatrixAig_comm {F : Type*} [CommSemiring F] {n_bar u s_bar : ℕ} [NeZero s_bar]
    (ξ γ : F) (i₁ i₂ : Fin n_bar) (g₁ g₂ : Fin u) :
    msrrMatrixAig (s_bar := s_bar) ξ γ i₁ g₁ * msrrMatrixAig ξ γ i₂ g₂ =
      msrrMatrixAig ξ γ i₂ g₂ * msrrMatrixAig ξ γ i₁ g₁ := by
  simp only [msrrMatrixAig_def, smul_mul_smul_comm, mul_comm (γ ^ (g₁ : ℕ)), msrrMatrixA_comm]

/-- A square matrix over a field whose `m`-th power (`m ≠ 0`) is a nonzero scalar multiple of the
identity is invertible. -/
theorem isUnit_of_pow_eq_smul_one {α F : Type*} [Field F] [Fintype α] [DecidableEq α]
    {M : Matrix α α F} {m : ℕ} (hm : m ≠ 0) {c : F} (hc : c ≠ 0)
    (hpow : M ^ m = c • (1 : Matrix α α F)) : IsUnit M := by
  refine (isUnit_pow_iff hm).mp ?_; rw [hpow]; refine ⟨⟨c • 1, c⁻¹ • 1, ?_, ?_⟩, rfl⟩
  · rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc, one_smul]
  · rw [smul_mul_smul_comm, mul_one, inv_mul_cancel₀ hc, one_smul]

/-- If two commuting square matrices `X, Y` over a field satisfy `X ^ m = c₁ • 1` and
`Y ^ m = c₂ • 1` for some `m > 0` and `c₁ ≠ c₂`, then `X - Y` is invertible. -/
theorem isUnit_sub_of_commute_of_pow_eq_smul_one {α F : Type*} [Field F]
    [Fintype α] [DecidableEq α] {X Y : Matrix α α F} (hcomm : X * Y = Y * X)
    {m : ℕ} (hm : 0 < m) {c₁ c₂ : F} (hc : c₁ ≠ c₂)
    (hX : X ^ m = c₁ • (1 : Matrix α α F)) (hY : Y ^ m = c₂ • (1 : Matrix α α F)) :
    IsUnit (X - Y) := by
  have hc_sub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
  have hcomm' : Commute X Y := hcomm
  let S : Matrix α α F := ∑ t ∈ Finset.range m, X ^ t * Y ^ (m - 1 - t)
  have hgeom : (X - Y) * S = X ^ m - Y ^ m := by
    have hgeom_k : ∀ k : ℕ, (X - Y) * (∑ t ∈ Finset.range (k + 1), X ^ t * Y ^ (k - t)) =
          X ^ (k + 1) - Y ^ (k + 1) := by
      intro k; induction k with
      | zero => rw [Finset.sum_range_one]; simp
      | succ k ih =>
        rw [Finset.sum_range_succ, mul_add]
        have hshift : (X - Y) * (∑ t ∈ Finset.range (k + 1), X ^ t * Y ^ (k + 1 - t)) =
              ((X - Y) * (∑ t ∈ Finset.range (k + 1), X ^ t * Y ^ (k - t))) * Y := by
          rw [mul_assoc, Finset.sum_mul]; congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hlt := Finset.mem_range.mp ht
          rw [show k + 1 - t = (k - t) + 1 by omega, pow_succ, mul_assoc]
        rw [hshift, ih, Nat.sub_self, pow_zero, mul_one, sub_mul, sub_mul, ← pow_succ,
          ← pow_succ', (hcomm'.pow_left (k + 1)).eq]; abel
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact hgeom_k k
  have hcomm_X : Commute X S := Commute.sum_right _ _ _ fun t _ ↦
    ((Commute.refl X).pow_right t).mul_right (hcomm'.pow_right _)
  have hcomm_Y : Commute Y S := Commute.sum_right _ _ _ fun t _ ↦
    (hcomm'.symm.pow_right t).mul_right ((Commute.refl Y).pow_right _)
  have hgeom_comm : S * (X - Y) = X ^ m - Y ^ m := by
    rw [← (hcomm_X.sub_left hcomm_Y).eq, hgeom]
  have hdiff : X ^ m - Y ^ m = (c₁ - c₂) • (1 : Matrix α α F) := by rw [hX, hY, ← sub_smul]
  refine ⟨⟨X - Y, (c₁ - c₂)⁻¹ • S, ?_, ?_⟩, rfl⟩
  · rw [mul_smul_comm, hgeom, hdiff, smul_smul, inv_mul_cancel₀ hc_sub, one_smul]
  · rw [smul_mul_assoc, hgeom_comm, hdiff, smul_smul, inv_mul_cancel₀ hc_sub, one_smul]

/-- When `ξ ≠ 0` over a field `F`, `msrrMatrixA ξ i` is invertible. -/
theorem isUnit_msrrMatrixA {F : Type*} [Field F] {n_bar s_bar : ℕ} [NeZero s_bar]
    {ξ : F} (hξ : ξ ≠ 0) (i : Fin n_bar) : IsUnit (msrrMatrixA (s_bar := s_bar) ξ i) :=
  isUnit_of_pow_eq_smul_one (NeZero.ne s_bar) (pow_ne_zero (i : ℕ) hξ) (msrrMatrixA_pow_s_bar ξ i)

/-- Pairwise differences `A_{i₁, g₁} - A_{i₂, g₂}` for `(i₁, g₁) ≠ (i₂, g₂)` are invertible. -/
theorem isUnit_sub_msrrMatrixAig {F : Type*} [Field F] {n_bar u s_bar : ℕ} [NeZero s_bar]
    {ξ γ : F} (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)))
    {p₁ p₂ : Fin n_bar × Fin u} (hne : p₁ ≠ p₂) :
    IsUnit (msrrMatrixAig (s_bar := s_bar) ξ γ p₁.1 p₁.2 -
      msrrMatrixAig (s_bar := s_bar) ξ γ p₂.1 p₂.2) := by
  rcases p₁ with ⟨i₁, g₁⟩; rcases p₂ with ⟨i₂, g₂⟩
  by_cases hi : i₁ = i₂
  · subst hi
    have hg : g₁ ≠ g₂ := fun hg ↦ hne (Prod.ext rfl hg)
    have hγ_ne : γ ^ (g₁ : ℕ) - γ ^ (g₂ : ℕ) ≠ 0 := sub_ne_zero.mpr fun h ↦ hg (hγ_inj h)
    have hsub : msrrMatrixAig (s_bar := s_bar) ξ γ i₁ g₁ - msrrMatrixAig ξ γ i₁ g₂ =
        (γ ^ (g₁ : ℕ) - γ ^ (g₂ : ℕ)) • msrrMatrixA ξ i₁ := by
      rw [msrrMatrixAig_def, msrrMatrixAig_def, ← sub_smul]
    rw [hsub]
    obtain ⟨uA, huA⟩ := isUnit_msrrMatrixA (s_bar := s_bar) hξ i₁
    refine ⟨⟨(γ ^ (g₁ : ℕ) - γ ^ (g₂ : ℕ)) • msrrMatrixA ξ i₁,
      (γ ^ (g₁ : ℕ) - γ ^ (g₂ : ℕ))⁻¹ • ↑uA⁻¹, ?_, ?_⟩, rfl⟩
    · rw [smul_mul_smul_comm, ← huA, Units.mul_inv, mul_inv_cancel₀ hγ_ne, one_smul]
    · rw [smul_mul_smul_comm, ← huA, Units.inv_mul, inv_mul_cancel₀ hγ_ne, one_smul]
  · have hu_pos : 0 < u := lt_of_le_of_lt (Nat.zero_le _) g₁.2
    exact isUnit_sub_of_commute_of_pow_eq_smul_one (msrrMatrixAig_comm ξ γ i₁ i₂ g₁ g₂)
      (Nat.mul_pos hu_pos (NeZero.pos s_bar)) (fun h ↦ hi (hξ_inj h))
      (msrrMatrixAig_pow_mul_s_bar ξ hγ_pow i₁ g₁) (msrrMatrixAig_pow_mul_s_bar ξ hγ_pow i₂ g₂)

/-- If `n_bar * u ≤ orderOf ξ` and `0 < u`, then `i ↦ ξ ^ ((i : ℕ) * u)` is injective. -/
theorem injective_pow_mul_fin_of_le_orderOf {M : Type*} [Monoid M] {ξ : M} {n_bar u : ℕ}
    (hu : 0 < u) (hord : n_bar * u ≤ orderOf ξ) :
    Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u)) := fun i₁ i₂ heq ↦
  Fin.ext <| Nat.eq_of_mul_eq_mul_right hu <| pow_injOn_Iio_orderOf
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i₁.2 hu) hord)
    (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i₂.2 hu) hord) heq

/-- If `ξ` is a primitive element of a finite field `F` and `u` divides `Fintype.card F - 1`,
then `ξ ^ ((Fintype.card F - 1) / u)` has multiplicative order `u`. -/
theorem orderOf_pow_card_sub_one_div_of_isPrimitiveRoot {F : Type*} [Field F] [Fintype F]
    {ξ : F} {u : ℕ} (hu_dvd : u ∣ Fintype.card F - 1)
    (hξ : IsPrimitiveRoot ξ (Fintype.card F - 1)) :
    orderOf (ξ ^ ((Fintype.card F - 1) / u)) = u := by
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  set q1 : ℕ := Fintype.card F - 1
  have hmul : (q1 / u) * u = q1 := Nat.div_mul_cancel hu_dvd
  have hd_ne : q1 / u ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; omega
  have hd_dvd : q1 / u ∣ q1 := ⟨u, hmul.symm⟩
  have hdiv : q1 / (q1 / u) = u := Nat.div_div_self hu_dvd (by omega)
  have hprim : IsPrimitiveRoot (ξ ^ (q1 / u)) u := by
    simpa only [hdiv] using hξ.pow_of_dvd hd_ne hd_dvd
  exact IsPrimitiveRoot.iff_orderOf.mp hprim

/-- Block parity-check matrix of the Section 2 MSRR array code. -/
def msrrParityMatrix {F : Type*} [Semiring F] {n_bar u s_bar r : ℕ} [NeZero s_bar] (ξ γ : F) :
    Matrix (Fin r × Subpacket n_bar s_bar) ((Fin n_bar × Fin u) × Subpacket n_bar s_bar) F :=
  Matrix.of fun p q ↦ (msrrMatrixAig ξ γ q.1.1 q.1.2 ^ (p.1 : ℕ)) p.2 q.2

/-- Defining equation for `msrrParityMatrix`. -/
theorem msrrParityMatrix_def {F : Type*} [Semiring F] {n_bar u s_bar r : ℕ} [NeZero s_bar]
    (ξ γ : F) :
    msrrParityMatrix (n_bar := n_bar) (u := u) (s_bar := s_bar) (r := r) ξ γ =
      Matrix.of fun p q ↦ (msrrMatrixAig ξ γ q.1.1 q.1.2 ^ (p.1 : ℕ)) p.2 q.2 := by rfl

/-- Entrywise evaluation of `msrrParityMatrix`. -/
@[simp, grind =]
theorem msrrParityMatrix_apply {F : Type*} [Semiring F]
    {n_bar u s_bar r : ℕ} [NeZero s_bar] (ξ γ : F) (p : Fin r × Subpacket n_bar s_bar)
    (q : (Fin n_bar × Fin u) × Subpacket n_bar s_bar) :
    msrrParityMatrix ξ γ p q = (msrrMatrixAig ξ γ q.1.1 q.1.2 ^ (p.1 : ℕ)) p.2 q.2 := by rfl

/-- The Section 2 MSRR linear array code `C`. -/
def msrrArrayCode {F : Type*} [Field F] (ξ γ : F) (n_bar u s_bar r : ℕ) [NeZero s_bar] :
    TauCeti.LinearArrayCode F (Fin n_bar × Fin u) (Subpacket n_bar s_bar) :=
  TauCeti.arrayCheckedBy
    (msrrParityMatrix (n_bar := n_bar) (u := u) (s_bar := s_bar) (r := r) ξ γ)

/-- Defining equation for `msrrArrayCode`. -/
theorem msrrArrayCode_def {F : Type*} [Field F] (ξ γ : F) (n_bar u s_bar r : ℕ) [NeZero s_bar] :
    msrrArrayCode ξ γ n_bar u s_bar r = TauCeti.arrayCheckedBy
      (msrrParityMatrix (n_bar := n_bar) (u := u) (s_bar := s_bar) (r := r) ξ γ) := by rfl

/-- Membership characterization for `msrrArrayCode`. -/
@[simp, grind =]
theorem mem_msrrArrayCode_iff {F : Type*} [Field F] {ξ γ : F}
    {n_bar u s_bar r : ℕ} [NeZero s_bar] {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F} :
    c ∈ msrrArrayCode ξ γ n_bar u s_bar r ↔
      ∀ t < r, ∑ i : Fin n_bar, ∑ g : Fin u, (msrrMatrixAig ξ γ i g ^ t) *ᵥ (c (i, g)) = 0 := by
  rw [msrrArrayCode_def, TauCeti.mem_arrayCheckedBy_iff]
  constructor
  · intro h t ht; ext j
    have h0 := congrFun h (⟨t, ht⟩, j)
    simp only [Matrix.mulVec, dotProduct, msrrParityMatrix_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply] at h0
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h0
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct] using h0
  · intro h; ext ⟨t, j⟩
    have h0 := congrFun (h t.1 t.2) j
    simp only [Matrix.mulVec, dotProduct, msrrParityMatrix_apply,
      TauCeti.arrayFlattenLinearEquiv_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    simpa [Finset.sum_apply, Matrix.mulVec, dotProduct] using h0

/-- Coordinate-wise parity-check equation of `msrrArrayCode`. -/
theorem msrrArrayCode_coord_sum_eq_zero {F : Type*} [Field F] {ξ γ : F}
    {n_bar u s_bar r : ℕ} [NeZero s_bar] {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r) {t : ℕ} (ht : t < r)
    (j : Subpacket n_bar s_bar) :
    ∑ i : Fin n_bar, ∑ g : Fin u, (γ ^ ((g : ℕ) * t)) * msrrCapLambda ξ i (j i) t *
        c (i, g) (subpacketUpdate j i (addModS (j i) t)) = 0 := by
  simpa [Finset.sum_apply, msrrMatrixAig_pow_mulVec_apply] using
    congrFun (mem_msrrArrayCode_iff.mp hc t ht) j

/-- Host-rack isolated coordinate-wise parity-check equation. -/
theorem msrrArrayCode_host_rack_coord_eq {F : Type*} [Field F] {ξ γ : F}
    {n_bar u s_bar r : ℕ} [NeZero s_bar] {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r)
    (i_star : Fin n_bar) {t : ℕ} (ht : t < r) (j : Subpacket n_bar s_bar) :
    msrrCapLambda ξ i_star (j i_star) t * (∑ g : Fin u, (γ ^ ((g : ℕ) * t)) *
          c (i_star, g) (subpacketUpdate j i_star (addModS (j i_star) t))) =
      - ∑ i : {i : Fin n_bar // i ≠ i_star}, msrrCapLambda ξ i.1 (j i.1) t *
          (∑ g : Fin u, (γ ^ ((g : ℕ) * t)) *
            c (i.1, g) (subpacketUpdate j i.1 (addModS (j i.1) t))) := by
  have hsum := msrrArrayCode_coord_sum_eq_zero hc ht j
  let term : Fin n_bar → F := fun i ↦ msrrCapLambda ξ i (j i) t *
    (∑ g : Fin u, (γ ^ ((g : ℕ) * t)) * c (i, g) (subpacketUpdate j i (addModS (j i) t)))
  have hterm : (∑ i : Fin n_bar, ∑ g : Fin u, (γ ^ ((g : ℕ) * t)) * msrrCapLambda ξ i (j i) t *
        c (i, g) (subpacketUpdate j i (addModS (j i) t))) = ∑ i : Fin n_bar, term i :=
    Finset.sum_congr rfl fun i _ ↦ by
      dsimp [term]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [hterm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)] at hsum
  have herase : (∑ i ∈ Finset.univ.erase i_star, term i) =
      ∑ i : {i : Fin n_bar // i ≠ i_star}, term i.1 :=
    Finset.sum_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun i _ ↦ ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩) (fun _ _ ↦ rfl)
  rw [herase] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Host-rack mode parity-check equation at `t = w * u + m`. -/
theorem msrrArrayCode_host_rack_mode_eq {F : Type*} [Field F] {ξ γ : F}
    {n_bar u s_bar r : ℕ} [NeZero s_bar] (hγ : γ ^ u = 1)
    {c : Fin n_bar × Fin u → Subpacket n_bar s_bar → F}
    (hc : c ∈ msrrArrayCode ξ γ n_bar u s_bar r)
    (i_star : Fin n_bar) {w m : ℕ} (ht : w * u + m < r) (j : Subpacket n_bar s_bar) :
    msrrCapLambda ξ i_star (j i_star) (w * u + m) * (∑ g : Fin u, (γ ^ ((g : ℕ) * m)) *
          c (i_star, g) (subpacketUpdate j i_star (addModS (j i_star) (w * u + m)))) =
      - ∑ i : {i : Fin n_bar // i ≠ i_star}, msrrCapLambda ξ i.1 (j i.1) (w * u + m) *
          (∑ g : Fin u, (γ ^ ((g : ℕ) * m)) *
            c (i.1, g) (subpacketUpdate j i.1 (addModS (j i.1) (w * u + m)))) := by
  have hpow : ∀ g : Fin u, γ ^ ((g : ℕ) * (w * u + m)) = γ ^ ((g : ℕ) * m) := fun g ↦ by
    calc γ ^ ((g : ℕ) * (w * u + m)) = (γ ^ u) ^ ((g : ℕ) * w) * γ ^ ((g : ℕ) * m) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
      _ = γ ^ ((g : ℕ) * m) := by rw [hγ, one_pow, one_mul]
  simpa only [hpow] using msrrArrayCode_host_rack_coord_eq hc i_star ht j

/-! ### 3. MDS property of `msrrArrayCode` (Proposition 2.1) -/

/-- **Proposition 2.1 (MDS Property of `msrrArrayCode`)**: when `k ≤ n_bar * u`,
`r = n_bar * u - k`, `ξ ≠ 0`, `γ ^ u = 1`, `g ↦ γ ^ (g : ℕ)` is injective on `Fin u`, and
`i ↦ ξ ^ ((i : ℕ) * u)` is injective on `Fin n_bar`, `msrrArrayCode ξ γ n_bar u s_bar r` is an
`(n_bar * u, k)` MDS array code. -/
theorem isMDSArrayCode_msrrArrayCode {F : Type*} [Field F] {n_bar u s_bar k r : ℕ} [NeZero s_bar]
    {ξ γ : F} (hk : k ≤ n_bar * u) (hr : r = n_bar * u - k) (hξ : ξ ≠ 0) (hγ_pow : γ ^ u = 1)
    (hγ_inj : Function.Injective (fun g : Fin u ↦ γ ^ (g : ℕ)))
    (hξ_inj : Function.Injective (fun i : Fin n_bar ↦ ξ ^ ((i : ℕ) * u))) :
    TauCeti.IsMDSArrayCode (msrrArrayCode ξ γ n_bar u s_bar r) k := by
  classical
  have hcard_nu : Fintype.card (Fin n_bar × Fin u) = n_bar * u := by simp
  rw [msrrArrayCode_def]
  refine (TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective
    (msrrParityMatrix (n_bar := n_bar) (u := u) (s_bar := s_bar) (r := r) ξ γ) k
    (by simpa [hcard_nu] using hk) (by simp [hcard_nu, hr])).mpr ?_
  intro Fset hF
  rw [injective_iff_map_eq_zero]; intro x hx
  let M : Fin n_bar × Fin u → Matrix (Subpacket n_bar s_bar) (Subpacket n_bar s_bar) F :=
    fun p ↦ msrrMatrixAig ξ γ p.1 p.2
  let v : Fin n_bar × Fin u → (Subpacket n_bar s_bar → F) :=
    fun p j ↦ if hp : p ∈ Fset then x (⟨p, hp⟩, j) else 0
  have hF_r : Fset.card = r := by rw [hF, hcard_nu, hr]
  have hsum : ∀ t < Fset.card, ∑ p ∈ Fset, (M p ^ t) *ᵥ (v p) = 0 := by
    intro t ht; ext j
    have h0 := congrFun hx (⟨t, hF_r ▸ ht⟩, j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      msrrParityMatrix_apply, Pi.zero_apply] at h0
    rw [Fintype.sum_prod_type] at h0
    rw [Finset.sum_apply, ← Finset.sum_coe_sort Fset]
    simpa [M, v, Matrix.mulVec, dotProduct] using h0
  have hv0 := eq_zero_of_commute_of_isUnit_sub_of_sum_pow_mulVec_eq_zero Fset M v
    (fun p₁ _ p₂ _ ↦ msrrMatrixAig_comm ξ γ p₁.1 p₂.1 p₁.2 p₂.2)
    (fun p₁ _ p₂ _ hne ↦ isUnit_sub_msrrMatrixAig hξ hγ_pow hγ_inj hξ_inj hne) hsum
  ext ⟨⟨p, hp⟩, j⟩
  simpa [v, hp] using congrFun (hv0 p hp) j

/-- Multiplicative-order corollary of Proposition 2.1: when `orderOf γ = u`,
`n_bar * u ≤ orderOf ξ`, and `ξ ≠ 0`, `msrrArrayCode ξ γ n_bar u s_bar r` is an `(n_bar * u, k)`
MDS array code. -/
theorem isMDSArrayCode_msrrArrayCode_of_orderOf {F : Type*} [Field F]
    {n_bar u s_bar k r : ℕ} [NeZero s_bar] {ξ γ : F}
    (hu : 0 < u) (hk : k ≤ n_bar * u) (hr : r = n_bar * u - k)
    (hξ : ξ ≠ 0) (hγ_ord : orderOf γ = u) (hξ_ord : n_bar * u ≤ orderOf ξ) :
    TauCeti.IsMDSArrayCode (msrrArrayCode ξ γ n_bar u s_bar r) k :=
  isMDSArrayCode_msrrArrayCode hk hr hξ (hγ_ord ▸ pow_orderOf_eq_one γ)
    (injective_pow_fin_of_orderOf_eq hγ_ord) (injective_pow_mul_fin_of_le_orderOf hu hξ_ord)

/-- Finite-field primitive-element corollary of Proposition 2.1: over a finite field `F` with
`n_bar * u < Fintype.card F`, a primitive element `ξ` (`IsPrimitiveRoot ξ (Fintype.card F - 1)`),
and an element `γ` of multiplicative order `u > 0`, `msrrArrayCode ξ γ n_bar u s_bar r` is an
`(n_bar * u, k)` MDS array code. -/
theorem isMDSArrayCode_msrrArrayCode_of_isPrimitiveRoot {F : Type*} [Field F] [Fintype F]
    {n_bar u s_bar k r : ℕ} [NeZero s_bar] {ξ γ : F}
    (hu : 0 < u) (hk : k ≤ n_bar * u) (hr : r = n_bar * u - k)
    (hn : n_bar * u < Fintype.card F)
    (hξ : IsPrimitiveRoot ξ (Fintype.card F - 1)) (hγ_ord : orderOf γ = u) :
    TauCeti.IsMDSArrayCode (msrrArrayCode ξ γ n_bar u s_bar r) k := by
  have hcard : 1 < Fintype.card F := Fintype.one_lt_card
  have hξ_ne : ξ ≠ 0 := (hξ.isUnit (by omega)).ne_zero
  have hξ_ord : orderOf ξ = Fintype.card F - 1 := IsPrimitiveRoot.iff_orderOf.mp hξ
  exact isMDSArrayCode_msrrArrayCode_of_orderOf hu hk hr hξ_ne hγ_ord (by omega)

end Papers.arxiv_2109_08302
