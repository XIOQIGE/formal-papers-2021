module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Artamonov, Sucheta Chakrabarti,
   Sharwan K. Tiwari, V. T. Markov, "Algebraic Properties of Subquasigroups and Construction of
   Cryptographically Suitable Finite Quasigroups", arXiv:2112.05516v1,
   https://arxiv.org/abs/2112.05516v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Subquasigroup
public import PaperLib.Algebra.Universal.MaltsevCompleteness
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Subring
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite-Field Power-Affine Quasigroups, Isotopy, and Polynomial Completeness

Formalization of Section 4 (`\label{s3}`, Part 1) of Artamonov--Chakrabarti--Tiwari--Markov
(`arXiv:2112.05516`): `PowerMulQ` (`x * y = α x ^ m + β y ^ d + c`), isotopy to `(m = d = 1)`,
sharp affine characterization (`IsTQuasigroup`), `2`-transitivity, simplicity (`IsSimple`), and
polynomial completeness (`IsPolynomiallyComplete`).

## Source correspondence (`arXiv:2112.05516`, Section 4, lines 689–829)

- `\eqref{qsq}` & lines 700–710: `PowerMulQ`, `PowerMulQ.toQuasigroup`,
  `PowerMulQ.isotopic_one_one`, `PowerMulQ.isTQuasigroup_one_one`.
- `\label{sqpc4}`: `PowerMulQ.isTQuasigroup_imp_pow_p_both`,
  `PowerMulQ.isTQuasigroup_imp_pow_p_mul`, `PowerMulQ.isTQuasigroup_iff`,
  `PowerMulQ.isTQuasigroup_iff_of_d_pow_p`, `PowerMulQ.isTQuasigroup_iff_of_d_eq_one`.
- `\label{sqpc}`: `PowerMulQ.isMultiplyPretransitive_two_of_pow_transitive`,
  `PowerMulQ.isSimple_of_pow_transitive`, `PowerMulQ.isSimple_of_d_eq_one`.
- `\label{csq1}`: `PowerMulQ.isSimple_of_not_pow_p_mul`, `PowerMulQ.isPolynomiallyComplete`,
  `PowerMulQ.isPolynomiallyComplete_of_d_eq_one`.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_05516

section ModularHelpers

/-- Positive modular inverse of `m` modulo `n` (returning `1` when `n ≤ 1`). -/
def invExp (m n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else ((Nat.gcdA m n % (n : ℤ) + n) % n).toNat

private lemma invExp_mod_eq {m n : ℕ} (hcop : Nat.Coprime m n) (hn : 1 < n) :
    ((m : ℤ) * (invExp m n : ℤ)) % (n : ℤ) = 1 := by
  have hnot : ¬ (n ≤ 1) := by omega
  simp only [invExp, hnot, ↓reduceIte]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hgcd := hcop.gcd_eq_one ▸ Nat.gcd_eq_gcd_ab m n
  calc ((m : ℤ) * ((Nat.gcdA m n % (n : ℤ) + n) % n)) % n
      = ((m : ℤ) * Nat.gcdA m n) % n := by
        rw [Int.mul_emod]; simp only [Int.emod_emod, Int.add_emod, Int.emod_self, add_zero,
          ← Int.mul_emod]
    _ = ((m : ℤ) * Nat.gcdA m n + n * Nat.gcdB m n) % n := by
        rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod]
    _ = 1 := by rw [← hgcd]; exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast hn)

private lemma invExp_pos {m n : ℕ} (hcop : Nat.Coprime m n) : 0 < invExp m n := by
  by_cases h1 : n ≤ 1
  · simp [invExp, h1]
  · have hm := invExp_mod_eq hcop (by omega)
    by_contra h0; rw [show invExp m n = 0 by omega] at hm; norm_num at hm

private lemma mul_invExp_modEq {m n : ℕ} (hcop : Nat.Coprime m n) (hn : 0 < n) :
    m * invExp m n ≡ 1 [MOD n] := by
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := (by omega); subst hn1; exact Nat.modEq_one
  · have hm := invExp_mod_eq hcop (by omega)
    change (m * invExp m n) % n = 1 % n; rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
    exact Int.ofNat.inj (by push_cast; exact hm)

private lemma pow_eq_pow_of_modEq {K : Type*} [Field K] [Fintype K]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hmod : a ≡ b [MOD Fintype.card K - 1]) (x : K) :
    x ^ a = x ^ b := by
  by_cases hx : x = 0
  · subst hx; rw [zero_pow ha.ne', zero_pow hb.ne']
  · have hpow : ∀ e : ℕ, x ^ e = x ^ (e % (Fintype.card K - 1)) := fun e ↦ by
      conv_lhs => rw [← Nat.div_add_mod e (Fintype.card K - 1)]
      rw [pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow, one_mul]
    rw [hpow a, hpow b, hmod]

private lemma pow_invExp_self {K : Type*} [Field K] [Fintype K]
    {m : ℕ} (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1)) (x : K) :
    (x ^ invExp m (Fintype.card K - 1)) ^ m = x := by
  rw [← pow_mul, mul_comm]; simpa using pow_eq_pow_of_modEq (Nat.mul_pos hm0 (invExp_pos hm))
    Nat.one_pos (mul_invExp_modEq hm (Nat.sub_pos_of_lt Fintype.one_lt_card)) x

private lemma invExp_pow_self {K : Type*} [Field K] [Fintype K]
    {m : ℕ} (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1)) (x : K) :
    (x ^ m) ^ invExp m (Fintype.card K - 1) = x := by
  rw [← pow_mul]; simpa using pow_eq_pow_of_modEq (Nat.mul_pos hm0 (invExp_pos hm)) Nat.one_pos
    (mul_invExp_modEq hm (Nat.sub_pos_of_lt Fintype.one_lt_card)) x

private lemma prime_of_charP_finite {K : Type*} [Field K] [Finite K]
    (p : ℕ) [CharP K p] : Nat.Prime p := by
  rcases CharP.char_is_prime_or_zero K p with hp | rfl
  · exact hp
  · have : CharZero K := CharP.charP_to_charZero K
    exact absurd ‹Finite K› (not_finite_iff_infinite.mpr
      (Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective))

/-- A generator of `Kˣ` differs from `1` whenever `2 < |K|`. -/
theorem gen_ne_one {K : Type*} [Field K] [Fintype K] (hq2 : 2 < Fintype.card K)
    {β : K} (hβ : β ≠ 0) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) : β ≠ 1 := by
  classical
  have hord : orderOf (Units.mk0 β hβ) = Fintype.card K - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hβ_gen, Nat.card_eq_fintype_card, Fintype.card_units]
  intro h1; have hu1 : Units.mk0 β hβ = 1 := Units.ext h1; rw [hu1, orderOf_one] at hord; omega

/-- If `β` generates `Kˣ` and `2 < |K|`, then `1 - β ≠ 0`. -/
theorem one_sub_gen_ne_zero {K : Type*} [Field K] [Fintype K] (hq2 : 2 < Fintype.card K)
    {β : K} (hβ : β ≠ 0) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) : 1 - β ≠ 0 :=
  sub_ne_zero.mpr (gen_ne_one hq2 hβ hβ_gen).symm
end ModularHelpers

/-! ### Power-Affine Quasigroups over Finite Fields -/

/-- Carrier for `x * y = α * x ^ m + β * y ^ d + c` over `K`. -/
@[ext] structure PowerMulQ (K : Type*) (α β c : K) (m d : ℕ) where
  /-- Underlying element of `K`. -/
  val : K

namespace PowerMulQ
section Carrier
variable {K : Type*} {α β c : K} {m d : ℕ}

/-- Embed `K` into `PowerMulQ K α β c m d`. -/
def of (x : K) : PowerMulQ K α β c m d := ⟨x⟩
@[simp, grind =] theorem val_of (x : K) :
    (of (α := α) (β := β) (c := c) (m := m) (d := d) x).val = x := rfl
@[simp, grind =] theorem of_val (x : PowerMulQ K α β c m d) : of x.val = x := rfl

variable (K α β c m d) in
/-- Canonical bijection `PowerMulQ K α β c m d ≃ K`. -/
def equiv : PowerMulQ K α β c m d ≃ K where
  toFun x := x.val; invFun x := of x; left_inv _ := rfl; right_inv _ := rfl
@[simp, grind =] theorem equiv_apply (x : PowerMulQ K α β c m d) :
    equiv K α β c m d x = x.val := rfl
@[simp, grind =] theorem equiv_symm_apply (x : K) : (equiv K α β c m d).symm x = of x := rfl

instance instInhabited [Inhabited K] : Inhabited (PowerMulQ K α β c m d) := ⟨of default⟩
instance instNontrivial [Nontrivial K] : Nontrivial (PowerMulQ K α β c m d) :=
  (equiv K α β c m d).symm.injective.nontrivial
instance instFinite [Finite K] : Finite (PowerMulQ K α β c m d) :=
  Finite.of_equiv K (equiv K α β c m d).symm
instance instFintype [Fintype K] : Fintype (PowerMulQ K α β c m d) :=
  Fintype.ofEquiv K (equiv K α β c m d).symm
instance instDecidableEq [DecidableEq K] : DecidableEq (PowerMulQ K α β c m d) :=
  (equiv K α β c m d).decidableEq
instance instCountable [Countable K] : Countable (PowerMulQ K α β c m d) :=
  Function.Injective.countable (equiv K α β c m d).injective
@[simp] theorem card_powerMulQ [Fintype K] :
    Fintype.card (PowerMulQ K α β c m d) = Fintype.card K := Fintype.card_congr (equiv K α β c m d)

/-- Multiplication `x * y = α * x ^ m + β * y ^ d + c` on `PowerMulQ K α β c m d`. -/
instance instMul [Semiring K] : Mul (PowerMulQ K α β c m d) where
  mul x y := ⟨α * x.val ^ m + β * y.val ^ d + c⟩
@[simp, grind =] theorem val_mul [Semiring K] (x y : PowerMulQ K α β c m d) :
    (x * y).val = α * x.val ^ m + β * y.val ^ d + c := rfl

/-- The `(m = 1, d = 1)` instance `PowerMulQ K α β c 1 1` is affine whenever `α ≠ 0` and `β ≠ 0`. -/
theorem isTQuasigroup_one_one [Field K] (hα : α ≠ 0) (hβ : β ≠ 0) :
    Quasigroup.IsTQuasigroup (PowerMulQ K α β c 1 1) := by
  let e := equiv K α β c 1 1
  let grp : AddCommGroup (PowerMulQ K α β c 1 1) := e.addCommGroup
  let _ := grp
  let scale : ∀ u : K, u ≠ 0 → K ≃+ K := fun u hu ↦
    { toFun := fun x ↦ u * x
      invFun := fun x ↦ u⁻¹ * x
      left_inv := fun x ↦ by simp [hu]
      right_inv := fun x ↦ by simp [hu]
      map_add' := fun x y ↦ by ring }
  let lift : K ≃+ K →
      @AddEquiv (PowerMulQ K α β c 1 1) (PowerMulQ K α β c 1 1) grp.toAdd grp.toAdd :=
    fun φ0 ↦ ⟨(e.trans φ0.toEquiv).trans e.symm, fun x y ↦ PowerMulQ.ext (φ0.map_add x.val y.val)⟩
  refine ⟨grp, lift (scale α hα), lift (scale β hβ), of c, fun x y ↦ PowerMulQ.ext ?_⟩
  change α * x.val ^ 1 + β * y.val ^ 1 + c = α * x.val + β * y.val + c
  simp only [pow_one]
end Carrier

section FieldHelpers

private lemma add_of_scale_shift_pow {K : Type*} [Field K] {e₀ α : K} {k : ℕ}
    (hα : α ≠ 0) (hk0 : 0 < k)
    (hstep : ∀ x y : K, e₀ + α * ((x + y - e₀) ^ k - e₀ ^ k) =
      (e₀ + α * (x ^ k - e₀ ^ k)) + (e₀ + α * (y ^ k - e₀ ^ k)) - e₀) :
    ∀ u v : K, (u + v) ^ k = u ^ k + v ^ k := by
  have hsub : ∀ x y : K, (x + y - e₀) ^ k = x ^ k + y ^ k - e₀ ^ k := fun x y ↦
    sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hstep x y)).resolve_left hα)
  have hshift : ∀ v : K, (v + e₀) ^ k = v ^ k + e₀ ^ k := fun v ↦ by
    have hs := hsub 0 (v + e₀)
    rw [show 0 + (v + e₀) - e₀ = v by ring, zero_pow hk0.ne', zero_add] at hs
    exact eq_add_of_sub_eq hs.symm
  intro u v; have hs := hsub (u + e₀) (v + e₀)
  rw [show u + e₀ + (v + e₀) - e₀ = u + v + e₀ by ring, hshift (u + v), hshift u, hshift v] at hs
  linear_combination hs

private lemma pow_one_transitive_of_zpowers {K : Type*} [Field K] [Finite K] {β : K} (hβ : β ≠ 0)
    (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    ∀ y z : Kˣ, ∃ k : ℕ, ((fun u : Kˣ ↦ Units.mk0 β hβ * u ^ 1)^[k]) y = z := fun y z ↦ by
  obtain ⟨k, hk⟩ := (isOfFinOrder_of_finite (Units.mk0 β hβ)).mem_powers_iff_mem_zpowers.mpr
    (by rw [hβ_gen]; trivial : z * y⁻¹ ∈ Subgroup.zpowers (Units.mk0 β hβ))
  dsimp only at hk
  have hiter : ∀ (n : ℕ) (w : Kˣ),
      ((fun u : Kˣ ↦ Units.mk0 β hβ * u ^ 1)^[n]) w = Units.mk0 β hβ ^ n * w := fun n w ↦ by
    induction n generalizing w with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', pow_one, ih, pow_succ', mul_assoc]
  exact ⟨k, by rw [hiter, hk, mul_assoc, inv_mul_cancel, mul_one]⟩

end FieldHelpers

section QuasigroupStruct
variable {K : Type*} [Field K] [Fintype K] {α β c : K} {m d : ℕ}

/-- Explicit `Quasigroup` instance on `PowerMulQ K α β c m d`. -/
@[instance_reducible]
def toQuasigroup (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1)) :
    Quasigroup (PowerMulQ K α β c m d) where
  toMul := instMul
  ldiv x z := ⟨(β⁻¹ * (z.val - α * x.val ^ m - c)) ^ invExp d (Fintype.card K - 1)⟩
  rdiv z y := ⟨(α⁻¹ * (z.val - β * y.val ^ d - c)) ^ invExp m (Fintype.card K - 1)⟩
  mul_ldiv_cancel x z := PowerMulQ.ext <| by
    change α * x.val ^ m + β * ((β⁻¹ * (z.val - α * x.val ^ m - c)) ^
      invExp d (Fintype.card K - 1)) ^ d + c = z.val
    rw [pow_invExp_self hd0 hd]; field_simp [hβ]; ring
  ldiv_mul_cancel x y := PowerMulQ.ext <| by
    change (β⁻¹ * ((α * x.val ^ m + β * y.val ^ d + c) - α * x.val ^ m - c)) ^
      invExp d (Fintype.card K - 1) = y.val
    rw [show α * x.val ^ m + β * y.val ^ d + c - α * x.val ^ m - c = β * y.val ^ d by ring,
      ← mul_assoc, inv_mul_cancel₀ hβ, one_mul, invExp_pow_self hd0 hd]
  rdiv_mul_cancel z y := PowerMulQ.ext <| by
    change α * ((α⁻¹ * (z.val - β * y.val ^ d - c)) ^
      invExp m (Fintype.card K - 1)) ^ m + β * y.val ^ d + c = z.val
    rw [pow_invExp_self hm0 hm]; field_simp [hα]; ring
  mul_rdiv_cancel x y := PowerMulQ.ext <| by
    change (α⁻¹ * ((α * x.val ^ m + β * y.val ^ d + c) - β * y.val ^ d - c)) ^
      invExp m (Fintype.card K - 1) = x.val
    rw [show α * x.val ^ m + β * y.val ^ d + c - β * y.val ^ d - c = α * x.val ^ m by ring,
      ← mul_assoc, inv_mul_cancel₀ hα, one_mul, invExp_pow_self hm0 hm]

@[simp, grind =] theorem val_ldiv (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (x z : PowerMulQ K α β c m d) :
    (@Quasigroup.ldiv _ (toQuasigroup hα hβ hm0 hd0 hm hd) x z).val =
      (β⁻¹ * (z.val - α * x.val ^ m - c)) ^ invExp d (Fintype.card K - 1) := rfl
@[simp, grind =] theorem val_rdiv (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (z y : PowerMulQ K α β c m d) :
    (@Quasigroup.rdiv _ (toQuasigroup hα hβ hm0 hd0 hm hd) z y).val =
      (α⁻¹ * (z.val - β * y.val ^ d - c)) ^ invExp m (Fintype.card K - 1) := rfl

/-- Canonical `Quasigroup` instance on `PowerMulQ K (1 - β) β c m 1` for a generator `β`. -/
@[instance_reducible]
def cryptoQuasigroup (hq2 : 2 < Fintype.card K) (hβ : β ≠ 0) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    Quasigroup (PowerMulQ K (1 - β) β c m 1) :=
  toQuasigroup (one_sub_gen_ne_zero hq2 hβ hβ_gen) hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)

/-! ### Isotopy to the Affine Base Case `(m = d = 1)` -/

/-- Explicit isotopism from `PowerMulQ K α β c m d` to `PowerMulQ K α β c 1 1`. -/
def isotopism_one_one (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1)) :
    @Quasigroup.Isotopism (PowerMulQ K α β c m d) (PowerMulQ K α β c 1 1)
      (toQuasigroup hα hβ hm0 hd0 hm hd) (toQuasigroup hα hβ Nat.one_pos Nat.one_pos
        (Nat.coprime_one_left _) (Nat.coprime_one_left _)) :=
  @Quasigroup.Isotopism.mk (PowerMulQ K α β c m d) (PowerMulQ K α β c 1 1)
    (toQuasigroup hα hβ hm0 hd0 hm hd) (toQuasigroup hα hβ Nat.one_pos Nat.one_pos
      (Nat.coprime_one_left _) (Nat.coprime_one_left _))
    ⟨fun x ↦ ⟨x.val ^ m⟩, fun x ↦ ⟨x.val ^ invExp m (Fintype.card K - 1)⟩,
      fun x ↦ by exact PowerMulQ.ext (invExp_pow_self hm0 hm x.val),
      fun x ↦ by exact PowerMulQ.ext (pow_invExp_self hm0 hm x.val)⟩
    ⟨fun y ↦ ⟨y.val ^ d⟩, fun y ↦ ⟨y.val ^ invExp d (Fintype.card K - 1)⟩,
      fun y ↦ by exact PowerMulQ.ext (invExp_pow_self hd0 hd y.val),
      fun y ↦ by exact PowerMulQ.ext (pow_invExp_self hd0 hd y.val)⟩
    ⟨fun z ↦ ⟨z.val⟩, fun z ↦ ⟨z.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    (fun x y ↦ PowerMulQ.ext <| by change α * x.val ^ m + β * y.val ^ d + c =
      α * (x.val ^ m) ^ 1 + β * (y.val ^ d) ^ 1 + c; simp only [pow_one])

/-- `PowerMulQ K α β c m d` is isotopic to the affine quasigroup `PowerMulQ K α β c 1 1`. -/
theorem isotopic_one_one (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1)) :
    @Quasigroup.Isotopic (PowerMulQ K α β c m d) (PowerMulQ K α β c 1 1)
      (toQuasigroup hα hβ hm0 hd0 hm hd) (toQuasigroup hα hβ Nat.one_pos Nat.one_pos
        (Nat.coprime_one_left _) (Nat.coprime_one_left _)) :=
  ⟨isotopism_one_one hα hβ hm0 hd0 hm hd⟩

/-! ### Characterization of Affineness (`IsTQuasigroup`) -/

private lemma addPow_eq_add_pow_imp_exists_pow (p r : ℕ) [CharP K p]
    (hq : Fintype.card K = p ^ r) :
    ∀ k : ℕ, 0 < k → k < Fintype.card K →
      (∀ x y : K, (x + y) ^ k = x ^ k + y ^ k) → ∃ l < r, k = p ^ l := by
  classical
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk0 hklt hadd; have hp := prime_of_charP_finite (K := K) p
    let _ : Fact p.Prime := ⟨hp⟩
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [pow_zero] at hq; exact absurd hq (Fintype.one_lt_card (α := K)).ne'
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | hk1
    · exact ⟨0, hr, by simp⟩
    · let P : K[X] := (Polynomial.X + 1) ^ k - Polynomial.X ^ k - 1
      have hP_deg : P.natDegree ≤ k := by
        have hd1 : (Polynomial.X + (1 : K[X])).natDegree = 1 := by
          rw [← Polynomial.C_1]; exact Polynomial.natDegree_X_add_C 1
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le
          ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_pow_le).trans
            (by rw [hd1, mul_one])) (Polynomial.natDegree_X_pow_le k))) (by simp))
      have hP_zero : P = 0 := by_contra fun hne ↦ by
        have hcard : Fintype.card K ≤ P.natDegree := (Finset.card_le_card fun x _ ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (by simp [P, hadd x 1]))).trans
          ((Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P))
        omega
      have hc1 : (1 : K[X]).coeff (k - 1) = 0 := by
        rw [← Polynomial.C_1, Polynomial.coeff_C, ite_eq_right (by omega)]
      have hcadd : ((Polynomial.X + 1 : K[X]) ^ k).coeff (k - 1) = (k : K) := by
        rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
        simp only [one_pow, one_mul, ← Polynomial.C_eq_natCast, Polynomial.lcoeff_apply,
          mul_comm (Polynomial.X ^ _), Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (by omega)),
          Nat.choose_symm (by omega), Nat.choose_one_right]
      have hk_zero : (k : K) = 0 := by
        have h0 := congrArg (fun q : K[X] ↦ q.coeff (k - 1)) hP_zero
        simp only [P, Polynomial.coeff_sub, Polynomial.coeff_zero, hcadd, Polynomial.coeff_X_pow,
          ite_eq_right (by omega : k - 1 ≠ k), hc1, sub_zero] at h0; exact h0
      obtain ⟨k', rfl⟩ := (CharP.cast_eq_zero_iff K p k).mp hk_zero
      have hk'0 : 0 < k' := by
        by_contra h0; have hk'z : k' = 0 := (by omega); rw [hk'z, mul_zero] at hk0; omega
      have hk'lt : k' < p * k' := by nlinarith [hp.one_lt]
      have hsurj := Finite.injective_iff_surjective.mp (frobenius K p).injective
      obtain ⟨l', _, hl'eq⟩ := ih k' hk'lt hk'0 (hk'lt.trans hklt) fun u v ↦ by
        obtain ⟨a, ha⟩ := hsurj u; obtain ⟨b, hb⟩ := hsurj v; rw [frobenius_def] at ha hb
        have hchar : (a + b) ^ p = a ^ p + b ^ p := add_pow_char (R := K) (p := p) a b
        calc (u + v) ^ k' = ((a + b) ^ p) ^ k' := by rw [← ha, ← hb, hchar]
          _ = a ^ (p * k') + b ^ (p * k') := by rw [← pow_mul, hadd a b]
          _ = u ^ k' + v ^ k' := by rw [pow_mul, pow_mul, ha, hb]
      have hl'1 : l' + 1 < r := by_contra fun hge ↦ by
        have hreq : l' + 1 = r := (by omega)
        rw [hl'eq, ← pow_succ', hreq, ← hq] at hklt; exact lt_irrefl _ hklt
      exact ⟨l' + 1, hl'1, by rw [hl'eq, pow_succ']⟩

private lemma addPow_coprime_imp_exists_pow (p r : ℕ) [CharP K p]
    (hq : Fintype.card K = p ^ r) {k : ℕ} (hk0 : 0 < k)
    (hkcop : Nat.Coprime k (Fintype.card K - 1))
    (hadd : ∀ x y : K, (x + y) ^ k = x ^ k + y ^ k) :
    ∃ l < r, k ≡ p ^ l [MOD Fintype.card K - 1] := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero] at hq; exact absurd hq (Fintype.one_lt_card (α := K)).ne'
  by_cases hq2 : Fintype.card K = 2
  · rw [hq2]; exact ⟨0, hr, Nat.modEq_one⟩
  · have hqgt2 : 2 < Fintype.card K := by have := Fintype.one_lt_card (α := K); omega
    let k₀ : ℕ := k % (Fintype.card K - 1)
    have hk₀_ne : k₀ ≠ 0 := fun h0 ↦ by
      have h1 : Fintype.card K - 1 ∣ 1 := by
        (conv_rhs => rw [← hkcop.gcd_eq_one])
        exact Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      have := Nat.le_of_dvd Nat.one_pos h1; omega
    have hk₀_pos : 0 < k₀ := Nat.pos_of_ne_zero hk₀_ne
    have hk₀_mod : k ≡ k₀ [MOD Fintype.card K - 1] := (Nat.mod_modEq k _).symm
    obtain ⟨l, hl, hkl⟩ := addPow_eq_add_pow_imp_exists_pow p r hq k₀ hk₀_pos
      ((Nat.mod_lt k (by omega)).trans (by omega)) fun x y ↦ by
        simp only [pow_eq_pow_of_modEq hk₀_pos hk0 hk₀_mod.symm]; exact hadd x y
    exact ⟨l, hl, hk₀_mod.trans (hkl ▸ Nat.ModEq.refl _)⟩

/-- Necessity direction of the affine characterization: if `PowerMulQ K α β c m d` is a
T-quasigroup, then both `m` and `d` are congruent to powers of `p` modulo `|K| - 1`. -/
theorem isTQuasigroup_imp_pow_p_both (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (hT : Quasigroup.IsTQuasigroup (PowerMulQ K α β c m d)) :
    (∃ l₁ < r, m ≡ p ^ l₁ [MOD Fintype.card K - 1]) ∧
      (∃ l₂ < r, d ≡ p ^ l₂ [MOD Fintype.card K - 1]) := by
  obtain ⟨grp, ξ, ζ, a₀, haff⟩ := hT; let _ : AddCommGroup (PowerMulQ K α β c m d) := grp
  let Q := toQuasigroup (c := c) hα hβ hm0 hd0 hm hd
  rw [Quasigroup.isAffineOp_iff] at haff; let e : PowerMulQ K α β c m d := 0
  have hmul_ldiv : ∀ u y : PowerMulQ K α β c m d,
      (u * @Quasigroup.ldiv _ Q e y).val = y.val + α * (u.val ^ m - e.val ^ m) := fun u y ↦ by
    have heq : α * e.val ^ m + β * (@Quasigroup.ldiv _ Q e y).val ^ d + c = y.val :=
      congrArg PowerMulQ.val (@Quasigroup.mul_ldiv_cancel _ Q e y)
    rw [val_mul]; linear_combination heq
  have hrdiv_mul : ∀ v x : PowerMulQ K α β c m d,
      (@Quasigroup.rdiv _ Q x e * v).val = x.val + β * (v.val ^ d - e.val ^ d) := fun v x ↦ by
    have heq : α * (@Quasigroup.rdiv _ Q x e).val ^ m + β * e.val ^ d + c = x.val :=
      congrArg PowerMulQ.val (@Quasigroup.rdiv_mul_cancel _ Q x e)
    rw [val_mul]; linear_combination heq
  have haff_ldiv : ∀ u y, u * @Quasigroup.ldiv _ Q e y = y + ξ u := fun u y ↦ by
    have heq := @Quasigroup.mul_ldiv_cancel _ Q e y
    rw [haff, map_zero, zero_add] at heq; rw [haff, add_assoc, heq, add_comm]
  have haff_rdiv : ∀ v x, @Quasigroup.rdiv _ Q x e * v = x + ζ v := fun v x ↦ by
    have heq := @Quasigroup.rdiv_mul_cancel _ Q x e
    rw [haff, map_zero, add_zero] at heq; rw [haff, add_right_comm, heq]
  have hξ_val : ∀ u, (ξ u).val = e.val + α * (u.val ^ m - e.val ^ m) := fun u ↦ by
    have h1 := congrArg PowerMulQ.val (haff_ldiv u e)
    rw [show e + ξ u = ξ u from zero_add (ξ u), hmul_ldiv u e] at h1; exact h1.symm
  have hζ_val : ∀ v, (ζ v).val = e.val + β * (v.val ^ d - e.val ^ d) := fun v ↦ by
    have h1 := congrArg PowerMulQ.val (haff_rdiv v e)
    rw [show e + ζ v = ζ v from zero_add (ζ v), hrdiv_mul v e] at h1; exact h1.symm
  have hadd_val : ∀ x y : PowerMulQ K α β c m d, (x + y).val = x.val + y.val - e.val := fun x y ↦ by
    let u := ξ.symm x; have hu : ξ u = x := ξ.apply_symm_apply x
    have h1 := congrArg PowerMulQ.val (haff_ldiv u y)
    rw [hmul_ldiv u y, hu, add_comm y x] at h1; have h2 := hξ_val u; rw [hu] at h2
    linear_combination -h1 - h2
  refine ⟨addPow_coprime_imp_exists_pow p r hq hm0 hm
      (add_of_scale_shift_pow (e₀ := e.val) hα hm0 fun x y ↦ ?_),
    addPow_coprime_imp_exists_pow p r hq hd0 hd
      (add_of_scale_shift_pow (e₀ := e.val) hβ hd0 fun x y ↦ ?_)⟩
  · have hhom := congrArg PowerMulQ.val (ξ.map_add (of x) (of y))
    rw [hadd_val (ξ (of x)) (ξ (of y)), hξ_val, hξ_val, hξ_val, hadd_val] at hhom
    simpa only [val_of] using hhom
  · have hhom := congrArg PowerMulQ.val (ζ.map_add (of x) (of y))
    rw [hadd_val (ζ (of x)) (ζ (of y)), hζ_val, hζ_val, hζ_val, hadd_val] at hhom
    simpa only [val_of] using hhom

private lemma modEq_mul_pow_of_modEq_pow_both {q m d p r l₁ l₂ : ℕ}
    (hq1 : 1 < q) (hqp : q = p ^ r) (hl₁ : l₁ < r) (hl₂ : l₂ < r)
    (hm : m ≡ p ^ l₁ [MOD q - 1]) (hd : d ≡ p ^ l₂ [MOD q - 1]) :
    ∃ l < r, m ≡ d * p ^ l [MOD q - 1] := by
  have hpr : p ^ r ≡ 1 [MOD q - 1] := by
    rw [← hqp, Nat.modEq_iff_dvd]; exact ⟨-1, by rw [Int.ofNat_sub hq1.le]; ring⟩
  by_cases hle : l₂ ≤ l₁
  · have hadd : l₂ + (l₁ - l₂) = l₁ := by omega
    refine ⟨l₁ - l₂, by omega, ?_⟩
    calc m ≡ p ^ l₁ [MOD q - 1] := hm
      _ = p ^ l₂ * p ^ (l₁ - l₂) := by rw [← pow_add, hadd]
      _ ≡ d * p ^ (l₁ - l₂) [MOD q - 1] := hd.symm.mul_right _
  · have hsum : l₂ + (r + l₁ - l₂) = r + l₁ := by omega
    refine ⟨r + l₁ - l₂, by omega, ?_⟩
    calc m ≡ 1 * p ^ l₁ [MOD q - 1] := by simpa only [one_mul] using hm
      _ ≡ p ^ r * p ^ l₁ [MOD q - 1] := hpr.symm.mul_right _
      _ = p ^ l₂ * p ^ (r + l₁ - l₂) := by conv_lhs => rw [← pow_add, ← hsum, pow_add]
      _ ≡ d * p ^ (r + l₁ - l₂) [MOD q - 1] := hd.symm.mul_right _

/-- Original necessary condition: if `PowerMulQ K α β c m d` is affine, then
`∃ l < r, m ≡ d * p ^ l [MOD |K| - 1]`. -/
theorem isTQuasigroup_imp_pow_p_mul (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (hT : Quasigroup.IsTQuasigroup (PowerMulQ K α β c m d)) :
    ∃ l < r, m ≡ d * p ^ l [MOD Fintype.card K - 1] := by
  obtain ⟨⟨l₁, hl₁, hm_mod⟩, ⟨l₂, hl₂, hd_mod⟩⟩ :=
    isTQuasigroup_imp_pow_p_both p r hq hα hβ hm0 hd0 hm hd hT
  exact modEq_mul_pow_of_modEq_pow_both Fintype.one_lt_card hq hl₁ hl₂ hm_mod hd_mod

private noncomputable def scaleFrobAddEquiv (p : ℕ) [CharP K p] (α : K) (hα : α ≠ 0) (l : ℕ) :
    K ≃+ K :=
  let hp : Nat.Prime p := prime_of_charP_finite (K := K) p
  let _ : Fact p.Prime := ⟨hp⟩
  let f : K →+ K :=
    { toFun := fun x ↦ α * x ^ p ^ l
      map_zero' := by rw [zero_pow (pow_pos hp.pos l).ne', mul_zero]
      map_add' := fun x y ↦ by rw [add_pow_char_pow, mul_add] }
  AddEquiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy ↦
    (iterateFrobenius K p l).injective (by
      simpa only [iterateFrobenius_def, coe_iterateFrobenius, iterate_frobenius] using
        mul_left_cancel₀ hα hxy))

/-- Sharp characterization of affineness (`IsTQuasigroup`) for `PowerMulQ K α β c m d`:
`(Q, *)` is a T-quasigroup iff both `m` and `d` are congruent to powers of `p` mod `|K| - 1`. -/
theorem isTQuasigroup_iff (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1)) :
    Quasigroup.IsTQuasigroup (PowerMulQ K α β c m d) ↔
      (∃ l₁ < r, m ≡ p ^ l₁ [MOD Fintype.card K - 1]) ∧
        (∃ l₂ < r, d ≡ p ^ l₂ [MOD Fintype.card K - 1]) := by
  refine ⟨isTQuasigroup_imp_pow_p_both p r hq hα hβ hm0 hd0 hm hd, ?_⟩
  rintro ⟨⟨l₁, _, hl₁⟩, ⟨l₂, _, hl₂⟩⟩; have hp := prime_of_charP_finite (K := K) p
  let e := equiv K α β c m d; let grp : AddCommGroup (PowerMulQ K α β c m d) := e.addCommGroup
  let _ := grp
  let lift : K ≃+ K →
      @AddEquiv (PowerMulQ K α β c m d) (PowerMulQ K α β c m d) grp.toAdd grp.toAdd :=
    fun φ0 ↦ ⟨(e.trans φ0.toEquiv).trans e.symm, fun x y ↦ PowerMulQ.ext (φ0.map_add x.val y.val)⟩
  refine ⟨grp, lift (scaleFrobAddEquiv p α hα l₁), lift (scaleFrobAddEquiv p β hβ l₂), of c,
    fun x y ↦ PowerMulQ.ext ?_⟩
  change α * x.val ^ m + β * y.val ^ d + c = α * x.val ^ p ^ l₁ + β * y.val ^ p ^ l₂ + c
  rw [pow_eq_pow_of_modEq hm0 (pow_pos hp.pos l₁) hl₁ x.val,
    pow_eq_pow_of_modEq hd0 (pow_pos hp.pos l₂) hl₂ y.val]

/-- When `d` is a power of `p` mod `|K| - 1`, `PowerMulQ K α β c m d` is affine iff
`m ≡ d * p ^ l [MOD |K| - 1]` for some `l < r`. -/
theorem isTQuasigroup_iff_of_d_pow_p (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (hd_pow : ∃ l₂ < r, d ≡ p ^ l₂ [MOD Fintype.card K - 1]) :
    Quasigroup.IsTQuasigroup (PowerMulQ K α β c m d) ↔
      ∃ l < r, m ≡ d * p ^ l [MOD Fintype.card K - 1] := by
  refine ⟨isTQuasigroup_imp_pow_p_mul p r hq hα hβ hm0 hd0 hm hd, ?_⟩
  rintro ⟨l, hl, hml⟩; obtain ⟨l₂, hl₂, hdl₂⟩ := hd_pow
  rw [isTQuasigroup_iff p r hq hα hβ hm0 hd0 hm hd]; refine ⟨?_, ⟨l₂, hl₂, hdl₂⟩⟩
  have hpr : p ^ r ≡ 1 [MOD Fintype.card K - 1] := by
    rw [← hq, Nat.modEq_iff_dvd]; exact ⟨-1, by rw [Int.ofNat_sub Fintype.one_lt_card.le]; ring⟩
  by_cases hlt : l₂ + l < r
  · exact ⟨l₂ + l, hlt, hml.trans (by rw [pow_add]; exact hdl₂.mul_right _)⟩
  · have hsum : l₂ + l = r + (l₂ + l - r) := by omega
    refine ⟨l₂ + l - r, by omega, ?_⟩
    calc m ≡ d * p ^ l [MOD Fintype.card K - 1] := hml
      _ ≡ p ^ l₂ * p ^ l [MOD Fintype.card K - 1] := hdl₂.mul_right _
      _ = p ^ r * p ^ (l₂ + l - r) := by conv_lhs => rw [← pow_add, hsum, pow_add]
      _ ≡ 1 * p ^ (l₂ + l - r) [MOD Fintype.card K - 1] := hpr.mul_right _
      _ = p ^ (l₂ + l - r) := one_mul _

/-- For `d = 1`, `PowerMulQ K α β c m 1` is affine iff `m ≡ p ^ l [MOD |K| - 1]` for `l < r`. -/
theorem isTQuasigroup_iff_of_d_eq_one (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hm : Nat.Coprime m (Fintype.card K - 1)) :
    Quasigroup.IsTQuasigroup (PowerMulQ K α β c m 1) ↔
      ∃ l < r, m ≡ p ^ l [MOD Fintype.card K - 1] := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero] at hq; exact absurd hq (Fintype.one_lt_card (α := K)).ne'
  simpa only [one_mul] using isTQuasigroup_iff_of_d_pow_p (c := c) p r hq hα hβ hm0 Nat.one_pos hm
    (Nat.coprime_one_left _) ⟨0, hr, Nat.ModEq.refl 1⟩

/-! ### 2-Transitivity, Simplicity, and Polynomial Completeness -/

private lemma addRight_mem_innerMulGroup (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1)) (v : K) :
    let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
    ({ toFun := fun y ↦ ⟨y.val + v⟩, invFun := fun y ↦ ⟨y.val - v⟩
       left_inv := fun y ↦ PowerMulQ.ext (add_sub_cancel_right y.val v)
       right_inv := fun y ↦ PowerMulQ.ext (sub_add_cancel y.val v) } :
      Equiv.Perm (PowerMulQ K α β c m d)) ∈ Quasigroup.innerMulGroup (PowerMulQ K α β c m d) := by
  let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
  let x₁ : PowerMulQ K α β c m d := ⟨(α⁻¹ * v) ^ invExp m (Fintype.card K - 1)⟩
  let x₀ : PowerMulQ K α β c m d := ⟨0⟩
  have heq : Quasigroup.leftMulPerm x₁ * (Quasigroup.leftMulPerm x₀)⁻¹ =
      ({ toFun := fun y ↦ ⟨y.val + v⟩, invFun := fun y ↦ ⟨y.val - v⟩
         left_inv := fun y ↦ PowerMulQ.ext (add_sub_cancel_right y.val v)
         right_inv := fun y ↦ PowerMulQ.ext (sub_add_cancel y.val v) } :
        Equiv.Perm (PowerMulQ K α β c m d)) := Equiv.Perm.ext fun y ↦ PowerMulQ.ext <| by
    rw [Equiv.Perm.mul_apply, Quasigroup.leftMulPerm_apply, Equiv.Perm.inv_def,
      Quasigroup.leftMulPerm_symm_apply, val_mul, val_ldiv]
    change α * ((α⁻¹ * v) ^ invExp m (Fintype.card K - 1)) ^ m +
      β * ((β⁻¹ * (y.val - α * (0 : K) ^ m - c)) ^ invExp d (Fintype.card K - 1)) ^ d + c =
      y.val + v
    rw [pow_invExp_self hm0 hm, pow_invExp_self hd0 hd, zero_pow hm0.ne', mul_zero, sub_zero]
    field_simp [hα, hβ]; ring
  rw [← heq]; exact Quasigroup.leftMulPerm_mul_inv_mem_innerMulGroup x₁ x₀

/-- If `y ↦ β * y ^ d` acts transitively on `Kˣ`, then `Quasigroup.mulGroup` acts `2`-transitively
on `PowerMulQ K α β c m d`. -/
theorem isMultiplyPretransitive_two_of_pow_transitive (hα : α ≠ 0) (hβ : β ≠ 0)
    (hm0 : 0 < m) (hd0 : 0 < d) (hm : Nat.Coprime m (Fintype.card K - 1))
    (hd : Nat.Coprime d (Fintype.card K - 1))
    (htrans : ∀ y z : Kˣ, ∃ k : ℕ, ((fun u : Kˣ ↦ Units.mk0 β hβ * u ^ d)^[k]) y = z) :
    let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
    MulAction.IsMultiplyPretransitive
      (Quasigroup.mulGroup (PowerMulQ K α β c m d)) (PowerMulQ K α β c m d) 2 := by
  dsimp only; let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
  rw [MulAction.is_two_pretransitive_iff]; intro a b a' b' hab ha'b'
  let addPerm : K → Equiv.Perm (PowerMulQ K α β c m d) := fun v ↦
    { toFun := fun y ↦ ⟨y.val + v⟩, invFun := fun y ↦ ⟨y.val - v⟩
      left_inv := fun y ↦ PowerMulQ.ext (add_sub_cancel_right y.val v)
      right_inv := fun y ↦ PowerMulQ.ext (sub_add_cancel y.val v) }
  have hadd_mem : ∀ v : K, addPerm v ∈ Quasigroup.mulGroup (PowerMulQ K α β c m d) := fun v ↦
    Quasigroup.innerMulGroup_le_mulGroup _ (addRight_mem_innerMulGroup hα hβ hm0 hd0 hm hd v)
  let x₀ : PowerMulQ K α β c m d := ⟨(-α⁻¹ * c) ^ invExp m (Fintype.card K - 1)⟩
  let f := Quasigroup.leftMulPerm x₀
  have hf_apply : ∀ y : PowerMulQ K α β c m d, (f y).val = β * y.val ^ d := fun y ↦ by
    rw [Quasigroup.leftMulPerm_apply, val_mul]
    change α * ((-α⁻¹ * c) ^ invExp m (Fintype.card K - 1)) ^ m + β * y.val ^ d + c = β * y.val ^ d
    rw [pow_invExp_self hm0 hm]; field_simp [hα]; ring
  have hf_zero : f ⟨0⟩ = ⟨0⟩ := PowerMulQ.ext (by rw [hf_apply, zero_pow hd0.ne', mul_zero])
  have hf_iter_zero : ∀ k : ℕ, (f ^ k) ⟨0⟩ = ⟨0⟩ := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [pow_succ, Equiv.Perm.mul_apply, hf_zero, ih]
  have hf_iter_unit : ∀ (k : ℕ) (u : Kˣ), ((f ^ k) ⟨u.val⟩).val =
      (((fun z : Kˣ ↦ Units.mk0 β hβ * z ^ d)^[k]) u).val := fun k u ↦ by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', hf_apply, ih]; rfl
  have hba : b.val - a.val ≠ 0 := sub_ne_zero.mpr fun h ↦ hab (PowerMulQ.ext h.symm)
  have hb'a' : b'.val - a'.val ≠ 0 := sub_ne_zero.mpr fun h ↦ ha'b' (PowerMulQ.ext h.symm)
  obtain ⟨k, hk⟩ := htrans (Units.mk0 (b.val - a.val) hba) (Units.mk0 (b'.val - a'.val) hb'a')
  refine ⟨⟨addPerm a'.val * (f ^ k) * addPerm (-a.val), mul_mem (mul_mem (hadd_mem a'.val)
      (pow_mem (Quasigroup.leftMulPerm_mem_mulGroup x₀) k)) (hadd_mem (-a.val))⟩,
    PowerMulQ.ext ?_, PowerMulQ.ext ?_⟩
  · change (addPerm a'.val ((f ^ k) (addPerm (-a.val) a))).val = a'.val
    rw [show addPerm (-a.val) a = ⟨0⟩ from PowerMulQ.ext (add_neg_cancel a.val), hf_iter_zero]
    exact zero_add a'.val
  · change (addPerm a'.val ((f ^ k) (addPerm (-a.val) b))).val = b'.val
    rw [show addPerm (-a.val) b = ⟨(Units.mk0 (b.val - a.val) hba).val⟩ from
      PowerMulQ.ext (sub_eq_add_neg b.val a.val).symm]
    change ((f ^ k) ⟨(Units.mk0 (b.val - a.val) hba).val⟩).val + a'.val = b'.val
    rw [hf_iter_unit, hk, Units.val_mk0, sub_add_cancel]

/-- If `y ↦ β * y ^ d` acts transitively on `Kˣ`, then `PowerMulQ K α β c m d` is simple. -/
theorem isSimple_of_pow_transitive (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (htrans : ∀ y z : Kˣ, ∃ k : ℕ, ((fun u : Kˣ ↦ Units.mk0 β hβ * u ^ d)^[k]) y = z) :
    let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
    Quasigroup.IsSimple (PowerMulQ K α β c m d) := by
  let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
  exact Quasigroup.isSimple_of_isMultiplyPretransitive
    (isMultiplyPretransitive_two_of_pow_transitive hα hβ hm0 hd0 hm hd htrans)

/-- For `d = 1` and a generator `β` of `Kˣ`, `Quasigroup.mulGroup` acts `2`-transitively on
`PowerMulQ K α β c m 1`. -/
theorem isMultiplyPretransitive_two_of_d_eq_one (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    MulAction.IsMultiplyPretransitive
      (Quasigroup.mulGroup (PowerMulQ K α β c m 1)) (PowerMulQ K α β c m 1) 2 :=
  isMultiplyPretransitive_two_of_pow_transitive hα hβ hm0 Nat.one_pos hm
    (Nat.coprime_one_left _) (pow_one_transitive_of_zpowers hβ hβ_gen)

/-- For `d = 1` and a generator `β` of `Kˣ`, `PowerMulQ K α β c m 1` is simple. -/
theorem isSimple_of_d_eq_one (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hβ_gen : Subgroup.zpowers (Units.mk0 β hβ) = ⊤) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    Quasigroup.IsSimple (PowerMulQ K α β c m 1) := by
  let _ : Quasigroup (PowerMulQ K α β c m 1) :=
    toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
  exact Quasigroup.isSimple_of_isMultiplyPretransitive
    (isMultiplyPretransitive_two_of_d_eq_one hα hβ hm0 hm hβ_gen)

end QuasigroupStruct

private lemma natCast_pow_char_pow {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (hp : Fact p.Prime) (t n : ℕ) : (n : R) ^ (p ^ t) = (n : R) := by
  have h1 : ∀ m : ℕ, (m : R) ^ p = (m : R) := fun m ↦ by
    induction m with
    | zero => rw [Nat.cast_zero, zero_pow hp.out.ne_zero]
    | succ m ih => push_cast; rw [add_pow_char, one_pow, ih]
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, pow_mul, ih, h1]

private lemma finset_sum_pow_char_pow {R : Type*} [CommRing R] {ι : Type*}
    (s : Finset ι) (f : ι → R) (p : ℕ) [CharP R p] (hp : Fact p.Prime) (t : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ t) = ∑ i ∈ s, (f i) ^ (p ^ t) := by
  have h1 : ∀ g : ι → R, (∑ i ∈ s, g i) ^ p = ∑ i ∈ s, (g i) ^ p := by
    classical
    intro g
    induction s using Finset.induction with
    | empty => simp [zero_pow hp.out.ne_zero]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_char, ih]
  induction t with
  | zero => simp
  | succ t ih =>
    simp_rw [pow_succ, pow_mul, ih]
    exact h1 (fun i ↦ f i ^ (p ^ t))

private lemma nat_eq_sum_baseDigits {p : ℕ} (hp : 1 < p) :
    ∀ r n : ℕ, n < p ^ r → n = ∑ i ∈ Finset.range r, (n / p ^ i % p) * p ^ i := by
  intro r
  induction r with
  | zero =>
    intro n hn
    rw [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ r ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hp0 : 0 < p := by omega
    have hdiv : n / p < p ^ r := Nat.div_lt_of_lt_mul (by rwa [← pow_succ'])
    have hsum := ih (n / p) hdiv
    have hstep : ∑ i ∈ Finset.range r, (n / p ^ (i + 1) % p) * p ^ (i + 1) =
        p * ∑ i ∈ Finset.range r, ((n / p) / p ^ i % p) * p ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul]
      ring
    rw [hstep, ← hsum, Nat.div_add_mod]

private lemma digit_mul_pow {p : ℕ} (hp : 1 < p) {c i j : ℕ} (hcp : c < p) :
    (c * p ^ i) / p ^ j % p = if i = j then c else 0 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · rw [ite_eq_right (fun h ↦ absurd h hij.ne)]
    have hlt : c * p ^ i < p ^ j := calc
      c * p ^ i < p * p ^ i := Nat.mul_lt_mul_of_pos_right hcp (pow_pos (by omega) i)
      _ = p ^ (i + 1) := by rw [pow_succ']
      _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hij
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]
  · rw [ite_eq_left rfl, Nat.mul_div_left c (pow_pos (by omega) i),
      Nat.mod_eq_of_lt hcp]
  · rw [ite_eq_right (fun h ↦ absurd h hij.ne')]
    have hsplit : c * p ^ i = (c * p ^ (i - j - 1) * p) * p ^ j := by
      calc c * p ^ i = c * p ^ ((i - j - 1 + 1) + j) := by
            rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel hij.le]
        _ = (c * p ^ (i - j - 1) * p) * p ^ j := by
            rw [pow_add, pow_succ]; ring
    rw [hsplit, Nat.mul_div_left _ (pow_pos (by omega) j), Nat.mul_mod_left]

private lemma not_dvd_choose_of_lt_prime {p u v : ℕ} (hp : Nat.Prime p) (hup : u < p) :
    ¬ p ∣ Nat.choose u v ↔ v ≤ u := by
  constructor
  · intro h
    by_contra hlt
    exact h (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero p)
  · intro hvu hdvd
    have hfac := Nat.choose_mul_factorial_mul_factorial hvu
    have hp_u : p ∣ Nat.factorial u := hfac ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
    have hle := (Nat.Prime.dvd_factorial hp).mp hp_u
    omega

private lemma not_dvd_finset_prod_iff {p : ℕ} (hp : Nat.Prime p) {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) :
    ¬ p ∣ ∏ i ∈ s, f i ↔ ∀ i ∈ s, ¬ p ∣ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp [hp.not_dvd_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul, not_or, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

private lemma choose_cast_ne_zero_iff {K : Type*} [Field K] {p r a b : ℕ} [CharP K p]
    (hp : Fact p.Prime) (ha : a < p ^ r) (hb : b < p ^ r) :
    (Nat.choose a b : K) ≠ 0 ↔ ∀ i < r, b / p ^ i % p ≤ a / p ^ i % p := by
  rw [Ne, CharP.cast_eq_zero_iff K p]
  have hmod := _root_.Choose.lucas_theorem_nat (p := p) ha hb
  have hdvd : p ∣ Nat.choose a b ↔
      p ∣ ∏ i ∈ Finset.range r, Nat.choose (a / p ^ i % p) (b / p ^ i % p) := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    rw [hmod]
  rw [hdvd, not_dvd_finset_prod_iff hp.out]
  refine forall_congr' fun i ↦ ⟨fun hi hir ↦ ?_, fun hi hir ↦ ?_⟩
  · exact (not_dvd_choose_of_lt_prime hp.out (Nat.mod_lt _ hp.out.pos)).mp
      (hi (Finset.mem_range.mpr hir))
  · exact (not_dvd_choose_of_lt_prime hp.out (Nat.mod_lt _ hp.out.pos)).mpr
      (hi (Finset.mem_range.mp hir))

private lemma exists_modEq_pow_of_add_one_sub_pow_frob {K : Type*} [Field K] [Fintype K]
    {p r t k : ℕ} [CharP K p] (hp : Fact p.Prime) (hq : Fintype.card K = p ^ r)
    (ht0 : 0 < t) (htr : t < r) (hk0 : 0 < k) (hkcop : Nat.Coprime k (Fintype.card K - 1))
    (hfrob : ∀ u : K, ((u + 1) ^ k - u ^ k) ^ (p ^ t) = (u + 1) ^ k - u ^ k) :
    ∃ l < r, k ≡ p ^ l [MOD Fintype.card K - 1] := by
  classical
  have hr2 : 2 ≤ r := by omega
  have hp2 : 1 < p := hp.out.one_lt
  have hq4 : 4 ≤ Fintype.card K := by
    rw [hq]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr2
  let k₀ : ℕ := k % (Fintype.card K - 1)
  have hk₀_mod : k ≡ k₀ [MOD Fintype.card K - 1] := (Nat.mod_modEq k _).symm
  have hk₀_lt : k₀ < Fintype.card K - 1 := Nat.mod_lt k (by omega)
  have hk₀_cop : Nat.Coprime k₀ (Fintype.card K - 1) := by
    rw [Nat.Coprime, ← Nat.gcd_rec, Nat.gcd_comm]
    exact hkcop
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have h0' : k₀ = 0 := by omega
    rw [h0', Nat.coprime_zero_left] at hk₀_cop
    omega
  by_cases hk₀1 : k₀ = 1
  · exact ⟨0, by omega, hk₀_mod.trans (by rw [hk₀1, pow_zero])⟩
  have hk₀_gt1 : 1 < k₀ := by omega
  by_contra hknot
  push Not at hknot
  have hk₀_ne_pow : ∀ l < r, k₀ ≠ p ^ l := fun l hl heq ↦
    hknot l hl (hk₀_mod.trans (heq ▸ Nat.ModEq.refl _))
  let g : K[X] := (Polynomial.X + 1) ^ k₀ - Polynomial.X ^ k₀
  have hg_eq : g = ∑ j ∈ Finset.range k₀,
      Polynomial.C (Nat.choose k₀ j : K) * Polynomial.X ^ j := by
    dsimp only [g]
    rw [add_pow (Polynomial.X : K[X]) 1 k₀, Finset.sum_range_succ]
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [← Polynomial.C_eq_natCast, mul_comm]
  have hp_cop : Nat.Coprime p (Fintype.card K - 1) := by
    refine Nat.coprime_of_dvd fun q hqp hqd1 hqd2 ↦ ?_
    have hqd_card : q ∣ Fintype.card K := by
      rw [hq]
      exact dvd_pow hqd1 (by omega)
    have hq1 : q ∣ Fintype.card K - (Fintype.card K - 1) := Nat.dvd_sub hqd_card hqd2
    rw [Nat.sub_sub_self (by omega)] at hq1
    exact hqp.not_dvd_one hq1
  have hpt_cop : Nat.Coprime (p ^ t) (Fintype.card K - 1) := hp_cop.pow_left t
  let σ : ℕ → ℕ := fun j ↦ if j = 0 then 0 else (j * p ^ t) % (Fintype.card K - 1)
  have hσ_lt : ∀ j < Fintype.card K - 1, σ j < Fintype.card K - 1 := fun j hj ↦ by
    dsimp only [σ]
    split_ifs
    · omega
    · exact Nat.mod_lt _ (by omega)
  have hσ_pos : ∀ {j : ℕ}, 0 < j → j < Fintype.card K - 1 → 0 < σ j := fun {j} hj0 hjlt ↦ by
    dsimp only [σ]
    rw [ite_eq_right (fun h ↦ absurd h hj0.ne')]
    by_contra h0
    have h0' : (j * p ^ t) % (Fintype.card K - 1) = 0 := by omega
    have hdvd : Fintype.card K - 1 ∣ j :=
      hpt_cop.symm.dvd_of_dvd_mul_right (Nat.dvd_of_mod_eq_zero h0')
    have hle := Nat.le_of_dvd hj0 hdvd
    omega
  have hσ_inj : ∀ {j₁ j₂ : ℕ}, j₁ < Fintype.card K - 1 → j₂ < Fintype.card K - 1 →
      σ j₁ = σ j₂ → j₁ = j₂ := by
    intro j₁ j₂ hj₁ hj₂ heq
    by_cases h1 : j₁ = 0 <;> by_cases h2 : j₂ = 0
    · exact h1.trans h2.symm
    · have h0 : σ j₂ = 0 := by rw [← heq]; simp [σ, h1]
      have hpos := hσ_pos (Nat.pos_of_ne_zero h2) hj₂
      omega
    · have h0 : σ j₁ = 0 := by rw [heq]; simp [σ, h2]
      have hpos := hσ_pos (Nat.pos_of_ne_zero h1) hj₁
      omega
    · have hmod : j₁ * p ^ t ≡ j₂ * p ^ t [MOD Fintype.card K - 1] := by
        change (j₁ * p ^ t) % (Fintype.card K - 1) = (j₂ * p ^ t) % (Fintype.card K - 1)
        simpa only [σ, ite_eq_right (fun h ↦ absurd h h1),
          ite_eq_right (fun h ↦ absurd h h2)] using heq
      let invpt := invExp (p ^ t) (Fintype.card K - 1)
      have hinv := mul_invExp_modEq hpt_cop (by omega : 0 < Fintype.card K - 1)
      have hmod12 : j₁ ≡ j₂ [MOD Fintype.card K - 1] := calc
        j₁ = j₁ * 1 := (mul_one j₁).symm
        _ ≡ j₁ * (p ^ t * invpt) [MOD Fintype.card K - 1] := hinv.symm.mul_left j₁
        _ = (j₁ * p ^ t) * invpt := by ring
        _ ≡ (j₂ * p ^ t) * invpt [MOD Fintype.card K - 1] := hmod.mul_right invpt
        _ = j₂ * (p ^ t * invpt) := by ring
        _ ≡ j₂ * 1 [MOD Fintype.card K - 1] := hinv.mul_left j₂
        _ = j₂ := mul_one j₂
      change j₁ % (Fintype.card K - 1) = j₂ % (Fintype.card K - 1) at hmod12
      rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod12
  let H : K[X] := ∑ j ∈ Finset.range k₀,
      Polynomial.C (Nat.choose k₀ j : K) * Polynomial.X ^ σ j
  have heval_eq : ∀ u : K, H.eval u = g.eval u := by
    intro u
    have hg_u : g.eval u = (u + 1) ^ k₀ - u ^ k₀ := by
      simp only [g, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one]
    have hfrob_g : (g.eval u) ^ (p ^ t) = g.eval u := by
      rw [hg_u, pow_eq_pow_of_modEq hk₀_pos hk0 hk₀_mod.symm,
        pow_eq_pow_of_modEq hk₀_pos hk0 hk₀_mod.symm]
      exact hfrob u
    rw [← hfrob_g]
    have hg_sum : g.eval u = ∑ j ∈ Finset.range k₀, (Nat.choose k₀ j : K) * u ^ j := by
      rw [hg_eq, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
    rw [hg_sum, finset_sum_pow_char_pow _ _ p hp t, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < Fintype.card K - 1 := (Finset.mem_range.mp hj).trans hk₀_lt
    rw [mul_pow, natCast_pow_char_pow p hp t, ← pow_mul]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    by_cases hj0 : j = 0
    · subst hj0; simp [σ]
    · have hσj_pos := hσ_pos (Nat.pos_of_ne_zero hj0) hj_lt
      have hjpt_pos : 0 < j * p ^ t := Nat.mul_pos (Nat.pos_of_ne_zero hj0) (pow_pos hp.out.pos t)
      have hmod_j : j * p ^ t ≡ σ j [MOD Fintype.card K - 1] := by
        simp only [σ, ite_eq_right (fun h ↦ absurd h hj0)]
        exact (Nat.mod_modEq (j * p ^ t) (Fintype.card K - 1)).symm
      rw [pow_eq_pow_of_modEq hjpt_pos hσj_pos hmod_j]
  have hH_eq_g : H = g := by
    by_contra hne
    have hsub_ne : H - g ≠ 0 := sub_ne_zero.mpr hne
    have hcoeff_H : ∀ m : ℕ, Fintype.card K - 2 < m → H.coeff m = 0 := fun m hm_lt ↦ by
      dsimp only [H]
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hσ_lt' := hσ_lt j ((Finset.mem_range.mp hj).trans hk₀_lt)
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ by omega)]
    have hcoeff_g : ∀ m : ℕ, Fintype.card K - 2 < m → g.coeff m = 0 := fun m hm_lt ↦ by
      rw [hg_eq, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt := (Finset.mem_range.mp hj).trans hk₀_lt
      rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right (fun h ↦ by omega)]
    have hdeg : (H - g).natDegree ≤ Fintype.card K - 2 :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm_lt ↦ by
        rw [Polynomial.coeff_sub, hcoeff_H m hm_lt, hcoeff_g m hm_lt, sub_zero]
    have hroots : Fintype.card K ≤ (H - g).natDegree :=
      (Finset.card_le_card fun u _ ↦ Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hsub_ne).mpr
        (by simp [heval_eq u]))).trans
        ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _))
    omega
  have hσ_pres : ∀ {j : ℕ}, j < k₀ → (Nat.choose k₀ j : K) ≠ 0 →
      σ j < k₀ ∧ (Nat.choose k₀ (σ j) : K) ≠ 0 := by
    intro j hjk hj_ne
    have hcoeff_H : H.coeff (σ j) = (Nat.choose k₀ j : K) := by
      dsimp only [H]
      rw [Polynomial.finsetSum_coeff]
      have hcongr : ∑ i ∈ Finset.range k₀,
            (Polynomial.C (Nat.choose k₀ i : K) * Polynomial.X ^ σ i).coeff (σ j) =
          ∑ i ∈ Finset.range k₀, if σ j = σ i then (Nat.choose k₀ i : K) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Polynomial.coeff_C_mul_X_pow _ _ _
      rw [hcongr, Finset.sum_eq_single j
        (fun i hi hij ↦ ite_eq_right fun hσeq ↦
          hij (hσ_inj ((Finset.mem_range.mp hi).trans hk₀_lt) (hjk.trans hk₀_lt) hσeq.symm))
        (fun hnot_mem ↦ absurd (Finset.mem_range.mpr hjk) hnot_mem), ite_eq_left rfl]
    have hcoeff_g : g.coeff (σ j) = if σ j < k₀ then (Nat.choose k₀ (σ j) : K) else 0 := by
      rw [hg_eq, Polynomial.finsetSum_coeff]
      have hcongr : ∑ i ∈ Finset.range k₀,
            (Polynomial.C (Nat.choose k₀ i : K) * Polynomial.X ^ i).coeff (σ j) =
          ∑ i ∈ Finset.range k₀, if σ j = i then (Nat.choose k₀ i : K) else 0 :=
        Finset.sum_congr rfl fun i _ ↦ Polynomial.coeff_C_mul_X_pow _ _ _
      rw [hcongr]
      split_ifs with hlt
      · rw [Finset.sum_eq_single (σ j)
          (fun i _ hij ↦ ite_eq_right fun h ↦ hij h.symm)
          (fun hnot_mem ↦ absurd (Finset.mem_range.mpr hlt) hnot_mem), ite_eq_left rfl]
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi_lt := Finset.mem_range.mp hi
        exact ite_eq_right fun h ↦ by omega
    have heq_coeff : (if σ j < k₀ then (Nat.choose k₀ (σ j) : K) else 0) =
        (Nat.choose k₀ j : K) := by
      rw [← hcoeff_g, ← hH_eq_g, hcoeff_H]
    split_ifs at heq_coeff with hlt
    · exact ⟨hlt, heq_coeff ▸ hj_ne⟩
    · exact absurd heq_coeff.symm hj_ne
  let d_dig : ℕ → ℕ := fun i ↦ k₀ / p ^ i % p
  have hk₀_pr : k₀ < p ^ r := hq ▸ (hk₀_lt.trans (by omega))
  have hk₀_expand : k₀ = ∑ i ∈ Finset.range r, d_dig i * p ^ i :=
    nat_eq_sum_baseDigits hp2 r k₀ hk₀_pr
  have hd_dig_lt : ∀ i, d_dig i < p := fun i ↦ Nat.mod_lt _ hp.out.pos
  have hσ_mul_pow : ∀ {c i : ℕ}, 0 < c → c < p → i < r →
      σ (c * p ^ i) = c * p ^ ((i + t) % r) := by
    intro c i hc0 hcp hir
    have hcpi_pos : 0 < c * p ^ i := Nat.mul_pos hc0 (pow_pos hp.out.pos i)
    let i' : ℕ := (i + t) % r
    have hi'r : i' < r := Nat.mod_lt _ (by omega)
    have hcpi'_lt : c * p ^ i' < Fintype.card K - 1 := by
      rw [hq]
      have hpr1 : 2 ≤ p ^ (r - 1) := by
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
      have hstep1 : c * p ^ i' ≤ (p - 1) * p ^ (r - 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hp.out.pos (by omega))
      have hstep2 : (p - 1) * p ^ (r - 1) + p ^ (r - 1) = p ^ r := by
        calc (p - 1) * p ^ (r - 1) + p ^ (r - 1) = ((p - 1) + 1) * p ^ (r - 1) := by ring
          _ = p * p ^ (r - 1) := by rw [Nat.sub_add_cancel hp.out.pos]
          _ = p ^ r := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      omega
    have hpr_mod : p ^ r ≡ 1 [MOD Fintype.card K - 1] := by
      rw [← hq, Nat.modEq_iff_dvd]
      exact ⟨-1, by rw [Int.ofNat_sub (by omega : 1 ≤ Fintype.card K)]; ring⟩
    have hpow_it : p ^ (i + t) ≡ p ^ i' [MOD Fintype.card K - 1] := by
      by_cases hit : i + t < r
      · rw [show i' = i + t from Nat.mod_eq_of_lt hit]
      · have heq : i + t = r + i' := by
          have hlt2 : i + t < 2 * r := by omega
          have hdiv : (i + t) / r = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          have hdm := Nat.div_add_mod (i + t) r
          rw [hdiv, mul_one] at hdm
          exact hdm.symm
        calc p ^ (i + t) = p ^ r * p ^ i' := by rw [heq, pow_add]
          _ ≡ 1 * p ^ i' [MOD Fintype.card K - 1] := hpr_mod.mul_right _
          _ = p ^ i' := one_mul _
    have hmod_eq : (c * p ^ i) * p ^ t ≡ c * p ^ i' [MOD Fintype.card K - 1] := by
      rw [mul_assoc, ← pow_add]
      exact hpow_it.mul_left c
    dsimp only [σ]
    rw [ite_eq_right (fun h ↦ absurd h hcpi_pos.ne')]
    change ((c * p ^ i) * p ^ t) % (Fintype.card K - 1) = (c * p ^ i') % (Fintype.card K - 1)
      at hmod_eq
    rwa [Nat.mod_eq_of_lt hcpi'_lt] at hmod_eq
  by_cases htwo : ∃ i₁ < r, ∃ i₂ < r, i₁ ≠ i₂ ∧ d_dig i₁ ≠ 0 ∧ d_dig i₂ ≠ 0
  · have hdig_le : ∀ i < r, d_dig i ≤ d_dig ((i + t) % r) := by
      intro i hir
      by_cases hdi0 : d_dig i = 0
      · rw [hdi0]; exact Nat.zero_le _
      · have hdi_pos : 0 < d_dig i := Nat.pos_of_ne_zero hdi0
        obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂, h1, h2⟩ := htwo
        have hex_other : ∃ m < r, m ≠ i ∧ 0 < d_dig m := by
          by_cases hmi₁ : i₁ = i
          · exact ⟨i₂, hi₂, hmi₁ ▸ hi₁₂.symm, Nat.pos_of_ne_zero h2⟩
          · exact ⟨i₁, hi₁, hmi₁, Nat.pos_of_ne_zero h1⟩
        obtain ⟨m, hmr, hmi, hmpos⟩ := hex_other
        let j : ℕ := d_dig i * p ^ i
        have hj_lt : j < k₀ := by
          have hpair : d_dig i * p ^ i + d_dig m * p ^ m ≤ k₀ := by
            rw [hk₀_expand]
            have hsub : ({i, m} : Finset ℕ) ⊆ Finset.range r := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
            have hle_sum := Finset.sum_le_sum_of_subset (f := fun x ↦ d_dig x * p ^ x) hsub
            rwa [Finset.sum_pair hmi.symm] at hle_sum
          have hm_term : 0 < d_dig m * p ^ m := Nat.mul_pos hmpos (pow_pos hp.out.pos m)
          omega
        have hj_choose : (Nat.choose k₀ j : K) ≠ 0 := by
          rw [choose_cast_ne_zero_iff hp hk₀_pr (hj_lt.trans hk₀_pr)]
          intro s _
          rw [digit_mul_pow hp2 (hd_dig_lt i)]
          split_ifs with his
          · subst his; exact le_rfl
          · exact Nat.zero_le _
        obtain ⟨hσ_lt_k₀, hσ_choose⟩ := hσ_pres hj_lt hj_choose
        have hσj : σ j = d_dig i * p ^ ((i + t) % r) :=
          hσ_mul_pow hdi_pos (hd_dig_lt i) hir
        rw [hσj] at hσ_lt_k₀ hσ_choose
        have hlucas := (choose_cast_ne_zero_iff hp hk₀_pr (hσ_lt_k₀.trans hk₀_pr)).mp hσ_choose
          ((i + t) % r) (Nat.mod_lt _ (by omega))
        rwa [digit_mul_pow hp2 (hd_dig_lt i), ite_eq_left rfl] at hlucas
    let rot : Fin r → Fin r := fun i ↦ ⟨(i.1 + t) % r, Nat.mod_lt _ (by omega)⟩
    have hrot_inj : Function.Injective rot := fun a b hab ↦ by
      have heq : (a.1 + t) % r = (b.1 + t) % r := congrArg Fin.val hab
      have hmod : a.1 + t ≡ b.1 + t [MOD r] := heq
      have hmod' : a.1 ≡ b.1 [MOD r] := Nat.ModEq.add_right_cancel' t hmod
      change a.1 % r = b.1 % r at hmod'
      rw [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod'
      exact Fin.ext hmod'
    have hrot_bij : Function.Bijective rot := Finite.injective_iff_bijective.mp hrot_inj
    have hsum_eq : ∑ i : Fin r, d_dig i.1 = ∑ i : Fin r, d_dig (rot i).1 :=
      (Equiv.sum_comp (Equiv.ofBijective rot hrot_bij) (fun i : Fin r ↦ d_dig i.1)).symm
    have hd_rot_eq : ∀ i : Fin r, d_dig i.1 = d_dig (rot i).1 :=
      fun i ↦ (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun x _ ↦ hdig_le x.1 x.2)).mp hsum_eq i (Finset.mem_univ i)
    have hpr_mod : p ^ r ≡ 1 [MOD Fintype.card K - 1] := by
      rw [← hq, Nat.modEq_iff_dvd]
      exact ⟨-1, by rw [Int.ofNat_sub (by omega : 1 ≤ Fintype.card K)]; ring⟩
    have hterm_mod : ∀ i : Fin r, d_dig i.1 * p ^ (i.1 + t) ≡
        d_dig (rot i).1 * p ^ (rot i).1 [MOD Fintype.card K - 1] := fun i ↦ by
      rw [← hd_rot_eq i]
      by_cases hit : i.1 + t < r
      · simp only [rot, Nat.mod_eq_of_lt hit]; exact Nat.ModEq.refl _
      · have heq : i.1 + t = r + (rot i).1 := by
          have hlt2 : i.1 + t < 2 * r := by have := i.2; omega
          have hdiv : (i.1 + t) / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
          have hdm := Nat.div_add_mod (i.1 + t) r
          rw [hdiv, mul_one] at hdm
          exact hdm.symm
        calc d_dig i.1 * p ^ (i.1 + t) = d_dig i.1 * (p ^ r * p ^ (rot i).1) := by
              rw [heq, pow_add]
          _ ≡ d_dig i.1 * (1 * p ^ (rot i).1) [MOD Fintype.card K - 1] :=
              (hpr_mod.mul_right _).mul_left _
          _ = d_dig i.1 * p ^ (rot i).1 := by rw [one_mul]
    have hk₀_sum_fin : k₀ = ∑ i : Fin r, d_dig i.1 * p ^ i.1 := by
      rw [hk₀_expand, Finset.sum_range]
    have hk₀_pt : k₀ * p ^ t ≡ k₀ [MOD Fintype.card K - 1] := by
      calc k₀ * p ^ t = (∑ i : Fin r, d_dig i.1 * p ^ i.1) * p ^ t := by rw [hk₀_sum_fin]
        _ = ∑ i : Fin r, d_dig i.1 * p ^ (i.1 + t) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, ← pow_add]
        _ ≡ ∑ i : Fin r, d_dig (rot i).1 * p ^ (rot i).1 [MOD Fintype.card K - 1] :=
            Nat.ModEq.sum fun i _ ↦ hterm_mod i
        _ = ∑ i : Fin r, d_dig i.1 * p ^ i.1 :=
            Equiv.sum_comp (Equiv.ofBijective rot hrot_bij) (fun i : Fin r ↦ d_dig i.1 * p ^ i.1)
        _ = k₀ := hk₀_sum_fin.symm
    let invk₀ := invExp k₀ (Fintype.card K - 1)
    have hinv := mul_invExp_modEq hk₀_cop (by omega : 0 < Fintype.card K - 1)
    have hpt_mod_one : p ^ t ≡ 1 [MOD Fintype.card K - 1] := calc
      p ^ t = 1 * p ^ t := (one_mul _).symm
      _ ≡ (k₀ * invk₀) * p ^ t [MOD Fintype.card K - 1] := hinv.symm.mul_right _
      _ = invk₀ * (k₀ * p ^ t) := by ring
      _ ≡ invk₀ * k₀ [MOD Fintype.card K - 1] := hk₀_pt.mul_left invk₀
      _ = k₀ * invk₀ := mul_comm _ _
      _ ≡ 1 [MOD Fintype.card K - 1] := hinv
    have hdvd_pt : Fintype.card K - 1 ∣ p ^ t - 1 := by
      rw [← Nat.modEq_iff_dvd' (Nat.one_le_pow t p hp.out.pos)]
      exact hpt_mod_one.symm
    have hpt_pos : 0 < p ^ t - 1 := by
      have h1 : 1 < p ^ t := one_lt_pow₀ hp2 ht0.ne'
      omega
    have hpt_lt : p ^ t - 1 < Fintype.card K - 1 := by
      rw [hq]
      have hlt := Nat.pow_lt_pow_right hp2 htr
      have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.out.pos
      omega
    have := Nat.le_of_dvd hpt_pos hdvd_pt
    omega
  · push Not at htwo
    have hex_nz : ∃ i₀ < r, d_dig i₀ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hk₀_zero : k₀ = 0 := by
        rw [hk₀_expand]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hnone i (Finset.mem_range.mp hi), zero_mul]
      omega
    obtain ⟨i₀, hi₀r, hi₀_nz⟩ := hex_nz
    have huniq : ∀ i < r, i ≠ i₀ → d_dig i = 0 := fun i hir hii₀ ↦
      htwo i₀ hi₀r i hir hii₀.symm hi₀_nz
    have hk₀_single : k₀ = d_dig i₀ * p ^ i₀ := by
      rw [hk₀_expand]
      refine Finset.sum_eq_single i₀ (fun i hi hii₀ ↦ ?_) (fun hnot_mem ↦
        absurd (Finset.mem_range.mpr hi₀r) hnot_mem)
      rw [huniq i (Finset.mem_range.mp hi) hii₀, zero_mul]
    have hdi₀_ge2 : 2 ≤ d_dig i₀ := by
      by_contra hlt2
      have h1 : d_dig i₀ = 1 := by omega
      rw [h1, one_mul] at hk₀_single
      exact hk₀_ne_pow i₀ hi₀r hk₀_single
    have hj_lt : p ^ i₀ < k₀ := by
      rw [hk₀_single]
      exact lt_mul_of_one_lt_left (pow_pos hp.out.pos i₀) (by omega)
    have hj_choose : (Nat.choose k₀ (p ^ i₀) : K) ≠ 0 := by
      rw [choose_cast_ne_zero_iff hp hk₀_pr (hj_lt.trans hk₀_pr)]
      intro s _
      have hdig := digit_mul_pow hp2 (c := 1) (i := i₀) (j := s) hp2
      rw [one_mul] at hdig
      rw [hdig]
      split_ifs with his
      · subst his; exact Nat.pos_of_ne_zero hi₀_nz
      · exact Nat.zero_le _
    obtain ⟨hσ_lt_k₀, hσ_choose⟩ := hσ_pres hj_lt hj_choose
    have hσj : σ (p ^ i₀) = p ^ ((i₀ + t) % r) := by
      simpa only [one_mul] using hσ_mul_pow (c := 1) (i := i₀) Nat.one_pos hp2 hi₀r
    rw [hσj] at hσ_lt_k₀ hσ_choose
    have hlucas := (choose_cast_ne_zero_iff hp hk₀_pr (hσ_lt_k₀.trans hk₀_pr)).mp hσ_choose
      ((i₀ + t) % r) (Nat.mod_lt _ (by omega))
    have hdigit_self : p ^ ((i₀ + t) % r) / p ^ ((i₀ + t) % r) % p = 1 := by
      rw [Nat.div_self (pow_pos hp.out.pos _), Nat.mod_eq_of_lt hp2]
    rw [hdigit_self] at hlucas
    have hi_eq : (i₀ + t) % r = i₀ := by
      by_contra hne
      have hzero := huniq ((i₀ + t) % r) (Nat.mod_lt _ (by omega)) hne
      change 1 ≤ d_dig ((i₀ + t) % r) at hlucas
      omega
    have hmod_r : i₀ + t ≡ i₀ + 0 [MOD r] := by
      change (i₀ + t) % r = (i₀ + 0) % r
      rw [add_zero, hi_eq, Nat.mod_eq_of_lt hi₀r]
    have hmod_r0 : t ≡ 0 [MOD r] := Nat.ModEq.add_left_cancel' i₀ hmod_r
    change t % r = 0 % r at hmod_r0
    rw [Nat.mod_eq_of_lt htr, Nat.zero_mod] at hmod_r0
    omega

section QuasigroupStruct
variable {K : Type*} [Field K] [Fintype K] {α β c : K} {m d : ℕ}

/-- Whenever `m` is not congruent to `d * p ^ l` modulo `|K| - 1` for any `l < r`,
`PowerMulQ K α β c m d` is simple (without requiring `d = 1` or transitivity on `Kˣ`). -/
theorem isSimple_of_not_pow_p_mul (p r : ℕ) [CharP K p] (hq : Fintype.card K = p ^ r)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (hnot : ¬ ∃ l < r, m ≡ d * p ^ l [MOD Fintype.card K - 1]) :
    let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
    Quasigroup.IsSimple (PowerMulQ K α β c m d) := by
  classical
  dsimp only
  let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
  have hp : Fact p.Prime := ⟨prime_of_charP_finite (K := K) p⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero] at hq; exact absurd hq (Fintype.one_lt_card (α := K)).ne'
  have hq2 : 2 < Fintype.card K := by
    by_contra hle2
    have hq_eq2 : Fintype.card K = 2 := by have := Fintype.one_lt_card (α := K); omega
    exact hnot ⟨0, hr, by rw [hq_eq2]; exact Nat.modEq_one⟩
  refine ⟨inferInstance, fun cg ↦ ?_⟩
  by_cases hbot : cg = ⊥
  · exact Or.inl hbot
  right
  by_contra htop
  let Wset : Set K := {w : K | cg ⟨0⟩ ⟨w⟩}
  have hshift : ∀ (v : K) {y₁ y₂ : PowerMulQ K α β c m d},
      cg y₁ y₂ → cg ⟨y₁.val + v⟩ ⟨y₂.val + v⟩ := by
    intro v y₁ y₂ hy
    let x₁ : PowerMulQ K α β c m d := ⟨(α⁻¹ * v) ^ invExp m (Fintype.card K - 1)⟩
    let x₀ : PowerMulQ K α β c m d := ⟨0⟩
    have hid : ∀ y : PowerMulQ K α β c m d, x₁ * Quasigroup.ldiv x₀ y = ⟨y.val + v⟩ :=
      fun y ↦ PowerMulQ.ext <| by
        rw [val_mul, val_ldiv]
        change α * ((α⁻¹ * v) ^ invExp m (Fintype.card K - 1)) ^ m +
          β * ((β⁻¹ * (y.val - α * (0 : K) ^ m - c)) ^ invExp d (Fintype.card K - 1)) ^ d + c =
          y.val + v
        rw [pow_invExp_self hm0 hm, pow_invExp_self hd0 hd, zero_pow hm0.ne', mul_zero, sub_zero]
        field_simp [hα, hβ]; ring
    rw [← hid y₁, ← hid y₂]
    exact cg.mul_equiv (cg.refl x₁) (cg.ldiv_equiv (cg.refl x₀) hy)
  have hcg_iff : ∀ x y : PowerMulQ K α β c m d, cg x y ↔ y.val - x.val ∈ Wset := by
    intro x y
    constructor
    · intro h
      simpa only [Wset, Set.mem_ofPred_eq, add_neg_cancel, ← sub_eq_add_neg] using hshift (-x.val) h
    · intro h
      simpa only [zero_add, sub_add_cancel] using hshift x.val h
  have hW_zero : (0 : K) ∈ Wset := cg.refl ⟨0⟩
  have hW_add : ∀ {a b : K}, a ∈ Wset → b ∈ Wset → a + b ∈ Wset := by
    intro a b ha hb
    have h1 : cg ⟨0⟩ ⟨a⟩ := ha
    have h2 : cg ⟨0⟩ ⟨b⟩ := hb
    have ha_neg : cg ⟨-a⟩ ⟨0⟩ := by
      simpa only [add_neg_cancel, zero_add] using hshift (-a) h1
    have hmem := (hcg_iff ⟨-a⟩ ⟨b⟩).mp (cg.trans ha_neg h2)
    simpa only [sub_neg_eq_add, add_comm] using hmem
  have hW_neg : ∀ {a : K}, a ∈ Wset → -a ∈ Wset := by
    intro a ha
    have h1 : cg ⟨0⟩ ⟨a⟩ := ha
    have hmem := (hcg_iff ⟨a⟩ ⟨0⟩).mp (cg.symm h1)
    simpa only [zero_sub] using hmem
  have hW_nz : ∃ w₀ ∈ Wset, w₀ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hbot
    ext x y
    rw [Quasigroup.Congruence.bot_apply, hcg_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ by simpa only [sub_self] using hW_zero⟩
    have hsub0 : y.val - x.val = 0 := hnone (y.val - x.val) h
    exact PowerMulQ.ext (sub_eq_zero.mp hsub0).symm
  have hW_nuniv : ∃ z : K, z ∉ Wset := by
    by_contra hall
    push Not at hall
    apply htop
    ext x y
    rw [Quasigroup.Congruence.top_apply, iff_true, hcg_iff]
    exact hall (y.val - x.val)
  obtain ⟨w₀, hw₀_mem, hw₀_nz⟩ := hW_nz
  obtain ⟨z, hz_nmem⟩ := hW_nuniv
  have hW_diff_d : ∀ {w : K}, w ∈ Wset → ∀ u : K, w * ((u + 1) ^ d - u ^ d) ∈ Wset := by
    intro w hw u
    let h₀ : K := (β⁻¹ * w) ^ invExp d (Fintype.card K - 1)
    have hpow_h₀ : β * h₀ ^ d = w := by
      dsimp only [h₀]
      rw [pow_invExp_self hd0 hd]
      field_simp [hβ]
    have hh₀_mem : h₀ ∈ Wset := by
      have hc_shift : cg (⟨c⟩ : PowerMulQ K α β c m d) ⟨w + c⟩ := by
        simpa only [zero_add] using hshift c hw
      have heq1 : (⟨0⟩ * ⟨0⟩ : PowerMulQ K α β c m d) = ⟨c⟩ := PowerMulQ.ext <| by
        rw [val_mul, zero_pow hm0.ne', zero_pow hd0.ne', mul_zero, mul_zero, add_zero, zero_add]
      have heq2 : (⟨0⟩ * ⟨h₀⟩ : PowerMulQ K α β c m d) = ⟨w + c⟩ := PowerMulQ.ext <| by
        rw [val_mul, zero_pow hm0.ne', mul_zero, zero_add, hpow_h₀]
      have hmul_cg : cg (⟨0⟩ * ⟨0⟩ : PowerMulQ K α β c m d) (⟨0⟩ * ⟨h₀⟩) := by
        rwa [heq1, heq2]
      have hldiv_cg := cg.ldiv_equiv (cg.refl (⟨0⟩ : PowerMulQ K α β c m d)) hmul_cg
      rwa [Quasigroup.ldiv_mul_cancel, Quasigroup.ldiv_mul_cancel] at hldiv_cg
    have hstep_cg : cg (⟨u * h₀⟩ : PowerMulQ K α β c m d) ⟨(u + 1) * h₀⟩ :=
      (hcg_iff ⟨u * h₀⟩ ⟨(u + 1) * h₀⟩).mpr (by
        simpa only [show (u + 1) * h₀ - u * h₀ = h₀ by ring] using hh₀_mem)
    have hmul_step := (hcg_iff (⟨0⟩ * ⟨u * h₀⟩ : PowerMulQ K α β c m d)
      (⟨0⟩ * ⟨(u + 1) * h₀⟩)).mp (cg.mul_equiv (cg.refl ⟨0⟩) hstep_cg)
    have hval_eq : ((⟨0⟩ * ⟨(u + 1) * h₀⟩ : PowerMulQ K α β c m d).val -
        (⟨0⟩ * ⟨u * h₀⟩ : PowerMulQ K α β c m d).val) = w * ((u + 1) ^ d - u ^ d) := by
      change (α * (0 : K) ^ m + β * ((u + 1) * h₀) ^ d + c) -
          (α * (0 : K) ^ m + β * (u * h₀) ^ d + c) = w * ((u + 1) ^ d - u ^ d)
      rw [mul_pow, mul_pow]
      calc (α * (0 : K) ^ m + β * ((u + 1) ^ d * h₀ ^ d) + c) -
            (α * (0 : K) ^ m + β * (u ^ d * h₀ ^ d) + c) =
            (β * h₀ ^ d) * ((u + 1) ^ d - u ^ d) := by ring
        _ = w * ((u + 1) ^ d - u ^ d) := by rw [hpow_h₀]
    rwa [hval_eq] at hmul_step
  have hW_diff_m : ∀ {w : K}, w ∈ Wset → ∀ u : K, w * ((u + 1) ^ m - u ^ m) ∈ Wset := by
    intro w hw u
    let h₁ : K := (α⁻¹ * w) ^ invExp m (Fintype.card K - 1)
    have hpow_h₁ : α * h₁ ^ m = w := by
      dsimp only [h₁]
      rw [pow_invExp_self hm0 hm]
      field_simp [hα]
    have hh₁_mem : h₁ ∈ Wset := by
      have hc_shift : cg (⟨c⟩ : PowerMulQ K α β c m d) ⟨w + c⟩ := by
        simpa only [zero_add] using hshift c hw
      have heq1 : (⟨0⟩ * ⟨0⟩ : PowerMulQ K α β c m d) = ⟨c⟩ := PowerMulQ.ext <| by
        rw [val_mul, zero_pow hm0.ne', zero_pow hd0.ne', mul_zero, mul_zero, add_zero, zero_add]
      have heq2 : (⟨h₁⟩ * ⟨0⟩ : PowerMulQ K α β c m d) = ⟨w + c⟩ := PowerMulQ.ext <| by
        rw [val_mul, zero_pow hd0.ne', mul_zero, add_zero, hpow_h₁]
      have hmul_cg : cg (⟨0⟩ * ⟨0⟩ : PowerMulQ K α β c m d) (⟨h₁⟩ * ⟨0⟩) := by
        rwa [heq1, heq2]
      have hrdiv_cg := cg.rdiv_equiv hmul_cg (cg.refl (⟨0⟩ : PowerMulQ K α β c m d))
      rwa [Quasigroup.mul_rdiv_cancel, Quasigroup.mul_rdiv_cancel] at hrdiv_cg
    have hstep_cg : cg (⟨u * h₁⟩ : PowerMulQ K α β c m d) ⟨(u + 1) * h₁⟩ :=
      (hcg_iff ⟨u * h₁⟩ ⟨(u + 1) * h₁⟩).mpr (by
        simpa only [show (u + 1) * h₁ - u * h₁ = h₁ by ring] using hh₁_mem)
    have hmul_step := (hcg_iff (⟨u * h₁⟩ * ⟨0⟩ : PowerMulQ K α β c m d)
      (⟨(u + 1) * h₁⟩ * ⟨0⟩)).mp (cg.mul_equiv hstep_cg (cg.refl ⟨0⟩))
    have hval_eq : ((⟨(u + 1) * h₁⟩ * ⟨0⟩ : PowerMulQ K α β c m d).val -
        (⟨u * h₁⟩ * ⟨0⟩ : PowerMulQ K α β c m d).val) = w * ((u + 1) ^ m - u ^ m) := by
      change (α * ((u + 1) * h₁) ^ m + β * (0 : K) ^ d + c) -
          (α * (u * h₁) ^ m + β * (0 : K) ^ d + c) = w * ((u + 1) ^ m - u ^ m)
      rw [mul_pow, mul_pow]
      calc (α * ((u + 1) ^ m * h₁ ^ m) + β * (0 : K) ^ d + c) -
            (α * (u ^ m * h₁ ^ m) + β * (0 : K) ^ d + c) =
            (α * h₁ ^ m) * ((u + 1) ^ m - u ^ m) := by ring
        _ = w * ((u + 1) ^ m - u ^ m) := by rw [hpow_h₁]
    rwa [hval_eq] at hmul_step
  let F : Subfield K :=
    { carrier := {e : K | ∀ w ∈ Wset, w * e ∈ Wset}
      zero_mem' := fun w _ ↦ by rw [mul_zero]; exact hW_zero
      one_mem' := fun w hw ↦ by rw [mul_one]; exact hw
      add_mem' := fun ha hb w hw ↦ by rw [mul_add]; exact hW_add (ha w hw) (hb w hw)
      neg_mem' := fun ha w hw ↦ by rw [mul_neg]; exact hW_neg (ha w hw)
      mul_mem' := fun ha hb w hw ↦ by rw [← mul_assoc]; exact hb _ (ha w hw)
      inv_mem' := fun {a} ha ↦ by
        by_cases ha0 : a = 0
        · subst ha0; intro w _; rw [inv_zero, mul_zero]; exact hW_zero
        · have hpow_sub : a ^ (Fintype.card K - 2) * a = 1 := by
            rw [← pow_succ, show Fintype.card K - 2 + 1 = Fintype.card K - 1 by omega]
            exact FiniteField.pow_card_sub_one_eq_one a ha0
          have hinv_eq : a⁻¹ = a ^ (Fintype.card K - 2) :=
            inv_eq_of_mul_eq_one_left hpow_sub
          have hpow_mem : ∀ n : ℕ, ∀ w ∈ Wset, w * a ^ n ∈ Wset := fun n ↦ by
            induction n with
            | zero => intro w hw; simpa only [pow_zero, mul_one] using hw
            | succ n ih =>
              intro w hw
              rw [pow_succ, ← mul_assoc]
              exact ha _ (ih w hw)
          intro w hw
          rw [hinv_eq]
          exact hpow_mem (Fintype.card K - 2) w hw }
  have hz_not_F : z * w₀⁻¹ ∉ F := fun hF ↦ by
    have hmem := hF w₀ hw₀_mem
    rw [mul_comm z w₀⁻¹, ← mul_assoc, mul_inv_cancel₀ hw₀_nz, one_mul] at hmem
    exact hz_nmem hmem
  have hF_card_lt : Fintype.card F < Fintype.card K :=
    Fintype.card_lt_of_injective_of_notMem (b := z * w₀⁻¹) F.subtype Subtype.val_injective
      fun ⟨e, he⟩ ↦ hz_not_F (by rw [← he]; exact e.2)
  have hF_charP : CharP F p := inferInstance
  obtain ⟨t_pos, _, hF_card⟩ := FiniteField.card F p
  let t : ℕ := t_pos
  have ht0 : 0 < t := t_pos.pos
  have htr : t < r := by
    by_contra hle
    have hge : r ≤ t := by omega
    have hpow_le : p ^ r ≤ p ^ t := Nat.pow_le_pow_right hp.out.pos hge
    rw [← hq, ← hF_card] at hpow_le
    omega
  have hF_frob : ∀ e ∈ F, e ^ (p ^ t) = e := fun e he ↦ by
    have hpow : (⟨e, he⟩ : F) ^ (p ^ t) = ⟨e, he⟩ := by
      dsimp only [t]
      rw [← hF_card]
      exact FiniteField.pow_card (⟨e, he⟩ : F)
    exact congrArg Subtype.val hpow
  have hnot_both : (¬ ∃ l₁ < r, m ≡ p ^ l₁ [MOD Fintype.card K - 1]) ∨
      (¬ ∃ l₂ < r, d ≡ p ^ l₂ [MOD Fintype.card K - 1]) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨l₁, hl₁, hm_mod⟩, ⟨l₂, hl₂, hd_mod⟩⟩ := hboth
    exact hnot (modEq_mul_pow_of_modEq_pow_both Fintype.one_lt_card hq hl₁ hl₂ hm_mod hd_mod)
  rcases hnot_both with hm_not | hd_not
  · exact hm_not (exists_modEq_pow_of_add_one_sub_pow_frob hp hq ht0 htr hm0 hm fun u ↦
      hF_frob _ fun w hw ↦ hW_diff_m hw u)
  · exact hd_not (exists_modEq_pow_of_add_one_sub_pow_frob hp hq ht0 htr hd0 hd fun u ↦
      hF_frob _ fun w hw ↦ hW_diff_d hw u)

/-- Corollary `\label{csq1}`: whenever `m` is not congruent to `d * p ^ l` modulo `|K| - 1`
for any `l < r`, `PowerMulQ K α β c m d` is polynomially complete (for arbitrary positive
coprime `m, d`, without requiring `htrans` or `β` generating `Kˣ`). -/
theorem isPolynomiallyComplete (p r : ℕ) [CharP K p]
    (hq : Fintype.card K = p ^ r) (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hd0 : 0 < d)
    (hm : Nat.Coprime m (Fintype.card K - 1)) (hd : Nat.Coprime d (Fintype.card K - 1))
    (hnot : ¬ ∃ l < r, m ≡ d * p ^ l [MOD Fintype.card K - 1]) :
    let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
    FirstOrder.Language.IsPolynomiallyComplete
      FirstOrder.Language.quasigroupLanguage (PowerMulQ K α β c m d) := by
  dsimp only
  let _ : Quasigroup (PowerMulQ K α β c m d) := toQuasigroup hα hβ hm0 hd0 hm hd
  have hsimple := isSimple_of_not_pow_p_mul (c := c) p r hq hα hβ hm0 hd0 hm hd hnot
  have hsimple_ua : FirstOrder.Language.IsSimpleStructure
      FirstOrder.Language.quasigroupLanguage (PowerMulQ K α β c m d) := by
    refine ⟨inferInstance, fun cg ↦ ?_⟩
    let cg' : Quasigroup.Congruence (PowerMulQ K α β c m d) := ⟨cg.toSetoid,
      @fun x₁ x₂ y₁ y₂ hx hy ↦ cg.fun_equiv FirstOrder.Language.QuasigroupOp.mul
        (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by fin_cases i; exacts [hx, hy],
      @fun x₁ x₂ y₁ y₂ hx hy ↦ cg.fun_equiv FirstOrder.Language.QuasigroupOp.ldiv
        (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by fin_cases i; exacts [hx, hy],
      @fun x₁ x₂ y₁ y₂ hx hy ↦ cg.fun_equiv FirstOrder.Language.QuasigroupOp.rdiv
        (x := ![x₁, y₁]) (y := ![x₂, y₂]) fun i ↦ by fin_cases i; exacts [hx, hy]⟩
    rcases hsimple.2 cg' with hbot | htop
    · left; ext x y; exact iff_of_eq (by
        change cg' x y = (⊥ : Quasigroup.Congruence (PowerMulQ K α β c m d)) x y; rw [hbot])
    · right; ext x y; exact iff_of_eq (by
        change cg' x y = (⊤ : Quasigroup.Congruence (PowerMulQ K α β c m d)) x y; rw [htop])
  exact (Quasigroup.isPolynomiallyComplete_iff_isSimple_and_not_isTQuasigroup
    (PowerMulQ K α β c m d)).mpr
    ⟨hsimple_ua, fun hT ↦ hnot (isTQuasigroup_imp_pow_p_mul p r hq hα hβ hm0 hd0 hm hd hT)⟩

/-- Specialization of `isPolynomiallyComplete` to `d = 1`: if `m ≢ p ^ l [MOD |K| - 1]` for
all `l < r`, then `PowerMulQ K α β c m 1` is polynomially complete. -/
theorem isPolynomiallyComplete_of_d_eq_one (p r : ℕ) [CharP K p]
    (hq : Fintype.card K = p ^ r) (hα : α ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m)
    (hm : Nat.Coprime m (Fintype.card K - 1))
    (hnot : ¬ ∃ l < r, m ≡ p ^ l [MOD Fintype.card K - 1]) :
    let _ : Quasigroup (PowerMulQ K α β c m 1) :=
      toQuasigroup hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    FirstOrder.Language.IsPolynomiallyComplete
      FirstOrder.Language.quasigroupLanguage (PowerMulQ K α β c m 1) :=
  isPolynomiallyComplete p r hq hα hβ hm0 Nat.one_pos hm (Nat.coprime_one_left _)
    (by simpa only [one_mul] using hnot)

/-- Non-vacuity witness for `isSimple_of_not_pow_p_mul` and `isPolynomiallyComplete` outside both
`d = 1` and `2`-transitivity: over `ZMod 7`, `x * y = x + 3 * y ^ 5 + 1` has `y ↦ 3 * y ^ 5`
preserving `{1, 3} ⊂ (ZMod 7)ˣ`, yet `PowerMulQ (ZMod 7) 1 3 1 1 5` is simple and polynomially
complete. -/
theorem zmod7_non_transitive_isSimple_and_isPolynomiallyComplete :
    let _ : Quasigroup (PowerMulQ (ZMod 7) 1 3 1 1 5) :=
      @toQuasigroup (ZMod 7) (@ZMod.instField 7 ⟨by decide⟩) inferInstance 1 3 1 1 5
        (by decide) (by decide) Nat.one_pos (by decide)
        (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
    Quasigroup.IsSimple (PowerMulQ (ZMod 7) 1 3 1 1 5) ∧
    FirstOrder.Language.IsPolynomiallyComplete
      FirstOrder.Language.quasigroupLanguage (PowerMulQ (ZMod 7) 1 3 1 1 5) ∧
    ((3 : ZMod 7) * 1 ^ 5 = 3 ∧ (3 : ZMod 7) * 3 ^ 5 = 1) := by
  dsimp only
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnot : ¬ ∃ l < 1, 1 ≡ 5 * 7 ^ l [MOD Fintype.card (ZMod 7) - 1] := by
    rintro ⟨l, hl, hmod⟩
    obtain rfl : l = 0 := by omega
    revert hmod; decide
  refine ⟨isSimple_of_not_pow_p_mul (c := 1) 7 1 (by rw [ZMod.card, pow_one]) (by decide)
      (by decide) Nat.one_pos (by decide) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; decide) hnot,
    isPolynomiallyComplete (c := 1) 7 1 (by rw [ZMod.card, pow_one]) (by decide)
      (by decide) Nat.one_pos (by decide) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; decide) hnot,
    by decide, by decide⟩

end QuasigroupStruct
end PowerMulQ
end Papers.arxiv_2112_05516
