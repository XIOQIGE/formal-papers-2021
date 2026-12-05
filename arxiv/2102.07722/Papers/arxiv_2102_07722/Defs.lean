module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino,
   "Expansions in Cantor real bases", arXiv:2102.07722, https://arxiv.org/abs/2102.07722, DOI:
   https://doi.org/10.1007/s00605-021-01598-6. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07722.Words

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Cantor Real Bases, Shifts, Alternate Bases, and Alphabets

Core definitions and foundational API for Cantor real bases, shifted bases, constant and alternate
(periodic) bases, and greedy digit alphabets `A_β`, following Émilie Charlier and Célia Cisternino,
*Expansions in Cantor real bases* (`arXiv:2102.07722`).

## Main declarations

* `Papers.arxiv_2102_07722.CantorRealBase`: a sequence `β : ℕ → ℝ` with `∀ n, 1 < β n` and
  `∏_{i=0}^{n-1} β_i → +∞`.
* `CantorRealBase.partialProd`, `CantorRealBase.shift`, `CantorRealBase.const`,
  `CantorRealBase.ofFiniteRange`, `CantorRealBase.ofPeriodic`, `CantorRealBase.IsAlternate`:
  partial products, shifted bases, constant real bases, finite-range bases, and periodic
  (alternate) bases.
* `CantorRealBase.alphabet`, `CantorRealBase.Alphabet`: the greedy digit alphabet
  `{0, ..., sup_n ⌊β_n⌋}` and proof of finiteness for alternate bases.

## Source correspondence

Corresponds to `CharlierCisternino2020.tex` (`arXiv:2102.07722`):
* Section ``: `CantorRealBase`, `partialProd`, `shift`, `const`,
  `ofFiniteRange`.
* Section `` alphabet definition: `alphabet`, `Alphabet`.
* Section `` intro: `ofPeriodic`, `IsAlternate`,
  `IsAlternate.finite_alphabet`, `IsAlternate.partialProd_mul_add_succ`,
  `IsAlternate.partialProd_div_mod`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2102_07722

/-- A Cantor real base: a sequence `β : ℕ → ℝ` of real numbers strictly greater than `1` whose
partial products `∏ i ∈ Finset.range n, β i` diverge to `+∞`. -/
@[ext]
structure CantorRealBase where
  /-- The underlying sequence of real numbers greater than `1`. -/
  seq : ℕ → ℝ
  /-- Every entry of the base sequence is strictly greater than `1`. -/
  one_lt : ∀ n, 1 < seq n
  /-- The partial products diverge to `+∞`. -/
  tendsto_prod_atTop :
    Filter.Tendsto (fun n ↦ ∏ i ∈ Finset.range n, seq i) Filter.atTop Filter.atTop

namespace CantorRealBase

/-- Coercion from a `CantorRealBase` to its underlying sequence `ℕ → ℝ`. -/
instance instCoeFun : CoeFun CantorRealBase (fun _ ↦ ℕ → ℝ) := ⟨CantorRealBase.seq⟩

@[simp]
theorem coe_mk (seq : ℕ → ℝ) (h1 : ∀ n, 1 < seq n)
    (ht : Tendsto (fun n ↦ ∏ i ∈ range n, seq i) atTop atTop) (n : ℕ) :
    (CantorRealBase.mk seq h1 ht : ℕ → ℝ) n = seq n := by rfl

/-- Every term of a Cantor real base is strictly positive. -/
theorem pos (β : CantorRealBase) (n : ℕ) : 0 < β n := zero_lt_one.trans (β.one_lt n)

/-- Every term of a Cantor real base is nonzero. -/
theorem ne_zero (β : CantorRealBase) (n : ℕ) : β n ≠ 0 := (β.pos n).ne'

/-- Every term of a Cantor real base is nonnegative. -/
theorem nonneg (β : CantorRealBase) (n : ℕ) : 0 ≤ β n := (β.pos n).le

/-! ### Partial products and shifts -/

/-- The `n`-th partial product `∏ i ∈ Finset.range n, β i` of a Cantor real base `β`. Note that
`β.partialProd (n + 1) = ∏_{i=0}^n β_i` is the denominator of the `n`-th digit. -/
def partialProd (β : CantorRealBase) (n : ℕ) : ℝ := ∏ i ∈ range n, β i

/-- Definitional expansion of `partialProd`. -/
theorem partialProd_def (β : CantorRealBase) (n : ℕ) :
    β.partialProd n = ∏ i ∈ range n, β i := by rfl

@[simp, grind =]
theorem partialProd_zero (β : CantorRealBase) : β.partialProd 0 = 1 := by simp [partialProd]

@[simp, grind =]
theorem partialProd_succ (β : CantorRealBase) (n : ℕ) :
    β.partialProd (n + 1) = β.partialProd n * β n := by simp [partialProd, Finset.prod_range_succ]

/-- The first nontrivial partial product `β.partialProd 1` equals `β 0`. -/
theorem partialProd_one (β : CantorRealBase) : β.partialProd 1 = β 0 := by simp

/-- Every partial product of a Cantor real base is strictly positive. -/
theorem partialProd_pos (β : CantorRealBase) (n : ℕ) : 0 < β.partialProd n :=
  Finset.prod_pos fun i _ ↦ β.pos i

/-- Every partial product of a Cantor real base is nonzero. -/
theorem partialProd_ne_zero (β : CantorRealBase) (n : ℕ) : β.partialProd n ≠ 0 :=
  (β.partialProd_pos n).ne'

/-- Every partial product of a Cantor real base is at least `1`. -/
theorem partialProd_ge_one (β : CantorRealBase) (n : ℕ) : 1 ≤ β.partialProd n :=
  Finset.one_le_prod₀ fun i _ ↦ (β.one_lt i).le

/-- For `n ≥ 1`, the partial product is strictly greater than `1`. -/
theorem one_lt_partialProd (β : CantorRealBase) {n : ℕ} (hn : 0 < n) : 1 < β.partialProd n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [partialProd_succ]
  exact one_lt_mul_of_le_of_lt (β.partialProd_ge_one k) (β.one_lt k)

/-- The sequence of partial products of a Cantor real base is strictly increasing. -/
theorem partialProd_strictMono (β : CantorRealBase) : StrictMono β.partialProd :=
  strictMono_nat_of_lt_succ fun n ↦ by
    rw [partialProd_succ]; exact lt_mul_of_one_lt_right (β.partialProd_pos n) (β.one_lt n)

/-- Partial products of a Cantor real base diverge to `+∞`. -/
theorem tendsto_partialProd_atTop (β : CantorRealBase) : Tendsto β.partialProd atTop atTop :=
  β.tendsto_prod_atTop

/-- Reciprocals of partial products of a Cantor real base tend to `0`. -/
theorem tendsto_inv_partialProd_zero (β : CantorRealBase) :
    Tendsto (fun n ↦ (β.partialProd n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp β.tendsto_partialProd_atTop

/-- The `k`-th shift `β^(k) = (β_k, β_{k+1}, ...)` of a Cantor real base `β`. -/
def shift (β : CantorRealBase) (k : ℕ) : CantorRealBase where
  seq n := β (k + n)
  one_lt n := β.one_lt (k + n)
  tendsto_prod_atTop := by
    have hmul : (fun n ↦ ∏ i ∈ range n, β (k + i)) =
        fun n ↦ (β.partialProd k)⁻¹ * β.partialProd (n + k) := by
      ext n
      have hprod : β.partialProd (n + k) = β.partialProd k * ∏ i ∈ range n, β (k + i) := by
        rw [Nat.add_comm n k]
        simp only [partialProd, Finset.prod_range_add]
      rw [hprod, inv_mul_cancel_left₀ (β.partialProd_ne_zero k)]
    rw [hmul]
    exact Tendsto.const_mul_atTop (inv_pos.2 (β.partialProd_pos k))
      (β.tendsto_partialProd_atTop.comp (tendsto_add_atTop_nat k))

/-- Definitional expansion of `shift`. -/
theorem shift_def (β : CantorRealBase) (k n : ℕ) : (β.shift k) n = β (k + n) := by rfl

@[simp, grind =]
theorem shift_apply (β : CantorRealBase) (k n : ℕ) : (β.shift k) n = β (k + n) := by rfl

@[simp] theorem shift_zero (β : CantorRealBase) : β.shift 0 = β := by ext n; simp

@[simp]
theorem shift_shift (β : CantorRealBase) (k m : ℕ) : (β.shift k).shift m = β.shift (k + m) := by
  ext n; simp [Nat.add_assoc]

theorem shift_one (β : CantorRealBase) (n : ℕ) : (β.shift 1) n = β (n + 1) := by simp [Nat.add_comm]

/-- Partial products factor across shifts:
`β.partialProd (m + n) = β.partialProd m * (β.shift m).partialProd n`. -/
theorem partialProd_add (β : CantorRealBase) (m n : ℕ) :
    β.partialProd (m + n) = β.partialProd m * (β.shift m).partialProd n := by
  simp only [partialProd, shift_apply, Finset.prod_range_add]

/-! ### Constant real bases, finite-range bases, and alternate (periodic) bases -/

/-- The constant real base `(b, b, ...)` associated to a real number `b > 1`. -/
def const (b : ℝ) (hb : 1 < b) : CantorRealBase where
  seq _ := b
  one_lt _ := hb
  tendsto_prod_atTop := by simpa [Finset.prod_const] using tendsto_pow_atTop_atTop_of_one_lt hb

/-- Definitional expansion of `const`. -/
theorem const_def (b : ℝ) (hb : 1 < b) (n : ℕ) : const b hb n = b := by rfl

@[simp, grind =] theorem const_apply (b : ℝ) (hb : 1 < b) (n : ℕ) : const b hb n = b := by rfl

@[simp] theorem shift_const (b : ℝ) (hb : 1 < b) (k : ℕ) : (const b hb).shift k = const b hb := by
  ext n; rfl

@[simp, grind =]
theorem partialProd_const (b : ℝ) (hb : 1 < b) (n : ℕ) : (const b hb).partialProd n = b ^ n := by
  simp [partialProd]

/-- Construct a Cantor real base from a sequence of real numbers strictly greater than `1` that
takes only finitely many values. -/
noncomputable def ofFiniteRange (b : ℕ → ℝ) (hb : ∀ n, 1 < b n)
    (hfin : (Set.range b).Finite) : CantorRealBase where
  seq := b
  one_lt := hb
  tendsto_prod_atTop := by
    have hne : hfin.toFinset.Nonempty := ⟨b 0, hfin.mem_toFinset.2 ⟨0, rfl⟩⟩
    obtain ⟨k, hk⟩ := hfin.mem_toFinset.1 (Finset.min'_mem hfin.toFinset hne)
    have hc1 : 1 < hfin.toFinset.min' hne := hk ▸ hb k
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_pow_atTop_atTop_of_one_lt hc1)
    calc (hfin.toFinset.min' hne) ^ n = ∏ _i ∈ range n, hfin.toFinset.min' hne := by simp
      _ ≤ ∏ i ∈ range n, b i := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun i _ ↦
          Finset.min'_le hfin.toFinset (b i) (hfin.mem_toFinset.2 ⟨i, rfl⟩)

/-- Definitional expansion of `ofFiniteRange`. -/
theorem ofFiniteRange_def (b : ℕ → ℝ) (hb : ∀ n, 1 < b n) (hfin : (Set.range b).Finite)
    (n : ℕ) : ofFiniteRange b hb hfin n = b n := by rfl

@[simp, grind =]
theorem ofFiniteRange_apply (b : ℕ → ℝ) (hb : ∀ n, 1 < b n) (hfin : (Set.range b).Finite)
    (n : ℕ) : ofFiniteRange b hb hfin n = b n := by rfl

private lemma prod_ge_min_pow_of_periodic {b : ℕ → ℝ} {p : ℕ} (hp : 0 < p)
    (hb : ∀ n, 1 < b n) (hper : ∀ n, b (n + p) = b n) :
    ∃ c : ℝ, 1 < c ∧ ∀ n, c ≤ b n := by
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.2 hp.ne'
  obtain ⟨k, _, hmin⟩ := Finset.exists_min_image (Finset.range p) b hne
  refine ⟨b k, hb k, fun n ↦ ?_⟩
  have hmod : b n = b (n % p) := by
    have hdiv : ∀ q r, b (r + p * q) = b r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper, ih]
    conv_lhs => rw [← Nat.mod_add_div n p, hdiv (n / p) (n % p)]
  rw [hmod]
  exact hmin (n % p) (Finset.mem_range.2 (Nat.mod_lt n hp))

/-- Construct a Cantor real base from a periodic sequence of real numbers strictly greater than `1`
of positive period `p`. -/
def ofPeriodic (b : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hb : ∀ n, 1 < b n)
    (hper : ∀ n, b (n + p) = b n) : CantorRealBase where
  seq := b
  one_lt := hb
  tendsto_prod_atTop := by
    obtain ⟨c, hc1, hc⟩ := prod_ge_min_pow_of_periodic hp hb hper
    refine tendsto_atTop_mono (fun n ↦ ?_) (tendsto_pow_atTop_atTop_of_one_lt hc1)
    calc c ^ n = ∏ _i ∈ range n, c := by simp
      _ ≤ ∏ i ∈ range n, b i := Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i _ ↦ hc i)

/-- Definitional expansion of `ofPeriodic`. -/
theorem ofPeriodic_def (b : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hb : ∀ n, 1 < b n)
    (hper : ∀ n, b (n + p) = b n) (n : ℕ) : ofPeriodic b p hp hb hper n = b n := by rfl

@[simp, grind =]
theorem ofPeriodic_apply (b : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hb : ∀ n, 1 < b n)
    (hper : ∀ n, b (n + p) = b n) (n : ℕ) :
    ofPeriodic b p hp hb hper n = b n := by rfl

/-- A Cantor real base `β` is an *alternate base of length `p`* if `0 < p` and `β` is
`p`-periodic: `∀ n, β (n + p) = β n`. -/
def IsAlternate (β : CantorRealBase) (p : ℕ) : Prop :=
  0 < p ∧ ∀ n, β (n + p) = β n

/-- Definitional expansion of `IsAlternate`. -/
theorem isAlternate_def (β : CantorRealBase) (p : ℕ) :
    β.IsAlternate p = (0 < p ∧ ∀ n, β (n + p) = β n) := by rfl

@[simp, grind =]
theorem isAlternate_iff (β : CantorRealBase) (p : ℕ) :
    β.IsAlternate p ↔ 0 < p ∧ ∀ n, β (n + p) = β n := by rfl

/-- The period length `p` of a `p`-alternate base is strictly positive. -/
theorem IsAlternate.pos {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) : 0 < p := hβ.1

/-- Periodicity equation `β (n + p) = β n` for a `p`-alternate base. -/
theorem IsAlternate.apply_add_period {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    (n : ℕ) : β (n + p) = β n := hβ.2 n

/-- Shifting a `p`-alternate base by `p` leaves it unchanged. -/
theorem IsAlternate.shift_add_period {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (k : ℕ) :
    β.shift (k + p) = β.shift k := by
  ext n
  simp only [shift_apply]
  rw [Nat.add_right_comm, hβ.2 (k + n)]

/-- For a `p`-alternate base `β`, the `n`-th shift depends only on `n % p`. -/
theorem IsAlternate.shift_mod {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (n : ℕ) :
    β.shift n = β.shift (n % p) := by
  have hmul : ∀ q r, β.shift (r + p * q) = β.shift r := fun q r ↦ by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hβ.shift_add_period, ih]
  conv_lhs => rw [← Nat.mod_add_div n p, hmul (n / p) (n % p)]

/-- Every shift of a `p`-alternate base is again `p`-alternate. -/
theorem IsAlternate.shift_isAlternate {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) (k : ℕ) :
    (β.shift k).IsAlternate p :=
  ⟨hβ.1, fun n ↦ by simp only [shift_apply]; rw [← Nat.add_assoc, hβ.2 (k + n)]⟩

/-- Every alternate base is bounded above. -/
theorem IsAlternate.bounded {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) :
    ∃ B : ℝ, ∀ n, β n ≤ B := by
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.2 hβ.1.ne'
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image (Finset.range p) (fun i ↦ β i) hne
  refine ⟨β k, fun n ↦ ?_⟩
  have hmod : β n = β (n % p) := by
    have := congrArg (fun γ : CantorRealBase ↦ γ 0) (hβ.shift_mod n)
    simpa only [shift_apply, add_zero] using this
  rw [hmod]
  exact hmax (n % p) (Finset.mem_range.2 (Nat.mod_lt n hβ.1))

/-- Every constant real base is an alternate base of length `1`. -/
theorem isAlternate_const (b : ℝ) (hb : 1 < b) : (const b hb).IsAlternate 1 :=
  ⟨Nat.zero_lt_one, fun _ ↦ rfl⟩

/-- `ofPeriodic b p hp hb hper` is an alternate base of length `p`. -/
theorem isAlternate_ofPeriodic (b : ℕ → ℝ) (p : ℕ) (hp : 0 < p) (hb : ∀ n, 1 < b n)
    (hper : ∀ n, b (n + p) = b n) : (ofPeriodic b p hp hb hper).IsAlternate p :=
  ⟨hp, hper⟩

/-- For a `p`-alternate base `β`, partial products factor along Euclidean division by `p`:
`β.partialProd (p * m + j + 1) = (β.partialProd p) ^ m * β.partialProd (j + 1)`. -/
theorem IsAlternate.partialProd_mul_add_succ {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (m j : ℕ) :
    β.partialProd (p * m + j + 1) = β.partialProd p ^ m * β.partialProd (j + 1) := by
  have hsh : ∀ k, β.shift (p * k) = β := fun k ↦ by
    rw [hβ.shift_mod (p * k), Nat.mul_mod_right, shift_zero]
  have hpm : β.partialProd (p * m) = β.partialProd p ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, partialProd_add, ih, pow_succ, hsh m]
  rw [Nat.add_assoc, partialProd_add, hpm, hsh m]

/-- For a `p`-alternate base `β`, the `(n + 1)`-st partial product factors via Euclidean division
by `p` as `β.partialProd p ^ (n / p) * β.partialProd (n % p + 1)`. -/
theorem IsAlternate.partialProd_div_mod {β : CantorRealBase} {p : ℕ}
    (hβ : β.IsAlternate p) (n : ℕ) :
    β.partialProd (n + 1) = β.partialProd p ^ (n / p) * β.partialProd (n % p + 1) := by
  conv_lhs => rw [← Nat.div_add_mod n p]
  exact hβ.partialProd_mul_add_succ (n / p) (n % p)

/-- Any positive multiple of the period of an alternate base is also a period. -/
theorem IsAlternate.of_dvd {β : CantorRealBase} {p q : ℕ} (hβ : β.IsAlternate p)
    (hdvd : p ∣ q) (hq : 0 < q) : β.IsAlternate q := by
  obtain ⟨k, rfl⟩ := hdvd
  refine ⟨hq, fun n ↦ ?_⟩
  rw [Nat.add_comm]
  simpa only [shift_apply, Nat.mul_mod_right, shift_zero] using
    congrArg (fun γ : CantorRealBase ↦ γ n) (hβ.shift_mod (p * k))

/-! ### The greedy alphabet `A_β` -/

/-- The greedy digit alphabet `A_β = {0, ..., sup_n ⌊β_n⌋}` as a subset of `ℕ`, given directly as
`{d : ℕ | ∃ n, d ≤ Nat.floor (β n)}` so both finite and infinite alphabets are represented
without `iSup` truncation on `ℕ`. -/
def alphabet (β : CantorRealBase) : Set ℕ := {d : ℕ | ∃ n : ℕ, d ≤ Nat.floor (β n)}

/-- Definitional expansion of `alphabet`. -/
theorem alphabet_def (β : CantorRealBase) :
    β.alphabet = {d : ℕ | ∃ n : ℕ, d ≤ Nat.floor (β n)} := by rfl

@[simp, grind =]
theorem mem_alphabet_iff {β : CantorRealBase} {d : ℕ} :
    d ∈ β.alphabet ↔ ∃ n : ℕ, d ≤ Nat.floor (β n) := by rfl

/-- `0` always belongs to `β.alphabet`. -/
theorem zero_mem_alphabet (β : CantorRealBase) : 0 ∈ β.alphabet := ⟨0, Nat.zero_le _⟩

/-- Every digit `d ≤ ⌊β n⌋` belongs to `β.alphabet`. -/
theorem le_floor_mem_alphabet (β : CantorRealBase) (n : ℕ) {d : ℕ} (hd : d ≤ Nat.floor (β n)) :
    d ∈ β.alphabet := ⟨n, hd⟩

/-- The subtype `Alphabet β` corresponding to `A_β`. -/
abbrev Alphabet (β : CantorRealBase) : Type := β.alphabet

/-- Canonical `Inhabited` instance on `β.Alphabet`, witnessed by `0`. -/
instance instInhabitedAlphabet (β : CantorRealBase) : Inhabited β.Alphabet :=
  ⟨⟨0, β.zero_mem_alphabet⟩⟩

/-- Shifting a base restricts the alphabet (`(β.shift k).alphabet ⊆ β.alphabet`). -/
theorem shift_alphabet_subset (β : CantorRealBase) (k : ℕ) : (β.shift k).alphabet ⊆ β.alphabet :=
  fun _ ⟨n, hn⟩ ↦ ⟨k + n, hn⟩

/-- For a `p`-alternate base `β`, membership in `β.alphabet` depends only on `Finset.range p`. -/
theorem IsAlternate.mem_alphabet_iff {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    {d : ℕ} : d ∈ β.alphabet ↔ ∃ i < p, d ≤ Nat.floor (β i) := by
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨n % p, Nat.mod_lt n hβ.1, ?_⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩
  have hmod : β n = β (n % p) := by
    have := congrArg (fun γ : CantorRealBase ↦ γ 0) (hβ.shift_mod n)
    simpa only [shift_apply, add_zero] using this
  rwa [hmod] at hn

/-- For a `p`-alternate base `β`, the alphabet `β.alphabet` is finite. -/
theorem IsAlternate.finite_alphabet {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) :
    β.alphabet.Finite := by
  have hne : (Finset.range p).Nonempty := Finset.nonempty_range_iff.2 hβ.1.ne'
  obtain ⟨k, _, hmax⟩ := Finset.exists_max_image (Finset.range p) (fun i ↦ Nat.floor (β i)) hne
  refine (Set.finite_le_nat (Nat.floor (β k))).subset fun d hd ↦ ?_
  obtain ⟨i, hi, hid⟩ := hβ.mem_alphabet_iff.1 hd
  exact hid.trans (hmax i (Finset.mem_range.2 hi))

/-- For a `p`-alternate base `β`, the subtype `β.Alphabet` is finite. -/
theorem IsAlternate.finite_alphabet_type {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p) :
    Finite β.Alphabet :=
  hβ.finite_alphabet.to_subtype

/-- For a `p`-alternate base `β`, the alphabet `β.shift k` has the same alphabet as `β`. -/
theorem IsAlternate.shift_alphabet_eq {β : CantorRealBase} {p : ℕ} (hβ : β.IsAlternate p)
    (k : ℕ) : (β.shift k).alphabet = β.alphabet := by
  ext d
  refine ⟨fun hd ↦ β.shift_alphabet_subset k hd, fun hd ↦ ?_⟩
  obtain ⟨i, hip, hid⟩ := hβ.mem_alphabet_iff.1 hd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k ≤ p * m := ⟨k, Nat.le_mul_of_pos_left k hβ.1⟩
  refine ⟨p * m - k + i, ?_⟩
  have heq : k + (p * m - k + i) = i + p * m := by omega
  have hβ_eq : (β.shift k) (p * m - k + i) = β i := by
    rw [shift_apply, heq]
    have := congrArg (fun γ : CantorRealBase ↦ γ i) (hβ.shift_mod (p * m))
    simpa only [shift_apply, Nat.mul_mod_right, shift_zero, Nat.add_comm i (p * m)] using this
  rwa [hβ_eq]

end CantorRealBase

end Papers.arxiv_2102_07722
