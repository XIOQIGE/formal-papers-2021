module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, Greg Markowsky, "Binary
   sequences with a Ces\`aro limit", arXiv:2107.01020, https://arxiv.org/abs/2107.01020.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01020.Basic
public import Mathlib.Data.Nat.Nth

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Dyadic Interpolation and Dense Chain Extension

This module implements the van der Corput sequence `vanDerCorput`, the nested dyadic
interpolation family `interpSet D t` inside any infinite set `D ∈ cesaroFamily`, and the dense
chain extension theorem `exists_dense_chain_extension` supporting the `(1) ⇒ (2)` implication of
Theorem `uniformconvergence` in `arXiv:2107.01020`.

## Main definitions and results

- `bitRev` and `vanDerCorput`: finite binary bit-reversal and the van der Corput sequence
  $v : \mathbb{N} \to [0, 1)$, satisfying exact count $p$ in every dyadic block
  $[a 2^k, (a + 1) 2^k)$ for threshold $p / 2^k$.
- `interpSet`: for an infinite set `D ∈ cesaroFamily` and $t \in [0, 1]$, the subset
  `interpSet D t := Nat.nth (· ∈ D) '' {m : ℕ | vanDerCorput m < t}` satisfies
  `interpSet D t ⊆ D`, `interpSet D t ∈ cesaroFamily`, and
  `cesaroLimit (interpSet D t) = t * cesaroLimit D`, monotonically in $t$.
- `gapLower`, `gapUpper`, `gapInterpolant`, and `exists_dense_chain_extension`: any chain
  `T ⊆ cesaroFamily` satisfying Condition `(1)` of Theorem `uniformconvergence` extends to a
  chain `U ⊆ cesaroFamily` with `T ⊆ U` and `[0, 1] ⊆ closure (cesaroLimit '' U)`.

All declarations rely exclusively on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_01020

open Filter Set
open scoped Topology

/-! ### Bit reversal and the van der Corput sequence -/

/-- Reversal of the lowest `k` binary digits of a natural number `r`. -/
@[expose] def bitRev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => (r % 2) * 2 ^ k + bitRev k (r / 2)

/-- Unfolding formula for `bitRev` at precision `0`. -/
@[simp] lemma bitRev_zero (r : ℕ) : bitRev 0 r = 0 := rfl

/-- Unfolding formula for `bitRev` at precision `k + 1`. -/
@[simp] lemma bitRev_succ (k r : ℕ) :
    bitRev (k + 1) r = (r % 2) * 2 ^ k + bitRev k (r / 2) := rfl

/-- Every `k`-bit reversal lies strictly below `2 ^ k`. -/
lemma bitRev_lt (k r : ℕ) : bitRev k r < 2 ^ k := by
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    rw [bitRev_succ, pow_succ']
    have hrem : r % 2 ≤ 1 := by omega
    have hrec : bitRev k (r / 2) < 2 ^ k := ih (r / 2)
    nlinarith

/-- On numbers strictly below `2 ^ k`, `bitRev k` is injective. -/
lemma bitRev_injOn (k : ℕ) : (Set.Iio (2 ^ k)).InjOn (bitRev k) := by
  induction k with
  | zero =>
    intro r₁ hr₁ r₂ hr₂ _
    simp only [Set.mem_Iio, pow_zero] at hr₁ hr₂
    omega
  | succ k ih =>
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Set.mem_Iio] at hr₁ hr₂
    rw [bitRev_succ, bitRev_succ, Nat.mul_comm (r₁ % 2), Nat.mul_comm (r₂ % 2)] at heq
    have hlt₁ : bitRev k (r₁ / 2) < 2 ^ k := bitRev_lt k (r₁ / 2)
    have hlt₂ : bitRev k (r₂ / 2) < 2 ^ k := bitRev_lt k (r₂ / 2)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : r₁ % 2 = r₂ % 2 := by
      have h1 := congrArg (· / 2 ^ k) heq
      rwa [Nat.mul_add_div hpos, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hlt₁, Nat.div_eq_of_lt hlt₂, add_zero, add_zero] at h1
    have hmod : bitRev k (r₁ / 2) = bitRev k (r₂ / 2) := by
      have h2 := congrArg (· % 2 ^ k) heq
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt₁, Nat.mod_eq_of_lt hlt₂] at h2
    have h1lt : r₁ / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [pow_succ'] at hr₁; linarith)
    have h2lt : r₂ / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [pow_succ'] at hr₂; linarith)
    have hhalf : r₁ / 2 = r₂ / 2 := ih h1lt h2lt hmod
    have := Nat.div_add_mod r₁ 2
    have := Nat.div_add_mod r₂ 2
    omega

/-- `bitRev k` permutes `Finset.range (2 ^ k)`. -/
lemma image_bitRev_range (k : ℕ) :
    (Finset.range (2 ^ k)).image (bitRev k) = Finset.range (2 ^ k) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    exact Finset.mem_range.mpr (bitRev_lt k r)
  · rw [Finset.card_image_of_injOn]
    simpa only [Finset.coe_range] using bitRev_injOn k

/-- The van der Corput sequence $v : \mathbb{N} \to [0, 1)$, defined by reversing the binary digits
of $m$ after the binary point: $v(0) = 0$ and
$v(m) = \frac{m \bmod 2}{2} + \frac{v(\lfloor m / 2 \rfloor)}{2}$ for $m \ge 1$. -/
@[expose] noncomputable def vanDerCorput : ℕ → ℝ
  | 0 => 0
  | m + 1 => (((m + 1) % 2 : ℕ) : ℝ) / 2 + vanDerCorput ((m + 1) / 2) / 2

/-- Value of `vanDerCorput` at `0`. -/
@[simp] lemma vanDerCorput_zero : vanDerCorput 0 = 0 := by
  simp [vanDerCorput]

/-- Recursive equation for `vanDerCorput` at all `m : ℕ`. -/
lemma vanDerCorput_eq (m : ℕ) :
    vanDerCorput m = ((m % 2 : ℕ) : ℝ) / 2 + vanDerCorput (m / 2) / 2 := by
  cases m with
  | zero => simp
  | succ m => rw [vanDerCorput]

/-- Nonnegativity of `vanDerCorput`. -/
lemma vanDerCorput_nonneg (m : ℕ) : 0 ≤ vanDerCorput m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [vanDerCorput_eq]
      have hrec : 0 ≤ vanDerCorput ((m + 1) / 2) := ih ((m + 1) / 2) (by omega)
      positivity

/-- Every term of `vanDerCorput` is strictly less than `1`. -/
lemma vanDerCorput_lt_one (m : ℕ) : vanDerCorput m < 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [vanDerCorput_eq]
      have hrem : (((m + 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : (m + 1) % 2 ≤ 1)
      have hrec : vanDerCorput ((m + 1) / 2) < 1 := ih ((m + 1) / 2) (by omega)
      linarith

/-- One-step binary decomposition formula for `vanDerCorput`. -/
lemma vanDerCorput_two_mul_add (q : ℕ) {b : ℕ} (hb : b < 2) :
    vanDerCorput (2 * q + b) = (b : ℝ) / 2 + vanDerCorput q / 2 := by
  rw [vanDerCorput_eq]
  have hmod : (2 * q + b) % 2 = b := by omega
  have hdiv : (2 * q + b) / 2 = q := by omega
  rw [hmod, hdiv]

/-- Dyadic block shift identity for `vanDerCorput`: for `r < 2 ^ k`,
`vanDerCorput (a * 2 ^ k + r) = vanDerCorput r + vanDerCorput a / 2 ^ k`. -/
lemma vanDerCorput_add_mul_pow_two {k a r : ℕ} (hr : r < 2 ^ k) :
    vanDerCorput (a * 2 ^ k + r) = vanDerCorput r + vanDerCorput a / (2 ^ k : ℝ) := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hr
    subst hr
    simp
  | succ k ih =>
    have hdivmod := Nat.div_add_mod r 2
    have hsplit : a * 2 ^ (k + 1) + r = 2 * (a * 2 ^ k + r / 2) + r % 2 := by
      rw [pow_succ']
      linarith
    have hr' : r / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [pow_succ'] at hr; linarith)
    rw [hsplit, vanDerCorput_two_mul_add _ (Nat.mod_lt r (by decide)), ih hr']
    have hrec : vanDerCorput r = ((r % 2 : ℕ) : ℝ) / 2 + vanDerCorput (r / 2) / 2 :=
      vanDerCorput_eq r
    rw [hrec, pow_succ]
    ring

/-- On `r < 2 ^ k`, `vanDerCorput r` equals `(bitRev k r : ℝ) / 2 ^ k`. -/
lemma vanDerCorput_eq_bitRev_div {k r : ℕ} (hr : r < 2 ^ k) :
    vanDerCorput r = (bitRev k r : ℝ) / (2 ^ k : ℝ) := by
  induction k generalizing r with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hr
    subst hr
    simp
  | succ k ih =>
    have hr' : r / 2 < 2 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr (by rw [pow_succ'] at hr; linarith)
    rw [vanDerCorput_eq, ih hr', bitRev_succ]
    push_cast
    rw [pow_succ]
    field_simp

/-- Threshold equivalence in a `2 ^ k`-block: `vanDerCorput (a * 2 ^ k + r) < p / 2 ^ k`
if and only if `bitRev k r < p`. -/
lemma vanDerCorput_add_mul_lt_dyadic_iff {k a r p : ℕ} (hr : r < 2 ^ k) :
    vanDerCorput (a * 2 ^ k + r) < (p : ℝ) / (2 ^ k : ℝ) ↔ bitRev k r < p := by
  rw [vanDerCorput_add_mul_pow_two hr, vanDerCorput_eq_bitRev_div hr, ← add_div]
  have hpos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  rw [div_lt_div_iff_of_pos_right hpos]
  constructor
  · intro hlt
    have h0 : 0 ≤ vanDerCorput a := vanDerCorput_nonneg a
    have hcast : (bitRev k r : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hcast
  · intro hlt
    have h1 : vanDerCorput a < 1 := vanDerCorput_lt_one a
    have hcast : (bitRev k r : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith

/-- Every `2 ^ k`-block `[a * 2 ^ k, (a + 1) * 2 ^ k)` contains exactly `p` indices `m` with
`vanDerCorput m < p / 2 ^ k`, whenever `p ≤ 2 ^ k`. -/
lemma ncard_Ico_vanDerCorput (k a p : ℕ) (hp : p ≤ 2 ^ k) :
    ({m : ℕ | m ∈ Set.Ico (a * 2 ^ k) ((a + 1) * 2 ^ k) ∧
      vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard = p := by
  let S : Set ℕ := {r : ℕ | r < 2 ^ k ∧ bitRev k r < p}
  let f : ℕ → ℕ := fun r ↦ a * 2 ^ k + r
  have hf_img : f '' S = {m : ℕ | m ∈ Set.Ico (a * 2 ^ k) ((a + 1) * 2 ^ k) ∧
      vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} := by
    ext m
    constructor
    · rintro ⟨r, ⟨hr, hbit⟩, rfl⟩
      refine ⟨⟨Nat.le_add_right _ _, ?_⟩, (vanDerCorput_add_mul_lt_dyadic_iff hr).mpr hbit⟩
      dsimp [f]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · rintro ⟨⟨hm_lo, hm_hi⟩, hlt⟩
      have hr : m - a * 2 ^ k < 2 ^ k := by
        rw [Nat.add_mul, Nat.one_mul] at hm_hi
        omega
      refine ⟨m - a * 2 ^ k, ⟨hr, ?_⟩, Nat.add_sub_of_le hm_lo⟩
      rw [← vanDerCorput_add_mul_lt_dyadic_iff hr, Nat.add_sub_of_le hm_lo]
      exact hlt
  have hrev_img : bitRev k '' S = Set.Iio p := by
    ext y
    constructor
    · rintro ⟨r, ⟨_, hbit⟩, rfl⟩
      exact hbit
    · intro hy
      have hy_range : y ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (lt_of_lt_of_le hy hp)
      rw [← image_bitRev_range k] at hy_range
      rcases Finset.mem_image.mp hy_range with ⟨r, hr, rfl⟩
      exact ⟨r, ⟨Finset.mem_range.mp hr, hy⟩, rfl⟩
  have hinj_f : S.InjOn f := fun _ _ _ _ h ↦ add_left_cancel h
  have hinj_rev : S.InjOn (bitRev k) :=
    (bitRev_injOn k).mono (fun _ hr ↦ hr.1)
  rw [← hf_img, hinj_f.ncard_image, ← hinj_rev.ncard_image,
    hrev_img, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]

/-- Initial-segment count on `[0, q * 2 ^ k)`: exactly `q * p` indices have
`vanDerCorput m < p / 2 ^ k`, whenever `p ≤ 2 ^ k`. -/
lemma ncard_Iio_mul_vanDerCorput (k q p : ℕ) (hp : p ≤ 2 ^ k) :
    ({m : ℕ | m < q * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard = q * p := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hunion : {m : ℕ | m < (q + 1) * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} =
        {m : ℕ | m < q * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} ∪
        {m : ℕ | m ∈ Set.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k) ∧
          vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico]
      rw [Nat.add_mul, Nat.one_mul]
      by_cases hm : m < q * 2 ^ k
      · simp [hm, hm.trans_le (Nat.le_add_right _ _)]
      · simp [hm, not_lt.mp hm]
    have hdisj : Disjoint
        {m : ℕ | m < q * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}
        {m : ℕ | m ∈ Set.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k) ∧
          vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} := by
      rw [Set.disjoint_left]
      rintro m ⟨hm₁, _⟩ ⟨⟨hm₂, _⟩, _⟩
      omega
    have hfin₁ : ({m : ℕ | m < q * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).Finite :=
      (Set.finite_Iio (q * 2 ^ k)).subset fun _ h ↦ h.1
    have hfin₂ : ({m : ℕ | m ∈ Set.Ico (q * 2 ^ k) ((q + 1) * 2 ^ k) ∧
        vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).Finite :=
      (Set.finite_Ico (q * 2 ^ k) ((q + 1) * 2 ^ k)).subset fun _ h ↦ h.1
    rw [hunion, Set.ncard_union_eq hdisj hfin₁ hfin₂, ih, ncard_Ico_vanDerCorput k q p hp,
      Nat.add_mul, Nat.one_mul]

/-- Discrepancy bound on any prefix `[0, M)`: the number of `m < M` with
`vanDerCorput m < p / 2 ^ k` differs from `(p / 2 ^ k) * M` by at most `2 ^ k`. -/
lemma abs_ncard_Iio_vanDerCorput_sub_le (k M p : ℕ) (hp : p ≤ 2 ^ k) :
    |(({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard : ℝ) -
      ((p : ℝ) / (2 ^ k : ℝ)) * (M : ℝ)| ≤ (2 ^ k : ℝ) := by
  let q := M / 2 ^ k
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hq_lo : q * 2 ^ k ≤ M := Nat.div_mul_le_self M (2 ^ k)
  have hq_hi : M ≤ (q + 1) * 2 ^ k := by
    have hmod := Nat.div_add_mod' M (2 ^ k)
    have hmod_lt := Nat.mod_lt M hpos
    rw [Nat.add_mul, Nat.one_mul]
    change q * 2 ^ k + M % 2 ^ k = M at hmod
    omega
  have hsub_lo : {m : ℕ | m < q * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} ⊆
      {m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} :=
    fun m hm ↦ ⟨hm.1.trans_le hq_lo, hm.2⟩
  have hsub_hi : {m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} ⊆
      {m : ℕ | m < (q + 1) * 2 ^ k ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)} :=
    fun m hm ↦ ⟨hm.1.trans_le hq_hi, hm.2⟩
  have hfin_M : ({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).Finite :=
    (Set.finite_Iio M).subset fun _ h ↦ h.1
  have hfin_hi : ({m : ℕ | m < (q + 1) * 2 ^ k ∧
      vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).Finite :=
    (Set.finite_Iio ((q + 1) * 2 ^ k)).subset fun _ h ↦ h.1
  have hcard_lo : q * p ≤ ({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard := by
    rw [← ncard_Iio_mul_vanDerCorput k q p hp]
    exact Set.ncard_le_ncard hsub_lo hfin_M
  have hcard_hi : ({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard ≤
      (q + 1) * p := by
    rw [← ncard_Iio_mul_vanDerCorput k (q + 1) p hp]
    exact Set.ncard_le_ncard hsub_hi hfin_hi
  have hcard_loR : (q : ℝ) * (p : ℝ) ≤
      (({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard : ℝ) := by
    exact_mod_cast hcard_lo
  have hcard_hiR :
      (({m : ℕ | m < M ∧ vanDerCorput m < (p : ℝ) / (2 ^ k : ℝ)}).ncard : ℝ) ≤
        ((q : ℝ) + 1) * (p : ℝ) := by
    exact_mod_cast hcard_hi
  have hpow_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hrat_lo : (q : ℝ) * (p : ℝ) ≤ ((p : ℝ) / (2 ^ k : ℝ)) * (M : ℝ) := by
    have hMq : (q : ℝ) * (2 ^ k : ℝ) ≤ (M : ℝ) := by exact_mod_cast hq_lo
    calc (q : ℝ) * (p : ℝ) = ((p : ℝ) / (2 ^ k : ℝ)) * ((q : ℝ) * (2 ^ k : ℝ)) := by
          field_simp
      _ ≤ ((p : ℝ) / (2 ^ k : ℝ)) * (M : ℝ) := by gcongr
  have hrat_hi : ((p : ℝ) / (2 ^ k : ℝ)) * (M : ℝ) ≤ ((q : ℝ) + 1) * (p : ℝ) := by
    have hMq : (M : ℝ) ≤ ((q : ℝ) + 1) * (2 ^ k : ℝ) := by exact_mod_cast hq_hi
    calc ((p : ℝ) / (2 ^ k : ℝ)) * (M : ℝ)
        ≤ ((p : ℝ) / (2 ^ k : ℝ)) * (((q : ℝ) + 1) * (2 ^ k : ℝ)) := by gcongr
      _ = ((q : ℝ) + 1) * (p : ℝ) := by field_simp
  have hpR : (p : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast hp
  rw [abs_le]
  constructor <;> linarith

/-! ### Dyadic interpolation `interpSet` inside infinite sets in $\mathcal{F}$ -/

/-- The interpolation subset `interpSet D t ⊆ D` for threshold `t : ℝ`, obtained by selecting
those indices `m` in the increasing enumeration `Nat.nth (· ∈ D)` where `vanDerCorput m < t`. -/
@[expose] noncomputable def interpSet (D : Set ℕ) (t : ℝ) : Set ℕ :=
  Nat.nth (· ∈ D) '' {m : ℕ | vanDerCorput m < t}

/-- Unfolding formula for `interpSet`. -/
lemma interpSet_def (D : Set ℕ) (t : ℝ) :
    interpSet D t = Nat.nth (· ∈ D) '' {m : ℕ | vanDerCorput m < t} := rfl

/-- Membership characterization for `interpSet`. -/
@[simp] lemma mem_interpSet_iff {D : Set ℕ} {t : ℝ} {n : ℕ} :
    n ∈ interpSet D t ↔ ∃ m : ℕ, vanDerCorput m < t ∧ Nat.nth (· ∈ D) m = n := Iff.rfl

/-- Monotonicity of `interpSet D` in the threshold `t`. -/
lemma interpSet_mono {D : Set ℕ} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    interpSet D t₁ ⊆ interpSet D t₂ := by
  rintro n ⟨m, hm, rfl⟩
  exact ⟨m, lt_of_lt_of_le hm h, rfl⟩

/-- Every `interpSet D t` is contained in `D` when `D` is infinite. -/
lemma interpSet_subset {D : Set ℕ} (hD : D.Infinite) (t : ℝ) :
    interpSet D t ⊆ D := by
  rintro n ⟨m, _, rfl⟩
  exact Nat.nth_mem_of_infinite hD m

/-- For `t ≤ 0`, `interpSet D t = ∅`. -/
lemma interpSet_eq_empty_of_nonpos (D : Set ℕ) {t : ℝ} (ht : t ≤ 0) :
    interpSet D t = ∅ := by
  ext n
  simp only [mem_interpSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro m hm _
  exact absurd (lt_of_lt_of_le hm ht) (not_lt_of_ge (vanDerCorput_nonneg m))

/-- For `1 ≤ t` and infinite `D`, `interpSet D t = D`. -/
lemma interpSet_eq_self_of_one_le {D : Set ℕ} (hD : D.Infinite) {t : ℝ} (ht : 1 ≤ t) :
    interpSet D t = D := by
  refine Set.Subset.antisymm (interpSet_subset hD t) fun n hn ↦ ?_
  have hrange : Set.range (Nat.nth (· ∈ D)) = D :=
    Nat.range_nth_of_infinite (p := fun x ↦ x ∈ D) hD
  rcases hrange ▸ hn with ⟨m, rfl⟩
  exact ⟨m, lt_of_lt_of_le (vanDerCorput_lt_one m) ht, rfl⟩

private lemma ncard_nth_image_inter_Iic {D : Set ℕ} (hD : D.Infinite) (S : Set ℕ) (N : ℕ) :
    ∃ M : ℕ, (D ∩ Set.Iic N).ncard = M ∧
      ((Nat.nth (· ∈ D) '' S) ∩ Set.Iic N).ncard = (S ∩ Set.Iio M).ncard := by
  classical
  let M := Nat.count (fun x ↦ x ∈ D) (N + 1)
  have hiff : ∀ m : ℕ, Nat.nth (· ∈ D) m ≤ N ↔ m < M := fun m ↦ by
    rw [← Nat.lt_succ_iff]
    exact (Nat.lt_nth_iff_count_lt (p := fun x ↦ x ∈ D) hD).symm
  have himg : ∀ T : Set ℕ,
      (Nat.nth (· ∈ D) '' T) ∩ Set.Iic N = Nat.nth (· ∈ D) '' (T ∩ Set.Iio M) := by
    intro T
    ext x
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Iic, Set.mem_Iio]
    constructor
    · rintro ⟨⟨m, hmT, rfl⟩, hmN⟩
      exact ⟨m, ⟨hmT, (hiff m).mp hmN⟩, rfl⟩
    · rintro ⟨m, ⟨hmT, hmM⟩, rfl⟩
      exact ⟨⟨m, hmT, rfl⟩, (hiff m).mpr hmM⟩
  have hinj : Function.Injective (Nat.nth (· ∈ D)) := Nat.nth_injective hD
  refine ⟨M, ?_, ?_⟩
  · have hD_eq : D = Nat.nth (· ∈ D) '' Set.univ := by
      rw [Set.image_univ, Nat.range_nth_of_infinite (p := fun x ↦ x ∈ D) hD]
      rfl
    conv_lhs => rw [hD_eq]
    rw [himg Set.univ, Set.univ_inter, Set.ncard_image_of_injective _ hinj,
      ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
  · rw [himg S, Set.ncard_image_of_injective _ hinj]

private lemma prefixCardIcc_le_ncard_Iic (A : Set ℕ) (N : ℕ) :
    Dynamics.prefixCardIcc A N ≤ (A ∩ Set.Iic N).ncard := by
  rw [Dynamics.prefixCardIcc_def]
  exact Set.ncard_le_ncard (fun x ⟨hxA, _, hxN⟩ ↦ ⟨hxA, hxN⟩)
    ((Set.finite_Iic N).subset Set.inter_subset_right)

private lemma ncard_Iic_le_prefixCardIcc_add_one (A : Set ℕ) (N : ℕ) :
    (A ∩ Set.Iic N).ncard ≤ Dynamics.prefixCardIcc A N + 1 := by
  have hsub : A ∩ Set.Iic N ⊆ (A ∩ Set.Icc 1 N) ∪ {0} := fun x ⟨hxA, hxN⟩ ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · exact Or.inr rfl
    · exact Or.inl ⟨hxA, Nat.pos_of_ne_zero hx0, hxN⟩
  have hfin : (A ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  calc (A ∩ Set.Iic N).ncard
      ≤ ((A ∩ Set.Icc 1 N) ∪ {0}).ncard :=
        Set.ncard_le_ncard hsub (hfin.union (Set.finite_singleton 0))
    _ ≤ (A ∩ Set.Icc 1 N).ncard + ({0} : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = Dynamics.prefixCardIcc A N + 1 := by
        rw [Dynamics.prefixCardIcc_def, Set.ncard_singleton]

/-- Quantitative prefix estimate for dyadic interpolation: for any infinite `D : Set ℕ`,
`p ≤ 2 ^ k`, and `N ≥ 1`, `partialAvg (interpSet D (p / 2 ^ k)) N` differs from
`(p / 2 ^ k) * partialAvg D N` by at most `(2 ^ k + 2) / N`. -/
lemma abs_partialAvg_interpSet_dyadic_sub_le {D : Set ℕ} (hD : D.Infinite)
    (k p : ℕ) (hp : p ≤ 2 ^ k) {N : ℕ} (hN : 1 ≤ N) :
    |partialAvg (interpSet D ((p : ℝ) / (2 ^ k : ℝ))) N -
      ((p : ℝ) / (2 ^ k : ℝ)) * partialAvg D N| ≤ ((2 ^ k : ℝ) + 2) / (N : ℝ) := by
  let r : ℝ := (p : ℝ) / (2 ^ k : ℝ)
  let A : Set ℕ := interpSet D r
  let S : Set ℕ := {m : ℕ | vanDerCorput m < r}
  obtain ⟨M, hDM, hAM⟩ := ncard_nth_image_inter_Iic hD S N
  have hA_lo : (Dynamics.prefixCardIcc A N : ℝ) ≤ ((A ∩ Set.Iic N).ncard : ℝ) := by
    exact_mod_cast prefixCardIcc_le_ncard_Iic A N
  have hA_hi : ((A ∩ Set.Iic N).ncard : ℝ) ≤ (Dynamics.prefixCardIcc A N : ℝ) + 1 := by
    exact_mod_cast ncard_Iic_le_prefixCardIcc_add_one A N
  have hD_lo : (Dynamics.prefixCardIcc D N : ℝ) ≤ (M : ℝ) := by
    rw [← hDM]
    exact_mod_cast prefixCardIcc_le_ncard_Iic D N
  have hD_hi : (M : ℝ) ≤ (Dynamics.prefixCardIcc D N : ℝ) + 1 := by
    rw [← hDM]
    exact_mod_cast ncard_Iic_le_prefixCardIcc_add_one D N
  have hS_eq : (A ∩ Set.Iic N).ncard = ({m : ℕ | m < M ∧ vanDerCorput m < r}).ncard := by
    have heq : S ∩ Set.Iio M = {m : ℕ | m < M ∧ vanDerCorput m < r} := by
      ext m
      simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio, and_comm]
    dsimp [A]
    rw [interpSet_def, hAM, heq]
  have hdisc := abs_ncard_Iio_vanDerCorput_sub_le k M p hp
  rw [← hS_eq] at hdisc
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    rw [div_le_one (by positivity)]
    exact_mod_cast hp
  have hM_mul_lo : r * (Dynamics.prefixCardIcc D N : ℝ) ≤ r * (M : ℝ) := by gcongr
  have hM_mul_hi : r * (M : ℝ) ≤ r * (Dynamics.prefixCardIcc D N : ℝ) + 1 := by
    calc r * (M : ℝ) ≤ r * ((Dynamics.prefixCardIcc D N : ℝ) + 1) := by gcongr
      _ = r * (Dynamics.prefixCardIcc D N : ℝ) + r := by ring
      _ ≤ r * (Dynamics.prefixCardIcc D N : ℝ) + 1 := by linarith
  have hnum : |(Dynamics.prefixCardIcc A N : ℝ) - r * (Dynamics.prefixCardIcc D N : ℝ)| ≤
      (2 ^ k : ℝ) + 2 := by
    rw [abs_le] at hdisc ⊢
    constructor <;> linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  rw [partialAvg_def, partialAvg_def, show r * ((Dynamics.prefixCardIcc D N : ℝ) / (N : ℝ)) =
    (r * (Dynamics.prefixCardIcc D N : ℝ)) / (N : ℝ) by ring, ← sub_div, abs_div,
    abs_of_pos hNpos]
  exact div_le_div_of_nonneg_right hnum hNpos.le

/-- Dyadic-rational case of `interpSet`: for infinite `D ∈ cesaroFamily` and `p ≤ 2 ^ k`,
`interpSet D (p / 2 ^ k) ∈ cesaroFamily` with limit `(p / 2 ^ k) * cesaroLimit D`. -/
lemma interpSet_mem_cesaroFamily_dyadic {D : Set ℕ} (hD : D ∈ cesaroFamily) (hDinf : D.Infinite)
    (k p : ℕ) (hp : p ≤ 2 ^ k) :
    interpSet D ((p : ℝ) / (2 ^ k : ℝ)) ∈ cesaroFamily ∧
      cesaroLimit (interpSet D ((p : ℝ) / (2 ^ k : ℝ))) =
        ((p : ℝ) / (2 ^ k : ℝ)) * cesaroLimit D := by
  let r : ℝ := (p : ℝ) / (2 ^ k : ℝ)
  have hD_lim : Tendsto (partialAvg D) atTop (𝓝 (cesaroLimit D)) :=
    tendsto_partialAvg_cesaroLimit hD
  have hr_lim : Tendsto (fun N ↦ r * partialAvg D N) atTop (𝓝 (r * cesaroLimit D)) :=
    tendsto_const_nhds.mul hD_lim
  have herr_lim : Tendsto (fun N : ℕ ↦ ((2 ^ k : ℝ) + 2) / (N : ℝ)) atTop (𝓝 0) := by
    have h0 := (tendsto_one_div_atTop_nhds_zero_nat).const_mul ((2 ^ k : ℝ) + 2)
    simpa only [mul_one_div, mul_zero] using h0
  have hdiff_lim : Tendsto (fun N : ℕ ↦ partialAvg (interpSet D r) N - r * partialAvg D N)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun N ↦ ?_) herr_lim
    cases N with
    | zero => simp
    | succ N => exact abs_partialAvg_interpSet_dyadic_sub_le hDinf k p hp (Nat.succ_pos N)
  have h_lim : Tendsto (partialAvg (interpSet D r)) atTop (𝓝 (r * cesaroLimit D)) := by
    have hsum := hdiff_lim.add hr_lim
    rw [zero_add] at hsum
    exact hsum.congr fun N ↦ by ring
  exact mem_cesaroFamily_and_cesaroLimit_eq_of_tendsto h_lim

/-- Main interpolation theorem: for any infinite `D ∈ cesaroFamily` and any `t ∈ [0, 1]`,
`interpSet D t ∈ cesaroFamily` and `cesaroLimit (interpSet D t) = t * cesaroLimit D`. -/
theorem interpSet_mem_cesaroFamily {D : Set ℕ} (hD : D ∈ cesaroFamily) (hDinf : D.Infinite)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    interpSet D t ∈ cesaroFamily ∧ cesaroLimit (interpSet D t) = t * cesaroLimit D := by
  rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
  · rw [interpSet_eq_self_of_one_le hDinf le_rfl, one_mul]
    exact ⟨hD, rfl⟩
  · have hD_nonneg : 0 ≤ cesaroLimit D := cesaroLimit_nonneg D
    have hD_le_one : cesaroLimit D ≤ 1 := cesaroLimit_le_one D
    have hlow : t * cesaroLimit D ≤ lowerCesaro (interpSet D t) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      let p : ℕ := Nat.floor (t * ((2 ^ k : ℕ) : ℝ))
      have hp_lt_2k : p < 2 ^ k := by
        rw [Nat.floor_lt (mul_nonneg ht.1 h2k_pos.le)]
        exact (mul_lt_iff_lt_one_left h2k_pos).mpr ht_lt
      have hp_le : p ≤ 2 ^ k := hp_lt_2k.le
      have hp_real : (p : ℝ) ≤ t * ((2 ^ k : ℕ) : ℝ) ∧ t * ((2 ^ k : ℕ) : ℝ) < (p : ℝ) + 1 :=
        ⟨Nat.floor_le (mul_nonneg ht.1 h2k_pos.le), Nat.lt_floor_add_one _⟩
      have hdiv_le : (p : ℝ) / ((2 ^ k : ℕ) : ℝ) ≤ t := (div_le_iff₀ h2k_pos).mpr hp_real.1
      have hsub : interpSet D ((p : ℝ) / (2 ^ k : ℝ)) ⊆ interpSet D t :=
        interpSet_mono (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hdiv_le)
      have hdy := interpSet_mem_cesaroFamily_dyadic hD hDinf k p hp_le
      have hmono : ((p : ℝ) / (2 ^ k : ℝ)) * cesaroLimit D ≤ lowerCesaro (interpSet D t) := by
        rw [← hdy.2, cesaroLimit_eq_lowerCesaro hdy.1]
        exact lowerCesaro_mono hsub
      have hgap : t - (p : ℝ) / (2 ^ k : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow, sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        push_cast at hp_real
        linarith [hp_real.2]
      have hmul_gap : (t - (p : ℝ) / (2 ^ k : ℝ)) * cesaroLimit D ≤ ε := by
        calc (t - (p : ℝ) / (2 ^ k : ℝ)) * cesaroLimit D
            ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul hgap hD_le_one hD_nonneg (by positivity)
          _ ≤ ε := by linarith
      linarith
    have hupp : upperCesaro (interpSet D t) ≤ t * cesaroLimit D := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
      have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      let p : ℕ := Nat.floor (t * ((2 ^ k : ℕ) : ℝ))
      have hp_lt_2k : p < 2 ^ k := by
        rw [Nat.floor_lt (mul_nonneg ht.1 h2k_pos.le)]
        exact (mul_lt_iff_lt_one_left h2k_pos).mpr ht_lt
      have hp1_le : p + 1 ≤ 2 ^ k := hp_lt_2k
      have hp_real : (p : ℝ) ≤ t * ((2 ^ k : ℕ) : ℝ) ∧ t * ((2 ^ k : ℕ) : ℝ) < (p : ℝ) + 1 :=
        ⟨Nat.floor_le (mul_nonneg ht.1 h2k_pos.le), Nat.lt_floor_add_one _⟩
      have hle_div : t ≤ ((p + 1 : ℕ) : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
        rw [le_div_iff₀ h2k_pos, Nat.cast_add, Nat.cast_one]
        exact hp_real.2.le
      have hsub : interpSet D t ⊆ interpSet D (((p + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) :=
        interpSet_mono (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hle_div)
      have hdy := interpSet_mem_cesaroFamily_dyadic hD hDinf k (p + 1) hp1_le
      have hmono : upperCesaro (interpSet D t) ≤
          (((p + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) * cesaroLimit D := by
        rw [← hdy.2, cesaroLimit_eq_upperCesaro hdy.1]
        exact upperCesaro_mono hsub
      have hgap : (((p + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) - t ≤ (1 / 2 : ℝ) ^ k := by
        rw [one_div_pow, sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        push_cast at hp_real ⊢
        have h1 : (p : ℝ) + 1 ≤ t * (2 ^ k : ℝ) + 1 := by linarith [hp_real.1]
        have h2 : (1 : ℝ) / (2 ^ k : ℝ) * (2 ^ k : ℝ) = 1 := by field_simp
        linarith
      have hmul_gap : ((((p + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) - t) * cesaroLimit D ≤ ε := by
        calc ((((p + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) - t) * cesaroLimit D
            ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul hgap hD_le_one hD_nonneg (by positivity)
          _ ≤ ε := by linarith
      linarith
    have heq : lowerCesaro (interpSet D t) = upperCesaro (interpSet D t) :=
      le_antisymm (lowerCesaro_le_upperCesaro _) (hupp.trans hlow)
    have hmem : interpSet D t ∈ cesaroFamily := mem_cesaroFamily_iff_lower_eq_upper.mpr heq
    refine ⟨hmem, ?_⟩
    rw [cesaroLimit_eq_upperCesaro hmem]
    exact le_antisymm hupp (hlow.trans_eq heq)

/-- Membership projection of `interpSet_mem_cesaroFamily`. -/
lemma interpSet_mem_cesaroFamily_mem {D : Set ℕ} (hD : D ∈ cesaroFamily) (hDinf : D.Infinite)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : interpSet D t ∈ cesaroFamily :=
  (interpSet_mem_cesaroFamily hD hDinf ht).1

/-- Cesàro-limit projection of `interpSet_mem_cesaroFamily`. -/
lemma cesaroLimit_interpSet {D : Set ℕ} (hD : D ∈ cesaroFamily) (hDinf : D.Infinite)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    cesaroLimit (interpSet D t) = t * cesaroLimit D :=
  (interpSet_mem_cesaroFamily hD hDinf ht).2

/-! ### Gap sets and dense chain extension -/

/-- Lower gap envelope $\bigcup \{A \in \mathcal{T} \mid \nu(A) < t\}$ for a chain $\mathcal{T}$
and threshold $t \in \mathbb{R}$. -/
@[expose] def gapLower (T : Set (Set ℕ)) (t : ℝ) : Set ℕ :=
  ⋃₀ {A ∈ T | cesaroLimit A < t}

/-- Upper gap envelope $\bigcap \{A \in \mathcal{T} \mid t < \nu(A)\}$ for a chain $\mathcal{T}$
and threshold $t \in \mathbb{R}$. -/
@[expose] def gapUpper (T : Set (Set ℕ)) (t : ℝ) : Set ℕ :=
  ⋂₀ {A ∈ T | t < cesaroLimit A}

/-- Dyadic-interpolated midpoint/section set filling the gap `(gapLower T t, gapUpper T t)` at
level `t`. -/
@[expose] noncomputable def gapInterpolant (T : Set (Set ℕ)) (t : ℝ) : Set ℕ :=
  gapLower T t ∪ interpSet (gapUpper T t \ gapLower T t)
    ((t - cesaroLimit (gapLower T t)) /
      (cesaroLimit (gapUpper T t) - cesaroLimit (gapLower T t)))

/-- Unfolding formula for `gapLower`. -/
lemma gapLower_def (T : Set (Set ℕ)) (t : ℝ) :
    gapLower T t = ⋃₀ {A ∈ T | cesaroLimit A < t} := rfl

/-- Unfolding formula for `gapUpper`. -/
lemma gapUpper_def (T : Set (Set ℕ)) (t : ℝ) :
    gapUpper T t = ⋂₀ {A ∈ T | t < cesaroLimit A} := rfl

/-- Unfolding formula for `gapInterpolant`. -/
lemma gapInterpolant_def (T : Set (Set ℕ)) (t : ℝ) :
    gapInterpolant T t = gapLower T t ∪ interpSet (gapUpper T t \ gapLower T t)
      ((t - cesaroLimit (gapLower T t)) /
        (cesaroLimit (gapUpper T t) - cesaroLimit (gapLower T t))) := rfl

/-- `gapLower T t` belongs to `chainClosure T`. -/
lemma gapLower_mem_chainClosure (T : Set (Set ℕ)) (t : ℝ) :
    gapLower T t ∈ chainClosure T :=
  Or.inl ⟨{A ∈ T | cesaroLimit A < t}, fun _ h ↦ h.1, rfl⟩

/-- `gapUpper T t` belongs to `chainClosure T`. -/
lemma gapUpper_mem_chainClosure (T : Set (Set ℕ)) (t : ℝ) :
    gapUpper T t ∈ chainClosure T :=
  Or.inr ⟨{A ∈ T | t < cesaroLimit A}, fun _ h ↦ h.1, rfl⟩

/-- For any chain `T ⊆ cesaroFamily`, `gapLower T t ⊆ gapUpper T t`. -/
lemma gapLower_subset_gapUpper {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily)
    (hT : IsChain (· ⊆ ·) T) (t : ℝ) : gapLower T t ⊆ gapUpper T t := by
  refine Set.sUnion_subset fun A ⟨hAT, hAlt⟩ ↦ Set.subset_sInter fun C ⟨hCT, hCgt⟩ ↦ ?_
  by_cases hEq : A = C
  · exact hEq.le
  · rcases hT hAT hCT hEq with hAC | hCA
    · exact hAC
    · have hle : cesaroLimit C ≤ cesaroLimit A := cesaroLimit_mono (hTF hCT) (hTF hAT) hCA
      exact absurd (hAlt.trans hCgt) (not_lt_of_ge hle)

/-- `gapLower T t` is always contained in `gapInterpolant T t`. -/
lemma gapLower_subset_gapInterpolant (T : Set (Set ℕ)) (t : ℝ) :
    gapLower T t ⊆ gapInterpolant T t :=
  Set.subset_union_left

/-- When `gapUpper T t \ gapLower T t` is infinite (for instance when `t` lies in a gap),
`gapInterpolant T t ⊆ gapUpper T t`. -/
lemma gapInterpolant_subset_gapUpper {T : Set (Set ℕ)} (hTF : T ⊆ cesaroFamily)
    (hT : IsChain (· ⊆ ·) T) {t : ℝ} (hinf : (gapUpper T t \ gapLower T t).Infinite) :
    gapInterpolant T t ⊆ gapUpper T t := by
  refine Set.union_subset (gapLower_subset_gapUpper hTF hT t) ?_
  exact (interpSet_subset hinf _).trans Set.sdiff_subset

private lemma exists_dist_ge_of_notMem_closure {S : Set ℝ} {t : ℝ} (ht : t ∉ closure S) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, y ≤ t - ε ∨ t + ε ≤ y := by
  rw [Metric.mem_closure_iff] at ht
  push Not at ht
  obtain ⟨ε, hε, hy⟩ := ht
  refine ⟨ε, hε, fun y hyS ↦ ?_⟩
  have hle : ε ≤ |t - y| := hy y hyS
  rcases le_abs.mp hle with h1 | h2
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- For `t ∈ [0, 1] \ closure (cesaroLimit '' T)`, `cesaroLimit (gapLower T t) ≤ t`, and strictly
less when `0 < t`. -/
lemma cesaroLimit_gapLower_le_and_lt {T : Set (Set ℕ)}
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    {t : ℝ} (ht0 : 0 ≤ t) (htnot : t ∉ closure (cesaroLimit '' T)) :
    cesaroLimit (gapLower T t) ≤ t ∧ (0 < t → cesaroLimit (gapLower T t) < t) := by
  let C : Set (Set ℕ) := {A ∈ T | cesaroLimit A < t}
  have hCT : C ⊆ T := fun _ h ↦ h.1
  have hlim : cesaroLimit (gapLower T t) = unitSup (cesaroLimit '' C) := hSup C hCT
  obtain ⟨ε, hε, hsep⟩ := exists_dist_ge_of_notMem_closure htnot
  by_cases hne : C.Nonempty
  · have himg : (cesaroLimit '' C).Nonempty := hne.image cesaroLimit
    have hle_sub : unitSup (cesaroLimit '' C) ≤ t - ε := by
      rw [unitSup_of_nonempty himg]
      refine csSup_le himg ?_
      rintro _ ⟨A, ⟨hAT, hAlt⟩, rfl⟩
      rcases hsep (cesaroLimit A) (Set.mem_image_of_mem cesaroLimit hAT) with h1 | h2
      · exact h1
      · linarith
    rw [hlim]
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · have hC_empty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hlim, hC_empty, Set.image_empty, unitSup_empty]
    exact ⟨ht0, fun hpos ↦ hpos⟩

/-- For `t ∈ [0, 1] \ closure (cesaroLimit '' T)`, `t ≤ cesaroLimit (gapUpper T t)`, and strictly
greater when `t < 1`. -/
lemma le_and_lt_cesaroLimit_gapUpper {T : Set (Set ℕ)}
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C))
    {t : ℝ} (ht1 : t ≤ 1) (htnot : t ∉ closure (cesaroLimit '' T)) :
    t ≤ cesaroLimit (gapUpper T t) ∧ (t < 1 → t < cesaroLimit (gapUpper T t)) := by
  let C : Set (Set ℕ) := {A ∈ T | t < cesaroLimit A}
  have hCT : C ⊆ T := fun _ h ↦ h.1
  have hlim : cesaroLimit (gapUpper T t) = unitInf (cesaroLimit '' C) := hInf C hCT
  obtain ⟨ε, hε, hsep⟩ := exists_dist_ge_of_notMem_closure htnot
  by_cases hne : C.Nonempty
  · have himg : (cesaroLimit '' C).Nonempty := hne.image cesaroLimit
    have hadd_le : t + ε ≤ unitInf (cesaroLimit '' C) := by
      rw [unitInf_of_nonempty himg]
      refine le_csInf himg ?_
      rintro _ ⟨A, ⟨hAT, hAgt⟩, rfl⟩
      rcases hsep (cesaroLimit A) (Set.mem_image_of_mem cesaroLimit hAT) with h1 | h2
      · linarith
      · exact h2
    rw [hlim]
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · have hC_empty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hlim, hC_empty, Set.image_empty, unitInf_empty]
    exact ⟨ht1, fun hlt ↦ hlt⟩

/-- Strict gap separation: for `t ∈ [0, 1] \ closure (cesaroLimit '' T)`,
`cesaroLimit (gapLower T t) < cesaroLimit (gapUpper T t)`. -/
lemma cesaroLimit_gapLower_lt_gapUpper {T : Set (Set ℕ)}
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htnot : t ∉ closure (cesaroLimit '' T)) :
    cesaroLimit (gapLower T t) < cesaroLimit (gapUpper T t) := by
  have hL := cesaroLimit_gapLower_le_and_lt hSup ht.1 htnot
  have hU := le_and_lt_cesaroLimit_gapUpper hInf ht.2 htnot
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact lt_of_le_of_lt hL.1 (hU.2 zero_lt_one)
  · exact lt_of_lt_of_le (hL.2 ht0) hU.1

/-- For `t ∈ [0, 1] \ closure (cesaroLimit '' T)`, the gap difference
`gapUpper T t \ gapLower T t` is infinite, `gapInterpolant T t ∈ cesaroFamily`, and
`cesaroLimit (gapInterpolant T t) = t`. -/
lemma gapInterpolant_mem_cesaroFamily {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T)
    (hStar : chainClosure T ⊆ cesaroFamily)
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (htnot : t ∉ closure (cesaroLimit '' T)) :
    (gapUpper T t \ gapLower T t).Infinite ∧
      gapInterpolant T t ∈ cesaroFamily ∧ cesaroLimit (gapInterpolant T t) = t := by
  let B := gapLower T t
  let C := gapUpper T t
  have hBmem : B ∈ cesaroFamily := hStar (gapLower_mem_chainClosure T t)
  have hCmem : C ∈ cesaroFamily := hStar (gapUpper_mem_chainClosure T t)
  have hBC : B ⊆ C := gapLower_subset_gapUpper hTF hT t
  have hDmem : C \ B ∈ cesaroFamily := sdiff_mem_cesaroFamily hBC hBmem hCmem
  have hDlim : cesaroLimit (C \ B) = cesaroLimit C - cesaroLimit B :=
    cesaroLimit_sdiff hBC hBmem hCmem
  have hL := (cesaroLimit_gapLower_le_and_lt hSup ht.1 htnot).1
  have hU := (le_and_lt_cesaroLimit_gapUpper hInf ht.2 htnot).1
  have hlt : cesaroLimit B < cesaroLimit C :=
    cesaroLimit_gapLower_lt_gapUpper hSup hInf ht htnot
  have hDpos : 0 < Dynamics.upperNaturalDensity (C \ B) := by
    rw [← upperCesaro_def, ← cesaroLimit_eq_upperCesaro hDmem, hDlim]
    linarith
  have hDinf : (C \ B).Infinite := Dynamics.infinite_of_upperNaturalDensity_pos hDpos
  let θ : ℝ := (t - cesaroLimit B) / (cesaroLimit C - cesaroLimit B)
  have hdenom : 0 < cesaroLimit C - cesaroLimit B := by linarith
  have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith) hdenom.le, ?_⟩
    rw [div_le_one hdenom]
    linarith
  have hinterp := interpSet_mem_cesaroFamily hDmem hDinf hθ
  have hdisj : Disjoint B (interpSet (C \ B) θ) :=
    Set.disjoint_left.mpr fun x hxB hxI ↦ (interpSet_subset hDinf θ hxI).2 hxB
  have hMmem : B ∪ interpSet (C \ B) θ ∈ cesaroFamily :=
    union_mem_cesaroFamily_of_disjoint hdisj hBmem hinterp.1
  have hMlim : cesaroLimit (B ∪ interpSet (C \ B) θ) = t := by
    rw [cesaroLimit_union_of_disjoint hdisj hBmem hinterp.1, hinterp.2, hDlim]
    dsimp [θ]
    have hne : cesaroLimit C - cesaroLimit B ≠ 0 := hdenom.ne'
    field_simp
    ring
  exact ⟨hDinf, hMmem, hMlim⟩

/-- Every `A ∈ T` compares with `gapInterpolant T t` when `t ∉ closure (cesaroLimit '' T)`. -/
lemma mem_chain_compare_gapInterpolant {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T)
    (hStar : chainClosure T ⊆ cesaroFamily)
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C))
    {A : Set ℕ} (hA : A ∈ T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (htnot : t ∉ closure (cesaroLimit '' T)) :
    A ⊆ gapInterpolant T t ∨ gapInterpolant T t ⊆ A := by
  have hne : cesaroLimit A ≠ t := fun heq ↦
    htnot (subset_closure (heq ▸ Set.mem_image_of_mem cesaroLimit hA))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    exact (Set.subset_sUnion_of_mem (show A ∈ {X ∈ T | cesaroLimit X < t} from ⟨hA, hlt⟩)).trans
      (gapLower_subset_gapInterpolant T t)
  · right
    have hinf := (gapInterpolant_mem_cesaroFamily hTF hT hStar hSup hInf ht htnot).1
    exact (gapInterpolant_subset_gapUpper hTF hT hinf).trans
      (Set.sInter_subset_of_mem (show A ∈ {X ∈ T | t < cesaroLimit X} from ⟨hA, hgt⟩))

/-- Two gap interpolants at `t₁ < t₂` satisfy `gapInterpolant T t₁ ⊆ gapInterpolant T t₂`. -/
lemma gapInterpolant_mono_of_lt {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T)
    (hStar : chainClosure T ⊆ cesaroFamily)
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C))
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₁not : t₁ ∉ closure (cesaroLimit '' T))
    (ht₂not : t₂ ∉ closure (cesaroLimit '' T)) (hlt : t₁ < t₂) :
    gapInterpolant T t₁ ⊆ gapInterpolant T t₂ := by
  by_cases hsep : ∃ A ∈ T, t₁ ≤ cesaroLimit A ∧ cesaroLimit A ≤ t₂
  · obtain ⟨A, hAT, h1, h2⟩ := hsep
    have hne₁ : cesaroLimit A ≠ t₁ := fun heq ↦
      ht₁not (subset_closure (heq ▸ Set.mem_image_of_mem cesaroLimit hAT))
    have hne₂ : cesaroLimit A ≠ t₂ := fun heq ↦
      ht₂not (subset_closure (heq ▸ Set.mem_image_of_mem cesaroLimit hAT))
    have hlt₁ : t₁ < cesaroLimit A := lt_of_le_of_ne h1 hne₁.symm
    have hlt₂ : cesaroLimit A < t₂ := lt_of_le_of_ne h2 hne₂
    have hinf₁ := (gapInterpolant_mem_cesaroFamily hTF hT hStar hSup hInf ht₁ ht₁not).1
    calc gapInterpolant T t₁
        ⊆ gapUpper T t₁ := gapInterpolant_subset_gapUpper hTF hT hinf₁
      _ ⊆ A := Set.sInter_subset_of_mem ⟨hAT, hlt₁⟩
      _ ⊆ gapLower T t₂ := Set.subset_sUnion_of_mem ⟨hAT, hlt₂⟩
      _ ⊆ gapInterpolant T t₂ := gapLower_subset_gapInterpolant T t₂
  · push Not at hsep
    have hlow_set : {A ∈ T | cesaroLimit A < t₁} = {A ∈ T | cesaroLimit A < t₂} := by
      ext A
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hAT, hltA⟩ ↦ ⟨hAT, hltA.trans hlt⟩, fun ⟨hAT, hltA⟩ ↦ ⟨hAT, ?_⟩⟩
      by_contra hnot
      exact lt_asymm hltA (hsep A hAT (not_lt.mp hnot))
    have hupp_set : {A ∈ T | t₁ < cesaroLimit A} = {A ∈ T | t₂ < cesaroLimit A} := by
      ext A
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun ⟨hAT, hgtA⟩ ↦ ⟨hAT, ?_⟩, fun ⟨hAT, hgtA⟩ ↦ ⟨hAT, hlt.trans hgtA⟩⟩
      by_contra hnot
      exact hnot (hsep A hAT hgtA.le)
    have hB : gapLower T t₁ = gapLower T t₂ := by
      rw [gapLower_def, gapLower_def, hlow_set]
    have hC : gapUpper T t₁ = gapUpper T t₂ := by
      rw [gapUpper_def, gapUpper_def, hupp_set]
    have hdenom : 0 < cesaroLimit (gapUpper T t₁) - cesaroLimit (gapLower T t₁) := by
      have := cesaroLimit_gapLower_lt_gapUpper hSup hInf ht₁ ht₁not
      linarith
    have hθ : (t₁ - cesaroLimit (gapLower T t₁)) /
        (cesaroLimit (gapUpper T t₁) - cesaroLimit (gapLower T t₁)) ≤
        (t₂ - cesaroLimit (gapLower T t₁)) /
        (cesaroLimit (gapUpper T t₁) - cesaroLimit (gapLower T t₁)) :=
      div_le_div_of_nonneg_right (by linarith) hdenom.le
    rw [gapInterpolant_def, gapInterpolant_def, ← hB, ← hC]
    exact Set.union_subset_union_right _ (interpSet_mono hθ)

/-- **Dense chain extension** (supporting Theorem `uniformconvergence`, `(1) ⇒ (2)` in
`arXiv:2107.01020`): if `T ⊆ cesaroFamily` is a chain such that `chainClosure T ⊆ cesaroFamily`
and `cesaroLimit` preserves arbitrary unions and intersections over `T`, then there exists a
chain `U ⊆ cesaroFamily` with `T ⊆ U` and `Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U)`. -/
theorem exists_dense_chain_extension {T : Set (Set ℕ)}
    (hTF : T ⊆ cesaroFamily) (hT : IsChain (· ⊆ ·) T)
    (hStar : chainClosure T ⊆ cesaroFamily)
    (hSup : ∀ C ⊆ T, cesaroLimit (⋃₀ C) = unitSup (cesaroLimit '' C))
    (hInf : ∀ C ⊆ T, cesaroLimit (⋂₀ C) = unitInf (cesaroLimit '' C)) :
    ∃ U : Set (Set ℕ), U ⊆ cesaroFamily ∧ IsChain (· ⊆ ·) U ∧ T ⊆ U ∧
      Set.Icc (0 : ℝ) 1 ⊆ closure (cesaroLimit '' U) := by
  let G : Set ℝ := Set.Icc (0 : ℝ) 1 \ closure (cesaroLimit '' T)
  let U : Set (Set ℕ) := T ∪ gapInterpolant T '' G
  refine ⟨U, ?_, ?_, Set.subset_union_left, ?_⟩
  · rintro A (hA | ⟨t, ⟨ht, htnot⟩, rfl⟩)
    · exact hTF hA
    · exact (gapInterpolant_mem_cesaroFamily hTF hT hStar hSup hInf ht htnot).2.1
  · rintro X (hXT | ⟨t₁, ⟨ht₁, ht₁not⟩, rfl⟩) Y (hYT | ⟨t₂, ⟨ht₂, ht₂not⟩, rfl⟩) hXY
    · exact hT hXT hYT hXY
    · exact mem_chain_compare_gapInterpolant hTF hT hStar hSup hInf hXT ht₂ ht₂not
    · exact (mem_chain_compare_gapInterpolant hTF hT hStar hSup hInf hYT ht₁ ht₁not).symm
    · rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
      · exact Or.inl (gapInterpolant_mono_of_lt hTF hT hStar hSup hInf ht₁ ht₁not ht₂not hlt)
      · exact absurd rfl hXY
      · exact Or.inr (gapInterpolant_mono_of_lt hTF hT hStar hSup hInf ht₂ ht₂not ht₁not hgt)
  · intro t ht
    by_cases htcl : t ∈ closure (cesaroLimit '' T)
    · exact closure_mono (Set.image_mono Set.subset_union_left) htcl
    · refine subset_closure ⟨gapInterpolant T t, Or.inr ⟨t, ⟨ht, htcl⟩, rfl⟩, ?_⟩
      exact (gapInterpolant_mem_cesaroFamily hTF hT hStar hSup hInf ht htcl).2.2

end Papers.arxiv_2107_01020
