/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.AlternateBase
public import Papers.arxiv_2102_08627.RealAndCantorBase

/-!
# Alternate Base Expansions and Transformations

Formalizes Section 3 (`Section : AlternateBases`, `Sec : Greedy`, `Sec : Lazy`) of
É. Charlier, C. Cisternino, and K. Dajani, *Dynamical behavior of alternate base expansions*
(`arXiv:2102.08627v1`), building on `Papers.«arxiv-2102.08627».RealAndCantorBase`,
`Dynamics.betaMap` on `[0, 1)`, and `Dynamics.alternateBaseMap` from
`PaperLib.Dynamics.IntervalMap.AlternateBase`:

1. **Alternate bases and cyclic shifts**: `Papers.«arxiv-2102.08627».IsAlternateBase`,
   `Papers.«arxiv-2102.08627».cyclicBase`,
   `Papers.«arxiv-2102.08627».cyclicBaseZ`, `Papers.«arxiv-2102.08627».shiftBase`,
   `Papers.«arxiv-2102.08627».shiftBaseZ`, `Papers.«arxiv-2102.08627».altMaxValue`,
   `Papers.«arxiv-2102.08627».altMaxValue_isGreatest`,
   shift recurrence `altMaxValue_shiftBase_rec`, and closed-form periodic formula
   `altMaxValue_eq_div`.
2. **Alternate-base greedy and lazy transformations**: `Papers.«arxiv-2102.08627».greedyAltDomain`,
   `Papers.«arxiv-2102.08627».extGreedyAltDomain`, `Papers.«arxiv-2102.08627».lazyAltDomain`,
   `Papers.«arxiv-2102.08627».lazyAltCoreDomain`,
   `Papers.«arxiv-2102.08627».altBetaMap`, `Papers.«arxiv-2102.08627».extAltBetaMap`,
   `Papers.«arxiv-2102.08627».lazyAltBetaMap`, invariance,
   and eventual entry into `greedyAltDomain` and `lazyAltCoreDomain`.
3. **Lexicographic characterizations, algorithm equivalences, and concrete examples**:
   `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_snd_eq_seqGreedyCompose`,
   `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_snd_eq_of_isGreatest`,
   `Papers.«arxiv-2102.08627».lazyAltDigit`,
   `Papers.«arxiv-2102.08627».lazyAltTuple_isLeast`,
   `Papers.«arxiv-2102.08627».lazyAltBetaMap_iterate_snd_eq_of_isLeast`,
   `Papers.«arxiv-2102.08627».lazyAltDigit_isLeast`,
   `Papers.«arxiv-2102.08627».lazyAltDigit_isLeast_tsum`, convergence theorems, the
   `(1 + √13)/2, (5 + √13)/6` examples (`Papers.«arxiv-2102.08627».racine13Base`,
   `Papers.«arxiv-2102.08627».greedyDigits_racine13Base_golden`,
   `Papers.«arxiv-2102.08627».lazyDigits_racine13Base_golden`), and the shifted-tail
   counterexample `Papers.«arxiv-2102.08627».lazy_tail_shift_counterexample_racine13`.

## Main declarations

- `Papers.«arxiv-2102.08627».IsAlternateBase`, `Papers.«arxiv-2102.08627».cyclicBase`,
  `Papers.«arxiv-2102.08627».cyclicBaseZ`,
  `Papers.«arxiv-2102.08627».shiftBase`, `Papers.«arxiv-2102.08627».shiftBaseZ`,
  `Papers.«arxiv-2102.08627».altMaxValue`,
  `Papers.«arxiv-2102.08627».altMaxValue_isGreatest`,
  `Papers.«arxiv-2102.08627».altMaxValue_shiftBase_rec`,
  `Papers.«arxiv-2102.08627».altMaxValue_eq_div`.
- `Papers.«arxiv-2102.08627».greedyAltDomain`, `Papers.«arxiv-2102.08627».extGreedyAltDomain`,
  `Papers.«arxiv-2102.08627».lazyAltDomain`,
  `Papers.«arxiv-2102.08627».lazyAltCoreDomain`, `Papers.«arxiv-2102.08627».altBetaMap`,
  `Papers.«arxiv-2102.08627».extAltBetaMap`,
  `Papers.«arxiv-2102.08627».lazyAltBetaMap`, `Papers.«arxiv-2102.08627».lazyAltDigit`.
- `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_snd_eq_seqGreedyCompose`,
  `Papers.«arxiv-2102.08627».extAltBetaMap_iterate_snd_eq_of_isGreatest`,
  `Papers.«arxiv-2102.08627».isBaseRepresentation_greedyDigit_cyclicBase`,
  `Papers.«arxiv-2102.08627».lazyAltTuple_isLeast`,
  `Papers.«arxiv-2102.08627».lazyAltBetaMap_iterate_snd_eq_of_isLeast`,
  `Papers.«arxiv-2102.08627».lazyAltDigit_isLeast`,
  `Papers.«arxiv-2102.08627».lazyAltDigit_isLeast_tsum`,
  `Papers.«arxiv-2102.08627».isBaseRepresentation_lazyAltDigit`.
- `Papers.«arxiv-2102.08627».racine13Base`, `Papers.«arxiv-2102.08627».altMaxValue_racine13Base`,
  `Papers.«arxiv-2102.08627».altMaxValue_shift_racine13Base`,
  `Papers.«arxiv-2102.08627».lazy_tail_shift_counterexample_racine13`,
  `Papers.«arxiv-2102.08627».greedyDigits_racine13Base_golden`,
  `Papers.«arxiv-2102.08627».lazyDigits_racine13Base_golden`.

## Formalization notes

- Section 3.2 (`Charlier-Cisternino-Dajani.tex:616`, `arXiv:2102.08627v1`) writes
  `$x \in [0, x_{\B})$` for the lazy algorithm domain instead of `$x \in (0, x_{\B}]$` (cf.
  Section 2 line 203, line 651, and `Pro : LexMin` line 662).
- Section 3.2 (`Charlier-Cisternino-Dajani.tex:625`, `arXiv:2102.08627v1`) writes
  `$x_{\B^{(N)}} / \prod_{k=0}^N \beta_k$` for the shifted upper tail bound instead of
  `$x_{\B^{(N+1)}} / \prod_{k=0}^N \beta_k$` (witnessed by
  `lazy_tail_shift_counterexample_racine13` and repaired in `lazyAltDigit_isLeast` and
  `lazyAltDigit_isLeast_tsum`, matching `Eq : EqualitiesXB` and `Pro : LexMin`).
-/

@[expose] public section

namespace Papers.arxiv_2102_08627

open Dynamics

section AlternateBasesAndMaxValue
open Filter Set

/-- A finite tuple `β : Fin p → ℝ` is an alternate base when `0 < p` and `1 < β i` for all `i`. -/
def IsAlternateBase {p : ℕ} (β : Fin p → ℝ) : Prop := 0 < p ∧ ∀ i, 1 < β i

lemma isAlternateBase_def {p : ℕ} (β : Fin p → ℝ) :
    IsAlternateBase β = (0 < p ∧ ∀ i, 1 < β i) := rfl
@[simp, grind =] lemma isAlternateBase_iff {p : ℕ} {β : Fin p → ℝ} :
    IsAlternateBase β ↔ 0 < p ∧ ∀ i, 1 < β i := .rfl
lemma IsAlternateBase.pos {p : ℕ} {β : Fin p → ℝ} (h : IsAlternateBase β) : 0 < p := h.1
lemma IsAlternateBase.neZero {p : ℕ} {β : Fin p → ℝ} (h : IsAlternateBase β) : NeZero p := ⟨h.1.ne'⟩
lemma IsAlternateBase.one_lt {p : ℕ} {β : Fin p → ℝ} (h : IsAlternateBase β) (i : Fin p) :
    1 < β i := h.2 i

/-- Positive witness on `Nontrivial (Fin 2)`: `![2, 3]` is an alternate base. -/
theorem isAlternateBase_two_three : IsAlternateBase (![(2 : ℝ), 3]) :=
  ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num⟩

/-- Negative witness on `Nontrivial (Fin 2)`: `![2, 1]` is not an alternate base. -/
theorem not_isAlternateBase_two_one : ¬ IsAlternateBase (![(2 : ℝ), 1]) := fun h ↦ by
  have h1 := h.2 1; norm_num at h1

section CyclicAndShift
variable {p : ℕ} [NeZero p]

/-- Periodic extension $\beta_n = \beta_{n \bmod p}$ on $\mathbb{N}$ of `β : Fin p → ℝ`. -/
def cyclicBase (β : Fin p → ℝ) (n : ℕ) : ℝ := β ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩

lemma cyclicBase_def (β : Fin p → ℝ) (n : ℕ) :
    cyclicBase β n = β ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩ := rfl
@[simp, grind =] lemma cyclicBase_fin_val (β : Fin p → ℝ) (i : Fin p) :
    cyclicBase β i.1 = β i := by simp [cyclicBase, Nat.mod_eq_of_lt i.2]
@[simp, grind =] lemma cyclicBase_add_self (β : Fin p → ℝ) (n : ℕ) :
    cyclicBase β (n + p) = cyclicBase β n := by simp [cyclicBase, Nat.add_mod_right]
lemma cyclicBase_mod (β : Fin p → ℝ) (n : ℕ) : cyclicBase β (n % p) = cyclicBase β n := by
  simp [cyclicBase]
lemma cyclicBase_one_lt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) : 1 < cyclicBase β n := hβ _
lemma cyclicBase_pos {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) : 0 < cyclicBase β n :=
  zero_lt_one.trans (hβ _)

/-- Periodic extension $\beta_n = \beta_{n \bmod p}$ on $\mathbb{Z}$ of `β : Fin p → ℝ`. -/
def cyclicBaseZ (β : Fin p → ℝ) (n : ℤ) : ℝ :=
  β ⟨(n % (p : ℤ)).toNat, by
    have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
    exact (Int.toNat_lt (Int.emod_nonneg n hp.ne')).mpr (Int.emod_lt_of_pos n hp)⟩

lemma cyclicBaseZ_def (β : Fin p → ℝ) (n : ℤ) :
    cyclicBaseZ β n = β ⟨(n % (p : ℤ)).toNat, by
      have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
      exact (Int.toNat_lt (Int.emod_nonneg n hp.ne')).mpr (Int.emod_lt_of_pos n hp)⟩ := rfl
@[simp, grind =] lemma cyclicBaseZ_natCast (β : Fin p → ℝ) (n : ℕ) :
    cyclicBaseZ β n = cyclicBase β n := by
  simp only [cyclicBaseZ, cyclicBase, ← Int.natCast_mod, Int.toNat_natCast]
@[simp, grind =] lemma cyclicBaseZ_add_self (β : Fin p → ℝ) (n : ℤ) :
    cyclicBaseZ β (n + p) = cyclicBaseZ β n := by
  simp only [cyclicBaseZ]; congr 1; ext; simp
@[simp, grind =] lemma cyclicBaseZ_sub_self (β : Fin p → ℝ) (n : ℤ) :
    cyclicBaseZ β (n - p) = cyclicBaseZ β n := by
  simpa [sub_add_cancel] using (cyclicBaseZ_add_self β (n - p)).symm

/-- Cyclically shifted alternate base $\boldsymbol{\beta}^{(n)} = (\beta_n, \ldots, \beta_{n+p-1})$
indexed by $n \in \mathbb{N}$. -/
def shiftBase (β : Fin p → ℝ) (n : ℕ) : Fin p → ℝ := fun i ↦ cyclicBase β (n + i.1)

lemma shiftBase_def (β : Fin p → ℝ) (n : ℕ) :
    shiftBase β n = fun i ↦ cyclicBase β (n + i.1) := rfl
@[simp, grind =] lemma shiftBase_apply (β : Fin p → ℝ) (n : ℕ) (i : Fin p) :
    shiftBase β n i = cyclicBase β (n + i.1) := rfl
@[simp, grind =] lemma shiftBase_zero (β : Fin p → ℝ) : shiftBase β 0 = β := by ext i; simp
@[simp, grind =] lemma shiftBase_self (β : Fin p → ℝ) : shiftBase β p = β := by
  ext i; simp [add_comm p i.1]
lemma shiftBase_mod (β : Fin p → ℝ) (n : ℕ) : shiftBase β (n % p) = shiftBase β n := by
  ext i; simp [cyclicBase, Nat.add_mod]
lemma shiftBase_ofNat_val (β : Fin p → ℝ) (n : ℕ) :
    shiftBase β (Fin.ofNat p n).1 = shiftBase β n := by
  rw [Fin.val_ofNat, shiftBase_mod]
lemma shiftBase_add (β : Fin p → ℝ) (m n : ℕ) :
    shiftBase β (m + n) = shiftBase (shiftBase β m) n := by
  ext i; simp only [shiftBase_apply, cyclicBase]; congr 1
  exact Fin.ext (by simp [Nat.add_mod, Nat.add_assoc])
@[simp, grind =] lemma cyclicBase_shiftBase (β : Fin p → ℝ) (m n : ℕ) :
    cyclicBase (shiftBase β m) n = cyclicBase β (m + n) := by
  simp [cyclicBase, shiftBase, Nat.add_mod]

/-- Cyclically shifted alternate base $\boldsymbol{\beta}^{(n)}$ indexed by $n \in \mathbb{Z}$. -/
def shiftBaseZ (β : Fin p → ℝ) (n : ℤ) : Fin p → ℝ := fun i ↦ cyclicBaseZ β (n + i.1)

lemma shiftBaseZ_def (β : Fin p → ℝ) (n : ℤ) :
    shiftBaseZ β n = fun i ↦ cyclicBaseZ β (n + i.1) := rfl
@[simp, grind =] lemma shiftBaseZ_apply (β : Fin p → ℝ) (n : ℤ) (i : Fin p) :
    shiftBaseZ β n i = cyclicBaseZ β (n + i.1) := rfl
@[simp, grind =] lemma shiftBaseZ_natCast (β : Fin p → ℝ) (n : ℕ) :
    shiftBaseZ β n = shiftBase β n := by
  ext i; rw [shiftBaseZ_apply, shiftBase_apply, ← Int.natCast_add, cyclicBaseZ_natCast]
@[simp, grind =] lemma cyclicBaseZ_shiftBaseZ (β : Fin p → ℝ) (m n : ℤ) :
    cyclicBaseZ (shiftBaseZ β m) n = cyclicBaseZ β (m + n) := by
  simp only [cyclicBaseZ, shiftBaseZ]; congr 1; refine Fin.ext ?_; dsimp only
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  rw [Int.toNat_of_nonneg (Int.emod_nonneg n hp.ne'),
    Int.add_emod m (n % ↑p), Int.emod_emod, ← Int.add_emod]
lemma shiftBase_one_lt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) (i : Fin p) :
    1 < shiftBase β n i := hβ _

private lemma baseProd_cyclic_ge_pow {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (s n : ℕ) :
    (Finset.univ.inf' Finset.univ_nonempty β) ^ n ≤ baseProd (cyclicBase β) s (s + n) := by
  have hr : 1 < Finset.univ.inf' Finset.univ_nonempty β :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ i
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show s + (n + 1) = s + n + 1 by omega, baseProd_succ_right _ (by omega), pow_succ]
    have hle : Finset.univ.inf' Finset.univ_nonempty β ≤ cyclicBase β (s + n) := by
      change Finset.univ.inf' Finset.univ_nonempty β ≤
        β ⟨(s + n) % p, Nat.mod_lt (s + n) (NeZero.pos p)⟩
      exact Finset.inf'_le (f := β) (Finset.mem_univ _)
    exact mul_le_mul ih hle (zero_lt_one.trans hr).le
      (baseProd_pos (cyclicBase_pos hβ) s (s + n)).le

/-- The periodic extension of any alternate base is a Cantor base. -/
theorem isCantorBase_cyclicBase {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsCantorBase (cyclicBase β) := by
  rw [isCantorBase_iff]
  have hr : 1 < Finset.univ.inf' Finset.univ_nonempty β :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ i
  refine ⟨cyclicBase_one_lt hβ, tendsto_atTop_mono (fun n ↦ ?_)
    ((tendsto_pow_atTop_atTop_of_one_lt hr).comp (tendsto_add_atTop_nat 1))⟩
  simpa [baseProd_zero_succ] using baseProd_cyclic_ge_pow hβ 0 (n + 1)

/-- The maximal representable value $x_{\boldsymbol{\beta}}$ for an alternate base `β`. -/
noncomputable def altMaxValue (β : Fin p → ℝ) : ℝ := maxBaseValue (cyclicBase β)

lemma altMaxValue_def (β : Fin p → ℝ) : altMaxValue β = maxBaseValue (cyclicBase β) := rfl

/-- For any alternate base, the defining series of `altMaxValue β` is summable. -/
theorem summable_altMaxValue {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    Summable (fun n ↦ ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) /
      baseWeight (cyclicBase β) n) := by
  let r : ℝ := Finset.univ.inf' Finset.univ_nonempty β
  have hr : 1 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ i
  have hrpos : 0 < r := zero_lt_one.trans hr
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
  have hMnn : 0 ≤ M :=
    (Nat.cast_nonneg _).trans (Finset.le_sup' (f := fun i ↦ ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
      (Finset.mem_univ (0 : Fin p)))
  have hsgeom : Summable (fun n : ℕ ↦ M * (1 / r) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hrpos).mpr hr)).mul_left M
  refine .of_nonneg_of_le
    (fun n ↦ div_nonneg (Nat.cast_nonneg _) (baseWeight_pos (cyclicBase_pos hβ) n).le)
    (fun n ↦ ?_) hsgeom
  have hnum : ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) ≤ M := by
    dsimp [M]; exact Finset.le_sup' (f := fun i ↦ ((Nat.ceil (β i) - 1 : ℕ) : ℝ))
      (Finset.mem_univ ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩)
  have hbd : r ^ (n + 1) ≤ baseWeight (cyclicBase β) n := by
    simpa [baseProd_zero_succ] using baseProd_cyclic_ge_pow hβ 0 (n + 1)
  have h1 : 1 / baseWeight (cyclicBase β) n ≤ (1 / r) ^ n := by
    rw [div_pow, one_pow]
    exact (one_div_le_one_div_of_le (pow_pos hrpos _) hbd).trans
      (one_div_le_one_div_of_le (pow_pos hrpos _)
        (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hrpos.le _) hr.le))
  calc ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) / baseWeight (cyclicBase β) n
      = ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) * (1 / baseWeight (cyclicBase β) n) :=
        (mul_one_div _ _).symm
    _ ≤ M * (1 / r) ^ n := mul_le_mul hnum h1
        (one_div_nonneg.mpr (baseWeight_pos (cyclicBase_pos hβ) n).le) hMnn

/-- For any alternate base, `altMaxValue β` is the greatest real number admitting a
`cyclicBase β`-representation over the digit alphabet `a n < ⌈cyclicBase β n⌉`. -/
theorem altMaxValue_isGreatest {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    IsGreatest
      {x : ℝ | ∃ a : ℕ → ℕ, (∀ n, a n < Nat.ceil (cyclicBase β n)) ∧
        IsBaseRepresentation (cyclicBase β) x a}
      (altMaxValue β) :=
  maxBaseValue_isGreatest (cyclicBase_pos hβ) (summable_altMaxValue hβ)

/-- For any alternate base, `1 ≤ altMaxValue β`. -/
theorem one_le_altMaxValue {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) : 1 ≤ altMaxValue β :=
  one_le_maxBaseValue (isCantorBase_cyclicBase hβ) (summable_altMaxValue hβ)

private lemma altMaxValue_shiftBase_eq_maxBaseValue (β : Fin p → ℝ) (n : ℕ) :
    altMaxValue (shiftBase β n) = maxBaseValue (fun k ↦ cyclicBase β (n + k)) := by
  have hfun : cyclicBase (shiftBase β n) = fun k ↦ cyclicBase β (n + k) :=
    funext (cyclicBase_shiftBase β n)
  rw [altMaxValue_def, hfun]

lemma altMaxValue_shiftBase_tail {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) :
    ∑' m : ℕ, ((Nat.ceil (cyclicBase β (n + m)) - 1 : ℕ) : ℝ) /
      baseWeight (cyclicBase β) (n + m) =
      altMaxValue (shiftBase β n) / baseProd (cyclicBase β) 0 n := by
  rw [altMaxValue_shiftBase_eq_maxBaseValue]
  exact maxBaseValue_tail_eq (cyclicBase_pos hβ) (summable_altMaxValue hβ) n

/-- Shift recurrence for `altMaxValue`:
$x_{\boldsymbol{\beta}^{(n)}} =
(x_{\boldsymbol{\beta}^{(n+1)}} + \lceil \beta_n \rceil - 1) / \beta_n$. -/
theorem altMaxValue_shiftBase_rec {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) :
    altMaxValue (shiftBase β n) =
      (altMaxValue (shiftBase β (n + 1)) + ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ)) /
        cyclicBase β n := by
  have hs := summable_maxBaseValue_shift (cyclicBase_pos hβ) (summable_altMaxValue hβ) n
  have htail := maxBaseValue_tail_eq (fun k ↦ cyclicBase_pos hβ (n + k)) hs 1
  rw [altMaxValue_shiftBase_eq_maxBaseValue, maxBaseValue_def, hs.tsum_eq_zero_add, add_comm]
  have hsh1 : maxBaseValue (fun k ↦ cyclicBase β (n + (1 + k))) =
      altMaxValue (shiftBase β (n + 1)) := by
    rw [altMaxValue_shiftBase_eq_maxBaseValue]
    congr 1; ext k; rw [add_assoc]
  have htail' : ∑' k : ℕ, ((Nat.ceil (cyclicBase β (n + (k + 1))) - 1 : ℕ) : ℝ) /
      baseWeight (fun m ↦ cyclicBase β (n + m)) (k + 1) =
      altMaxValue (shiftBase β (n + 1)) / cyclicBase β n := by
    simp_rw [add_comm _ 1]; rw [htail, hsh1]; simp [baseProd_def, add_comm 1 n]
  rw [htail', baseWeight_zero, add_zero, add_div]

/-- Integer-indexed shift recurrence for `altMaxValue`. -/
theorem altMaxValue_shiftBaseZ_rec {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℤ) :
    altMaxValue (shiftBaseZ β n) =
      (altMaxValue (shiftBaseZ β (n + 1)) + ((Nat.ceil (cyclicBaseZ β n) - 1 : ℕ) : ℝ)) /
        cyclicBaseZ β n := by
  have hp : (0 : ℤ) < p := by exact_mod_cast NeZero.pos p
  let m : ℕ := (n % (p : ℤ)).toNat
  have hzm : (m : ℤ) = n % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n hp.ne')
  have h1 : cyclicBaseZ β n = cyclicBase β m := by
    rw [← cyclicBaseZ_natCast β m]; simp [cyclicBaseZ, hzm]
  have h2 : shiftBaseZ β n = shiftBase β m := by
    rw [← shiftBaseZ_natCast β m]; ext i; simp [shiftBaseZ_apply, cyclicBaseZ, hzm]
  have h3 : shiftBaseZ β (n + 1) = shiftBase β (m + 1) := by
    rw [← shiftBaseZ_natCast β (m + 1)]; ext i; simp only [shiftBaseZ_apply, cyclicBaseZ]
    congr 1; refine Fin.ext ?_
    have heq : (n + 1 + (i.1 : ℤ)) % (p : ℤ) = ((m + 1 + i.1 : ℕ) : ℤ) % (p : ℤ) := by
      push_cast; rw [hzm, add_assoc (n % (p : ℤ)) 1 i.1, Int.emod_add_emod, add_assoc]
    simp only [Nat.cast_add, Nat.cast_one] at heq ⊢; rw [heq]
  rw [h1, h2, h3]; exact altMaxValue_shiftBase_rec hβ m

lemma cyclicBase_mul_altMaxValue_shiftBase {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) :
    cyclicBase β n * altMaxValue (shiftBase β n) =
      altMaxValue (shiftBase β (n + 1)) + ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) := by
  rw [altMaxValue_shiftBase_rec hβ n, mul_div_cancel₀ _ (cyclicBase_pos hβ n).ne']

private lemma baseProd_mul_altMaxValue {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (n : ℕ) :
    baseProd (cyclicBase β) 0 n * altMaxValue β =
      altMaxValue (shiftBase β n) +
        ∑ k ∈ Finset.range n,
          baseProd (cyclicBase β) (k + 1) n * ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [baseProd_succ_right _ (Nat.zero_le n), mul_right_comm, ih,
      add_mul, mul_comm _ (cyclicBase β n), cyclicBase_mul_altMaxValue_shiftBase hβ n,
      Finset.sum_range_succ, Finset.sum_mul, baseProd_self, one_mul]
    have hsum : ∑ k ∈ Finset.range n,
        baseProd (cyclicBase β) (k + 1) n * ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) *
          cyclicBase β n =
        ∑ k ∈ Finset.range n, baseProd (cyclicBase β) (k + 1) (n + 1) *
          ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [baseProd_succ_right _ (Finset.mem_range.mp hk)]; ring
    rw [hsum]; ring

/-- Closed-form formula for `altMaxValue β` in terms of the periodic product $\prod_i \beta_i$. -/
theorem altMaxValue_eq_div {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    altMaxValue β =
      (∑ i : Fin p, (∏ k ∈ Finset.Ioi i, β k) * ((Nat.ceil (β i) - 1 : ℕ) : ℝ)) /
        (∏ i : Fin p, β i - 1) := by
  have hnp := baseProd_mul_altMaxValue hβ p; rw [shiftBase_self] at hnp
  have hprod : baseProd (cyclicBase β) 0 p = ∏ i : Fin p, β i := by
    rw [baseProd_def, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]; simp
  have hsum : ∑ k ∈ Finset.range p, baseProd (cyclicBase β) (k + 1) p *
      ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) =
      ∑ i : Fin p, (∏ k ∈ Finset.Ioi i, β k) * ((Nat.ceil (β i) - 1 : ℕ) : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cyclicBase_fin_val]; congr 1; rw [baseProd_def]
    refine Finset.prod_bij (fun k hk ↦ ⟨k, (Finset.mem_Ico.mp hk).2⟩)
      (fun k hk ↦ Finset.mem_Ioi.mpr (Finset.mem_Ico.mp hk).1)
      (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun k hk ↦ ⟨k.1, Finset.mem_Ico.mpr ⟨Finset.mem_Ioi.mp hk, k.2⟩, rfl⟩)
      (fun k hk ↦ by simp [cyclicBase, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hk).2])
  have hgt : 1 < ∏ i : Fin p, β i := by
    have : ∀ n : ℕ, 0 < n → (∀ k < n, 1 < cyclicBase β k) →
        1 < ∏ k ∈ Finset.range n, cyclicBase β k := fun n hn hf ↦ by
      induction n with
      | zero => omega
      | succ n ih =>
        rw [Finset.prod_range_succ]
        rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn0
        · simpa using hf 0 zero_lt_one
        · have ih' := ih hn0 fun k hk ↦ hf k (by omega)
          have hfn := hf n (Nat.lt_succ_self n); nlinarith
    have := this p (NeZero.pos p) fun k _ ↦ cyclicBase_one_lt hβ k
    rwa [← Fin.prod_univ_eq_prod_range, show (fun k : Fin p ↦ cyclicBase β k.1) = β from
      funext (cyclicBase_fin_val β)] at this
  rw [hprod, hsum] at hnp; rw [eq_div_iff (sub_pos.mpr hgt).ne']; linarith

lemma altMaxValue_finOne (β : Fin 1 → ℝ) (hβ : ∀ i, 1 < β i) :
    altMaxValue β = realMaxValue (β 0) := by
  rw [altMaxValue_eq_div hβ, realMaxValue_def]; simp
end CyclicAndShift
end AlternateBasesAndMaxValue

section AlternateBaseTransformations
open Filter Set

section MapsAndDomains
variable {p : ℕ}

/-- Unit domain $[\![0, p - 1]\!] \times [0, 1)$ for the greedy alternate-base transformation. -/
def greedyAltDomain (p : ℕ) : Set (Fin p × ℝ) := univ ×ˢ Ico (0 : ℝ) 1

lemma greedyAltDomain_def (p : ℕ) : greedyAltDomain p = univ ×ˢ Ico (0 : ℝ) 1 := rfl
@[simp, grind =] lemma mem_greedyAltDomain_iff {z : Fin p × ℝ} :
    z ∈ greedyAltDomain p ↔ z.2 ∈ Ico (0 : ℝ) 1 := by simp [greedyAltDomain]

variable [NeZero p]

/-- Extended domain $\bigcup_{i=0}^{p-1} (\{i\} \times [0, x_{\boldsymbol{\beta}^{(i)}}))$ for the
extended greedy alternate-base transformation. -/
def extGreedyAltDomain (β : Fin p → ℝ) : Set (Fin p × ℝ) :=
  {z | z.2 ∈ Ico 0 (altMaxValue (shiftBase β z.1.1))}

lemma extGreedyAltDomain_def (β : Fin p → ℝ) :
    extGreedyAltDomain β = {z | z.2 ∈ Ico 0 (altMaxValue (shiftBase β z.1.1))} := rfl
@[simp, grind =] lemma mem_extGreedyAltDomain_iff {β : Fin p → ℝ} {z : Fin p × ℝ} :
    z ∈ extGreedyAltDomain β ↔ z.2 ∈ Ico 0 (altMaxValue (shiftBase β z.1.1)) := .rfl

/-- Domain $\bigcup_{i=0}^{p-1} (\{i\} \times (0, x_{\boldsymbol{\beta}^{(i)}}])$ for the
lazy alternate-base transformation. -/
def lazyAltDomain (β : Fin p → ℝ) : Set (Fin p × ℝ) :=
  {z | z.2 ∈ Ioc 0 (altMaxValue (shiftBase β z.1.1))}

lemma lazyAltDomain_def (β : Fin p → ℝ) :
    lazyAltDomain β = {z | z.2 ∈ Ioc 0 (altMaxValue (shiftBase β z.1.1))} := rfl
@[simp, grind =] lemma mem_lazyAltDomain_iff {β : Fin p → ℝ} {z : Fin p × ℝ} :
    z ∈ lazyAltDomain β ↔ z.2 ∈ Ioc 0 (altMaxValue (shiftBase β z.1.1)) := .rfl

/-- Invariant domain
$\bigcup_{i=0}^{p-1} (\{i\}\times(x_{\boldsymbol{\beta}^{(i)}} - 1, x_{\boldsymbol{\beta}^{(i)}}])$
for the restricted lazy alternate-base transformation. -/
def lazyAltCoreDomain (β : Fin p → ℝ) : Set (Fin p × ℝ) :=
  {z | z.2 ∈ Ioc (altMaxValue (shiftBase β z.1.1) - 1) (altMaxValue (shiftBase β z.1.1))}

lemma lazyAltCoreDomain_def (β : Fin p → ℝ) :
    lazyAltCoreDomain β =
      {z | z.2 ∈ Ioc (altMaxValue (shiftBase β z.1.1) - 1) (altMaxValue (shiftBase β z.1.1))} := rfl
@[simp, grind =] lemma mem_lazyAltCoreDomain_iff {β : Fin p → ℝ} {z : Fin p × ℝ} :
    z ∈ lazyAltCoreDomain β ↔
      z.2 ∈ Ioc (altMaxValue (shiftBase β z.1.1) - 1) (altMaxValue (shiftBase β z.1.1)) := .rfl

/-- The greedy $\boldsymbol{\beta}$-transformation
$T_{\boldsymbol{\beta}}(i, x) = (i + 1, T_{\beta_i}(x))$, coinciding with
`Dynamics.alternateBaseMap`. -/
noncomputable abbrev altBetaMap (β : Fin p → ℝ) : Fin p × ℝ → Fin p × ℝ :=
  Dynamics.alternateBaseMap β

lemma altBetaMap_def (β : Fin p → ℝ) (z : Fin p × ℝ) :
    altBetaMap β z = (z.1 + 1, betaMap (β z.1) z.2) :=
  Prod.ext (Fin.ext (by simp [Dynamics.alternateBaseMap_def, Fin.val_add, Nat.add_mod])) rfl
@[simp, grind =] lemma altBetaMap_apply (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    altBetaMap β (i, x) = (i + 1, betaMap (β i) x) :=
  altBetaMap_def β (i, x)
lemma mapsTo_altBetaMap_greedyAltDomain (β : Fin p → ℝ) :
    MapsTo (altBetaMap β) (greedyAltDomain p) (greedyAltDomain p) := fun z _ ↦
  mem_greedyAltDomain_iff.mpr (betaMap_mem_Ico (β z.1) z.2)

private lemma fin_ofNat_succ (n : ℕ) : Fin.ofNat p (n + 1) = Fin.ofNat p n + 1 :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod])

lemma altBetaMap_iterate_fst (β : Fin p → ℝ) (n : ℕ) (z : Fin p × ℝ) :
    ((altBetaMap β)^[n] z).1 = z.1 + Fin.ofNat p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', altBetaMap_def, ih, add_assoc, fin_ofNat_succ]

/-- The extended greedy $\boldsymbol{\beta}$-transformation $T_{\boldsymbol{\beta}}$ on
`extGreedyAltDomain β`. -/
noncomputable def extAltBetaMap (β : Fin p → ℝ) (z : Fin p × ℝ) : Fin p × ℝ :=
  (z.1 + 1, extBetaMap (β z.1) z.2)

lemma extAltBetaMap_def (β : Fin p → ℝ) (z : Fin p × ℝ) :
    extAltBetaMap β z = (z.1 + 1, extBetaMap (β z.1) z.2) := rfl
@[simp, grind =] lemma extAltBetaMap_apply (β : Fin p → ℝ) (i : Fin p) (x : ℝ) :
    extAltBetaMap β (i, x) = (i + 1, extBetaMap (β i) x) := rfl
lemma extAltBetaMap_eq_altBetaMap_of_lt_one (β : Fin p → ℝ) {z : Fin p × ℝ} (hz : z.2 < 1) :
    extAltBetaMap β z = altBetaMap β z := by
  rw [extAltBetaMap_def, altBetaMap_def, extBetaMap_of_lt_one _ hz]

lemma extAltBetaMap_iterate_fst (β : Fin p → ℝ) (n : ℕ) (z : Fin p × ℝ) :
    ((extAltBetaMap β)^[n] z).1 = z.1 + Fin.ofNat p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', extAltBetaMap_def, ih, add_assoc, fin_ofNat_succ]

lemma extAltBetaMap_iterate_eq_altBetaMap_iterate (β : Fin p → ℝ)
    {z : Fin p × ℝ} (hz : z ∈ greedyAltDomain p) (n : ℕ) :
    (extAltBetaMap β)^[n] z = (altBetaMap β)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact extAltBetaMap_eq_altBetaMap_of_lt_one β
      (mem_greedyAltDomain_iff.mp (((mapsTo_altBetaMap_greedyAltDomain β).iterate n) hz)).2

private lemma shiftBase_succ_fin (β : Fin p → ℝ) (i : Fin p) :
    shiftBase β (i + 1).1 = shiftBase β (i.1 + 1) := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, shiftBase_mod]

private lemma shiftBase_altMaxValue_le (β : Fin p → ℝ) (n : ℕ) :
    altMaxValue (shiftBase β n) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin p ↦ altMaxValue (shiftBase β i.1)) := by
  rw [← shiftBase_mod β n]
  let j : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
  change altMaxValue (shiftBase β j.1) ≤ _
  exact Finset.le_sup' (f := fun i : Fin p ↦ altMaxValue (shiftBase β i.1)) (Finset.mem_univ j)

private lemma cyclicBase_add_fin_val (β : Fin p → ℝ) (a : Fin p) (n : ℕ) :
    β (a + Fin.ofNat p n) = cyclicBase β (a.1 + n) := by
  rw [← cyclicBase_fin_val β]
  simp [cyclicBase, Fin.val_add, Nat.add_mod_mod]

/-- For an alternate base, `extAltBetaMap β` maps `extGreedyAltDomain β` into itself. -/
theorem mapsTo_extAltBetaMap_extGreedyAltDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MapsTo (extAltBetaMap β) (extGreedyAltDomain β) (extGreedyAltDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_extGreedyAltDomain_iff] at hx ⊢
  rw [extAltBetaMap_apply]; dsimp only at hx ⊢; rw [shiftBase_succ_fin]
  by_cases h1 : x < 1
  · rw [extBetaMap_of_lt_one _ h1]
    exact ⟨(betaMap_mem_Ico (β i) x).1,
      (betaMap_mem_Ico (β i) x).2.trans_le (one_le_altMaxValue (shiftBase_one_lt hβ _))⟩
  · rw [extBetaMap_of_one_le _ (not_lt.mp h1)]
    have hbi0 : 0 < β i := zero_lt_one.trans (hβ i)
    have hc : ((Nat.ceil (β i) - 1 : ℕ) : ℝ) < β i :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr hbi0) zero_lt_one)
    have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ i.1; rw [cyclicBase_fin_val] at hrec
    exact ⟨by nlinarith [not_lt.mp h1], by nlinarith [hx.2, hβ i]⟩

/-- Every orbit in `extGreedyAltDomain β` under `extAltBetaMap β` eventually enters and remains in
`greedyAltDomain p`. -/
theorem eventually_mem_greedyAltDomain_extAltBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ extGreedyAltDomain β) :
    ∃ N : ℕ, ∀ n ≥ N, (extAltBetaMap β)^[n] z ∈ greedyAltDomain p := by
  have h1 : ∃ N : ℕ, (extAltBetaMap β)^[N] z ∈ greedyAltDomain p := by
    by_contra hno; push Not at hno
    have hge : ∀ n : ℕ, 1 ≤ ((extAltBetaMap β)^[n] z).2 := fun n ↦
      by_contra fun hlt ↦ hno n (mem_greedyAltDomain_iff.mpr
        ⟨(mem_extGreedyAltDomain_iff.mp
          (((mapsTo_extAltBetaMap_extGreedyAltDomain hβ).iterate n) hz)).1, not_le.mp hlt⟩)
    let M : ℕ → ℝ := fun n ↦ altMaxValue (shiftBase β (z.1.1 + n))
    have hdiff : ∀ n : ℕ, M n - ((extAltBetaMap β)^[n] z).2 =
        baseProd (cyclicBase β) z.1.1 (z.1.1 + n) * (M 0 - z.2) := fun n ↦ by
      induction n with
      | zero => simp [M]
      | succ n ih =>
        rw [Function.iterate_succ_apply', extAltBetaMap_def, extBetaMap_of_one_le _ (hge n),
          extAltBetaMap_iterate_fst, cyclicBase_add_fin_val β]
        dsimp only
        have hM_step : cyclicBase β (z.1.1 + n) * M n =
            M (n + 1) + ((Nat.ceil (cyclicBase β (z.1.1 + n)) - 1 : ℕ) : ℝ) := by
          simpa only [M, add_assoc] using cyclicBase_mul_altMaxValue_shiftBase hβ (z.1.1 + n)
        rw [show z.1.1 + (n + 1) = z.1.1 + n + 1 by omega, baseProd_succ_right _ (by omega)]
        rw [mul_right_comm, ← ih]; linear_combination -hM_step
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty β
    have hr : 1 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ i
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin p ↦ altMaxValue (shiftBase β i.1))
    have hpos : 0 < M 0 - z.2 :=
      sub_pos.mpr (by simpa [M] using (mem_extGreedyAltDomain_iff.mp hz).2)
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr)
      (Mmax / (M 0 - z.2))).exists
    have hlt : Mmax ≤ r ^ N * (M 0 - z.2) := by
      simpa [div_mul_cancel₀ _ hpos.ne'] using mul_le_mul_of_nonneg_right hN hpos.le
    have hle1 : M N - ((extAltBetaMap β)^[N] z).2 ≤ Mmax - 1 :=
      sub_le_sub (shiftBase_altMaxValue_le β (z.1.1 + N)) (hge N)
    have hle2 : r ^ N * (M 0 - z.2) ≤ M N - ((extAltBetaMap β)^[N] z).2 := by
      rw [hdiff N]; exact mul_le_mul_of_nonneg_right (baseProd_cyclic_ge_pow hβ z.1.1 N) hpos.le
    linarith
  obtain ⟨N, hN⟩ := h1; refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply, extAltBetaMap_iterate_eq_altBetaMap_iterate β hN]
  exact ((mapsTo_altBetaMap_greedyAltDomain β).iterate k) hN

/-- The lazy $\boldsymbol{\beta}$-transformation $L_{\boldsymbol{\beta}}$ on
`lazyAltDomain β`. -/
noncomputable def lazyAltBetaMap (β : Fin p → ℝ) (z : Fin p × ℝ) : Fin p × ℝ :=
  (z.1 + 1,
    if z.2 ≤ altMaxValue (shiftBase β z.1.1) - 1 then β z.1 * z.2
    else β z.1 * z.2 - (Nat.ceil (β z.1 * z.2 - altMaxValue (shiftBase β (z.1 + 1).1)) : ℝ))

lemma lazyAltBetaMap_def (β : Fin p → ℝ) (z : Fin p × ℝ) :
    lazyAltBetaMap β z = (z.1 + 1, if z.2 ≤ altMaxValue (shiftBase β z.1.1) - 1 then β z.1 * z.2
      else β z.1 * z.2 -
        (Nat.ceil (β z.1 * z.2 - altMaxValue (shiftBase β (z.1 + 1).1)) : ℝ)) := rfl
lemma lazyAltBetaMap_of_le (β : Fin p → ℝ) {z : Fin p × ℝ}
    (hz : z.2 ≤ altMaxValue (shiftBase β z.1.1) - 1) :
    lazyAltBetaMap β z = (z.1 + 1, β z.1 * z.2) := by simp [lazyAltBetaMap, hz]
lemma lazyAltBetaMap_of_lt (β : Fin p → ℝ) {z : Fin p × ℝ}
    (hz : altMaxValue (shiftBase β z.1.1) - 1 < z.2) :
    lazyAltBetaMap β z = (z.1 + 1,
      β z.1 * z.2 - (Nat.ceil (β z.1 * z.2 - altMaxValue (shiftBase β (z.1 + 1).1)) : ℝ)) := by
  simp [lazyAltBetaMap, not_le.mpr hz]

lemma lazyAltBetaMap_iterate_fst (β : Fin p → ℝ) (n : ℕ) (z : Fin p × ℝ) :
    ((lazyAltBetaMap β)^[n] z).1 = z.1 + Fin.ofNat p n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', lazyAltBetaMap_def, ih, add_assoc, fin_ofNat_succ]

/-- For an alternate base, `lazyAltBetaMap β` maps `lazyAltCoreDomain β` into itself. -/
theorem mapsTo_lazyAltBetaMap_lazyAltCoreDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MapsTo (lazyAltBetaMap β) (lazyAltCoreDomain β) (lazyAltCoreDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_lazyAltCoreDomain_iff] at hx ⊢
  rw [lazyAltBetaMap_of_lt β hx.1]; dsimp only at hx ⊢
  have hbi0 : 0 < β i := zero_lt_one.trans (hβ i)
  have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ i.1
  rw [cyclicBase_fin_val, ← shiftBase_succ_fin] at hrec
  have hy : -1 < β i * x - altMaxValue (shiftBase β (i + 1).1) := by
    have hceil : (β i : ℝ) ≤ ((Nat.ceil (β i) - 1 : ℕ) : ℝ) + 1 := by
      rw [real_ceil_sub_one_add_one hbi0]; exact Nat.le_ceil (β i)
    nlinarith [hx.1]
  exact ⟨by linarith [nat_ceil_lt_add_one_of_neg_one_lt hy],
    by linarith [Nat.le_ceil (β i * x - altMaxValue (shiftBase β (i + 1).1))]⟩

/-- For an alternate base, `lazyAltBetaMap β` maps `lazyAltDomain β` into itself. -/
theorem mapsTo_lazyAltBetaMap_lazyAltDomain {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) :
    MapsTo (lazyAltBetaMap β) (lazyAltDomain β) (lazyAltDomain β) := by
  rintro ⟨i, x⟩ hx; rw [mem_lazyAltDomain_iff] at hx ⊢
  by_cases hle : x ≤ altMaxValue (shiftBase β i.1) - 1
  · rw [lazyAltBetaMap_of_le β hle]; dsimp only at hx ⊢
    have hbi0 : 0 < β i := zero_lt_one.trans (hβ i)
    have hc : ((Nat.ceil (β i) - 1 : ℕ) : ℝ) < β i := by
      have h1 := real_ceil_sub_one_add_one hbi0; linarith [Nat.ceil_lt_add_one hbi0.le]
    have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ i.1
    rw [cyclicBase_fin_val, ← shiftBase_succ_fin] at hrec
    exact ⟨mul_pos hbi0 hx.1, by nlinarith⟩
  · have hm := mapsTo_lazyAltBetaMap_lazyAltCoreDomain hβ ⟨not_le.mp hle, hx.2⟩
    rw [mem_lazyAltCoreDomain_iff] at hm
    exact ⟨(sub_nonneg.mpr (one_le_altMaxValue (shiftBase_one_lt hβ _))).trans_lt hm.1, hm.2⟩

/-- Every orbit in `lazyAltDomain β` under `lazyAltBetaMap β` eventually enters and remains in
`lazyAltCoreDomain β`. -/
theorem eventually_mem_lazyAltCoreDomain_lazyAltBetaMap {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {z : Fin p × ℝ} (hz : z ∈ lazyAltDomain β) :
    ∃ N : ℕ, ∀ n ≥ N, (lazyAltBetaMap β)^[n] z ∈ lazyAltCoreDomain β := by
  have h1 : ∃ N : ℕ, (lazyAltBetaMap β)^[N] z ∈ lazyAltCoreDomain β := by
    by_contra hno; push Not at hno
    have hle : ∀ n : ℕ, ((lazyAltBetaMap β)^[n] z).2 ≤
        altMaxValue (shiftBase β ((lazyAltBetaMap β)^[n] z).1.1) - 1 := fun n ↦
      by_contra fun hgt ↦ hno n (mem_lazyAltCoreDomain_iff.mpr
        ⟨not_le.mp hgt, (mem_lazyAltDomain_iff.mp
          (((mapsTo_lazyAltBetaMap_lazyAltDomain hβ).iterate n) hz)).2⟩)
    have hpow : ∀ n : ℕ, ((lazyAltBetaMap β)^[n] z).2 =
        baseProd (cyclicBase β) z.1.1 (z.1.1 + n) * z.2 := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', lazyAltBetaMap_of_le β (hle n),
          lazyAltBetaMap_iterate_fst, cyclicBase_add_fin_val β]
        dsimp only
        rw [ih, show z.1.1 + (n + 1) = z.1.1 + n + 1 by omega, baseProd_succ_right _ (by omega)]
        ring
    let r : ℝ := Finset.univ.inf' Finset.univ_nonempty β
    have hr : 1 < r := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hβ i
    let Mmax : ℝ := Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin p ↦ altMaxValue (shiftBase β i.1))
    have hzpos : 0 < z.2 := (mem_lazyAltDomain_iff.mp hz).1
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr)
      (Mmax / z.2)).exists
    have hgt : Mmax ≤ r ^ N * z.2 := by
      simpa [div_mul_cancel₀ _ hzpos.ne'] using mul_le_mul_of_nonneg_right hN hzpos.le
    have hbd : altMaxValue (shiftBase β ((lazyAltBetaMap β)^[N] z).1.1) ≤ Mmax := by
      rw [lazyAltBetaMap_iterate_fst]; exact shiftBase_altMaxValue_le β _
    have hlt1 : r ^ N * z.2 ≤ ((lazyAltBetaMap β)^[N] z).2 := by
      rw [hpow N]; exact mul_le_mul_of_nonneg_right (baseProd_cyclic_ge_pow hβ z.1.1 N) hzpos.le
    linarith [hle N]
  obtain ⟨N, hN⟩ := h1; refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, Function.iterate_add_apply]
  exact ((mapsTo_lazyAltBetaMap_lazyAltCoreDomain hβ).iterate k) hN

lemma lazyAltBetaMap_finOne_snd (β : Fin 1 → ℝ) (hβ : ∀ i, 1 < β i) (x : ℝ) (n : ℕ) :
    ((lazyAltBetaMap β)^[n] (0, x)).2 = (lazyBetaMap (β 0))^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lazyAltBetaMap_def, ih]
    have hfst : ((lazyAltBetaMap β)^[n] (0, x)).1 = 0 := Subsingleton.elim _ _
    have h1 : (1 : Fin 1) = 0 := Subsingleton.elim _ _
    simp [hfst, h1, altMaxValue_finOne β hβ, lazyBetaMap_def]
end MapsAndDomains

section DigitsAndLexicographic
open Filter Set

variable {p : ℕ} [NeZero p]

lemma greedyRem_cyclicBase_eq_extAltBetaMap_snd (β : Fin p → ℝ) (x : ℝ) (n : ℕ) :
    greedyRem (cyclicBase β) n x = ((extAltBetaMap β)^[n] (0, x)).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [greedyRem_succ, Function.iterate_succ_apply', extAltBetaMap_def, ih]
    have hfst : ((extAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
      simpa using extAltBetaMap_iterate_fst β n (0, x)
    rw [hfst, ← cyclicBase_fin_val β]; simp [cyclicBase]

lemma seqGreedyCompose_cyclicBase_eq_altBetaMap_snd (β : Fin p → ℝ) (x : ℝ) (n : ℕ) :
    seqGreedyCompose (cyclicBase β) n x = ((altBetaMap β)^[n] (0, x)).2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqGreedyCompose_succ, Function.iterate_succ_apply', altBetaMap_def, ih]
    have hfst : ((altBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
      simpa using altBetaMap_iterate_fst β n (0, x)
    rw [hfst, ← cyclicBase_fin_val β]; simp [cyclicBase]

/-- On $[0, 1)$, the second coordinate $\pi_2(T_{\boldsymbol{\beta}}^n(0, x))$ of the extended
greedy alternate-base map coincides with the sequential greedy composition
$T_{\beta_{n-1}} \circ \cdots \circ T_{\beta_0}(x)$. -/
theorem extAltBetaMap_iterate_snd_eq_seqGreedyCompose (β : Fin p → ℝ)
    {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    ((extAltBetaMap β)^[n] (0, x)).2 = seqGreedyCompose (cyclicBase β) n x := by
  rw [← greedyRem_cyclicBase_eq_extAltBetaMap_snd,
    greedyRem_eq_seqGreedyCompose (cyclicBase β) hx n]

lemma greedyDigit_eq_floor_altBetaMap (β : Fin p → ℝ) {x : ℝ} (hx : x ∈ Ico 0 1) (n : ℕ) :
    greedyDigit (cyclicBase β) x n =
      Nat.floor (cyclicBase β n * ((altBetaMap β)^[n] (0, x)).2) := by
  rw [greedyDigit_eq_floor_of_mem_Ico (cyclicBase β) hx n,
    seqGreedyCompose_cyclicBase_eq_altBetaMap_snd]

/-- For any alternate base `β`, $x \in [0, x_{\boldsymbol{\beta}})$, and the lexicographically
greatest tuple `c`, $\pi_2(T_{\boldsymbol{\beta}}^n(0, x))$ equals
$\beta_{n-1}\cdots \beta_0 x - \sum_{k=0}^{n-1} \beta_{n-1}\cdots\beta_{k+1} c_k$. -/
theorem extAltBetaMap_iterate_snd_eq_of_isGreatest {β : Fin p → ℝ}
    (hβ : ∀ i, 1 < β i) {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) (n : ℕ) {c : Lex (Fin n → ℕ)}
    (hc : IsGreatest
      {c : Lex (Fin n → ℕ) | (∀ k, c k < Nat.ceil (cyclicBase β k.1)) ∧
        (∑ k : Fin n, baseProd (cyclicBase β) (k.1 + 1) n * (c k : ℝ)) /
          baseProd (cyclicBase β) 0 n ≤ x} c) :
    ((extAltBetaMap β)^[n] (0, x)).2 =
      baseProd (cyclicBase β) 0 n * x -
        ∑ k : Fin n, baseProd (cyclicBase β) (k.1 + 1) n * (c k : ℝ) := by
  have heq : c = toLex fun k : Fin n ↦ greedyDigit (cyclicBase β) x k.1 :=
    hc.unique (greedyTuple_isGreatest (cyclicBase_one_lt hβ) hx.1 n)
  subst heq
  rw [← greedyRem_cyclicBase_eq_extAltBetaMap_snd,
    greedyRem_eq_sub_sum (cyclicBase_one_lt hβ) hx.1 n, ← Fin.sum_univ_eq_sum_range]; simp

/-- Convergence of the greedy alternate-base expansion on $[0, x_{\boldsymbol{\beta}})$. -/
theorem isBaseRepresentation_greedyDigit_cyclicBase {β : Fin p → ℝ}
    (hβ : ∀ i, 1 < β i) {x : ℝ} (hx : x ∈ Ico 0 (altMaxValue β)) :
    IsBaseRepresentation (cyclicBase β) x (greedyDigit (cyclicBase β) x) :=
  isBaseRepresentation_of_rem_le (isCantorBase_cyclicBase hβ)
    (greedyRem_eq_sub_sum (cyclicBase_one_lt hβ) hx.1) fun n ↦ by
      rw [greedyRem_cyclicBase_eq_extAltBetaMap_snd]
      have hzn := ((mapsTo_extAltBetaMap_extGreedyAltDomain hβ).iterate n)
        (by simpa using hx : ((0 : Fin p), x) ∈ extGreedyAltDomain β)
      exact ⟨(mem_extGreedyAltDomain_iff.mp hzn).1,
        (mem_extGreedyAltDomain_iff.mp hzn).2.le.trans (shiftBase_altMaxValue_le β _)⟩

/-- The $n$-th digit of the lazy $\boldsymbol{\beta}$-expansion of `x` along `β : Fin p → ℝ`. -/
noncomputable def lazyAltDigit (β : Fin p → ℝ) (x : ℝ) (n : ℕ) : ℕ :=
  let y := ((lazyAltBetaMap β)^[n] (0, x)).2
  if y ≤ altMaxValue (shiftBase β (Fin.ofNat p n).1) - 1 then 0
  else Nat.ceil (cyclicBase β n * y - altMaxValue (shiftBase β (Fin.ofNat p (n + 1)).1))

lemma lazyAltDigit_def (β : Fin p → ℝ) (x : ℝ) (n : ℕ) :
    lazyAltDigit β x n =
      let y := ((lazyAltBetaMap β)^[n] (0, x)).2
      if y ≤ altMaxValue (shiftBase β (Fin.ofNat p n).1) - 1 then 0
      else Nat.ceil (cyclicBase β n * y - altMaxValue (shiftBase β (Fin.ofNat p (n + 1)).1)) := rfl

lemma lazyAltDigit_eq_ceil_of_mem_core {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc (altMaxValue β - 1) (altMaxValue β)) (n : ℕ) :
    lazyAltDigit β x n =
      Nat.ceil (cyclicBase β n * ((lazyAltBetaMap β)^[n] (0, x)).2 -
        altMaxValue (shiftBase β (n + 1))) := by
  have hzn := ((mapsTo_lazyAltBetaMap_lazyAltCoreDomain hβ).iterate n)
    (by simpa using hx : ((0 : Fin p), x) ∈ lazyAltCoreDomain β)
  rw [mem_lazyAltCoreDomain_iff] at hzn
  have hfst : ((lazyAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
    simpa using lazyAltBetaMap_iterate_fst β n (0, x)
  rw [hfst, shiftBase_ofNat_val] at hzn
  rw [lazyAltDigit_def, shiftBase_ofNat_val, shiftBase_ofNat_val]; dsimp only
  simp [not_le.mpr hzn.1]

lemma lazyAltDigit_eq_ceil {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i) (x : ℝ) (n : ℕ) :
    lazyAltDigit β x n =
      Nat.ceil (cyclicBase β n * ((lazyAltBetaMap β)^[n] (0, x)).2 -
        altMaxValue (shiftBase β (n + 1))) := by
  rw [lazyAltDigit_def]; dsimp only
  rw [shiftBase_ofNat_val, shiftBase_ofNat_val]
  split_ifs with hle
  · have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ n
    have hc : ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) < cyclicBase β n :=
      Nat.lt_ceil.mp (Nat.sub_lt (Nat.ceil_pos.mpr (cyclicBase_pos hβ n)) zero_lt_one)
    have hneg : cyclicBase β n * ((lazyAltBetaMap β)^[n] (0, x)).2 -
        altMaxValue (shiftBase β (n + 1)) ≤ 0 := by nlinarith [cyclicBase_pos hβ n]
    exact (Nat.ceil_eq_zero.mpr hneg).symm
  · rfl

lemma lazyAltDigit_lt_ceil {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (n : ℕ) :
    lazyAltDigit β x n < Nat.ceil (cyclicBase β n) := by
  rw [lazyAltDigit_eq_ceil hβ x n]
  have hzn := ((mapsTo_lazyAltBetaMap_lazyAltDomain hβ).iterate n)
    (by simpa using hx : ((0 : Fin p), x) ∈ lazyAltDomain β)
  rw [mem_lazyAltDomain_iff] at hzn
  have hfst : ((lazyAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
    simpa using lazyAltBetaMap_iterate_fst β n (0, x)
  rw [hfst, shiftBase_ofNat_val] at hzn
  have hrec := cyclicBase_mul_altMaxValue_shiftBase hβ n
  have hle : cyclicBase β n * ((lazyAltBetaMap β)^[n] (0, x)).2 -
      altMaxValue (shiftBase β (n + 1)) ≤ ((Nat.ceil (cyclicBase β n) - 1 : ℕ) : ℝ) := by
    nlinarith [cyclicBase_pos hβ n, hzn.2]
  have hceil := Nat.ceil_le.mpr hle
  have hpos : 0 < Nat.ceil (cyclicBase β n) := Nat.ceil_pos.mpr (cyclicBase_pos hβ n)
  omega

lemma lazyAltBetaMap_iterate_snd_succ (β : Fin p → ℝ) (x : ℝ) (n : ℕ) :
    ((lazyAltBetaMap β)^[n + 1] (0, x)).2 =
      cyclicBase β n * ((lazyAltBetaMap β)^[n] (0, x)).2 - (lazyAltDigit β x n : ℝ) := by
  have hfst : ((lazyAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
    simpa using lazyAltBetaMap_iterate_fst β n (0, x)
  have hbn : β (Fin.ofNat p n) = cyclicBase β n := by
    rw [← cyclicBase_fin_val β]; simp [cyclicBase]
  rw [Function.iterate_succ_apply', lazyAltBetaMap_def, hfst, hbn, ← fin_ofNat_succ,
    lazyAltDigit_def]
  dsimp only; split_ifs <;> simp

private lemma lazyAltBetaMap_iterate_snd_eq_sub_sum (β : Fin p → ℝ) (x : ℝ) (n : ℕ) :
    ((lazyAltBetaMap β)^[n] (0, x)).2 =
      baseProd (cyclicBase β) 0 n * x -
        ∑ k ∈ Finset.range n,
          baseProd (cyclicBase β) (k + 1) n * (lazyAltDigit β x k : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [lazyAltBetaMap_iterate_snd_succ, ih, baseProd_succ_right _ (Nat.zero_le n),
      Finset.sum_range_succ, baseProd_self, one_mul, mul_sub, Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n,
        cyclicBase β n * (baseProd (cyclicBase β) (k + 1) n * (lazyAltDigit β x k : ℝ)) =
        ∑ k ∈ Finset.range n,
          baseProd (cyclicBase β) (k + 1) (n + 1) * (lazyAltDigit β x k : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [baseProd_succ_right _ (Finset.mem_range.mp hk)]; ring
    rw [hsum]; ring

/-- The lazy tuple `(lazyAltDigit β x 0, ..., lazyAltDigit β x (n - 1))` is the lexicographically
least `n`-tuple in $\prod_{k=0}^{n-1} [\![0, \lceil \beta_k \rceil - 1]\!]$ whose weighted sum
plus the maximal tail from index `n` is at least `x`. -/
theorem lazyAltTuple_isLeast {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (n : ℕ) :
    IsLeast
      {c : Lex (Fin n → ℕ) | (∀ k, c k < Nat.ceil (cyclicBase β k.1)) ∧
        x ≤ (∑ k : Fin n, baseProd (cyclicBase β) (k.1 + 1) n * (c k : ℝ)) /
          baseProd (cyclicBase β) 0 n +
          ∑' m : ℕ, ((Nat.ceil (cyclicBase β (n + m)) - 1 : ℕ) : ℝ) /
            baseWeight (cyclicBase β) (n + m)}
      (toLex fun k : Fin n ↦ lazyAltDigit β x k.1) := by
  have hpos := cyclicBase_pos hβ
  have hz0 : ((0 : Fin p), x) ∈ lazyAltDomain β := by simpa using hx
  refine ⟨⟨fun k ↦ lazyAltDigit_lt_ceil hβ hx k.1, ?_⟩, fun c' ⟨hc'_lt, hc'_ge⟩ ↦ ?_⟩
  · simp only [Pi.toLex_apply]
    rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ baseProd (cyclicBase β) (k + 1) n * (lazyAltDigit β x k : ℝ)),
      altMaxValue_shiftBase_tail hβ n, ← add_div, le_div_iff₀ (baseProd_pos hpos 0 n)]
    have hzn := ((mapsTo_lazyAltBetaMap_lazyAltDomain hβ).iterate n) hz0
    rw [mem_lazyAltDomain_iff] at hzn
    have hfst : ((lazyAltBetaMap β)^[n] (0, x)).1 = Fin.ofNat p n := by
      simpa using lazyAltBetaMap_iterate_fst β n (0, x)
    rw [hfst, shiftBase_ofNat_val] at hzn
    linarith [lazyAltBetaMap_iterate_snd_eq_sub_sum β x n, hzn.2]
  · refine not_lt.mp fun hlt ↦ ?_; obtain ⟨m, hm_eq, hm_lt⟩ := hlt; have hm := m.2
    rw [sum_fin_div_baseWeight hpos n (fun k ↦ c' k)] at hc'_ge
    have hs := summable_altMaxValue hβ
    let f : ℕ → ℝ := fun k ↦ ((Nat.ceil (cyclicBase β k) - 1 : ℕ) : ℝ) / baseWeight (cyclicBase β) k
    have hfin_eq : ∑ k : Fin n, (c' k : ℝ) / baseWeight (cyclicBase β) k.1 =
        ∑ k ∈ Finset.range n,
          if hk : k < n then (c' ⟨k, hk⟩ : ℝ) / baseWeight (cyclicBase β) k else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [k.2]
    have hsub1 : ∑ k : Fin n, (c' k : ℝ) / baseWeight (cyclicBase β) k.1 ≤
        (∑ k ∈ Finset.range (m.1 + 1),
          (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) / baseWeight (cyclicBase β) k) +
          ∑ k ∈ Finset.Ico (m.1 + 1) n, f k := by
      rw [hfin_eq]
      have hrg : Finset.range n = Finset.range (m.1 + 1) ∪ Finset.Ico (m.1 + 1) n := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hrg, Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega)]
      refine add_le_add (le_of_eq (Finset.sum_congr rfl fun k hk ↦ ?_))
        (Finset.sum_le_sum fun k hk ↦ ?_)
      · have hk' : k < n := by simp only [Finset.mem_range] at hk; omega
        simp [hk']
      · have hk' := Finset.mem_Ico.mp hk; simp only [hk'.2, ↓reduceDIte]
        refine div_le_div_of_nonneg_right ?_ (baseWeight_pos hpos k).le
        exact_mod_cast Nat.le_sub_one_of_lt (hc'_lt ⟨k, hk'.2⟩)
    have hts : (∑ k ∈ Finset.Ico (m.1 + 1) n, f k) + ∑' r : ℕ, f (n + r) =
        ∑' r : ℕ, f (m.1 + 1 + r) := by
      have hsm : Summable (fun r : ℕ ↦ f (m.1 + 1 + r)) := by
        simpa [add_comm] using (summable_nat_add_iff (m.1 + 1)).mpr hs
      have hsplit := hsm.sum_add_tsum_nat_add (n - (m.1 + 1))
      have hico : ∑ k ∈ Finset.range (n - (m.1 + 1)), f (m.1 + 1 + k) =
          ∑ k ∈ Finset.Ico (m.1 + 1) n, f k :=
        Finset.sum_bij (fun k _ ↦ m.1 + 1 + k)
          (fun k hk ↦ Finset.mem_Ico.mpr ⟨by omega, by simp only [Finset.mem_range] at hk; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - (m.1 + 1), Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hk; omega),
            by have := Finset.mem_Ico.mp hk; omega⟩)
          (fun _ _ ↦ rfl)
      have htail_eq : (∑' i : ℕ, f (m.1 + 1 + (i + (n - (m.1 + 1))))) = ∑' r : ℕ, f (n + r) := by
        congr 1; ext r; congr 1; omega
      linarith
    have hx_le : x ≤ (∑ k ∈ Finset.range (m.1 + 1),
        (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) / baseWeight (cyclicBase β) k) +
        altMaxValue (shiftBase β (m.1 + 1)) / baseProd (cyclicBase β) 0 (m.1 + 1) := by
      rw [← altMaxValue_shiftBase_tail hβ (m.1 + 1)]
      exact hc'_ge.trans (by dsimp [f] at hsub1 hts; linarith)
    rw [← sum_mul_baseProd_div_eq hpos, ← add_div,
      le_div_iff₀ (baseProd_pos hpos 0 (m.1 + 1)), Finset.sum_range_succ, baseProd_self, one_mul]
      at hx_le
    simp only [hm, ↓reduceDIte] at hx_le
    have hpref : ∑ k ∈ Finset.range m.1, baseProd (cyclicBase β) (k + 1) (m.1 + 1) *
        (if hk : k < n then (c' ⟨k, hk⟩ : ℝ) else 0) =
        cyclicBase β m.1 * ∑ k ∈ Finset.range m.1,
          baseProd (cyclicBase β) (k + 1) m.1 * (lazyAltDigit β x k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m.1 := Finset.mem_range.mp hk
      have heq : (c' ⟨k, by omega⟩ : ℕ) = lazyAltDigit β x k :=
        hm_eq ⟨k, by omega⟩ (Fin.mk_lt_mk.mpr hkm)
      simp only [show k < n by omega, ↓reduceDIte, heq, baseProd_succ_right _ hkm]; ring
    rw [hpref, baseProd_succ_right _ (Nat.zero_le m.1)] at hx_le
    have hrem := lazyAltBetaMap_iterate_snd_eq_sub_sum β x m.1
    have hle_c' : cyclicBase β m.1 * ((lazyAltBetaMap β)^[m.1] (0, x)).2 -
        altMaxValue (shiftBase β (m.1 + 1)) ≤ (c' m : ℝ) := by
      have hm_eq' : (⟨m.1, hm⟩ : Fin n) = m := rfl
      have hcomm : x * (baseProd (cyclicBase β) 0 m.1 * cyclicBase β m.1) =
          cyclicBase β m.1 * (baseProd (cyclicBase β) 0 m.1 * x) := by ring
      rw [hm_eq', hcomm] at hx_le; rw [hrem, mul_sub]; linarith
    have hc'_lt_d : c' m < lazyAltDigit β x m.1 := hm_lt
    rw [lazyAltDigit_eq_ceil hβ x m.1] at hc'_lt_d
    exact (Nat.ceil_le.mpr hle_c').not_gt hc'_lt_d

/-- For any alternate base `β`, $x \in (0, x_{\boldsymbol{\beta}}]$, and the lexicographically
least tuple `c`, $\pi_2(L_{\boldsymbol{\beta}}^n(0, x))$ equals
$\beta_{n-1}\cdots \beta_0 x - \sum_{k=0}^{n-1} \beta_{n-1}\cdots\beta_{k+1} c_k$. -/
theorem lazyAltBetaMap_iterate_snd_eq_of_isLeast {β : Fin p → ℝ}
    (hβ : ∀ i, 1 < β i) {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (n : ℕ) {c : Lex (Fin n → ℕ)}
    (hc : IsLeast
      {c : Lex (Fin n → ℕ) | (∀ k, c k < Nat.ceil (cyclicBase β k.1)) ∧
        x ≤ (∑ k : Fin n, baseProd (cyclicBase β) (k.1 + 1) n * (c k : ℝ)) /
          baseProd (cyclicBase β) 0 n +
          ∑' m : ℕ, ((Nat.ceil (cyclicBase β (n + m)) - 1 : ℕ) : ℝ) /
            baseWeight (cyclicBase β) (n + m)} c) :
    ((lazyAltBetaMap β)^[n] (0, x)).2 =
      baseProd (cyclicBase β) 0 n * x -
        ∑ k : Fin n, baseProd (cyclicBase β) (k.1 + 1) n * (c k : ℝ) := by
  have heq : c = toLex fun k : Fin n ↦ lazyAltDigit β x k.1 :=
    hc.unique (lazyAltTuple_isLeast hβ hx n)
  subst heq; rw [lazyAltBetaMap_iterate_snd_eq_sub_sum, ← Fin.sum_univ_eq_sum_range]; simp

/-- Step-by-step lazy algorithm characterization: `lazyAltDigit β x N` is the least digit in
$[\![0, \lceil \beta_N \rceil - 1]\!]$ whose cumulative series plus shifted tail from `N + 1`
is `≥ x`. -/
theorem lazyAltDigit_isLeast {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (N : ℕ) :
    IsLeast
      {d : ℕ | d < Nat.ceil (cyclicBase β N) ∧
        x ≤ (∑ n ∈ Finset.range N, (lazyAltDigit β x n : ℝ) / baseWeight (cyclicBase β) n) +
          (d : ℝ) / baseWeight (cyclicBase β) N +
          altMaxValue (shiftBase β (N + 1)) / baseWeight (cyclicBase β) N}
      (lazyAltDigit β x N) := by
  have hpos := cyclicBase_pos hβ
  have hsum : ∑ n ∈ Finset.range N, (lazyAltDigit β x n : ℝ) / baseWeight (cyclicBase β) n =
      x - ((lazyAltBetaMap β)^[N] (0, x)).2 / baseProd (cyclicBase β) 0 N := by
    rw [← sum_mul_baseProd_div_eq hpos, lazyAltBetaMap_iterate_snd_eq_sub_sum β x N, sub_div,
      mul_div_cancel_left₀ _ (baseProd_pos hpos 0 N).ne']; ring
  have hiff (d : ℕ) :
      x ≤ (∑ n ∈ Finset.range N, (lazyAltDigit β x n : ℝ) / baseWeight (cyclicBase β) n) +
        (d : ℝ) / baseWeight (cyclicBase β) N +
        altMaxValue (shiftBase β (N + 1)) / baseWeight (cyclicBase β) N ↔
        cyclicBase β N * ((lazyAltBetaMap β)^[N] (0, x)).2 -
          altMaxValue (shiftBase β (N + 1)) ≤ (d : ℝ) := by
    rw [hsum, ← baseProd_zero_succ, baseProd_succ_right _ (Nat.zero_le N)]
    have hp0 : 0 < baseProd (cyclicBase β) 0 N := baseProd_pos hpos 0 N
    have hden : 0 < baseProd (cyclicBase β) 0 N * cyclicBase β N := mul_pos hp0 (hpos N)
    constructor <;> intro h
    · have h' : ((lazyAltBetaMap β)^[N] (0, x)).2 / baseProd (cyclicBase β) 0 N ≤
          ((d : ℝ) + altMaxValue (shiftBase β (N + 1))) /
            (baseProd (cyclicBase β) 0 N * cyclicBase β N) := by rw [add_div]; linarith
      rw [div_le_div_iff₀ hp0 hden] at h'; nlinarith
    · have h' : ((lazyAltBetaMap β)^[N] (0, x)).2 / baseProd (cyclicBase β) 0 N ≤
          ((d : ℝ) + altMaxValue (shiftBase β (N + 1))) /
            (baseProd (cyclicBase β) 0 N * cyclicBase β N) := by
        rw [div_le_div_iff₀ hp0 hden]; nlinarith
      rw [add_div] at h'; linarith
  refine ⟨⟨lazyAltDigit_lt_ceil hβ hx N, (hiff _).mpr ?_⟩, fun d ⟨_, hd2⟩ ↦ ?_⟩
  · rw [lazyAltDigit_eq_ceil hβ x N]; exact Nat.le_ceil _
  · rw [lazyAltDigit_eq_ceil hβ x N]; exact Nat.ceil_le.mpr ((hiff d).mp hd2)

/-- Equivalent infinite-tail formulation of the lazy alternate-base algorithm:
`lazyAltDigit β x N` is the least digit in $[\![0, \lceil \beta_N \rceil - 1]\!]$ such that
$\sum_{n=0}^{N-1} a_n / \prod_{k=0}^n \beta_k + d / \prod_{k=0}^N \beta_k +
\sum_{m=0}^{\infty} (\lceil \beta_{N+1+m} \rceil - 1) / \prod_{k=0}^{N+1+m} \beta_k \ge x$. -/
theorem lazyAltDigit_isLeast_tsum {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (N : ℕ) :
    IsLeast
      {d : ℕ | d < Nat.ceil (cyclicBase β N) ∧
        x ≤ (∑ n ∈ Finset.range N, (lazyAltDigit β x n : ℝ) / baseWeight (cyclicBase β) n) +
          (d : ℝ) / baseWeight (cyclicBase β) N +
          ∑' m : ℕ, ((Nat.ceil (cyclicBase β (N + 1 + m)) - 1 : ℕ) : ℝ) /
            baseWeight (cyclicBase β) (N + 1 + m)}
      (lazyAltDigit β x N) := by
  simpa [altMaxValue_shiftBase_tail hβ (N + 1), baseProd_zero_succ] using
    lazyAltDigit_isLeast hβ hx N

/-- Every partial sum of the lazy expansion is strictly less than `x` for
$x \in (0, x_{\boldsymbol{\beta}}]$. -/
theorem sum_lazyAltDigit_div_lt {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) (N : ℕ) :
    ∑ n ∈ Finset.range N, (lazyAltDigit β x n : ℝ) / baseWeight (cyclicBase β) n < x := by
  have hpos := cyclicBase_pos hβ
  have hzn := ((mapsTo_lazyAltBetaMap_lazyAltDomain hβ).iterate N)
    (by simpa using hx : ((0 : Fin p), x) ∈ lazyAltDomain β)
  rw [← sum_mul_baseProd_div_eq hpos, div_lt_iff₀ (baseProd_pos hpos 0 N)]
  linarith [lazyAltBetaMap_iterate_snd_eq_sub_sum β x N, (mem_lazyAltDomain_iff.mp hzn).1]

/-- Convergence of the lazy alternate-base expansion on $(0, x_{\boldsymbol{\beta}}]$. -/
theorem isBaseRepresentation_lazyAltDigit {β : Fin p → ℝ} (hβ : ∀ i, 1 < β i)
    {x : ℝ} (hx : x ∈ Ioc 0 (altMaxValue β)) :
    IsBaseRepresentation (cyclicBase β) x (lazyAltDigit β x) :=
  isBaseRepresentation_of_rem_le (isCantorBase_cyclicBase hβ)
    (lazyAltBetaMap_iterate_snd_eq_sub_sum β x) fun n ↦ by
      have hzn := ((mapsTo_lazyAltBetaMap_lazyAltDomain hβ).iterate n)
        (by simpa using hx : ((0 : Fin p), x) ∈ lazyAltDomain β)
      exact ⟨(mem_lazyAltDomain_iff.mp hzn).1.le,
        (mem_lazyAltDomain_iff.mp hzn).2.trans (shiftBase_altMaxValue_le β _)⟩
end DigitsAndLexicographic
end AlternateBaseTransformations

section ConcreteExamples
open Set

/-- The length-`2` alternate base $\boldsymbol{\beta} = ((1 + \sqrt{13})/2, (5 + \sqrt{13})/6)$. -/
noncomputable def racine13Base : Fin 2 → ℝ :=
  ![((1 + Real.sqrt 13) / 2), ((5 + Real.sqrt 13) / 6)]

lemma racine13Base_def :
    racine13Base = ![((1 + Real.sqrt 13) / 2), ((5 + Real.sqrt 13) / 6)] := rfl

private lemma sqrt13_bounds : (3.6055 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < 3.6056 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

private lemma sqrt5_bounds : (2.236 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 < 2.2361 :=
  ⟨by rw [Real.lt_sqrt (by norm_num)]; norm_num, by rw [Real.sqrt_lt' (by norm_num)]; norm_num⟩

/-- `racine13Base` is a valid alternate base. -/
theorem isAlternateBase_racine13Base : IsAlternateBase racine13Base := by
  refine ⟨by norm_num, fun i ↦ ?_⟩
  have hs := sqrt13_bounds; fin_cases i <;> simp [racine13Base] <;> linarith

private lemma racine13Base_ceils :
    Nat.ceil (racine13Base 0) = 3 ∧ Nat.ceil (racine13Base 1) = 2 := by
  have hs := sqrt13_bounds
  refine ⟨le_antisymm (Nat.ceil_le.mpr (by simp [racine13Base]; linarith))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by simp [racine13Base]; linarith))),
    le_antisymm (Nat.ceil_le.mpr (by simp [racine13Base]; linarith))
      (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr (by simp [racine13Base]; linarith)))⟩

/-- For `racine13Base`, $x_{\boldsymbol{\beta}} = (5 + 7\sqrt{13})/18$. -/
theorem altMaxValue_racine13Base :
    altMaxValue racine13Base = (5 + 7 * Real.sqrt 13) / 18 := by
  have hβ := isAlternateBase_racine13Base.2
  rw [altMaxValue_eq_div hβ, Fin.sum_univ_two, Fin.prod_univ_two]
  have hIoi0 : Finset.Ioi (0 : Fin 2) = {1} := by decide
  have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
  rw [hIoi0, hIoi1, Finset.prod_singleton, Finset.prod_empty,
    racine13Base_ceils.1, racine13Base_ceils.2]
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hne : racine13Base 0 * racine13Base 1 - 1 ≠ 0 := by
    have : 1 < racine13Base 0 * racine13Base 1 := by nlinarith [hβ 0, hβ 1]
    linarith
  rw [div_eq_iff hne]
  simp only [racine13Base, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp; ring_nf
  rw [show Real.sqrt 13 ^ 3 = 13 * Real.sqrt 13 by rw [pow_succ, hsq], hsq]; ring

/-- For `racine13Base`, $x_{\boldsymbol{\beta}^{(1)}} = (2 + \sqrt{13})/3$. -/
theorem altMaxValue_shift_racine13Base :
    altMaxValue (shiftBase racine13Base 1) = (2 + Real.sqrt 13) / 3 := by
  have hβ := isAlternateBase_racine13Base.2
  have hrec := altMaxValue_shiftBase_rec hβ 0
  have hcb0 : cyclicBase racine13Base 0 = racine13Base 0 := cyclicBase_fin_val racine13Base 0
  rw [shiftBase_zero, hcb0, racine13Base_ceils.1, altMaxValue_racine13Base] at hrec
  have hsq : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
  have h0 : racine13Base 0 = (1 + Real.sqrt 13) / 2 := rfl
  rw [h0, eq_div_iff (by linarith [sqrt13_bounds])] at hrec; norm_num at hrec; nlinarith

/-- Counterexample showing that replacing the shifted maximal tail `x_{\boldsymbol{\beta}^{(N+1)}}`
by `x_{\boldsymbol{\beta}^{(N)}}` in the lazy algorithm inequality fails for `racine13Base` at
`N = 0` and `x = altMaxValue (shiftBase racine13Base 1) / racine13Base 0`. -/
theorem lazy_tail_shift_counterexample_racine13 :
    let x : ℝ := altMaxValue (shiftBase racine13Base 1) / racine13Base 0
    IsAlternateBase racine13Base ∧
      x ∈ Ioc 0 (altMaxValue racine13Base) ∧
      ((0 : ℕ) : ℝ) / baseWeight (cyclicBase racine13Base) 0 +
        altMaxValue (shiftBase racine13Base 1) / baseWeight (cyclicBase racine13Base) 0 ≥ x ∧
      ¬ (((0 : ℕ) : ℝ) / baseWeight (cyclicBase racine13Base) 0 +
        altMaxValue (shiftBase racine13Base 0) / baseWeight (cyclicBase racine13Base) 0 ≥ x) := by
  dsimp only
  have hβ := isAlternateBase_racine13Base
  have hβ0 : 0 < racine13Base 0 := zero_lt_one.trans (hβ.2 0)
  have hbw0 : baseWeight (cyclicBase racine13Base) 0 = racine13Base 0 := by
    rw [baseWeight_zero]; exact cyclicBase_fin_val racine13Base 0
  have hs := sqrt13_bounds
  have hM0 : altMaxValue racine13Base = (5 + 7 * Real.sqrt 13) / 18 := altMaxValue_racine13Base
  have hM1 : altMaxValue (shiftBase racine13Base 1) = (2 + Real.sqrt 13) / 3 :=
    altMaxValue_shift_racine13Base
  have h0 : racine13Base 0 = (1 + Real.sqrt 13) / 2 := rfl
  have hM0_lt_M1 : altMaxValue racine13Base < altMaxValue (shiftBase racine13Base 1) := by
    rw [hM0, hM1]; linarith
  refine ⟨hβ, ⟨div_pos (by rw [hM1]; linarith) hβ0, ?_⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hβ0, hM0, hM1, h0]
    nlinarith [hs.1, hs.2]
  · rw [hbw0]; simp
  · rw [hbw0, shiftBase_zero]; simp only [Nat.cast_zero, zero_div, zero_add, ge_iff_le, not_le]
    exact div_lt_div_of_pos_right hM0_lt_M1 hβ0

private lemma mul_mem_Ioo {a1 a a2 b1 b b2 : ℝ} (ha0 : 0 ≤ a1) (hb0 : 0 ≤ b1)
    (ha : a1 < a ∧ a < a2) (hb : b1 < b ∧ b < b2) : a1 * b1 < a * b ∧ a * b < a2 * b2 :=
  ⟨by nlinarith, by nlinarith⟩

private lemma floor_eq_of_bounds {x : ℝ} {d : ℕ} (h1 : (d : ℝ) ≤ x) (h2 : x < (d : ℝ) + 1) :
    Nat.floor x = d := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg d) h1)).mpr ⟨h1, h2⟩

private lemma ceil_eq_of_bounds {y : ℝ} {d : ℕ} (h1 : (d : ℝ) - 1 < y) (h2 : y ≤ (d : ℝ)) :
    Nat.ceil y = d := by
  by_cases hd : d = 0
  · subst hd; exact Nat.ceil_eq_zero.mpr (by simpa using h2)
  · refine le_antisymm (Nat.ceil_le.mpr h2) ?_
    have : d = (d - 1) + 1 := by omega
    rw [this, Nat.add_one_le_iff, Nat.lt_ceil]
    push_cast [show 1 ≤ d by omega] at h1 ⊢; linarith

private lemma greedy_step_aux {b y : ℝ} {d : ℕ} (hfl : Nat.floor (b * y) = d) (hy : 0 ≤ y)
    (hb : 0 ≤ b) : betaMap b y = b * y - (d : ℝ) := by
  rw [betaMap_apply, Int.fract]
  have h1 : ((d : ℤ) : ℝ) ≤ b * y := by
    rw [← hfl]; exact_mod_cast Nat.floor_le (mul_nonneg hb hy)
  have h2 : b * y < ((d : ℤ) : ℝ) + 1 := by
    rw [← hfl]; exact_mod_cast Nat.lt_floor_add_one (b * y)
  rw [Int.floor_eq_iff.mpr ⟨h1, h2⟩, Int.cast_natCast]

private lemma racine13_cyclic_vals :
    cyclicBase racine13Base 0 = (1 + Real.sqrt 13) / 2 ∧
    cyclicBase racine13Base 1 = (5 + Real.sqrt 13) / 6 ∧
    cyclicBase racine13Base 2 = (1 + Real.sqrt 13) / 2 ∧
    cyclicBase racine13Base 3 = (5 + Real.sqrt 13) / 6 ∧
    cyclicBase racine13Base 4 = (1 + Real.sqrt 13) / 2 := by
  have h0 : cyclicBase racine13Base 0 = (1 + Real.sqrt 13) / 2 := rfl
  have h1 : cyclicBase racine13Base 1 = (5 + Real.sqrt 13) / 6 := rfl
  refine ⟨h0, h1, ?_, ?_, ?_⟩
  · simpa using (cyclicBase_add_self racine13Base 0).trans h0
  · simpa using (cyclicBase_add_self racine13Base 1).trans h1
  · simpa using ((cyclicBase_add_self racine13Base 2).trans
      (cyclicBase_add_self racine13Base 0)).trans h0

private lemma racine13_cyclic_bounds :
    ((2.30275 : ℝ) < cyclicBase racine13Base 0 ∧ cyclicBase racine13Base 0 < 2.3028) ∧
    ((1.43425 : ℝ) < cyclicBase racine13Base 1 ∧ cyclicBase racine13Base 1 < 1.43427) := by
  obtain ⟨hb0, hb1, _⟩ := racine13_cyclic_vals
  exact ⟨by rw [hb0]; exact ⟨by linarith [sqrt13_bounds], by linarith [sqrt13_bounds]⟩,
    by rw [hb1]; exact ⟨by linarith [sqrt13_bounds], by linarith [sqrt13_bounds]⟩⟩

/-- The first five digits of the greedy `racine13Base`-expansion of `(1 + √5)/5` are
`[1, 0, 1, 0, 2]`. -/
theorem greedyDigits_racine13Base_golden :
    [greedyDigit (cyclicBase racine13Base) ((1 + Real.sqrt 5) / 5) 0,
     greedyDigit (cyclicBase racine13Base) ((1 + Real.sqrt 5) / 5) 1,
     greedyDigit (cyclicBase racine13Base) ((1 + Real.sqrt 5) / 5) 2,
     greedyDigit (cyclicBase racine13Base) ((1 + Real.sqrt 5) / 5) 3,
     greedyDigit (cyclicBase racine13Base) ((1 + Real.sqrt 5) / 5) 4] = [1, 0, 1, 0, 2] := by
  let β := cyclicBase racine13Base
  let x : ℝ := (1 + Real.sqrt 5) / 5
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := racine13_cyclic_vals
  obtain ⟨hb0_bd, hb1_bd⟩ := racine13_cyclic_bounds
  have hx_bd : (0.6472 : ℝ) < x ∧ x < 0.64722 := by
    dsimp [x]; exact ⟨by linarith [sqrt5_bounds], by linarith [sqrt5_bounds]⟩
  have hx : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp0 := mul_mem_Ioo (by norm_num) (by norm_num) hb0_bd hx_bd
  have hd0 : greedyDigit β x 0 = 1 := by
    rw [greedyDigit_eq_floor_of_mem_Ico β hx 0, seqGreedyCompose_zero]
    exact floor_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  have hy1 : seqGreedyCompose β 1 x = β 0 * x - 1 := by
    rw [seqGreedyCompose_succ, seqGreedyCompose_zero]
    have hfl : Nat.floor (β 0 * x) = 1 := by
      simpa [seqGreedyCompose_zero] using (greedyDigit_eq_floor_of_mem_Ico β hx 0).symm.trans hd0
    rw [greedy_step_aux hfl (by linarith) (by linarith), Nat.cast_one]
  have hy1_bd : (0.4903 : ℝ) < seqGreedyCompose β 1 x ∧ seqGreedyCompose β 1 x < 0.4905 := by
    rw [hy1]; exact ⟨by linarith, by linarith⟩
  have hp1 := mul_mem_Ioo (by norm_num) (by norm_num) hb1_bd hy1_bd
  have hd1 : greedyDigit β x 1 = 0 := by
    rw [greedyDigit_eq_floor_of_mem_Ico β hx 1]
    exact floor_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  have hy2 : seqGreedyCompose β 2 x = β 1 * seqGreedyCompose β 1 x := by
    rw [seqGreedyCompose_succ]
    have hfl : Nat.floor (β 1 * seqGreedyCompose β 1 x) = 0 := by
      rw [← greedyDigit_eq_floor_of_mem_Ico β hx 1, hd1]
    rw [greedy_step_aux hfl (by linarith) (by linarith), Nat.cast_zero, sub_zero]
  have hy2_bd : (0.7032 : ℝ) < seqGreedyCompose β 2 x ∧ seqGreedyCompose β 2 x < 0.7036 := by
    rw [hy2]; exact ⟨by linarith, by linarith⟩
  have hb2_bd : (2.30275 : ℝ) < β 2 ∧ β 2 < 2.3028 := by
    change _ < cyclicBase _ 2 ∧ _; rwa [hb2, ← hb0]
  have hp2 := mul_mem_Ioo (by norm_num) (by norm_num) hb2_bd hy2_bd
  have hd2 : greedyDigit β x 2 = 1 := by
    rw [greedyDigit_eq_floor_of_mem_Ico β hx 2]
    exact floor_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  have hy3 : seqGreedyCompose β 3 x = β 2 * seqGreedyCompose β 2 x - 1 := by
    rw [seqGreedyCompose_succ]
    have hfl : Nat.floor (β 2 * seqGreedyCompose β 2 x) = 1 := by
      rw [← greedyDigit_eq_floor_of_mem_Ico β hx 2, hd2]
    rw [greedy_step_aux hfl (by linarith) (by linarith), Nat.cast_one]
  have hy3_bd : (0.6192 : ℝ) < seqGreedyCompose β 3 x ∧ seqGreedyCompose β 3 x < 0.6203 := by
    rw [hy3]; exact ⟨by linarith, by linarith⟩
  have hb3_bd : (1.43425 : ℝ) < β 3 ∧ β 3 < 1.43427 := by
    change _ < cyclicBase _ 3 ∧ _; rwa [hb3, ← hb1]
  have hp3 := mul_mem_Ioo (by norm_num) (by norm_num) hb3_bd hy3_bd
  have hd3 : greedyDigit β x 3 = 0 := by
    rw [greedyDigit_eq_floor_of_mem_Ico β hx 3]
    exact floor_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  have hy4 : seqGreedyCompose β 4 x = β 3 * seqGreedyCompose β 3 x := by
    rw [seqGreedyCompose_succ]
    have hfl : Nat.floor (β 3 * seqGreedyCompose β 3 x) = 0 := by
      rw [← greedyDigit_eq_floor_of_mem_Ico β hx 3, hd3]
    rw [greedy_step_aux hfl (by linarith) (by linarith), Nat.cast_zero, sub_zero]
  have hy4_bd : (0.888 : ℝ) < seqGreedyCompose β 4 x ∧ seqGreedyCompose β 4 x < 0.8897 := by
    rw [hy4]; exact ⟨by linarith, by linarith⟩
  have hb4_bd : (2.30275 : ℝ) < β 4 ∧ β 4 < 2.3028 := by
    change _ < cyclicBase _ 4 ∧ _; rwa [hb4, ← hb0]
  have hp4 := mul_mem_Ioo (by norm_num) (by norm_num) hb4_bd hy4_bd
  have hd4 : greedyDigit β x 4 = 2 := by
    rw [greedyDigit_eq_floor_of_mem_Ico β hx 4]
    exact floor_eq_of_bounds (by push_cast; linarith) (by push_cast; linarith)
  simp [β, x, hd0, hd1, hd2, hd3, hd4]

/-- The first five digits of the lazy `racine13Base`-expansion of `(1 + √5)/5` are
`[0, 1, 1, 1, 2]`. -/
theorem lazyDigits_racine13Base_golden :
    [lazyAltDigit racine13Base ((1 + Real.sqrt 5) / 5) 0,
     lazyAltDigit racine13Base ((1 + Real.sqrt 5) / 5) 1,
     lazyAltDigit racine13Base ((1 + Real.sqrt 5) / 5) 2,
     lazyAltDigit racine13Base ((1 + Real.sqrt 5) / 5) 3,
     lazyAltDigit racine13Base ((1 + Real.sqrt 5) / 5) 4] = [0, 1, 1, 1, 2] := by
  have hβ := isAlternateBase_racine13Base.2
  let x : ℝ := (1 + Real.sqrt 5) / 5
  obtain ⟨hb0, hb1, hb2, hb3, hb4⟩ := racine13_cyclic_vals
  obtain ⟨hb0_bd, hb1_bd⟩ := racine13_cyclic_bounds
  have hx_bd : (0.6472 : ℝ) < x ∧ x < 0.64722 := by
    dsimp [x]; exact ⟨by linarith [sqrt5_bounds], by linarith [sqrt5_bounds]⟩
  have hM0_bd : (1.6799 : ℝ) < altMaxValue (shiftBase racine13Base 0) ∧
      altMaxValue (shiftBase racine13Base 0) < 1.67996 := by
    rw [shiftBase_zero, altMaxValue_racine13Base]
    exact ⟨by linarith [sqrt13_bounds], by linarith [sqrt13_bounds]⟩
  have hM1_bd : (1.8685 : ℝ) < altMaxValue (shiftBase racine13Base 1) ∧
      altMaxValue (shiftBase racine13Base 1) < 1.86854 := by
    rw [altMaxValue_shift_racine13Base]
    exact ⟨by linarith [sqrt13_bounds], by linarith [sqrt13_bounds]⟩
  have hM2 : altMaxValue (shiftBase racine13Base 2) = altMaxValue (shiftBase racine13Base 0) := by
    rw [shiftBase_self, shiftBase_zero]
  have hM3 : altMaxValue (shiftBase racine13Base 3) = altMaxValue (shiftBase racine13Base 1) := by
    rw [← shiftBase_mod racine13Base 3]
  have hM4 : altMaxValue (shiftBase racine13Base 4) = altMaxValue (shiftBase racine13Base 0) := by
    rw [← shiftBase_mod racine13Base 4]
  have hM5 : altMaxValue (shiftBase racine13Base 5) = altMaxValue (shiftBase racine13Base 1) := by
    rw [← shiftBase_mod racine13Base 5]
  let y : ℕ → ℝ := fun n ↦ ((lazyAltBetaMap racine13Base)^[n] (0, x)).2
  have hp0 := mul_mem_Ioo (by norm_num) (by norm_num) hb0_bd hx_bd
  have hd0 : lazyAltDigit racine13Base x 0 = 0 := by
    rw [lazyAltDigit_eq_ceil hβ x 0]; change Nat.ceil (cyclicBase racine13Base 0 * x -
      altMaxValue (shiftBase racine13Base 1)) = 0
    exact ceil_eq_of_bounds (d := 0) (by push_cast; linarith) (by push_cast; linarith)
  have hy1_bd : (1.4903 : ℝ) < y 1 ∧ y 1 < 1.4905 := by
    have heq : y 1 = cyclicBase racine13Base 0 * x := by
      simpa [y, hd0] using lazyAltBetaMap_iterate_snd_succ racine13Base x 0
    rw [heq]; exact ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
  have hp1 := mul_mem_Ioo (by norm_num) (by norm_num) hb1_bd hy1_bd
  have hd1 : lazyAltDigit racine13Base x 1 = 1 := by
    rw [lazyAltDigit_eq_ceil hβ x 1, hM2]
    change Nat.ceil (cyclicBase racine13Base 1 * y 1 - altMaxValue (shiftBase racine13Base 0)) = 1
    exact ceil_eq_of_bounds (d := 1) (by push_cast; linarith) (by push_cast; linarith)
  have hy2_bd : (1.1374 : ℝ) < y 2 ∧ y 2 < 1.1379 := by
    have heq : y 2 = cyclicBase racine13Base 1 * y 1 - 1 := by
      simpa [y, hd1] using lazyAltBetaMap_iterate_snd_succ racine13Base x 1
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hb2_bd : (2.30275 : ℝ) < cyclicBase racine13Base 2 ∧ cyclicBase racine13Base 2 < 2.3028 := by
    rw [hb2, ← hb0]; exact hb0_bd
  have hp2 := mul_mem_Ioo (by norm_num) (by norm_num) hb2_bd hy2_bd
  have hd2 : lazyAltDigit racine13Base x 2 = 1 := by
    rw [lazyAltDigit_eq_ceil hβ x 2, hM3]
    change Nat.ceil (cyclicBase racine13Base 2 * y 2 - altMaxValue (shiftBase racine13Base 1)) = 1
    exact ceil_eq_of_bounds (d := 1) (by push_cast; linarith) (by push_cast; linarith)
  have hy3_bd : (1.6191 : ℝ) < y 3 ∧ y 3 < 1.6204 := by
    have heq : y 3 = cyclicBase racine13Base 2 * y 2 - 1 := by
      simpa [y, hd2] using lazyAltBetaMap_iterate_snd_succ racine13Base x 2
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hb3_bd : (1.43425 : ℝ) < cyclicBase racine13Base 3 ∧
      cyclicBase racine13Base 3 < 1.43427 := by
    rw [hb3, ← hb1]; exact hb1_bd
  have hp3 := mul_mem_Ioo (by norm_num) (by norm_num) hb3_bd hy3_bd
  have hd3 : lazyAltDigit racine13Base x 3 = 1 := by
    rw [lazyAltDigit_eq_ceil hβ x 3, hM4]
    change Nat.ceil (cyclicBase racine13Base 3 * y 3 - altMaxValue (shiftBase racine13Base 0)) = 1
    exact ceil_eq_of_bounds (d := 1) (by push_cast; linarith) (by push_cast; linarith)
  have hy4_bd : (1.3221 : ℝ) < y 4 ∧ y 4 < 1.3242 := by
    have heq : y 4 = cyclicBase racine13Base 3 * y 3 - 1 := by
      simpa [y, hd3] using lazyAltBetaMap_iterate_snd_succ racine13Base x 3
    rw [heq]; exact ⟨by linarith, by linarith⟩
  have hb4_bd : (2.30275 : ℝ) < cyclicBase racine13Base 4 ∧ cyclicBase racine13Base 4 < 2.3028 := by
    rw [hb4, ← hb0]; exact hb0_bd
  have hp4 := mul_mem_Ioo (by norm_num) (by norm_num) hb4_bd hy4_bd
  have hd4 : lazyAltDigit racine13Base x 4 = 2 := by
    rw [lazyAltDigit_eq_ceil hβ x 4, hM5]
    change Nat.ceil (cyclicBase racine13Base 4 * y 4 - altMaxValue (shiftBase racine13Base 1)) = 2
    exact ceil_eq_of_bounds (d := 2) (by push_cast; linarith) (by push_cast; linarith)
  simp [x, hd0, hd1, hd2, hd3, hd4]

end ConcreteExamples
end Papers.arxiv_2102_08627
