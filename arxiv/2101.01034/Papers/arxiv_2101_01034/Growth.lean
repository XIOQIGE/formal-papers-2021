module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Sidon sets for linear
   forms", arXiv:2101.01034 (v3), https://arxiv.org/abs/2101.01034 (DOI:
   https://doi.org/10.1016/j.jnt.2021.08.005). Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.NumberTheory.Ostrowski
public import Papers.arxiv_2101_01034.Contractions

/-!
# Growth Bounds for $\varphi$-Sidon Sets

Formalization of Section 6 (`main.tex`, lines 993–1236) of
Melvyn B. Nathanson, *Sidon sets for linear forms* (`arXiv:2101.01034`), over the canonical shared
carriers in `PaperLib.Combinatorics.LinearFormSidon.Basic` and
`PaperLib.Combinatorics.LinearFormSidon.Extension` (`Finset.linearFormEval`,
`Set.linearFormImage`, `Set.IsLinearFormSidon`, `Finset.HasPropertyN`,
`Finset.forbiddenLinearFormExtensions`). All paper-specific definitions and theorems live strictly
in `namespace Papers.«arxiv-2101.01034»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2101.01034».countingAbs`, `countingAbs_def`, `countingAbs_apply`,
  `countingAbs_mono`, `countingAbs_eq_zero_of_neg`: ball counting function in `ℕ∞` with respect
  to an `AbsoluteValue F ℝ`.
* `Papers.«arxiv-2101.01034».countingInt`, `countingInt_def`, `finite_abs_int_le`,
  `countingInt_eq_encard`, `countingInt_mono`, `countingInt_eq_countingAbs_rat`,
  `countingInt_univ_eq`, `countingInt_univ_le`: integer ball counting function and `ℤ` ball count.
* `Papers.«arxiv-2101.01034».countingPosNat`, `countingPosNat_def`, `finite_pos_nat_le`,
  `countingPosNat_eq_encard`, `countingPosNat_eq_countingInt`, `countingPosNat_natCast_eq`:
  positive natural counting function, `countingInt` bridge, and `Finset.Icc 1 n` count.
* `Papers.«arxiv-2101.01034».countingAbs_pow_le_countingAbs`, `countingAbs_le_countingAbs_rpow`,
  `ncard_ball_le_rpow_of_finite`: general upper growth bounds (Theorem 6).
* `Papers.«arxiv-2101.01034».exists_coprime_int_linearForm`: rational-to-coprime-integer reduction.
* `Papers.«arxiv-2101.01034».exists_countingInt_le_mul_rpow`, `isBigO_countingInt_linearFormSidon`,
  `isBigO_countingInt_linearFormSidon_rat`: upper bound `A(t) ≪ t^(1/h)` (Theorem 7).
* `Papers.«arxiv-2101.01034».exists_injective_pos_linearFormSidon_growth`,
  `Papers.«arxiv-2101.01034».exists_injective_pnat_linearFormSidon_growth`: inductive `φ`-Sidon
  sequences (`ℕ`-indexed and `ℕ+`-indexed) with polynomial upper bound (Theorem 8).
* `Papers.«arxiv-2101.01034».exists_infinite_pos_linearFormSidon_lower_growth`: lower growth bound
  `t^(1/(2h - 1)) ≪ A(t)` (Theorem 9).
* `Papers.«arxiv-2101.01034».exists_linearFormSidon_growth_witness`: joint witness for `![3, 5, 7]`.

## Formalization notes

* `\label{LinearPerturb:theorem:growth}` (`main.tex:1063–1065`) omits finiteness of
  `{x ∈ X | |x| ≤ Ct}` and `0 < h`; over infinite balls (e.g. `X = ℚ`), `Set.ncard` returns `0`.
  We define `countingAbs` in `ℕ∞` via `Set.encard`, prove `countingAbs_pow_le_countingAbs` for all
  `h : ℕ` and `t : ℝ` and `countingAbs_le_countingAbs_rpow` for all `0 < h` and `t : ℝ`, and
  guard `ncard_ball_le_rpow_of_finite` with `{x ∈ X | v x ≤ (∑ i, v (c i)) * t}.Finite`.
* Theorem 7 (`main.tex:1112–1118`) and `\label{LinearPerturb:theorem:LowerGrowth-2}`
  (`main.tex:1224–1231`) omit `h ≥ 1` (implicit from `main.tex:181`), which we state as `0 < h`.
* `\label{LinearPerturb:theorem:LowerGrowth}` (`main.tex:1137–1140, 1205–1209`) indexes from
  `a_1 = 1` while writing `k ∈ ℕ`; we provide both `0`-based (`ℕ`) and `1`-based (`ℕ+`) forms,
  using the strict bound `(4^h - 2^h) k^{2h-1} + k < 4^h k^{2h-1} + k`.
-/

public section

namespace Papers.arxiv_2101_01034

open PaperLib

/-! ### 1. Ball Counting Functions and Integer / Positive-Natural Bridges -/

section Counting

/-- Extended-natural counting function `X(t) = #{x ∈ X | v x ≤ t}` in `ℕ∞` with respect to an
absolute value `v : AbsoluteValue F ℝ`. Using `ℕ∞` avoids `Set.ncard`'s `0`-junk value when
the ball `{x ∈ X | v x ≤ t}` is infinite. -/
@[expose] noncomputable def countingAbs {F : Type*} [Semiring F] (v : AbsoluteValue F ℝ)
    (X : Set F) (t : ℝ) : ℕ∞ :=
  {x ∈ X | v x ≤ t}.encard

/-- Definitional equality unfolding `countingAbs`. -/
theorem countingAbs_def {F : Type*} [Semiring F] (v : AbsoluteValue F ℝ) (X : Set F)
    (t : ℝ) : countingAbs v X t = {x ∈ X | v x ≤ t}.encard :=
  rfl

/-- Evaluation characterization of `countingAbs`. -/
@[grind =]
theorem countingAbs_apply {F : Type*} [Semiring F] (v : AbsoluteValue F ℝ) (X : Set F)
    (t : ℝ) : countingAbs v X t = {x ∈ X | v x ≤ t}.encard :=
  rfl

/-- Monotonicity of `countingAbs` in both the set `X` and the radius `t`. -/
@[gcongr]
theorem countingAbs_mono {F : Type*} [Semiring F] (v : AbsoluteValue F ℝ) {X Y : Set F}
    (hXY : X ⊆ Y) {s t : ℝ} (hst : s ≤ t) : countingAbs v X s ≤ countingAbs v Y t := by
  rw [countingAbs_apply, countingAbs_apply]
  exact Set.encard_le_encard fun x hx ↦ ⟨hXY hx.1, hx.2.trans hst⟩

/-- For negative radius `t < 0`, `countingAbs v X t = 0`. -/
@[simp]
theorem countingAbs_eq_zero_of_neg {F : Type*} [Semiring F] (v : AbsoluteValue F ℝ) (X : Set F)
    {t : ℝ} (ht : t < 0) : countingAbs v X t = 0 := by
  rw [countingAbs_apply, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  intro x hx
  exact absurd (hx.2.trans_lt ht) (not_lt_of_ge (v.nonneg x))

/-- Integer ball counting function `A(t) = #{a ∈ A | |a| ≤ t}` in `ℕ`. Since `{a : ℤ | |a| ≤ t}`
is always finite (`finite_abs_int_le`), `Set.ncard` takes no junk value here. -/
@[expose] noncomputable def countingInt (A : Set ℤ) (t : ℝ) : ℕ :=
  {a ∈ A | |(a : ℝ)| ≤ t}.ncard

/-- Definitional equality unfolding `countingInt`. -/
theorem countingInt_def (A : Set ℤ) (t : ℝ) :
    countingInt A t = {a ∈ A | |(a : ℝ)| ≤ t}.ncard :=
  rfl

private lemma mem_Icc_floor_of_abs_le {t : ℝ} {a : ℤ} (ha : |(a : ℝ)| ≤ t) :
    a ∈ Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) := by
  have hlt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have ha_le : a ≤ (⌊t⌋₊ : ℤ) := Int.lt_add_one_iff.mp
    (Int.cast_lt.mp (by push_cast; exact (le_abs_self (a : ℝ)).trans_lt (ha.trans_lt hlt)))
  have hneg_le : -a ≤ (⌊t⌋₊ : ℤ) := Int.lt_add_one_iff.mp
    (Int.cast_lt.mp (by push_cast; exact (neg_le_abs (a : ℝ)).trans_lt (ha.trans_lt hlt)))
  exact Finset.mem_Icc.mpr ⟨by omega, ha_le⟩

/-- For every real radius `t`, the integer ball `{a : ℤ | |a| ≤ t}` is finite. -/
theorem finite_abs_int_le (t : ℝ) : {a : ℤ | |(a : ℝ)| ≤ t}.Finite :=
  (Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ)).finite_toSet.subset fun _ ha ↦
    mem_Icc_floor_of_abs_le ha

/-- Coerced `ℕ∞` characterization of `countingInt`. -/
theorem countingInt_eq_encard (A : Set ℤ) (t : ℝ) :
    (countingInt A t : ℕ∞) = {a ∈ A | |(a : ℝ)| ≤ t}.encard := by
  rw [countingInt_def]
  have hfin : {a ∈ A | |(a : ℝ)| ≤ t}.Finite := (finite_abs_int_le t).subset fun _ ha ↦ ha.2
  exact hfin.cast_ncard_eq

/-- Monotonicity of `countingInt` in both `A` and `t`. -/
@[gcongr]
theorem countingInt_mono {A B : Set ℤ} (hAB : A ⊆ B) {s t : ℝ} (hst : s ≤ t) :
    countingInt A s ≤ countingInt B t := by
  rw [countingInt_def, countingInt_def]
  have hfin : {a ∈ B | |(a : ℝ)| ≤ t}.Finite := (finite_abs_int_le t).subset fun _ ha ↦ ha.2
  exact Set.ncard_le_ncard (fun a ha ↦ ⟨hAB ha.1, ha.2.trans hst⟩) hfin

/-- Bridge equating `countingAbs Rat.AbsoluteValue.real (Int.cast '' A) t` with
`countingInt A t` in `ℕ∞`. -/
theorem countingInt_eq_countingAbs_rat (A : Set ℤ) (t : ℝ) :
    countingAbs Rat.AbsoluteValue.real (Int.cast '' A) t = countingInt A t := by
  rw [countingAbs_apply, countingInt_eq_encard]
  have himg : (Int.cast : ℤ → ℚ) '' {a ∈ A | |(a : ℝ)| ≤ t} =
      {x ∈ (Int.cast '' A) | Rat.AbsoluteValue.real x ≤ t} := by
    ext x
    simp only [Set.mem_image, Set.mem_sep_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨haA, hat⟩, rfl⟩
      exact ⟨⟨a, haA, rfl⟩, by simpa [Rat.AbsoluteValue.real_eq_abs] using hat⟩
    · rintro ⟨⟨a, haA, rfl⟩, hxt⟩
      exact ⟨a, ⟨haA, by simpa [Rat.AbsoluteValue.real_eq_abs] using hxt⟩, rfl⟩
  rw [← himg, Int.cast_injective.encard_image]

/-- Exact count of `ℤ` inside `[-t, t]` for `0 ≤ t`: `countingInt Set.univ t = 2 * ⌊t⌋₊ + 1`. -/
theorem countingInt_univ_eq {t : ℝ} (ht : 0 ≤ t) :
    countingInt Set.univ t = 2 * ⌊t⌋₊ + 1 := by
  have hset : {a ∈ (Set.univ : Set ℤ) | |(a : ℝ)| ≤ t} =
      ((Finset.Icc (-(⌊t⌋₊ : ℤ)) (⌊t⌋₊ : ℤ) : Finset ℤ) : Set ℤ) := by
    ext a
    simp only [Set.mem_univ, true_and, Finset.mem_coe]
    refine ⟨mem_Icc_floor_of_abs_le, fun ha ↦ ?_⟩
    rw [Finset.mem_Icc] at ha
    exact (abs_le.mpr ⟨by exact_mod_cast ha.1, by exact_mod_cast ha.2⟩).trans (Nat.floor_le ht)
  rw [countingInt_def, hset, Set.ncard_coe_finset, Int.card_Icc]
  omega

/-- Upper bound `countingInt Set.univ t ≤ 2 * ⌊t⌋₊ + 1` for `0 ≤ t`. -/
theorem countingInt_univ_le {t : ℝ} (ht : 0 ≤ t) :
    countingInt Set.univ t ≤ 2 * ⌊t⌋₊ + 1 :=
  (countingInt_univ_eq ht).le

/-- Positive natural counting function `A(t) = #{a ∈ A | 0 < a ∧ (a : ℝ) ≤ t}`. -/
@[expose] noncomputable def countingPosNat (A : Set ℕ) (t : ℝ) : ℕ :=
  {a ∈ A | 0 < a ∧ (a : ℝ) ≤ t}.ncard

/-- Definitional equality unfolding `countingPosNat`. -/
theorem countingPosNat_def (A : Set ℕ) (t : ℝ) :
    countingPosNat A t = {a ∈ A | 0 < a ∧ (a : ℝ) ≤ t}.ncard :=
  rfl

/-- For every real radius `t`, `{a : ℕ | 0 < a ∧ (a : ℝ) ≤ t}` is finite. -/
theorem finite_pos_nat_le (t : ℝ) : {a : ℕ | 0 < a ∧ (a : ℝ) ≤ t}.Finite := by
  refine (Finset.Icc 1 ⌊t⌋₊).finite_toSet.subset fun a ha ↦ ?_
  have hlt : (a : ℝ) < ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact ha.2.trans_lt (Nat.lt_floor_add_one t)
  exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨ha.1, Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)⟩)

/-- Coerced `ℕ∞` characterization of `countingPosNat`. -/
theorem countingPosNat_eq_encard (A : Set ℕ) (t : ℝ) :
    (countingPosNat A t : ℕ∞) = {a ∈ A | 0 < a ∧ (a : ℝ) ≤ t}.encard := by
  rw [countingPosNat_def]
  have hfin : {a ∈ A | 0 < a ∧ (a : ℝ) ≤ t}.Finite :=
    (finite_pos_nat_le t).subset fun _ ha ↦ ha.2
  exact hfin.cast_ncard_eq

/-- Bridge equating `countingPosNat A t` with `countingInt (Int.ofNat '' A) t` when every
element of `A` is positive. -/
theorem countingPosNat_eq_countingInt {A : Set ℕ} (hA : ∀ a ∈ A, 0 < a) (t : ℝ) :
    countingPosNat A t = countingInt (Int.ofNat '' A) t := by
  rw [countingPosNat_def, countingInt_def]
  have himg : Int.ofNat '' {a ∈ A | 0 < a ∧ (a : ℝ) ≤ t} =
      {z ∈ (Int.ofNat '' A) | |(z : ℝ)| ≤ t} := by
    ext z
    simp only [Set.mem_image, Set.mem_sep_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ⟨haA, _, hat⟩, rfl⟩
      exact ⟨⟨a, haA, rfl⟩,
        by simpa [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)] using hat⟩
    · rintro ⟨⟨a, haA, rfl⟩, hzt⟩
      exact ⟨a, ⟨haA, hA a haA,
        by simpa [Int.ofNat_eq_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) a)] using hzt⟩,
        rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h)]

/-- For a natural number `n`, `countingPosNat A n` counts the elements of `A` in `{1, ..., n}`. -/
theorem countingPosNat_natCast_eq (A : Set ℕ) (n : ℕ) :
    countingPosNat A n = {a ∈ A | a ∈ Finset.Icc 1 n}.ncard := by
  rw [countingPosNat_def]
  congr 1
  ext a
  simp only [Set.mem_sep_iff, Finset.mem_Icc, Nat.succ_le_iff, Nat.cast_le]

end Counting

/-! ### 2. General Growth Upper Bound (Theorem 6) -/

section Theorem6

open scoped ENNReal

/-- **General growth upper bound (power form in `ℕ∞`)**: if `A ⊆ X ⊆ F` is a `φ`-Sidon set
and `φ(X) ⊆ X`, then `(countingAbs v A t) ^ h ≤ countingAbs v X ((∑ i, v (c i)) * t)` for all
`h : ℕ` and `t : ℝ`. -/
theorem countingAbs_pow_le_countingAbs {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {h : ℕ}
    {c : Fin h → F} {X A : Set F} (hXc : Set.linearFormImage c X ⊆ X) (hAX : A ⊆ X)
    (hA : Set.IsLinearFormSidon c A) (t : ℝ) :
    (countingAbs v A t) ^ h ≤ countingAbs v X ((∑ i : Fin h, v (c i)) * t) := by
  let A' : Set F := {a ∈ A | v a ≤ t}
  let X' : Set F := {x ∈ X | v x ≤ (∑ i : Fin h, v (c i)) * t}
  have hpow : (countingAbs v A t) ^ h = ENat.card (Fin h → A') := by
    rw [countingAbs_apply, ← ENat.card_coe_set_eq A', ← ENat.epow_natCast, ← Fintype.card_fin h,
      ← ENat.card_eq_coe_fintype_card, ← ENat.card_fun, Fintype.card_fin]
  rw [hpow, countingAbs_apply, ← ENat.card_coe_set_eq X']
  let f : (Fin h → A') → X' := fun u ↦ ⟨Finset.linearFormEval c (fun i ↦ (u i : F)), by
    refine ⟨hXc (Set.mem_linearFormImage_iff.mpr ⟨_, fun i ↦ hAX (u i).2.1, rfl⟩), ?_⟩
    rw [Finset.linearFormEval_def]
    simp only [smul_eq_mul]
    calc
      v (∑ i : Fin h, c i * (u i : F)) ≤ ∑ i : Fin h, v (c i * (u i : F)) := v.sum_le _ _
      _ = ∑ i : Fin h, v (c i) * v (u i : F) := Finset.sum_congr rfl fun i _ ↦ v.map_mul _ _
      _ ≤ ∑ i : Fin h, v (c i) * t :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (u i).2.2 (v.nonneg _)
      _ = (∑ i : Fin h, v (c i)) * t := (Finset.sum_mul _ _ _).symm⟩
  refine ENat.card_le_card_of_injective (f := f) fun u₁ u₂ hu ↦ ?_
  have heq : Finset.linearFormEval c (fun i ↦ (u₁ i : F)) =
      Finset.linearFormEval c (fun i ↦ (u₂ i : F)) := Subtype.ext_iff.mp hu
  exact funext fun i ↦ Subtype.ext (congrFun ((Set.isLinearFormSidon_iff.mp hA)
    (fun j ↦ (u₁ j).2.1) (fun j ↦ (u₂ j).2.1) heq) i)

/-- **General growth upper bound (`ℝ≥0∞` root form)**: for `0 < h` and all `t : ℝ`,
`countingAbs v A t ≤ (countingAbs v X ((∑ i, v (c i)) * t)) ^ (1 / h)` in `ℝ≥0∞`. -/
theorem countingAbs_le_countingAbs_rpow {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {h : ℕ}
    (hh : 0 < h) {c : Fin h → F} {X A : Set F} (hXc : Set.linearFormImage c X ⊆ X)
    (hAX : A ⊆ X) (hA : Set.IsLinearFormSidon c A) (t : ℝ) :
    ((countingAbs v A t : ℕ∞) : ℝ≥0∞) ≤
      ((countingAbs v X ((∑ i : Fin h, v (c i)) * t) : ℕ∞) : ℝ≥0∞) ^ ((1 : ℝ) / (h : ℝ)) := by
  have hpow' : ((countingAbs v A t : ℕ∞) : ℝ≥0∞) ^ (h : ℝ) ≤
      ((countingAbs v X ((∑ i : Fin h, v (c i)) * t) : ℕ∞) : ℝ≥0∞) := by
    rw [ENNReal.rpow_natCast, ← ENat.toENNReal_pow]
    exact ENat.toENNReal_mono (countingAbs_pow_le_countingAbs v hXc hAX hA t)
  rw [one_div]
  exact (ENNReal.le_rpow_inv_iff (Nat.cast_pos.mpr hh)).mpr hpow'

/-- **General growth upper bound (guarded real `Set.ncard` form)**: when `0 < h` and the target
ball `{x ∈ X | v x ≤ (∑ i, v (c i)) * t}` is finite,
`{a ∈ A | v a ≤ t}.ncard ≤ ({x ∈ X | v x ≤ (∑ i, v (c i)) * t}.ncard) ^ (1 / h)` in `ℝ`. -/
theorem ncard_ball_le_rpow_of_finite {F : Type*} [Field F] (v : AbsoluteValue F ℝ) {h : ℕ}
    (hh : 0 < h) {c : Fin h → F} {X A : Set F} (hXc : Set.linearFormImage c X ⊆ X)
    (hAX : A ⊆ X) (hA : Set.IsLinearFormSidon c A) (t : ℝ)
    (hfin : {x ∈ X | v x ≤ (∑ i : Fin h, v (c i)) * t}.Finite) :
    (({a ∈ A | v a ≤ t}.ncard : ℕ) : ℝ) ≤
      (({x ∈ X | v x ≤ (∑ i : Fin h, v (c i)) * t}.ncard : ℕ) : ℝ) ^
        ((1 : ℝ) / (h : ℝ)) := by
  have hpow := countingAbs_pow_le_countingAbs v hXc hAX hA t
  rw [countingAbs_apply, countingAbs_apply] at hpow
  have hAfin : {a ∈ A | v a ≤ t}.Finite := by
    by_contra hinf
    rw [Set.not_finite] at hinf
    rw [hinf.encard_eq, ← ENat.epow_natCast, ENat.top_epow (Nat.cast_ne_zero.mpr hh.ne')] at hpow
    exact not_lt_of_ge hpow hfin.encard_lt_top
  rw [← hAfin.cast_ncard_eq, ← hfin.cast_ncard_eq] at hpow
  have hpow_nat : {a ∈ A | v a ≤ t}.ncard ^ h ≤
      {x ∈ X | v x ≤ (∑ i : Fin h, v (c i)) * t}.ncard := by exact_mod_cast hpow
  have hpow_real : (({a ∈ A | v a ≤ t}.ncard : ℕ) : ℝ) ^ (h : ℝ) ≤
      (({x ∈ X | v x ≤ (∑ i : Fin h, v (c i)) * t}.ncard : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast hpow_nat
  rw [one_div]
  exact (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr hh)).mpr hpow_real

end Theorem6

/-! ### 3. Rational-to-Coprime-Integer Reduction and Theorem 7 -/

section ReductionAndTheorem7

/-- **Rational-to-coprime-integer reduction**: any linear form `c : Fin h → ℚ` with nonzero
coefficients is a nonzero rational multiple of a linear form `c' : Fin h → ℤ` with nonzero,
globally coprime integer coefficients, preserving property $N$ and `φ`-Sidon sets over every
`ℚ`-vector space. -/
theorem exists_coprime_int_linearForm {h : ℕ} (c : Fin h → ℚ) (hc : ∀ i, c i ≠ 0) :
    ∃ (r : ℚ) (c' : Fin h → ℤ), r ≠ 0 ∧ (∀ i, c' i ≠ 0) ∧
      (h ≠ 0 → Finset.univ.gcd (fun i ↦ (c' i).natAbs) = 1) ∧
      (∀ i, c i = r * (c' i : ℚ)) ∧ (Finset.HasPropertyN c ↔ Finset.HasPropertyN c') ∧
      ∀ (V : Type*) [AddCommGroup V] [Module ℚ V] (A : Set V),
        Set.IsLinearFormSidon c A ↔ Set.IsLinearFormSidon (fun i ↦ (c' i : ℚ)) A := by
  let m : ℕ := Finset.univ.prod fun i ↦ (c i).den
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ (c i).pos
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  let b : Fin h → ℤ := fun i ↦ (c i).num * ((m / (c i).den : ℕ) : ℤ)
  have hb_eq : ∀ i : Fin h, (b i : ℚ) = (m : ℚ) * c i := by
    intro i
    have hdvd : (c i).den ∣ m := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hden_ne : ((c i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (c i).den_nz
    apply mul_right_cancel₀ hden_ne
    calc
      (b i : ℚ) * ((c i).den : ℚ)
          = ((c i).num : ℚ) * (((m / (c i).den : ℕ) : ℚ) * ((c i).den : ℚ)) := by
            simp only [b, Int.cast_mul, Int.cast_natCast, mul_assoc]
      _ = ((c i).num : ℚ) * (m : ℚ) := by rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      _ = (m : ℚ) * c i * ((c i).den : ℚ) := by rw [← Rat.mul_den_eq_num]; ring
  have hb_ne : ∀ i : Fin h, b i ≠ 0 := fun i hbi ↦
    (mul_eq_zero.mp (by rw [← hb_eq i, hbi, Int.cast_zero] : (m : ℚ) * c i = 0)).elim
      hm_ne (hc i)
  let d : ℕ := Finset.univ.gcd fun i ↦ (b i).natAbs
  let d' : ℕ := if h = 0 then 1 else d
  have hd'_pos : 0 < d' := by
    rcases eq_or_ne h 0 with rfl | hh
    · simp [d']
    · simp only [d', hh, ↓reduceIte]
      exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr
        ⟨⟨0, Nat.pos_of_ne_zero hh⟩, Finset.mem_univ _, Int.natAbs_ne_zero.mpr (hb_ne _)⟩)
  let r : ℚ := (d' : ℚ) / (m : ℚ)
  let c' : Fin h → ℤ := fun i ↦ b i / (d' : ℤ)
  have hr_ne : r ≠ 0 := div_ne_zero (Nat.cast_ne_zero.mpr hd'_pos.ne') hm_ne
  have hdvd_b : ∀ i : Fin h, (d' : ℤ) ∣ b i := fun i ↦ by
    have hnz : h ≠ 0 := ne_of_gt (Fin.pos i)
    simp only [d', hnz, ↓reduceIte]
    exact Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  have hc'_mul : ∀ i : Fin h, (d' : ℤ) * c' i = b i := fun i ↦ Int.mul_ediv_cancel' (hdvd_b i)
  have hc'_ne : ∀ i : Fin h, c' i ≠ 0 := fun i hci ↦
    hb_ne i (by rw [← hc'_mul i, hci, mul_zero])
  have hgcd : h ≠ 0 → Finset.univ.gcd (fun i ↦ (c' i).natAbs) = 1 := by
    intro hh
    have hd'_eq : d' = d := by simp [d', hh]
    have hnat : ∀ i : Fin h, (c' i).natAbs = (b i).natAbs / d := fun i ↦ by
      have hmul : (b i).natAbs = d * (c' i).natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_natCast, hd'_eq, eq_comm] using
          congrArg Int.natAbs (hc'_mul i)
      rw [hmul, Nat.mul_div_right _ (by simpa [hd'_eq] using hd'_pos)]
    simp_rw [hnat]
    let i₀ : Fin h := ⟨0, Nat.pos_of_ne_zero hh⟩
    exact Finset.gcd_div_eq_one (Finset.mem_univ i₀) (Int.natAbs_ne_zero.mpr (hb_ne i₀))
  have hc_eq : ∀ i : Fin h, c i = r * (c' i : ℚ) := by
    intro i
    have hmul : (d' : ℚ) * (c' i : ℚ) = (m : ℚ) * c i := by
      rw [← Int.cast_natCast, ← Int.cast_mul, hc'_mul i, hb_eq i]
    calc
      c i = ((m : ℚ) * c i) / (m : ℚ) := (mul_div_cancel_left₀ _ hm_ne).symm
      _ = ((d' : ℚ) * (c' i : ℚ)) / (m : ℚ) := by rw [hmul]
      _ = r * (c' i : ℚ) := by simp only [r, div_mul_eq_mul_div]
  have hc_fun : c = (fun i ↦ r * (c' i : ℚ)) := funext hc_eq
  have hpropN : Finset.HasPropertyN c ↔ Finset.HasPropertyN c' := by
    rw [hc_fun, hasPropertyN_smul_iff hr_ne]
    simp only [Finset.hasPropertyN_iff, ← Int.cast_sum, ne_eq, Int.cast_inj]
  refine ⟨r, c', hr_ne, hc'_ne, hgcd, hc_eq, hpropN, fun V _ _ A ↦ ?_⟩
  rw [hc_fun]
  exact isLinearFormSidon_smul_iff hr_ne

/-- **Integer `φ`-Sidon upper growth bound (explicit constant)**: for `0 < h` and any
`φ`-Sidon set `A ⊆ ℤ` with integer linear form `c : Fin h → ℤ`, there exist `C > 0` and `t₀`
such that `countingInt A t ≤ C * t ^ (1 / h)` for all `t ≥ t₀`. -/
theorem exists_countingInt_le_mul_rpow {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ} {A : Set ℤ}
    (hA : Set.IsLinearFormSidon c A) :
    ∃ C > (0 : ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀,
      (countingInt A t : ℝ) ≤ C * t ^ ((1 : ℝ) / (h : ℝ)) := by
  let cQ : Fin h → ℚ := fun i ↦ (c i : ℚ)
  let AQ : Set ℚ := Int.cast '' A
  let ZQ : Set ℚ := Int.cast '' (Set.univ : Set ℤ)
  have hXc : Set.linearFormImage cQ ZQ ⊆ ZQ := by
    intro w hw
    obtain ⟨u, hu, rfl⟩ := Set.mem_linearFormImage_iff.mp hw
    choose n hn using fun i ↦ hu i
    refine ⟨∑ i : Fin h, c i * n i, Set.mem_univ _, ?_⟩
    rw [Finset.linearFormEval_def]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, ← (hn i).2]
  have hAX : AQ ⊆ ZQ := Set.image_mono (Set.subset_univ A)
  have hAQ : Set.IsLinearFormSidon cQ AQ := isLinearFormSidon_int_iff_rat.mpr hA
  let C₀ : ℝ := ∑ i : Fin h, Rat.AbsoluteValue.real (cQ i)
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun i _ ↦ Rat.AbsoluteValue.real.nonneg _
  let M : ℝ := 2 * C₀ + 1
  have hM_pos : 0 < M := by linarith
  let p : ℝ := (1 : ℝ) / (h : ℝ)
  refine ⟨M ^ p, Real.rpow_pos_of_pos hM_pos p, 1, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hpow_enat := countingAbs_pow_le_countingAbs Rat.AbsoluteValue.real hXc hAX hAQ t
  rw [countingInt_eq_countingAbs_rat, countingInt_eq_countingAbs_rat] at hpow_enat
  have hpow_nat : countingInt A t ^ h ≤ countingInt Set.univ (C₀ * t) := by
    exact_mod_cast hpow_enat
  have huniv : countingInt Set.univ (C₀ * t) ≤ 2 * ⌊C₀ * t⌋₊ + 1 :=
    countingInt_univ_le (mul_nonneg hC₀_nonneg ht0)
  have hle_real : ((countingInt A t : ℝ) ^ (h : ℝ)) ≤ M * t := by
    rw [Real.rpow_natCast]
    have h1 : (countingInt A t : ℝ) ^ h ≤ 2 * (⌊C₀ * t⌋₊ : ℝ) + 1 := by
      exact_mod_cast hpow_nat.trans huniv
    have h2 : (⌊C₀ * t⌋₊ : ℝ) ≤ C₀ * t := Nat.floor_le (mul_nonneg hC₀_nonneg ht0)
    have hM_eq : M * t = 2 * (C₀ * t) + t := by simp only [M]; ring
    linarith
  have hroot : (countingInt A t : ℝ) ≤ (M * t) ^ p := by
    rw [show p = (h : ℝ)⁻¹ from one_div (h : ℝ)]
    exact (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (mul_nonneg hM_pos.le ht0)
      (Nat.cast_pos.mpr hh)).mpr hle_real
  simpa [p, Real.mul_rpow hM_pos.le ht0] using hroot

/-- **Integer `φ`-Sidon upper growth bound (`IsBigO` form)**: for `0 < h` and any `φ`-Sidon set
`A ⊆ ℤ` with integer linear form `c : Fin h → ℤ`, `countingInt A t = O(t ^ (1 / h))` along
`Filter.atTop`. -/
theorem isBigO_countingInt_linearFormSidon {h : ℕ} (hh : 0 < h) {c : Fin h → ℤ} {A : Set ℤ}
    (hA : Set.IsLinearFormSidon c A) :
    (fun t : ℝ ↦ (countingInt A t : ℝ)) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / (h : ℝ))) := by
  obtain ⟨C, -, t₀, ht₀⟩ := exists_countingInt_le_mul_rpow hh hA
  refine Asymptotics.IsBigO.of_bound C (Filter.eventually_atTop.mpr ⟨max t₀ 0, fun t ht ↦ ?_⟩)
  have ht_t₀ : t₀ ≤ t := (le_max_left t₀ 0).trans ht
  have ht_nonneg : 0 ≤ t := (le_max_right t₀ 0).trans ht
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg ht_nonneg _)]
  exact ht₀ t ht_t₀

/-- **Rational-form integer `φ`-Sidon upper growth bound (`IsBigO` form)**: for `0 < h` and any
set `A ⊆ ℤ` whose rational image `(Int.cast : ℤ → ℚ) '' A` is `c`-Sidon for `c : Fin h → ℚ`,
`countingInt A t = O(t ^ (1 / h))` along `Filter.atTop`. -/
theorem isBigO_countingInt_linearFormSidon_rat {h : ℕ} (hh : 0 < h) {c : Fin h → ℚ} {A : Set ℤ}
    (hA : Set.IsLinearFormSidon c ((Int.cast : ℤ → ℚ) '' A)) :
    (fun t : ℝ ↦ (countingInt A t : ℝ)) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / (h : ℝ))) := by
  by_cases hAsub : A.Subsingleton
  · refine Asymptotics.IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    have hsub : {a ∈ A | |(a : ℝ)| ≤ t}.Subsingleton := hAsub.anti fun _ ha ↦ ha.1
    have hfin : {a ∈ A | |(a : ℝ)| ≤ t}.Finite :=
      (finite_abs_int_le t).subset fun (_ : ℤ) ha ↦ ha.2
    have hcard : (countingInt A t : ℝ) ≤ 1 := by
      rw [countingInt_def]
      exact_mod_cast (Set.ncard_le_one hfin).mpr hsub
    have hrpow : (1 : ℝ) ≤ t ^ ((1 : ℝ) / (h : ℝ)) := Real.one_le_rpow ht (by positivity)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg ht0 _), one_mul]
    exact hcard.trans hrpow
  · have hAn : A.Nontrivial := Set.not_subsingleton_iff.mp hAsub
    have hAnQ : ((Int.cast : ℤ → ℚ) '' A).Nontrivial := hAn.image Int.cast_injective
    have hcN : Finset.HasPropertyN c := hasPropertyN_of_isLinearFormSidon hA hAnQ
    obtain ⟨_, c', -, -, -, -, -, hsid⟩ :=
      exists_coprime_int_linearForm c hcN.coeff_ne_zero
    have hA' : Set.IsLinearFormSidon c' A :=
      isLinearFormSidon_int_iff_rat.mp ((hsid ℚ ((Int.cast : ℤ → ℚ) '' A)).mp hA)
    exact isBigO_countingInt_linearFormSidon hh hA'

end ReductionAndTheorem7

/-! ### 4. Inductive Polynomial Growth Sequence and Lower Bound (Theorems 8 and 9) -/

section Theorem8And9

private lemma exists_next_pos_sidon {h : ℕ} {c : Fin h → ℤ} (hc : Finset.HasPropertyN c)
    {A : Finset ℕ} (hAne : A.Nonempty)
    (hAsid : Set.IsLinearFormSidon c ((A.image Int.ofNat : Finset ℤ) : Set ℤ)) :
    ∃ b ∈ Finset.Icc 1 (4 ^ h * A.card ^ (2 * h - 1) + A.card),
      b ∉ A ∧
      Set.IsLinearFormSidon c (insert (b : ℤ) ((A.image Int.ofNat : Finset ℤ) : Set ℤ)) := by
  let N : ℕ := 4 ^ h * A.card ^ (2 * h - 1) + A.card
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have hN : N = A.card + 1 := by simp [N, add_comm]
    have hlt : A.card < (Finset.Icc 1 N).card := by
      rw [Nat.card_Icc, hN]
      omega
    obtain ⟨b, hbIcc, hbA⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨b, hbIcc, hbA, Set.isLinearFormSidon_of_isEmpty c _⟩
  · let AZ : Finset ℤ := A.image Int.ofNat
    have hAZne : AZ.Nonempty := hAne.image Int.ofNat
    have hAZcard : AZ.card = A.card :=
      Finset.card_image_of_injective A fun _ _ h ↦ Int.ofNat.inj h
    let S : Finset ℤ := (Finset.Icc 1 N).image Int.ofNat
    have hScard : S.card = N := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Int.ofNat.inj h), Nat.card_Icc,
        Nat.add_sub_cancel]
    have hforb : (Finset.forbiddenLinearFormExtensions c AZ).card < S.card := by
      rw [hScard]
      simpa [N, hAZcard] using Finset.card_forbiddenLinearFormExtensions_lt hh c hAZne
    obtain ⟨z, hzS, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hforb
    obtain ⟨b, hbIcc, rfl⟩ := Finset.mem_image.mp hzS
    obtain ⟨hbAZ, hbSid⟩ :=
      Finset.notMem_and_isLinearFormSidon_insert_of_notMem_forbidden hc hAsid hz_not
    have hbA : b ∉ A := fun hb ↦ hbAZ (Finset.mem_image_of_mem Int.ofNat hb)
    exact ⟨b, hbIcc, hbA, hbSid⟩

private noncomputable def growthPrefixStep {h : ℕ} {c : Fin h → ℤ} (hc : Finset.HasPropertyN c)
    (k : ℕ)
    (prev : { f : Fin (k + 1) → ℕ //
      f 0 = 1 ∧ (∀ j, 0 < f j) ∧ Function.Injective f ∧
      Set.IsLinearFormSidon c (((Finset.univ.image f).image Int.ofNat : Finset ℤ) : Set ℤ) }) :
    { f : Fin (k + 2) → ℕ //
      f 0 = 1 ∧ (∀ j, 0 < f j) ∧ Function.Injective f ∧
      Set.IsLinearFormSidon c (((Finset.univ.image f).image Int.ofNat : Finset ℤ) : Set ℤ) } := by
  let fPrev := prev.1
  let A : Finset ℕ := Finset.univ.image fPrev
  have hAne : A.Nonempty := ⟨fPrev 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hcard : A.card = k + 1 := by
    rw [Finset.card_image_of_injective _ prev.2.2.2.1, Finset.card_fin]
  have hnext := exists_next_pos_sidon hc hAne prev.2.2.2.2
  let b : ℕ := hnext.choose
  have hb_icc : b ∈ Finset.Icc 1 (4 ^ h * (k + 1) ^ (2 * h - 1) + (k + 1)) :=
    hcard ▸ hnext.choose_spec.1
  have hb_not_mem : b ∉ A := hnext.choose_spec.2.1
  have hb_sid := hnext.choose_spec.2.2
  let f : Fin (k + 2) → ℕ := Fin.snoc fPrev b
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · change Fin.snoc (α := fun _ ↦ ℕ) fPrev b (Fin.castSucc (0 : Fin (k + 1))) = 1
    rw [Fin.snoc_castSucc]
    exact prev.2.1
  · intro j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simpa [f] using Nat.succ_le_iff.mp (Finset.mem_Icc.mp hb_icc).1
    · simpa [f] using prev.2.2.1 i
  · intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · next j' =>
      exact False.elim (hb_not_mem ((by simpa [f] using hij : b = fPrev j') ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ j')))
    · next i' =>
      exact False.elim (hb_not_mem ((by simpa [f] using hij.symm : b = fPrev i') ▸
        Finset.mem_image_of_mem _ (Finset.mem_univ i')))
    · next i' j' => exact congrArg Fin.castSucc (prev.2.2.2.1 (by simpa [f] using hij))
  · have himg : Finset.univ.image f = insert b A := by
      ext x
      simp only [f, A, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last]
      tauto
    rw [himg, Finset.image_insert, Finset.coe_insert]
    exact hb_sid

private noncomputable def growthPrefix {h : ℕ} {c : Fin h → ℤ} (hc : Finset.HasPropertyN c) :
    (k : ℕ) → { f : Fin (k + 1) → ℕ //
      f 0 = 1 ∧ (∀ j, 0 < f j) ∧ Function.Injective f ∧
      Set.IsLinearFormSidon c (((Finset.univ.image f).image Int.ofNat : Finset ℤ) : Set ℤ) }
  | 0 =>
    ⟨fun _ ↦ 1, rfl, fun _ ↦ Nat.one_pos, fun i j _ ↦ Fin.ext (by omega), by
      have himg : ((Finset.univ.image (fun _ : Fin 1 ↦ 1)).image Int.ofNat : Finset ℤ) = {1} := by
        ext x; simp
      rw [himg, Finset.coe_singleton]
      exact Set.isLinearFormSidon_singleton c 1⟩
  | k + 1 => growthPrefixStep hc k (growthPrefix hc k)

private lemma growthPrefix_last_succ {h : ℕ} {c : Fin h → ℤ} (hc : Finset.HasPropertyN c) (k : ℕ) :
    (growthPrefix hc (k + 1)).1 (Fin.last (k + 1)) ≤ 4 ^ h * (k + 1) ^ (2 * h - 1) + (k + 1) := by
  dsimp only [growthPrefix, growthPrefixStep]
  rw [Fin.snoc_last]
  have hcard : (Finset.univ.image (growthPrefix hc k).1).card = k + 1 := by
    rw [Finset.card_image_of_injective _ (growthPrefix hc k).2.2.2.1, Finset.card_fin]
  have hmem := (exists_next_pos_sidon hc
    ⟨(growthPrefix hc k).1 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    (growthPrefix hc k).2.2.2.2).choose_spec.1
  exact (Finset.mem_Icc.mp hmem).2.trans_eq (by rw [hcard])

private lemma growthPrefix_agree {h : ℕ} {c : Fin h → ℤ} (hc : Finset.HasPropertyN c) :
    ∀ {k n : ℕ} (hkn : k ≤ n),
      (growthPrefix hc n).1 ⟨k, Nat.lt_succ_of_le hkn⟩ =
        (growthPrefix hc k).1 (Fin.last k) := by
  intro k n
  induction n with
  | zero => intro hkn; obtain rfl : k = 0 := Nat.le_zero.mp hkn; rfl
  | succ n ih =>
    intro hkn
    rcases Nat.eq_or_lt_of_le hkn with rfl | hlt
    · rfl
    · have hkn' : k ≤ n := Nat.lt_succ_iff.mp hlt
      have hcast : (⟨k, Nat.lt_succ_of_le hkn⟩ : Fin (n + 2)) =
          Fin.castSucc ⟨k, Nat.lt_succ_of_le hkn'⟩ := rfl
      rw [hcast]
      dsimp only [growthPrefix, growthPrefixStep]
      rw [Fin.snoc_castSucc]
      exact ih hkn'

/-- **Polynomial upper bound for an infinite integer `φ`-Sidon sequence (`ℕ`-indexed)**: for every
linear form `c : Fin h → ℤ` satisfying property $N$, there exists an injective sequence `a : ℕ → ℕ`
of positive integers with `a 0 = 1` whose range is a `c`-Sidon set and such that
`a (k + 1) ≤ 4 ^ h * (k + 1) ^ (2 * h - 1) + (k + 1)` for all `k : ℕ`. -/
theorem exists_injective_pos_linearFormSidon_growth {h : ℕ} {c : Fin h → ℤ}
    (hc : Finset.HasPropertyN c) :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ (∀ k, 0 < a k) ∧ Function.Injective a ∧
      Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℤ)) ∧
      ∀ k, a (k + 1) ≤ 4 ^ h * (k + 1) ^ (2 * h - 1) + (k + 1) := by
  let a : ℕ → ℕ := fun k ↦ (growthPrefix hc k).1 (Fin.last k)
  refine ⟨a, (growthPrefix hc 0).2.1, fun k ↦ (growthPrefix hc k).2.2.1 (Fin.last k), ?_, ?_,
    fun k ↦ growthPrefix_last_succ hc k⟩
  · intro i j hij
    let m : ℕ := max i j
    have hi : a i = (growthPrefix hc m).1 ⟨i, Nat.lt_succ_of_le (le_max_left i j)⟩ :=
      (growthPrefix_agree hc (le_max_left i j)).symm
    have hj : a j = (growthPrefix hc m).1 ⟨j, Nat.lt_succ_of_le (le_max_right i j)⟩ :=
      (growthPrefix_agree hc (le_max_right i j)).symm
    exact Fin.val_eq_of_eq ((growthPrefix hc m).2.2.2.1 (hi.symm.trans (hij.trans hj)))
  · rw [Set.isLinearFormSidon_iff]
    intro u v hu hv huv
    choose ku hku using hu
    choose kv hkv using hv
    let M : ℕ := (Finset.univ.sup ku) ⊔ (Finset.univ.sup kv)
    let S_M : Set ℤ :=
      (((Finset.univ.image (growthPrefix hc M).1).image Int.ofNat : Finset ℤ) : Set ℤ)
    have hSM_sid : Set.IsLinearFormSidon c S_M := (growthPrefix hc M).2.2.2.2
    have hmem : ∀ (g : Fin h → ℕ), (∀ i, g i ≤ M) → ∀ i, (a (g i) : ℤ) ∈ S_M :=
      fun g hg i ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a (g i), Finset.mem_image.mpr
        ⟨⟨g i, Nat.lt_succ_of_le (hg i)⟩, Finset.mem_univ _, growthPrefix_agree hc (hg i)⟩, rfl⟩)
    exact (Set.isLinearFormSidon_iff.mp hSM_sid)
      (fun i ↦ hku i ▸ hmem ku (fun j ↦ (Finset.le_sup (Finset.mem_univ j)).trans le_sup_left) i)
      (fun i ↦
        hkv i ▸ hmem kv (fun j ↦ (Finset.le_sup (Finset.mem_univ j)).trans le_sup_right) i)
      huv

/-- **Polynomial upper bound for an infinite integer `φ`-Sidon sequence (`ℕ+`-indexed)**: for every
linear form `c : Fin h → ℤ` satisfying property $N$, there exists an injective sequence
`a : ℕ+ → ℕ+` with `a 1 = 1` whose range is a `c`-Sidon set and such that
`(a (k + 1) : ℕ) ≤ 4 ^ h * (k : ℕ) ^ (2 * h - 1) + (k : ℕ)` for all `k : ℕ+`. -/
theorem exists_injective_pnat_linearFormSidon_growth {h : ℕ} {c : Fin h → ℤ}
    (hc : Finset.HasPropertyN c) :
    ∃ a : ℕ+ → ℕ+, a 1 = 1 ∧ Function.Injective a ∧
      Set.IsLinearFormSidon c (Set.range fun k ↦ (a k : ℤ)) ∧
      ∀ k : ℕ+, (a (k + 1) : ℕ) ≤ 4 ^ h * (k : ℕ) ^ (2 * h - 1) + (k : ℕ) := by
  obtain ⟨a₀, ha₀0, ha₀pos, ha₀inj, ha₀sid, ha₀growth⟩ :=
    exists_injective_pos_linearFormSidon_growth hc
  let a : ℕ+ → ℕ+ := fun k ↦ ⟨a₀ ((k : ℕ) - 1), ha₀pos _⟩
  refine ⟨a, PNat.eq ha₀0, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    have hsub : (k₁ : ℕ) - 1 = (k₂ : ℕ) - 1 := ha₀inj (Subtype.ext_iff.mp hk)
    have hk₁ : 1 ≤ (k₁ : ℕ) := k₁.pos
    have hk₂ : 1 ≤ (k₂ : ℕ) := k₂.pos
    exact PNat.eq (by omega)
  · have hrange : (Set.range fun k : ℕ+ ↦ (a k : ℤ)) = Set.range fun n : ℕ ↦ (a₀ n : ℤ) := by
      ext z
      simp only [Set.mem_range]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨(k : ℕ) - 1, hk⟩, fun ⟨n, hn⟩ ↦ ⟨n.succPNat, by simpa [a] using hn⟩⟩
    rwa [hrange]
  · intro k
    have hk : 1 ≤ (k : ℕ) := k.pos
    have hpred : ((k + 1 : ℕ+) : ℕ) - 1 = ((k : ℕ) - 1) + 1 := by
      rw [PNat.add_coe, PNat.one_coe]; omega
    have hsucc : ((k : ℕ) - 1) + 1 = (k : ℕ) := by omega
    calc
      (a (k + 1) : ℕ) = a₀ (((k : ℕ) - 1) + 1) := by rw [← hpred]; rfl
      _ ≤ 4 ^ h * (((k : ℕ) - 1) + 1) ^ (2 * h - 1) + (((k : ℕ) - 1) + 1) :=
        ha₀growth ((k : ℕ) - 1)
      _ = 4 ^ h * (k : ℕ) ^ (2 * h - 1) + (k : ℕ) := by rw [hsucc]

/-- **Lower growth bound for infinite positive integer `φ`-Sidon sets**: for `0 < h` and any
linear form `c : Fin h → ℤ` satisfying property $N$, there exists an infinite `c`-Sidon set
`A ⊆ ℕ` of positive integers whose counting function satisfies
`t ^ (1 / (2 * h - 1)) ≪ countingPosNat A t` (both in `Asymptotics.IsBigO` form and with an
explicit constant `C > 0`). -/
theorem exists_infinite_pos_linearFormSidon_lower_growth {h : ℕ} (hh : 0 < h)
    {c : Fin h → ℤ} (hc : Finset.HasPropertyN c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
      Set.IsLinearFormSidon c ((Int.ofNat '' A) : Set ℤ) ∧
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / (2 * (h : ℝ) - 1))) =O[Filter.atTop]
        (fun t : ℝ ↦ (countingPosNat A t : ℝ)) ∧
      ∃ C > (0 : ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀,
        C * t ^ ((1 : ℝ) / (2 * (h : ℝ) - 1)) ≤ (countingPosNat A t : ℝ) := by
  obtain ⟨a, ha0, hapos, hainj, hasid, hagrowth⟩ :=
    exists_injective_pos_linearFormSidon_growth hc
  let A : Set ℕ := Set.range a
  have hAinf : A.Infinite := Set.infinite_range_of_injective hainj
  have hApos : ∀ x ∈ A, 0 < x := by rintro x ⟨k, rfl⟩; exact hapos k
  have hAsid : Set.IsLinearFormSidon c ((Int.ofNat '' A) : Set ℤ) := by
    have himg : (Int.ofNat '' A : Set ℤ) = Set.range fun k ↦ (a k : ℤ) := by
      ext z; simp [A]
    rwa [himg]
  let d : ℕ := 2 * h - 1
  have hd_pos : 0 < d := by omega
  have hd_real : (d : ℝ) = 2 * (h : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * h := by omega
    simp only [d, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hp_eq : (1 : ℝ) / (2 * (h : ℝ) - 1) = (d : ℝ)⁻¹ := by rw [← hd_real, one_div]
  have ha_bound : ∀ {m j : ℕ}, j < m → a j ≤ (4 ^ h + 1) * m ^ d := by
    intro m j hjm
    rcases j with _ | k
    · rw [ha0]
      exact Nat.le_trans (Nat.le_add_left 1 (4 ^ h))
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow d m hjm))
    · have hkm : k + 1 ≤ m := hjm.le
      calc
        a (k + 1) ≤ 4 ^ h * (k + 1) ^ d + (k + 1) := hagrowth k
        _ ≤ 4 ^ h * m ^ d + m ^ d := Nat.add_le_add
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkm d))
          (hkm.trans (Nat.le_self_pow hd_pos.ne' m))
        _ = (4 ^ h + 1) * m ^ d := by ring
  let K : ℝ := ((4 ^ h + 1 : ℕ) : ℝ)
  have hK_pos : 0 < K := by positivity
  let p : ℝ := (1 : ℝ) / (2 * (h : ℝ) - 1)
  let C : ℝ := (1 / 2 : ℝ) * (K ^ p)⁻¹
  have hC_pos : 0 < C := by positivity
  let t₀ : ℝ := (2 : ℝ) ^ d * K
  have hlower : ∀ t ≥ t₀, C * t ^ p ≤ (countingPosNat A t : ℝ) := by
    intro t ht
    have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht
    let x : ℝ := (t / K) ^ p
    have hx_ge : 2 ≤ x := by
      have h2p : ((2 : ℝ) ^ d) ^ p = 2 := by
        dsimp only [p]; rw [hp_eq, ← Real.rpow_natCast]
        exact Real.rpow_rpow_inv (by positivity) (Nat.cast_ne_zero.mpr hd_pos.ne')
      exact h2p ▸ Real.rpow_le_rpow (by positivity) ((le_div_iff₀ hK_pos).mpr ht)
        (by dsimp only [p]; rw [hp_eq]; positivity)
    let m : ℕ := ⌊x⌋₊
    have hx_half_le_m : x / 2 ≤ (m : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hm_pow_le : K * (m : ℝ) ^ d ≤ t := by
      have h1 : (m : ℝ) ^ d ≤ x ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg m) (Nat.floor_le (by positivity)) d
      have hxd : x ^ d = t / K := by
        dsimp only [x, p]
        rw [hp_eq, ← Real.rpow_natCast, Real.rpow_inv_rpow (div_nonneg ht_nonneg hK_pos.le)
          (Nat.cast_ne_zero.mpr hd_pos.ne')]
      have hmul : (m : ℝ) ^ d * K ≤ t := (le_div_iff₀ hK_pos).mp (hxd ▸ h1)
      linarith
    have hsub : ((Finset.range m).image a : Set ℕ) ⊆ {y ∈ A | 0 < y ∧ (y : ℝ) ≤ t} := by
      intro y hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
      refine ⟨⟨j, rfl⟩, hapos j, ?_⟩
      calc
        (a j : ℝ) ≤ (((4 ^ h + 1) * m ^ d : ℕ) : ℝ) :=
          Nat.cast_le.mpr (ha_bound (Finset.mem_range.mp hj))
        _ = K * (m : ℝ) ^ d := by push_cast [K]; rfl
        _ ≤ t := hm_pow_le
    have hm_le_count : m ≤ countingPosNat A t := by
      have hfin : {y ∈ A | 0 < y ∧ (y : ℝ) ≤ t}.Finite :=
        (finite_pos_nat_le t).subset fun (_ : ℕ) hy ↦ hy.2
      have hcard_le := Set.ncard_le_ncard hsub hfin
      rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ hainj, Finset.card_range,
        ← countingPosNat_def] at hcard_le
    calc
      C * t ^ p = (1 / 2 : ℝ) * (t ^ p / K ^ p) := by dsimp only [C]; ring
      _ = x / 2 := by rw [← Real.div_rpow ht_nonneg hK_pos.le]; ring
      _ ≤ (m : ℝ) := hx_half_le_m
      _ ≤ (countingPosNat A t : ℝ) := Nat.cast_le.mpr hm_le_count
  have hbigO : (fun t : ℝ ↦ t ^ p) =O[Filter.atTop] (fun t : ℝ ↦ (countingPosNat A t : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound C⁻¹ (Filter.eventually_atTop.mpr ⟨max t₀ 0, fun t ht ↦ ?_⟩)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ((le_max_right t₀ 0).trans ht) _),
      Real.norm_of_nonneg (Nat.cast_nonneg _), le_inv_mul_iff₀ hC_pos]
    exact hlower t ((le_max_left t₀ 0).trans ht)
  exact ⟨A, hAinf, hApos, hAsid, hbigO, C, hC_pos, t₀, hlower⟩

/-- **Joint non-vacuity witness**: the linear form `![3, 5, 7] : Fin 3 → ℤ` has property $N$, and
admits an infinite `![3, 5, 7]`-Sidon set `A ⊆ ℕ` of positive integers satisfying both the lower
growth bound `t^(1/5) ≪ A(t)` and the upper growth bound `A(t) ≪ t^(1/3)`. -/
theorem exists_linearFormSidon_growth_witness :
    let c : Fin 3 → ℤ := ![3, 5, 7]
    Finset.HasPropertyN c ∧
      ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        Set.IsLinearFormSidon c ((Int.ofNat '' A) : Set ℤ) ∧
        (fun t : ℝ ↦ t ^ ((1 : ℝ) / 5)) =O[Filter.atTop]
          (fun t : ℝ ↦ (countingPosNat A t : ℝ)) ∧
        (fun t : ℝ ↦ (countingPosNat A t : ℝ)) =O[Filter.atTop]
          (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3)) := by
  intro c
  have hc : Finset.HasPropertyN c := Finset.hasPropertyN_iff.mpr (by decide)
  obtain ⟨A, hAinf, hApos, hAsid, hlow, -⟩ :=
    exists_infinite_pos_linearFormSidon_lower_growth (by decide : 0 < 3) hc
  have hup : (fun t : ℝ ↦ (countingPosNat A t : ℝ)) =O[Filter.atTop]
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / 3)) := by
    have hfun : (fun t : ℝ ↦ (countingPosNat A t : ℝ)) =
        fun t : ℝ ↦ (countingInt (Int.ofNat '' A) t : ℝ) :=
      funext fun t ↦ congrArg Nat.cast (countingPosNat_eq_countingInt hApos t)
    simpa [hfun] using isBigO_countingInt_linearFormSidon (by decide : 0 < 3) hAsid
  refine ⟨hc, A, hAinf, hApos, hAsid, ?_, hup⟩
  rw [show (2 : ℝ) * ((3 : ℕ) : ℝ) - 1 = 5 by norm_num] at hlow
  exact hlow

end Theorem8And9

end Papers.arxiv_2101_01034
