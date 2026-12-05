module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Topology.Algebra.Polynomial
public import PaperLib.FieldTheory.RealClosure.BudanFourier
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.RuleOfSigns

/-!
# Definitions, Sign Patterns, Descartes Compatibility, and $\mathbb{Z}_2 \times \mathbb{Z}_2$-Action

This module establishes the foundational definitions and basic API for monic real univariate
polynomials of degree $d$, their discriminant loci, coefficient sign patterns, Descartes
compatibility, realizability, special sign patterns $\sigma_\bullet$ and $D(a, b, c)$, and the
$\mathbb{Z}_2 \times \mathbb{Z}_2$-action on compatible couples.

## Main declarations

- `polyOf`, `coeffsOf`: correspondence between coefficient tuples in $\mathbb{R}^d$ and monic
  polynomials $Q_d(x) = x^d + \sum_{j=0}^{d-1} a_j x^j \in \mathbb{R}[X]$.
- `complexDiscriminantSet`, `nonrealMultipleRootSet`, `discriminantSet`, `R1`, `R2`, `R3`:
  discriminant sets $\Delta^1_d, \Delta^2_d, \Delta_d$ and regular loci $R_{1,d}, R_{2,d}, R_{3,d}$.
- `SignPattern`, `HasSignPattern`, `signPatternOf`: sign patterns of length $d + 1$ starting with
  $+$, sign changes $c$, and sign preservations $p$.
- `posRoots`, `negRoots`, `IsCompatible`, `Realizes`, `IsRealizable`, `realizationSet`:
  Descartes compatibility and realizability of couples $(\sigma, (pos, neg))$.
- `sigmaBullet`, `hyperbolicSetSigmaBullet`, `sigmaD`: the sign patterns $\sigma_\bullet$ and
  $D(a, b, c)$ and the hyperbolic domain $\Pi^*_d(\sigma_\bullet)$.
- `negateSignPattern`, `recipSignPattern`, `z2Action`, `z2ActionCouple`: the commuting involutions
  $Q_d(x) \mapsto (-1)^d Q_d(-x)$ and $Q_d(x) \mapsto x^d Q_d(1/x) / Q_d(0)$ on compatible couples.

## Source correspondence

- `disconnect.tex` (`arXiv:2109.07182`):
  Section 1 (`\label{defisignpattern}`, `\label{deficompatible}`, `\label{notaSP}`) and Section 2
  (`\label{defiZaction}`, `\label{notaD}`).
-/

namespace Papers.arxiv_2109_07182

open Polynomial

public section

/-! ### Monic polynomials and discriminant sets -/

/-- The monic real polynomial $Q_d(x) = x^d + \sum_{j=0}^{d-1} a_j x^j$ determined by a coefficient
tuple $a : \mathrm{Fin}\, d \to \mathbb{R}$. -/
@[expose]
noncomputable def polyOf {d : ℕ} (a : Fin d → ℝ) : ℝ[X] :=
  X ^ d + ∑ j : Fin d, C (a j) * X ^ (j : ℕ)

theorem polyOf_def {d : ℕ} (a : Fin d → ℝ) :
    polyOf a = X ^ d + ∑ j : Fin d, C (a j) * X ^ (j : ℕ) :=
  rfl

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi _ => simp [Finset.sum_insert hi]

@[simp]
theorem coeff_polyOf_of_lt {d : ℕ} (a : Fin d → ℝ) {k : ℕ} (hk : k < d) :
    (polyOf a).coeff k = a ⟨k, hk⟩ := by
  have hkd : k ≠ d := by omega
  simp only [polyOf_def, coeff_add, coeff_X_pow, hkd, ↓reduceIte, zero_add, coeff_finset_sum,
    coeff_C_mul]
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hne
    have hkj : k ≠ (j : ℕ) := fun h ↦ hne (Fin.ext h.symm)
    simp [hkj]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

@[simp]
theorem coeff_polyOf_self {d : ℕ} (a : Fin d → ℝ) :
    (polyOf a).coeff d = 1 := by
  simp only [polyOf_def, coeff_add, coeff_X_pow, ↓reduceIte, coeff_finset_sum, coeff_C_mul]
  have h0 : ∑ j : Fin d, a j * (if d = (j : ℕ) then (1 : ℝ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjd : d ≠ (j : ℕ) := by omega
    simp [hjd]
  rw [h0, add_zero]

@[simp]
theorem coeff_polyOf_of_gt {d : ℕ} (a : Fin d → ℝ) {k : ℕ} (hk : d < k) :
    (polyOf a).coeff k = 0 := by
  have hkd : k ≠ d := by omega
  simp only [polyOf_def, coeff_add, coeff_X_pow, hkd, ↓reduceIte, zero_add, coeff_finset_sum,
    coeff_C_mul]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hkj : k ≠ (j : ℕ) := by omega
  simp [hkj]

@[simp]
theorem natDegree_polyOf {d : ℕ} (a : Fin d → ℝ) :
    (polyOf a).natDegree = d := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ coeff_polyOf_of_gt a hk) ?_
  exact le_natDegree_of_ne_zero (by simp)

@[simp]
theorem monic_polyOf {d : ℕ} (a : Fin d → ℝ) :
    (polyOf a).Monic := by
  rw [Monic, leadingCoeff, natDegree_polyOf, coeff_polyOf_self]

@[simp]
theorem polyOf_ne_zero {d : ℕ} (a : Fin d → ℝ) :
    polyOf a ≠ 0 :=
  (monic_polyOf a).ne_zero

@[simp]
theorem eval_polyOf {d : ℕ} (a : Fin d → ℝ) (x : ℝ) :
    (polyOf a).eval x = x ^ d + ∑ j : Fin d, a j * x ^ (j : ℕ) := by
  rw [polyOf_def, eval_add, eval_pow, eval_X]
  congr 1
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    simp [Finset.sum_insert hj, eval_add, eval_mul, eval_C, eval_pow, eval_X, ih]

theorem continuous_eval_polyOf {d : ℕ} (x : ℝ) :
    Continuous (fun a : Fin d → ℝ ↦ (polyOf a).eval x) := by
  simp_rw [eval_polyOf]
  refine continuous_const.add ?_
  induction (Finset.univ : Finset (Fin d)) using Finset.induction with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((continuous_apply j).mul continuous_const).add ih

/-- Extract the lower $d$ coefficients of a polynomial $P \in \mathbb{R}[X]$ as a tuple in
$\mathrm{Fin}\, d \to \mathbb{R}$. -/
@[expose]
noncomputable def coeffsOf (d : ℕ) (P : ℝ[X]) : Fin d → ℝ :=
  fun j ↦ P.coeff j.val

theorem coeffsOf_def (d : ℕ) (P : ℝ[X]) :
    coeffsOf d P = fun j ↦ P.coeff j.val :=
  rfl

@[simp]
theorem coeffsOf_apply (d : ℕ) (P : ℝ[X]) (j : Fin d) :
    coeffsOf d P j = P.coeff j.val :=
  rfl

@[simp]
theorem coeffsOf_polyOf {d : ℕ} (a : Fin d → ℝ) :
    coeffsOf d (polyOf a) = a := by
  ext j
  simp [coeffsOf_apply, coeff_polyOf_of_lt a j.2]

theorem polyOf_coeffsOf {d : ℕ} {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = d) :
    polyOf (coeffsOf d P) = P := by
  ext k
  rcases lt_trichotomy k d with hk | rfl | hk
  · simp [hk]
  · rw [coeff_polyOf_self, ← hdeg]
    exact hmon.leadingCoeff.symm
  · rw [coeff_polyOf_of_gt _ hk]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- The complex discriminant locus $\Delta^1_d \subseteq \mathbb{R}^d$ where $Q_d(a)$ has a
multiple complex root. -/
def complexDiscriminantSet (d : ℕ) : Set (Fin d → ℝ) :=
  {a | ∃ z : ℂ, 2 ≤ ((polyOf a).map (algebraMap ℝ ℂ)).rootMultiplicity z}

/-- The locus $\Delta^2_d \subseteq \mathbb{R}^d$ where $Q_d(a)$ has a multiple non-real root
and no multiple real root. -/
def nonrealMultipleRootSet (d : ℕ) : Set (Fin d → ℝ) :=
  {a | (∃ z : ℂ, z.im ≠ 0 ∧ 2 ≤ ((polyOf a).map (algebraMap ℝ ℂ)).rootMultiplicity z) ∧
    ∀ r : ℝ, (polyOf a).rootMultiplicity r ≤ 1}

/-- The real discriminant set $\Delta_d \subseteq \mathbb{R}^d$ where $Q_d(a)$ has a multiple real
root. -/
def discriminantSet (d : ℕ) : Set (Fin d → ℝ) :=
  {a | ∃ r : ℝ, 2 ≤ (polyOf a).rootMultiplicity r}

theorem mem_discriminantSet_iff {d : ℕ} {a : Fin d → ℝ} :
    a ∈ discriminantSet d ↔ ∃ r : ℝ, 2 ≤ (polyOf a).rootMultiplicity r :=
  Iff.rfl

private lemma rootMultiplicity_map_algebraMap_real_complex (P : ℝ[X]) (r : ℝ) :
    (P.map (algebraMap ℝ ℂ)).rootMultiplicity (algebraMap ℝ ℂ r) = P.rootMultiplicity r := by
  by_cases hP : P = 0
  · simp [hP]
  have hPc : P.map (algebraMap ℝ ℂ) ≠ 0 := Polynomial.map_ne_zero hP
  refine le_antisymm ?_ ?_
  · rw [Polynomial.rootMultiplicity_le_iff hPc]
    intro hdvd
    have hmon : ((X - C r) ^ (P.rootMultiplicity r + 1)).Monic := (monic_X_sub_C r).pow _
    have h1 : ((X - C r) ^ (P.rootMultiplicity r + 1)).map (algebraMap ℝ ℂ) ∣
        P.map (algebraMap ℝ ℂ) := by
      simpa using hdvd
    have h2 : (X - C r) ^ (P.rootMultiplicity r + 1) ∣ P :=
      (Polynomial.map_dvd_map (algebraMap ℝ ℂ) (RingHom.injective _) hmon).mp h1
    exact (Polynomial.rootMultiplicity_le_iff hP _ _).mp le_rfl h2
  · have hdvd : (X - C r) ^ P.rootMultiplicity r ∣ P := pow_rootMultiplicity_dvd P r
    have hmap := Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      at hmap
    exact (Polynomial.le_rootMultiplicity_iff hPc).mpr hmap

theorem discriminantSet_eq_diff (d : ℕ) :
    discriminantSet d = complexDiscriminantSet d \ nonrealMultipleRootSet d := by
  ext a
  simp only [discriminantSet, complexDiscriminantSet, nonrealMultipleRootSet, Set.mem_ofPred_eq,
    Set.mem_sdiff, not_and, not_forall, not_le]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨⟨algebraMap ℝ ℂ r, ?_⟩, fun _ ↦ ⟨r, by omega⟩⟩
    rwa [rootMultiplicity_map_algebraMap_real_complex]
  · rintro ⟨⟨z, hz⟩, hnot⟩
    by_cases him : z.im = 0
    · obtain ⟨r, rfl⟩ : ∃ r : ℝ, algebraMap ℝ ℂ r = z := ⟨z.re, Complex.ext rfl him.symm⟩
      rw [rootMultiplicity_map_algebraMap_real_complex] at hz
      exact ⟨r, hz⟩
    · obtain ⟨r, hr⟩ := hnot ⟨z, him, hz⟩
      exact ⟨r, by omega⟩

/-- The regular locus $R_{1,d} = \mathbb{R}^d \setminus \Delta_d$ of monic polynomials with no
multiple real roots. -/
def R1 (d : ℕ) : Set (Fin d → ℝ) :=
  (discriminantSet d)ᶜ

theorem mem_R1_iff {d : ℕ} {a : Fin d → ℝ} :
    a ∈ R1 d ↔ ∀ r : ℝ, (polyOf a).rootMultiplicity r ≤ 1 := by
  simp [R1, discriminantSet]

/-- The regular locus $R_{2,d} = \mathbb{R}^d \setminus (\Delta_d \cup \{a_0 = 0\})$. -/
def R2 (d : ℕ) : Set (Fin d → ℝ) :=
  {a | a ∉ discriminantSet d ∧ (polyOf a).eval 0 ≠ 0}

theorem mem_R2_iff {d : ℕ} {a : Fin d → ℝ} :
    a ∈ R2 d ↔ (∀ r : ℝ, (polyOf a).rootMultiplicity r ≤ 1) ∧ (polyOf a).eval 0 ≠ 0 := by
  simp [R2, discriminantSet]

/-- The regular locus $R_{3,d}$ of monic polynomials with no multiple real roots and all
coefficients nonzero. -/
def R3 (d : ℕ) : Set (Fin d → ℝ) :=
  {a | a ∉ discriminantSet d ∧ ∀ j : Fin d, a j ≠ 0}

theorem mem_R3_iff {d : ℕ} {a : Fin d → ℝ} :
    a ∈ R3 d ↔ (∀ r : ℝ, (polyOf a).rootMultiplicity r ≤ 1) ∧ ∀ j : Fin d, a j ≠ 0 := by
  simp [R3, discriminantSet]

/-! ### Sign patterns and Descartes compatibility (`\label{defisignpattern}`) -/

/-- A sign pattern of length $d + 1$ beginning with $+$, indexed by `Fin (d + 1)` from constant
term (`0`) to leading term (`Fin.last d`), with `true` denoting $+$ and `false` denoting $-$. -/
@[ext]
structure SignPattern (d : ℕ) where
  /-- The sequence of signs at degrees $0, 1, \ldots, d$ (`true` = $+$, `false` = $-$). -/
  signs : Fin (d + 1) → Bool
  /-- The leading coefficient has sign $+$. -/
  leading_pos : signs (Fin.last d) = true
  deriving DecidableEq

/-- Number $c$ of sign changes between adjacent entries of a sign pattern. -/
def SignPattern.signChanges {d : ℕ} (σ : SignPattern d) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc ≠ σ.signs j.succ).card

theorem SignPattern.signChanges_def {d : ℕ} (σ : SignPattern d) :
    σ.signChanges =
      (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc ≠ σ.signs j.succ).card := by
  simp [signChanges]

/-- Number $p$ of sign preservations between adjacent entries of a sign pattern. -/
def SignPattern.signPreservations {d : ℕ} (σ : SignPattern d) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc = σ.signs j.succ).card

theorem SignPattern.signPreservations_def {d : ℕ} (σ : SignPattern d) :
    σ.signPreservations =
      (Finset.univ.filter fun j : Fin d ↦ σ.signs j.castSucc = σ.signs j.succ).card := by
  simp [signPreservations]

theorem SignPattern.signChanges_add_signPreservations {d : ℕ} (σ : SignPattern d) :
    σ.signChanges + σ.signPreservations = d := by
  rw [signChanges, signPreservations, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib]
  have h1 : ∀ j : Fin d,
      (if σ.signs j.castSucc ≠ σ.signs j.succ then 1 else 0) +
        (if σ.signs j.castSucc = σ.signs j.succ then 1 else 0) = 1 := by
    intro j
    by_cases h : σ.signs j.castSucc = σ.signs j.succ <;> simp [h]
  simp_rw [h1]
  simp

/-- A coefficient tuple $a \in \mathbb{R}^d$ defines the sign pattern $\sigma$ when every $a_j$ is
nonzero and has sign matching $\sigma_j$. -/
def HasSignPattern {d : ℕ} (a : Fin d → ℝ) (σ : SignPattern d) : Prop :=
  ∀ j : Fin d, a j ≠ 0 ∧ decide (0 < a j) = σ.signs j.castSucc

theorem hasSignPattern_iff {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} :
    HasSignPattern a σ ↔ ∀ j : Fin d, a j ≠ 0 ∧ decide (0 < a j) = σ.signs j.castSucc :=
  Iff.rfl

/-- The sign pattern induced by a coefficient tuple $a \in \mathbb{R}^d$ (when all $a_j \neq 0$). -/
noncomputable def signPatternOf {d : ℕ} (a : Fin d → ℝ) : SignPattern d where
  signs j := if h : (j : ℕ) < d then decide (0 < a ⟨j, h⟩) else true
  leading_pos := by simp

theorem hasSignPattern_iff_signPatternOf {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} :
    HasSignPattern a σ ↔ (∀ j : Fin d, a j ≠ 0) ∧ signPatternOf a = σ := by
  constructor
  · intro h
    refine ⟨fun j ↦ (h j).1, ?_⟩
    ext j
    exact Fin.lastCases (by simp [signPatternOf, σ.leading_pos])
      (fun i ↦ by simp [signPatternOf, i.2, (h i).2]) j
  · rintro ⟨hne, rfl⟩ j
    refine ⟨hne j, ?_⟩
    simp [signPatternOf, j.2]

/-- Number of positive real roots of $P \in \mathbb{R}[X]$ counted with multiplicity. -/
@[expose]
noncomputable def posRoots (P : ℝ[X]) : ℕ :=
  P.roots.countP (0 < ·)

/-- Number of negative real roots of $P \in \mathbb{R}[X]$ counted with multiplicity. -/
@[expose]
noncomputable def negRoots (P : ℝ[X]) : ℕ :=
  P.roots.countP (· < 0)

theorem posRoots_def (P : ℝ[X]) : posRoots P = P.roots.countP (0 < ·) :=
  rfl

theorem negRoots_def (P : ℝ[X]) : negRoots P = P.roots.countP (· < 0) :=
  rfl

/-- Compatibility of a pair $(pos, neg)$ with a sign pattern $\sigma$ under Descartes' rule of
signs (`\label{deficompatible}`). -/
def IsCompatible {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) : Prop :=
  pos ≤ σ.signChanges ∧ Even (σ.signChanges - pos) ∧
    neg ≤ σ.signPreservations ∧ Even (σ.signPreservations - neg)

theorem isCompatible_iff {d : ℕ} {σ : SignPattern d} {pos neg : ℕ} :
    IsCompatible σ pos neg ↔
      pos ≤ σ.signChanges ∧ Even (σ.signChanges - pos) ∧
        neg ≤ σ.signPreservations ∧ Even (σ.signPreservations - neg) :=
  Iff.rfl

/-- A coefficient tuple $a \in \mathbb{R}^d$ realizes the couple $(\sigma, (pos, neg))$ when
$a \in R_{3,d}$ has sign pattern $\sigma$, $pos$ positive simple roots, and $neg$ negative simple
roots (`\label{deficompatible}`). -/
def Realizes {d : ℕ} (a : Fin d → ℝ) (σ : SignPattern d) (pos neg : ℕ) : Prop :=
  a ∈ R3 d ∧ HasSignPattern a σ ∧ posRoots (polyOf a) = pos ∧ negRoots (polyOf a) = neg

theorem realizes_iff {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ} :
    Realizes a σ pos neg ↔
      a ∈ R3 d ∧ HasSignPattern a σ ∧ posRoots (polyOf a) = pos ∧ negRoots (polyOf a) = neg :=
  Iff.rfl

/-- A couple $(\sigma, (pos, neg))$ is realizable if some $a \in \mathbb{R}^d$ realizes it. -/
def IsRealizable {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) : Prop :=
  ∃ a : Fin d → ℝ, Realizes a σ pos neg

theorem isRealizable_iff {d : ℕ} {σ : SignPattern d} {pos neg : ℕ} :
    IsRealizable σ pos neg ↔ ∃ a : Fin d → ℝ, Realizes a σ pos neg :=
  Iff.rfl

/-- The subset $A(\sigma, (pos, neg)) \subseteq \mathbb{R}^d$ of coefficient tuples realizing
$(\sigma, (pos, neg))$. -/
def realizationSet {d : ℕ} (σ : SignPattern d) (pos neg : ℕ) : Set (Fin d → ℝ) :=
  {a | Realizes a σ pos neg}

@[simp]
theorem mem_realizationSet_iff {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ} :
    a ∈ realizationSet σ pos neg ↔ Realizes a σ pos neg :=
  Iff.rfl

private lemma eraseLead_polyOf_succ {n : ℕ} (a : Fin (n + 1) → ℝ) (h0 : a (Fin.last n) ≠ 0) :
    (polyOf a).eraseLead =
      C (a (Fin.last n)) * polyOf (fun j : Fin n ↦ a j.castSucc / a (Fin.last n)) := by
  have hdeg : (polyOf a).natDegree = n + 1 := natDegree_polyOf a
  ext k
  simp only [Polynomial.eraseLead_coeff, hdeg]
  split_ifs with hne
  · subst hne
    rw [coeff_C_mul, coeff_polyOf_of_gt _ (by omega), mul_zero]
  · rcases lt_trichotomy k (n + 1) with hkd | rfl | hkd
    · rw [coeff_polyOf_of_lt a hkd, coeff_C_mul]
      rcases lt_trichotomy k n with hkn | rfl | hkn
      · rw [coeff_polyOf_of_lt _ hkn]
        field_simp [h0]
        rfl
      · rw [coeff_polyOf_self, mul_one]
        rfl
      · omega
    · exact False.elim (hne rfl)
    · rw [coeff_polyOf_of_gt a hkd, coeff_C_mul, coeff_polyOf_of_gt _ (by omega), mul_zero]

private lemma signChanges_succ {n : ℕ} (σ : SignPattern (n + 1)) :
    let top := σ.signs (Fin.last n).castSucc
    let σ' : SignPattern n :=
      { signs := fun j ↦ if top then σ.signs j.castSucc else !(σ.signs j.castSucc)
        leading_pos := by dsimp [top]; by_cases h : σ.signs (Fin.last n).castSucc <;> simp [h] }
    σ.signChanges =
      σ'.signChanges + if top ≠ σ.signs (Fin.last (n + 1)) then 1 else 0 := by
  intro top σ'
  rw [SignPattern.signChanges, SignPattern.signChanges,
    Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [σ', Fin.castSucc_succ]
  by_cases hlast : top <;> by_cases h1 : σ.signs j.castSucc.castSucc <;>
    simp [hlast, h1]

/-- For $a \in \mathbb{R}^d$ with sign pattern $\sigma$, the sign variations of `polyOf a` equal
`σ.signChanges`. -/
theorem signVariations_polyOf_eq :
    ∀ {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}, HasSignPattern a σ →
      (polyOf a).signVariations = σ.signChanges
  | 0, a, σ, _ => by
    have h0 : polyOf a = 1 := by simp [polyOf]
    rw [h0, ← C_1, ← monomial_zero_left, Polynomial.signVariations_monomial]
    simp [SignPattern.signChanges]
  | n + 1, a, σ, ha => by
    have hlast_ne : a (Fin.last n) ≠ 0 := (ha (Fin.last n)).1
    rw [Polynomial.signVariations_eq_eraseLead_add_ite (polyOf_ne_zero a),
      eraseLead_polyOf_succ a hlast_ne, Polynomial.signVariations_C_mul _ hlast_ne]
    let top := σ.signs (Fin.last n).castSucc
    let a' : Fin n → ℝ := fun j ↦ a j.castSucc / a (Fin.last n)
    let σ' : SignPattern n :=
      { signs := fun j ↦ if top then σ.signs j.castSucc else !(σ.signs j.castSucc)
        leading_pos := by dsimp [top]; by_cases h : σ.signs (Fin.last n).castSucc <;> simp [h] }
    have ha' : HasSignPattern a' σ' := by
      intro j
      have hj_ne : a j.castSucc ≠ 0 := (ha j.castSucc).1
      have hj_dec : decide (0 < a j.castSucc) = σ.signs j.castSucc.castSucc := (ha j.castSucc).2
      have hl_dec : decide (0 < a (Fin.last n)) = top := (ha (Fin.last n)).2
      refine ⟨div_ne_zero hj_ne hlast_ne, ?_⟩
      simp only [a', σ']
      rcases lt_trichotomy (a (Fin.last n)) 0 with hln | h0 | hlp
      · have hsf : top = false := by
          rw [← hl_dec]
          simp [not_lt.mpr hln.le]
        simp only [hsf, Bool.false_eq_true, ↓reduceIte, ← hj_dec]
        rcases lt_trichotomy (a j.castSucc) 0 with hjn | h0' | hjp
        · have hpos : 0 < a j.castSucc / a (Fin.last n) := div_pos_of_neg_of_neg hjn hln
          simp [hpos, not_lt.mpr hjn.le]
        · exact False.elim (hj_ne h0')
        · have hneg : a j.castSucc / a (Fin.last n) < 0 := div_neg_of_pos_of_neg hjp hln
          simp [not_lt.mpr hneg.le, hjp]
      · exact False.elim (hlast_ne h0)
      · have hst : top = true := by
          rw [← hl_dec]
          simp [hlp]
        simp only [hst, ↓reduceIte, ← hj_dec]
        rcases lt_trichotomy (a j.castSucc) 0 with hjn | h0' | hjp
        · have hneg : a j.castSucc / a (Fin.last n) < 0 := div_neg_of_neg_of_pos hjn hlp
          simp [not_lt.mpr hneg.le, not_lt.mpr hjn.le]
        · exact False.elim (hj_ne h0')
        · have hpos : 0 < a j.castSucc / a (Fin.last n) := div_pos hjp hlp
          simp [hpos, hjp]
    rw [signVariations_polyOf_eq ha', signChanges_succ σ]
    congr 1
    have hlead1 : (polyOf a).leadingCoeff = 1 := monic_polyOf a
    have hlead2 : (C (a (Fin.last n)) * polyOf a').leadingCoeff = a (Fin.last n) := by
      simp
    rw [hlead1, hlead2, sign_one]
    have hl_dec : decide (0 < a (Fin.last n)) = top := (ha (Fin.last n)).2
    rcases lt_trichotomy (a (Fin.last n)) 0 with hln | h0 | hlp
    · have hsf : top = false := by rw [← hl_dec]; simp [not_lt.mpr hln.le]
      dsimp [top] at hsf
      simp [sign_neg hln, hsf, σ.leading_pos]
    · exact False.elim (hlast_ne h0)
    · have hst : top = true := by rw [← hl_dec]; simp [hlp]
      dsimp [top] at hst
      simp [sign_pos hlp, hst, σ.leading_pos]

private lemma coeff_comp_neg_X_apply (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum, coeff_finset_sum]
  have hterm : ∀ b : ℕ, (C (P.coeff b) * (-X) ^ b).coeff k =
      if b = k then (-1 : ℝ) ^ b * P.coeff b else 0 := by
    intro b
    have hmul : C (P.coeff b) * (-X : ℝ[X]) ^ b = C (P.coeff b * (-1 : ℝ) ^ b) * X ^ b := by
      have hneg1 : (-X : ℝ[X]) = C (-1 : ℝ) * X := by simp
      rw [hneg1, mul_pow, ← C_pow, ← mul_assoc, ← C_mul]
    rw [hmul, coeff_C_mul, coeff_X_pow]
    split_ifs with hkb hbk
    · subst hbk
      ring
    · omega
    · omega
    · simp
  simp_rw [hterm]
  by_cases hk : k ∈ P.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [hbk]
    · intro hmem
      exact False.elim (hmem hk)
  · rw [Finset.sum_eq_zero]
    · simp only [mem_support_iff, not_not] at hk
      simp [hk]
    · intro b hb
      have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
      simp [hbk]

/-- For $a \in \mathbb{R}^d$ with sign pattern $\sigma$, the sign variations of
`(polyOf a).comp (-X)` equal `σ.signPreservations`. -/
theorem signVariations_polyOf_comp_neg_eq {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d}
    (ha : HasSignPattern a σ) :
    ((polyOf a).comp (-X)).signVariations = σ.signPreservations := by
  let a' : Fin d → ℝ := fun j ↦ (-1 : ℝ) ^ (d - j.val) * a j
  let σ' : SignPattern d :=
    { signs := fun j ↦ if Even (d - j.val) then σ.signs j else !(σ.signs j)
      leading_pos := by simp [σ.leading_pos] }
  have hcomp : (polyOf a).comp (-X) = C ((-1 : ℝ) ^ d) * polyOf a' := by
    ext k
    rcases lt_trichotomy k d with hkd | rfl | hkd
    · rw [coeff_comp_neg_X_apply, coeff_polyOf_of_lt a hkd, coeff_C_mul,
        coeff_polyOf_of_lt a' hkd]
      dsimp [a']
      rw [← mul_assoc, ← pow_add]
      congr 1
      have hpar : Even (d - k) ↔ (Even d ↔ Even k) := Nat.even_sub hkd.le
      rcases Nat.even_or_odd d with hd | hd <;> rcases Nat.even_or_odd k with hk | hk
      · have hdk : Even (d - k) := hpar.mpr ⟨fun _ ↦ hk, fun _ ↦ hd⟩
        rw [(hd.add hdk).neg_one_pow, hk.neg_one_pow]
      · have hdk : Odd (d - k) := Nat.not_even_iff_odd.mp fun h ↦
          (Nat.not_even_iff_odd.mpr hk) ((hpar.mp h).mp hd)
        rw [(hd.add_odd hdk).neg_one_pow, hk.neg_one_pow]
      · have hdk : Odd (d - k) := Nat.not_even_iff_odd.mp fun h ↦
          (Nat.not_even_iff_odd.mpr hd) ((hpar.mp h).mpr hk)
        rw [(hd.add_odd hdk).neg_one_pow, hk.neg_one_pow]
      · have hdk : Even (d - k) := hpar.mpr ⟨fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hd h),
          fun h ↦ False.elim (Nat.not_even_iff_odd.mpr hk h)⟩
        rw [(hd.add_even hdk).neg_one_pow, hk.neg_one_pow]
    · rw [coeff_comp_neg_X_apply, coeff_polyOf_self, coeff_C_mul, coeff_polyOf_self, mul_one]
    · rw [coeff_comp_neg_X_apply, coeff_polyOf_of_gt a hkd, coeff_C_mul,
        coeff_polyOf_of_gt a' hkd, mul_zero, mul_zero]
  have ha' : HasSignPattern a' σ' := by
    intro j
    have hj_ne : a j ≠ 0 := (ha j).1
    have hj_dec : decide (0 < a j) = σ.signs j.castSucc := (ha j).2
    refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num)) hj_ne, ?_⟩
    simp only [a', σ', Fin.val_castSucc]
    rcases Nat.even_or_odd (d - j.val) with hev | hodd
    · simp only [hev, ↓reduceIte, hev.neg_one_pow, one_mul, hj_dec]
    · have hnot : ¬ Even (d - j.val) := Nat.not_even_iff_odd.mpr hodd
      simp only [hnot, ↓reduceIte, hodd.neg_one_pow, neg_one_mul]
      rcases lt_trichotomy (a j) 0 with hjn | h0 | hjp
      · have hsf : σ.signs j.castSucc = false := by rw [← hj_dec]; simp [not_lt.mpr hjn.le]
        simp [hsf, neg_pos.mpr hjn]
      · exact False.elim (hj_ne h0)
      · have hst : σ.signs j.castSucc = true := by rw [← hj_dec]; simp [hjp]
        simp [hst, not_lt.mpr (neg_lt_zero.mpr hjp).le]
  rw [hcomp, Polynomial.signVariations_C_mul _ (pow_ne_zero d (by norm_num)),
    signVariations_polyOf_eq ha', SignPattern.signChanges, SignPattern.signPreservations]
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  simp only [σ', Fin.val_castSucc, Fin.val_succ]
  have hiff : Even (d - j.val) ↔ ¬ Even (d - (j.val + 1)) := by
    have hsub : d - j.val = (d - (j.val + 1)) + 1 := by omega
    rw [hsub, Nat.even_add_one]
  by_cases hev : Even (d - (j.val + 1))
  · have hnot : ¬ Even (d - j.val) := by rwa [hiff, not_not]
    simp only [hev, hnot, ↓reduceIte]
    by_cases h1 : σ.signs j.castSucc <;> by_cases h2 : σ.signs j.succ <;> simp [h1, h2]
  · have hev' : Even (d - j.val) := hiff.mpr hev
    simp only [hev, hev', ↓reduceIte]
    by_cases h1 : σ.signs j.castSucc <;> by_cases h2 : σ.signs j.succ <;> simp [h1, h2]

/-- Any realized couple $(\sigma, (pos, neg))$ is compatible with $\sigma$ by Descartes' rule of
signs. -/
theorem realizes_imp_isCompatible {d : ℕ} {a : Fin d → ℝ} {σ : SignPattern d} {pos neg : ℕ}
    (h : Realizes a σ pos neg) :
    IsCompatible σ pos neg := by
  rcases h with ⟨_, hsign, rfl, rfl⟩
  obtain ⟨hpos_le, hpos_even⟩ := Polynomial.descartes_rule_of_signs (polyOf a)
  obtain ⟨hneg_le, hneg_even⟩ := Polynomial.descartes_rule_of_signs_neg (polyOf a)
  rw [signVariations_polyOf_eq hsign] at hpos_le hpos_even
  rw [signVariations_polyOf_comp_neg_eq hsign] at hneg_le hneg_even
  exact ⟨hpos_le, hpos_even, hneg_le, hneg_even⟩

theorem isRealizable_imp_isCompatible {d : ℕ} {σ : SignPattern d} {pos neg : ℕ}
    (h : IsRealizable σ pos neg) :
    IsCompatible σ pos neg :=
  let ⟨_, ha⟩ := h
  realizes_imp_isCompatible ha

/-! ### Special sign patterns $\sigma_\bullet$ (`\label{notaSP}`) and $D(a, b, c)$
(`\label{notaD}`) -/

/-- The sign pattern $\sigma_\bullet = (+, -, +, +, \ldots, +, +, -, +)$ of length $d + 1$ for
$d \ge 4$ (`\label{notaSP}`). -/
def sigmaBullet (d : ℕ) (_hd : 4 ≤ d) : SignPattern d where
  signs j :=
    if j.val = d then true
    else if j.val = d - 1 then false
    else if j.val = 1 then false
    else true
  leading_pos := by simp

theorem sigmaBullet_signs {d : ℕ} (hd : 4 ≤ d) (j : Fin (d + 1)) :
    (sigmaBullet d hd).signs j =
      if j.val = d then true
      else if j.val = d - 1 then false
      else if j.val = 1 then false
      else true := by
  simp [sigmaBullet]

@[simp]
theorem sigmaBullet_signs_last (d : ℕ) (hd : 4 ≤ d) :
    (sigmaBullet d hd).signs (Fin.last d) = true := by
  simp [sigmaBullet]

@[simp]
theorem sigmaBullet_signs_zero (d : ℕ) (hd : 4 ≤ d) :
    (sigmaBullet d hd).signs 0 = true := by
  have h1 : (0 : ℕ) ≠ d := by omega
  have h2 : (0 : ℕ) ≠ d - 1 := by omega
  simp [sigmaBullet, h1, h2]

@[simp]
theorem sigmaBullet_signs_one (d : ℕ) (hd : 4 ≤ d) :
    (sigmaBullet d hd).signs ⟨1, by omega⟩ = false := by
  have h1 : (1 : ℕ) ≠ d := by omega
  have h2 : (1 : ℕ) ≠ d - 1 := by omega
  simp [sigmaBullet, h1, h2]

@[simp]
theorem sigmaBullet_signs_pred (d : ℕ) (hd : 4 ≤ d) :
    (sigmaBullet d hd).signs ⟨d - 1, by omega⟩ = false := by
  have h1 : d - 1 ≠ d := by omega
  simp [sigmaBullet, h1]

@[simp]
theorem sigmaBullet_signs_mid (d : ℕ) (hd : 4 ≤ d) {k : ℕ} (hk1 : 2 ≤ k) (hk2 : k ≤ d - 2) :
    (sigmaBullet d hd).signs ⟨k, by omega⟩ = true := by
  have h1 : k ≠ d := by omega
  have h2 : k ≠ d - 1 := by omega
  have h3 : k ≠ 1 := by omega
  simp [sigmaBullet, h1, h2, h3]

/-- The hyperbolic domain $\Pi^*_d(\sigma_\bullet)$ of monic degree-$d$ polynomials with sign
pattern $\sigma_\bullet$ and $4$ positive and $d - 4$ negative distinct real roots
(`\label{notaSP}`). -/
def hyperbolicSetSigmaBullet (d : ℕ) (hd : 4 ≤ d) : Set (Fin d → ℝ) :=
  realizationSet (sigmaBullet d hd) 4 (d - 4)

@[simp]
theorem mem_hyperbolicSetSigmaBullet_iff (d : ℕ) (hd : 4 ≤ d) (a : Fin d → ℝ) :
    a ∈ hyperbolicSetSigmaBullet d hd ↔ Realizes a (sigmaBullet d hd) 4 (d - 4) :=
  Iff.rfl

/-- The sign pattern $D(a, b, c)$ of length $d + 1$ ($d$ odd, $1 \le a, b, c$ with
$2a + 2b + 2c = d + 1$) consisting of $2a$ pluses followed by $b$ pairs $(-, +)$ followed by
$2c$ minuses (`\label{notaD}`). -/
def sigmaD {d : ℕ} (a b c : ℕ) (_ha : 1 ≤ a) (_hb : 1 ≤ b) (_hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) : SignPattern d where
  signs j :=
    if 2 * b + 2 * c ≤ j.val then true
    else if 2 * c ≤ j.val then decide (Even j.val)
    else false
  leading_pos := by
    have hle : 2 * b + 2 * c ≤ d := by linarith [hd]
    simp [hle]

theorem sigmaD_signs {d : ℕ} (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (hd : 2 * a + 2 * b + 2 * c = d + 1) (j : Fin (d + 1)) :
    (sigmaD a b c ha hb hc hd).signs j =
      if 2 * b + 2 * c ≤ j.val then true
      else if 2 * c ≤ j.val then decide (Even j.val)
      else false := by
  simp [sigmaD]

/-- Predicate asserting that $\sigma$ has the form $D(a, b, c)$ for some $a, b, c \ge 1$ with
$2a + 2b + 2c = d + 1$. -/
def IsSigmaD {d : ℕ} (σ : SignPattern d) : Prop :=
  ∃ (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 * a + 2 * b + 2 * c = d + 1),
    σ = sigmaD a b c ha hb hc hd

theorem isSigmaD_iff {d : ℕ} {σ : SignPattern d} :
    IsSigmaD σ ↔
      ∃ (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 2 * a + 2 * b + 2 * c = d + 1),
        σ = sigmaD a b c ha hb hc hd :=
  Iff.rfl

/-! ### The $\mathbb{Z}_2 \times \mathbb{Z}_2$-action (`\label{defiZaction}`) -/

/-- First generator of the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action, induced by
$Q_d(x) \mapsto (-1)^d Q_d(-x)$ (`\label{defiZaction}`). -/
def negateSignPattern {d : ℕ} (σ : SignPattern d) : SignPattern d where
  signs j := if Even (d - j.val) then σ.signs j else !(σ.signs j)
  leading_pos := by simp [σ.leading_pos]

theorem negateSignPattern_signs {d : ℕ} (σ : SignPattern d) (j : Fin (d + 1)) :
    (negateSignPattern σ).signs j = if Even (d - j.val) then σ.signs j else !(σ.signs j) := by
  simp [negateSignPattern]

/-- Second generator of the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action, induced by
$Q_d(x) \mapsto x^d Q_d(1/x) / Q_d(0)$ (`\label{defiZaction}`). -/
def recipSignPattern {d : ℕ} (σ : SignPattern d) : SignPattern d where
  signs j := if σ.signs 0 then σ.signs j.rev else !(σ.signs j.rev)
  leading_pos := by
    simp only [Fin.rev_last]
    by_cases h0 : σ.signs 0 <;> simp [h0]

theorem recipSignPattern_signs {d : ℕ} (σ : SignPattern d) (j : Fin (d + 1)) :
    (recipSignPattern σ).signs j = if σ.signs 0 then σ.signs j.rev else !(σ.signs j.rev) := by
  simp [recipSignPattern]

@[simp]
theorem negateSignPattern_negateSignPattern {d : ℕ} (σ : SignPattern d) :
    negateSignPattern (negateSignPattern σ) = σ := by
  ext j
  simp only [negateSignPattern]
  split_ifs <;> simp

@[simp]
theorem recipSignPattern_recipSignPattern {d : ℕ} (σ : SignPattern d) :
    recipSignPattern (recipSignPattern σ) = σ := by
  ext j
  simp only [recipSignPattern, Fin.rev_zero, Fin.rev_rev]
  by_cases h0 : σ.signs 0 <;> by_cases hj : σ.signs j <;> simp [h0, hj, σ.leading_pos]

theorem negateSignPattern_recipSignPattern_comm {d : ℕ} (σ : SignPattern d) :
    negateSignPattern (recipSignPattern σ) = recipSignPattern (negateSignPattern σ) := by
  ext j
  simp only [negateSignPattern, recipSignPattern, Fin.val_rev, Fin.val_zero, Nat.sub_zero]
  have hev_rev : Even (d - (d + 1 - (j.val + 1))) ↔ Even j.val := by
    have hsub : d - (d + 1 - (j.val + 1)) = j.val := by omega
    rw [hsub]
  have hpar : Even (d - j.val) ↔ (Even d ↔ Even j.val) := Nat.even_sub (by omega)
  by_cases h0 : σ.signs 0 <;> by_cases hj : σ.signs j.rev <;>
    by_cases hd : Even d <;> by_cases hjj : Even j.val <;>
    simp only [hev_rev, hpar, hd, hjj, h0, hj, ↓reduceIte, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, iff_true, iff_false, not_true_eq_false]

/-- The $\mathbb{Z}_2 \times \mathbb{Z}_2$-action on sign patterns (`\label{defiZaction}`). -/
@[expose]
def z2Action {d : ℕ} (g : Bool × Bool) (σ : SignPattern d) : SignPattern d :=
  let σ₁ := if g.1 then negateSignPattern σ else σ
  if g.2 then recipSignPattern σ₁ else σ₁

/-- The $\mathbb{Z}_2 \times \mathbb{Z}_2$-action on couples $(\sigma, (pos, neg))$
(`\label{defiZaction}`). -/
@[expose]
def z2ActionCouple {d : ℕ} (g : Bool × Bool) (c : SignPattern d × (ℕ × ℕ)) :
    SignPattern d × (ℕ × ℕ) :=
  (z2Action g c.1, if g.1 then (c.2.2, c.2.1) else c.2)

@[simp]
theorem z2Action_false_false {d : ℕ} (σ : SignPattern d) :
    z2Action (false, false) σ = σ :=
  rfl

@[simp]
theorem z2ActionCouple_false_false {d : ℕ} (c : SignPattern d × (ℕ × ℕ)) :
    z2ActionCouple (false, false) c = c := by
  cases c
  rfl

theorem z2Action_mul {d : ℕ} (g h : Bool × Bool) (σ : SignPattern d) :
    z2Action (g.1 != h.1, g.2 != h.2) σ = z2Action g (z2Action h σ) := by
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
    simp [z2Action, negateSignPattern_recipSignPattern_comm]

theorem z2ActionCouple_mul {d : ℕ} (g h : Bool × Bool) (c : SignPattern d × (ℕ × ℕ)) :
    z2ActionCouple (g.1 != h.1, g.2 != h.2) c = z2ActionCouple g (z2ActionCouple h c) := by
  rcases c with ⟨σ, pos, neg⟩
  rcases g with ⟨_ | _, _ | _⟩ <;> rcases h with ⟨_ | _, _ | _⟩ <;>
    simp [z2ActionCouple, z2Action, negateSignPattern_recipSignPattern_comm]

theorem negateSignPattern_ne_self {d : ℕ} (hd : 1 ≤ d) (σ : SignPattern d) :
    negateSignPattern σ ≠ σ := by
  intro h
  have hj := congrFun (congrArg SignPattern.signs h) ⟨d - 1, by omega⟩
  simp only [negateSignPattern] at hj
  have hsub : d - (d - 1) = 1 := by omega
  rw [hsub] at hj
  simp at hj

/-- Every orbit of the $\mathbb{Z}_2 \times \mathbb{Z}_2$-action on couples for $d \ge 1$ has size
$2$ or $4$ (`\label{defiZaction}`). -/
theorem orbit_z2ActionCouple_card {d : ℕ} (hd : 1 ≤ d) (c : SignPattern d × (ℕ × ℕ)) :
    (Finset.univ.image fun g : Bool × Bool ↦ z2ActionCouple g c).card = 2 ∨
      (Finset.univ.image fun g : Bool × Bool ↦ z2ActionCouple g c).card = 4 := by
  have hne10 : z2ActionCouple (true, false) c ≠ c := by
    intro h
    exact negateSignPattern_ne_self hd c.1
      (by simpa [z2ActionCouple, z2Action] using congrArg Prod.fst h)
  have hne11 : z2ActionCouple (true, true) c ≠ z2ActionCouple (false, true) c := by
    intro h
    have h2 := congrArg (z2ActionCouple (false, true)) h
    rw [← z2ActionCouple_mul, ← z2ActionCouple_mul] at h2
    simp only [bne_self_eq_false] at h2
    exact hne10 h2
  by_cases h01 : z2ActionCouple (false, true) c = c
  · left
    have h11 : z2ActionCouple (true, true) c = z2ActionCouple (true, false) c := by
      have h2 := congrArg (z2ActionCouple (true, false)) h01
      rw [← z2ActionCouple_mul] at h2
      simpa using h2
    have himg : (Finset.univ.image fun g : Bool × Bool ↦ z2ActionCouple g c) =
        {c, z2ActionCouple (true, false) c} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨rfl | rfl⟩ | ⟨rfl | rfl⟩)
        · exact Or.inl rfl
        · exact Or.inl h01
        · exact Or.inr rfl
        · exact Or.inr h11
      · rintro (rfl | rfl)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
    rw [himg, Finset.card_pair hne10.symm]
  · by_cases h11 : z2ActionCouple (true, true) c = c
    · left
      have h01' : z2ActionCouple (false, true) c = z2ActionCouple (true, false) c := by
        have h2 := congrArg (z2ActionCouple (true, false)) h11
        rw [← z2ActionCouple_mul] at h2
        simpa using h2
      have himg : (Finset.univ.image fun g : Bool × Bool ↦ z2ActionCouple g c) =
          {c, z2ActionCouple (true, false) c} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨rfl | rfl⟩ | ⟨rfl | rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr h01'
          · exact Or.inr rfl
          · exact Or.inl h11
        · rintro (rfl | rfl)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
      rw [himg, Finset.card_pair hne10.symm]
    · right
      have h01_10 : z2ActionCouple (false, true) c ≠ z2ActionCouple (true, false) c := by
        intro h
        have h2 := congrArg (z2ActionCouple (true, false)) h
        rw [← z2ActionCouple_mul, ← z2ActionCouple_mul] at h2
        simp only [bne_self_eq_false, Bool.bne_false] at h2
        exact h11 h2
      have himg : (Finset.univ.image fun g : Bool × Bool ↦ z2ActionCouple g c) =
          {c, z2ActionCouple (false, true) c, z2ActionCouple (true, false) c,
            z2ActionCouple (true, true) c} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Bool.exists_bool,
          Finset.mem_insert, Finset.mem_singleton]
        tauto
      have h10_11 : z2ActionCouple (true, false) c ≠ z2ActionCouple (true, true) c := by
        intro h
        have h2 := congrArg (z2ActionCouple (true, false)) h
        rw [← z2ActionCouple_mul, ← z2ActionCouple_mul] at h2
        simp only [bne_self_eq_false] at h2
        exact h01 h2.symm
      rw [himg]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        exact h10_11
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨h01_10, hne11.symm⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Ne.symm h01, Ne.symm hne10, Ne.symm h11⟩

end

end Papers.arxiv_2109_07182
