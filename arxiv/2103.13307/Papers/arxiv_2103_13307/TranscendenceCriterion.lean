module

/- Source paper attribution (adapted work):
   Adapted from: Labib Haddad, "Des critères de transcendance inspirés par un texte de
   Kolberg daté de 1962", arXiv:2103.13307 (v1), https://arxiv.org/abs/2103.13307.
   Copyright (c) 2021 Labib Haddad, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.NumberTheory.Transcendental.ElementaryValues
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Haddad's Transcendence Criterion for Rational Functions at Transcendental Points

This module formalizes under standard Lean axioms the rational-function transcendence criterion
and the Hermite–Lindemann exponential-change-of-variable lemma from Labib Haddad,
*"Des critères de transcendance inspirés par un texte de Kolberg daté de 1962"*
(`arXiv:2103.13307v1`).

Given a field `K` and a rational function `g : RatFunc K`, the exceptional exponent set
`exceptionalExponents g : Set ℤ` consists of those integers `n : ℤ` for which `X ^ n * g` is a
constant rational function `RatFunc.C c`. When `g` has algebraic coefficients over `ℚ` (modeled
over the fields `algebraicClosure ℚ ℂ` and `algebraicClosure ℚ ℝ`), `g ≠ 0`, `r : ℚ` avoids
`exceptionalExponents g`, and `t` is transcendental over `ℚ`, every `q`-th root `w` of `t ^ p`
(`r = p / q` in lowest terms) satisfies `Transcendental ℚ (w * g(t))`. Specializing `w` yields the
principal complex power form `t ^ (r : ℂ) * g(t)`, the positive real power form
`t ^ (r : ℝ) * g(t)` (`0 < t`), and the integer-exponent and `r = 0` forms `t ^ n * g(t)` and
`g(t)` (requiring no `g ≠ 0` hypothesis since `exceptionalExponents (0 : RatFunc K) = Set.univ`).

## Main declarations

- `RatFunc.exceptionalExponents`, `RatFunc.exceptionalExponents_def`,
  `RatFunc.mem_exceptionalExponents_iff`, `RatFunc.zero_mem_exceptionalExponents_iff`,
  `RatFunc.exceptionalExponents_zero`, `RatFunc.exceptionalExponents_one`,
  `RatFunc.exceptionalExponents_C`, `RatFunc.exceptionalExponents_C_mul_zpow`,
  `RatFunc.subsingleton_exceptionalExponents_of_ne_zero`, `RatFunc.exceptionalExponents_map`,
  `RatFunc.eval_mapRingHom`: exceptional integer exponent set $E(g) \subseteq \mathbb{Z}$ of a
  rational function $g \in K(X)$, its basic characterizations, subsingleton property for $g \neq 0$,
  and invariance under field homomorphisms $K \to+* L$.
- `Complex.isAlgebraic_rat_iff_algebraicClosure`, `Complex.transcendental_rat_iff_algebraicClosure`,
  `Real.isAlgebraic_rat_iff_algebraicClosure`, `Real.transcendental_rat_iff_algebraicClosure`:
  equivalence of algebraicity and transcendence over `ℚ` and over `algebraicClosure ℚ ℂ`
  (resp. `algebraicClosure ℚ ℝ`).
- `Complex.evalAlgRatFunc`, `Complex.evalAlgRatFunc_def`, `Complex.evalAlgRatFunc_zero`,
  `Complex.evalAlgRatFunc_one`, `Complex.evalAlgRatFunc_C`, `Complex.evalAlgRatFunc_X`,
  `Complex.evalAlgRatFunc_algebraMap_polynomial`, `Complex.evalAlgRatFunc_eq_zero_iff`,
  `Complex.evalAlgRatFunc_ne_zero`, `Complex.evalAlgRatFunc_add`, `Complex.evalAlgRatFunc_sub`,
  `Complex.evalAlgRatFunc_neg`, `Complex.evalAlgRatFunc_mul`, `Complex.evalAlgRatFunc_inv`,
  `Complex.evalAlgRatFunc_div`, `Complex.evalAlgRatFunc_pow`, `Complex.evalAlgRatFunc_zpow`,
  `Complex.evalAlgRatFunc_sum`, `Complex.evalAlgRatFunc_map_rat`: evaluation of algebraic
  rational functions on `ℂ`, homomorphism API at transcendental points, and compatibility with
  `RatFunc ℚ`.
- `Real.evalAlgRatFunc`, `Real.evalAlgRatFunc_def`, `Real.evalAlgRatFunc_zero`,
  `Real.evalAlgRatFunc_one`, `Real.evalAlgRatFunc_C`, `Real.evalAlgRatFunc_X`,
  `Real.evalAlgRatFunc_algebraMap_polynomial`, `Real.evalAlgRatFunc_eq_zero_iff`,
  `Real.evalAlgRatFunc_ne_zero`, `Real.evalAlgRatFunc_add`, `Real.evalAlgRatFunc_sub`,
  `Real.evalAlgRatFunc_neg`, `Real.evalAlgRatFunc_mul`, `Real.evalAlgRatFunc_inv`,
  `Real.evalAlgRatFunc_div`, `Real.evalAlgRatFunc_pow`, `Real.evalAlgRatFunc_zpow`,
  `Real.evalAlgRatFunc_sum`, `Real.evalAlgRatFunc_map_rat`: real counterparts on `ℝ`.
- `Complex.transcendental_mul_evalAlgRatFunc_of_pow_eq`,
  `Complex.transcendental_cpow_mul_evalAlgRatFunc`,
  `Complex.transcendental_zpow_mul_evalAlgRatFunc`, `Complex.transcendental_evalAlgRatFunc`,
  `Real.transcendental_mul_evalAlgRatFunc_of_pow_eq`,
  `Real.transcendental_rpow_mul_evalAlgRatFunc`,
  `Real.transcendental_zpow_mul_evalAlgRatFunc`, `Real.transcendental_evalAlgRatFunc`:
  Haddad's transcendence criterion over `ℂ` and `ℝ`.
- `Complex.transcendental_mul_exp_neg_of_isAlgebraic`,
  `Complex.transcendental_of_mul_exp_neg_isAlgebraic`,
  `Real.transcendental_mul_exp_neg_of_isAlgebraic`,
  `Real.transcendental_of_mul_exp_neg_isAlgebraic`: Hermite–Lindemann recall for $x = t e^{-t}$.
- `Real.not_transcendental_rpow_mul_evalAlgRatFunc_zero_half`,
  `Complex.not_transcendental_cpow_mul_evalAlgRatFunc_zero_half`: boundary counterexamples showing
  that $g \neq 0$ is necessary when $r \in \mathbb{Q} \setminus \mathbb{Z}$.

## Source correspondence

- `main.tex`, lines 163–168 (`Lemme (un critère de transcendance)`,
  `arXiv:2103.13307v1`): `RatFunc.exceptionalExponents`, `Complex.evalAlgRatFunc`,
  `Real.evalAlgRatFunc`, `RatFunc.exceptionalExponents_map`, `RatFunc.eval_mapRingHom`,
  `Complex.evalAlgRatFunc_map_rat`, `Real.evalAlgRatFunc_map_rat`.
- `main.tex`, lines 167–179, 610–613, 644–651
  (`Lemme (un critère de transcendance)` and its applications in the proof of Kolberg's theorem,
  `arXiv:2103.13307v1`): `Complex.transcendental_mul_evalAlgRatFunc_of_pow_eq`,
  `Complex.transcendental_cpow_mul_evalAlgRatFunc`,
  `Complex.transcendental_zpow_mul_evalAlgRatFunc`, `Complex.transcendental_evalAlgRatFunc`,
  `Real.transcendental_mul_evalAlgRatFunc_of_pow_eq`,
  `Real.transcendental_rpow_mul_evalAlgRatFunc`,
  `Real.transcendental_zpow_mul_evalAlgRatFunc`, `Real.transcendental_evalAlgRatFunc`.
- `main.tex`, lines 152 and 577 (`Un rappel`, `arXiv:2103.13307v1`):
  `Complex.transcendental_mul_exp_neg_of_isAlgebraic`,
  `Complex.transcendental_of_mul_exp_neg_isAlgebraic`,
  `Real.transcendental_mul_exp_neg_of_isAlgebraic`,
  `Real.transcendental_of_mul_exp_neg_isAlgebraic`.

## Formalization notes

- In `main.tex`, line 167 (`Lemme (un critère de transcendance)`,
  `arXiv:2103.13307v1`), the conclusion contains a minor typographical slip writing $t^r g(r)$ in
  place of $t^r g(t)$ (compare lines 152, 172, 610, and 613, which write $t^r g(t)$).
- In `main.tex`, lines 167–178 (`arXiv:2103.13307v1`), the statement
  of the transcendence criterion omits the hypothesis $g \neq 0$ needed for non-integer exponents
  $r \in \mathbb{Q} \setminus \mathbb{Z}$. When $g = 0$, the product $s^n g(s) = 0$ is constant for
  every $n \in \mathbb{Z}$, so the exceptional integer set is $E = \mathbb{Z}$; any non-integer
  rational $r \in \mathbb{Q} \setminus \mathbb{Z}$ (for instance $r = 1 / 2$) therefore satisfies
  $r \in \mathbb{Q} \setminus E$, whereas $t^r g(t) = 0$ is algebraic rather than transcendental
  (in the proof on lines 176–178, the auxiliary polynomial $s^p u^q(s) - d^q v^q(s)$ vanishes
  identically when $u = 0$ and $d = 0$). This boundary case is recorded in
  `Real.not_transcendental_rpow_mul_evalAlgRatFunc_zero_half` and
  `Complex.not_transcendental_cpow_mul_evalAlgRatFunc_zero_half`. Adding $g \neq 0$ makes the
  criterion hold for all $r \in \mathbb{Q} \setminus E$, while for integer exponents $r = n \in
  \mathbb{Z}$ (including $r = 0$) the assumption $n \notin E$ already implies $g \neq 0$.
-/

public section

namespace Papers.arxiv_2103_13307

noncomputable section

open scoped Polynomial nonZeroDivisors

/-! ### Exceptional integer exponents of rational functions -/

namespace RatFunc

open _root_.RatFunc

section ExceptionalExponents

variable {K : Type*} [Field K]

/-- For a rational function `g : RatFunc K` over a field `K`, `exceptionalExponents g` is the set
$E(g) \subseteq \mathbb{Z}$ of integer exponents `n` such that `X ^ n * g` is a constant rational
function `RatFunc.C c`. -/
def exceptionalExponents (g : RatFunc K) : Set ℤ :=
  {n : ℤ | ∃ c : K, (RatFunc.X : RatFunc K) ^ n * g = RatFunc.C c}

/-- Definitional unfolding of `RatFunc.exceptionalExponents`. -/
theorem exceptionalExponents_def (g : RatFunc K) :
    exceptionalExponents g = {n : ℤ | ∃ c : K, (RatFunc.X : RatFunc K) ^ n * g = RatFunc.C c} := by
  rfl

/-- Membership characterization for `RatFunc.exceptionalExponents`. -/
@[simp, grind =]
theorem mem_exceptionalExponents_iff {g : RatFunc K} {n : ℤ} :
    n ∈ exceptionalExponents g ↔ ∃ c : K, (RatFunc.X : RatFunc K) ^ n * g = RatFunc.C c := by
  rfl

/-- Zero belongs to `exceptionalExponents g` if and only if `g` is a constant rational function. -/
@[simp high]
theorem zero_mem_exceptionalExponents_iff {g : RatFunc K} :
    0 ∈ exceptionalExponents g ↔ ∃ c : K, g = RatFunc.C c := by
  simp [mem_exceptionalExponents_iff]

/-- Every integer is an exceptional exponent of the zero rational function `0`. -/
@[simp]
theorem exceptionalExponents_zero : exceptionalExponents (0 : RatFunc K) = Set.univ := by
  ext n
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨0, by simp⟩⟩

private lemma intDegree_X_pow (n : ℕ) : ((RatFunc.X : RatFunc K) ^ n).intDegree = n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, intDegree_mul (pow_ne_zero k RatFunc.X_ne_zero) RatFunc.X_ne_zero, ih,
      intDegree_X]
    omega

private lemma intDegree_X_zpow (n : ℤ) : ((RatFunc.X : RatFunc K) ^ n).intDegree = n := by
  cases n with
  | ofNat k => exact intDegree_X_pow k
  | negSucc k =>
    rw [zpow_negSucc, intDegree_inv, intDegree_X_pow]
    rfl

private lemma intDegree_pow_of_ne_zero {g : RatFunc K} (hg : g ≠ 0) (q : ℕ) :
    (g ^ q).intDegree = (q : ℤ) * g.intDegree := by
  induction q with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, intDegree_mul (pow_ne_zero k hg) hg, ih]
    push_cast
    ring

private lemma eq_neg_intDegree_of_mem_exceptionalExponents {g : RatFunc K} (hg : g ≠ 0) {n : ℤ}
    (hn : n ∈ exceptionalExponents g) : n = -g.intDegree := by
  rcases hn with ⟨c, hc⟩
  have hdeg : ((RatFunc.X : RatFunc K) ^ n * g).intDegree = (RatFunc.C c).intDegree :=
    congr_arg intDegree hc
  rw [intDegree_mul (zpow_ne_zero n RatFunc.X_ne_zero) hg, intDegree_X_zpow, intDegree_C] at hdeg
  omega

/-- If `g : RatFunc K` is nonzero, its set `exceptionalExponents g` of exceptional integer
exponents contains at most one integer (namely `-g.intDegree` when nonempty). -/
theorem subsingleton_exceptionalExponents_of_ne_zero {g : RatFunc K} (hg : g ≠ 0) :
    (exceptionalExponents g).Subsingleton := by
  intro m hm n hn
  rw [eq_neg_intDegree_of_mem_exceptionalExponents hg hm,
    eq_neg_intDegree_of_mem_exceptionalExponents hg hn]

/-- For every nonzero constant `c : K`, the exceptional exponent set of `RatFunc.C c` is `{0}`. -/
@[simp]
theorem exceptionalExponents_C {c : K} (hc : c ≠ 0) :
    exceptionalExponents (RatFunc.C c) = {0} := by
  have hC0 : (RatFunc.C c : RatFunc K) ≠ 0 := by
    intro h
    exact hc (RatFunc.C_injective (by simpa using h))
  have hmem : (0 : ℤ) ∈ exceptionalExponents (RatFunc.C c) := ⟨c, by simp⟩
  ext n
  refine ⟨fun hn ↦ ?_, fun hn ↦ ?_⟩
  · exact Set.mem_singleton_iff.mpr
      (subsingleton_exceptionalExponents_of_ne_zero hC0 hn hmem)
  · rwa [Set.mem_singleton_iff.mp hn]

/-- The exceptional exponent set of `(1 : RatFunc K)` is `{0}`. -/
@[simp]
theorem exceptionalExponents_one : exceptionalExponents (1 : RatFunc K) = {0} := by
  rw [← map_one RatFunc.C]
  exact exceptionalExponents_C one_ne_zero

/-- For every nonzero scalar `c : K` and integer `n : ℤ`, the monomial `RatFunc.C c * X ^ (-n)` has
exceptional exponent set `{n}`. -/
theorem exceptionalExponents_C_mul_zpow {c : K} (hc : c ≠ 0) (n : ℤ) :
    exceptionalExponents (RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-n)) = {n} := by
  have hC0 : (RatFunc.C c : RatFunc K) ≠ 0 := by
    intro h
    exact hc (RatFunc.C_injective (by simpa using h))
  have hg0 : RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-n) ≠ 0 :=
    mul_ne_zero hC0 (zpow_ne_zero (-n) RatFunc.X_ne_zero)
  have hmem : n ∈ exceptionalExponents (RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-n)) := by
    refine ⟨c, ?_⟩
    calc
      (RatFunc.X : RatFunc K) ^ n * (RatFunc.C c * (RatFunc.X : RatFunc K) ^ (-n))
          = RatFunc.C c * ((RatFunc.X : RatFunc K) ^ n * (RatFunc.X : RatFunc K) ^ (-n)) := by ring
      _ = RatFunc.C c := by
          rw [← zpow_add₀ RatFunc.X_ne_zero, add_neg_cancel, zpow_zero, mul_one]
  ext m
  refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
  · exact Set.mem_singleton_iff.mpr
      (subsingleton_exceptionalExponents_of_ne_zero hg0 hm hmem)
  · rwa [Set.mem_singleton_iff.mp hm]

end ExceptionalExponents

section MapFieldHom

universe u

variable {K L M : Type u} [Field K] [Field L] [Field M]

private lemma num_denom_mapRingHom (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (g : RatFunc K) :
    (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g).num = g.num.map f ∧
      (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g).denom = g.denom.map f := by
  set w : RatFunc L := RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g
  have hmon : (g.denom.map f).Monic := (RatFunc.monic_denom g).map f
  have hcop : IsCoprime (g.num.map f) (g.denom.map f) :=
    (RatFunc.isCoprime_num_denom g).map (Polynomial.mapRingHom f)
  have hw_div : w = algebraMap L[X] (RatFunc L) (g.num.map f) /
      algebraMap L[X] (RatFunc L) (g.denom.map f) := by
    simpa [w, RatFunc.coe_mapRingHom_eq_coe_map] using
      RatFunc.map_apply (Polynomial.mapRingHom f) hf g
  have hprod : w.num * g.denom.map f = g.num.map f * w.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hmon.ne_zero).mpr hw_div
  have hdvd1 : w.denom ∣ g.denom.map f := by
    refine (RatFunc.isCoprime_num_denom w).symm.dvd_of_dvd_mul_left ?_
    exact ⟨g.num.map f, hprod.trans (mul_comm _ _)⟩
  have hdvd2 : g.denom.map f ∣ w.denom := by
    refine hcop.symm.dvd_of_dvd_mul_left ?_
    exact ⟨w.num, hprod.symm.trans (mul_comm _ _)⟩
  have hdenom : w.denom = g.denom.map f :=
    Polynomial.eq_of_monic_of_associated (RatFunc.monic_denom w) hmon
      (associated_of_dvd_dvd hdvd1 hdvd2)
  have hnum : w.num = g.num.map f := by
    apply mul_right_cancel₀ hmon.ne_zero
    simpa [hdenom] using hprod
  exact ⟨hnum, hdenom⟩

private lemma mapRingHom_C (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) (c : K) :
    RatFunc.mapRingHom (Polynomial.mapRingHom f) hf (RatFunc.C c) = RatFunc.C (f c) := by
  have hc : (RatFunc.C c : RatFunc K) =
      algebraMap K[X] (RatFunc K) (Polynomial.C c) / algebraMap K[X] (RatFunc K) 1 := by
    simp
  rw [hc, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp

private lemma mapRingHom_X (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f)) :
    RatFunc.mapRingHom (Polynomial.mapRingHom f) hf RatFunc.X = RatFunc.X := by
  have hX : (RatFunc.X : RatFunc K) =
      algebraMap K[X] (RatFunc K) Polynomial.X / algebraMap K[X] (RatFunc K) 1 := by
    simp
  rw [hX, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp

/-- Invariance of `RatFunc.exceptionalExponents` under extension of scalars along any field
homomorphism `f : K →+* L`. -/
@[simp]
theorem exceptionalExponents_map (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f) :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective f f.injective))
    (g : RatFunc K) :
    exceptionalExponents (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g) =
      exceptionalExponents g := by
  set ψ : RatFunc K →+* RatFunc L := RatFunc.mapRingHom (Polynomial.mapRingHom f) hf
  ext n
  rw [mem_exceptionalExponents_iff, mem_exceptionalExponents_iff]
  have hXn : (RatFunc.X : RatFunc L) ^ n * ψ g = ψ ((RatFunc.X : RatFunc K) ^ n * g) := by
    rw [map_mul, map_zpow₀, mapRingHom_X]
  rw [hXn, RatFunc.eq_C_iff, RatFunc.eq_C_iff]
  obtain ⟨hnum, hdenom⟩ := num_denom_mapRingHom f hf ((RatFunc.X : RatFunc K) ^ n * g)
  rw [hnum, hdenom, Polynomial.natDegree_map_eq_of_injective f.injective,
    Polynomial.natDegree_map_eq_of_injective f.injective]

/-- Evaluating a rational function mapped along a field homomorphism `f : K →+* L` via `φ : L →+* M`
agrees with evaluating the original rational function via `φ.comp f`. -/
theorem eval_mapRingHom (φ : L →+* M) (f : K →+* L)
    (hf : K[X]⁰ ≤ L[X]⁰.comap (Polynomial.mapRingHom f) :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective f f.injective))
    (t : M) (g : RatFunc K) :
    RatFunc.eval φ t (RatFunc.mapRingHom (Polynomial.mapRingHom f) hf g) =
      RatFunc.eval (φ.comp f) t g := by
  obtain ⟨hnum, hdenom⟩ := num_denom_mapRingHom f hf g
  simp only [RatFunc.eval, hnum, hdenom, Polynomial.eval₂_map]

end MapFieldHom

end RatFunc

/-! ### Private field-theoretic evaluation and transcendence helpers -/

section PrivateFieldCore

universe u

private def transcendentalEvalHom {K L : Type u} [Field K] [Field L] [Algebra K L] {t : L}
    (ht : Transcendental K t) : RatFunc K →+* L :=
  ((IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom).toRingHom

private lemma eval_eq_transcendentalEvalHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {t : L} (ht : Transcendental K t) (g : RatFunc K) :
    RatFunc.eval (algebraMap K L) t g = transcendentalEvalHom ht g := by
  symm
  simpa [transcendentalEvalHom, RatFunc.eval, Polynomial.aeval_def] using
    RatFunc.algEquivOfTranscendental_apply t ht g

private lemma not_exists_algebraMap_eq_mul_eval_of_pow_eq {K L : Type u} [Field K] [Field L]
    [Algebra K L] {g : RatFunc K} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) {t w : L} (ht : Transcendental K t)
    (hw : w ^ r.den = t ^ r.num) (d₀ : K) :
    algebraMap K L d₀ ≠ w * RatFunc.eval (algebraMap K L) t g := by
  intro hd₀
  set Φ : RatFunc K →+* L := transcendentalEvalHom ht
  have hΦg : RatFunc.eval (algebraMap K L) t g = Φ g := eval_eq_transcendentalEvalHom ht g
  have hΦX : Φ RatFunc.X = t := by
    rw [← eval_eq_transcendentalEvalHom ht RatFunc.X, RatFunc.eval_X]
  have hΦC : Φ (RatFunc.C d₀) = algebraMap K L d₀ := by
    rw [← eval_eq_transcendentalEvalHom ht (RatFunc.C d₀), RatFunc.eval_C]
  have hpowL : Φ ((RatFunc.X : RatFunc K) ^ r.num * g ^ r.den) = Φ (RatFunc.C (d₀ ^ r.den)) := by
    rw [map_mul, map_zpow₀, map_pow, hΦX, ← hw, ← mul_pow, ← hΦg, ← hd₀, ← hΦC, ← map_pow,
      RatFunc.C.map_pow]
  have hrat : (RatFunc.X : RatFunc K) ^ r.num * g ^ r.den = RatFunc.C (d₀ ^ r.den) :=
    Φ.injective hpowL
  have hdeg : ((RatFunc.X : RatFunc K) ^ r.num * g ^ r.den).intDegree =
      (RatFunc.C (d₀ ^ r.den)).intDegree :=
    congr_arg RatFunc.intDegree hrat
  rw [RatFunc.intDegree_mul (zpow_ne_zero r.num RatFunc.X_ne_zero) (pow_ne_zero r.den hg),
    RatFunc.intDegree_X_zpow, RatFunc.intDegree_pow_of_ne_zero hg, RatFunc.intDegree_C] at hdeg
  have hdvdZ : (r.den : ℤ) ∣ r.num := ⟨-g.intDegree, by linarith⟩
  have hdvdN : r.den ∣ r.num.natAbs := Int.ofNat_dvd_left.mp hdvdZ
  have hden1 : r.den = 1 := r.reduced.symm.eq_one_of_dvd hdvdN
  have hmem : r.num ∈ RatFunc.exceptionalExponents g := by
    refine ⟨d₀, ?_⟩
    simpa [hden1] using hrat
  exact hr r.num hmem (Rat.intCast_num_of_den_eq_one hden1)

end PrivateFieldCore

/-! ### Algebraic closure bridges and rational function evaluation on `ℂ` and `ℝ` -/

namespace Complex

/-- A complex number `z : ℂ` is algebraic over `ℚ` if and only if it is algebraic over the field
`algebraicClosure ℚ ℂ` of algebraic numbers in `ℂ`. -/
theorem isAlgebraic_rat_iff_algebraicClosure {z : ℂ} :
    IsAlgebraic ℚ z ↔ IsAlgebraic (algebraicClosure ℚ ℂ) z :=
  Algebra.IsAlgebraic.isAlgebraic_iff ℚ (algebraicClosure ℚ ℂ)

/-- A complex number `z : ℂ` is transcendental over `ℚ` if and only if it is transcendental over the
field `algebraicClosure ℚ ℂ` of algebraic numbers in `ℂ`. -/
theorem transcendental_rat_iff_algebraicClosure {z : ℂ} :
    Transcendental ℚ z ↔ Transcendental (algebraicClosure ℚ ℂ) z :=
  Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ ℂ)

/-- Evaluate a rational function `g : RatFunc (algebraicClosure ℚ ℂ)` with complex algebraic
coefficients at a point `t : ℂ`. -/
def evalAlgRatFunc (g : RatFunc (algebraicClosure ℚ ℂ)) (t : ℂ) : ℂ :=
  RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g

/-- Definitional unfolding of `Complex.evalAlgRatFunc`. -/
theorem evalAlgRatFunc_def (g : RatFunc (algebraicClosure ℚ ℂ)) (t : ℂ) :
    evalAlgRatFunc g t = RatFunc.eval (algebraMap (algebraicClosure ℚ ℂ) ℂ) t g := by
  rfl

/-- Evaluating `(0 : RatFunc (algebraicClosure ℚ ℂ))` at `t : ℂ` yields `0`. -/
@[simp, grind =]
theorem evalAlgRatFunc_zero (t : ℂ) : evalAlgRatFunc 0 t = 0 := by
  exact RatFunc.eval_zero _ t

/-- Evaluating `(1 : RatFunc (algebraicClosure ℚ ℂ))` at `t : ℂ` yields `1`. -/
@[simp, grind =]
theorem evalAlgRatFunc_one (t : ℂ) : evalAlgRatFunc 1 t = 1 := by
  exact RatFunc.eval_one _ t

/-- Evaluating a constant rational function `RatFunc.C c` at `t : ℂ` yields `(c : ℂ)`. -/
@[simp, grind =]
theorem evalAlgRatFunc_C (c : algebraicClosure ℚ ℂ) (t : ℂ) :
    evalAlgRatFunc (RatFunc.C c) t = (c : ℂ) := by
  exact RatFunc.eval_C _ t

/-- Evaluating the indeterminate `RatFunc.X` at `t : ℂ` yields `t`. -/
@[simp, grind =]
theorem evalAlgRatFunc_X (t : ℂ) : evalAlgRatFunc RatFunc.X t = t := by
  exact RatFunc.eval_X _ t

/-- Evaluating a polynomial coerced to `RatFunc (algebraicClosure ℚ ℂ)` at `t : ℂ` agrees with
`Polynomial.aeval t p`. -/
@[simp]
theorem evalAlgRatFunc_algebraMap_polynomial (p : Polynomial (algebraicClosure ℚ ℂ)) (t : ℂ) :
    evalAlgRatFunc (algebraMap _ _ p) t = Polynomial.aeval t p := by
  rw [evalAlgRatFunc_def, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.aeval_def]

/-- Evaluating a rational function `g : RatFunc ℚ` mapped into `RatFunc (algebraicClosure ℚ ℂ)` at
`t : ℂ` agrees with `RatFunc.eval (algebraMap ℚ ℂ) t g`. -/
@[simp]
theorem evalAlgRatFunc_map_rat (g : RatFunc ℚ) (t : ℂ)
    (hf : ℚ[X]⁰ ≤ (algebraicClosure ℚ ℂ)[X]⁰.comap
      (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℂ))) :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective)) :
    evalAlgRatFunc
        (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℂ))) hf g) t =
      RatFunc.eval (algebraMap ℚ ℂ) t g := by
  rw [evalAlgRatFunc_def, RatFunc.eval_mapRingHom, ← IsScalarTower.algebraMap_eq]

section HomomorphismAtTranscendental

private lemma evalAlgRatFunc_eq_hom {t : ℂ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc g t = transcendentalEvalHom ht.algebraicClosure g := by
  exact eval_eq_transcendentalEvalHom ht.algebraicClosure g

/-- At a complex number `t` transcendental over `ℚ`, `Complex.evalAlgRatFunc g t = 0` holds if and
only if `g = 0`. -/
theorem evalAlgRatFunc_eq_zero_iff {t : ℂ} (ht : Transcendental ℚ t)
    {g : RatFunc (algebraicClosure ℚ ℂ)} :
    evalAlgRatFunc g t = 0 ↔ g = 0 := by
  rw [evalAlgRatFunc_eq_hom ht, map_eq_zero]

/-- At a complex number `t` transcendental over `ℚ`, every nonzero algebraic-coefficient rational
function evaluates to a nonzero value. -/
theorem evalAlgRatFunc_ne_zero {t : ℂ} (ht : Transcendental ℚ t)
    {g : RatFunc (algebraicClosure ℚ ℂ)} (hg : g ≠ 0) :
    evalAlgRatFunc g t ≠ 0 :=
  mt (evalAlgRatFunc_eq_zero_iff ht).mp hg

/-- Addition homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_add {t : ℂ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (f + g) t = evalAlgRatFunc f t + evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_add]

/-- Subtraction homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over
`ℚ`. -/
theorem evalAlgRatFunc_sub {t : ℂ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (f - g) t = evalAlgRatFunc f t - evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_sub]

/-- Negation homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_neg {t : ℂ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (-g) t = -evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_neg]

/-- Multiplication homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over
`ℚ`. -/
theorem evalAlgRatFunc_mul {t : ℂ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (f * g) t = evalAlgRatFunc f t * evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_mul]

/-- Multiplicative inverse law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_inv {t : ℂ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc g⁻¹ t = (evalAlgRatFunc g t)⁻¹ := by
  simp only [evalAlgRatFunc_eq_hom ht, map_inv₀]

/-- Division homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_div {t : ℂ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (f / g) t = evalAlgRatFunc f t / evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_div₀]

/-- Natural power law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_pow {t : ℂ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℂ)) (n : ℕ) :
    evalAlgRatFunc (g ^ n) t = evalAlgRatFunc g t ^ n := by
  simp only [evalAlgRatFunc_eq_hom ht, map_pow]

/-- Integer power law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_zpow {t : ℂ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℂ)) (n : ℤ) :
    evalAlgRatFunc (g ^ n) t = evalAlgRatFunc g t ^ n := by
  simp only [evalAlgRatFunc_eq_hom ht, map_zpow₀]

/-- Finite sum homomorphism law for `Complex.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_sum {ι : Type*} {t : ℂ} (ht : Transcendental ℚ t) (s : Finset ι)
    (f : ι → RatFunc (algebraicClosure ℚ ℂ)) :
    evalAlgRatFunc (∑ i ∈ s, f i) t = ∑ i ∈ s, evalAlgRatFunc (f i) t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_sum]

end HomomorphismAtTranscendental

/-! ### Haddad's transcendence criterion over `ℂ` -/

/-- **Haddad's transcendence criterion** (arbitrary root branch form over `ℂ`): if `g ≠ 0` is a
rational function with algebraic coefficients, `r : ℚ` does not belong to the exceptional integer
set `RatFunc.exceptionalExponents g`, `t : ℂ` is transcendental over `ℚ`, and `w : ℂ` satisfies
`w ^ r.den = t ^ r.num`, then `w * Complex.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_mul_evalAlgRatFunc_of_pow_eq
    {g : RatFunc (algebraicClosure ℚ ℂ)} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) {t w : ℂ}
    (ht : Transcendental ℚ t) (hw : w ^ r.den = t ^ r.num) :
    Transcendental ℚ (w * evalAlgRatFunc g t) := by
  intro hd_alg
  exact not_exists_algebraMap_eq_mul_eval_of_pow_eq hg hr ht.algebraicClosure hw
    ⟨w * evalAlgRatFunc g t, hd_alg.isIntegral⟩ rfl

/-- **Haddad's transcendence criterion** (principal complex power form): if `g ≠ 0` is a rational
function with algebraic coefficients, `r : ℚ` avoids `RatFunc.exceptionalExponents g`, and
`t : ℂ` is transcendental over `ℚ`, then `t ^ (r : ℂ) * Complex.evalAlgRatFunc g t` is
transcendental over `ℚ`. -/
theorem transcendental_cpow_mul_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℂ)} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) {t : ℂ}
    (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ (r : ℂ) * evalAlgRatFunc g t) := by
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hw : (t ^ (r : ℂ)) ^ r.den = t ^ r.num := by
    rw [Complex.cpow_def_of_ne_zero ht0, ← Complex.exp_nat_mul]
    have hrat : (r.den : ℂ) * (r : ℂ) = (r.num : ℂ) := by exact_mod_cast r.den_mul_eq_num
    have hexp_arg : (r.den : ℂ) * (Complex.log t * (r : ℂ)) = (r.num : ℂ) * Complex.log t := by
      calc
        (r.den : ℂ) * (Complex.log t * (r : ℂ)) = ((r.den : ℂ) * (r : ℂ)) * Complex.log t := by
          ring
        _ = (r.num : ℂ) * Complex.log t := by rw [hrat]
    rw [hexp_arg, Complex.exp_int_mul, Complex.exp_log ht0]
  exact transcendental_mul_evalAlgRatFunc_of_pow_eq hg hr ht hw

/-- **Haddad's transcendence criterion** for integer exponents over `ℂ` (requiring no separate
`g ≠ 0` hypothesis): if `n ∉ RatFunc.exceptionalExponents g` and `t : ℂ` is transcendental over
`ℚ`, then `t ^ n * Complex.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_zpow_mul_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℂ)} {n : ℤ}
    (hn : n ∉ RatFunc.exceptionalExponents g) {t : ℂ} (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ n * evalAlgRatFunc g t) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  refine transcendental_mul_evalAlgRatFunc_of_pow_eq (r := (n : ℚ)) hg ?_ ht (by simp)
  intro m hm hmn
  exact hn ((Int.cast_injective hmn) ▸ hm)

/-- **Haddad's transcendence criterion** at `r = 0` over `ℂ` (requiring no separate `g ≠ 0`
hypothesis): if `g` is a non-constant rational function with algebraic coefficients
(`0 ∉ RatFunc.exceptionalExponents g`) and `t : ℂ` is transcendental over `ℚ`, then
`Complex.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℂ)} (h0 : 0 ∉ RatFunc.exceptionalExponents g) {t : ℂ}
    (ht : Transcendental ℚ t) :
    Transcendental ℚ (evalAlgRatFunc g t) := by
  simpa using transcendental_zpow_mul_evalAlgRatFunc h0 ht

/-! ### Hermite–Lindemann recall for $t e^{-t}$ over `ℂ` -/

/-- If `t : ℂ` is a nonzero algebraic number over `ℚ`, then `t * Complex.exp (-t)` is
transcendental over `ℚ`. -/
theorem transcendental_mul_exp_neg_of_isAlgebraic {t : ℂ} (ht_alg : IsAlgebraic ℚ t)
    (ht0 : t ≠ 0) : Transcendental ℚ (t * Complex.exp (-t)) := by
  intro hx_alg
  have hexp_alg : IsAlgebraic ℚ (Complex.exp (-t)) := by
    have hmul : t⁻¹ * (t * Complex.exp (-t)) = Complex.exp (-t) := inv_mul_cancel_left₀ ht0 _
    exact hmul ▸ ht_alg.inv.mul hx_alg
  exact TauCeti.transcendental_rat_of_mem_algebraicLogs (neg_ne_zero.mpr ht0)
    (TauCeti.mem_algebraicLogs.mpr hexp_alg) ht_alg.neg

/-- Contrapositive Hermite–Lindemann criterion over `ℂ`: if `t * Complex.exp (-t)` is a nonzero
algebraic number over `ℚ`, then `t` is transcendental over `ℚ`. -/
theorem transcendental_of_mul_exp_neg_isAlgebraic {t : ℂ}
    (hx_alg : IsAlgebraic ℚ (t * Complex.exp (-t))) (hx0 : t * Complex.exp (-t) ≠ 0) :
    Transcendental ℚ t :=
  fun ht_alg ↦ transcendental_mul_exp_neg_of_isAlgebraic ht_alg (left_ne_zero_of_mul hx0) hx_alg

/-! ### Boundary counterexample at `g = 0`, `r = 1 / 2` over `ℂ` -/

/-- Boundary counterexample over `ℂ` showing that `g ≠ 0` cannot be omitted in
`Complex.transcendental_cpow_mul_evalAlgRatFunc`: for `g = 0`, `r = 1 / 2`, and `t = exp 1`, we
have `t ≠ 0`, `Transcendental ℚ t`, and `r ∉ E(g)` (since `E(0) = ℤ` while `1 / 2 ∉ ℤ`), yet
`t ^ (r : ℂ) * Complex.evalAlgRatFunc g t = 0` is algebraic over `ℚ`. -/
theorem not_transcendental_cpow_mul_evalAlgRatFunc_zero_half :
    let g : RatFunc (algebraicClosure ℚ ℂ) := 0
    let r : ℚ := 1 / 2
    let t : ℂ := Complex.exp 1
    t ≠ 0 ∧ Transcendental ℚ t ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
      IsAlgebraic ℚ (t ^ (r : ℂ) * evalAlgRatFunc g t) ∧
      ¬ Transcendental ℚ (t ^ (r : ℂ) * evalAlgRatFunc g t) := by
  dsimp only
  refine ⟨Complex.exp_ne_zero 1, ?_, ?_, ?_, ?_⟩
  · simpa using Complex.transcendental_rat_exp_ratCast (q := 1) one_ne_zero
  · intro n _ hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
      push_cast
      linarith
    have h2Z : 2 * n = 1 := Int.cast_injective h2
    omega
  · simp [isAlgebraic_zero]
  · simp [Transcendental, isAlgebraic_zero]

/-- **Positive non-degenerate joint-hypothesis witness for Haddad's complex transcendence
criterion** at $g(s) = s$, $r = 1 / 2$, and $t = e$. -/
theorem exists_transcendental_cpow_mul_evalAlgRatFunc :
    let g : RatFunc (algebraicClosure ℚ ℂ) := RatFunc.X
    let r : ℚ := 1 / 2
    let t : ℂ := Complex.exp 1
    g ≠ 0 ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
      Transcendental ℚ t ∧ Transcendental ℚ (t ^ (r : ℂ) * evalAlgRatFunc g t) := by
  dsimp only
  have hg : (RatFunc.X : RatFunc (algebraicClosure ℚ ℂ)) ≠ 0 := RatFunc.X_ne_zero
  have hr :
      ∀ n ∈ RatFunc.exceptionalExponents (RatFunc.X : RatFunc (algebraicClosure ℚ ℂ)),
        (n : ℚ) ≠ (1 / 2 : ℚ) := by
    have hexp :
        RatFunc.exceptionalExponents (RatFunc.X : RatFunc (algebraicClosure ℚ ℂ)) =
          {(-1 : ℤ)} := by
      simpa using
        RatFunc.exceptionalExponents_C_mul_zpow (K := algebraicClosure ℚ ℂ) one_ne_zero (-1)
    intro n hn
    rw [hexp, Set.mem_singleton_iff] at hn
    subst hn
    norm_num
  have ht : Transcendental ℚ (Complex.exp 1) := by
    simpa using Complex.transcendental_rat_exp_ratCast (q := 1) one_ne_zero
  exact ⟨hg, hr, ht, transcendental_cpow_mul_evalAlgRatFunc hg hr ht⟩

end Complex

namespace Real

/-- A real number `x : ℝ` is algebraic over `ℚ` if and only if it is algebraic over the field
`algebraicClosure ℚ ℝ` of real algebraic numbers. -/
theorem isAlgebraic_rat_iff_algebraicClosure {x : ℝ} :
    IsAlgebraic ℚ x ↔ IsAlgebraic (algebraicClosure ℚ ℝ) x :=
  Algebra.IsAlgebraic.isAlgebraic_iff ℚ (algebraicClosure ℚ ℝ)

/-- A real number `x : ℝ` is transcendental over `ℚ` if and only if it is transcendental over the
field `algebraicClosure ℚ ℝ` of real algebraic numbers. -/
theorem transcendental_rat_iff_algebraicClosure {x : ℝ} :
    Transcendental ℚ x ↔ Transcendental (algebraicClosure ℚ ℝ) x :=
  Algebra.IsAlgebraic.transcendental_iff ℚ (algebraicClosure ℚ ℝ)

/-- Evaluate a rational function `g : RatFunc (algebraicClosure ℚ ℝ)` with real algebraic
coefficients at a point `t : ℝ`. -/
def evalAlgRatFunc (g : RatFunc (algebraicClosure ℚ ℝ)) (t : ℝ) : ℝ :=
  RatFunc.eval (algebraMap (algebraicClosure ℚ ℝ) ℝ) t g

/-- Definitional unfolding of `Real.evalAlgRatFunc`. -/
theorem evalAlgRatFunc_def (g : RatFunc (algebraicClosure ℚ ℝ)) (t : ℝ) :
    evalAlgRatFunc g t = RatFunc.eval (algebraMap (algebraicClosure ℚ ℝ) ℝ) t g := by
  rfl

/-- Evaluating `(0 : RatFunc (algebraicClosure ℚ ℝ))` at `t : ℝ` yields `0`. -/
@[simp, grind =]
theorem evalAlgRatFunc_zero (t : ℝ) : evalAlgRatFunc 0 t = 0 := by
  exact RatFunc.eval_zero _ t

/-- Evaluating `(1 : RatFunc (algebraicClosure ℚ ℝ))` at `t : ℝ` yields `1`. -/
@[simp, grind =]
theorem evalAlgRatFunc_one (t : ℝ) : evalAlgRatFunc 1 t = 1 := by
  exact RatFunc.eval_one _ t

/-- Evaluating a constant rational function `RatFunc.C c` at `t : ℝ` yields `(c : ℝ)`. -/
@[simp, grind =]
theorem evalAlgRatFunc_C (c : algebraicClosure ℚ ℝ) (t : ℝ) :
    evalAlgRatFunc (RatFunc.C c) t = (c : ℝ) := by
  exact RatFunc.eval_C _ t

/-- Evaluating the indeterminate `RatFunc.X` at `t : ℝ` yields `t`. -/
@[simp, grind =]
theorem evalAlgRatFunc_X (t : ℝ) : evalAlgRatFunc RatFunc.X t = t := by
  exact RatFunc.eval_X _ t

/-- Evaluating a polynomial coerced to `RatFunc (algebraicClosure ℚ ℝ)` at `t : ℝ` agrees with
`Polynomial.aeval t p`. -/
@[simp]
theorem evalAlgRatFunc_algebraMap_polynomial (p : Polynomial (algebraicClosure ℚ ℝ)) (t : ℝ) :
    evalAlgRatFunc (algebraMap _ _ p) t = Polynomial.aeval t p := by
  rw [evalAlgRatFunc_def, RatFunc.eval_algebraMap, Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.aeval_def]

/-- Evaluating a rational function `g : RatFunc ℚ` mapped into `RatFunc (algebraicClosure ℚ ℝ)` at
`t : ℝ` agrees with `RatFunc.eval (algebraMap ℚ ℝ) t g`. -/
@[simp]
theorem evalAlgRatFunc_map_rat (g : RatFunc ℚ) (t : ℝ)
    (hf : ℚ[X]⁰ ≤ (algebraicClosure ℚ ℝ)[X]⁰.comap
      (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℝ))) :=
      nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ (algebraicClosure ℚ ℝ)).injective)) :
    evalAlgRatFunc
        (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ (algebraicClosure ℚ ℝ))) hf g) t =
      RatFunc.eval (algebraMap ℚ ℝ) t g := by
  rw [evalAlgRatFunc_def, RatFunc.eval_mapRingHom, ← IsScalarTower.algebraMap_eq]

section HomomorphismAtTranscendental

private lemma evalAlgRatFunc_eq_hom {t : ℝ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc g t = transcendentalEvalHom ht.algebraicClosure g := by
  exact eval_eq_transcendentalEvalHom ht.algebraicClosure g

/-- At a real number `t` transcendental over `ℚ`, `Real.evalAlgRatFunc g t = 0` holds if and only
if `g = 0`. -/
theorem evalAlgRatFunc_eq_zero_iff {t : ℝ} (ht : Transcendental ℚ t)
    {g : RatFunc (algebraicClosure ℚ ℝ)} :
    evalAlgRatFunc g t = 0 ↔ g = 0 := by
  rw [evalAlgRatFunc_eq_hom ht, map_eq_zero]

/-- At a real number `t` transcendental over `ℚ`, every nonzero real algebraic-coefficient rational
function evaluates to a nonzero value. -/
theorem evalAlgRatFunc_ne_zero {t : ℝ} (ht : Transcendental ℚ t)
    {g : RatFunc (algebraicClosure ℚ ℝ)} (hg : g ≠ 0) :
    evalAlgRatFunc g t ≠ 0 :=
  mt (evalAlgRatFunc_eq_zero_iff ht).mp hg

/-- Addition homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_add {t : ℝ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (f + g) t = evalAlgRatFunc f t + evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_add]

/-- Subtraction homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`.
-/
theorem evalAlgRatFunc_sub {t : ℝ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (f - g) t = evalAlgRatFunc f t - evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_sub]

/-- Negation homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_neg {t : ℝ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (-g) t = -evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_neg]

/-- Multiplication homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over
`ℚ`. -/
theorem evalAlgRatFunc_mul {t : ℝ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (f * g) t = evalAlgRatFunc f t * evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_mul]

/-- Multiplicative inverse law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_inv {t : ℝ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc g⁻¹ t = (evalAlgRatFunc g t)⁻¹ := by
  simp only [evalAlgRatFunc_eq_hom ht, map_inv₀]

/-- Division homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_div {t : ℝ} (ht : Transcendental ℚ t)
    (f g : RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (f / g) t = evalAlgRatFunc f t / evalAlgRatFunc g t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_div₀]

/-- Natural power law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_pow {t : ℝ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℝ)) (n : ℕ) :
    evalAlgRatFunc (g ^ n) t = evalAlgRatFunc g t ^ n := by
  simp only [evalAlgRatFunc_eq_hom ht, map_pow]

/-- Integer power law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_zpow {t : ℝ} (ht : Transcendental ℚ t)
    (g : RatFunc (algebraicClosure ℚ ℝ)) (n : ℤ) :
    evalAlgRatFunc (g ^ n) t = evalAlgRatFunc g t ^ n := by
  simp only [evalAlgRatFunc_eq_hom ht, map_zpow₀]

/-- Finite sum homomorphism law for `Real.evalAlgRatFunc` at a point `t` transcendental over `ℚ`. -/
theorem evalAlgRatFunc_sum {ι : Type*} {t : ℝ} (ht : Transcendental ℚ t) (s : Finset ι)
    (f : ι → RatFunc (algebraicClosure ℚ ℝ)) :
    evalAlgRatFunc (∑ i ∈ s, f i) t = ∑ i ∈ s, evalAlgRatFunc (f i) t := by
  simp only [evalAlgRatFunc_eq_hom ht, map_sum]

end HomomorphismAtTranscendental

/-! ### Haddad's transcendence criterion over `ℝ` -/

/-- **Haddad's transcendence criterion** (real root form): if `g ≠ 0` is a rational function with
real algebraic coefficients, `r : ℚ` does not belong to `RatFunc.exceptionalExponents g`, `t : ℝ` is
transcendental over `ℚ`, and `w : ℝ` satisfies `w ^ r.den = t ^ r.num`, then
`w * Real.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_mul_evalAlgRatFunc_of_pow_eq
    {g : RatFunc (algebraicClosure ℚ ℝ)} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) {t w : ℝ}
    (ht : Transcendental ℚ t) (hw : w ^ r.den = t ^ r.num) :
    Transcendental ℚ (w * evalAlgRatFunc g t) := by
  intro hd_alg
  exact not_exists_algebraMap_eq_mul_eval_of_pow_eq hg hr ht.algebraicClosure hw
    ⟨w * evalAlgRatFunc g t, hd_alg.isIntegral⟩ rfl

/-- **Haddad's transcendence criterion** (positive real power form): if `g ≠ 0` is a rational
function with real algebraic coefficients, `r : ℚ` avoids `RatFunc.exceptionalExponents g`,
and `t : ℝ` satisfies `0 < t` and `Transcendental ℚ t`, then
`t ^ (r : ℝ) * Real.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_rpow_mul_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℝ)} (hg : g ≠ 0) {r : ℚ}
    (hr : ∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) {t : ℝ}
    (ht_pos : 0 < t) (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ (r : ℝ) * evalAlgRatFunc g t) := by
  have hw : (t ^ (r : ℝ)) ^ r.den = t ^ r.num := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    have hrat : (r : ℝ) * (r.den : ℝ) = (r.num : ℝ) := by
      rw [mul_comm]
      exact_mod_cast r.den_mul_eq_num
    rw [hrat, Real.rpow_intCast]
  exact transcendental_mul_evalAlgRatFunc_of_pow_eq hg hr ht hw

/-- **Haddad's transcendence criterion** for integer exponents over `ℝ` (requiring neither `g ≠ 0`
nor `0 < t`): if `n ∉ RatFunc.exceptionalExponents g` and `t : ℝ` is transcendental over `ℚ`, then
`t ^ n * Real.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_zpow_mul_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℝ)} {n : ℤ}
    (hn : n ∉ RatFunc.exceptionalExponents g) {t : ℝ} (ht : Transcendental ℚ t) :
    Transcendental ℚ (t ^ n * evalAlgRatFunc g t) := by
  have hg : g ≠ 0 := by
    rintro rfl
    exact hn (by simp)
  refine transcendental_mul_evalAlgRatFunc_of_pow_eq (r := (n : ℚ)) hg ?_ ht (by simp)
  intro m hm hmn
  exact hn ((Int.cast_injective hmn) ▸ hm)

/-- **Haddad's transcendence criterion** at `r = 0` over `ℝ` (requiring neither `g ≠ 0` nor
`0 < t`): if `g` is a non-constant rational function with real algebraic coefficients
(`0 ∉ RatFunc.exceptionalExponents g`) and `t : ℝ` is transcendental over `ℚ`, then
`Real.evalAlgRatFunc g t` is transcendental over `ℚ`. -/
theorem transcendental_evalAlgRatFunc
    {g : RatFunc (algebraicClosure ℚ ℝ)} (h0 : 0 ∉ RatFunc.exceptionalExponents g) {t : ℝ}
    (ht : Transcendental ℚ t) :
    Transcendental ℚ (evalAlgRatFunc g t) := by
  simpa using transcendental_zpow_mul_evalAlgRatFunc h0 ht

/-! ### Hermite–Lindemann recall for $t e^{-t}$ over `ℝ` -/

/-- If `t : ℝ` is a nonzero real algebraic number over `ℚ`, then `t * Real.exp (-t)` is
transcendental over `ℚ`. -/
theorem transcendental_mul_exp_neg_of_isAlgebraic {t : ℝ} (ht_alg : IsAlgebraic ℚ t)
    (ht0 : t ≠ 0) : Transcendental ℚ (t * Real.exp (-t)) := by
  intro hx_alg
  have hxC : IsAlgebraic ℚ ((t : ℂ) * Complex.exp (-(t : ℂ))) := by
    have hcast : ((t * Real.exp (-t) : ℝ) : ℂ) = (t : ℂ) * Complex.exp (-(t : ℂ)) := by
      simp [Complex.ofReal_exp]
    exact hcast ▸ hx_alg.algebraMap (A := ℂ)
  exact Complex.transcendental_mul_exp_neg_of_isAlgebraic (ht_alg.algebraMap (A := ℂ))
    (Complex.ofReal_ne_zero.mpr ht0) hxC

/-- Contrapositive Hermite–Lindemann criterion over `ℝ`: if `t * Real.exp (-t)` is a nonzero
algebraic number over `ℚ`, then `t` is transcendental over `ℚ`. -/
theorem transcendental_of_mul_exp_neg_isAlgebraic {t : ℝ}
    (hx_alg : IsAlgebraic ℚ (t * Real.exp (-t))) (hx0 : t * Real.exp (-t) ≠ 0) :
    Transcendental ℚ t :=
  fun ht_alg ↦ transcendental_mul_exp_neg_of_isAlgebraic ht_alg (left_ne_zero_of_mul hx0) hx_alg

/-! ### Boundary counterexample at `g = 0`, `r = 1 / 2` over `ℝ` -/

/-- Boundary counterexample over `ℝ` showing that `g ≠ 0` cannot be omitted in
`Real.transcendental_rpow_mul_evalAlgRatFunc`: for `g = 0`, `r = 1 / 2`, and `t = Real.exp 1`, we
have `0 < t`, `Transcendental ℚ t`, and `r ∉ E(g)` (since `E(0) = ℤ` while `1 / 2 ∉ ℤ`), yet
`t ^ (r : ℝ) * Real.evalAlgRatFunc g t = 0` is algebraic over `ℚ`. -/
theorem not_transcendental_rpow_mul_evalAlgRatFunc_zero_half :
    let g : RatFunc (algebraicClosure ℚ ℝ) := 0
    let r : ℚ := 1 / 2
    let t : ℝ := Real.exp 1
    0 < t ∧ Transcendental ℚ t ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
      IsAlgebraic ℚ (t ^ (r : ℝ) * evalAlgRatFunc g t) ∧
      ¬ Transcendental ℚ (t ^ (r : ℝ) * evalAlgRatFunc g t) := by
  dsimp only
  refine ⟨Real.exp_pos 1, ?_, ?_, ?_, ?_⟩
  · simpa using Real.transcendental_rat_exp_ratCast (q := 1) one_ne_zero
  · intro n _ hn
    have h2 : ((2 * n : ℤ) : ℚ) = 1 := by
      push_cast
      linarith
    have h2Z : 2 * n = 1 := Int.cast_injective h2
    omega
  · simp [isAlgebraic_zero]
  · simp [Transcendental, isAlgebraic_zero]

/-- **Positive non-degenerate joint-hypothesis witness for Haddad's real transcendence
criterion** at $g(s) = s$, $r = 1 / 2$, and $t = e$. -/
theorem exists_transcendental_rpow_mul_evalAlgRatFunc :
    let g : RatFunc (algebraicClosure ℚ ℝ) := RatFunc.X
    let r : ℚ := 1 / 2
    let t : ℝ := Real.exp 1
    g ≠ 0 ∧ (∀ n ∈ RatFunc.exceptionalExponents g, (n : ℚ) ≠ r) ∧
      0 < t ∧ Transcendental ℚ t ∧
      Transcendental ℚ (t ^ (r : ℝ) * evalAlgRatFunc g t) := by
  dsimp only
  have hg : (RatFunc.X : RatFunc (algebraicClosure ℚ ℝ)) ≠ 0 := RatFunc.X_ne_zero
  have hr :
      ∀ n ∈ RatFunc.exceptionalExponents (RatFunc.X : RatFunc (algebraicClosure ℚ ℝ)),
        (n : ℚ) ≠ (1 / 2 : ℚ) := by
    have hexp :
        RatFunc.exceptionalExponents (RatFunc.X : RatFunc (algebraicClosure ℚ ℝ)) =
          {(-1 : ℤ)} := by
      simpa using
        RatFunc.exceptionalExponents_C_mul_zpow (K := algebraicClosure ℚ ℝ) one_ne_zero (-1)
    intro n hn
    rw [hexp, Set.mem_singleton_iff] at hn
    subst hn
    norm_num
  have ht_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have ht : Transcendental ℚ (Real.exp 1) := by
    simpa using Real.transcendental_rat_exp_ratCast (q := 1) one_ne_zero
  exact ⟨hg, hr, ht_pos, ht, transcendental_rpow_mul_evalAlgRatFunc hg hr ht_pos ht⟩

end Real

end

end Papers.arxiv_2103_13307
