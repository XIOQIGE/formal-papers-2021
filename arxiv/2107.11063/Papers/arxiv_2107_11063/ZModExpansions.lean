module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhard Aichinger, Bernardo Rossi, "On the
   number of universal algebraic geometries", arXiv:2107.11063,
   https://arxiv.org/abs/2107.11063. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Algebra.Universal.Clone.AlgebraicGeometry
public import PaperLib.Algebra.Universal.Clone.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Algebra.Universal.Clone.FinitelyRelated
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Countably Many Algebraically Inequivalent Constantive Expansions of $\mathbb{Z}_{np^2}$

This module formalizes Sections 2 and 3 of Erhard Aichinger and Bernardo Rossi, *On the number of
universal algebraic geometries* (`arXiv:2107.11063`):

1. **Algebraic closure via function separation** (`mem_algClosure_iff_restrict`): an element
   $\mathbf{a} \in A^n$ belongs to $\mathrm{V}_{\mathcal{C}}(X)$ if and only if every pair of
   $n$-ary operations in $\mathcal{C}$ agreeing on $X$ also agrees at $\mathbf{a}$.
2. **Absorbing polynomial operations on expanded groups** (`IsAbsorbingOp`, `zmodProdOp`,
   `ExpandedGroupFunc`, `expandedGroupLang`, `zmodExpandedStructure`, `zmodExpandedClone`,
   `addMagma_polyClone_le_zmodExpandedClone`, `absorbing_eq_zero_of_mem_zmodExpandedClone`): for
   $d \ge 2$ and $k \ge d + 1$, every absorbing $k$-ary polynomial operation of the expanded
   group $\mathbf{A}_d = (\mathbb{Z}_{np^2}; +, -, 0, f_d)$ with
   $f_d(x_1, \dots, x_d) = np \prod_{j=1}^d x_j$ is identically zero.
3. **Countably many algebraically inequivalent expansions of $(\mathbb{Z}_{np^2}, +)$**
   (`zmodExpandedClone_not_algEquiv`, `ZModExpansionQuot`, `card_zModExpansionQuot_eq_aleph0`):
   for every prime $p$ and $n \ge 1$, the clones $\mathrm{Pol}(\mathbf{A}_d)$ ($d \ge 2$) are
   pairwise algebraically inequivalent, and there are exactly $\aleph_0$ algebraically
   inequivalent clones on $\mathbb{Z}_{np^2}$ containing $\mathrm{Pol}(\mathbb{Z}_{np^2}, +)$.

## Main declarations

- `mem_algClosure_iff_restrict`
- `IsAbsorbingOp`, `isAbsorbingOp_def`, `isAbsorbingOp_iff`
- `zmodProdOp`, `zmodProdOp_def`, `zmodProdOp_apply`
- `ExpandedGroupFunc`, `expandedGroupLang`, `expandedGroupLang_def`, `zmodExpandedStructure`
- `zmodExpandedClone`, `zmodExpandedClone_def`, `addMagma_polyClone_le_zmodExpandedClone`
- `absorbing_eq_zero_of_mem_zmodExpandedClone`
- `zmodExpandedClone_not_algEquiv`, `ZModExpansionQuot`, `zModExpansionQuot_def`,
  `card_zModExpansionQuot_eq_aleph0`
- `zmodExpandedClone_isConstantive`, `zmodExpandedClone_isMalcev`,
  `not_algEquiv_zmodExpandedClone_four`

## Source correspondence

Formalized from
`On_The_Number_Of_Universal_Algebraic_Geometries.tex`
(`arXiv:2107.11063`):
- Section 2 (``),
  Lemma ``:
  `mem_algClosure_iff_restrict`.
- Section 3 (``), absorbing operations: `IsAbsorbingOp`, `isAbsorbingOp_def`,
  `isAbsorbingOp_iff`.
- Section 3 (``), Lemma ``: `zmodProdOp`,
  `zmodProdOp_def`, `zmodProdOp_apply`, `ExpandedGroupFunc`, `expandedGroupLang`,
  `expandedGroupLang_def`, `zmodExpandedStructure`, `zmodExpandedClone`, `zmodExpandedClone_def`,
  `addMagma_polyClone_le_zmodExpandedClone`, `absorbing_eq_zero_of_mem_zmodExpandedClone`.
- Section 3 (``), Theorem ``:
  `zmodExpandedClone_not_algEquiv`, `ZModExpansionQuot`, `zModExpansionQuot_def`,
  `card_zModExpansionQuot_eq_aleph0`, together with the $\mathbb{Z}_4$ ($n = 1, p = 2$)
  benchmark `not_algEquiv_zmodExpandedClone_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2107_11063

open PaperLib

universe u

section AlgebraicClosureCharacterization

/-- Point-separation characterization of the algebraic closure operator
$\mathrm{V}_{\mathcal{C}}(X)$: a tuple `a : Fin n → A` lies in `C.algClosure X` if and only if
every pair of `n`-ary operations in `C` that agree on `X` also agree at `a`. -/
theorem mem_algClosure_iff_restrict {A : Type u} (C : Clone A) (n : ℕ) (X : Set (Fin n → A))
    (a : Fin n → A) :
    a ∈ C.algClosure X ↔ ∀ f ∈ C.ops n, ∀ g ∈ C.ops n, Set.EqOn f g X → f a = g a :=
  Clone.mem_algClosure_iff

end AlgebraicClosureCharacterization

section ExpandedZModDefinitions

/-- An `n`-ary operation `f : (Fin n → A) → A` on a pointed type `A` is *absorbing* if `f x = 0`
whenever at least one coordinate of `x` equals `0`. -/
def IsAbsorbingOp {A : Type u} [Zero A] {n : ℕ} (f : (Fin n → A) → A) : Prop :=
  ∀ x : Fin n → A, (∃ i : Fin n, x i = 0) → f x = 0

/-- Definitional unfolding of `IsAbsorbingOp`. -/
lemma isAbsorbingOp_def {A : Type u} [Zero A] {n : ℕ} (f : (Fin n → A) → A) :
    IsAbsorbingOp f = ∀ x : Fin n → A, (∃ i : Fin n, x i = 0) → f x = 0 :=
  rfl

/-- Characterization of `IsAbsorbingOp`. -/
@[simp, grind =]
lemma isAbsorbingOp_iff {A : Type u} [Zero A] {n : ℕ} {f : (Fin n → A) → A} :
    IsAbsorbingOp f ↔ ∀ x : Fin n → A, (∃ i : Fin n, x i = 0) → f x = 0 :=
  Iff.rfl

/-- The `d`-ary product operation $f_d(x_1, \dots, x_d) = np \prod_{j=1}^d x_j$ on
$\mathbb{Z}_{np^2}$. -/
def zmodProdOp (n p d : ℕ) (x : Fin d → ZMod (n * p ^ 2)) : ZMod (n * p ^ 2) :=
  ((n * p : ℕ) : ZMod (n * p ^ 2)) * ∏ j : Fin d, x j

/-- Definitional unfolding of `zmodProdOp`. -/
lemma zmodProdOp_def (n p d : ℕ) :
    zmodProdOp n p d = fun x ↦ ((n * p : ℕ) : ZMod (n * p ^ 2)) * ∏ j : Fin d, x j :=
  rfl

/-- Evaluation rule for `zmodProdOp`. -/
@[simp, grind =]
lemma zmodProdOp_apply (n p d : ℕ) (x : Fin d → ZMod (n * p ^ 2)) :
    zmodProdOp n p d x = ((n * p : ℕ) : ZMod (n * p ^ 2)) * ∏ j : Fin d, x j :=
  rfl

/-- Function symbols for the expanded group language with `0`, unary `-`, binary `+`, and a
`d`-ary extra operation. -/
inductive ExpandedGroupFunc (d : ℕ) : ℕ → Type
  /-- Nullary zero symbol `0`. -/
  | zero : ExpandedGroupFunc d 0
  /-- Unary negation symbol `-`. -/
  | neg : ExpandedGroupFunc d 1
  /-- Binary addition symbol `+`. -/
  | add : ExpandedGroupFunc d 2
  /-- Additional `d`-ary operation symbol. -/
  | extra : ExpandedGroupFunc d d

/-- The algebraic first-order language of an expanded group with an additional `d`-ary operation. -/
def expandedGroupLang (d : ℕ) : FirstOrder.Language where
  Functions := ExpandedGroupFunc d
  Relations _ := Empty

/-- Definitional unfolding of `expandedGroupLang`. -/
lemma expandedGroupLang_def (d : ℕ) :
    expandedGroupLang d =
      ({ Functions := ExpandedGroupFunc d, Relations := fun _ ↦ Empty } : FirstOrder.Language) :=
  rfl

/-- Canonical `(expandedGroupLang d)`-structure on `ZMod (n * p ^ 2)` interpreting `0`, `-`, `+`,
and `zmodProdOp n p d`. -/
instance zmodExpandedStructure (n p d : ℕ) :
    (expandedGroupLang d).Structure (ZMod (n * p ^ 2)) where
  funMap {k} f x := match k, f with
    | _, .zero => 0
    | _, .neg => -x 0
    | _, .add => x 0 + x 1
    | _, .extra => zmodProdOp n p d x
  RelMap {_} r _ := Empty.elim r

private lemma funMap_expandedGroup_neg (n p d : ℕ) (x : Fin 1 → ZMod (n * p ^ 2)) :
    FirstOrder.Language.Structure.funMap (L := expandedGroupLang d)
      (ExpandedGroupFunc.neg : (expandedGroupLang d).Functions 1) x = -x 0 :=
  rfl

private lemma funMap_expandedGroup_add (n p d : ℕ) (x : Fin 2 → ZMod (n * p ^ 2)) :
    FirstOrder.Language.Structure.funMap (L := expandedGroupLang d)
      (ExpandedGroupFunc.add : (expandedGroupLang d).Functions 2) x = x 0 + x 1 :=
  rfl

private lemma funMap_expandedGroup_extra (n p d : ℕ) (x : Fin d → ZMod (n * p ^ 2)) :
    FirstOrder.Language.Structure.funMap (L := expandedGroupLang d)
      (ExpandedGroupFunc.extra : (expandedGroupLang d).Functions d) x = zmodProdOp n p d x :=
  rfl

/-- The polynomial clone $\mathrm{Pol}(\mathbf{A}_d)$ of the expanded group
$\mathbf{A}_d = (\mathbb{Z}_{np^2}; +, -, 0, f_d)$. -/
noncomputable def zmodExpandedClone (n p d : ℕ) : Clone (ZMod (n * p ^ 2)) :=
  (expandedGroupLang d).polyClone (ZMod (n * p ^ 2))

/-- Definitional unfolding of `zmodExpandedClone`. -/
lemma zmodExpandedClone_def (n p d : ℕ) :
    zmodExpandedClone n p d = (expandedGroupLang d).polyClone (ZMod (n * p ^ 2)) :=
  rfl

/-- The polynomial clone of the expanded group $(\mathbb{Z}_{np^2}; +, -, 0, f_d)$ contains the
additive-magma polynomial clone $\mathrm{Pol}(\mathbb{Z}_{np^2}, +)$. -/
theorem addMagma_polyClone_le_zmodExpandedClone (n p d : ℕ) :
    FirstOrder.Language.addMagmaLang.polyClone (ZMod (n * p ^ 2)) ≤ zmodExpandedClone n p d := by
  rw [zmodExpandedClone_def, FirstOrder.Language.polyClone_eq_closure, Clone.closure_le_iff]
  intro m hm
  cases m with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | succ r =>
    cases r with
    | zero =>
      rintro f (⟨a, rfl⟩ | ⟨g, rfl⟩)
      · exact FirstOrder.Language.isConstantive_polyClone (expandedGroupLang d)
          (ZMod (n * p ^ 2)) a
      · exact PEmpty.elim g
    | succ s =>
      cases s with
      | zero =>
        rintro f ⟨g, rfl⟩
        cases g
        have hadd :
            FirstOrder.Language.Structure.funMap (L := FirstOrder.Language.addMagmaLang)
              (M := ZMod (n * p ^ 2)) (n := 2) () =
              FirstOrder.Language.Structure.funMap (L := expandedGroupLang d)
                (M := ZMod (n * p ^ 2))
                (ExpandedGroupFunc.add : (expandedGroupLang d).Functions 2) :=
          rfl
        rw [hadd]
        exact FirstOrder.Language.termClone_le_polyClone (expandedGroupLang d)
          (ZMod (n * p ^ 2)) 2
          (FirstOrder.Language.funMap_mem_termClone_ops (L := expandedGroupLang d)
            (A := ZMod (n * p ^ 2)) (n := 2) (by decide) ExpandedGroupFunc.add)
      | succ t =>
        rintro f ⟨g, _⟩
        exact PEmpty.elim g

end ExpandedZModDefinitions

section AbsorbingPolynomials

private def cNP (n p : ℕ) : ZMod (n * p ^ 2) :=
  ((n * p : ℕ) : ZMod (n * p ^ 2))

private lemma cNP_mul_self (n p : ℕ) : cNP n p * cNP n p = 0 := by
  have hmul : (n * p) * (n * p) = n * (n * p ^ 2) := by ring
  calc
    cNP n p * cNP n p = (((n * p) * (n * p) : ℕ) : ZMod (n * p ^ 2)) := by
      simp [cNP, Nat.cast_mul]
    _ = ((n * (n * p ^ 2) : ℕ) : ZMod (n * p ^ 2)) := by rw [hmul]
    _ = (n : ZMod (n * p ^ 2)) * ((n * p ^ 2 : ℕ) : ZMod (n * p ^ 2)) := by
      rw [Nat.cast_mul]
    _ = 0 := by rw [ZMod.natCast_self (n * p ^ 2), mul_zero]

private def monDeg {k : ℕ} (e : Fin k →₀ ℕ) : ℕ :=
  ∑ i : Fin k, e i

private lemma monDeg_zero (k : ℕ) : monDeg (0 : Fin k →₀ ℕ) = 0 := by
  simp [monDeg]

private lemma monDeg_single {k : ℕ} (i : Fin k) : monDeg (Finsupp.single i 1) = 1 := by
  simp [monDeg, Finsupp.single_apply]

private lemma monDeg_add {k : ℕ} (e₁ e₂ : Fin k →₀ ℕ) :
    monDeg (e₁ + e₂) = monDeg e₁ + monDeg e₂ := by
  simp [monDeg, Finset.sum_add_distrib]

private lemma le_monDeg_of_forall_ne_zero {k : ℕ} {e : Fin k →₀ ℕ} (h : ∀ i : Fin k, e i ≠ 0) :
    k ≤ monDeg e := by
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 1 ≤ e i :=
    fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (h i)
  simpa [monDeg] using Finset.sum_le_sum h1

private def ValidMonomial (n p d : ℕ) {k : ℕ} (e : Fin k →₀ ℕ) (a : ZMod (n * p ^ 2)) : Prop :=
  monDeg e ≤ 1 ∨ (monDeg e ≤ d ∧ ∃ q : ZMod (n * p ^ 2), a = cNP n p * q)

private def ValidPoly (n p d : ℕ) {k : ℕ} (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) : Prop :=
  ∀ e ∈ P.support, ValidMonomial n p d e (P.coeff e)

private lemma validPoly_coeff_dvd {n p d k : ℕ}
    {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))} (hP : ValidPoly n p d P)
    {e : Fin k →₀ ℕ} (hdeg : 2 ≤ monDeg e) :
    ∃ q : ZMod (n * p ^ 2), P.coeff e = cNP n p * q := by
  by_cases he : e ∈ P.support
  · rcases hP e he with h1 | ⟨_, q, hq⟩
    · exact False.elim (by omega)
    · exact ⟨q, hq⟩
  · exact ⟨0, by simp [MvPolynomial.notMem_support_iff.mp he]⟩

private lemma validPoly_deg_le {n p d k : ℕ}
    {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))} (hP : ValidPoly n p d P)
    {e : Fin k →₀ ℕ} (he : e ∈ P.support) (hdeg : 2 ≤ monDeg e) :
    monDeg e ≤ d := by
  rcases hP e he with h1 | ⟨hd, _⟩
  · exact False.elim (by omega)
  · exact hd

private lemma validPoly_C (n p d k : ℕ) (a : ZMod (n * p ^ 2)) :
    ValidPoly n p d (MvPolynomial.C a : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) := by
  intro e he
  rw [MvPolynomial.C_apply] at he
  have he0 : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  exact Or.inl (by simp [he0, monDeg_zero])

private lemma validPoly_X (n p d k : ℕ) (i : Fin k) :
    ValidPoly n p d (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) := by
  intro e he
  change e ∈ (MvPolynomial.monomial (Finsupp.single i 1) (1 : ZMod (n * p ^ 2))).support at he
  have hei : e = Finsupp.single i 1 :=
    Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
  exact Or.inl (by simp [hei, monDeg_single])

private lemma validPoly_neg {n p d k : ℕ}
    {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))} (hP : ValidPoly n p d P) :
    ValidPoly n p d (-P) := by
  intro e he
  have heP : e ∈ P.support := by simpa [MvPolynomial.mem_support_iff] using he
  rcases hP e heP with h1 | ⟨hd, q, hq⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hd, -q, by simp [hq, mul_neg]⟩

private lemma validPoly_add {n p d k : ℕ}
    {P Q : MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (hP : ValidPoly n p d P) (hQ : ValidPoly n p d Q) :
    ValidPoly n p d (P + Q) := by
  classical
  intro e he
  by_cases h1 : monDeg e ≤ 1
  · exact Or.inl h1
  · have h2 : 2 ≤ monDeg e := by omega
    have hdeg : monDeg e ≤ d := by
      rcases Finset.mem_union.mp (MvPolynomial.support_add he) with heP | heQ
      · exact validPoly_deg_le hP heP h2
      · exact validPoly_deg_le hQ heQ h2
    rcases validPoly_coeff_dvd hP h2 with ⟨q₁, hq₁⟩
    rcases validPoly_coeff_dvd hQ h2 with ⟨q₂, hq₂⟩
    exact Or.inr ⟨hdeg, q₁ + q₂, by simp [hq₁, hq₂, mul_add]⟩

private lemma validPoly_mul_step {n p d k b : ℕ}
    {R Q : MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (hR : ∀ e ∈ R.support, monDeg e ≤ b ∧ ∃ q : ZMod (n * p ^ 2), R.coeff e = cNP n p * q)
    (hQ : ValidPoly n p d Q) :
    ∀ e ∈ (R * Q).support,
      monDeg e ≤ b + 1 ∧ ∃ q : ZMod (n * p ^ 2), (R * Q).coeff e = cNP n p * q := by
  classical
  have hterm : ∀ x : (Fin k →₀ ℕ) × (Fin k →₀ ℕ),
      ∃ q : ZMod (n * p ^ 2), R.coeff x.1 * Q.coeff x.2 = cNP n p * q ∧
        (R.coeff x.1 * Q.coeff x.2 ≠ 0 → monDeg (x.1 + x.2) ≤ b + 1) := by
    intro x
    by_cases hx1 : x.1 ∈ R.support
    · rcases hR x.1 hx1 with ⟨hb1, q₁, hq₁⟩
      by_cases hx2 : x.2 ∈ Q.support
      · rcases hQ x.2 hx2 with hdeg2 | ⟨_, q₂, hq₂⟩
        · refine ⟨q₁ * Q.coeff x.2, by rw [hq₁, mul_assoc], fun _ ↦ ?_⟩
          rw [monDeg_add]
          omega
        · have hzero : R.coeff x.1 * Q.coeff x.2 = 0 := by
            rw [hq₁, hq₂]
            calc
              (cNP n p * q₁) * (cNP n p * q₂) = (cNP n p * cNP n p) * (q₁ * q₂) := by ring
              _ = 0 * (q₁ * q₂) := by rw [cNP_mul_self]
              _ = 0 := zero_mul _
          exact ⟨0, by rw [hzero, mul_zero], fun hne ↦ False.elim (hne hzero)⟩
      · have hzero : R.coeff x.1 * Q.coeff x.2 = 0 := by
          simp [MvPolynomial.notMem_support_iff.mp hx2]
        exact ⟨0, by rw [hzero, mul_zero], fun hne ↦ False.elim (hne hzero)⟩
    · have hzero : R.coeff x.1 * Q.coeff x.2 = 0 := by
        simp [MvPolynomial.notMem_support_iff.mp hx1]
      exact ⟨0, by rw [hzero, mul_zero], fun hne ↦ False.elim (hne hzero)⟩
  choose qf hqf_eq hqf_deg using hterm
  intro e he
  have hcoeff_ne : (R * Q).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_mul] at hcoeff_ne ⊢
  obtain ⟨x, hx_mem, hx_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff_ne
  have hsum_eq :
      (∑ y ∈ Finset.antidiagonal e, R.coeff y.1 * Q.coeff y.2) =
        cNP n p * ∑ y ∈ Finset.antidiagonal e, qf y := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ hqf_eq y
  refine ⟨?_, ∑ y ∈ Finset.antidiagonal e, qf y, hsum_eq⟩
  rw [← Finset.mem_antidiagonal.mp hx_mem]
  exact hqf_deg x hx_ne

private lemma validPoly_c_mul_prod {n p d k : ℕ}
    {Q : Fin d → MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (hQ : ∀ j : Fin d, ValidPoly n p d (Q j)) :
    ValidPoly n p d (MvPolynomial.C (cNP n p) * ∏ j : Fin d, Q j) := by
  classical
  have hfinset : ∀ s : Finset (Fin d),
      ∀ e ∈ (MvPolynomial.C (cNP n p) * ∏ j ∈ s, Q j).support,
        monDeg e ≤ s.card ∧
          ∃ q : ZMod (n * p ^ 2),
            (MvPolynomial.C (cNP n p) * ∏ j ∈ s, Q j).coeff e = cNP n p * q := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro e he
      rw [Finset.prod_empty, mul_one, MvPolynomial.C_apply] at he ⊢
      have he0 : e = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset he)
      subst he0
      exact ⟨by simp [monDeg_zero], 1, by simp⟩
    | @insert j s hj ih =>
      intro e he
      have hmul :
          MvPolynomial.C (cNP n p) * ∏ l ∈ insert j s, Q l =
            (MvPolynomial.C (cNP n p) * ∏ l ∈ s, Q l) * Q j := by
        rw [Finset.prod_insert hj]
        ring
      rw [hmul] at he ⊢
      rw [Finset.card_insert_of_notMem hj]
      exact validPoly_mul_step ih (hQ j) e he
  intro e he
  rcases hfinset Finset.univ e he with ⟨hdeg, q, hq⟩
  rw [Finset.card_fin] at hdeg
  by_cases h1 : monDeg e ≤ 1
  · exact Or.inl h1
  · exact Or.inr ⟨hdeg, q, hq⟩

private lemma exists_validPoly_funMap {n p d k m : ℕ} (hm : 0 < m)
    (s : ExpandedGroupFunc d m)
    (Q : Fin m → MvPolynomial (Fin k) (ZMod (n * p ^ 2)))
    (hQ : ∀ j : Fin m, ValidPoly n p d (Q j)) :
    ∃ P : MvPolynomial (Fin k) (ZMod (n * p ^ 2)),
      ValidPoly n p d P ∧
      (fun x ↦ FirstOrder.Language.Structure.funMap (L := expandedGroupLang d) s
        (fun j ↦ MvPolynomial.eval x (Q j))) = fun x ↦ MvPolynomial.eval x P := by
  cases s with
  | zero => exact False.elim (Nat.lt_irrefl 0 hm)
  | neg =>
    refine ⟨-Q 0, validPoly_neg (hQ 0), funext fun x ↦ ?_⟩
    rw [funMap_expandedGroup_neg, map_neg]
  | add =>
    refine ⟨Q 0 + Q 1, validPoly_add (hQ 0) (hQ 1), funext fun x ↦ ?_⟩
    rw [funMap_expandedGroup_add, map_add]
  | extra =>
    refine ⟨MvPolynomial.C (cNP n p) * ∏ j : Fin d, Q j, validPoly_c_mul_prod hQ,
      funext fun x ↦ ?_⟩
    rw [funMap_expandedGroup_extra, zmodProdOp_apply, map_mul, MvPolynomial.eval_C, map_prod]
    rfl

private lemma exists_validPoly_of_mem_zmodExpandedClone {n p d k : ℕ}
    {g : (Fin k → ZMod (n * p ^ 2)) → ZMod (n * p ^ 2)}
    (hg : g ∈ (zmodExpandedClone n p d).ops k) :
    ∃ P : MvPolynomial (Fin k) (ZMod (n * p ^ 2)),
      ValidPoly n p d P ∧ g = fun x ↦ MvPolynomial.eval x P := by
  rw [zmodExpandedClone_def, FirstOrder.Language.polyClone_eq_closure, Clone.mem_closure_ops_iff]
    at hg
  induction hg with
  | @proj k' i =>
    exact ⟨MvPolynomial.X i, validPoly_X n p d k' i, funext fun x ↦ by simp⟩
  | @comp m k' hm f hf g' _ ih =>
    choose Q hQ_valid hQ_eq using ih
    have hg_fun : ∀ x : Fin k' → ZMod (n * p ^ 2),
        (fun j : Fin m ↦ g' j x) = fun j : Fin m ↦ MvPolynomial.eval x (Q j) :=
      fun x ↦ funext fun j ↦ congrFun (hQ_eq j) x
    cases m with
    | zero => exact False.elim (Nat.lt_irrefl 0 hm)
    | succ r =>
      cases r with
      | zero =>
        rcases hf with ⟨a, rfl⟩ | ⟨s, rfl⟩
        · exact ⟨MvPolynomial.C a, validPoly_C n p d k' a, funext fun x ↦ by simp⟩
        · rcases exists_validPoly_funMap hm s Q hQ_valid with ⟨P, hP, hP_eq⟩
          exact ⟨P, hP, funext fun x ↦ by rw [hg_fun x]; exact congrFun hP_eq x⟩
      | succ t =>
        rcases hf with ⟨s, rfl⟩
        rcases exists_validPoly_funMap hm s Q hQ_valid with ⟨P, hP, hP_eq⟩
        exact ⟨P, hP, funext fun x ↦ by rw [hg_fun x]; exact congrFun hP_eq x⟩

private noncomputable def filterVars {n p k : ℕ}
    (V : Finset (Fin k)) (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) :
    MvPolynomial (Fin k) (ZMod (n * p ^ 2)) :=
  ∑ e ∈ P.support.filter (fun e ↦ ∀ i ∈ V, e i ≠ 0), MvPolynomial.monomial e (P.coeff e)

private lemma filterVars_coeff {n p k : ℕ}
    (V : Finset (Fin k)) (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) (e : Fin k →₀ ℕ) :
    (filterVars V P).coeff e = if ∀ i ∈ V, e i ≠ 0 then P.coeff e else 0 := by
  simp only [filterVars, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hV : ∀ i ∈ V, e i ≠ 0
  · rw [ite_eq_left hV]
    by_cases he : e ∈ P.support
    · rw [Finset.sum_eq_single e]
      · exact ite_eq_left rfl
      · intro b _ hbe
        exact ite_eq_right hbe
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨he, hV⟩))
    · have h0 : P.coeff e = 0 := MvPolynomial.notMem_support_iff.mp he
      rw [h0, Finset.sum_eq_zero]
      intro b _
      split_ifs with hbe
      · subst hbe
        exact h0
      · rfl
  · rw [ite_eq_right hV, Finset.sum_eq_zero]
    intro b hb
    have hbV : ∀ i ∈ V, b i ≠ 0 := (Finset.mem_filter.mp hb).2
    split_ifs with hbe
    · subst hbe
      exact False.elim (hV hbV)
    · rfl

private lemma filterVars_support {n p k : ℕ}
    (V : Finset (Fin k)) (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) :
    (filterVars V P).support = P.support.filter (fun e ↦ ∀ i ∈ V, e i ≠ 0) := by
  ext e
  simp only [MvPolynomial.mem_support_iff, filterVars_coeff, Finset.mem_filter]
  split_ifs with hV
  · exact ⟨fun h ↦ ⟨h, hV⟩, fun h ↦ h.1⟩
  · exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hV h.2)⟩

private lemma filterVars_validPoly {n p d k : ℕ}
    (V : Finset (Fin k)) {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (hP : ValidPoly n p d P) :
    ValidPoly n p d (filterVars V P) := by
  intro e he
  rw [filterVars_support] at he
  have he' := Finset.mem_filter.mp he
  rw [filterVars_coeff, ite_eq_left he'.2]
  exact hP e he'.1

private lemma filterVars_empty {n p k : ℕ}
    (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) :
    filterVars ∅ P = P := by
  ext e
  simp [filterVars_coeff]

private lemma filterVars_insert {n p k : ℕ}
    (i : Fin k) (V : Finset (Fin k)) (P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))) :
    filterVars (insert i V) P = filterVars {i} (filterVars V P) := by
  ext e
  simp only [filterVars_coeff, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq]
  by_cases hi : e i ≠ 0 <;> by_cases hV : ∀ a ∈ V, e a ≠ 0 <;> simp [hi, hV]

private lemma eval_filterVars_singleton {n p k : ℕ}
    (i : Fin k) {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (habs : IsAbsorbingOp (fun x ↦ MvPolynomial.eval x P))
    (x : Fin k → ZMod (n * p ^ 2)) :
    MvPolynomial.eval x (filterVars {i} P) = MvPolynomial.eval x P := by
  have hzero_upd : MvPolynomial.eval (Function.update x i 0) P = 0 :=
    habs (Function.update x i 0) ⟨i, Function.update_self i 0 x⟩
  have hsplit :
      MvPolynomial.eval x P =
        (∑ e ∈ P.support.filter (fun e ↦ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0),
          P.coeff e * ∏ j, x j ^ e j) +
          (∑ e ∈ P.support.filter (fun e ↦ ¬ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0),
            P.coeff e * ∏ j, x j ^ e j) := by
    rw [MvPolynomial.eval_eq' x P, Finset.sum_filter_add_sum_filter_not]
  have hrest :
      (∑ e ∈ P.support.filter (fun e ↦ ¬ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0),
        P.coeff e * ∏ j, x j ^ e j) = 0 := by
    rw [← hzero_upd, MvPolynomial.eval_eq' (Function.update x i 0) P]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not P.support
      (fun e ↦ ¬ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0)]
    have hvanish :
        (∑ e ∈ P.support.filter (fun e ↦ ¬ ¬ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0),
          P.coeff e * ∏ j, Function.update x i 0 j ^ e j) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      have hei : e i ≠ 0 := by simpa using (Finset.mem_filter.mp he).2
      have hprod : (∏ j : Fin k, Function.update x i 0 j ^ e j) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [zero_pow hei]
      simp [hprod]
    rw [hvanish, add_zero]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hei : e i = 0 := by simpa using (Finset.mem_filter.mp he).2
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji
      simp [hei]
    · simp [Function.update_of_ne hji]
  have hfilt :
      MvPolynomial.eval x (filterVars {i} P) =
        ∑ e ∈ P.support.filter (fun e ↦ ∀ j ∈ ({i} : Finset (Fin k)), e j ≠ 0),
          P.coeff e * ∏ j, x j ^ e j := by
    simp only [filterVars, map_sum, MvPolynomial.eval_monomial]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finsupp.prod_of_support_subset e (Finset.subset_univ e.support) _ (fun _ _ ↦ pow_zero _)]
  rw [hsplit, hrest, add_zero, hfilt]

private lemma eval_filterVars_eq {n p k : ℕ}
    (V : Finset (Fin k)) {P : MvPolynomial (Fin k) (ZMod (n * p ^ 2))}
    (habs : IsAbsorbingOp (fun x ↦ MvPolynomial.eval x P)) :
    ∀ x : Fin k → ZMod (n * p ^ 2),
      MvPolynomial.eval x (filterVars V P) = MvPolynomial.eval x P := by
  induction V using Finset.induction_on with
  | empty =>
    intro x
    rw [filterVars_empty]
  | @insert i V hi ih =>
    intro x
    rw [filterVars_insert]
    have habs_V : IsAbsorbingOp (fun y ↦ MvPolynomial.eval y (filterVars V P)) := by
      intro y hy
      dsimp only
      rw [ih y]
      exact habs y hy
    rw [eval_filterVars_singleton i habs_V x, ih x]

/-- For $d \ge 2$ and $k \ge d + 1$, every absorbing $k$-ary polynomial operation of the expanded
group $(\mathbb{Z}_{np^2}; +, -, 0, f_d)$ is identically zero. -/
theorem absorbing_eq_zero_of_mem_zmodExpandedClone {n p d k : ℕ} (hd : 2 ≤ d) (hk : d + 1 ≤ k)
    {g : (Fin k → ZMod (n * p ^ 2)) → ZMod (n * p ^ 2)}
    (hg : g ∈ (zmodExpandedClone n p d).ops k) (habs : IsAbsorbingOp g) :
    g = 0 := by
  classical
  obtain ⟨P, hP_valid, rfl⟩ := exists_validPoly_of_mem_zmodExpandedClone hg
  let Q := filterVars Finset.univ P
  have hQ_valid : ValidPoly n p d Q := filterVars_validPoly Finset.univ hP_valid
  have hQ_supp : Q.support = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [filterVars_support] at he
    have hall : ∀ i : Fin k, e i ≠ 0 :=
      fun i ↦ (Finset.mem_filter.mp he).2 i (Finset.mem_univ i)
    have hk_le : k ≤ monDeg e := le_monDeg_of_forall_ne_zero hall
    have h2 : 2 ≤ monDeg e := by omega
    have hd_ge : monDeg e ≤ d := validPoly_deg_le hP_valid (Finset.mem_filter.mp he).1 h2
    omega
  have hQ_zero : Q = 0 := MvPolynomial.support_eq_empty.mp hQ_supp
  funext x
  change MvPolynomial.eval x P = 0
  rw [← eval_filterVars_eq Finset.univ habs x]
  change MvPolynomial.eval x Q = 0
  rw [hQ_zero, map_zero]

end AbsorbingPolynomials

section InfinitelyManyExpansions

/-- For any prime $p$, $n \ge 1$, and $2 \le i < l$, the polynomial clones
$\mathrm{Pol}(\mathbf{A}_i)$ and $\mathrm{Pol}(\mathbf{A}_l)$ on $\mathbb{Z}_{np^2}$ are not
algebraically equivalent. -/
theorem zmodExpandedClone_not_algEquiv {n p i l : ℕ} (hp : Nat.Prime p) (hn : 0 < n)
    (hi : 2 ≤ i) (hil : i < l) :
    ¬ (zmodExpandedClone n p i).AlgEquiv (zmodExpandedClone n p l) := by
  intro heq
  let R := ZMod (n * p ^ 2)
  have hl_pos : 0 < l := by omega
  let Q : Set (Fin l → R) := {x : Fin l → R | ∃ s : Fin l, x s = 0}
  let oneVec : Fin l → R := fun _ ↦ 1
  have hclos : (zmodExpandedClone n p i).algClosure Q = (zmodExpandedClone n p l).algClosure Q :=
    (Clone.algEquiv_iff_algClosure.mp heq) l hl_pos Q
  have hnot_l : oneVec ∉ (zmodExpandedClone n p l).algClosure Q := by
    intro hmem
    have hfl_mem : zmodProdOp n p l ∈ (zmodExpandedClone n p l).ops l := by
      have hfun :
          FirstOrder.Language.Structure.funMap (L := expandedGroupLang l)
            (M := R) (ExpandedGroupFunc.extra : (expandedGroupLang l).Functions l) =
            zmodProdOp n p l :=
        funext fun _ ↦ rfl
      rw [← hfun, zmodExpandedClone_def]
      exact FirstOrder.Language.termClone_le_polyClone (expandedGroupLang l) R l
        (FirstOrder.Language.funMap_mem_termClone_ops (L := expandedGroupLang l) (A := R)
          hl_pos ExpandedGroupFunc.extra)
    have hzero_mem : (fun _ : Fin l → R ↦ (0 : R)) ∈ (zmodExpandedClone n p l).ops l := by
      rw [zmodExpandedClone_def]
      exact (FirstOrder.Language.isConstantive_polyClone (expandedGroupLang l) R).const_mem
        hl_pos 0
    have heqOn : Set.EqOn (zmodProdOp n p l) (fun _ : Fin l → R ↦ (0 : R)) Q := by
      rintro x ⟨s, hs⟩
      rw [zmodProdOp_apply, Finset.prod_eq_zero (Finset.mem_univ s) hs, mul_zero]
    have hval :=
      (mem_algClosure_iff_restrict (zmodExpandedClone n p l) l Q oneVec).mp hmem
        (zmodProdOp n p l) hfl_mem (fun _ ↦ 0) hzero_mem heqOn
    have hlt : n * p < n * p ^ 2 := by
      have h1 : n * p * 1 < n * p * p :=
        Nat.mul_lt_mul_of_pos_left hp.one_lt (Nat.mul_pos hn hp.pos)
      simpa [pow_two, mul_assoc] using h1
    have hnp_ne : ((n * p : ℕ) : R) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hv
      exact Nat.ne_of_gt (Nat.mul_pos hn hp.pos) hv
    apply hnp_ne
    simpa [oneVec, zmodProdOp_apply] using hval
  have hin_i : oneVec ∈ (zmodExpandedClone n p i).algClosure Q := by
    rw [mem_algClosure_iff_restrict]
    intro f hf g hg hfg
    have hne : NeZero (n * p ^ 2) := ⟨Nat.ne_of_gt (Nat.mul_pos hn (pow_pos hp.pos 2))⟩
    have hsub_mem : (fun y : Fin 2 → R ↦ y 0 - y 1) ∈ (zmodExpandedClone n p i).ops 2 :=
      addMagma_polyClone_le_zmodExpandedClone n p i 2
        FirstOrder.Language.sub_mem_polyClone_addMagmaLang
    have hdiff_mem : (fun x : Fin l → R ↦ f x - g x) ∈ (zmodExpandedClone n p i).ops l := by
      have hcomp := (zmodExpandedClone n p i).comp_mem hsub_mem (g := ![f, g])
        (fun j ↦ by fin_cases j <;> assumption)
      have heq_fg :
          (fun x : Fin l → R ↦
            (fun y : Fin 2 → R ↦ y 0 - y 1)
              (fun j ↦ (![f, g] : Fin 2 → (Fin l → R) → R) j x)) =
            fun x ↦ f x - g x :=
        funext fun x ↦ by simp
      rwa [heq_fg] at hcomp
    have habs : IsAbsorbingOp (fun x : Fin l → R ↦ f x - g x) := by
      rintro x ⟨s, hs⟩
      exact sub_eq_zero.mpr (hfg ⟨s, hs⟩)
    have hzero : (fun x : Fin l → R ↦ f x - g x) = 0 :=
      absorbing_eq_zero_of_mem_zmodExpandedClone hi (Nat.succ_le_of_lt hil) hdiff_mem habs
    exact sub_eq_zero.mp (congrFun hzero oneVec)
  rw [hclos] at hin_i
  exact hnot_l hin_i

/-- The quotient of the set of clones on $\mathbb{Z}_{np^2}$ containing
$\mathrm{Pol}(\mathbb{Z}_{np^2}, +)$ modulo algebraic equivalence. -/
def ZModExpansionQuot (n p : ℕ) : Type :=
  Quotient ((Clone.algEquivSetoid (ZMod (n * p ^ 2))).comap
    (Subtype.val : {C : Clone (ZMod (n * p ^ 2)) //
      FirstOrder.Language.addMagmaLang.polyClone (ZMod (n * p ^ 2)) ≤ C} →
      Clone (ZMod (n * p ^ 2))))

/-- Definitional unfolding of `ZModExpansionQuot`. -/
lemma zModExpansionQuot_def (n p : ℕ) :
    ZModExpansionQuot n p =
      Quotient ((Clone.algEquivSetoid (ZMod (n * p ^ 2))).comap
        (Subtype.val : {C : Clone (ZMod (n * p ^ 2)) //
          FirstOrder.Language.addMagmaLang.polyClone (ZMod (n * p ^ 2)) ≤ C} →
          Clone (ZMod (n * p ^ 2)))) :=
  rfl

/-- For every prime $p$ and $n \ge 1$, there are exactly $\aleph_0$ algebraically inequivalent
clones on $\mathbb{Z}_{np^2}$ containing $\mathrm{Pol}(\mathbb{Z}_{np^2}, +)$. -/
theorem card_zModExpansionQuot_eq_aleph0 {n p : ℕ} (hp : Nat.Prime p) (hn : 0 < n) :
    Cardinal.mk (ZModExpansionQuot n p) = Cardinal.aleph0 := by
  let R := ZMod (n * p ^ 2)
  have hne : NeZero (n * p ^ 2) := ⟨Nat.ne_of_gt (Nat.mul_pos hn (pow_pos hp.pos 2))⟩
  apply le_antisymm
  · have hconst : (FirstOrder.Language.addMagmaLang.polyClone R).IsConstantive :=
      FirstOrder.Language.isConstantive_polyClone FirstOrder.Language.addMagmaLang R
    have hmal : (FirstOrder.Language.addMagmaLang.polyClone R).IsMalcev :=
      FirstOrder.Language.isMalcev_polyClone_addMagmaLang
    let toSub : {C : Clone R // FirstOrder.Language.addMagmaLang.polyClone R ≤ C} →
        {C : Clone R // C.IsConstantive ∧ C.IsMalcev} :=
      fun C ↦ ⟨C.1, hconst.mono C.2, hmal.mono C.2⟩
    let liftToMalcev : ZModExpansionQuot n p → Clone.ConstMalcevAlgEquivQuot R :=
      Quotient.lift (fun C ↦ Clone.constMalcevAlgEquivQuotMk (toSub C)) fun _ _ h ↦
        Clone.constMalcevAlgEquivQuotMk_eq_iff.mpr h
    have hinj : Function.Injective liftToMalcev := by
      intro q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ fun C₁ C₂ h ↦ Quotient.sound ?_
      exact Clone.constMalcevAlgEquivQuotMk_eq_iff.mp h
    calc
      Cardinal.mk (ZModExpansionQuot n p) ≤ Cardinal.mk (Clone.ConstMalcevAlgEquivQuot R) :=
        Cardinal.mk_le_of_injective hinj
      _ ≤ Cardinal.mk {C : Clone R // C.IsConstantive ∧ C.IsMalcev} :=
        Cardinal.mk_le_of_surjective (Clone.surjective_constMalcevAlgEquivQuotMk R)
      _ ≤ Cardinal.aleph0 := Clone.card_constantive_malcev_le_aleph0 R
  · let seq : ℕ → ZModExpansionQuot n p :=
      fun m ↦ Quotient.mk _
        ⟨zmodExpandedClone n p (m + 2), addMagma_polyClone_le_zmodExpandedClone n p (m + 2)⟩
    have hinj : Function.Injective seq := by
      intro m₁ m₂ h
      have heq : (zmodExpandedClone n p (m₁ + 2)).AlgEquiv (zmodExpandedClone n p (m₂ + 2)) :=
        Quotient.exact h
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact False.elim
          (zmodExpandedClone_not_algEquiv hp hn (by omega) (by omega) heq)
      · rfl
      · exact False.elim
          (zmodExpandedClone_not_algEquiv hp hn (by omega) (by omega) heq.symm)
    calc
      Cardinal.aleph0 = Cardinal.mk ℕ := Cardinal.mk_nat.symm
      _ ≤ Cardinal.mk (ZModExpansionQuot n p) := Cardinal.mk_le_of_injective hinj

/-- Every expanded-group polynomial clone `zmodExpandedClone n p d` is constantive. -/
theorem zmodExpandedClone_isConstantive (n p d : ℕ) : (zmodExpandedClone n p d).IsConstantive :=
  FirstOrder.Language.isConstantive_polyClone (expandedGroupLang d) (ZMod (n * p ^ 2))

/-- For `n > 0` and `p > 0`, every expanded-group polynomial clone `zmodExpandedClone n p d` is a
Mal'cev clone. -/
theorem zmodExpandedClone_isMalcev {n p : ℕ} (hn : 0 < n) (hp : 0 < p) (d : ℕ) :
    (zmodExpandedClone n p d).IsMalcev := by
  have hne : NeZero (n * p ^ 2) := ⟨Nat.ne_of_gt (Nat.mul_pos hn (pow_pos hp 2))⟩
  exact FirstOrder.Language.isMalcev_polyClone_addMagmaLang.mono
    (addMagma_polyClone_le_zmodExpandedClone n p d)

/-- Intended-domain benchmark on $\mathbb{Z}_4$ ($n = 1, p = 2$): the binary and ternary
expanded-group polynomial clones on `ZMod (1 * 2 ^ 2)` are algebraically inequivalent. -/
theorem not_algEquiv_zmodExpandedClone_four :
    ¬ (zmodExpandedClone 1 2 2).AlgEquiv (zmodExpandedClone 1 2 3) :=
  zmodExpandedClone_not_algEquiv Nat.prime_two Nat.one_pos le_rfl (by decide)

end InfinitelyManyExpansions

end Papers.arxiv_2107_11063
