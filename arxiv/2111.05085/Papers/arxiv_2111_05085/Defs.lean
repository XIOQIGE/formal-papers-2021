module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Heintze, "$ S $-unit values of $
   G_n + G_m $ in function fields", arXiv:2111.05085 (v1), https://arxiv.org/abs/2111.05085v1,
   DOI: https://doi.org/10.5486/PMD.2023.9439. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.FunctionField.BrownawellMasser.CircuitHeight
public import PaperLib.NumberTheory.FunctionField.ShiftedUnitGcd
public import Mathlib.Algebra.LinearRecurrence

import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Definitions: Simple Linear Recurrence Sequences and $S$-Units in Function Fields

Formalizes the foundational definitions and standing notation of Sections 1 and 2 of Sebastian
Heintze, *"$S$-unit values of $G_n + G_m$ in function fields"*, `arXiv:2111.05085v1`
(*Publ. Math. Debrecen* 102 (2023), 429–437) on canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`TauCeti.IsFunctionField`, `TauCeti.Place`, `TauCeti.Place.sUnits`,
`TauCeti.Divisor.globalHeight`, `TauCeti.IsMulIndepModConstants`, and `LinearRecurrence`).

## Main declarations

- `Papers.arxiv_2111_05085.sUnitSet`: the set $\mathcal{O}_S^* \subseteq F$ of $S$-units of a
  function field $F / k$, defined as the image of `TauCeti.Place.sUnits S : Subgroup Fˣ` in `F`.
- `Papers.arxiv_2111_05085.sum_ord_eq_zero`: the valuation sum-formula $\sum_\nu \nu(f) = 0$
  over all places of $F / k$ when $k$ is algebraically closed.
- `Papers.arxiv_2111_05085.AreMulIndepModConstants`: multiplicative independence of
  $\alpha, \beta \in F$ modulo constants ($\alpha^r \beta^s \in k \implies r = s = 0$), bridged
  equivalently to `TauCeti.IsMulIndepModConstants`.
- `Papers.arxiv_2111_05085.SimpleLinearRecurrence`: a simple linear recurrence sequence
  $G_n = \sum_{i=1}^d f_i \alpha_i^n$ of order $d$ over $F$ with nonzero Binet coefficients and
  pairwise distinct nonzero characteristic roots, together with its canonical `LinearRecurrence F`
  realization (`isSolution_toLinearRecurrence`), function-field non-degeneracy predicate
  (`SimpleLinearRecurrence.IsNondegenerate`), and shifted-sum coefficient twist
  (`SimpleLinearRecurrence.shiftSum`) used in the reduction step of the two-summand proof.

## Source correspondence

- `main.tex`, Section 1 (ll. 97–106): Binet representation
  $G_n = f_1 \alpha_1^n + \cdots + f_d \alpha_d^n$, linear recurrence satisfaction, and
  function-field non-degeneracy (`SimpleLinearRecurrence`, `isSolution_toLinearRecurrence`,
  `SimpleLinearRecurrence.IsNondegenerate`).
- `main.tex`, Section 2 (ll. 126–142): function field valuations,
  sum-formula $\sum_\nu \nu(f) = 0$ (`sum_ord_eq_zero`), $S$-unit set $\mathcal{O}_S^*$
  (`sUnitSet`), and multiplicative independence (`AreMulIndepModConstants`).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped Polynomial

namespace Papers.arxiv_2111_05085

open TauCeti

/-! ### 1. Function-field $S$-units and the valuation sum-formula -/

section SUnitsAndValuations

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The set $\mathcal{O}_S^* = \{f \in F^* : \nu(f) = 0 \text{ for all } \nu \notin S\} \subseteq F$
of $S$-units in `F` with respect to a finite set of places `S : Finset (Place k F)`, defined as the
image in `F` of the canonical subgroup `TauCeti.Place.sUnits S : Subgroup Fˣ`. -/
def sUnitSet (S : Finset (Place k F)) : Set F :=
  ((↑) : Fˣ → F) '' (Place.sUnits S : Set Fˣ)

/-- Definitional formula for `sUnitSet`. -/
theorem sUnitSet_def (S : Finset (Place k F)) :
    sUnitSet S = ((↑) : Fˣ → F) '' (Place.sUnits S : Set Fˣ) := by
  rw [sUnitSet]

/-- A coerced unit `(u : F)` belongs to `sUnitSet S` if and only if `u ∈ Place.sUnits S`. -/
theorem coe_mem_sUnitSet_iff {S : Finset (Place k F)} {u : Fˣ} :
    (u : F) ∈ sUnitSet S ↔ u ∈ Place.sUnits S := by
  rw [sUnitSet_def]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ Units.ext hvu ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

/-- Valuation characterization of $\mathcal{O}_S^*$: an element `f : F` belongs to `sUnitSet S` if
and only if `f ≠ 0` and `P.ord f = 0` for every place `P ∉ S`. -/
@[simp, grind =]
theorem mem_sUnitSet_iff {S : Finset (Place k F)} {f : F} :
    f ∈ sUnitSet S ↔ f ≠ 0 ∧ ∀ P : Place k F, P ∉ S → P.ord f = 0 := by
  rw [sUnitSet_def]
  refine ⟨?_, fun ⟨hf, hord⟩ ↦ ⟨Units.mk0 f hf, ?_, Units.val_mk0 hf⟩⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.ne_zero, Place.mem_sUnits_iff.mp hu⟩
  · simp only [SetLike.mem_coe, Place.mem_sUnits_iff, Units.val_mk0]
    exact hord

/-- Every $S$-unit in `sUnitSet S` is nonzero. -/
theorem ne_zero_of_mem_sUnitSet {S : Finset (Place k F)} {f : F} (hf : f ∈ sUnitSet S) :
    f ≠ 0 :=
  (mem_sUnitSet_iff.mp hf).1

/-- Converting `f ∈ sUnitSet S` to `Fˣ` via `Units.mk0` yields a member of `Place.sUnits S`. -/
theorem unitsMk0_mem_sUnits_of_mem_sUnitSet {S : Finset (Place k F)} {f : F}
    (hf : f ∈ sUnitSet S) :
    Units.mk0 f (ne_zero_of_mem_sUnitSet hf) ∈ Place.sUnits S := by
  rw [← coe_mem_sUnitSet_iff, Units.val_mk0]
  exact hf

/-- Enlarging the finite place set `S₁ ⊆ S₂` enlarges `sUnitSet`. -/
theorem sUnitSet_mono {S₁ S₂ : Finset (Place k F)} (h : S₁ ⊆ S₂) :
    sUnitSet S₁ ⊆ sUnitSet S₂ := by
  intro f hf
  rw [mem_sUnitSet_iff] at hf ⊢
  exact ⟨hf.1, fun P hP₂ ↦ hf.2 P fun hP₁ ↦ hP₂ (h hP₁)⟩

/-- For any finite family of units `u : ι → Fˣ` in a function field `F / k`, enlarging `S` by the
supports of their principal divisors produces a finite set of places for which every `u i` is an
$S'$-unit. -/
def enlargePlacesByUnits [DecidableEq (Place k F)] {ι : Type*} [Fintype ι]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) (u : ι → Fˣ) : Finset (Place k F) :=
  S ∪ Finset.univ.biUnion fun i ↦ (Divisor.principal hF (u i)).support

/-- Definitional formula for `enlargePlacesByUnits`. -/
theorem enlargePlacesByUnits_def [DecidableEq (Place k F)] {ι : Type*} [Fintype ι]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) (u : ι → Fˣ) :
    enlargePlacesByUnits hF S u =
      S ∪ Finset.univ.biUnion fun i ↦ (Divisor.principal hF (u i)).support := by
  rw [enlargePlacesByUnits]

/-- The original finite place set `S` is contained in `enlargePlacesByUnits hF S u`. -/
theorem subset_enlargePlacesByUnits [DecidableEq (Place k F)] {ι : Type*} [Fintype ι]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) (u : ι → Fˣ) :
    S ⊆ enlargePlacesByUnits hF S u := by
  rw [enlargePlacesByUnits_def]
  exact Finset.subset_union_left

/-- Every unit `u i` in the family is an `S'`-unit for `S' = enlargePlacesByUnits hF S u`. -/
theorem mem_sUnits_enlargePlacesByUnits [DecidableEq (Place k F)] {ι : Type*} [Fintype ι]
    (hF : IsFunctionField k F) (S : Finset (Place k F)) (u : ι → Fˣ) (i : ι) :
    u i ∈ Place.sUnits (enlargePlacesByUnits hF S u) := by
  rw [← Place.support_principal_subset_iff_mem_sUnits hF, enlargePlacesByUnits_def]
  exact (Finset.subset_biUnion_of_mem (fun j ↦ (Divisor.principal hF (u j)).support)
    (Finset.mem_univ i)).trans Finset.subset_union_right

/-- **Valuation Sum-Formula** ($\sum_\nu \nu(f) = 0$): over an algebraically closed constant field
`k`, the discrete valuation orders `P.ord (u : F)` of any `u : Fˣ` sum to zero across its support.
-/
theorem sum_ord_eq_zero [IsAlgClosed k] (hF : IsFunctionField k F) (u : Fˣ) :
    ∑ P ∈ (Divisor.principal hF u).support, P.ord (u : F) = 0 := by
  have hmax := Divisor.natCast_globalHeight_eq_sum_max_ord_of_isAlgClosed hF u
  have hmin := Divisor.natCast_globalHeight_eq_neg_sum_min_ord_of_isAlgClosed hF u
  have hsplit : ∑ P ∈ (Divisor.principal hF u).support, P.ord (u : F) =
      (∑ P ∈ (Divisor.principal hF u).support, max 0 (P.ord (u : F))) +
        ∑ P ∈ (Divisor.principal hF u).support, min 0 (P.ord (u : F)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ ↦ by omega
  omega

end SUnitsAndValuations

/-! ### 2. Multiplicative independence modulo constants -/

section MultiplicativeIndependence

/-- Two elements `α, β : F` of an extension `F / k` are **multiplicatively independent** (modulo
constants) if `α ^ r * β ^ s ∈ k` for `r, s : ℤ` implies `r = 0` and `s = 0`. -/
def AreMulIndepModConstants (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]
    (α β : F) : Prop :=
  ∀ r s : ℤ, α ^ r * β ^ s ∈ Set.range (algebraMap k F) → r = 0 ∧ s = 0

/-- Definitional formula for `AreMulIndepModConstants`. -/
theorem areMulIndepModConstants_def (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F]
    (α β : F) :
    AreMulIndepModConstants k α β =
      (∀ r s : ℤ, α ^ r * β ^ s ∈ Set.range (algebraMap k F) → r = 0 ∧ s = 0) := by
  rw [AreMulIndepModConstants]

@[simp, grind =]
theorem areMulIndepModConstants_iff {k F : Type*} [Field k] [Field F] [Algebra k F] {α β : F} :
    AreMulIndepModConstants k α β ↔
      ∀ r s : ℤ, α ^ r * β ^ s ∈ Set.range (algebraMap k F) → r = 0 ∧ s = 0 := by
  rw [areMulIndepModConstants_def]

/-- Symmetry of `AreMulIndepModConstants`. -/
theorem AreMulIndepModConstants.symm {k F : Type*} [Field k] [Field F] [Algebra k F] {α β : F}
    (h : AreMulIndepModConstants k α β) :
    AreMulIndepModConstants k β α := by
  rw [areMulIndepModConstants_iff] at h ⊢
  intro r s hrs
  exact (h s r (by simpa only [mul_comm] using hrs)).symm

/-- If `α` and `β` are multiplicatively independent modulo `k`, then `α ≠ 0`. -/
theorem AreMulIndepModConstants.left_ne_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α β : F} (h : AreMulIndepModConstants k α β) :
    α ≠ 0 := by
  rintro rfl
  have h10 := (areMulIndepModConstants_iff.mp h) 1 0 ⟨0, by simp⟩
  exact one_ne_zero h10.1

/-- If `α` and `β` are multiplicatively independent modulo `k`, then `β ≠ 0`. -/
theorem AreMulIndepModConstants.right_ne_zero {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α β : F} (h : AreMulIndepModConstants k α β) :
    β ≠ 0 :=
  h.symm.left_ne_zero

/-- Equivalence between `AreMulIndepModConstants` on coerced units `(u : F), (v : F)` and the
canonical `TauCeti.IsMulIndepModConstants k F u v` predicate. -/
theorem areMulIndepModConstants_coe_units {k F : Type*} [Field k] [Field F] [Algebra k F]
    {u v : Fˣ} :
    AreMulIndepModConstants k (u : F) (v : F) ↔ IsMulIndepModConstants k F u v := by
  rw [areMulIndepModConstants_iff, isMulIndepModConstants_iff]
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]

/-- Upgrades `AreMulIndepModConstants k α β` on `F` to `TauCeti.IsMulIndepModConstants` on `Fˣ`. -/
theorem AreMulIndepModConstants.toIsMulIndepModConstants {k F : Type*} [Field k] [Field F]
    [Algebra k F] {α β : F} (h : AreMulIndepModConstants k α β) :
    IsMulIndepModConstants k F (Units.mk0 α h.left_ne_zero) (Units.mk0 β h.right_ne_zero) := by
  rw [← areMulIndepModConstants_coe_units, Units.val_mk0, Units.val_mk0]
  exact h

/-- If `α` and `β` are multiplicatively independent modulo `k`, then `α ∉ k`. -/
theorem AreMulIndepModConstants.left_notMem_range {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α β : F} (h : AreMulIndepModConstants k α β) :
    α ∉ Set.range (algebraMap k F) := by
  simpa only [Units.val_mk0] using h.toIsMulIndepModConstants.left_notMem_range

/-- If `α` and `β` are multiplicatively independent modulo `k`, then `β ∉ k`. -/
theorem AreMulIndepModConstants.right_notMem_range {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α β : F} (h : AreMulIndepModConstants k α β) :
    β ∉ Set.range (algebraMap k F) :=
  h.symm.left_notMem_range

/-- If `α` and `β` are multiplicatively independent modulo `k`, then `α / β ∉ k`. -/
theorem AreMulIndepModConstants.div_notMem_range {k F : Type*} [Field k] [Field F] [Algebra k F]
    {α β : F} (h : AreMulIndepModConstants k α β) :
    α / β ∉ Set.range (algebraMap k F) := by
  intro hdiv
  have h1 := (areMulIndepModConstants_iff.mp h) 1 (-1)
    (by simpa only [zpow_one, zpow_neg_one, ← div_eq_mul_inv] using hdiv)
  exact one_ne_zero h1.1

end MultiplicativeIndependence

/-! ### 3. Simple linear recurrence sequences in Binet representation -/

section SimpleLinearRecurrence

/-- A **simple linear recurrence sequence** $G_n = f_1 \alpha_1^n + \cdots + f_d \alpha_d^n$ of
order `d` over a field `F`, given in Binet form with nonzero constant coefficients `coeff i ≠ 0`
and pairwise distinct nonzero characteristic roots `root i ≠ 0`. -/
@[ext]
structure SimpleLinearRecurrence (F : Type*) [Field F] (d : ℕ) where
  /-- The constant Binet coefficients $f_1, \dots, f_d \in F \setminus \{0\}$. -/
  coeff : Fin d → F
  /-- The characteristic roots $\alpha_1, \dots, \alpha_d \in F \setminus \{0\}$. -/
  root : Fin d → F
  /-- Every Binet coefficient $f_i$ is nonzero. -/
  coeff_ne_zero : ∀ i : Fin d, coeff i ≠ 0
  /-- Every characteristic root $\alpha_i$ is nonzero. -/
  root_ne_zero : ∀ i : Fin d, root i ≠ 0
  /-- The characteristic roots $\alpha_i$ are pairwise distinct. -/
  root_injective : Function.Injective root

namespace SimpleLinearRecurrence

section Field

variable {F : Type*} [Field F] {d : ℕ}

/-- Evaluates the simple linear recurrence sequence $G$ at $n \in \mathbb{N}$ via its Binet
representation $G_n = \sum_{i=1}^d f_i \alpha_i^n$. -/
def eval (G : SimpleLinearRecurrence F d) (n : ℕ) : F :=
  ∑ i : Fin d, G.coeff i * G.root i ^ n

instance instCoeFun : CoeFun (SimpleLinearRecurrence F d) (fun _ ↦ ℕ → F) where
  coe := eval

/-- Definitional formula for `SimpleLinearRecurrence.eval`. -/
theorem eval_def (G : SimpleLinearRecurrence F d) (n : ℕ) :
    G.eval n = ∑ i : Fin d, G.coeff i * G.root i ^ n := by
  rw [eval]

@[simp, grind =]
theorem coe_apply (G : SimpleLinearRecurrence F d) (n : ℕ) :
    G n = ∑ i : Fin d, G.coeff i * G.root i ^ n := by
  rfl

/-- The $i$-th Binet coefficient $f_i$ packaged as a unit in `Fˣ`. -/
def coeffUnit (G : SimpleLinearRecurrence F d) (i : Fin d) : Fˣ :=
  Units.mk0 (G.coeff i) (G.coeff_ne_zero i)

@[simp]
theorem coe_coeffUnit (G : SimpleLinearRecurrence F d) (i : Fin d) :
    (G.coeffUnit i : F) = G.coeff i :=
  Units.val_mk0 (G.coeff_ne_zero i)

/-- The $i$-th characteristic root $\alpha_i$ packaged as a unit in `Fˣ`. -/
def rootUnit (G : SimpleLinearRecurrence F d) (i : Fin d) : Fˣ :=
  Units.mk0 (G.root i) (G.root_ne_zero i)

@[simp]
theorem coe_rootUnit (G : SimpleLinearRecurrence F d) (i : Fin d) :
    (G.rootUnit i : F) = G.root i :=
  Units.val_mk0 (G.root_ne_zero i)

/-- The $i$-th Binet summand $f_i \alpha_i^n$ at index $n \in \mathbb{N}$ packaged as a unit in
`Fˣ`. -/
def termUnit (G : SimpleLinearRecurrence F d) (n : ℕ) (i : Fin d) : Fˣ :=
  G.coeffUnit i * G.rootUnit i ^ n

@[simp]
theorem coe_termUnit (G : SimpleLinearRecurrence F d) (n : ℕ) (i : Fin d) :
    (G.termUnit n i : F) = G.coeff i * G.root i ^ n := by
  simp [termUnit]

/-- Sum of `G.termUnit n i` over `i : Fin d` equals `G n`. -/
theorem sum_coe_termUnit (G : SimpleLinearRecurrence F d) (n : ℕ) :
    ∑ i : Fin d, (G.termUnit n i : F) = G n := by
  simp

/-- The monic characteristic polynomial $\prod_{i=1}^d (X - \alpha_i) \in F[X]$ of $G$. -/
def binetCharPoly (G : SimpleLinearRecurrence F d) : F[X] :=
  ∏ i : Fin d, (Polynomial.X - Polynomial.C (G.root i))

/-- Definitional formula for `binetCharPoly`. -/
theorem binetCharPoly_def (G : SimpleLinearRecurrence F d) :
    G.binetCharPoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (G.root i)) := by
  rw [binetCharPoly]

/-- The Binet characteristic polynomial `G.binetCharPoly` is monic. -/
theorem monic_binetCharPoly (G : SimpleLinearRecurrence F d) : G.binetCharPoly.Monic := by
  rw [binetCharPoly_def]
  exact Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (G.root i)

/-- The Binet characteristic polynomial `G.binetCharPoly` has degree `d`. -/
theorem natDegree_binetCharPoly (G : SimpleLinearRecurrence F d) :
    G.binetCharPoly.natDegree = d := by
  rw [binetCharPoly_def,
    Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (G.root i)]
  simp

/-- The canonical homogeneous `LinearRecurrence F` of order `d` whose characteristic polynomial is
`G.binetCharPoly = ∏ i, (X - G.root i)`. -/
def toLinearRecurrence (G : SimpleLinearRecurrence F d) : LinearRecurrence F where
  order := d
  coeffs j := -G.binetCharPoly.coeff j

@[simp]
theorem order_toLinearRecurrence (G : SimpleLinearRecurrence F d) :
    G.toLinearRecurrence.order = d := by
  rfl

@[simp]
theorem charPoly_toLinearRecurrence (G : SimpleLinearRecurrence F d) :
    G.toLinearRecurrence.charPoly = G.binetCharPoly := by
  ext m
  rw [LinearRecurrence.charPoly, Polynomial.coeff_sub, Polynomial.coeff_monomial,
    Polynomial.finsetSum_coeff]
  dsimp only [toLinearRecurrence]
  simp only [Finsupp.single_apply, Polynomial.coeff_monomial]
  rcases lt_trichotomy m d with hlt | heq | hgt
  · have hmd : d ≠ m := hlt.ne'
    simp only [hmd, ↓reduceIte, zero_sub]
    have hsum : (∑ x : Fin d, if (x : ℕ) = m then -G.binetCharPoly.coeff (x : ℕ) else 0) =
        -G.binetCharPoly.coeff m := by
      rw [Finset.sum_eq_single ⟨m, hlt⟩]
      · simp
      · intro b _ hb
        simp [Fin.val_ne_of_ne hb]
      · intro hm
        exact absurd (Finset.mem_univ _) hm
    exact (congrArg Neg.neg hsum).trans (neg_neg _)
  · rw [heq]
    simp only [↓reduceIte]
    have hsum : (∑ x : Fin d, if (x : ℕ) = d then -G.binetCharPoly.coeff (x : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [x.isLt.ne]
    have hd := G.natDegree_binetCharPoly
    have hm := G.monic_binetCharPoly.leadingCoeff
    rw [Polynomial.leadingCoeff, hd] at hm
    exact (congrArg (1 - ·) hsum).trans ((sub_zero 1).trans hm.symm)
  · have hmd : d ≠ m := hgt.ne
    simp only [hmd, ↓reduceIte]
    have hsum : (∑ x : Fin d, if (x : ℕ) = m then -G.binetCharPoly.coeff (x : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [(x.isLt.trans hgt).ne]
    exact (congrArg (0 - ·) hsum).trans ((sub_zero 0).trans
      (Polynomial.coeff_eq_zero_of_natDegree_lt (G.natDegree_binetCharPoly.trans_lt hgt)).symm)

/-- Every simple linear recurrence sequence in Binet form satisfies its associated homogeneous
`LinearRecurrence F` of order `d`. -/
theorem isSolution_toLinearRecurrence (G : SimpleLinearRecurrence F d) :
    G.toLinearRecurrence.IsSolution G := by
  rw [LinearRecurrence.is_sol_iff_mem_solSpace]
  have hfn : (G : ℕ → F) = ∑ i : Fin d, G.coeff i • (fun n : ℕ ↦ G.root i ^ n) := by
    ext n
    simp [Finset.sum_apply, smul_eq_mul]
  rw [hfn]
  refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
  rw [← LinearRecurrence.is_sol_iff_mem_solSpace, LinearRecurrence.geom_sol_iff_root_charPoly,
    charPoly_toLinearRecurrence, Polynomial.IsRoot.def, binetCharPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

end Field

section FunctionField

/-- Over a function field `F / k`, a simple linear recurrence sequence $G_n$ is **non-degenerate**
if no quotient $\alpha_i / \alpha_j$ for $i \neq j$ lies in the constant field `k`. -/
def IsNondegenerate (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] {d : ℕ}
    (G : SimpleLinearRecurrence F d) : Prop :=
  ∀ i j : Fin d, i ≠ j → G.root i / G.root j ∉ Set.range (algebraMap k F)

/-- Definitional formula for `SimpleLinearRecurrence.IsNondegenerate`. -/
theorem isNondegenerate_def (k : Type*) [Field k] {F : Type*} [Field F] [Algebra k F] {d : ℕ}
    (G : SimpleLinearRecurrence F d) :
    G.IsNondegenerate k =
      (∀ i j : Fin d, i ≠ j → G.root i / G.root j ∉ Set.range (algebraMap k F)) := by
  rw [IsNondegenerate]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {d : ℕ}

@[simp, grind =]
theorem isNondegenerate_iff {G : SimpleLinearRecurrence F d} :
    G.IsNondegenerate k ↔
      ∀ i j : Fin d, i ≠ j → G.root i / G.root j ∉ Set.range (algebraMap k F) := by
  rw [isNondegenerate_def]

/-- When `k` is integrally closed in the function field `F / k`, non-degeneracy of `G` implies
`1 ≤ globalHeight hF (G.rootUnit i / G.rootUnit j)` for all `i ≠ j`. -/
theorem IsNondegenerate.one_le_globalHeight_div (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {G : SimpleLinearRecurrence F d}
    (hnondeg : G.IsNondegenerate k) {i j : Fin d} (hij : i ≠ j) :
    1 ≤ Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) := by
  have hne : Divisor.globalHeight hF (G.rootUnit i / G.rootUnit j) ≠ 0 := by
    rw [ne_eq, Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF hex]
    simpa [Units.val_div_eq_div_val] using hnondeg i j hij
  omega

/-- If no characteristic root $\alpha_i$ lies in `k` and `k` is integrally closed in `F / k`, then
`1 + G.root i ^ b ≠ 0` for every positive exponent `b ≥ 1`. -/
theorem one_add_root_pow_ne_zero (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {G : SimpleLinearRecurrence F d} (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F))
    {b : ℕ} (hb : 1 ≤ b) (i : Fin d) :
    1 + G.root i ^ b ≠ 0 := by
  intro hzero
  have hpow : G.root i ^ b = -1 := eq_neg_of_add_eq_zero_right hzero
  have hu : G.rootUnit i ^ b = -1 := by
    ext
    simpa using hpow
  have hh0 : Divisor.globalHeight hF (G.rootUnit i ^ b) = 0 := by
    rw [hu, Divisor.globalHeight_neg_units]
    exact (Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF hex 1).mpr ⟨1, map_one _⟩
  rw [Divisor.globalHeight_pow] at hh0
  have hhi0 : Divisor.globalHeight hF (G.rootUnit i) = 0 :=
    (mul_eq_zero.mp hh0).resolve_left (by omega)
  exact hroots i ((Divisor.globalHeight_eq_zero_iff_mem_range_algebraMap hF hex _).mp hhi0)

/-- The shifted-sum simple linear recurrence sequence
$G^{(b)}_m = \sum_{i=1}^d f_i (1 + \alpha_i^b) \alpha_i^m = G_{m+b} + G_m$ of order `d` for `b ≥ 1`
when no characteristic root of `G` lies in `k`. -/
def shiftSum (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (G : SimpleLinearRecurrence F d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) {b : ℕ} (hb : 1 ≤ b) :
    SimpleLinearRecurrence F d where
  coeff i := G.coeff i * (1 + G.root i ^ b)
  root := G.root
  coeff_ne_zero i := mul_ne_zero (G.coeff_ne_zero i) (one_add_root_pow_ne_zero hF hex hroots hb i)
  root_ne_zero := G.root_ne_zero
  root_injective := G.root_injective

@[simp]
theorem coeff_shiftSum (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (G : SimpleLinearRecurrence F d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) {b : ℕ} (hb : 1 ≤ b)
    (i : Fin d) :
    (G.shiftSum hF hex hroots hb).coeff i = G.coeff i * (1 + G.root i ^ b) := by
  rfl

@[simp]
theorem root_shiftSum (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (G : SimpleLinearRecurrence F d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) {b : ℕ} (hb : 1 ≤ b) :
    (G.shiftSum hF hex hroots hb).root = G.root := by
  rfl

/-- Evaluating `G.shiftSum` at `m` equals `G (m + b) + G m`. -/
theorem shiftSum_apply (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (G : SimpleLinearRecurrence F d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) {b : ℕ} (hb : 1 ≤ b) (m : ℕ) :
    G.shiftSum hF hex hroots hb m = G (m + b) + G m := by
  simp only [coe_apply, coeff_shiftSum, root_shiftSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_add]
  ring

/-- `G.shiftSum` is non-degenerate if and only if `G` is non-degenerate. -/
theorem isNondegenerate_shiftSum_iff (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (G : SimpleLinearRecurrence F d)
    (hroots : ∀ i : Fin d, G.root i ∉ Set.range (algebraMap k F)) {b : ℕ} (hb : 1 ≤ b) :
    (G.shiftSum hF hex hroots hb).IsNondegenerate k ↔ G.IsNondegenerate k := by
  simp [isNondegenerate_iff]

end FunctionField

end SimpleLinearRecurrence

end SimpleLinearRecurrence

end Papers.arxiv_2111_05085
