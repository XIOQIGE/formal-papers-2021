module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Homotopy.RelativeTopologicalComplexity
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Homotopy.Basic

import Mathlib.Topology.Maps.Proper.Basic

/-!
# Symmetric Topological Complexity and Symmetric Homotopies

This module formalizes the foundational definitions and homotopy characterizations in Section 2 of
Amit Kumar Paul and Debasis Sen, *Simplicial and combinatorial versions of higher symmetric
topological complexity* (`arXiv:2104.03038`, v1).

## Main declarations

- `Papers.arxiv_2104_03038.WedgeIntervals`: the wedge $I_n$ of $n$ unit intervals at $0$.
- `Papers.arxiv_2104_03038.pathEvalMap` and `Papers.arxiv_2104_03038.pathEvalContinuousMap`:
  the endpoint evaluation map $e_n : C(I_n, X) \to (\mathrm{Fin}\, n \to X)$.
- `Papers.arxiv_2104_03038.sectionalCategory` and
  `Papers.arxiv_2104_03038.equivariantSectionalCategory`: ordinary and $G$-equivariant
  sectional category, bridged to `TauCeti.strictSectionalCategoryCount`.
- `Papers.arxiv_2104_03038.topologicalComplexity` and
  `Papers.arxiv_2104_03038.symmetricTC`: higher topological complexity $\mathsf{TC}_n(X)$ and
  higher symmetric topological complexity $\mathsf{TC}^\Sigma_n(X)$.
- `Papers.arxiv_2104_03038.homotopicFamily_iff_exists_wedgeHomotopy`: equivalence between
  pairwise homotopy of $n$ maps and homotopy on $X \times I_n$.
- `Papers.arxiv_2104_03038.SymmetricallyHomotopic`: symmetric homotopy of $n$ maps from a
  $\Sigma_n$-space.
- `Papers.arxiv_2104_03038.symmetricallyHomotopic_proj_iff_exists_equivariantSection` and
  `Papers.arxiv_2104_03038.symmetricTC_eq_sInf_symmetricallyHomotopic`: local symmetric-section
  equivalence and cover characterization of $\mathsf{TC}^\Sigma_n(X)$.
- `Papers.arxiv_2104_03038.symmetricTC_congr_of_homotopyEquiv`: homotopy invariance of
  $\mathsf{TC}^\Sigma_n(X)$.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`):
  - Section 2 (Equations (1)–(2), Definition 2.5, Lemma 2.6, Remark 2.7): `WedgeIntervals`,
    `pathEvalMap`, `sectionalCategory`, `equivariantSectionalCategory`, `topologicalComplexity`,
    `symmetricTC`, `homotopicFamily_iff_exists_wedgeHomotopy`, `SymmetricallyHomotopic`,
    `symmetricallyHomotopic_proj_iff_exists_equivariantSection`,
    `symmetricTC_eq_sInf_symmetricallyHomotopic`, `symmetricTC_congr_of_homotopyEquiv`.

## Formalization notes

- Section 2 (`main.tex` lines 225–226 and Definition 2.5, lines 253–257): under standard
  permutation composition $(g' \circ g)(j) = g'(g(j))$, the formula
  $g(x_1, \dots, x_n) = (x_{g(1)}, \dots, x_{g(n)})$ defines a right action rather than a left
  action for $n \ge 3$ (`not_leftMulAction_permRightTuple`), and for any left $\Sigma_n$-action the
  relation $f_j(g \cdot x) = f_{g(j)}(x)$ forces all $f_j$ to coincide for $n \ge 3$
  (`eq_of_leftAction_rightFormula`). Using the standard left action $(g \cdot x)_j = x_{g^{-1}(j)}$
  (`permActTuple`) with $f_{g(j)}(g \cdot x) = f_j(x)$ and $H(g \cdot x, g \cdot w) = H(x, w)$
  yields the intended equivariance for all $n$ while preserving $\mathsf{TC}^\Sigma_n(X)$
  (`symmetricTC_eq_rightActionSectionalCategory`). See `README.md#formalization-notes`.
-/

public section

open Set Topology Filter unitInterval
open scoped ENNReal

namespace Papers.arxiv_2104_03038

/-! ### 1. Wedge of `n` Intervals `I_n` -/

section Wedge

/-- Equivalence relation on `[0, 1] × Fin n` identifying `(0, j)` with `(0, j')` for all `j, j'`. -/
def wedgeSetoid (n : ℕ) : Setoid (unitInterval × Fin n) where
  r a b := (a.1 = b.1 ∧ a.2 = b.2) ∨ ((a.1 : ℝ) = 0 ∧ (b.1 : ℝ) = 0)
  iseqv :=
    { refl := fun _ ↦ Or.inl ⟨rfl, rfl⟩
      symm := fun
        | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1.symm, h2.symm⟩
        | Or.inr ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩
      trans := fun
        | Or.inl ⟨h1, h2⟩, Or.inl ⟨h3, h4⟩ => Or.inl ⟨h1.trans h3, h2.trans h4⟩
        | Or.inl ⟨h1, _⟩, Or.inr ⟨h3, h4⟩ => Or.inr ⟨h1 ▸ h3, h4⟩
        | Or.inr ⟨h1, h2⟩, Or.inl ⟨h3, _⟩ => Or.inr ⟨h1, h3 ▸ h2⟩
        | Or.inr ⟨h1, _⟩, Or.inr ⟨_, h4⟩ => Or.inr ⟨h1, h4⟩ }

/-- The wedge $I_n$ of $n$ unit intervals $[0, 1]_j$ ($j \in \mathrm{Fin}\, n$) with all left
endpoints $(0, j)$ identified. -/
@[expose] def WedgeIntervals (n : ℕ) : Type := Quotient (wedgeSetoid n)

/-- Quotient topology on `WedgeIntervals n`. -/
instance instTopologicalSpaceWedgeIntervals (n : ℕ) :
    TopologicalSpace (WedgeIntervals n) :=
  instTopologicalSpaceQuotient

/-- Compactness of `WedgeIntervals n`. -/
instance instCompactSpaceWedgeIntervals (n : ℕ) : CompactSpace (WedgeIntervals n) :=
  Quotient.compactSpace

/-- The point $t_j \in I_n$ on the $j$-th interval at parameter $t \in [0, 1]$. -/
@[expose] def wedgeMk (n : ℕ) (t : unitInterval) (j : Fin n) : WedgeIntervals n :=
  Quotient.mk (wedgeSetoid n) (t, j)

/-- The common wedge point $0 \in I_n$ (for $n > 0$). -/
def wedgeZero (n : ℕ) [NeZero n] : WedgeIntervals n :=
  wedgeMk n 0 0

/-- At $t = 0$, all branches $0_j$ coincide in `WedgeIntervals n`. -/
theorem wedgeMk_zero (n : ℕ) (j₁ j₂ : Fin n) :
    wedgeMk n 0 j₁ = wedgeMk n 0 j₂ :=
  Quotient.sound (Or.inr ⟨rfl, rfl⟩)

/-- Characterization of equality of points `wedgeMk n t j` in `WedgeIntervals n`. -/
theorem wedgeMk_eq_iff {n : ℕ} {t₁ t₂ : unitInterval} {j₁ j₂ : Fin n} :
    wedgeMk n t₁ j₁ = wedgeMk n t₂ j₂ ↔
      (t₁ = t₂ ∧ j₁ = j₂) ∨ ((t₁ : ℝ) = 0 ∧ (t₂ : ℝ) = 0) :=
  Quotient.eq

/-- Continuity of the $j$-th branch inclusion `t ↦ t_j` into `WedgeIntervals n`. -/
theorem continuous_wedgeMk (n : ℕ) (j : Fin n) :
    Continuous (fun t : unitInterval ↦ wedgeMk n t j) :=
  continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)

private def wedgeEmbedFun (n : ℕ) : unitInterval × Fin n → (Fin n → ℝ) :=
  fun p ↦ Pi.single p.2 (p.1 : ℝ)

private theorem wedgeEmbedFun_resp (n : ℕ) (a b : unitInterval × Fin n)
    (h : (wedgeSetoid n).r a b) : wedgeEmbedFun n a = wedgeEmbedFun n b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [wedgeEmbedFun, h1, h2]
  · ext i
    simp [wedgeEmbedFun, Pi.single_apply, h1, h2]

private def wedgeEmbed (n : ℕ) : WedgeIntervals n → (Fin n → ℝ) :=
  Quotient.lift (wedgeEmbedFun n) (wedgeEmbedFun_resp n)

private theorem continuous_wedgeEmbed (n : ℕ) : Continuous (wedgeEmbed n) := by
  refine Continuous.quotient_lift ?_ (wedgeEmbedFun_resp n)
  rw [continuous_prod_of_discrete_right]
  intro j
  apply continuous_pi
  intro i
  by_cases hji : j = i
  · subst hji
    simpa [wedgeEmbedFun] using continuous_subtype_val
  · have hne : i ≠ j := Ne.symm hji
    simpa [wedgeEmbedFun, hne] using
      (continuous_const : Continuous (fun _ : unitInterval ↦ (0 : ℝ)))

private theorem injective_wedgeEmbed (n : ℕ) : Function.Injective (wedgeEmbed n) := by
  intro w₁ w₂
  refine Quotient.inductionOn₂ w₁ w₂ fun a b hab ↦ Quotient.sound ?_
  by_cases hj : a.2 = b.2
  · have hval : (a.1 : ℝ) = (b.1 : ℝ) := by
      have := congrFun hab a.2
      simpa [wedgeEmbed, wedgeEmbedFun, hj] using this
    exact Or.inl ⟨Subtype.ext hval, hj⟩
  · have ha0 : (a.1 : ℝ) = 0 := by
      have := congrFun hab a.2
      simpa [wedgeEmbed, wedgeEmbedFun, hj] using this
    have hb0 : (0 : ℝ) = (b.1 : ℝ) := by
      have := congrFun hab b.2
      simpa [wedgeEmbed, wedgeEmbedFun, Ne.symm hj] using this
    exact Or.inr ⟨ha0, hb0.symm⟩

/-- `WedgeIntervals n` is Hausdorff via its coordinate embedding into `Fin n → ℝ`. -/
instance instT2SpaceWedgeIntervals (n : ℕ) : T2Space (WedgeIntervals n) :=
  T2Space.of_injective_continuous (injective_wedgeEmbed n) (continuous_wedgeEmbed n)

/-- `WedgeIntervals n` is locally compact. -/
instance instLocallyCompactSpaceWedgeIntervals (n : ℕ) :
    LocallyCompactSpace (WedgeIntervals n) :=
  inferInstance

/-- `WedgeIntervals n` is second-countable. -/
instance instSecondCountableWedgeIntervals (n : ℕ) :
    SecondCountableTopology (WedgeIntervals n) :=
  ((continuous_wedgeEmbed n).isClosedEmbedding
    (injective_wedgeEmbed n)).isInducing.secondCountableTopology

/-- `WedgeIntervals n` is metrizable via its embedding into `Fin n → ℝ`. -/
instance instMetrizableSpaceWedgeIntervals (n : ℕ) :
    TopologicalSpace.MetrizableSpace (WedgeIntervals n) :=
  ((continuous_wedgeEmbed n).isClosedEmbedding
    (injective_wedgeEmbed n)).isEmbedding.metrizableSpace

/-- Universal property for continuous maps out of `WedgeIntervals n`: a family of continuous maps
`f j : unitInterval → Y` with equal values at `0` glues to a continuous map `WedgeIntervals n → Y`.
-/
def wedgeLift {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(unitInterval, Y)) (h0 : ∀ j₁ j₂ : Fin n, f j₁ 0 = f j₂ 0) :
    C(WedgeIntervals n, Y) where
  toFun := Quotient.lift (fun p : unitInterval × Fin n ↦ f p.2 p.1) fun a b h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have ha : a.1 = 0 := Subtype.ext h1
      have hb : b.1 = 0 := Subtype.ext h2
      rw [ha, hb]
      exact h0 a.2 b.2
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    rw [continuous_prod_of_discrete_right]
    intro j
    exact (f j).continuous

@[simp]
theorem wedgeLift_apply {Y : Type*} [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(unitInterval, Y)) (h0 : ∀ j₁ j₂ : Fin n, f j₁ 0 = f j₂ 0)
    (t : unitInterval) (j : Fin n) :
    wedgeLift f h0 (wedgeMk n t j) = f j t := by
  rfl

private theorem isQuotientMap_id_prod_wedgeMk (Z : Type*) [TopologicalSpace Z] (n : ℕ) :
    Topology.IsQuotientMap (fun p : Z × (unitInterval × Fin n) ↦ (p.1, wedgeMk n p.2.1 p.2.2)) := by
  let q : unitInterval × Fin n → WedgeIntervals n := fun p ↦ wedgeMk n p.1 p.2
  have hcont : Continuous q := continuous_quotient_mk'
  have hsurj : Function.Surjective q := fun w ↦ Quotient.inductionOn w fun a ↦ ⟨a, rfl⟩
  have hprop : IsProperMap q := hcont.isProperMap
  have hprod_prop : IsProperMap (Prod.map (id : Z → Z) q) := isProperMap_id.prodMap hprop
  exact hprod_prop.isClosedMap.isQuotientMap (continuous_id.prodMap hcont)
    (Function.surjective_id.prodMap hsurj)

/-- Parameterized universal property for continuous maps out of `Z × WedgeIntervals n`. -/
def wedgeParamLift {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(Z × unitInterval, Y))
    (h0 : ∀ (z : Z) (j₁ j₂ : Fin n), f j₁ (z, 0) = f j₂ (z, 0)) :
    C(Z × WedgeIntervals n, Y) where
  toFun p := Quotient.lift (fun q : unitInterval × Fin n ↦ f q.2 (p.1, q.1)) (fun a b h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · have ha : a.1 = 0 := Subtype.ext h1
      have hb : b.1 = 0 := Subtype.ext h2
      rw [ha, hb]
      exact h0 p.1 a.2 b.2) p.2
  continuous_toFun := by
    rw [(isQuotientMap_id_prod_wedgeMk Z n).continuous_iff]
    have hcur : Continuous (fun q : (Z × unitInterval) × Fin n ↦ f q.2 q.1) := by
      rw [continuous_prod_of_discrete_right]
      intro j
      exact (f j).continuous
    exact hcur.comp (Homeomorph.prodAssoc Z unitInterval (Fin n)).symm.continuous

@[simp]
theorem wedgeParamLift_apply {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(Z × unitInterval, Y))
    (h0 : ∀ (z : Z) (j₁ j₂ : Fin n), f j₁ (z, 0) = f j₂ (z, 0))
    (z : Z) (t : unitInterval) (j : Fin n) :
    wedgeParamLift f h0 (z, wedgeMk n t j) = f j (z, t) := by
  rfl

/-! ### 2. Symmetric Group Actions on `I_n`, `X^n`, and `C(I_n, X)` -/

/-- Left action of `Equiv.Perm (Fin n)` on `WedgeIntervals n` permuting branches:
$g \cdot t_j = t_{g(j)}$. -/
instance instMulActionPermWedgeIntervals (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (WedgeIntervals n) where
  smul g := Quotient.lift (fun p ↦ wedgeMk n p.1 (g p.2)) fun a b h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · exact Quotient.sound (Or.inr ⟨h1, h2⟩)
  one_smul w := Quotient.inductionOn w fun _ ↦ rfl
  mul_smul g₁ g₂ w := Quotient.inductionOn w fun _ ↦ rfl

@[simp]
theorem perm_smul_wedgeMk {n : ℕ} (g : Equiv.Perm (Fin n)) (t : unitInterval) (j : Fin n) :
    g • wedgeMk n t j = wedgeMk n t (g j) := by
  rfl

@[simp]
theorem perm_smul_wedgeZero {n : ℕ} [NeZero n] (g : Equiv.Perm (Fin n)) :
    g • wedgeZero n = wedgeZero n := by
  dsimp [wedgeZero]
  rw [perm_smul_wedgeMk]
  exact wedgeMk_zero n (g 0) 0

/-- Each permutation acts continuously on `WedgeIntervals n`. -/
instance instContinuousConstSMulPermWedgeIntervals (n : ℕ) :
    ContinuousConstSMul (Equiv.Perm (Fin n)) (WedgeIntervals n) where
  continuous_const_smul g := by
    refine Continuous.quotient_lift ?_ _
    rw [continuous_prod_of_discrete_right]
    intro j
    exact continuous_wedgeMk n (g j)

/-- Left permutation action of `Equiv.Perm (Fin n)` on `Fin n → X` given by
$(g \cdot x)_j = x_{g^{-1}(j)}$, equivalently $(g \cdot x)_{g(j)} = x_j$. -/
def permActTuple {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X) : Fin n → X :=
  fun j ↦ x (g⁻¹ j)

theorem permActTuple_def {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X) :
    permActTuple g x = fun j ↦ x (g⁻¹ j) := by
  rfl

@[simp]
theorem permActTuple_apply {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X)
    (j : Fin n) : permActTuple g x j = x (g⁻¹ j) := by
  rfl

theorem permActTuple_apply_self {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X)
    (j : Fin n) : permActTuple g x (g j) = x j := by
  simp [permActTuple]

@[simp]
theorem one_permActTuple {X : Type*} {n : ℕ} (x : Fin n → X) :
    permActTuple 1 x = x := by
  rfl

/-- Associativity of `permActTuple` as a left group action of `Equiv.Perm (Fin n)`. -/
theorem mul_permActTuple {X : Type*} {n : ℕ} (g₁ g₂ : Equiv.Perm (Fin n)) (x : Fin n → X) :
    permActTuple (g₁ * g₂) x = permActTuple g₁ (permActTuple g₂ x) := by
  ext j
  simp [permActTuple, mul_inv_rev]

@[simp]
theorem inv_permActTuple_self {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X) :
    permActTuple g⁻¹ (permActTuple g x) = x := by
  rw [← mul_permActTuple, inv_mul_cancel, one_permActTuple]

@[simp]
theorem permActTuple_inv_self {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X) :
    permActTuple g (permActTuple g⁻¹ x) = x := by
  rw [← mul_permActTuple, mul_inv_cancel, one_permActTuple]

/-- Continuity of `permActTuple g` on `Fin n → X`. -/
theorem continuous_permActTuple {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) : Continuous (permActTuple (X := X) g) :=
  continuous_pi fun j ↦ continuous_apply (g⁻¹ j)

/-- Left permutation action of `Equiv.Perm (Fin n)` on `C(WedgeIntervals n, X)` given by
$(g \cdot \alpha)(w) = \alpha(g^{-1} \cdot w)$, so $(g \cdot \alpha)(t_{g(j)}) = \alpha(t_j)$. -/
def permActPath {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) : C(WedgeIntervals n, X) :=
  α.comp ⟨fun w ↦ g⁻¹ • w, continuous_const_smul g⁻¹⟩

@[simp]
theorem permActPath_apply {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) (w : WedgeIntervals n) :
    permActPath g α w = α (g⁻¹ • w) := by
  rfl

theorem permActPath_apply_wedgeMk {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) (t : unitInterval) (j : Fin n) :
    permActPath g α (wedgeMk n t (g j)) = α (wedgeMk n t j) := by
  simp [permActPath]

@[simp]
theorem one_permActPath {X : Type*} [TopologicalSpace X] {n : ℕ} (α : C(WedgeIntervals n, X)) :
    permActPath 1 α = α := by
  ext w
  simp [permActPath]

/-- Associativity of `permActPath` as a left group action of `Equiv.Perm (Fin n)`. -/
theorem mul_permActPath {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g₁ g₂ : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) :
    permActPath (g₁ * g₂) α = permActPath g₁ (permActPath g₂ α) := by
  ext w
  simp [permActPath, mul_inv_rev, mul_smul]

/-- Continuity of `permActPath g` in the compact-open topology on `C(WedgeIntervals n, X)`. -/
theorem continuous_permActPath {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) : Continuous (permActPath (X := X) g) :=
  ContinuousMap.continuous_precomp ⟨fun w ↦ g⁻¹ • w, continuous_const_smul g⁻¹⟩

/-- Endpoint evaluation map $e_n : C(I_n, X) \to X^n$, $\alpha \mapsto (\alpha(1_j))_j$. -/
def pathEvalMap (X : Type*) [TopologicalSpace X] (n : ℕ) :
    C(WedgeIntervals n, X) → (Fin n → X) :=
  fun α j ↦ α (wedgeMk n 1 j)

theorem pathEvalMap_def (X : Type*) [TopologicalSpace X] (n : ℕ) :
    pathEvalMap X n = fun α j ↦ α (wedgeMk n 1 j) := by
  rfl

@[simp]
theorem pathEvalMap_apply {X : Type*} [TopologicalSpace X] (n : ℕ)
    (α : C(WedgeIntervals n, X)) (j : Fin n) :
    pathEvalMap X n α j = α (wedgeMk n 1 j) := by
  rfl

/-- Continuity of `pathEvalMap X n`. -/
theorem continuous_pathEvalMap (X : Type*) [TopologicalSpace X] (n : ℕ) :
    Continuous (pathEvalMap X n) :=
  continuous_pi fun _ ↦
    Continuous.comp continuous_eval (continuous_id.prodMk continuous_const)

/-- Bundled continuous endpoint evaluation map $e_n \in C(C(I_n, X), X^n)$. -/
def pathEvalContinuousMap (X : Type*) [TopologicalSpace X] (n : ℕ) :
    C(C(WedgeIntervals n, X), Fin n → X) :=
  ⟨pathEvalMap X n, continuous_pathEvalMap X n⟩

@[simp]
theorem pathEvalContinuousMap_apply {X : Type*} [TopologicalSpace X] (n : ℕ)
    (α : C(WedgeIntervals n, X)) :
    pathEvalContinuousMap X n α = pathEvalMap X n α := by
  rfl

/-- Equivariance of $e_n$ with respect to `permActPath` and `permActTuple`. -/
theorem pathEvalMap_permActPath {X : Type*} [TopologicalSpace X] (n : ℕ)
    (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) :
    pathEvalMap X n (permActPath g α) = permActTuple g (pathEvalMap X n α) := by
  ext j
  simp [pathEvalMap, permActPath, permActTuple]

end Wedge

/-! ### 3. Sectional Category and Symmetric Topological Complexity -/

section SectionalCategory

/-- A subset $U \subseteq B$ is invariant under an action `act : G → B → B`. -/
@[expose] def IsActionInvariant {G B : Type*} (act : G → B → B) (U : Set B) : Prop :=
  ∀ g : G, ∀ x ∈ U, act g x ∈ U

@[simp]
theorem isActionInvariant_iff {G B : Type*} (act : G → B → B) (U : Set B) :
    IsActionInvariant act U ↔ ∀ g : G, ∀ x ∈ U, act g x ∈ U := by
  rfl

/-- The **sectional category** $\mathrm{secat}(q)$ of a map $q : E \to B$: the least
$k \in \mathbb{N}$ such that $B$ is covered by $k$ open sets each admitting a continuous local
section of $q$, or $\top$ if no finite cover exists. -/
noncomputable def sectionalCategory {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (q : E → B) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set B) (s : ∀ i : Fin m, C(U i, E)),
    (k : ℕ∞) = m ∧ (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
    (∀ (i : Fin m) (x : U i), q (s i x) = x.1)}

theorem sectionalCategory_def {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (q : E → B) :
    sectionalCategory q =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set B) (s : ∀ i : Fin m, C(U i, E)),
        (k : ℕ∞) = m ∧ (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
        (∀ (i : Fin m) (x : U i), q (s i x) = x.1)} := by
  rfl

/-- Bridge to `TauCeti.strictSectionalCategoryCount`: for any continuous map `p : C(E, B)`,
`sectionalCategory p` agrees with `TauCeti.strictSectionalCategoryCount p univ`. -/
theorem sectionalCategory_eq_strictSectionalCategoryCount
    {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B)) :
    sectionalCategory p = TauCeti.strictSectionalCategoryCount p univ := by
  rw [sectionalCategory_def, TauCeti.strictSectionalCategoryCount_def]
  apply le_antisymm
  · refine le_iInf₂ fun m ⟨c⟩ ↦ ?_
    obtain ⟨s, hs⟩ := Classical.axiomOfChoice c.hasStrictSection
    refine sInf_le ⟨m, fun i ↦ (c.opens i : Set B), s, rfl, fun i ↦ (c.opens i).2,
      eq_univ_of_univ_subset c.subset_iUnion, ?_⟩
    intro i x
    exact DFunLike.congr_fun (hs i) x
  · refine le_sInf ?_
    rintro k ⟨m, U, s, rfl, hopen, hcov, hsec⟩
    refine iInf₂_le m ⟨{
      opens := fun i ↦ ⟨U i, hopen i⟩
      subset_iUnion := hcov ▸ Subset.rfl
      hasStrictSection := fun i ↦ ⟨s i, ContinuousMap.ext fun x ↦ hsec i x⟩ }⟩

/-- The **$G$-equivariant sectional category** $\mathrm{secat}_G(q)$ of an equivariant map
$q : E \to B$: the least $k \in \mathbb{N}$ such that $B$ is covered by $k$ $G$-invariant open
sets each admitting a continuous $G$-equivariant local section of $q$. -/
noncomputable def equivariantSectionalCategory {G E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B]
    (actE : G → E → E) (actB : G → B → B) (q : E → B) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set B) (s : ∀ i : Fin m, C(U i, E))
    (hinv : ∀ i, IsActionInvariant actB (U i)),
    (k : ℕ∞) = m ∧
    (∀ i, IsOpen (U i)) ∧
    (⋃ i, U i) = univ ∧
    (∀ (i : Fin m) (x : U i), q (s i x) = x.1) ∧
    (∀ (i : Fin m) (g : G) (x : B) (hx : x ∈ U i),
      s i ⟨actB g x, hinv i g x hx⟩ = actE g (s i ⟨x, hx⟩))}

theorem equivariantSectionalCategory_def {G E B : Type*}
    [TopologicalSpace E] [TopologicalSpace B]
    (actE : G → E → E) (actB : G → B → B) (q : E → B) :
    equivariantSectionalCategory actE actB q =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set B) (s : ∀ i : Fin m, C(U i, E))
        (hinv : ∀ i, IsActionInvariant actB (U i)),
        (k : ℕ∞) = m ∧
        (∀ i, IsOpen (U i)) ∧
        (⋃ i, U i) = univ ∧
        (∀ (i : Fin m) (x : U i), q (s i x) = x.1) ∧
        (∀ (i : Fin m) (g : G) (x : B) (hx : x ∈ U i),
          s i ⟨actB g x, hinv i g x hx⟩ = actE g (s i ⟨x, hx⟩))} := by
  rfl

/-- The **$n$-th topological complexity** $\mathsf{TC}_n(X) := \mathrm{secat}(e_n)$. -/
noncomputable def topologicalComplexity (X : Type*) [TopologicalSpace X] (n : ℕ) : ℕ∞ :=
  sectionalCategory (pathEvalMap X n)

theorem topologicalComplexity_def (X : Type*) [TopologicalSpace X] (n : ℕ) :
    topologicalComplexity X n = sectionalCategory (pathEvalMap X n) := by
  rfl

/-- Bridge expressing `topologicalComplexity X n` via `TauCeti.strictSectionalCategoryCount`. -/
theorem topologicalComplexity_eq_strictSectionalCategoryCount
    (X : Type*) [TopologicalSpace X] (n : ℕ) :
    topologicalComplexity X n =
      TauCeti.strictSectionalCategoryCount (pathEvalContinuousMap X n) univ :=
  sectionalCategory_eq_strictSectionalCategoryCount (pathEvalContinuousMap X n)

/-- The **$n$-th symmetric topological complexity**
$\mathsf{TC}^\Sigma_n(X) := \mathrm{secat}_{\Sigma_n}(e_n)$. -/
noncomputable def symmetricTC (X : Type*) [TopologicalSpace X] (n : ℕ) : ℕ∞ :=
  equivariantSectionalCategory (permActPath (X := X) (n := n))
    (permActTuple (X := X) (n := n)) (pathEvalMap X n)

theorem symmetricTC_def (X : Type*) [TopologicalSpace X] (n : ℕ) :
    symmetricTC X n =
      equivariantSectionalCategory (permActPath (X := X) (n := n))
        (permActTuple (X := X) (n := n)) (pathEvalMap X n) := by
  rfl

/-- Ordinary topological complexity is bounded above by symmetric topological complexity:
$\mathsf{TC}_n(X) \le \mathsf{TC}^\Sigma_n(X)$. -/
theorem topologicalComplexity_le_symmetricTC (X : Type*) [TopologicalSpace X] (n : ℕ) :
    topologicalComplexity X n ≤ symmetricTC X n := by
  refine sInf_le_sInf ?_
  rintro k ⟨m, U, s, _, hk, hopen, hcov, hsec, _⟩
  exact ⟨m, U, s, hk, hopen, hcov, hsec⟩

end SectionalCategory

/-! ### 4. Symmetric Homotopies and Local Section Equivalences -/

section SymmetricHomotopy

/-- A family of $n$ continuous maps $f_1, \dots, f_n : X \to Y$ belongs to a single homotopy
class. -/
def HomotopicFamily {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(X, Y)) : Prop :=
  ∀ i j : Fin n, (f i).Homotopic (f j)

@[simp]
theorem homotopicFamily_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(X, Y)) :
    HomotopicFamily f ↔ ∀ i j : Fin n, (f i).Homotopic (f j) := by
  rfl

/-- Continuous maps $f_1, \dots, f_n : X \to Y$ lie in the same homotopy class iff there exists a
continuous map $H : X \times I_n \to Y$ with $H(x, 1_j) = f_j(x)$ for all $j \in \mathrm{Fin}\, n$.
-/
theorem homotopicFamily_iff_exists_wedgeHomotopy
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : Fin n → C(X, Y)) :
    HomotopicFamily f ↔
      ∃ H : C(X × WedgeIntervals n, Y), ∀ (x : X) (j : Fin n), H (x, wedgeMk n 1 j) = f j x := by
  constructor
  · intro hf
    by_cases hn : n = 0
    · subst hn
      have hempty : IsEmpty (X × WedgeIntervals 0) :=
        ⟨fun p ↦ Quotient.inductionOn p.2 fun q ↦ Fin.elim0 q.2⟩
      have : DiscreteTopology (X × WedgeIntervals 0) :=
        @Subsingleton.discreteTopology _ _ ⟨fun a ↦ hempty.elim a⟩
      refine ⟨⟨fun p ↦ hempty.elim p, continuous_of_discreteTopology⟩, fun _ j ↦ Fin.elim0 j⟩
    · have hpos : 0 < n := Nat.pos_of_ne_zero hn
      let i₀ : Fin n := ⟨0, hpos⟩
      have hex : ∀ j : Fin n, ∃ _ : (f i₀).Homotopy (f j), True := fun j ↦
        let ⟨H⟩ := hf i₀ j
        ⟨H, trivial⟩
      obtain ⟨H₀, _⟩ := Classical.axiomOfChoice hex
      let pieces : Fin n → C(X × unitInterval, Y) := fun j ↦
        ⟨fun p ↦ (H₀ j) (p.2, p.1), (H₀ j).continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      refine ⟨wedgeParamLift pieces ?_, ?_⟩
      · intro x j₁ j₂
        simp [pieces]
      · intro x j
        simp [pieces]
  · rintro ⟨H, hH⟩ i j
    have hi : ContinuousMap.Homotopic
        ⟨fun x ↦ H (x, wedgeMk n 0 i),
          H.continuous.comp (continuous_id.prodMk continuous_const)⟩ (f i) :=
      ⟨{ toFun := fun p ↦ H (p.2, wedgeMk n p.1 i)
         continuous_toFun :=
           H.continuous.comp (continuous_snd.prodMk ((continuous_wedgeMk n i).comp continuous_fst))
         map_zero_left := fun _ ↦ rfl
         map_one_left := fun x ↦ hH x i }⟩
    have hj : ContinuousMap.Homotopic
        ⟨fun x ↦ H (x, wedgeMk n 0 i),
          H.continuous.comp (continuous_id.prodMk continuous_const)⟩ (f j) :=
      ⟨{ toFun := fun p ↦ H (p.2, wedgeMk n p.1 j)
         continuous_toFun :=
           H.continuous.comp (continuous_snd.prodMk ((continuous_wedgeMk n j).comp continuous_fst))
         map_zero_left := fun x ↦ by simp [wedgeMk_zero n j i]
         map_one_left := fun x ↦ hH x j }⟩
    exact hi.symm.trans hj

/-- Continuous maps $f_1, \dots, f_n : \mathbf{X} \to Y$ on a space $\mathbf{X}$ with a
$\Sigma_n$-action `act` are **symmetrically homotopic** if $f_{g(j)}(g \cdot x) = f_j(x)$ and
there exists a continuous map $H : \mathbf{X} \times I_n \to Y$ such that $H(x, 1_j) = f_j(x)$ and
$H(g \cdot x, g \cdot w) = H(x, w)$ for all $g \in \Sigma_n$, $x \in \mathbf{X}$, and $w \in I_n$.
-/
def SymmetricallyHomotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (act : Equiv.Perm (Fin n) → X → X) (f : Fin n → C(X, Y)) : Prop :=
  (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (x : X), f (g j) (act g x) = f j x) ∧
  ∃ H : C(X × WedgeIntervals n, Y),
    (∀ (x : X) (j : Fin n), H (x, wedgeMk n 1 j) = f j x) ∧
    (∀ (g : Equiv.Perm (Fin n)) (x : X) (w : WedgeIntervals n), H (act g x, g • w) = H (x, w))

theorem symmetricallyHomotopic_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (act : Equiv.Perm (Fin n) → X → X) (f : Fin n → C(X, Y)) :
    SymmetricallyHomotopic act f ↔
      (∀ (g : Equiv.Perm (Fin n)) (j : Fin n) (x : X), f (g j) (act g x) = f j x) ∧
      ∃ H : C(X × WedgeIntervals n, Y),
        (∀ (x : X) (j : Fin n), H (x, wedgeMk n 1 j) = f j x) ∧
        (∀ (g : Equiv.Perm (Fin n)) (x : X) (w : WedgeIntervals n),
          H (act g x, g • w) = H (x, w)) := by
  rfl

/-- Every symmetrically homotopic family is in particular pairwise homotopic. -/
theorem SymmetricallyHomotopic.homotopicFamily
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    {act : Equiv.Perm (Fin n) → X → X} {f : Fin n → C(X, Y)}
    (h : SymmetricallyHomotopic act f) : HomotopicFamily f := by
  obtain ⟨_, H, hH1, _⟩ := h
  exact (homotopicFamily_iff_exists_wedgeHomotopy f).mpr ⟨H, hH1⟩

/-- Restricted permutation action on a $\Sigma_n$-invariant subset $A \subseteq X^n$. -/
def subsetPermAct {X : Type*} {n : ℕ} {A : Set (Fin n → X)}
    (hA : IsActionInvariant (permActTuple (X := X) (n := n)) A)
    (g : Equiv.Perm (Fin n)) (x : A) : A :=
  ⟨permActTuple g x.1, hA g x.1 x.2⟩

@[simp]
theorem subsetPermAct_coe {X : Type*} {n : ℕ} {A : Set (Fin n → X)}
    (hA : IsActionInvariant (permActTuple (X := X) (n := n)) A)
    (g : Equiv.Perm (Fin n)) (x : A) :
    (subsetPermAct hA g x : Fin n → X) = permActTuple g x.1 := by
  rfl

/-- Coordinate projection $p_j : A \to X$ on a subset $A \subseteq X^n$. -/
def subsetProj {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Set (Fin n → X)) (j : Fin n) :
    C(A, X) :=
  ⟨fun x ↦ x.1 j, (continuous_apply j).comp continuous_subtype_val⟩

@[simp]
theorem subsetProj_apply {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Set (Fin n → X))
    (j : Fin n) (x : A) :
    subsetProj A j x = x.1 j := by
  rfl

/-- For a subset $A \subseteq X^n$, the coordinate projections $p_1, \dots, p_n : A \to X$ lie in
the same homotopy class iff $e_n : C(I_n, X) \to X^n$ admits a continuous section over $A$. -/
theorem homotopicFamily_proj_iff_exists_section
    {X : Type*} [TopologicalSpace X] {n : ℕ} (A : Set (Fin n → X)) :
    HomotopicFamily (subsetProj A) ↔
      ∃ s : C(A, C(WedgeIntervals n, X)), ∀ x : A, pathEvalMap X n (s x) = x.1 := by
  rw [homotopicFamily_iff_exists_wedgeHomotopy]
  constructor
  · rintro ⟨H, hH1⟩
    refine ⟨ContinuousMap.curry H, fun x ↦ ?_⟩
    ext j
    exact hH1 x j
  · rintro ⟨s, hsec⟩
    refine ⟨ContinuousMap.uncurry s, fun x j ↦ ?_⟩
    exact congrFun (hsec x) j

/-- For a $\Sigma_n$-invariant subset $A \subseteq X^n$, the coordinate projections
$p_1, \dots, p_n : A \to X$ are symmetrically homotopic iff $e_n : C(I_n, X) \to X^n$ admits a
continuous $\Sigma_n$-equivariant section over $A$. -/
theorem symmetricallyHomotopic_proj_iff_exists_equivariantSection
    {X : Type*} [TopologicalSpace X] {n : ℕ} {A : Set (Fin n → X)}
    (hA : IsActionInvariant (permActTuple (X := X) (n := n)) A) :
    SymmetricallyHomotopic (subsetPermAct hA) (subsetProj A) ↔
      ∃ s : C(A, C(WedgeIntervals n, X)),
        (∀ x : A, pathEvalMap X n (s x) = x.1) ∧
        (∀ (g : Equiv.Perm (Fin n)) (x : A), s (subsetPermAct hA g x) = permActPath g (s x)) := by
  constructor
  · rintro ⟨_, H, hH1, hHeq⟩
    refine ⟨ContinuousMap.curry H, ?_, ?_⟩
    · intro x
      ext j
      simpa [pathEvalMap, subsetProj] using hH1 x j
    · intro g x
      ext w
      have h := hHeq g x (g⁻¹ • w)
      simpa [permActPath, smul_inv_smul] using h
  · rintro ⟨s, hsec, heq⟩
    refine ⟨fun g j x ↦ by simp [subsetProj, subsetPermAct], ContinuousMap.uncurry s, ?_, ?_⟩
    · intro x j
      have := congrFun (hsec x) j
      simpa [pathEvalMap, subsetProj] using this
    · intro g x w
      change s (subsetPermAct hA g x) (g • w) = s x w
      rw [heq g x, permActPath_apply, inv_smul_smul]

/-- Cover characterization of $\mathsf{TC}_n(X)$ by open subsets on which the coordinate
projections are pairwise homotopic. -/
theorem topologicalComplexity_eq_sInf_homotopic
    (X : Type*) [TopologicalSpace X] (n : ℕ) :
    topologicalComplexity X n =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set (Fin n → X)),
        (k : ℕ∞) = m ∧ (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
        (∀ i, HomotopicFamily (subsetProj (U i)))} := by
  rw [topologicalComplexity_def, sectionalCategory_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, hk, hopen, hcov, hhom⟩
    choose s hsec using fun i ↦ (homotopicFamily_proj_iff_exists_section (U i)).mp (hhom i)
    exact ⟨m, U, s, hk, hopen, hcov, hsec⟩
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s, hk, hopen, hcov, hsec⟩
    exact ⟨m, U, hk, hopen, hcov, fun i ↦
      (homotopicFamily_proj_iff_exists_section (U i)).mpr ⟨s i, hsec i⟩⟩

/-- Cover characterization of $\mathsf{TC}^\Sigma_n(X)$ as the minimum $k$ such that $X^n$ is
covered by $k$ $\Sigma_n$-invariant open subsets $U_i$ on each of which the coordinate projections
$p_1, \dots, p_n : U_i \to X$ are symmetrically homotopic. -/
theorem symmetricTC_eq_sInf_symmetricallyHomotopic
    (X : Type*) [TopologicalSpace X] (n : ℕ) :
    symmetricTC X n =
      sInf {k : ℕ∞ | ∃ (m : ℕ) (U : Fin m → Set (Fin n → X))
        (hinv : ∀ i, IsActionInvariant (permActTuple (X := X) (n := n)) (U i)),
        (k : ℕ∞) = m ∧ (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = univ ∧
        (∀ i, SymmetricallyHomotopic (subsetPermAct (hinv i)) (subsetProj (U i)))} := by
  rw [symmetricTC_def, equivariantSectionalCategory_def]
  apply le_antisymm
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, hinv, hk, hopen, hcov, hsym⟩
    choose s hsec heq using fun i ↦
      (symmetricallyHomotopic_proj_iff_exists_equivariantSection (hinv i)).mp (hsym i)
    exact ⟨m, U, s, hinv, hk, hopen, hcov, hsec, fun i g x hx ↦ heq i g ⟨x, hx⟩⟩
  · refine sInf_le_sInf ?_
    rintro k ⟨m, U, s, hinv, hk, hopen, hcov, hsec, heq⟩
    refine ⟨m, U, hinv, hk, hopen, hcov, fun i ↦ ?_⟩
    exact (symmetricallyHomotopic_proj_iff_exists_equivariantSection (hinv i)).mpr
      ⟨s i, hsec i, fun g x ↦ heq i g x.1 x.2⟩

private def clampUnitInterval (t : ℝ) : unitInterval :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

private theorem continuous_clampUnitInterval : Continuous clampUnitInterval :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- If $X$ is homotopy dominated by $Y$ ($g \circ f \simeq \mathrm{id}_X$), then
$\mathsf{TC}^\Sigma_n(X) \le \mathsf{TC}^\Sigma_n(Y)$. -/
theorem symmetricTC_le_of_homotopyDominated
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
    (f : C(X, Y)) (g : C(Y, X)) (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    symmetricTC X n ≤ symmetricTC Y n := by
  obtain ⟨H⟩ := h
  rw [symmetricTC_eq_sInf_symmetricallyHomotopic, symmetricTC_eq_sInf_symmetricallyHomotopic]
  refine sInf_le_sInf ?_
  rintro k ⟨m, V, hVinv, hk, hVopen, hVcov, hVsym⟩
  let fn : (Fin n → X) → (Fin n → Y) := fun x j ↦ f (x j)
  have hfn_cont : Continuous fn := continuous_pi fun j ↦ f.continuous.comp (continuous_apply j)
  let U : Fin m → Set (Fin n → X) := fun i ↦ fn ⁻¹' V i
  have hUinv : ∀ i, IsActionInvariant (permActTuple (X := X) (n := n)) (U i) :=
    fun i γ x hx ↦ hVinv i γ (fn x) hx
  have hUopen : ∀ i, IsOpen (U i) := fun i ↦ (hVopen i).preimage hfn_cont
  have hUcov : (⋃ i, U i) = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hVcov ▸ trivial : fn x ∈ ⋃ i, V i)
    exact mem_iUnion.mpr ⟨i, hi⟩
  refine ⟨m, U, hUinv, hk, hUopen, hUcov, fun i ↦ ?_⟩
  obtain ⟨_, FY, hFY1, hFYeq⟩ := hVsym i
  refine ⟨fun γ j x ↦ by simp [subsetProj, subsetPermAct], ?_⟩
  let piece : Fin n → C(U i × unitInterval, X) := fun j ↦
    { toFun := fun p ↦
        if (p.2 : ℝ) ≤ 1 / 2 then
          g (FY (⟨fn p.1.1, p.1.2⟩, wedgeMk n (clampUnitInterval (2 * (p.2 : ℝ))) j))
        else
          H (clampUnitInterval (2 * (p.2 : ℝ) - 1), p.1.1 j)
      continuous_toFun := by
        have hs : IsClosed {p : U i × unitInterval | (p.2 : ℝ) ≤ 1 / 2} :=
          isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
        have hc1 : Continuous (fun p : U i × unitInterval ↦
            g (FY (⟨fn p.1.1, p.1.2⟩, wedgeMk n (clampUnitInterval (2 * (p.2 : ℝ))) j))) :=
          g.continuous.comp (FY.continuous.comp
            (((hfn_cont.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _).prodMk
              ((continuous_wedgeMk n j).comp (continuous_clampUnitInterval.comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))))
        have hc2 : Continuous (fun p : U i × unitInterval ↦
            H (clampUnitInterval (2 * (p.2 : ℝ) - 1), p.1.1 j)) :=
          H.continuous.comp
            ((continuous_clampUnitInterval.comp
              ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                continuous_const)).prodMk
              ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)))
        refine Continuous.if (fun p hp ↦ ?_) hc1 hc2
        have hhalf : (p.2 : ℝ) = 1 / 2 := by
          have h1 : (p.2 : ℝ) ≤ 1 / 2 := by have := hp.1; rwa [hs.closure_eq] at this
          have h2 : (1 / 2 : ℝ) ≤ (p.2 : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hp.2 (mem_interior.mpr ⟨{q : U i × unitInterval | (q.2 : ℝ) < 1 / 2},
              fun _ (hq : _ < (1 / 2 : ℝ)) ↦ le_of_lt hq,
              isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const, hlt⟩)
          linarith
        have hu1 : clampUnitInterval (2 * (p.2 : ℝ)) = 1 :=
          Subtype.ext (by simp [clampUnitInterval, hhalf])
        have hu0 : clampUnitInterval (2 * (p.2 : ℝ) - 1) = 0 :=
          Subtype.ext (by simp [clampUnitInterval, hhalf])
        rw [hu1, hu0, hFY1 ⟨fn p.1.1, p.1.2⟩ j]
        simp [fn] }
  have hp0 : ∀ (x : U i) (j₁ j₂ : Fin n), piece j₁ (x, 0) = piece j₂ (x, 0) := by
    intro x j₁ j₂
    have hc0 : clampUnitInterval (2 * (0 : ℝ)) = 0 := Subtype.ext (by simp [clampUnitInterval])
    dsimp [piece]
    split_ifs with h0
    · rw [hc0, wedgeMk_zero n j₁ j₂]
    · norm_num at h0
  refine ⟨wedgeParamLift piece hp0, ?_, ?_⟩
  · intro x j
    have hc1 : clampUnitInterval (2 * (1 : ℝ) - 1) = 1 :=
      Subtype.ext (by dsimp [clampUnitInterval]; norm_num)
    rw [wedgeParamLift_apply]
    dsimp [piece]
    split_ifs with h1
    · norm_num at h1
    · rw [hc1]; simp
  · intro γ x w
    refine Quotient.inductionOn w fun ⟨t, j⟩ ↦ ?_
    change piece (γ j) (subsetPermAct (hUinv i) γ x, t) = piece j (x, t)
    dsimp [piece]
    split_ifs with ht
    · exact congrArg g (hFYeq γ ⟨fn x.1, x.2⟩ (wedgeMk n (clampUnitInterval (2 * (t : ℝ))) j))
    · simp [subsetPermAct]

/-- Homotopy invariance of higher symmetric topological complexity: homotopy equivalent spaces
have equal $\mathsf{TC}^\Sigma_n$. -/
theorem symmetricTC_congr_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    symmetricTC X n = symmetricTC Y n :=
  le_antisymm
    (symmetricTC_le_of_homotopyDominated e.toFun e.invFun e.left_inv)
    (symmetricTC_le_of_homotopyDominated e.invFun e.toFun e.right_inv)

/-- Right coordinate-reindexing action $(x, g) \mapsto (j \mapsto x_{g(j)})$ written in the
informal source. -/
def permRightTuple {X : Type*} {n : ℕ} (g : Equiv.Perm (Fin n)) (x : Fin n → X) : Fin n → X :=
  fun j ↦ x (g j)

/-- Right branch-reindexing action $(\alpha, g) \mapsto (w \mapsto \alpha(g \cdot w))$ written in
the informal source. -/
def permRightPath {X : Type*} [TopologicalSpace X] {n : ℕ}
    (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)) : C(WedgeIntervals n, X) :=
  α.comp ⟨fun w ↦ g • w, continuous_const_smul g⟩

/-- For $n = 3$ on the unit interval $I$, the formula $(g, x) \mapsto (j \mapsto x_{g(j)})$ does
not satisfy left action associativity $(g_1 g_2) \cdot x = g_1 \cdot (g_2 \cdot x)$. -/
theorem not_leftMulAction_permRightTuple :
    ¬ ∀ (g₁ g₂ : Equiv.Perm (Fin 3)) (x : Fin 3 → unitInterval),
      permRightTuple (g₁ * g₂) x = permRightTuple g₁ (permRightTuple g₂ x) := by
  intro h
  let g₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let g₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let x : Fin 3 → unitInterval := ![0, 1, 0]
  have heq := congrArg Subtype.val (congrFun (h g₁ g₂ x) 0)
  have h1 : g₁ (g₂ 0) = 2 := by decide
  have h2 : g₂ (g₁ 0) = 1 := by decide
  dsimp [permRightTuple] at heq
  rw [h1, h2] at heq
  simp [x] at heq

/-- For $n = 3$, under any genuine left $\Sigma_3$-action `act`, the uninverted relation
$f_j(g \cdot x) = f_{g(j)}(x)$ forces all three maps $f_0, f_1, f_2$ to coincide. -/
theorem eq_of_leftAction_rightFormula {X Y : Type*}
    (act : Equiv.Perm (Fin 3) → X → X)
    (hmul : ∀ (g₁ g₂ : Equiv.Perm (Fin 3)) (x : X), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (f : Fin 3 → X → Y)
    (hf : ∀ (g : Equiv.Perm (Fin 3)) (j : Fin 3) (x : X), f j (act g x) = f (g j) x) :
    ∀ (i j : Fin 3) (x : X), f i x = f j x := by
  have hrel : ∀ (g₁ g₂ : Equiv.Perm (Fin 3)) (k : Fin 3) (x : X),
      f ((g₁ * g₂) k) x = f (g₂ (g₁ k)) x := fun g₁ g₂ k x ↦ by
    calc f ((g₁ * g₂) k) x = f k (act (g₁ * g₂) x) := (hf (g₁ * g₂) k x).symm
      _ = f k (act g₁ (act g₂ x)) := by rw [hmul]
      _ = f (g₁ k) (act g₂ x) := hf g₁ k (act g₂ x)
      _ = f (g₂ (g₁ k)) x := hf g₂ (g₁ k) x
  have h20 : ∀ x : X, f 2 x = f 0 x := fun x ↦ by
    have hc : ((Equiv.swap 0 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 1) = 2 := by decide
    have hd : Equiv.swap (0 : Fin 3) 1 (Equiv.swap (0 : Fin 3) 2 1) = 0 := by decide
    have h0 := hrel (Equiv.swap 0 2) (Equiv.swap 0 1) 1 x
    rwa [hc, hd] at h0
  have h21 : ∀ x : X, f 2 x = f 1 x := fun x ↦ by
    have ha : ((Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) 0) = 2 := by decide
    have hb : Equiv.swap (0 : Fin 3) 1 (Equiv.swap (1 : Fin 3) 2 0) = 1 := by decide
    have h1 := hrel (Equiv.swap 1 2) (Equiv.swap 0 1) 0 x
    rwa [ha, hb] at h1
  intro i j x
  fin_cases i <;> fin_cases j <;> simp [← h21 x, ← h20 x]

/-- Because inversion $g \mapsto g^{-1}$ is a bijection of $\Sigma_n$, `symmetricTC` coincides
with the equivariant sectional category computed using `permRightPath` and `permRightTuple`. -/
theorem symmetricTC_eq_rightActionSectionalCategory
    (X : Type*) [TopologicalSpace X] (n : ℕ) :
    symmetricTC X n =
      equivariantSectionalCategory (permRightPath (X := X) (n := n))
        (permRightTuple (X := X) (n := n)) (pathEvalMap X n) := by
  have htup : ∀ (g : Equiv.Perm (Fin n)) (x : Fin n → X),
      permRightTuple g⁻¹ x = permActTuple g x := fun _ _ ↦ rfl
  have htup' : ∀ (g : Equiv.Perm (Fin n)) (x : Fin n → X),
      permActTuple g⁻¹ x = permRightTuple g x := fun g x ↦ by
    ext j; simp [permActTuple, permRightTuple]
  have hpth : ∀ (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)),
      permRightPath g⁻¹ α = permActPath g α := fun _ _ ↦ rfl
  have hpth' : ∀ (g : Equiv.Perm (Fin n)) (α : C(WedgeIntervals n, X)),
      permActPath g⁻¹ α = permRightPath g α := fun g α ↦ by
    ext w; simp [permActPath, permRightPath]
  rw [symmetricTC_def, equivariantSectionalCategory_def, equivariantSectionalCategory_def]
  congr 1; ext k; constructor <;> rintro ⟨m, U, s, hinv, hk, hopen, hcov, hsec, heq⟩
  · refine ⟨m, U, s, fun i g x hx ↦ htup' g x ▸ hinv i g⁻¹ x hx, hk, hopen, hcov, hsec,
      fun i g x hx ↦ ?_⟩
    simpa [htup' g x, hpth' g (s i ⟨x, hx⟩)] using heq i g⁻¹ x hx
  · refine ⟨m, U, s, fun i g x hx ↦ htup g x ▸ hinv i g⁻¹ x hx, hk, hopen, hcov, hsec,
      fun i g x hx ↦ ?_⟩
    simpa [htup g x, hpth g (s i ⟨x, hx⟩)] using heq i g⁻¹ x hx

end SymmetricHomotopy

end Papers.arxiv_2104_03038
