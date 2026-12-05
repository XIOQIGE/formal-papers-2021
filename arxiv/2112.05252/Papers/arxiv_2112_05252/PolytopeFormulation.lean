module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengqiao Luo, "Polyhedral Analysis of a
   Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer
   Demand", arXiv:2112.05252, https://arxiv.org/abs/2112.05252. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.AffineSpace.Independent

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Polytope Formulation and Lifted Projection Properties

This module formalizes the mixed-binary service center location polytope with decision-dependent
maximum-attraction customer demand, its lifted linear-inequality reformulation, the restricted
convex hull on index subsets, and the preservation of valid and facet-defining inequalities under
coordinate projection, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2112.05252».XYSpace`, `Papers.«arxiv-2112.05252».XYQSpace`,
  `Papers.«arxiv-2112.05252».projXY`, `Papers.«arxiv-2112.05252».finrank_xySpace`,
  `Papers.«arxiv-2112.05252».finrank_xyqSpace`, `Papers.«arxiv-2112.05252».xyLinearFunctional`,
  `Papers.«arxiv-2112.05252».xyqLinearFunctional`: ambient spaces $[x, y]$ and $[x, y, q]$,
  coordinate projection onto $[x, y]$, dimensions, and continuous linear functionals.
- `Papers.«arxiv-2112.05252».IsBinaryVec`, `Papers.«arxiv-2112.05252».binaryVecFinset`,
  `Papers.«arxiv-2112.05252».openFacilities`, `Papers.«arxiv-2112.05252».maxDemandOn`,
  `Papers.«arxiv-2112.05252».maxAttractionRHS`, `Papers.«arxiv-2112.05252».maxAttractionDemand`:
  binary location vectors and the maximum-attraction demand model.
- `Papers.«arxiv-2112.05252».chi`, `Papers.«arxiv-2112.05252».chiSlice`,
  `Papers.«arxiv-2112.05252».chiL`, `Papers.«arxiv-2112.05252».chiLSlice`,
  `Papers.«arxiv-2112.05252».restrictedHull`: mixed-binary feasible sets $\chi$ and $\chi^L$,
  fixed-$y$ slices, and the restricted convex hull $\mathcal{C}(I, J)$, together with linear
  constraint inheritance on $\mathrm{conv}(\chi^L)$, binary-slice exactness
  `Papers.«arxiv-2112.05252».mem_chiL_of_mem_convexHull_chiL_of_isBinaryVec`, and
  `Papers.«arxiv-2112.05252».restrictedHull_eq_convexHull_inter`.
- `Papers.«arxiv-2112.05252».isPolytope_convexHull_chi`,
  `Papers.«arxiv-2112.05252».isCompactPolyhedron_convexHull_chi`,
  `Papers.«arxiv-2112.05252».isPolytope_convexHull_chiL`,
  `Papers.«arxiv-2112.05252».isCompactPolyhedron_convexHull_chiL`,
  `Papers.«arxiv-2112.05252».isPolytope_restrictedHull`: polytopality and compact-polyhedron
  structure of $\mathrm{conv}(\chi)$, $\mathrm{conv}(\chi^L)$, and $\mathcal{C}(I, J)$.
- `Papers.«arxiv-2112.05252».chiSlice_eq_projXY_chiLSlice`,
  `Papers.«arxiv-2112.05252».chi_eq_projXY_chiL`,
  `Papers.«arxiv-2112.05252».convexHull_chi_eq_projXY_convexHull_chiL`: exact projection
  equivalence $\mathrm{conv}(\chi) = \mathrm{proj}_{[x, y]}\,\mathrm{conv}(\chi^L)$ for
  nonnegative demand matrices.
- `Papers.«arxiv-2112.05252».IsValidInequality`,
  `Papers.«arxiv-2112.05252».IsFacetDefiningInequality`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_of_affineIndependent`,
  `Papers.«arxiv-2112.05252».isValidInequality_of_fst_image`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_of_fst_image`,
  `Papers.«arxiv-2112.05252».isValidInequality_dotProduct_of_proj`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_dotProduct_of_proj`,
  `Papers.«arxiv-2112.05252».isValidInequality_of_projXY`,
  `Papers.«arxiv-2112.05252».isFacetDefiningInequality_of_projXY`: valid and facet-defining
  inequalities, the affine-independence facet criterion, and preservation of valid and
  facet-defining inequalities under projection from full-dimensional polytopes.

## Source correspondence

Source file: `article.tex` (`arXiv:2112.05252v1`).

- Section 1 (`\label{sec:introd}`, Eq. `\label{eqn:chi}`, Eq. `\label{eqn:max-attr}`):
  `XYSpace`, `IsBinaryVec`, `maxAttractionRHS`, `maxAttractionDemand`, `chi`.
- Section 2 (`\label{sec:poly-property}`, Proposition 1 `\label{prop:conv(chi)-polytope}`,
  Eq. `\label{eqn:conv(chi)-rewritten}`, Eq. `\label{eqn:chi_L}`,
  Proposition 2 `\label{prop:chi_chiL}`): `XYQSpace`, `projXY`, `chiSlice`, `chiL`, `chiLSlice`,
  `convexHull_chi_eq_convexHull_biUnion_chiSlice`, `isPolytope_convexHull_chi`,
  `isPolytope_convexHull_chiL`, `chiSlice_eq_projXY_chiLSlice`, `chi_eq_projXY_chiL`,
  `convexHull_chi_eq_projXY_convexHull_chiL`.
- Section 2.2 (Eq. `\label{def:ZIJ}`): `restrictedHull`, `restrictedHull_eq_convexHull_inter`,
  `isPolytope_restrictedHull`.
- Section 2.2 (unlabelled Proposition, lines 1103–1122): `IsValidInequality`,
  `IsFacetDefiningInequality`, `isValidInequality_of_fst_image`,
  `isFacetDefiningInequality_of_fst_image`, `isValidInequality_dotProduct_of_proj`,
  `isFacetDefiningInequality_dotProduct_of_proj`, `isValidInequality_of_projXY`,
  `isFacetDefiningInequality_of_projXY`.
-/

@[expose] public section

open Set Finset

namespace Papers.arxiv_2112_05252

/-! ### Ambient spaces, coordinate projection, and linear functionals -/

/-- Ambient $[x, y]$ space $(x, y) \in \mathbb{R}^{m \times n} \times \mathbb{R}^n$ for customer
allocation variables $x_{ij}$ and facility opening variables $y_j$. -/
abbrev XYSpace (m n : ℕ) : Type := (Fin m → Fin n → ℝ) × (Fin n → ℝ)

/-- Ambient lifted $[x, y, q]$ space
$(x, y, q) \in \mathbb{R}^{m \times n} \times \mathbb{R}^n \times \mathbb{R}^{m \times n}$. -/
abbrev XYQSpace (m n : ℕ) : Type := (Fin m → Fin n → ℝ) × (Fin n → ℝ) × (Fin m → Fin n → ℝ)

/-- Continuous linear projection $(x, y, q) \mapsto (x, y)$ from the lifted $[x, y, q]$ space onto
the $[x, y]$ space. -/
def projXY (m n : ℕ) : XYQSpace m n →L[ℝ] XYSpace m n :=
  (ContinuousLinearMap.fst ℝ (Fin m → Fin n → ℝ)
    ((Fin n → ℝ) × (Fin m → Fin n → ℝ))).prod
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ (Fin m → Fin n → ℝ)
        ((Fin n → ℝ) × (Fin m → Fin n → ℝ))))

/-- Definitional unfolding of `projXY`. -/
lemma projXY_def (m n : ℕ) :
    projXY m n =
      (ContinuousLinearMap.fst ℝ (Fin m → Fin n → ℝ)
        ((Fin n → ℝ) × (Fin m → Fin n → ℝ))).prod
        ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin m → Fin n → ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin m → Fin n → ℝ)
            ((Fin n → ℝ) × (Fin m → Fin n → ℝ)))) := rfl

/-- Evaluation of `projXY` on a point $p = (x, y, q)$. -/
@[simp, grind =]
lemma projXY_apply {m n : ℕ} (p : XYQSpace m n) : projXY m n p = (p.1, p.2.1) := rfl

/-- Coordinate projection `projXY m n` is surjective. -/
theorem projXY_surjective (m n : ℕ) : Function.Surjective (projXY m n) :=
  fun p ↦ ⟨(p.1, p.2, 0), rfl⟩

private lemma finrank_matrix (m n : ℕ) : Module.finrank ℝ (Fin m → Fin n → ℝ) = m * n := by
  rw [Module.finrank_pi_fintype]; simp

/-- Vector-space dimension of `XYSpace m n` over $\mathbb{R}$ is $(m + 1) n$. -/
theorem finrank_xySpace (m n : ℕ) : Module.finrank ℝ (XYSpace m n) = (m + 1) * n := by
  change Module.finrank ℝ ((Fin m → Fin n → ℝ) × (Fin n → ℝ)) = (m + 1) * n
  rw [Module.finrank_prod, finrank_matrix, Module.finrank_fin_fun]; ring

/-- Vector-space dimension of `XYQSpace m n` over $\mathbb{R}$ is $(2m + 1) n$. -/
theorem finrank_xyqSpace (m n : ℕ) : Module.finrank ℝ (XYQSpace m n) = (2 * m + 1) * n := by
  change Module.finrank ℝ
    ((Fin m → Fin n → ℝ) × (Fin n → ℝ) × (Fin m → Fin n → ℝ)) = (2 * m + 1) * n
  rw [Module.finrank_prod, Module.finrank_prod, finrank_matrix, Module.finrank_fin_fun]; ring

private def mkLinearFunctionalXY {m n : ℕ} (toFun : XYSpace m n → ℝ)
    (hadd : ∀ a b, toFun (a + b) = toFun a + toFun b)
    (hsmul : ∀ (r : ℝ) a, toFun (r • a) = r * toFun a) : XYSpace m n →ₗ[ℝ] ℝ :=
  { toFun := toFun, map_add' := hadd, map_smul' := hsmul }

private def mkLinearFunctionalXYQ {m n : ℕ} (toFun : XYQSpace m n → ℝ)
    (hadd : ∀ a b, toFun (a + b) = toFun a + toFun b)
    (hsmul : ∀ (r : ℝ) a, toFun (r • a) = r * toFun a) : XYQSpace m n →ₗ[ℝ] ℝ :=
  { toFun := toFun, map_add' := hadd, map_smul' := hsmul }

/-- Continuous linear functional on `XYSpace m n` with weights `wx` on $x$ and `wy` on $y$. -/
noncomputable def xyLinearFunctional {m n : ℕ}
    (wx : Fin m → Fin n → ℝ) (wy : Fin n → ℝ) : StrongDual ℝ (XYSpace m n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ (∑ i, ∑ j, wx i j * p.1 i j) + ∑ j, wy j * p.2 j
      map_add' := by
        intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]; ring
      map_smul' := by
        intro r p; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm _ r, ← Finset.mul_sum, mul_add] }

/-- Evaluation of `xyLinearFunctional`. -/
@[simp, grind =]
lemma xyLinearFunctional_apply {m n : ℕ} (wx : Fin m → Fin n → ℝ) (wy : Fin n → ℝ)
    (p : XYSpace m n) :
    xyLinearFunctional wx wy p = (∑ i, ∑ j, wx i j * p.1 i j) + ∑ j, wy j * p.2 j := rfl

/-- Continuous linear functional on `XYQSpace m n` with weights `wx`, `wy`, and `wq`. -/
noncomputable def xyqLinearFunctional {m n : ℕ}
    (wx : Fin m → Fin n → ℝ) (wy : Fin n → ℝ) (wq : Fin m → Fin n → ℝ) :
    StrongDual ℝ (XYQSpace m n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦
        (∑ i, ∑ j, wx i j * p.1 i j) + (∑ j, wy j * p.2.1 j) + ∑ i, ∑ j, wq i j * p.2.2 i j
      map_add' := by
        intro p q; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]; ring
      map_smul' := by
        intro r p; simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_left_comm _ r, ← Finset.mul_sum, mul_add] }

/-- Evaluation of `xyqLinearFunctional`. -/
@[simp, grind =]
lemma xyqLinearFunctional_apply {m n : ℕ}
    (wx : Fin m → Fin n → ℝ) (wy : Fin n → ℝ) (wq : Fin m → Fin n → ℝ) (p : XYQSpace m n) :
    xyqLinearFunctional wx wy wq p =
      (∑ i, ∑ j, wx i j * p.1 i j) + (∑ j, wy j * p.2.1 j) + ∑ i, ∑ j, wq i j * p.2.2 i j := rfl

/-- A lifted linear functional with zero $q$-weights factors through `projXY`. -/
theorem xyqLinearFunctional_zero_eq_comp_projXY {m n : ℕ}
    (wx : Fin m → Fin n → ℝ) (wy : Fin n → ℝ) :
    xyqLinearFunctional wx wy 0 = (xyLinearFunctional wx wy).comp (projXY m n) := by
  apply ContinuousLinearMap.ext; intro p; simp

/-! ### Binary location vectors and maximum-attraction demand -/

/-- A vector $y \in \mathbb{R}^n$ is binary if every coordinate belongs to $\{0, 1\}$. -/
def IsBinaryVec {n : ℕ} (y : Fin n → ℝ) : Prop := ∀ j, y j = 0 ∨ y j = 1

/-- Definitional unfolding of `IsBinaryVec`. -/
lemma isBinaryVec_def {n : ℕ} (y : Fin n → ℝ) : IsBinaryVec y = (∀ j, y j = 0 ∨ y j = 1) := rfl

/-- Coordinatewise characterization of `IsBinaryVec`. -/
@[simp, grind =]
lemma isBinaryVec_iff {n : ℕ} {y : Fin n → ℝ} : IsBinaryVec y ↔ ∀ j, y j = 0 ∨ y j = 1 := Iff.rfl

/-- The zero vector in $\mathbb{R}^n$ is binary. -/
theorem isBinaryVec_zero {n : ℕ} : IsBinaryVec (0 : Fin n → ℝ) := fun _ ↦ Or.inl rfl

/-- Every standard basis vector $e_j$ in $\mathbb{R}^n$ is binary. -/
theorem isBinaryVec_single {n : ℕ} (j : Fin n) : IsBinaryVec (Pi.single j (1 : ℝ)) := fun k ↦
  if h : k = j then Or.inr (h ▸ Pi.single_eq_same k 1) else Or.inl (Pi.single_eq_of_ne h 1)

/-- The indicator sum $\sum_{j \in J} e_j$ over any subset $J \subseteq [n]$ is binary. -/
theorem isBinaryVec_sum_single {n : ℕ} (J : Finset (Fin n)) :
    IsBinaryVec (∑ j ∈ J, Pi.single j (1 : ℝ)) := by
  intro k; rw [Finset.sum_apply]
  by_cases hk : k ∈ J
  · exact Or.inr <| (Finset.sum_eq_single k (fun j _ hjk ↦ Pi.single_eq_of_ne (Ne.symm hjk) 1)
      (fun h ↦ False.elim (h hk))).trans (Pi.single_eq_same k 1)
  · exact Or.inl <| Finset.sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne (by rintro rfl; exact hk hj) 1

/-- Every entry of a binary vector is nonnegative. -/
theorem IsBinaryVec.nonneg {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryVec y) (j : Fin n) : 0 ≤ y j := by
  rcases hy j with h | h <;> simp [h]

/-- Every entry of a binary vector is at most $1$. -/
theorem IsBinaryVec.le_one {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryVec y) (j : Fin n) : y j ≤ 1 := by
  rcases hy j with h | h <;> simp [h]

/-- Every entry of a binary vector lies in $[0, 1]$. -/
theorem IsBinaryVec.mem_Icc {n : ℕ} {y : Fin n → ℝ} (hy : IsBinaryVec y) (j : Fin n) :
    y j ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.nonneg j, hy.le_one j⟩

/-- Finite set of all binary vectors in $\{0, 1\}^n \subseteq \mathbb{R}^n$. -/
noncomputable def binaryVecFinset (n : ℕ) : Finset (Fin n → ℝ) :=
  @Finset.image (Finset (Fin n)) (Fin n → ℝ) (Classical.decEq _)
    (fun S j ↦ if j ∈ S then (1 : ℝ) else 0) Finset.univ

/-- Membership in `binaryVecFinset n` is equivalent to `IsBinaryVec`. -/
@[simp]
lemma mem_binaryVecFinset_iff {n : ℕ} {y : Fin n → ℝ} : y ∈ binaryVecFinset n ↔ IsBinaryVec y := by
  rw [binaryVecFinset, @Finset.mem_image _ _ (Classical.decEq _)]
  refine ⟨fun ⟨S, _, hS⟩ j ↦ ?_, fun hy ↦ ?_⟩
  · subst hS; by_cases hj : j ∈ S <;> simp [hj]
  · classical
    refine ⟨Finset.univ.filter (fun j ↦ y j = 1), Finset.mem_univ _, funext fun j ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hy j with h | h <;> simp [h]

/-- Set of open candidate facility indices $\{j \in [n] \mid y_j = 1\}$. -/
noncomputable def openFacilities {n : ℕ} (y : Fin n → ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `openFacilities`. -/
lemma openFacilities_def {n : ℕ} (y : Fin n → ℝ) :
    openFacilities y =
      @Finset.filter (Fin n) (fun j ↦ y j = 1) (Classical.decPred _) Finset.univ := rfl

/-- Facility $j$ belongs to `openFacilities y` if and only if $y_j = 1$. -/
@[simp, grind =]
lemma mem_openFacilities_iff {n : ℕ} {y : Fin n → ℝ} {j : Fin n} :
    j ∈ openFacilities y ↔ y j = 1 := by simp [openFacilities]

/-- Maximum demand attracted from customer site $i$ across a facility subset $S \subseteq [n]$,
defaulting to $0$ when $S = \emptyset$. -/
def maxDemandOn {m n : ℕ} (d : Fin m → Fin n → ℝ) (S : Finset (Fin n)) (i : Fin m) : ℝ :=
  if hS : S.Nonempty then S.sup' hS (d i) else 0

/-- Definitional unfolding of `maxDemandOn`. -/
lemma maxDemandOn_def {m n : ℕ} (d : Fin m → Fin n → ℝ) (S : Finset (Fin n)) (i : Fin m) :
    maxDemandOn d S i = if hS : S.Nonempty then S.sup' hS (d i) else 0 := rfl

/-- On the empty facility set, `maxDemandOn` evaluates to $0$. -/
@[simp]
lemma maxDemandOn_empty {m n : ℕ} (d : Fin m → Fin n → ℝ) (i : Fin m) :
    maxDemandOn d ∅ i = 0 := by simp [maxDemandOn]

/-- On a nonempty facility set $S$, `maxDemandOn` equals `S.sup' hS (d i)`. -/
@[simp]
lemma maxDemandOn_of_nonempty {m n : ℕ} (d : Fin m → Fin n → ℝ) {S : Finset (Fin n)}
    (hS : S.Nonempty) (i : Fin m) :
    maxDemandOn d S i = S.sup' hS (d i) := by simp [maxDemandOn, hS]

/-- Any open facility $j \in S$ satisfies $d_{ij} \le \mathrm{maxDemandOn}(d, S, i)$. -/
theorem le_maxDemandOn {m n : ℕ} {d : Fin m → Fin n → ℝ} {S : Finset (Fin n)} {i : Fin m}
    {j : Fin n} (hj : j ∈ S) : d i j ≤ maxDemandOn d S i := by
  rw [maxDemandOn_of_nonempty d ⟨j, hj⟩]; exact Finset.le_sup' (d i) hj

/-- `maxDemandOn` is nonnegative whenever $d_{ij} \ge 0$ on $S$. -/
theorem maxDemandOn_nonneg {m n : ℕ} {d : Fin m → Fin n → ℝ} {S : Finset (Fin n)} {i : Fin m}
    (hd : ∀ j ∈ S, 0 ≤ d i j) : 0 ≤ maxDemandOn d S i := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  · exact (hd j hj).trans (le_maxDemandOn hj)

/-- For $B \ge 0$, $\mathrm{maxDemandOn}(d, S, i) \le B$ iff $d_{ij} \le B$ for all $j \in S$. -/
theorem maxDemandOn_le_iff {m n : ℕ} {d : Fin m → Fin n → ℝ} {S : Finset (Fin n)} {i : Fin m}
    {B : ℝ} (hB : 0 ≤ B) : maxDemandOn d S i ≤ B ↔ ∀ j ∈ S, d i j ≤ B := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [hB]
  · rw [maxDemandOn_of_nonempty d hS, Finset.sup'_le_iff]

/-- Monotonicity of `maxDemandOn` in the facility subset $S$ when $d_{ij} \ge 0$ on $T$. -/
theorem maxDemandOn_mono {m n : ℕ} {d : Fin m → Fin n → ℝ} {S T : Finset (Fin n)} {i : Fin m}
    (hST : S ⊆ T) (hd : ∀ j ∈ T, 0 ≤ d i j) :
    maxDemandOn d S i ≤ maxDemandOn d T i :=
  (maxDemandOn_le_iff (maxDemandOn_nonneg hd)).mpr fun _ hj ↦ le_maxDemandOn (hST hj)

/-- Right-hand side $\max_{j \in [n]} d_{ij} y_j$ of the demand-attraction inequality (equal to $0$
when $n = 0$). -/
def maxAttractionRHS {m n : ℕ} (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin m) : ℝ :=
  if hn : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' hn (fun j ↦ d i j * y j)
  else 0

/-- Definitional unfolding of `maxAttractionRHS`. -/
lemma maxAttractionRHS_def {m n : ℕ} (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin m) :
    maxAttractionRHS d y i =
      if hn : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' hn (fun j ↦ d i j * y j)
      else 0 := rfl

/-- When $n > 0$, `maxAttractionRHS` reduces directly to the supremum over `Finset.univ`. -/
@[simp]
lemma maxAttractionRHS_eq_sup' {m n : ℕ} [NeZero n] (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (i : Fin m) :
    maxAttractionRHS d y i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ d i j * y j) := by
  simp [maxAttractionRHS, Finset.univ_nonempty]

/-- At $y = 0$, `maxAttractionRHS` vanishes unconditionally. -/
@[simp]
theorem maxAttractionRHS_zero {m n : ℕ} (d : Fin m → Fin n → ℝ) (i : Fin m) :
    maxAttractionRHS d 0 i = 0 := by
  rw [maxAttractionRHS_def]; split_ifs with hn
  · exact le_antisymm (Finset.sup'_le hn _ fun j _ ↦ by simp)
      (by obtain ⟨j, hj⟩ := hn; simpa using Finset.le_sup' (fun k ↦ d i k * (0 : Fin n → ℝ) k) hj)
  · rfl

/-- Customer demand function $d_i(y)$ defined by the maximum-attraction principle: $0$ when all
$y_j = 0$, $d_{ij}$ when $y = e_j$, and $\max_{j \in [n]} d_{ij} y_j$ otherwise. -/
noncomputable def maxAttractionDemand {m n : ℕ} (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ)
    (i : Fin m) : ℝ :=
  if _ : ∀ j, y j = 0 then 0
  else if h : ∃ j, y = Pi.single j (1 : ℝ) then d i h.choose
  else maxAttractionRHS d y i

/-- Definitional unfolding of `maxAttractionDemand`. -/
lemma maxAttractionDemand_def {m n : ℕ} (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin m) :
    maxAttractionDemand d y i =
      if _ : ∀ j, y j = 0 then 0
      else if h : ∃ j, y = Pi.single j (1 : ℝ) then d i h.choose
      else maxAttractionRHS d y i := rfl

/-- When no facility is opened ($y = 0$), the attracted customer demand is $0$. -/
@[simp]
theorem maxAttractionDemand_zero {m n : ℕ} (d : Fin m → Fin n → ℝ) (i : Fin m) :
    maxAttractionDemand d 0 i = 0 := by simp [maxAttractionDemand]

/-- When a single facility $j$ is opened ($y = e_j$), the attracted customer demand is $d_{ij}$. -/
@[simp]
theorem maxAttractionDemand_single {m n : ℕ} (d : Fin m → Fin n → ℝ) (j : Fin n) (i : Fin m) :
    maxAttractionDemand d (Pi.single j (1 : ℝ)) i = d i j := by
  rw [maxAttractionDemand_def]; split_ifs with h0 hex
  · exfalso; have hj := h0 j; rw [Pi.single_eq_same] at hj; norm_num at hj
  · congr 1; by_contra hne
    have hj := congrFun hex.choose_spec j
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at hj; norm_num at hj
  · exact False.elim (hex ⟨j, rfl⟩)

/-- For a binary vector $y$ and nonnegative demands $d_{ij} \ge 0$, `maxAttractionRHS d y i`
agrees with `maxDemandOn d (openFacilities y) i`. -/
theorem maxAttractionRHS_eq_maxDemandOn {m n : ℕ} {d : Fin m → Fin n → ℝ} {y : Fin n → ℝ}
    {i : Fin m} (hy : IsBinaryVec y) (hd : ∀ j, 0 ≤ d i j) :
    maxAttractionRHS d y i = maxDemandOn d (openFacilities y) i := by
  rw [maxAttractionRHS_def]; split_ifs with hn
  · rcases (openFacilities y).eq_empty_or_nonempty with hS0 | hS
    · rw [hS0, maxDemandOn_empty]
      have hy0 : ∀ j, y j = 0 := fun j ↦ (hy j).resolve_right fun h1 ↦
        Finset.notMem_empty j (hS0 ▸ mem_openFacilities_iff.mpr h1)
      exact le_antisymm (Finset.sup'_le hn _ fun j _ ↦ by simp [hy0 j])
        (by obtain ⟨j, hj⟩ := hn; simpa [hy0 j] using Finset.le_sup' (fun k ↦ d i k * y k) hj)
    · refine le_antisymm (Finset.sup'_le hn _ fun j _ ↦ ?_) ?_
      · rcases hy j with h0 | h1
        · simpa [h0] using maxDemandOn_nonneg (fun k _ ↦ hd k)
        · simpa [h1] using le_maxDemandOn (mem_openFacilities_iff.mpr h1)
      · rw [maxDemandOn_of_nonempty d hS, Finset.sup'_le_iff]
        intro j hj
        have hle := Finset.le_sup' (fun k ↦ d i k * y k) (Finset.mem_univ j)
        rwa [mem_openFacilities_iff.mp hj, mul_one] at hle
  · simp [Finset.eq_empty_of_forall_notMem fun j _ ↦ hn ⟨j, Finset.mem_univ j⟩]

/-- For nonnegative demands $d_{ij} \ge 0$, the piecewise demand formula `maxAttractionDemand d y i`
equals `maxAttractionRHS d y i` for every $y \in \mathbb{R}^n$. -/
theorem maxAttractionDemand_eq_maxAttractionRHS_of_nonneg {m n : ℕ} {d : Fin m → Fin n → ℝ}
    (y : Fin n → ℝ) {i : Fin m} (hd : ∀ j, 0 ≤ d i j) :
    maxAttractionDemand d y i = maxAttractionRHS d y i := by
  by_cases h0 : ∀ j, y j = 0
  · have hy0 : y = 0 := funext h0
    rw [hy0, maxAttractionDemand_zero, maxAttractionRHS_zero]
  · by_cases hex : ∃ j, y = Pi.single j (1 : ℝ)
    · obtain ⟨j, rfl⟩ := hex
      rw [maxAttractionDemand_single, maxAttractionRHS_eq_maxDemandOn (isBinaryVec_single j) hd]
      have hopen : openFacilities (Pi.single j (1 : ℝ)) = {j} := by
        ext k; simp only [mem_openFacilities_iff, Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, fun hk ↦ hk ▸ Pi.single_eq_same j 1⟩
        by_contra hne; rw [Pi.single_eq_of_ne hne] at hk; norm_num at hk
      simp [hopen]
    · simp [maxAttractionDemand, h0, hex]

/-- For a binary vector $y$ and nonnegative demands $d_{ij} \ge 0$, `maxAttractionDemand d y i`
equals `maxDemandOn d (openFacilities y) i`. -/
theorem maxAttractionDemand_eq_maxDemandOn {m n : ℕ} {d : Fin m → Fin n → ℝ}
    {y : Fin n → ℝ} {i : Fin m} (hy : IsBinaryVec y) (hd : ∀ j, 0 ≤ d i j) :
    maxAttractionDemand d y i = maxDemandOn d (openFacilities y) i :=
  (maxAttractionDemand_eq_maxAttractionRHS_of_nonneg y hd).trans
    (maxAttractionRHS_eq_maxDemandOn hy hd)

/-- For a binary vector $y$ and nonnegative demands $d_{ij} \ge 0$, the piecewise demand formula
`maxAttractionDemand d y i` equals `maxAttractionRHS d y i`. -/
theorem maxAttractionDemand_eq_maxAttractionRHS {m n : ℕ} {d : Fin m → Fin n → ℝ}
    {y : Fin n → ℝ} {i : Fin m} (hy : IsBinaryVec y) (hd : ∀ j, 0 ≤ d i j) :
    maxAttractionDemand d y i = maxAttractionRHS d y i :=
  (maxAttractionDemand_eq_maxDemandOn hy hd).trans (maxAttractionRHS_eq_maxDemandOn hy hd).symm

/-! ### Mixed-binary sets `chi`, `chiL`, and restricted hull `restrictedHull` -/

/-- Mixed-binary feasible set $\chi \subseteq \mathbb{R}^{m \times n} \times \mathbb{R}^n$ defined
by capacity constraints, maximum-attraction demand constraints, nonnegativity of $x$, and binary
facility decisions $y \in \{0, 1\}^n$. -/
def chi {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) : Set (XYSpace m n) :=
  {p | (∀ j, ∑ i, p.1 i j ≤ c j * p.2 j) ∧
    (∀ i, ∑ j, p.1 i j ≤ maxAttractionRHS d p.2 i) ∧
    (∀ i j, 0 ≤ p.1 i j) ∧ IsBinaryVec p.2}

/-- Definitional unfolding of `chi`. -/
lemma chi_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    chi c d = {p | (∀ j, ∑ i, p.1 i j ≤ c j * p.2 j) ∧
      (∀ i, ∑ j, p.1 i j ≤ maxAttractionRHS d p.2 i) ∧
      (∀ i j, 0 ≤ p.1 i j) ∧ IsBinaryVec p.2} := rfl

/-- Membership characterization for `chi`. -/
@[simp, grind =]
lemma mem_chi_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {p : XYSpace m n} :
    p ∈ chi c d ↔ (∀ j, ∑ i, p.1 i j ≤ c j * p.2 j) ∧
      (∀ i, ∑ j, p.1 i j ≤ maxAttractionRHS d p.2 i) ∧
      (∀ i j, 0 ≤ p.1 i j) ∧ IsBinaryVec p.2 := Iff.rfl

/-- The origin belongs to `chi c d` unconditionally. -/
theorem zero_mem_chi {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    (0 : XYSpace m n) ∈ chi c d := by
  refine ⟨fun _ ↦ by simp, fun i ↦ ?_, fun _ _ ↦ le_rfl, isBinaryVec_zero⟩
  change (∑ _ : Fin n, (0 : ℝ)) ≤ maxAttractionRHS d 0 i; simp

/-- Slice $\chi(\hat{y}) = \{[x, y] \in \chi \mid y = \hat{y}\}$ at a fixed location vector. -/
def chiSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    Set (XYSpace m n) :=
  {p ∈ chi c d | p.2 = y}

/-- Definitional unfolding of `chiSlice`. -/
lemma chiSlice_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    chiSlice c d y = {p ∈ chi c d | p.2 = y} := rfl

/-- Membership characterization for `chiSlice`. -/
@[simp, grind =]
lemma mem_chiSlice_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {y : Fin n → ℝ}
    {p : XYSpace m n} : p ∈ chiSlice c d y ↔ p ∈ chi c d ∧ p.2 = y := Iff.rfl

/-- Lifted mixed-binary feasible set $\chi^L$ in $[x, y, q]$ space with auxiliary selection weights
$q_{ij}$. -/
def chiL {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) : Set (XYQSpace m n) :=
  {p | (∀ j, ∑ i, p.1 i j ≤ c j * p.2.1 j) ∧ (∀ i, ∑ j, p.1 i j ≤ ∑ j, d i j * p.2.2 i j) ∧
    (∀ i, ∑ j, p.2.2 i j ≤ 1) ∧ (∀ i j, p.2.2 i j ≤ p.2.1 j) ∧
    (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i j, 0 ≤ p.2.2 i j) ∧ IsBinaryVec p.2.1}

/-- Definitional unfolding of `chiL`. -/
lemma chiL_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    chiL c d = {p | (∀ j, ∑ i, p.1 i j ≤ c j * p.2.1 j) ∧
      (∀ i, ∑ j, p.1 i j ≤ ∑ j, d i j * p.2.2 i j) ∧
      (∀ i, ∑ j, p.2.2 i j ≤ 1) ∧ (∀ i j, p.2.2 i j ≤ p.2.1 j) ∧
      (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i j, 0 ≤ p.2.2 i j) ∧ IsBinaryVec p.2.1} := rfl

/-- Membership characterization for `chiL`. -/
@[simp, grind =]
lemma mem_chiL_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {p : XYQSpace m n} :
    p ∈ chiL c d ↔ (∀ j, ∑ i, p.1 i j ≤ c j * p.2.1 j) ∧
      (∀ i, ∑ j, p.1 i j ≤ ∑ j, d i j * p.2.2 i j) ∧
      (∀ i, ∑ j, p.2.2 i j ≤ 1) ∧ (∀ i j, p.2.2 i j ≤ p.2.1 j) ∧
      (∀ i j, 0 ≤ p.1 i j) ∧ (∀ i j, 0 ≤ p.2.2 i j) ∧ IsBinaryVec p.2.1 := Iff.rfl

/-- The origin belongs to `chiL c d` unconditionally. -/
theorem zero_mem_chiL {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    (0 : XYQSpace m n) ∈ chiL c d :=
  ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ ↦ le_rfl,
    fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, isBinaryVec_zero⟩

/-- Slice $\chi^L(\hat{y}) = \{[x, y, q] \in \chi^L \mid y = \hat{y}\}$ at a fixed location
vector. -/
def chiLSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    Set (XYQSpace m n) :=
  {p ∈ chiL c d | p.2.1 = y}

/-- Definitional unfolding of `chiLSlice`. -/
lemma chiLSlice_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) (y : Fin n → ℝ) :
    chiLSlice c d y = {p ∈ chiL c d | p.2.1 = y} := rfl

/-- Membership characterization for `chiLSlice`. -/
@[simp, grind =]
lemma mem_chiLSlice_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ} {y : Fin n → ℝ}
    {p : XYQSpace m n} : p ∈ chiLSlice c d y ↔ p ∈ chiL c d ∧ p.2.1 = y := Iff.rfl

/-- Restricted convex hull $\mathcal{C}(I, J)$ consisting of points in $\mathrm{conv}(\chi^L)$
supported on customer subset $I \subseteq [m]$ and facility subset $J \subseteq [n]$. -/
def restrictedHull {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) : Set (XYQSpace m n) :=
  {p ∈ convexHull ℝ (chiL c d) |
    (∀ j, j ∉ J → p.2.1 j = 0) ∧ (∀ i j, ¬ (i ∈ I ∧ j ∈ J) → p.1 i j = 0 ∧ p.2.2 i j = 0)}

/-- Definitional unfolding of `restrictedHull`. -/
lemma restrictedHull_def {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    restrictedHull c d I J =
      {p ∈ convexHull ℝ (chiL c d) |
        (∀ j, j ∉ J → p.2.1 j = 0) ∧
        (∀ i j, ¬ (i ∈ I ∧ j ∈ J) → p.1 i j = 0 ∧ p.2.2 i j = 0)} := rfl

/-- Membership characterization for `restrictedHull`. -/
@[simp, grind =]
lemma mem_restrictedHull_iff {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {I : Finset (Fin m)} {J : Finset (Fin n)} {p : XYQSpace m n} :
    p ∈ restrictedHull c d I J ↔
      p ∈ convexHull ℝ (chiL c d) ∧ (∀ j, j ∉ J → p.2.1 j = 0) ∧
        (∀ i j, ¬ (i ∈ I ∧ j ∈ J) → p.1 i j = 0 ∧ p.2.2 i j = 0) := Iff.rfl

/-- The origin belongs to `restrictedHull c d I J` unconditionally. -/
theorem zero_mem_restrictedHull {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    (0 : XYQSpace m n) ∈ restrictedHull c d I J :=
  ⟨subset_convexHull ℝ (chiL c d) (zero_mem_chiL c d), fun _ _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

/-- Every point of `restrictedHull c d I J` belongs to `convexHull ℝ (chiL c d)`. -/
theorem restrictedHull_subset_convexHull_chiL {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    restrictedHull c d I J ⊆ convexHull ℝ (chiL c d) := fun _ hp ↦ hp.1

/-! ### Linear constraint inheritance on `convexHull ℝ (chiL c d)` and slice exactness -/

private lemma le_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (f : E →ₗ[ℝ] ℝ) (b : ℝ) (hS : ∀ z ∈ S, f z ≤ b) {p : E}
    (hp : p ∈ convexHull ℝ S) : f p ≤ b :=
  convexHull_min (s := S) (t := f ⁻¹' Set.Iic b) hS ((convex_Iic b).linear_preimage f) hp

/-- Capacity constraint $\sum_i x_{ij} \le c_j y_j$ holds on all of $\mathrm{conv}(\chi^L)$. -/
theorem sum_x_le_cap_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (j : Fin n) :
    ∑ i, p.1 i j ≤ c j * p.2.1 j :=
  sub_nonpos.mp <| le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ (∑ i, z.1 i j) - c j * z.2.1 j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib, mul_add]; ring)
      (fun _ _ ↦ by simp [← Finset.mul_sum, mul_sub, mul_left_comm]))
    0 (fun _ hz ↦ sub_nonpos.mpr (hz.1 j)) hp

/-- Linearized demand constraint $\sum_j x_{ij} \le \sum_j d_{ij} q_{ij}$ holds on
$\mathrm{conv}(\chi^L)$. -/
theorem sum_x_le_sum_dq_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (i : Fin m) :
    ∑ j, p.1 i j ≤ ∑ j, d i j * p.2.2 i j :=
  sub_nonpos.mp <| le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ (∑ j, z.1 i j) - ∑ j, d i j * z.2.2 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib, mul_add]; ring)
      (fun _ _ ↦ by simp [← Finset.mul_sum, mul_sub, mul_left_comm]))
    0 (fun _ hz ↦ sub_nonpos.mpr (hz.2.1 i)) hp

/-- Simplex constraint $\sum_j q_{ij} \le 1$ holds on all of $\mathrm{conv}(\chi^L)$. -/
theorem sum_q_le_one_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (i : Fin m) :
    ∑ j, p.2.2 i j ≤ 1 :=
  le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ ∑ j, z.2.2 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [← Finset.mul_sum]))
    1 (fun _ hz ↦ hz.2.2.1 i) hp

/-- Variable upper bound $q_{ij} \le y_j$ holds on all of $\mathrm{conv}(\chi^L)$. -/
theorem q_le_y_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (i : Fin m) (j : Fin n) :
    p.2.2 i j ≤ p.2.1 j :=
  sub_nonpos.mp <| le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ z.2.2 i j - z.2.1 j)
      (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp [mul_sub]))
    0 (fun _ hz ↦ sub_nonpos.mpr (hz.2.2.2.1 i j)) hp

/-- Nonnegativity $x_{ij} \ge 0$ holds on all of $\mathrm{conv}(\chi^L)$. -/
theorem x_nonneg_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (i : Fin m) (j : Fin n) :
    0 ≤ p.1 i j :=
  neg_nonpos.mp <| le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ -z.1 i j) (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp))
    0 (fun _ hz ↦ neg_nonpos.mpr (hz.2.2.2.2.1 i j)) hp

/-- Nonnegativity $q_{ij} \ge 0$ holds on all of $\mathrm{conv}(\chi^L)$. -/
theorem q_nonneg_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (i : Fin m) (j : Fin n) :
    0 ≤ p.2.2 i j :=
  neg_nonpos.mp <| le_of_mem_convexHull (chiL c d)
    (mkLinearFunctionalXYQ (fun z ↦ -z.2.2 i j) (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp))
    0 (fun _ hz ↦ neg_nonpos.mpr (hz.2.2.2.2.2.1 i j)) hp

/-- Every facility coordinate $y_j$ on $\mathrm{conv}(\chi^L)$ lies in $[0, 1]$. -/
theorem y_mem_Icc_of_mem_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {p : XYQSpace m n} (hp : p ∈ convexHull ℝ (chiL c d)) (j : Fin n) :
    p.2.1 j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨neg_nonpos.mp <| le_of_mem_convexHull (chiL c d)
      (mkLinearFunctionalXYQ (fun z ↦ -z.2.1 j) (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp))
      0 (fun _ hz ↦ neg_nonpos.mpr (hz.2.2.2.2.2.2.nonneg j)) hp,
    le_of_mem_convexHull (chiL c d)
      (mkLinearFunctionalXYQ (fun z ↦ z.2.1 j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl))
      1 (fun _ hz ↦ hz.2.2.2.2.2.2.le_one j) hp⟩

/-- Binary-slice exactness: any point $p \in \mathrm{conv}(\chi^L)$ whose facility component $p.2.1$
is binary already belongs to $\chi^L$. -/
theorem mem_chiL_of_mem_convexHull_chiL_of_isBinaryVec {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} {p : XYQSpace m n}
    (hp : p ∈ convexHull ℝ (chiL c d)) (hy : IsBinaryVec p.2.1) : p ∈ chiL c d :=
  ⟨sum_x_le_cap_of_mem_convexHull_chiL hp, sum_x_le_sum_dq_of_mem_convexHull_chiL hp,
    sum_q_le_one_of_mem_convexHull_chiL hp, q_le_y_of_mem_convexHull_chiL hp,
    x_nonneg_of_mem_convexHull_chiL hp, q_nonneg_of_mem_convexHull_chiL hp, hy⟩

/-- The restricted hull $\mathcal{C}(I, J)$ coincides with the convex hull of the subset of
$\chi^L$ supported on $I$ and $J$. -/
theorem restrictedHull_eq_convexHull_inter {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    restrictedHull c d I J =
      convexHull ℝ {p ∈ chiL c d | (∀ j, j ∉ J → p.2.1 j = 0) ∧
        (∀ i j, ¬ (i ∈ I ∧ j ∈ J) → p.1 i j = 0 ∧ p.2.2 i j = 0)} := by
  classical
  let Z0 : Set (XYQSpace m n) :=
    {p ∈ chiL c d | (∀ j, j ∉ J → p.2.1 j = 0) ∧
      (∀ i j, ¬ (i ∈ I ∧ j ∈ J) → p.1 i j = 0 ∧ p.2.2 i j = 0)}
  refine Subset.antisymm (fun p ⟨hp_hull, hy0, hxq0⟩ ↦ ?_) ?_
  · rw [mem_convexHull_iff_exists_fintype] at hp_hull
    obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hsum⟩ := hp_hull
    let K : Finset ι := Finset.univ.filter (fun k ↦ 0 < w k)
    have hzero : ∀ k, k ∉ K → w k = 0 := fun k hk ↦
      le_antisymm (not_lt.mp fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩))
        (hw_nn k)
    have hsumK : ∑ k ∈ K, w k • z k = p := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ by simp [hzero k hk]
    have hwK_sum : ∑ k ∈ K, w k = 1 := by
      rw [← hw_sum]; exact Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ hzero k hk
    have hzK_Z0 : ∀ k ∈ K, z k ∈ Z0 := fun k hk ↦ by
      have hwk : 0 < w k := (Finset.mem_filter.mp hk).2
      refine ⟨hz_mem k, fun j hj ↦ ?_, fun i j hij ↦ ⟨?_, ?_⟩⟩
      · have hsum_y : ∑ r ∈ K, w r * (z r).2.1 j = 0 := by
          simpa [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, hy0 j hj] using
            congrFun (congrArg (fun u : XYQSpace m n ↦ u.2.1) hsumK) j
        exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
          mul_nonneg (Finset.mem_filter.mp hr).2.le ((hz_mem r).2.2.2.2.2.2.nonneg j)).mp
          hsum_y k hk)).resolve_left hwk.ne'
      · have hsum_x : ∑ r ∈ K, w r * (z r).1 i j = 0 := by
          simpa [Prod.fst_sum, Finset.sum_apply, (hxq0 i j hij).1] using
            congrFun (congrFun (congrArg Prod.fst hsumK) i) j
        exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
          mul_nonneg (Finset.mem_filter.mp hr).2.le ((hz_mem r).2.2.2.2.1 i j)).mp
          hsum_x k hk)).resolve_left hwk.ne'
      · have hsum_q : ∑ r ∈ K, w r * (z r).2.2 i j = 0 := by
          simpa [Prod.snd_sum, Finset.sum_apply, (hxq0 i j hij).2] using
            congrFun (congrFun (congrArg (fun u : XYQSpace m n ↦ u.2.2) hsumK) i) j
        exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦
          mul_nonneg (Finset.mem_filter.mp hr).2.le ((hz_mem r).2.2.2.2.2.1 i j)).mp
          hsum_q k hk)).resolve_left hwk.ne'
    rw [← hsumK]
    exact (convex_convexHull ℝ Z0).sum_mem (fun k hk ↦ (Finset.mem_filter.mp hk).2.le) hwK_sum
      fun k hk ↦ subset_convexHull ℝ Z0 (hzK_Z0 k hk)
  · refine convexHull_min (s := Z0) (t := restrictedHull c d I J)
      (fun _ ⟨hpL, hy0, hxq0⟩ ↦ ⟨subset_convexHull ℝ (chiL c d) hpL, hy0, hxq0⟩) ?_
    intro a ⟨ha, hay, haxq⟩ b ⟨hb, hby, hbxq⟩ u v hu hv huv
    exact ⟨(convex_convexHull ℝ (chiL c d)) ha hb hu hv huv,
      fun j hj ↦ by simp [hay j hj, hby j hj],
      fun i j hij ↦ ⟨by simp [(haxq i j hij).1, (hbxq i j hij).1],
        by simp [(haxq i j hij).2, (hbxq i j hij).2]⟩⟩

/-! ### Polytopality of `convexHull ℝ (chi c d)` and `convexHull ℝ (chiL c d)` -/

private def clmSubConst {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (l : StrongDual ℝ E) (b : ℝ) : E →ᴬ[ℝ] ℝ where
  toFun x := l x - b
  linear := l.toLinearMap
  map_vadd' := by intro p v; simp only [vadd_eq_add, map_add, ContinuousLinearMap.coe_coe]; ring
  cont := by exact l.continuous.sub continuous_const

private lemma isConvexPolyhedron_setOf_linearMap_le {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (f : ι → (E →ₗ[ℝ] ℝ)) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ k, f k x ≤ b k} := by
  have heq : {x : E | ∀ k, f k x ≤ b k} =
      {x : E | ∀ k, clmSubConst (f k).toContinuousLinearMap (b k) x ≤ 0} := by
    ext x; exact forall_congr' fun k ↦ sub_nonpos.symm
  rw [heq]; exact TauCeti.isConvexPolyhedron_setOf_forall _

private lemma isConvexPolyhedron_setOf_linearMap_eq {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    (f : ι → (E →ₗ[ℝ] ℝ)) (b : ι → ℝ) :
    TauCeti.IsConvexPolyhedron {x : E | ∀ k, f k x = b k} := by
  have heq : {x : E | ∀ k, f k x = b k} =
      {x : E | ∀ k, f k x ≤ b k} ∩ {x : E | ∀ k, (-f k) x ≤ -b k} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, LinearMap.neg_apply, neg_le_neg_iff]
    exact ⟨fun h ↦ ⟨fun k ↦ (h k).le, fun k ↦ (h k).ge⟩,
      fun ⟨h1, h2⟩ k ↦ le_antisymm (h1 k) (h2 k)⟩
  rw [heq]
  exact (isConvexPolyhedron_setOf_linearMap_le f b).inter
    (isConvexPolyhedron_setOf_linearMap_le (fun k ↦ -f k) (fun k ↦ -b k))

private lemma isPolytope_convexHull_biUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) {f : ι → Set E} (hf : ∀ a ∈ s, Convex.IsPolytope (f a)) :
    Convex.IsPolytope (convexHull ℝ (⋃ a ∈ s, f a)) := by
  classical
  let S : ι → Finset E := fun a ↦ if ha : a ∈ s then (hf a ha).choose else ∅
  have hS : ∀ a ∈ s, convexHull ℝ (S a : Set E) = f a := fun a ha ↦ by
    simpa [S, ha] using (hf a ha).choose_spec
  refine ⟨s.biUnion S, Subset.antisymm
    (convexHull_min (s := ((s.biUnion S : Finset E) : Set E)) (t := convexHull ℝ (⋃ a ∈ s, f a))
      ?_ (convex_convexHull ℝ _))
    (convexHull_min (s := ⋃ a ∈ s, f a) (t := convexHull ℝ ((s.biUnion S : Finset E) : Set E))
      ?_ (convex_convexHull ℝ _))⟩
  · intro x hx
    obtain ⟨a, ha, hxS⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
    exact subset_convexHull ℝ _ (mem_biUnion ha (hS a ha ▸ subset_convexHull ℝ _ hxS))
  · intro x hx
    obtain ⟨a, ha, hxf⟩ := mem_iUnion₂.mp hx
    rw [← hS a ha] at hxf
    exact convexHull_mono (fun z hz ↦ Finset.mem_coe.mpr
      (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_coe.mp hz⟩)) hxf

/-- Decomposition of $\chi$ into its finite union of fixed-$y$ binary slices. -/
theorem chi_eq_biUnion_chiSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    chi c d = ⋃ y ∈ binaryVecFinset n, chiSlice c d y := by
  ext p; simp only [mem_iUnion, mem_binaryVecFinset_iff, mem_chiSlice_iff]
  exact ⟨fun hp ↦ ⟨p.2, hp.2.2.2, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩

/-- Decomposition of $\mathrm{conv}(\chi)$ as the convex hull of the union of binary slices
$\chi(\hat{y})$. -/
theorem convexHull_chi_eq_convexHull_biUnion_chiSlice {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    convexHull ℝ (chi c d) = convexHull ℝ (⋃ y ∈ binaryVecFinset n, chiSlice c d y) :=
  congrArg (convexHull ℝ) (chi_eq_biUnion_chiSlice c d)

/-- Decomposition of $\chi^L$ into its finite union of fixed-$y$ binary slices. -/
theorem chiL_eq_biUnion_chiLSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    chiL c d = ⋃ y ∈ binaryVecFinset n, chiLSlice c d y := by
  ext p; simp only [mem_iUnion, mem_binaryVecFinset_iff, mem_chiLSlice_iff]
  exact ⟨fun hp ↦ ⟨p.2.1, hp.2.2.2.2.2.2, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩

/-- Decomposition of $\mathrm{conv}(\chi^L)$ as the convex hull of the union of binary slices
$\chi^L(\hat{y})$. -/
theorem convexHull_chiL_eq_convexHull_biUnion_chiLSlice {m n : ℕ}
    (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    convexHull ℝ (chiL c d) = convexHull ℝ (⋃ y ∈ binaryVecFinset n, chiLSlice c d y) :=
  congrArg (convexHull ℝ) (chiL_eq_biUnion_chiLSlice c d)

private lemma mul_le_norm_mul_norm {n : ℕ} (c y : Fin n → ℝ) (j : Fin n) :
    c j * y j ≤ ‖c‖ * ‖y‖ :=
  (le_abs_self _).trans <| by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (norm_le_pi_norm c j) (norm_le_pi_norm y j) (norm_nonneg _) (norm_nonneg _)

/-- Every fixed-$y$ slice $\chi(\hat{y})$ for a binary vector $\hat{y}$ is a convex polytope. -/
theorem isPolytope_chiSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) : Convex.IsPolytope (chiSlice c d y) := by
  let fcap : Fin n → (XYSpace m n →ₗ[ℝ] ℝ) := fun j ↦
    mkLinearFunctionalXY (fun p ↦ ∑ i, p.1 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [← Finset.mul_sum])
  let fdmd : Fin m → (XYSpace m n →ₗ[ℝ] ℝ) := fun i ↦
    mkLinearFunctionalXY (fun p ↦ ∑ j, p.1 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [← Finset.mul_sum])
  let fxnn : Fin m × Fin n → (XYSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXY (fun p ↦ -p.1 q.1 q.2)
      (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp)
  let fy : Fin n → (XYSpace m n →ₗ[ℝ] ℝ) := fun j ↦
    mkLinearFunctionalXY (fun p ↦ p.2 j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hpoly : TauCeti.IsConvexPolyhedron (chiSlice c d y) := by
    have heq : chiSlice c d y =
        ({p | ∀ j, fcap j p ≤ c j * y j} ∩ {p | ∀ i, fdmd i p ≤ maxAttractionRHS d y i}) ∩
        ({p | ∀ q, fxnn q p ≤ 0} ∩ {p | ∀ j, fy j p = y j}) := by
      ext p
      simp only [mem_chiSlice_iff, mem_chi_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.forall,
        fcap, fdmd, fxnn, fy, mkLinearFunctionalXY, LinearMap.coe_mk, AddHom.coe_mk, neg_nonpos]
      exact ⟨fun ⟨⟨hcap, hdmd, hnn, _⟩, hpy⟩ ↦ by
          rw [hpy] at hcap hdmd; exact ⟨⟨hcap, hdmd⟩, hnn, fun j ↦ congrFun hpy j⟩,
        fun ⟨⟨hcap, hdmd⟩, hnn, hpy⟩ ↦ by rw [funext hpy]; exact ⟨⟨hcap, hdmd, hnn, hy⟩, rfl⟩⟩
    rw [heq]
    exact ((isConvexPolyhedron_setOf_linearMap_le fcap _).inter
      (isConvexPolyhedron_setOf_linearMap_le fdmd _)).inter
      ((isConvexPolyhedron_setOf_linearMap_le fxnn _).inter
        (isConvexPolyhedron_setOf_linearMap_eq fy y))
  rcases (chiSlice c d y).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; exact Convex.isPolytope_empty
  · let R : ℝ := ‖c‖ * ‖y‖ + ‖y‖
    have hR : 0 ≤ R := by positivity
    have hcomp : IsCompact (chiSlice c d y) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : XYSpace m n) R)
        hpoly.isClosed fun p ⟨⟨hcap, _, hnn, _⟩, hpy⟩ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
          refine ⟨(pi_norm_le_iff_of_nonneg hR).mpr fun i ↦
            (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ ?_, ?_⟩
          · rw [Real.norm_of_nonneg (hnn i j)]
            have h1 := Finset.single_le_sum (fun r _ ↦ hnn r j) (Finset.mem_univ i)
            have hcapj : ∑ r, p.1 r j ≤ c j * y j := by simpa [hpy] using hcap j
            dsimp [R]; linarith [mul_le_norm_mul_norm c y j, norm_nonneg y]
          · rw [hpy]; dsimp [R]; linarith [mul_nonneg (norm_nonneg c) (norm_nonneg y)]
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

/-- The convex hull $\mathrm{conv}(\chi)$ is a convex polytope. -/
theorem isPolytope_convexHull_chi {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    Convex.IsPolytope (convexHull ℝ (chi c d)) := by
  rw [convexHull_chi_eq_convexHull_biUnion_chiSlice]
  exact isPolytope_convexHull_biUnion (binaryVecFinset n) fun _ hy ↦
    isPolytope_chiSlice c d (mem_binaryVecFinset_iff.mp hy)

/-- The convex hull $\mathrm{conv}(\chi)$ is a compact convex polyhedron. -/
theorem isCompactPolyhedron_convexHull_chi {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    Convex.IsCompactPolyhedron (convexHull ℝ (chi c d)) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨0, subset_convexHull ℝ _ (zero_mem_chi c d)⟩, isPolytope_convexHull_chi c d⟩

/-- Every fixed-$y$ lifted slice $\chi^L(\hat{y})$ for a binary vector $\hat{y}$ is a convex
polytope. -/
theorem isPolytope_chiLSlice {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    {y : Fin n → ℝ} (hy : IsBinaryVec y) : Convex.IsPolytope (chiLSlice c d y) := by
  let fcap : Fin n → (XYQSpace m n →ₗ[ℝ] ℝ) := fun j ↦
    mkLinearFunctionalXYQ (fun p ↦ ∑ i, p.1 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [← Finset.mul_sum])
  let fdmd : Fin m → (XYQSpace m n →ₗ[ℝ] ℝ) := fun i ↦
    mkLinearFunctionalXYQ (fun p ↦ (∑ j, p.1 i j) - ∑ j, d i j * p.2.2 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib, mul_add]; ring)
      (fun _ _ ↦ by simp [← Finset.mul_sum, mul_sub, mul_left_comm])
  let fq1 : Fin m → (XYQSpace m n →ₗ[ℝ] ℝ) := fun i ↦
    mkLinearFunctionalXYQ (fun p ↦ ∑ j, p.2.2 i j)
      (fun _ _ ↦ by simp [Finset.sum_add_distrib]) (fun _ _ ↦ by simp [← Finset.mul_sum])
  let fqy : Fin m × Fin n → (XYQSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXYQ (fun p ↦ p.2.2 q.1 q.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let fxnn : Fin m × Fin n → (XYQSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXYQ (fun p ↦ -p.1 q.1 q.2)
      (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp)
  let fqnn : Fin m × Fin n → (XYQSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXYQ (fun p ↦ -p.2.2 q.1 q.2)
      (fun _ _ ↦ by simp [add_comm]) (fun _ _ ↦ by simp)
  let fy : Fin n → (XYQSpace m n →ₗ[ℝ] ℝ) := fun j ↦
    mkLinearFunctionalXYQ (fun p ↦ p.2.1 j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  have hpoly : TauCeti.IsConvexPolyhedron (chiLSlice c d y) := by
    have heq : chiLSlice c d y =
        ({p | ∀ j, fcap j p ≤ c j * y j} ∩ {p | ∀ i, fdmd i p ≤ 0}) ∩
        (({p | ∀ i, fq1 i p ≤ 1} ∩ {p | ∀ q, fqy q p ≤ y q.2}) ∩
          ({p | ∀ q, fxnn q p ≤ 0} ∩ ({p | ∀ q, fqnn q p ≤ 0} ∩ {p | ∀ j, fy j p = y j}))) := by
      ext p
      simp only [mem_chiLSlice_iff, mem_chiL_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.forall,
        fcap, fdmd, fq1, fqy, fxnn, fqnn, fy, mkLinearFunctionalXYQ, LinearMap.coe_mk,
        AddHom.coe_mk, sub_nonpos, neg_nonpos]
      exact ⟨fun ⟨⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, _⟩, hpy⟩ ↦ by
          rw [hpy] at hcap hqy
          exact ⟨⟨hcap, hdmd⟩, ⟨hq1, hqy⟩, hxnn, hqnn, fun j ↦ congrFun hpy j⟩,
        fun ⟨⟨hcap, hdmd⟩, ⟨hq1, hqy⟩, hxnn, hqnn, hpy⟩ ↦ by
          rw [funext hpy]; exact ⟨⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, hy⟩, rfl⟩⟩
    rw [heq]
    exact ((isConvexPolyhedron_setOf_linearMap_le fcap _).inter
      (isConvexPolyhedron_setOf_linearMap_le fdmd _)).inter
      (((isConvexPolyhedron_setOf_linearMap_le fq1 _).inter
        (isConvexPolyhedron_setOf_linearMap_le fqy _)).inter
        ((isConvexPolyhedron_setOf_linearMap_le fxnn _).inter
          ((isConvexPolyhedron_setOf_linearMap_le fqnn _).inter
            (isConvexPolyhedron_setOf_linearMap_eq fy y))))
  rcases (chiLSlice c d y).eq_empty_or_nonempty with h0 | hne
  · rw [h0]; exact Convex.isPolytope_empty
  · let R : ℝ := ‖c‖ * ‖y‖ + ‖y‖ + 1
    have hR : 0 ≤ R := by positivity
    have hcomp : IsCompact (chiLSlice c d y) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall (0 : XYQSpace m n) R)
        hpoly.isClosed fun p ⟨⟨hcap, _, _, hqy, hxnn, hqnn, _⟩, hpy⟩ ↦ by
          rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
          refine ⟨(pi_norm_le_iff_of_nonneg hR).mpr fun i ↦
            (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ ?_, ?_⟩
          · rw [Real.norm_of_nonneg (hxnn i j)]
            have h1 := Finset.single_le_sum (fun r _ ↦ hxnn r j) (Finset.mem_univ i)
            have hcapj : ∑ r, p.1 r j ≤ c j * y j := by simpa [hpy] using hcap j
            dsimp [R]; linarith [mul_le_norm_mul_norm c y j, norm_nonneg y]
          · rw [Prod.norm_def, max_le_iff]
            refine ⟨by rw [hpy]; dsimp [R]; linarith [mul_nonneg (norm_nonneg c) (norm_nonneg y)],
              (pi_norm_le_iff_of_nonneg hR).mpr fun i ↦
                (pi_norm_le_iff_of_nonneg hR).mpr fun j ↦ ?_⟩
            rw [Real.norm_of_nonneg (hqnn i j)]
            have hle1 : p.2.2 i j ≤ 1 := (hqy i j).trans (hpy ▸ hy.le_one j)
            dsimp [R]; linarith [mul_nonneg (norm_nonneg c) (norm_nonneg y), norm_nonneg y]
    exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp ⟨hne, hcomp, hpoly⟩).2

/-- The lifted convex hull $\mathrm{conv}(\chi^L)$ is a convex polytope. -/
theorem isPolytope_convexHull_chiL {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    Convex.IsPolytope (convexHull ℝ (chiL c d)) := by
  rw [convexHull_chiL_eq_convexHull_biUnion_chiLSlice]
  exact isPolytope_convexHull_biUnion (binaryVecFinset n) fun _ hy ↦
    isPolytope_chiLSlice c d (mem_binaryVecFinset_iff.mp hy)

/-- The lifted convex hull $\mathrm{conv}(\chi^L)$ is a compact convex polyhedron. -/
theorem isCompactPolyhedron_convexHull_chiL {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ) :
    Convex.IsCompactPolyhedron (convexHull ℝ (chiL c d)) :=
  Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨0, subset_convexHull ℝ _ (zero_mem_chiL c d)⟩, isPolytope_convexHull_chiL c d⟩

/-- The restricted hull $\mathcal{C}(I, J)$ is a compact convex polyhedron. -/
theorem isCompactPolyhedron_restrictedHull {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Convex.IsCompactPolyhedron (restrictedHull c d I J) := by
  have hcpL := isCompactPolyhedron_convexHull_chiL c d
  let fy : {j : Fin n // j ∉ J} → (XYQSpace m n →ₗ[ℝ] ℝ) := fun j ↦
    mkLinearFunctionalXYQ (fun p ↦ p.2.1 j.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let fx : {q : Fin m × Fin n // ¬ (q.1 ∈ I ∧ q.2 ∈ J)} → (XYQSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXYQ (fun p ↦ p.1 q.1.1 q.1.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let fq : {q : Fin m × Fin n // ¬ (q.1 ∈ I ∧ q.2 ∈ J)} → (XYQSpace m n →ₗ[ℝ] ℝ) := fun q ↦
    mkLinearFunctionalXYQ (fun p ↦ p.2.2 q.1.1 q.1.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let S_sub : Set (XYQSpace m n) :=
    {p | ∀ j, fy j p = 0} ∩ ({p | ∀ q, fx q p = 0} ∩ {p | ∀ q, fq q p = 0})
  have hpolyS : TauCeti.IsConvexPolyhedron S_sub :=
    (isConvexPolyhedron_setOf_linearMap_eq fy 0).inter
      ((isConvexPolyhedron_setOf_linearMap_eq fx 0).inter
        (isConvexPolyhedron_setOf_linearMap_eq fq 0))
  have heq : restrictedHull c d I J = convexHull ℝ (chiL c d) ∩ S_sub := by
    ext p
    simp only [mem_restrictedHull_iff, S_sub, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.forall,
      Prod.forall, fy, fx, fq, mkLinearFunctionalXYQ, LinearMap.coe_mk, AddHom.coe_mk]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨hy0, hxq0⟩ ↦ ⟨hy0, fun i j hij ↦ (hxq0 i j hij).1, fun i j hij ↦ (hxq0 i j hij).2⟩,
       fun ⟨hy0, hx0, hq0⟩ ↦ ⟨hy0, fun i j hij ↦ ⟨hx0 i j hij, hq0 i j hij⟩⟩⟩
  have hpoly : TauCeti.IsConvexPolyhedron (restrictedHull c d I J) := by
    rw [heq]; exact hcpL.isConvexPolyhedron.inter hpolyS
  exact ⟨⟨0, zero_mem_restrictedHull c d I J⟩,
    IsCompact.of_isClosed_subset hcpL.isCompact hpoly.isClosed
      (restrictedHull_subset_convexHull_chiL c d I J), hpoly⟩

/-- The restricted hull $\mathcal{C}(I, J)$ is a convex polytope. -/
theorem isPolytope_restrictedHull {m n : ℕ} (c : Fin n → ℝ) (d : Fin m → Fin n → ℝ)
    (I : Finset (Fin m)) (J : Finset (Fin n)) :
    Convex.IsPolytope (restrictedHull c d I J) :=
  (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_restrictedHull c d I J)).2

/-! ### Projection equivalence between `chi` and `chiL` -/

/-- For nonnegative demands $d_{ij} \ge 0$ and any binary vector $y$, the slice $\chi(y)$ is the
`projXY` image of the lifted slice $\chi^L(y)$. -/
theorem chiSlice_eq_projXY_chiLSlice {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    {y : Fin n → ℝ} (hd : ∀ i j, 0 ≤ d i j) (hy : IsBinaryVec y) :
    chiSlice c d y = projXY m n '' chiLSlice c d y := by
  classical
  refine Subset.antisymm (fun p ⟨⟨hcap, hdmd, hxnn, _⟩, hpy⟩ ↦ ?_) ?_
  · let q : Fin m → Fin n → ℝ := fun i ↦
      if hS : (openFacilities y).Nonempty then
        Pi.single (Finset.exists_mem_eq_sup' hS (d i)).choose 1
      else 0
    refine ⟨(p.1, y, q), ⟨⟨fun j ↦ by simpa [hpy] using hcap j, fun i ↦ ?_, fun i ↦ ?_,
      fun i j ↦ ?_, hxnn, fun i j ↦ ?_, hy⟩, rfl⟩, Prod.ext rfl hpy.symm⟩
    · have hi : ∑ j, p.1 i j ≤ maxDemandOn d (openFacilities y) i := by
        simpa [hpy, maxAttractionRHS_eq_maxDemandOn hy (hd i)] using hdmd i
      dsimp only [q]; split_ifs with hS
      · set k := (Finset.exists_mem_eq_sup' hS (d i)).choose
        have hk_spec := (Finset.exists_mem_eq_sup' hS (d i)).choose_spec
        rw [maxDemandOn_of_nonempty d hS, hk_spec.2] at hi
        have hsum_k : (∑ x : Fin n, d i x * (Pi.single k (1 : ℝ) : Fin n → ℝ) x) = d i k := by
          rw [Finset.sum_eq_single k (fun x _ hxk ↦ by rw [Pi.single_eq_of_ne hxk, mul_zero])
            (fun hk_mem ↦ False.elim (hk_mem (Finset.mem_univ k)))]; simp
        rwa [hsum_k]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, maxDemandOn_empty] at hi; simpa using hi
    · dsimp only [q]; split_ifs with hS <;> simp
    · dsimp only [q]; split_ifs with hS
      · set k := (Finset.exists_mem_eq_sup' hS (d i)).choose
        have hkS : k ∈ openFacilities y := (Finset.exists_mem_eq_sup' hS (d i)).choose_spec.1
        by_cases hjk : j = k
        · subst hjk; rw [Pi.single_eq_same, mem_openFacilities_iff.mp hkS]
        · rw [Pi.single_eq_of_ne hjk]; exact hy.nonneg j
      · exact hy.nonneg j
    · dsimp only [q]; split_ifs with hS
      · by_cases hjk : j = (Finset.exists_mem_eq_sup' hS (d i)).choose
        · rw [hjk, Pi.single_eq_same]; norm_num
        · rw [Pi.single_eq_of_ne hjk]
      · exact le_rfl
  · rintro _ ⟨p, ⟨⟨hcap, hdmd, hq1, hqy, hxnn, hqnn, _⟩, rfl⟩, rfl⟩
    refine ⟨⟨hcap, fun i ↦ ?_, hxnn, hy⟩, rfl⟩
    have hM_nn : 0 ≤ maxAttractionRHS d p.2.1 i := by
      rw [maxAttractionRHS_eq_maxDemandOn hy (hd i)]; exact maxDemandOn_nonneg fun j _ ↦ hd i j
    have hterm : ∀ j : Fin n, d i j * p.2.2 i j ≤ maxAttractionRHS d p.2.1 i * p.2.2 i j := by
      intro j; rcases hy j with h0 | h1
      · simp [le_antisymm (h0 ▸ hqy i j) (hqnn i j)]
      · refine mul_le_mul_of_nonneg_right ?_ (hqnn i j)
        rw [maxAttractionRHS_eq_maxDemandOn hy (hd i)]
        exact le_maxDemandOn (mem_openFacilities_iff.mpr h1)
    calc ∑ j, p.1 i j ≤ ∑ j, d i j * p.2.2 i j := hdmd i
      _ ≤ ∑ j, maxAttractionRHS d p.2.1 i * p.2.2 i j := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = maxAttractionRHS d p.2.1 i * ∑ j, p.2.2 i j := (Finset.mul_sum _ _ _).symm
      _ ≤ maxAttractionRHS d p.2.1 i * 1 := mul_le_mul_of_nonneg_left (hq1 i) hM_nn
      _ = maxAttractionRHS d p.2.1 i := mul_one _

/-- For nonnegative demands $d_{ij} \ge 0$, the mixed-binary set $\chi$ is the coordinate
projection of $\chi^L$ onto $[x, y]$. -/
theorem chi_eq_projXY_chiL {m n : ℕ} {c : Fin n → ℝ} {d : Fin m → Fin n → ℝ}
    (hd : ∀ i j, 0 ≤ d i j) : chi c d = projXY m n '' chiL c d := by
  rw [chi_eq_biUnion_chiSlice, chiL_eq_biUnion_chiLSlice, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun _ hy ↦
    chiSlice_eq_projXY_chiLSlice hd (mem_binaryVecFinset_iff.mp hy)

/-- For nonnegative demands $d_{ij} \ge 0$, the polytope $\mathrm{conv}(\chi)$ is the coordinate
projection of $\mathrm{conv}(\chi^L)$ onto $[x, y]$. -/
theorem convexHull_chi_eq_projXY_convexHull_chiL {m n : ℕ} {c : Fin n → ℝ}
    {d : Fin m → Fin n → ℝ} (hd : ∀ i j, 0 ≤ d i j) :
    convexHull ℝ (chi c d) = projXY m n '' convexHull ℝ (chiL c d) := by
  rw [chi_eq_projXY_chiL hd]; exact ((projXY m n).toLinearMap.image_convexHull (chiL c d)).symm

/-! ### Valid and facet-defining inequalities and projection preservation -/

/-- A continuous linear inequality $L(z) \le \gamma$ is **valid** for $P \subseteq E$ if every
point $z \in P$ satisfies $L(z) \le \gamma$. -/
def IsValidInequality {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (L : StrongDual ℝ E) (γ : ℝ) : Prop := ∀ z ∈ P, L z ≤ γ

/-- Definitional unfolding of `IsValidInequality`. -/
lemma isValidInequality_def {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (L : StrongDual ℝ E) (γ : ℝ) : IsValidInequality P L γ = (∀ z ∈ P, L z ≤ γ) := rfl

/-- Pointwise characterization of `IsValidInequality`. -/
@[simp, grind =]
lemma isValidInequality_iff {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {L : StrongDual ℝ E} {γ : ℝ} : IsValidInequality P L γ ↔ ∀ z ∈ P, L z ≤ γ :=
  Iff.rfl

/-- Validity of $L(z) \le \gamma$ on $\mathrm{conv}(S)$ is equivalent to validity on $S$. -/
theorem isValidInequality_convexHull_iff {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {S : Set E} {L : StrongDual ℝ E} {γ : ℝ} :
    IsValidInequality (convexHull ℝ S) L γ ↔ ∀ z ∈ S, L z ≤ γ :=
  ⟨fun h z hz ↦ h z (subset_convexHull ℝ S hz),
   fun h ↦ convexHull_min (s := S) (t := L.toLinearMap ⁻¹' Set.Iic γ) h
     ((convex_Iic γ).linear_preimage L.toLinearMap)⟩

/-- A continuous linear inequality $L(z) \le \gamma$ is **facet-defining** for $P \subseteq E$ if
it is valid for $P$ and its active hyperplane slice $\{z \in P \mid L(z) = \gamma\}$ is a facet of
$P$. -/
def IsFacetDefiningInequality {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (L : StrongDual ℝ E) (γ : ℝ) : Prop :=
  IsValidInequality P L γ ∧ Convex.IsFacet P {z ∈ P | L z = γ}

/-- Definitional unfolding of `IsFacetDefiningInequality`. -/
lemma isFacetDefiningInequality_def {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (P : Set E) (L : StrongDual ℝ E) (γ : ℝ) :
    IsFacetDefiningInequality P L γ =
      (IsValidInequality P L γ ∧ Convex.IsFacet P {z ∈ P | L z = γ}) := rfl

/-- Characterization of `IsFacetDefiningInequality`. -/
@[simp, grind =]
lemma isFacetDefiningInequality_iff {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {L : StrongDual ℝ E} {γ : ℝ} :
    IsFacetDefiningInequality P L γ ↔
      IsValidInequality P L γ ∧ Convex.IsFacet P {z ∈ P | L z = γ} := Iff.rfl

/-- For any valid inequality $L(z) \le \gamma$ on $P$, the active subset
$\{z \in P \mid L(z) = \gamma\}$ is an exposed face of $P$. -/
theorem isFace_activeHyperplane {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {P : Set E} {L : StrongDual ℝ E} {γ : ℝ} (hval : IsValidInequality P L γ) :
    Convex.IsFace P {z ∈ P | L z = γ} := by
  rintro ⟨z₀, hz₀P, hz₀eq⟩; refine ⟨L, ?_⟩; ext x
  exact and_congr_right fun hxP ↦
    ⟨fun hxeq y hyP ↦ hxeq ▸ hval y hyP,
     fun hmax ↦ le_antisymm (hval x hxP) (hz₀eq ▸ hmax z₀ hz₀P)⟩

/-- Affine-independence facet criterion: if $P \subseteq E$ has affine dimension $d \ge 1$,
$L(z) \le \gamma$ is valid on $P$, strictly inactive at some $z_0 \in P$, and satisfied with
equality at $d$ affinely independent points of $P$, then $L(z) \le \gamma$ is facet-defining for
$P$. -/
theorem isFacetDefiningInequality_of_affineIndependent
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]
    {P : Set E} {L : StrongDual ℝ E} {γ : ℝ} {d : ℕ}
    (hdim : Convex.affineDim P = d) (hd : 1 ≤ d)
    (hval : IsValidInequality P L γ) (hstrict : ∃ z₀ ∈ P, L z₀ < γ)
    {v : Fin d → E} (hv_ind : AffineIndependent ℝ v)
    (hv_mem : ∀ k, v k ∈ P ∧ L (v k) = γ) :
    IsFacetDefiningInequality P L γ := by
  let k₀ : Fin d := ⟨0, hd⟩
  obtain ⟨z₀, hz₀P, hz₀lt⟩ := hstrict
  refine ⟨hval, isFace_activeHyperplane hval, ⟨v k₀, hv_mem k₀⟩,
    fun hFP ↦ hz₀lt.ne (hFP ▸ hz₀P).2, ?_⟩
  have hlow : d ≤ Convex.affineDim {z ∈ P | L z = γ} + 1 := by
    have : Nonempty (Fin d) := ⟨k₀⟩
    have hcard : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) + 1 = d := by
      simpa using hv_ind.finrank_vectorSpan_add_one
    have hmono : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤
        Convex.affineDim {z ∈ P | L z = γ} :=
      Submodule.finrank_mono (vectorSpan_mono ℝ (Set.range_subset_iff.mpr hv_mem))
    omega
  let W : Submodule ℝ E := vectorSpan ℝ P
  let φ : W →ₗ[ℝ] ℝ := L.toLinearMap.domRestrict W
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    have hev := LinearMap.congr_fun h0 ⟨v k₀ - z₀, vsub_mem_vectorSpan ℝ (hv_mem k₀).1 hz₀P⟩
    simp only [φ, LinearMap.domRestrict_apply, ContinuousLinearMap.coe_coe, map_sub,
      (hv_mem k₀).2, LinearMap.zero_apply] at hev; linarith
  have hspan_le : vectorSpan ℝ {z ∈ P | L z = γ} ≤ (LinearMap.ker φ).map W.subtype := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, haF, b, hbF, rfl⟩
    exact ⟨⟨a - b, vsub_mem_vectorSpan ℝ haF.1 hbF.1⟩, by simp [φ, haF.2, hbF.2], rfl⟩
  have hupp : Convex.affineDim {z ∈ P | L z = γ} + 1 ≤ d := by
    have hle : Convex.affineDim {z ∈ P | L z = γ} ≤
        Module.finrank ℝ ((LinearMap.ker φ).map W.subtype) := Submodule.finrank_mono hspan_le
    rw [Submodule.finrank_map_subtype_eq] at hle
    have hker : Module.finrank ℝ (LinearMap.ker φ) + 1 = Convex.affineDim P :=
      Module.Dual.finrank_ker_add_one_of_ne_zero hφ_ne
    omega
  omega

private lemma vectorSpan_image_linearMap {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    (f : E₁ →ₗ[ℝ] E₂) (S : Set E₁) : vectorSpan ℝ (f '' S) = (vectorSpan ℝ S).map f := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, vsub_mem_vectorSpan ℝ ha hb, map_sub f a b⟩
  · rw [Submodule.map_le_iff_le_comap, vectorSpan_def, Submodule.span_le]
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change f (a - b) ∈ vectorSpan ℝ (f '' S)
    rw [map_sub]; exact vsub_mem_vectorSpan ℝ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩

/-- Projection onto the first factor of a product preserves convex polytopality. -/
private lemma isPolytope_of_fst_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {P : Set E} {Q : Set (E × F)} (hQ : Convex.IsPolytope Q) (hPQ : P = Prod.fst '' Q) :
    Convex.IsPolytope P := by
  rw [hPQ]; exact hQ.image_linearMap (LinearMap.fst ℝ E F)

/-- Projection onto the first factor of a full-dimensional subset $Q \subseteq E \times F$ is
full-dimensional in $E$. -/
theorem affineDim_of_fst_image_eq_finrank {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set (E × F)}
    (hdimQ : Convex.affineDim Q = Module.finrank ℝ (E × F)) (hPQ : P = Prod.fst '' Q) :
    Convex.affineDim P = Module.finrank ℝ E := by
  have htopQ : vectorSpan ℝ Q = ⊤ := Submodule.eq_top_of_finrank_eq hdimQ
  have hsurj : Function.Surjective (LinearMap.fst ℝ E F) := fun x ↦ ⟨(x, 0), rfl⟩
  have htopP : vectorSpan ℝ P = ⊤ := by
    rw [hPQ, show (Prod.fst : E × F → E) = LinearMap.fst ℝ E F from rfl,
      vectorSpan_image_linearMap, htopQ, Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  rw [Convex.affineDim_def, htopP, finrank_top]

/-- Equivalence of valid inequalities on $P = \mathrm{proj}_E(Q)$ and lifted valid inequalities on
$Q \subseteq E \times F$. -/
theorem isValidInequality_fst_image_iff {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {P : Set E} {Q : Set (E × F)} (hPQ : P = Prod.fst '' Q) {L : StrongDual ℝ E} {γ : ℝ} :
    IsValidInequality P L γ ↔
      IsValidInequality Q (L.comp (ContinuousLinearMap.fst ℝ E F)) γ := by
  subst hPQ; simp [IsValidInequality]

/-- A valid inequality of $Q \subseteq E \times F$ independent of the second factor is valid for
$P = \mathrm{proj}_E(Q)$. -/
theorem isValidInequality_of_fst_image {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {P : Set E} {Q : Set (E × F)} (hPQ : P = Prod.fst '' Q) {L : StrongDual ℝ E} {γ : ℝ}
    (hval : IsValidInequality Q (L.comp (ContinuousLinearMap.fst ℝ E F)) γ) :
    IsValidInequality P L γ := (isValidInequality_fst_image_iff hPQ).mpr hval

/-- If $Q \subseteq E \times F$ is a full-dimensional polytope, $P = \mathrm{proj}_E(Q)$, and
$L(x) \le \gamma$ defines a facet of $Q$, then $L(x) \le \gamma$ also defines a facet of $P$. -/
theorem isFacetDefiningInequality_of_fst_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set E} {Q : Set (E × F)}
    (hQ : Convex.IsPolytope Q) (hdimQ : Convex.affineDim Q = Module.finrank ℝ (E × F))
    (hPQ : P = Prod.fst '' Q) {L : StrongDual ℝ E} {γ : ℝ}
    (hfacet : IsFacetDefiningInequality Q (L.comp (ContinuousLinearMap.fst ℝ E F)) γ) :
    IsFacetDefiningInequality P L γ := by
  obtain ⟨hvalQ, hfaceQ, ⟨z₁, hz₁Q, hz₁eq⟩, hFQ_ne_Q, hFQ_dim⟩ := hfacet
  have hvalP : IsValidInequality P L γ := isValidInequality_of_fst_image hPQ hvalQ
  have hP : Convex.IsPolytope P := isPolytope_of_fst_image hQ hPQ
  have hdimP : Convex.affineDim P = Module.finrank ℝ E :=
    affineDim_of_fst_image_eq_finrank hdimQ hPQ
  obtain ⟨z₀, hz₀Q, hz₀lt⟩ : ∃ z₀ ∈ Q, L z₀.1 < γ := by
    by_contra hall; push Not at hall
    exact hFQ_ne_Q (Subset.antisymm (fun _ hz ↦ hz.1) fun z hzQ ↦
      ⟨hzQ, le_antisymm (hvalQ z hzQ) (hall z hzQ)⟩)
  have hL_ne : L.toLinearMap ≠ 0 := fun h0 ↦ by
    have h1 : L.toLinearMap z₁.1 = γ := hz₁eq
    have h2 : L.toLinearMap z₀.1 < γ := hz₀lt
    rw [h0, LinearMap.zero_apply] at h1 h2; linarith
  have hFP_eq : {z ∈ P | L z = γ} =
      Prod.fst '' {z ∈ Q | (L.comp (ContinuousLinearMap.fst ℝ E F)) z = γ} := by
    ext x; refine ⟨fun ⟨hxP, hLx⟩ ↦ ?_, fun ⟨z, ⟨hzQ, hLz⟩, hzx⟩ ↦ ?_⟩
    · rw [hPQ] at hxP; obtain ⟨z, hzQ, rfl⟩ := hxP; exact ⟨z, ⟨hzQ, hLx⟩, rfl⟩
    · subst hzx; exact ⟨by rw [hPQ]; exact ⟨z, hzQ, rfl⟩, hLz⟩
  have hFQ_poly : Convex.IsPolytope {z ∈ Q | (L.comp (ContinuousLinearMap.fst ℝ E F)) z = γ} :=
    hQ.of_isFace hfaceQ
  have hFP_conv : Convex ℝ {z ∈ P | L z = γ} := by
    rw [hFP_eq]; exact (hFQ_poly.image_linearMap (LinearMap.fst ℝ E F)).convex
  have hfaceP : Convex.IsFace P {z ∈ P | L z = γ} :=
    (hP.isFace_iff_isExtreme hFP_conv).mpr ((isFace_activeHyperplane hvalP).isExtreme)
  refine ⟨hvalP, hfaceP,
    ⟨z₁.1, by rw [hPQ]; exact ⟨z₁, hz₁Q, rfl⟩, hz₁eq⟩,
    fun hFPP ↦ hz₀lt.ne (hFPP ▸ (show z₀.1 ∈ P by rw [hPQ]; exact ⟨z₀, hz₀Q, rfl⟩)).2, ?_⟩
  let W : Submodule ℝ (E × F) :=
    vectorSpan ℝ {z ∈ Q | (L.comp (ContinuousLinearMap.fst ℝ E F)) z = γ}
  let π : W →ₗ[ℝ] E := (LinearMap.fst ℝ E F).domRestrict W
  have hrange : LinearMap.range π = vectorSpan ℝ {z ∈ P | L z = γ} := by
    rw [hFP_eq, show (Prod.fst : E × F → E) = LinearMap.fst ℝ E F from rfl,
      vectorSpan_image_linearMap]
    ext x; simp [π, W]
  have hrn : Convex.affineDim {z ∈ P | L z = γ} + Module.finrank ℝ (LinearMap.ker π) =
      Convex.affineDim {z ∈ Q | (L.comp (ContinuousLinearMap.fst ℝ E F)) z = γ} := by
    rw [Convex.affineDim_def, Convex.affineDim_def, ← hrange]
    exact LinearMap.finrank_range_add_finrank_ker π
  let ψ : LinearMap.ker π →ₗ[ℝ] F :=
    ((LinearMap.snd ℝ E F).domRestrict W).domRestrict (LinearMap.ker π)
  have hψ_inj : Function.Injective ψ := fun u v huv ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact (u.2 : (u.1.1 : E × F).1 = 0).trans (v.2 : (v.1.1 : E × F).1 = 0).symm
    · exact huv
  have hker_le : Module.finrank ℝ (LinearMap.ker π) ≤ Module.finrank ℝ F :=
    LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hspan_ker : vectorSpan ℝ {z ∈ P | L z = γ} ≤ LinearMap.ker L.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨a, ha, b, hb, rfl⟩; simp [ha.2, hb.2]
  have hFP_le : Convex.affineDim {z ∈ P | L z = γ} + 1 ≤ Module.finrank ℝ E := by
    have h1 : Convex.affineDim {z ∈ P | L z = γ} ≤ Module.finrank ℝ (LinearMap.ker L.toLinearMap) :=
      Submodule.finrank_mono hspan_ker
    have h2 := Module.Dual.finrank_ker_add_one_of_ne_zero hL_ne
    omega
  rw [hdimQ, Module.finrank_prod] at hFQ_dim; rw [hdimP]; omega

/-- Continuous linear functional $x \mapsto \alpha^\top x$ on $\mathbb{R}^m$. -/
noncomputable def dotProductCLM {m : ℕ} (α : Fin m → ℝ) : StrongDual ℝ (Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := dotProduct α
      map_add' := by exact dotProduct_add α
      map_smul' := by intro r x; simp [dotProduct_smul] }

/-- Definitional unfolding of `dotProductCLM`. -/
lemma dotProductCLM_def {m : ℕ} (α : Fin m → ℝ) :
    dotProductCLM α =
      LinearMap.toContinuousLinearMap
        { toFun := dotProduct α
          map_add' := by exact dotProduct_add α
          map_smul' := by intro r x; simp [dotProduct_smul] } := rfl

/-- Evaluation of `dotProductCLM` as `dotProduct α x`. -/
@[simp, grind =]
lemma dotProductCLM_apply {m : ℕ} (α : Fin m → ℝ) (x : Fin m → ℝ) :
    dotProductCLM α x = dotProduct α x := rfl

/-- Equivalence between `IsValidInequality P (dotProductCLM α) (-β)` and the literal affine form
$\alpha^\top x + \beta \le 0$ for all $x \in P$. -/
theorem isValidInequality_dotProductCLM_neg_iff {m : ℕ} {P : Set (Fin m → ℝ)}
    (α : Fin m → ℝ) (β : ℝ) :
    IsValidInequality P (dotProductCLM α) (-β) ↔ ∀ x ∈ P, dotProduct α x + β ≤ 0 := by
  simp only [isValidInequality_iff, dotProductCLM_apply]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Coordinate form of valid-inequality projection: if $\alpha^\top x + \beta \le 0$ is valid on
$Q \subseteq \mathbb{R}^m \times \mathbb{R}^n$, then it is valid on $P = \mathrm{proj}_x(Q)$. -/
theorem isValidInequality_dotProduct_of_proj {m n : ℕ}
    {P : Set (Fin m → ℝ)} {Q : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hPQ : P = Prod.fst '' Q) (α : Fin m → ℝ) (β : ℝ)
    (hval : ∀ z ∈ Q, dotProduct α z.1 + β ≤ 0) : ∀ x ∈ P, dotProduct α x + β ≤ 0 := by
  rw [← isValidInequality_dotProductCLM_neg_iff]
  exact isValidInequality_of_fst_image hPQ fun z hz ↦ by
    change dotProduct α z.1 ≤ -β; linarith [hval z hz]

/-- Coordinate form of facet-defining inequality projection: if $Q \subseteq \mathbb{R}^m \times
\mathbb{R}^n$ is a polytope of full dimension $m + n$, $P = \mathrm{proj}_x(Q)$, and
$\alpha^\top x + \beta \le 0$ defines a facet of $Q$, then it defines a facet of $P$. -/
theorem isFacetDefiningInequality_dotProduct_of_proj {m n : ℕ}
    {P : Set (Fin m → ℝ)} {Q : Set ((Fin m → ℝ) × (Fin n → ℝ))}
    (hQ : Convex.IsPolytope Q) (hdimQ : Convex.affineDim Q = m + n)
    (hPQ : P = Prod.fst '' Q) (α : Fin m → ℝ) (β : ℝ)
    (hfacet : IsFacetDefiningInequality Q
      ((dotProductCLM α).comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin n → ℝ))) (-β)) :
    IsFacetDefiningInequality P (dotProductCLM α) (-β) := by
  refine isFacetDefiningInequality_of_fst_image hQ ?_ hPQ hfacet
  simpa [Module.finrank_prod, Module.finrank_fin_fun] using hdimQ

private noncomputable def xyqEquivProd (m n : ℕ) :
    XYQSpace m n ≃L[ℝ] XYSpace m n × (Fin m → Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
      invFun := fun q ↦ (q.1.1, q.1.2, q.2)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma isFace_image_cle {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    (e : E₁ ≃L[ℝ] E₂) {P F : Set E₁} (hF : Convex.IsFace P F) :
    Convex.IsFace (e '' P) (e '' F) := by
  rintro ⟨_, ⟨x₀, hx₀F, rfl⟩⟩
  obtain ⟨l, hl⟩ := hF ⟨x₀, hx₀F⟩
  refine ⟨l.comp (e.symm : E₂ →L[ℝ] E₁), ?_⟩; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply]
  refine ⟨fun ⟨x, hxF, hxy⟩ ↦ ?_, fun ⟨⟨x, hxP, hxy⟩, hmax⟩ ↦ ⟨x, ?_, hxy⟩⟩
  · subst hxy; rw [hl] at hxF
    refine ⟨⟨x, hxF.1, rfl⟩, ?_⟩; rintro _ ⟨z, hzP, rfl⟩; simpa using hxF.2 z hzP
  · subst hxy; rw [hl]; exact ⟨hxP, fun z hzP ↦ by simpa using hmax (e z) ⟨z, hzP, rfl⟩⟩

private lemma affineDim_image_cle {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module ℝ E₁] [TopologicalSpace E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [TopologicalSpace E₂]
    (e : E₁ ≃L[ℝ] E₂) (S : Set E₁) : Convex.affineDim (e '' S) = Convex.affineDim S := by
  rw [Convex.affineDim_def, Convex.affineDim_def,
    show (e : E₁ → E₂) = e.toLinearMap from rfl, vectorSpan_image_linearMap]
  exact LinearEquiv.finrank_map_eq e.toLinearEquiv (vectorSpan ℝ S)

/-- Full-dimensionality of $Q \subseteq \mathrm{XYQSpace}(m, n)$ implies full-dimensionality of its
projection $P = \mathrm{proj}_{[x, y]}(Q) \subseteq \mathrm{XYSpace}(m, n)$. -/
theorem affineDim_of_projXY_image_eq_finrank {m n : ℕ}
    {P : Set (XYSpace m n)} {Q : Set (XYQSpace m n)}
    (hdimQ : Convex.affineDim Q = (2 * m + 1) * n) (hPQ : P = projXY m n '' Q) :
    Convex.affineDim P = (m + 1) * n := by
  let e := xyqEquivProd m n
  have hPQ' : P = Prod.fst '' (e '' Q) := by rw [hPQ, ← Set.image_comp]; rfl
  have hdimQ' : Convex.affineDim (e '' Q) =
      Module.finrank ℝ (XYSpace m n × (Fin m → Fin n → ℝ)) := by
    rw [affineDim_image_cle, hdimQ, Module.finrank_prod, finrank_xySpace, finrank_matrix]; ring
  rw [affineDim_of_fst_image_eq_finrank hdimQ' hPQ', finrank_xySpace]

/-- Equivalence of valid inequalities on $P = \mathrm{proj}_{[x, y]}(Q)$ and lifted valid
inequalities on $Q \subseteq \mathrm{XYQSpace}(m, n)$. -/
theorem isValidInequality_projXY_iff {m n : ℕ}
    {P : Set (XYSpace m n)} {Q : Set (XYQSpace m n)} (hPQ : P = projXY m n '' Q)
    {L : StrongDual ℝ (XYSpace m n)} {γ : ℝ} :
    IsValidInequality P L γ ↔ IsValidInequality Q (L.comp (projXY m n)) γ := by
  subst hPQ
  refine ⟨fun h p hp ↦ h (projXY m n p) ⟨p, hp, rfl⟩, fun h ↦ ?_⟩
  rintro _ ⟨p, hp, rfl⟩; exact h p hp

/-- A valid inequality on $Q \subseteq \mathrm{XYQSpace}(m, n)$ factored through `projXY m n` is
valid on $P = \mathrm{proj}_{[x, y]}(Q)$. -/
theorem isValidInequality_of_projXY {m n : ℕ}
    {P : Set (XYSpace m n)} {Q : Set (XYQSpace m n)} (hPQ : P = projXY m n '' Q)
    {L : StrongDual ℝ (XYSpace m n)} {γ : ℝ}
    (hval : IsValidInequality Q (L.comp (projXY m n)) γ) : IsValidInequality P L γ :=
  (isValidInequality_projXY_iff hPQ).mpr hval

/-- If $Q \subseteq \mathrm{XYQSpace}(m, n)$ is a polytope of full dimension $(2m + 1) n$,
$P = \mathrm{proj}_{[x, y]}(Q)$, and $L(x, y) \le \gamma$ defines a facet of $Q$, then
$L(x, y) \le \gamma$ also defines a facet of $P$. -/
theorem isFacetDefiningInequality_of_projXY {m n : ℕ}
    {P : Set (XYSpace m n)} {Q : Set (XYQSpace m n)}
    (hQ : Convex.IsPolytope Q) (hdimQ : Convex.affineDim Q = (2 * m + 1) * n)
    (hPQ : P = projXY m n '' Q) {L : StrongDual ℝ (XYSpace m n)} {γ : ℝ}
    (hfacet : IsFacetDefiningInequality Q (L.comp (projXY m n)) γ) :
    IsFacetDefiningInequality P L γ := by
  let e := xyqEquivProd m n
  let Q' : Set (XYSpace m n × (Fin m → Fin n → ℝ)) := e '' Q
  have hQ' : Convex.IsPolytope Q' := hQ.image_linearMap e.toLinearMap
  have hdimQ' : Convex.affineDim Q' =
      Module.finrank ℝ (XYSpace m n × (Fin m → Fin n → ℝ)) := by
    rw [affineDim_image_cle, hdimQ, Module.finrank_prod, finrank_xySpace, finrank_matrix]; ring
  have hPQ' : P = Prod.fst '' Q' := by rw [hPQ, ← Set.image_comp]; rfl
  obtain ⟨hvalQ, hfaceQ, hneQ, hne_selfQ, hdimFQ⟩ := hfacet
  refine isFacetDefiningInequality_of_fst_image hQ' hdimQ' hPQ' ⟨?_, ?_⟩
  · rintro _ ⟨p, hpQ, rfl⟩; exact hvalQ p hpQ
  · have hFQ'_eq : {z ∈ Q' | (L.comp (ContinuousLinearMap.fst ℝ _ _)) z = γ} =
        e '' {p ∈ Q | (L.comp (projXY m n)) p = γ} := by
      ext z; exact ⟨fun ⟨⟨p, hpQ, hpz⟩, hLz⟩ ↦ ⟨p, ⟨hpQ, by subst hpz; exact hLz⟩, hpz⟩,
        fun ⟨p, ⟨hpQ, hLp⟩, hpz⟩ ↦ ⟨⟨p, hpQ, hpz⟩, by subst hpz; exact hLp⟩⟩
    rw [hFQ'_eq]
    refine ⟨isFace_image_cle e hfaceQ, hneQ.image e,
      fun heq ↦ hne_selfQ (e.injective.image_injective heq), ?_⟩
    rw [affineDim_image_cle, affineDim_image_cle]; exact hdimFQ

end Papers.arxiv_2112_05252
