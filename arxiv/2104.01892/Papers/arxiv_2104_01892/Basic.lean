module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryan Chen, Robert Connelly, Anthony Nixon,
   Louis Theran, "Universal rigidity on the line, point order", arXiv:2104.01892,
   https://arxiv.org/abs/2104.01892. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.StressMatrix
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.UniversalRigidity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Projections
public import Mathlib.Combinatorics.SimpleGraph.Prod

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Real-Line Configurations, Stretched Cycles, and the Triangular Prism

Foundational definitions and introductory results from Section 1 (``) of
Bryan Chen, Robert Connelly, Anthony Nixon, and Louis Theran, *Universal rigidity on the line,
point order* (`arXiv:2104.01892v1`), formalized under standard Lean axioms.

## Main declarations

* Real-line configurations and ordering: `Papers.arxiv_2104_01892.lineConfig`,
  `Papers.arxiv_2104_01892.norm_lineConfig_sub`,
  `Papers.arxiv_2104_01892.isGenericConfig_lineConfig_iff`,
  `Papers.arxiv_2104_01892.affineSpan_range_lineConfig_eq_top`,
  `Papers.arxiv_2104_01892.projCoord_comp_lineConfig`,
  `Papers.arxiv_2104_01892.comp_projCoord_one`,
  `Papers.arxiv_2104_01892.SameLineOrder`,
  `Papers.arxiv_2104_01892.SameLineOrder.of_strictMono`.
* Stretched cycles ($n \ge 3$): `Papers.arxiv_2104_01892.stretchedCycleStress`,
  `Papers.arxiv_2104_01892.isEquilibriumStress_stretchedCycleStress`,
  `Papers.arxiv_2104_01892.posSemidef_and_rank_stretchedCycleStress`,
  `Papers.arxiv_2104_01892.not_onConicAtInfinity_cycleGraph_lineConfig`,
  `Papers.arxiv_2104_01892.isSuperStable_stretchedCycle`,
  `Papers.arxiv_2104_01892.isUniversallyRigid_stretchedCycle`,
  `Papers.arxiv_2104_01892.exists_isGenericConfig_stretchedCycle`.
* Flat triangle stress and subgraph stress embedding:
  `Papers.arxiv_2104_01892.flatTriangleStress`,
  `Papers.arxiv_2104_01892.embedStress`,
  `Papers.arxiv_2104_01892.isEquilibriumStress_embedStress`,
  `Papers.arxiv_2104_01892.dotProduct_stressMatrix_embedStress_mulVec`,
  `Papers.arxiv_2104_01892.posSemidef_stressMatrix_embedStress`.
* Alternating $4$-cycle non-rigidity in $\mathbb{R}^2$:
  `Papers.arxiv_2104_01892.altCycle4Config`,
  `Papers.arxiv_2104_01892.not_isUniversallyRigid_altCycle4Config`,
  `Papers.arxiv_2104_01892.not_isLocallyRigid_cycleGraph_four_planar_of_altOrder`,
  `Papers.arxiv_2104_01892.exists_isGenericConfig_altCycle4`.
* Triangular prism $T = K_3 \square K_2$ and infinite chain family $G_k$:
  `Papers.arxiv_2104_01892.triangularPrismGraph`,
  `Papers.arxiv_2104_01892.prismOrderEquiv`,
  `Papers.arxiv_2104_01892.triangularPrism`,
  `Papers.arxiv_2104_01892.triangularPrismIso`,
  `Papers.arxiv_2104_01892.card_edgeFinset_triangularPrism`,
  `Papers.arxiv_2104_01892.HasAlternatingPrismOrder`,
  `Papers.arxiv_2104_01892.prismChainGraph`,
  `Papers.arxiv_2104_01892.prismChainGraph_zero_iso`,
  `Papers.arxiv_2104_01892.prismChainGraph_adj_castAdd`,
  `Papers.arxiv_2104_01892.prismChainGraph_adj_step`,
  `Papers.arxiv_2104_01892.HasChainOrder`.

## Source correspondence

Corresponds to Section 1 (``) of `icms.tex`:
* Real-line framework setup and point ordering: `lineConfig`, `SameLineOrder`.
* Stretched $n$-cycles ($n \ge 3$) and alternating $4$-cycles: `stretchedCycleStress`,
  `isUniversallyRigid_stretchedCycle`, `not_isUniversallyRigid_altCycle4Config`,
  `not_isLocallyRigid_cycleGraph_four_planar_of_altOrder`.
* Triangular prism $T = K_3 \square K_2$ and $k$-step triangle-chain extension $G_k$:
  `triangularPrism`, `HasAlternatingPrismOrder`, `prismChainGraph`, `HasChainOrder`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix Topology

namespace Papers.arxiv_2104_01892

open EuclideanGeometry

/-! ### Real-Line Configurations and Vertex Ordering -/

section RealLineConfig

/-- Configuration in $\mathbb{R}^1$ determined by a real-valued vertex coordinate function
$x \colon \iota \to \mathbb{R}$. -/
def lineConfig {ι : Type*} (x : ι → ℝ) : ι → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ WithLp.toLp 2 ![x i]

/-- Definitional unfolding of `lineConfig`. -/
theorem lineConfig_def {ι : Type*} (x : ι → ℝ) :
    lineConfig x = fun i ↦ WithLp.toLp 2 ![x i] := rfl

/-- Coordinatewise evaluation of `lineConfig`. -/
@[simp, grind =] theorem lineConfig_apply {ι : Type*} (x : ι → ℝ) (i : ι) (k : Fin 1) :
    lineConfig x i k = x i := by
  fin_cases k
  rfl

/-- Evaluation of `lineConfig` at the unique coordinate `0 : Fin 1`. -/
theorem lineConfig_apply_zero {ι : Type*} (x : ι → ℝ) (i : ι) :
    lineConfig x i 0 = x i := rfl

/-- Euclidean distance between two points of `lineConfig x` equals $|x(i) - x(j)|$. -/
theorem norm_lineConfig_sub {ι : Type*} (x : ι → ℝ) (i j : ι) :
    ‖lineConfig x i - lineConfig x j‖ = |x i - x j| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [lineConfig_apply, sq_abs]

/-- Metric distance `dist` between two points of `lineConfig x`. -/
theorem dist_lineConfig {ι : Type*} (x : ι → ℝ) (i j : ι) :
    dist (lineConfig x i) (lineConfig x j) = |x i - x j| := by
  rw [dist_eq_norm, norm_lineConfig_sub]

/-- A real-line configuration `lineConfig x` is $\mathbb{Q}$-generic iff the scalar family `x` is
algebraically independent over $\mathbb{Q}$. -/
theorem isGenericConfig_lineConfig_iff {ι : Type*} (x : ι → ℝ) :
    IsGenericConfig (lineConfig x) ↔ AlgebraicIndependent ℚ x := by
  rw [isGenericConfig_iff]
  have heq : (fun p : ι × Fin 1 ↦ lineConfig x p.1 p.2) =
      x ∘ (Equiv.prodUnique ι (Fin 1)) := by
    ext p
    simp [lineConfig_apply, Equiv.prodUnique]
  rw [heq]
  exact algebraicIndependent_equiv' (Equiv.prodUnique ι (Fin 1)) rfl

/-- Whenever `x` takes at least two distinct values, `lineConfig x` affinely spans
$\mathbb{R}^1$. -/
theorem affineSpan_range_lineConfig_eq_top {ι : Type*} {x : ι → ℝ}
    (hx : ∃ i j : ι, x i ≠ x j) :
    affineSpan ℝ (Set.range (lineConfig x)) = ⊤ := by
  obtain ⟨i, j, hij⟩ := hx
  have hsub_ne : x j - x i ≠ 0 := sub_ne_zero.mpr hij.symm
  have hspan : Submodule.span ℝ (Set.range fun k : ι ↦ lineConfig x k - lineConfig x i) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = (v 0 / (x j - x i)) • (lineConfig x j - lineConfig x i) := by
      ext r
      obtain rfl : r = 0 := Subsingleton.elim r 0
      simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      change v 0 = v 0 / (x j - x i) * (x j - x i)
      field_simp [hsub_ne]
    rw [hv]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨lineConfig x i, mem_affineSpan ℝ ⟨i, rfl⟩, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ (lineConfig x) i]
  exact hspan

/-- Coordinate projection `projCoord` to $\mathbb{R}^1$ equals `lineConfig` of the zeroth
coordinate. -/
theorem projCoord_comp_lineConfig {ι : Type*} {D : ℕ} (hD : 1 ≤ D)
    (q : ι → EuclideanSpace ℝ (Fin D)) :
    projCoord hD ∘ q = lineConfig (fun i ↦ q i ⟨0, hD⟩) := by
  ext i k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  simp [projCoord_apply, lineConfig_apply]
  rfl

/-- Coordinate projection `projCoord` to $\mathbb{R}^1$ equals `lineConfig (fun i ↦ q i 0)` when
`NeZero D`. -/
theorem comp_projCoord_one {ι : Type*} {D : ℕ} [NeZero D] (hD : 1 ≤ D)
    (q : ι → EuclideanSpace ℝ (Fin D)) :
    projCoord hD ∘ q = lineConfig (fun i ↦ q i 0) := by
  rw [projCoord_comp_lineConfig hD q]
  rfl

/-- Two real-line configurations $p, q \colon \iota \to \mathbb{R}^1$ have the same point order if
they induce the same strict order relation on $\iota$. -/
def SameLineOrder {ι : Type*} (p q : ι → EuclideanSpace ℝ (Fin 1)) : Prop :=
  ∀ i j : ι, p i 0 < p j 0 ↔ q i 0 < q j 0

/-- Definitional unfolding of `SameLineOrder`. -/
theorem sameLineOrder_def {ι : Type*} (p q : ι → EuclideanSpace ℝ (Fin 1)) :
    SameLineOrder p q = ∀ i j : ι, p i 0 < p j 0 ↔ q i 0 < q j 0 := rfl

/-- Equivalence unfolding of `SameLineOrder`. -/
@[grind =] theorem sameLineOrder_iff {ι : Type*} {p q : ι → EuclideanSpace ℝ (Fin 1)} :
    SameLineOrder p q ↔ ∀ i j : ι, p i 0 < p j 0 ↔ q i 0 < q j 0 := Iff.rfl

/-- Reflexivity of `SameLineOrder`. -/
@[refl] theorem SameLineOrder.refl {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 1)) :
    SameLineOrder p p := fun _ _ ↦ Iff.rfl

/-- Symmetry of `SameLineOrder`. -/
@[symm] theorem SameLineOrder.symm {ι : Type*} {p q : ι → EuclideanSpace ℝ (Fin 1)}
    (h : SameLineOrder p q) : SameLineOrder q p := fun i j ↦ (h i j).symm

/-- Transitivity of `SameLineOrder`. -/
@[trans] theorem SameLineOrder.trans {ι : Type*} {p q r : ι → EuclideanSpace ℝ (Fin 1)}
    (hpq : SameLineOrder p q) (hqr : SameLineOrder q r) : SameLineOrder p r :=
  fun i j ↦ (hpq i j).trans (hqr i j)

/-- `SameLineOrder` is an equivalence relation. -/
theorem equivalence_sameLineOrder (ι : Type*) :
    Equivalence (SameLineOrder (ι := ι)) :=
  ⟨SameLineOrder.refl, SameLineOrder.symm, SameLineOrder.trans⟩

/-- Any two configurations on a linearly ordered index type that are strictly monotone in coordinate
`0` have the same line order. -/
theorem SameLineOrder.of_strictMono {ι : Type*} [LinearOrder ι]
    {p q : ι → EuclideanSpace ℝ (Fin 1)}
    (hp : StrictMono (fun i ↦ p i 0)) (hq : StrictMono (fun i ↦ q i 0)) :
    SameLineOrder p q :=
  fun _ _ ↦ hp.lt_iff_lt.trans hq.lt_iff_lt.symm

/-- Specialization of `SameLineOrder` to `lineConfig`. -/
theorem sameLineOrder_lineConfig_iff {ι : Type*} (x y : ι → ℝ) :
    SameLineOrder (lineConfig x) (lineConfig y) ↔ ∀ i j : ι, x i < x j ↔ y i < y j :=
  Iff.rfl

end RealLineConfig

/-! ### Stretched Cycles on the Line -/

section StretchedCycles

/-- Equilibrium stress on the $n$-cycle `SimpleGraph.cycleGraph n` ($n \ge 3$) with positive weight
$1 / (x_{k+1} - x_k)$ along each short step $\{k, k+1\}$ and negative weight
$-1 / (x_{n-1} - x_0)$ on the closing bar $\{0, n-1\}$. -/
noncomputable def stretchedCycleStress {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i.val + 1 = j.val then 1 / (x j - x i)
  else if j.val + 1 = i.val then 1 / (x i - x j)
  else if i.val = 0 ∧ j.val = n - 1 then -1 / (x j - x i)
  else if j.val = 0 ∧ i.val = n - 1 then -1 / (x i - x j)
  else 0

/-- Definitional unfolding of `stretchedCycleStress`. -/
theorem stretchedCycleStress_def {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    stretchedCycleStress x i j =
      if i.val + 1 = j.val then 1 / (x j - x i)
      else if j.val + 1 = i.val then 1 / (x i - x j)
      else if i.val = 0 ∧ j.val = n - 1 then -1 / (x j - x i)
      else if j.val = 0 ∧ i.val = n - 1 then -1 / (x i - x j)
      else 0 := rfl

/-- `stretchedCycleStress` is symmetric in its vertex arguments. -/
theorem stretchedCycleStress_symm {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    stretchedCycleStress x i j = stretchedCycleStress x j i := by
  rw [stretchedCycleStress_def, stretchedCycleStress_def]
  split_ifs <;> first | rfl | omega | (have h : i = j := Fin.ext (by omega); rw [h])

/-- Diagonal entries of `stretchedCycleStress` vanish. -/
@[simp] theorem stretchedCycleStress_diag {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    stretchedCycleStress x i i = 0 := by
  by_cases hn1 : n = 1
  · have hi0 : i.val = 0 := by omega
    simp [stretchedCycleStress_def, hn1, hi0]
  · have hne : ¬ (i.val = 0 ∧ i.val = n - 1) := by omega
    simp [stretchedCycleStress_def, hne]

private lemma stretchedCycleStress_succ {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (hij : i.val + 1 = j.val) :
    stretchedCycleStress x i j = 1 / (x j - x i) := by
  simp only [stretchedCycleStress_def, hij, ↓reduceIte]

private lemma stretchedCycleStress_pred {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (hji : j.val + 1 = i.val) :
    stretchedCycleStress x i j = 1 / (x i - x j) := by
  have h1 : i.val + 1 ≠ j.val := by omega
  simp only [stretchedCycleStress_def, h1, hji, ↓reduceIte]

private lemma stretchedCycleStress_zero_last {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ)
    {i j : Fin n} (hi : i.val = 0) (hj : j.val = n - 1) :
    stretchedCycleStress x i j = -1 / (x j - x i) := by
  have h1 : 0 + 1 ≠ n - 1 := by omega
  have h2 : n - 1 + 1 ≠ 0 := by omega
  simp only [stretchedCycleStress_def, hi, hj, h1, h2, and_self, ↓reduceIte]

private lemma stretchedCycleStress_last_zero {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ)
    {i j : Fin n} (hi : i.val = n - 1) (hj : j.val = 0) :
    stretchedCycleStress x i j = -1 / (x i - x j) := by
  have h1 : n - 1 + 1 ≠ 0 := by omega
  have h2 : 0 + 1 ≠ n - 1 := by omega
  have h3 : ¬ (n - 1 = 0 ∧ 0 = n - 1) := by omega
  simp only [stretchedCycleStress_def, hi, hj, h1, h2, h3, and_self, ↓reduceIte]

private lemma stretchedCycleStress_eq_zero_of {n : ℕ} (x : Fin n → ℝ) {i j : Fin n}
    (h1 : i.val + 1 ≠ j.val) (h2 : j.val + 1 ≠ i.val)
    (h3 : ¬ (i.val = 0 ∧ j.val = n - 1)) (h4 : ¬ (j.val = 0 ∧ i.val = n - 1)) :
    stretchedCycleStress x i j = 0 := by
  simp only [stretchedCycleStress_def, h1, h2, h3, h4, ↓reduceIte]

private lemma cycleGraph_adj_step {n : ℕ} {i j : Fin n} (hij : i.val + 1 = j.val) :
    (SimpleGraph.cycleGraph n).Adj i j := by
  rw [SimpleGraph.cycleGraph_adj']
  right
  rw [Fin.sub_val_of_le (Fin.le_def.mpr (by omega))]
  omega

private lemma cycleGraph_adj_zero_last {n : ℕ} (hn : 3 ≤ n) {i j : Fin n}
    (hi : i.val = 0) (hj : j.val = n - 1) :
    (SimpleGraph.cycleGraph n).Adj i j := by
  rw [SimpleGraph.cycleGraph_adj']
  left
  rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr (by omega))]
  omega

/-- For $n \ge 3$, `stretchedCycleStress x` is a symmetric stress supported on
`SimpleGraph.cycleGraph n`. -/
theorem isFrameworkStress_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    IsFrameworkStress (SimpleGraph.cycleGraph n) (stretchedCycleStress x) := by
  refine ⟨stretchedCycleStress_symm x, fun i j hnot ↦ ?_⟩
  rw [stretchedCycleStress_def]
  split_ifs with h1 h2 h3 h4
  · exact (hnot (cycleGraph_adj_step h1)).elim
  · exact (hnot (cycleGraph_adj_step h2).symm).elim
  · exact (hnot (cycleGraph_adj_zero_last hn h3.1 h3.2)).elim
  · exact (hnot (cycleGraph_adj_zero_last hn h4.1 h4.2).symm).elim
  · rfl

private lemma stretchedCycleStress_pair_balance {n : ℕ} {x : Fin n → ℝ}
    {i j₁ j₂ : Fin n} (hj12 : j₁ ≠ j₂)
    (hother : ∀ j : Fin n, j ≠ j₁ → j ≠ j₂ → stretchedCycleStress x i j = 0)
    (heq : stretchedCycleStress x i j₁ * (x i - x j₁) +
      stretchedCycleStress x i j₂ * (x i - x j₂) = 0) :
    ∑ j : Fin n, stretchedCycleStress x i j * (x i - x j) = 0 := by
  rw [← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset (Fin n))) (fun j _ hj ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    rw [hother j hj.1 hj.2, zero_mul])]
  rw [Finset.sum_pair hj12]
  exact heq

private lemma stretchedCycleStress_sum_eq_zero {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) (i : Fin n) :
    ∑ j : Fin n, stretchedCycleStress x i j * (x i - x j) = 0 := by
  by_cases hi0 : i.val = 0
  · let j₁ : Fin n := ⟨1, by omega⟩
    let j₂ : Fin n := ⟨n - 1, by omega⟩
    refine stretchedCycleStress_pair_balance (j₁ := j₁) (j₂ := j₂)
      (by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega)
      (fun j hj1 hj2 ↦ ?_) ?_
    · exact stretchedCycleStress_eq_zero_of x
        (fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega))) (by omega)
        (fun h ↦ hj2 (Fin.ext (by dsimp [j₂]; exact h.2))) (by omega)
    · have h1 := stretchedCycleStress_succ x (i := i) (j := j₁) (by simp [hi0, j₁])
      have h2 := stretchedCycleStress_zero_last hn x (i := i) (j := j₂) hi0 rfl
      have hd1 : x j₁ - x i ≠ 0 := sub_ne_zero.mpr (hx (by simp [Fin.lt_def, hi0, j₁])).ne'
      have hd2 : x j₂ - x i ≠ 0 := sub_ne_zero.mpr (hx (by simp [Fin.lt_def, hi0, j₂]; omega)).ne'
      rw [h1, h2]; field_simp [hd1, hd2]; ring
  · by_cases hin : i.val = n - 1
    · let j₁ : Fin n := ⟨n - 2, by omega⟩
      let j₂ : Fin n := ⟨0, by omega⟩
      refine stretchedCycleStress_pair_balance (j₁ := j₁) (j₂ := j₂)
        (by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega)
        (fun j hj1 hj2 ↦ ?_) ?_
      · exact stretchedCycleStress_eq_zero_of x
          (by omega) (fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega)))
          (by omega) (fun h ↦ hj2 (Fin.ext (by dsimp [j₂]; exact h.1)))
      · have h1 := stretchedCycleStress_pred x (i := i) (j := j₁) (by simp [hin, j₁]; omega)
        have h2 := stretchedCycleStress_last_zero hn x (i := i) (j := j₂) hin rfl
        have hd1 : x i - x j₁ ≠ 0 :=
          sub_ne_zero.mpr (hx (by simp [Fin.lt_def, hin, j₁]; omega)).ne'
        have hd2 : x i - x j₂ ≠ 0 :=
          sub_ne_zero.mpr (hx (by simp [Fin.lt_def, hin, j₂]; omega)).ne'
        rw [h1, h2]; field_simp [hd1, hd2]; ring
    · let j₁ : Fin n := ⟨i.val - 1, by omega⟩
      let j₂ : Fin n := ⟨i.val + 1, by omega⟩
      refine stretchedCycleStress_pair_balance (j₁ := j₁) (j₂ := j₂)
        (by intro h; have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega)
        (fun j hj1 hj2 ↦ ?_) ?_
      · exact stretchedCycleStress_eq_zero_of x
          (fun h ↦ hj2 (Fin.ext (by dsimp [j₂]; omega)))
          (fun h ↦ hj1 (Fin.ext (by dsimp [j₁]; omega))) (by omega) (by omega)
      · have h1 := stretchedCycleStress_pred x (i := i) (j := j₁) (by simp [j₁]; omega)
        have h2 := stretchedCycleStress_succ x (i := i) (j := j₂) (by simp [j₂])
        have hd1 : x i - x j₁ ≠ 0 :=
          sub_ne_zero.mpr (hx (by simp [Fin.lt_def, j₁]; omega)).ne'
        have hd2 : x j₂ - x i ≠ 0 := sub_ne_zero.mpr (hx (by simp [Fin.lt_def, j₂])).ne'
        rw [h1, h2]; field_simp [hd1, hd2]; ring

/-- For $n \ge 3$ and strictly increasing coordinates $x \colon \mathrm{Fin}\,n \to \mathbb{R}$,
`stretchedCycleStress x` is an equilibrium stress of `(SimpleGraph.cycleGraph n, lineConfig x)`. -/
theorem isEquilibriumStress_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    IsEquilibriumStress (SimpleGraph.cycleGraph n) (lineConfig x) (stretchedCycleStress x) := by
  refine ⟨isFrameworkStress_stretchedCycleStress hn x, fun i ↦ ?_⟩
  ext k
  obtain rfl : k = 0 := Subsingleton.elim k 0
  simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, lineConfig_apply] using
    stretchedCycleStress_sum_eq_zero hn hx i

private lemma stretchedCycleStress_mul_sq_split {n : ℕ} (hn : 3 ≤ n) (x v : Fin n → ℝ)
    (i j : Fin n) :
    stretchedCycleStress x i j * (v i - v j) ^ 2 =
      (if i.val + 1 = j.val then (v j - v i) ^ 2 / (x j - x i) else 0) +
      (if j.val + 1 = i.val then (v i - v j) ^ 2 / (x i - x j) else 0) +
      (if i.val = 0 ∧ j.val = n - 1 then -((v j - v i) ^ 2 / (x j - x i)) else 0) +
      (if j.val = 0 ∧ i.val = n - 1 then -((v i - v j) ^ 2 / (x i - x j)) else 0) := by
  rw [stretchedCycleStress_def]
  split_ifs <;> first | omega | ring

private lemma sum_step_indicator {n : ℕ} (hn : 3 ≤ n) (g : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i.val + 1 = j.val then g i j else 0) =
      ∑ k : Fin (n - 1), g ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ := by
  have hinner : ∀ i : Fin n,
      (∑ j : Fin n, if i.val + 1 = j.val then g i j else 0) =
        if h : i.val < n - 1 then g i ⟨i.val + 1, by omega⟩ else 0 := fun i ↦ by
    by_cases h : i.val < n - 1
    · rw [Finset.sum_eq_single ⟨i.val + 1, by omega⟩]
      · simp [h]
      · intro j _ hj; simp [show i.val + 1 ≠ j.val from fun heq ↦ hj (Fin.ext heq.symm)]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro j _; simp [show i.val + 1 ≠ j.val by omega]
  simp_rw [hinner]
  let e : Fin (n - 1) ⊕ Fin 1 ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (by omega : (n - 1) + 1 = n))
  rw [← e.sum_comp, Fintype.sum_sum_type]
  have hleft : ∑ k : Fin (n - 1),
      (if h : (e (Sum.inl k)).val < n - 1 then
        g (e (Sum.inl k)) ⟨(e (Sum.inl k)).val + 1, by omega⟩ else 0) =
      ∑ k : Fin (n - 1), g ⟨k.val, by omega⟩ ⟨k.val + 1, by omega⟩ :=
    Finset.sum_congr rfl fun k _ ↦ by
      have hek : e (Sum.inl k) = ⟨k.val, by omega⟩ := Fin.ext rfl
      simp [hek, k.isLt]
  have hright : ∑ r : Fin 1,
      (if h : (e (Sum.inr r)).val < n - 1 then
        g (e (Sum.inr r)) ⟨(e (Sum.inr r)).val + 1, by omega⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      obtain rfl : r = 0 := Subsingleton.elim r 0
      have her : (e (Sum.inr 0)).val = n - 1 := rfl
      simp [her]
  rw [hleft, hright, add_zero]

private lemma sum_pair_indicator {n : ℕ} (hn : 3 ≤ n) (g : Fin n → Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, (if i.val = 0 ∧ j.val = n - 1 then g i j else 0) =
      g ⟨0, by omega⟩ ⟨n - 1, by omega⟩ := by
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · simp
    · intro j _ hj; simp [show j.val ≠ n - 1 from fun h ↦ hj (Fin.ext h)]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Exact quadratic form of `stressMatrix (stretchedCycleStress x)` for $n \ge 3$. -/
theorem dotProduct_stressMatrix_stretchedCycleStress_mulVec {n : ℕ} (hn : 3 ≤ n)
    (x v : Fin n → ℝ) :
    v ⬝ᵥ (stressMatrix (stretchedCycleStress x) *ᵥ v) =
      (∑ k : Fin (n - 1),
        (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 /
          (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)) -
      (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) ^ 2 /
        (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩) := by
  rw [(isFrameworkStress_stretchedCycleStress hn x).dotProduct_stressMatrix_mulVec v]
  simp_rw [stretchedCycleStress_mul_sq_split hn x v, Finset.sum_add_distrib]
  have hs1 := sum_step_indicator hn fun i j ↦ (v j - v i) ^ 2 / (x j - x i)
  have hs2 : (∑ i : Fin n, ∑ j : Fin n,
      if j.val + 1 = i.val then (v i - v j) ^ 2 / (x i - x j) else 0) =
      ∑ k : Fin (n - 1), (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 /
        (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) := by
    rw [Finset.sum_comm]; exact sum_step_indicator hn fun j i ↦ (v i - v j) ^ 2 / (x i - x j)
  have hs3 := sum_pair_indicator hn fun i j ↦ -((v j - v i) ^ 2 / (x j - x i))
  have hs4 : (∑ i : Fin n, ∑ j : Fin n,
      if j.val = 0 ∧ i.val = n - 1 then -((v i - v j) ^ 2 / (x i - x j)) else 0) =
      -((v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) ^ 2 /
        (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩)) := by
    rw [Finset.sum_comm]; exact sum_pair_indicator hn fun j i ↦ -((v i - v j) ^ 2 / (x i - x j))
  rw [hs1, hs2, hs3, hs4]
  ring

private lemma sum_fin_step_telescope {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∑ k : Fin (n - 1), (f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩) =
      f ⟨n - 1, by omega⟩ - f ⟨0, by omega⟩ := by
  let g : ℕ → ℝ := fun m ↦ if hm : m < n then f ⟨m, hm⟩ else 0
  have h1 : ∑ k : Fin (n - 1), (f ⟨k.val + 1, by omega⟩ - f ⟨k.val, by omega⟩) =
      ∑ k : Fin (n - 1), (g (k.val + 1) - g k.val) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp [g, show k.val + 1 < n by omega, show k.val < n by omega]
  rw [h1, Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1) - g m), Finset.sum_range_sub g (n - 1)]
  simp [g, show n - 1 < n by omega, show 0 < n by omega]

private noncomputable def cycleSlope {n : ℕ} (hn : 3 ≤ n) (x v : Fin n → ℝ) : ℝ :=
  (v ⟨n - 1, by omega⟩ - v ⟨0, by omega⟩) / (x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩)

private lemma dotProduct_stressMatrix_stretchedCycleStress_eq_sum_sq {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → ℝ} (hx : StrictMono x) (v : Fin n → ℝ) :
    v ⬝ᵥ (stressMatrix (stretchedCycleStress x) *ᵥ v) =
      ∑ k : Fin (n - 1),
        ((v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) -
          cycleSlope hn x v * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)) ^ 2 /
          (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) := by
  rw [dotProduct_stressMatrix_stretchedCycleStress_mulVec hn x v]
  let c := cycleSlope hn x v
  have hx0n : x ⟨n - 1, by omega⟩ - x ⟨0, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hx (by simp [Fin.lt_def]; omega)).ne'
  have hterm : ∀ k : Fin (n - 1),
      ((v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) -
        c * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)) ^ 2 /
        (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) =
      (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) ^ 2 /
        (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) -
      (2 * c * (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) -
        c ^ 2 * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)) := fun k ↦ by
    have hdk : x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hx (by simp [Fin.lt_def])).ne'
    field_simp [hdk]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_fin_step_telescope hn v, sum_fin_step_telescope hn x]
  dsimp [c, cycleSlope]
  field_simp [hx0n]; ring

/-- For $n \ge 3$ and strictly increasing $x \colon \mathrm{Fin}\,n \to \mathbb{R}$, the stress
matrix of `stretchedCycleStress x` is positive semidefinite. -/
theorem posSemidef_stressMatrix_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    (stressMatrix (stretchedCycleStress x)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_stressMatrix_of_symm (stretchedCycleStress_symm x), fun v ↦ ?_⟩
  change 0 ≤ v ⬝ᵥ (stressMatrix (stretchedCycleStress x) *ᵥ v)
  rw [dotProduct_stressMatrix_stretchedCycleStress_eq_sum_sq hn hx v]
  exact Finset.sum_nonneg fun k _ ↦
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hx (by simp [Fin.lt_def])).le)

/-- Exact kernel characterization for `stressMatrix (stretchedCycleStress x)` ($n \ge 3$,
`StrictMono x`): $\ker(\Omega) = \mathrm{im}(A_{\mathrm{lineConfig}\,x})$. -/
theorem ker_stressMatrix_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    LinearMap.ker (Matrix.mulVecLin (stressMatrix (stretchedCycleStress x))) =
      LinearMap.range (stressAffineEvalMap (lineConfig x)) := by
  have hω := isEquilibriumStress_stretchedCycleStress hn hx
  refine le_antisymm (fun v hv ↦ ?_) (range_stressAffineEvalMap_le_ker_stressMatrix hω)
  have hdot : v ⬝ᵥ (stressMatrix (stretchedCycleStress x) *ᵥ v) = 0 := by
    rw [show stressMatrix (stretchedCycleStress x) *ᵥ v = 0 from hv, dotProduct_zero]
  rw [dotProduct_stressMatrix_stretchedCycleStress_eq_sum_sq hn hx v] at hdot
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n - 1))),
      0 ≤ ((v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) -
        cycleSlope hn x v * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩)) ^ 2 /
        (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) := fun k _ ↦
    div_nonneg (sq_nonneg _) (sub_nonneg.mpr (hx (by simp [Fin.lt_def])).le)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdot
  have hstep : ∀ k : Fin (n - 1),
      v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩ =
        cycleSlope hn x v * (x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩) := fun k ↦ by
    have hk0 := hall k (Finset.mem_univ k)
    have hdk_pos : 0 < x ⟨k.val + 1, by omega⟩ - x ⟨k.val, by omega⟩ :=
      sub_pos.mpr (hx (by simp [Fin.lt_def]))
    rcases div_eq_zero_iff.mp hk0 with hsq | hd
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · exact (hdk_pos.ne' hd).elim
  have hlin : ∀ m : ℕ, ∀ hm : m < n,
      v ⟨m, hm⟩ - v ⟨0, by omega⟩ = cycleSlope hn x v * (x ⟨m, hm⟩ - x ⟨0, by omega⟩) := by
    intro m
    induction m with
    | zero => intro hm; simp
    | succ m ih =>
      intro hm
      have hstep_m := hstep ⟨m, by omega⟩
      have ihm := ih (by omega)
      linarith
  let ℓ : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ cycleSlope hn x v * u 0
      map_add' := fun u₁ u₂ ↦ by simp only [PiLp.add_apply]; ring
      map_smul' := fun r u ↦ by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨(ℓ, v ⟨0, by omega⟩ - cycleSlope hn x v * x ⟨0, by omega⟩), funext fun i ↦ ?_⟩
  have hi := hlin i.val i.isLt
  simp only [stressAffineEvalMap_apply, ℓ, LinearMap.coe_mk, AddHom.coe_mk,
    lineConfig_apply_zero]
  have hfin : (⟨i.val, i.isLt⟩ : Fin n) = i := Fin.ext rfl
  rw [hfin] at hi
  linarith

/-- Rank formula for `stressMatrix (stretchedCycleStress x)` ($n \ge 3$, `StrictMono x`):
$\mathrm{rank}(\Omega) + 2 = n$. -/
theorem rank_stressMatrix_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    (stressMatrix (stretchedCycleStress x)).rank + 2 = n := by
  have hspan : affineSpan ℝ (Set.range (lineConfig x)) = ⊤ :=
    affineSpan_range_lineConfig_eq_top
      ⟨⟨0, by omega⟩, ⟨1, by omega⟩, (hx (by simp [Fin.lt_def])).ne⟩
  have hrn : (stressMatrix (stretchedCycleStress x)).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix (stretchedCycleStress x)))) =
      Fintype.card (Fin n) := by
    simpa [Matrix.rank, Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker
        (Matrix.mulVecLin (stressMatrix (stretchedCycleStress x)))
  rw [ker_stressMatrix_stretchedCycleStress hn hx,
    finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hspan, Fintype.card_fin] at hrn
  exact hrn

/-- Combined positive-semidefiniteness and maximal rank $\mathrm{rank}(\Omega) + 2 = n$ for
`stretchedCycleStress x` ($n \ge 3$, `StrictMono x`). -/
theorem posSemidef_and_rank_stretchedCycleStress {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    (stressMatrix (stretchedCycleStress x)).PosSemidef ∧
      (stressMatrix (stretchedCycleStress x)).rank + 2 = n :=
  ⟨posSemidef_stressMatrix_stretchedCycleStress hn hx,
    rank_stressMatrix_stretchedCycleStress hn hx⟩

/-- Edge directions of a stretched cycle ($n \ge 3$, `StrictMono x`) do not lie on a conic at
infinity in $\mathbb{R}^1$. -/
theorem not_onConicAtInfinity_cycleGraph_lineConfig {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ}
    (hx : StrictMono x) :
    ¬ OnConicAtInfinity (SimpleGraph.cycleGraph n) (lineConfig x) := by
  rintro ⟨Q, hQne, _, hadj⟩
  have h01 : (SimpleGraph.cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
    cycleGraph_adj_step rfl
  have hdot := hadj h01
  have hval : (lineConfig x ⟨0, by omega⟩ - lineConfig x ⟨1, by omega⟩).ofLp ⬝ᵥ
      (Q *ᵥ (lineConfig x ⟨0, by omega⟩ - lineConfig x ⟨1, by omega⟩).ofLp) =
      (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 * Q 0 0 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, PiLp.sub_apply, lineConfig_apply_zero]
    ring
  rw [hval, mul_eq_zero] at hdot
  have hne0 : x ⟨0, by omega⟩ - x ⟨1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (hx (by simp [Fin.lt_def])).ne
  have hQ00 : Q 0 0 = 0 := hdot.resolve_left (pow_ne_zero 2 hne0)
  apply hQne
  ext r s
  obtain rfl : r = 0 := Subsingleton.elim r 0
  obtain rfl : s = 0 := Subsingleton.elim s 0
  exact hQ00

/-- Every stretched cycle ($n \ge 3$, `StrictMono x`) on the line is super-stable. -/
theorem isSuperStable_stretchedCycle {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    IsSuperStable (SimpleGraph.cycleGraph n) (lineConfig x) :=
  ⟨stretchedCycleStress x, isEquilibriumStress_stretchedCycleStress hn hx,
    posSemidef_stressMatrix_stretchedCycleStress hn hx,
    by rw [Fintype.card_fin]; linarith [rank_stressMatrix_stretchedCycleStress hn hx],
    not_onConicAtInfinity_cycleGraph_lineConfig hn hx⟩

/-- Every stretched cycle ($n \ge 3$, `StrictMono x`) on the line is universally rigid. -/
theorem isUniversallyRigid_stretchedCycle {n : ℕ} (hn : 3 ≤ n) {x : Fin n → ℝ} (hx : StrictMono x) :
    IsUniversallyRigid (SimpleGraph.cycleGraph n) (lineConfig x) :=
  (isSuperStable_stretchedCycle hn hx).isUniversallyRigid

/-- For every $n \ge 3$, there exists a $\mathbb{Q}$-generic stretched $n$-cycle in $\mathbb{R}^1$
that is super-stable and universally rigid. -/
theorem exists_isGenericConfig_stretchedCycle {n : ℕ} (hn : 3 ≤ n) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧ StrictMono (fun i ↦ p i 0) ∧
      IsSuperStable (SimpleGraph.cycleGraph n) p ∧
      IsUniversallyRigid (SimpleGraph.cycleGraph n) p := by
  let p₀ : Fin n → EuclideanSpace ℝ (Fin 1) := lineConfig (fun i : Fin n ↦ (i : ℝ))
  obtain ⟨p, hp_ball, hp_gen⟩ := exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 2)
  have hdist : ∀ i : Fin n, |p i 0 - (i : ℝ)| < 1 / 2 := fun i ↦ by
    have hi : dist (p i) (p₀ i) < 1 / 2 := (dist_pi_lt_iff (by norm_num)).mp hp_ball i
    rw [dist_eq_norm] at hi
    have hnorm : |p i 0 - (i : ℝ)| = ‖p i - p₀ i‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, lineConfig_apply, sq_abs]
    linarith
  have hmono : StrictMono (fun i : Fin n ↦ p i 0) := fun i j hij ↦ by
    have hij_nat : (i.val : ℝ) + 1 ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hi := (abs_lt.mp (hdist i)).2
    have hj := (abs_lt.mp (hdist j)).1
    linarith
  have hp_eq : p = lineConfig (fun i ↦ p i 0) := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  refine ⟨p, hp_gen, hmono, ?_, ?_⟩
  · rw [hp_eq]; exact isSuperStable_stretchedCycle hn hmono
  · rw [hp_eq]; exact isUniversallyRigid_stretchedCycle hn hmono

end StretchedCycles

/-! ### Flat Triangle PSD Stress and Subgraph Stress Embedding -/

section FlatTriangleAndEmbedStress

/-- Rank-1 positive-semidefinite equilibrium stress on $K_3$ for a collinear ordered triple
$a < b < c$ in $\mathbb{R}^1$. -/
noncomputable def flatTriangleStress (a b c : ℝ) : Fin 3 → Fin 3 → ℝ :=
  stretchedCycleStress ![a, b, c]

/-- Definitional unfolding of `flatTriangleStress`. -/
theorem flatTriangleStress_def (a b c : ℝ) :
    flatTriangleStress a b c = stretchedCycleStress ![a, b, c] := rfl

private lemma strictMono_vecThree {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    StrictMono ![a, b, c] := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert hij; decide) | exact hab | exact hbc | exact hab.trans hbc

/-- `flatTriangleStress a b c` is a symmetric stress on $K_3 = \top$. -/
theorem isFrameworkStress_flatTriangleStress (a b c : ℝ) :
    IsFrameworkStress (⊤ : SimpleGraph (Fin 3)) (flatTriangleStress a b c) := by
  rw [← SimpleGraph.cycleGraph_three_eq_top]
  exact isFrameworkStress_stretchedCycleStress (le_refl 3) ![a, b, c]

/-- For $a < b < c$, `flatTriangleStress a b c` is an equilibrium stress of
`(⊤, lineConfig ![a, b, c])`. -/
theorem isEquilibriumStress_flatTriangleStress {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) (lineConfig ![a, b, c])
      (flatTriangleStress a b c) := by
  rw [← SimpleGraph.cycleGraph_three_eq_top]
  exact isEquilibriumStress_stretchedCycleStress (le_refl 3) (strictMono_vecThree hab hbc)

/-- For $a < b < c$, the stress matrix of `flatTriangleStress a b c` is positive semidefinite. -/
theorem posSemidef_flatTriangleStress {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (stressMatrix (flatTriangleStress a b c)).PosSemidef :=
  posSemidef_stressMatrix_stretchedCycleStress (le_refl 3) (strictMono_vecThree hab hbc)

/-- For $a < b < c$, the stress matrix of `flatTriangleStress a b c` has rank $1$. -/
theorem rank_flatTriangleStress {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (stressMatrix (flatTriangleStress a b c)).rank = 1 := by
  have hr := rank_stressMatrix_stretchedCycleStress (le_refl 3) (strictMono_vecThree hab hbc)
  rw [flatTriangleStress_def]
  omega

/-- Pushforward (zero-extension) of a stress kernel $\omega \colon \iota \to \iota \to \mathbb{R}$
along an injective vertex map $f \colon \iota \hookrightarrow \kappa$. -/
noncomputable def embedStress {ι κ : Type*} (f : ι ↪ κ) (ω : ι → ι → ℝ) (u v : κ) : ℝ :=
  let _ := Classical.propDecidable
  if hu : ∃ i : ι, f i = u then
    if hv : ∃ j : ι, f j = v then ω hu.choose hv.choose else 0
  else 0

/-- Definitional unfolding of `embedStress`. -/
theorem embedStress_def {ι κ : Type*} (f : ι ↪ κ) (ω : ι → ι → ℝ) (u v : κ) :
    embedStress f ω u v =
      let _ := Classical.propDecidable
      if hu : ∃ i : ι, f i = u then
        if hv : ∃ j : ι, f j = v then ω hu.choose hv.choose else 0
      else 0 := rfl

/-- Evaluation of `embedStress f ω` on pairs in the image of `f`. -/
@[simp] theorem embedStress_apply_image {ι κ : Type*} (f : ι ↪ κ) (ω : ι → ι → ℝ) (i j : ι) :
    embedStress f ω (f i) (f j) = ω i j := by
  classical
  simp only [embedStress_def]
  split_ifs with hu hv
  · congr 1
    · exact f.injective (Classical.choose_spec hu)
    · exact f.injective (Classical.choose_spec hv)
  · exact (hv ⟨j, rfl⟩).elim
  · exact (hu ⟨i, rfl⟩).elim

/-- `embedStress f ω u v` vanishes when `u` is outside `Set.range f`. -/
theorem embedStress_apply_eq_zero_of_notMem_left {ι κ : Type*} (f : ι ↪ κ) (ω : ι → ι → ℝ)
    {u : κ} (hu : u ∉ Set.range f) (v : κ) :
    embedStress f ω u v = 0 := by
  classical
  simp only [embedStress_def]
  split_ifs <;> first | rfl | exact (hu ‹_›).elim

/-- `embedStress f ω u v` vanishes when `v` is outside `Set.range f`. -/
theorem embedStress_apply_eq_zero_of_notMem_right {ι κ : Type*} (f : ι ↪ κ) (ω : ι → ι → ℝ)
    (u : κ) {v : κ} (hv : v ∉ Set.range f) :
    embedStress f ω u v = 0 := by
  classical
  simp only [embedStress_def]
  split_ifs <;> first | rfl | exact (hv ‹_›).elim

/-- Symmetry of `embedStress f ω` when $\omega$ is symmetric. -/
theorem embedStress_symm {ι κ : Type*} {f : ι ↪ κ} {ω : ι → ι → ℝ}
    (hsym : ∀ i j : ι, ω i j = ω j i) (u v : κ) :
    embedStress f ω u v = embedStress f ω v u := by
  by_cases hu : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu
    by_cases hv : v ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hv
      rw [embedStress_apply_image, embedStress_apply_image, hsym i j]
    · rw [embedStress_apply_eq_zero_of_notMem_right f ω (f i) hv,
        embedStress_apply_eq_zero_of_notMem_left f ω hv (f i)]
  · by_cases hv : v ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hv
      rw [embedStress_apply_eq_zero_of_notMem_left f ω hu (f j),
        embedStress_apply_eq_zero_of_notMem_right f ω (f j) hu]
    · rw [embedStress_apply_eq_zero_of_notMem_left f ω hu v,
        embedStress_apply_eq_zero_of_notMem_left f ω hv u]

/-- Diagonal vanishing of `embedStress f ω` when $\omega$ vanishes on the diagonal. -/
theorem embedStress_diag {ι κ : Type*} {f : ι ↪ κ} {ω : ι → ι → ℝ}
    (hdiag : ∀ i : ι, ω i i = 0) (u : κ) :
    embedStress f ω u u = 0 := by
  by_cases hu : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu
    rw [embedStress_apply_image, hdiag i]
  · rw [embedStress_apply_eq_zero_of_notMem_left f ω hu u]

/-- `embedStress` preserves `IsFrameworkStress` along any injective graph homomorphism. -/
theorem isFrameworkStress_embedStress {ι κ : Type*} {H : SimpleGraph ι} {G : SimpleGraph κ}
    (f : ι ↪ κ) (hf : ∀ ⦃i j : ι⦄, H.Adj i j → G.Adj (f i) (f j)) {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress H ω) :
    IsFrameworkStress G (embedStress f ω) := by
  refine ⟨embedStress_symm hω.symm, fun u v hnot ↦ ?_⟩
  by_cases hu : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu
    by_cases hv : v ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hv
      rw [embedStress_apply_image]
      exact hω.eq_zero_of_not_adj fun hij ↦ hnot (hf hij)
    · exact embedStress_apply_eq_zero_of_notMem_right f ω (f i) hv
  · exact embedStress_apply_eq_zero_of_notMem_left f ω hu v

/-- Specialization of `isFrameworkStress_embedStress` to a `SimpleGraph.Embedding`. -/
theorem isFrameworkStress_embedStress_embedding {ι κ : Type*} {H : SimpleGraph ι}
    {G : SimpleGraph κ} (f : H ↪g G) {ω : ι → ι → ℝ} (hω : IsFrameworkStress H ω) :
    IsFrameworkStress G (embedStress f.toEmbedding ω) :=
  isFrameworkStress_embedStress f.toEmbedding (fun _ _ hij ↦ f.map_rel_iff.mpr hij) hω

private lemma sum_image_eq_univ_sum {ι κ M : Type*} [Fintype ι] [Fintype κ]
    [AddCommMonoid M] (f : ι ↪ κ) (g : κ → M) (hg : ∀ u : κ, u ∉ Set.range f → g u = 0) :
    ∑ u : κ, g u = ∑ i : ι, g (f i) := by
  classical
  have hsub : ∑ u : κ, g u = ∑ u ∈ Finset.univ.image f, g u := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro u _ hu
    exact hg u fun ⟨i, hi⟩ ↦ hu (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)
  rw [hsub, Finset.sum_image (fun a _ b _ hab ↦ f.injective hab)]

/-- `embedStress` preserves `IsEquilibriumStress` for any configuration $q \colon \kappa \to V$
whose restriction $q \circ f$ is in equilibrium under $\omega$. -/
theorem isEquilibriumStress_embedStress {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] {H : SimpleGraph ι} {G : SimpleGraph κ}
    (f : ι ↪ κ) (hf : ∀ ⦃i j : ι⦄, H.Adj i j → G.Adj (f i) (f j))
    {q : κ → V} {ω : ι → ι → ℝ} (hω : IsEquilibriumStress H (q ∘ f) ω) :
    IsEquilibriumStress G q (embedStress f ω) := by
  classical
  refine ⟨isFrameworkStress_embedStress f hf hω.1, fun u ↦ ?_⟩
  by_cases hu : u ∈ Set.range f
  · obtain ⟨i, rfl⟩ := hu
    rw [sum_image_eq_univ_sum f (fun v ↦ embedStress f ω (f i) v • (q (f i) - q v))
      (fun v hv ↦ by rw [embedStress_apply_eq_zero_of_notMem_right f ω (f i) hv, zero_smul])]
    simpa [embedStress_apply_image, Function.comp_apply] using hω.2 i
  · exact Finset.sum_eq_zero fun v _ ↦ by
      rw [embedStress_apply_eq_zero_of_notMem_left f ω hu v, zero_smul]

/-- Specialization of `isEquilibriumStress_embedStress` to a `SimpleGraph.Embedding`. -/
theorem isEquilibriumStress_embedStress_embedding {ι κ V : Type*} [Fintype ι] [Fintype κ]
    [AddCommGroup V] [Module ℝ V] {H : SimpleGraph ι} {G : SimpleGraph κ}
    (f : H ↪g G) {q : κ → V} {ω : ι → ι → ℝ}
    (hω : IsEquilibriumStress H (q ∘ f) ω) :
    IsEquilibriumStress G q (embedStress f.toEmbedding ω) :=
  isEquilibriumStress_embedStress f.toEmbedding (fun _ _ hij ↦ f.map_rel_iff.mpr hij) hω

/-- Quadratic form preservation for `embedStress`:
$v^\top \Omega(\mathrm{embedStress}\,f\,\omega)\,v =
(v \circ f)^\top \Omega(\omega)\,(v \circ f)$. -/
theorem dotProduct_stressMatrix_embedStress_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) {ω : ι → ι → ℝ}
    (hsym : ∀ i j : ι, ω i j = ω j i) (hdiag : ∀ i : ι, ω i i = 0) (v : κ → ℝ) :
    v ⬝ᵥ (stressMatrix (embedStress f ω) *ᵥ v) =
      (v ∘ f) ⬝ᵥ (stressMatrix ω *ᵥ (v ∘ f)) := by
  classical
  rw [dotProduct_stressMatrix_mulVec (embedStress_symm hsym) (embedStress_diag hdiag) v,
    dotProduct_stressMatrix_mulVec hsym hdiag (v ∘ f)]
  congr 1
  rw [sum_image_eq_univ_sum f (fun u ↦ ∑ w : κ, embedStress f ω u w * (v u - v w) ^ 2)
    (fun u hu ↦ Finset.sum_eq_zero fun w _ ↦ by
      rw [embedStress_apply_eq_zero_of_notMem_left f ω hu w, zero_mul])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_image_eq_univ_sum f (fun w ↦ embedStress f ω (f i) w * (v (f i) - v w) ^ 2)
    (fun w hw ↦ by rw [embedStress_apply_eq_zero_of_notMem_right f ω (f i) hw, zero_mul])]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [embedStress_apply_image, Function.comp_apply, Function.comp_apply]

/-- `embedStress` preserves positive semidefiniteness of the stress matrix. -/
theorem posSemidef_stressMatrix_embedStress {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) {ω : ι → ι → ℝ}
    (hsym : ∀ i j : ι, ω i j = ω j i) (hdiag : ∀ i : ι, ω i i = 0)
    (hpsd : (stressMatrix ω).PosSemidef) :
    (stressMatrix (embedStress f ω)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_stressMatrix_of_symm (embedStress_symm hsym), fun v ↦ ?_⟩
  change 0 ≤ v ⬝ᵥ (stressMatrix (embedStress f ω) *ᵥ v)
  rw [dotProduct_stressMatrix_embedStress_mulVec f hsym hdiag v]
  exact hpsd.dotProduct_mulVec_nonneg (v ∘ f)

/-- Kernel correspondence for `embedStress`: a vector `v : κ → ℝ` lies in the kernel of
`stressMatrix (embedStress f ω)` iff `v ∘ f` lies in the kernel of `stressMatrix ω`. -/
theorem stressMatrix_embedStress_mulVec_eq_zero_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (f : ι ↪ κ) {ω : ι → ι → ℝ}
    (hdiag : ∀ i : ι, ω i i = 0) (v : κ → ℝ) :
    stressMatrix (embedStress f ω) *ᵥ v = 0 ↔ stressMatrix ω *ᵥ (v ∘ f) = 0 := by
  classical
  have hrow_img : ∀ i : ι, (stressMatrix (embedStress f ω) *ᵥ v) (f i) =
      (stressMatrix ω *ᵥ (v ∘ f)) i := fun i ↦ by
    change ∑ w : κ, stressMatrix (embedStress f ω) (f i) w * v w =
      ∑ j : ι, stressMatrix ω i j * v (f j)
    rw [show ∑ w : κ, stressMatrix (embedStress f ω) (f i) w * v w =
        ∑ w : κ, embedStress f ω (f i) w * (v (f i) - v w) from by
      simpa [smul_eq_mul] using sum_stressMatrix_smul (embedStress_diag hdiag) v (f i)]
    rw [sum_image_eq_univ_sum f (fun w ↦ embedStress f ω (f i) w * (v (f i) - v w))
      (fun w hw ↦ by rw [embedStress_apply_eq_zero_of_notMem_right f ω (f i) hw, zero_mul])]
    simp only [embedStress_apply_image]
    simpa [smul_eq_mul, Function.comp_apply] using (sum_stressMatrix_smul hdiag (v ∘ f) i).symm
  have hrow_not : ∀ u : κ, u ∉ Set.range f →
      (stressMatrix (embedStress f ω) *ᵥ v) u = 0 := fun u hu ↦ by
    change ∑ w : κ, stressMatrix (embedStress f ω) u w * v w = 0
    rw [show ∑ w : κ, stressMatrix (embedStress f ω) u w * v w =
        ∑ w : κ, embedStress f ω u w * (v u - v w) from by
      simpa [smul_eq_mul] using sum_stressMatrix_smul (embedStress_diag hdiag) v u]
    exact Finset.sum_eq_zero fun w _ ↦ by
      rw [embedStress_apply_eq_zero_of_notMem_left f ω hu w, zero_mul]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun u ↦ ?_⟩
  · rw [← hrow_img i, h]; rfl
  · by_cases hu : u ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hu
      rw [hrow_img i, h]; rfl
    · exact hrow_not u hu

/-- Addition of stress kernels preserves positive semidefiniteness of the stress matrix. -/
theorem posSemidef_stressMatrix_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω₁ ω₂ : ι → ι → ℝ} (h₁ : (stressMatrix ω₁).PosSemidef)
    (h₂ : (stressMatrix ω₂).PosSemidef) :
    (stressMatrix (ω₁ + ω₂)).PosSemidef := by
  rw [stressMatrix_add]
  exact h₁.add h₂

end FlatTriangleAndEmbedStress

/-! ### Alternating 4-Cycle Non-Rigidity in R^2 -/

section AlternatingCycle4

/-- Line configuration on `Fin 4` from scalar coordinates $x \colon \mathrm{Fin}\,4 \to \mathbb{R}$
(intended for alternating order $x_0 < x_2 < x_1 < x_3$). -/
def altCycle4Config (x : Fin 4 → ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 1) :=
  lineConfig x

/-- Definitional unfolding of `altCycle4Config`. -/
theorem altCycle4Config_def (x : Fin 4 → ℝ) :
    altCycle4Config x = lineConfig x := rfl

/-- Coordinatewise evaluation of `altCycle4Config`. -/
@[simp, grind =] theorem altCycle4Config_apply (x : Fin 4 → ℝ) (i : Fin 4) (k : Fin 1) :
    altCycle4Config x i k = x i := lineConfig_apply x i k

private noncomputable def circlePt (x₀ x₁ x₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let a := x₁ - x₀
  let b := x₁ - x₂
  let s := (x₂ - x₀) + t
  let u := (s ^ 2 + a ^ 2 - b ^ 2) / (2 * s)
  !₂[x₀ + u, Real.sqrt (a ^ 2 - u ^ 2)]

private noncomputable def altCycle4Deform (x : Fin 4 → ℝ) (t : ℝ) :
    Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => !₂[x 0, 0]
  | 1 => circlePt (x 0) (x 1) (x 2) t
  | 2 => !₂[x 0 + ((x 2 - x 0) + t), 0]
  | 3 => circlePt (x 0) (x 3) (x 2) t

private lemma circlePt_radicand_nonneg {x₀ x₁ x₂ t : ℝ} (hs : 0 < (x₂ - x₀) + t)
    (h1 : (x₁ - x₀) - (x₁ - x₂) ≤ (x₂ - x₀) + t)
    (h2 : (x₂ - x₀) + t ≤ (x₁ - x₀) + (x₁ - x₂))
    (hsum : 0 ≤ (x₁ - x₀) + (x₁ - x₂) + ((x₂ - x₀) + t))
    (hpos : 0 ≤ ((x₂ - x₀) + t) + ((x₁ - x₀) - (x₁ - x₂))) :
    0 ≤ (x₁ - x₀) ^ 2 -
      ((((x₂ - x₀) + t) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * ((x₂ - x₀) + t))) ^ 2 := by
  let a := x₁ - x₀
  let b := x₁ - x₂
  let s := (x₂ - x₀) + t
  have hs_ne : s ≠ 0 := hs.ne'
  have hfac : a ^ 2 - ((s ^ 2 + a ^ 2 - b ^ 2) / (2 * s)) ^ 2 =
      ((s - (a - b)) * (s + (a - b)) * ((a + b) - s) * ((a + b) + s)) / (4 * s ^ 2) := by
    field_simp [hs_ne]; ring
  rw [hfac]
  have hs1 : 0 ≤ s - (a - b) := sub_nonneg.mpr h1
  have hs2 : 0 ≤ (a + b) - s := sub_nonneg.mpr h2
  positivity

private lemma circlePt_dist_left {x₀ x₁ x₂ t : ℝ} (hnn :
    0 ≤ (x₁ - x₀) ^ 2 -
      ((((x₂ - x₀) + t) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * ((x₂ - x₀) + t))) ^ 2) :
    ‖(!₂[x₀, 0] : EuclideanSpace ℝ (Fin 2)) - circlePt x₀ x₁ x₂ t‖ = |x₀ - x₁| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [circlePt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, zero_sub, even_two, Even.neg_pow]
  set u := (((x₂ - x₀) + t) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) / (2 * ((x₂ - x₀) + t))
  rw [show x₀ - (x₀ + u) = -u by ring, even_two.neg_pow, Real.sq_sqrt hnn]
  ring

private lemma circlePt_dist_right {x₀ x₁ x₂ t : ℝ} (hs : (x₂ - x₀) + t ≠ 0) (hnn :
    0 ≤ (x₁ - x₀) ^ 2 -
      ((((x₂ - x₀) + t) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * ((x₂ - x₀) + t))) ^ 2) :
    ‖circlePt x₀ x₁ x₂ t - !₂[x₀ + ((x₂ - x₀) + t), 0]‖ = |x₁ - x₂| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [circlePt, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, sub_zero]
  set s := (x₂ - x₀) + t
  set u := (s ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) / (2 * s)
  rw [show (x₀ + u) - (x₀ + s) = u - s by ring, Real.sq_sqrt hnn]
  dsimp only [u]
  field_simp [hs]
  ring

private lemma norm_sub_eq_symm {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {a b : E} {c d : F} (h : ‖a - b‖ = ‖c - d‖) : ‖b - a‖ = ‖d - c‖ := by
  rwa [norm_sub_rev b a, norm_sub_rev d c]

private lemma cycle4_adj_cases {i j : Fin 4} (h : (SimpleGraph.cycleGraph 4).Adj i j) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  revert i j h
  decide

private lemma altCycle4Deform_equivalent {x : Fin 4 → ℝ} (h02 : x 0 < x 2) (h21 : x 2 < x 1)
    (h13 : x 1 < x 3) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 2 * (x 1 - x 2)) :
    AreFrameworkEquivalent (SimpleGraph.cycleGraph 4) (altCycle4Config x)
      (altCycle4Deform x t) := by
  have hs : 0 < (x 2 - x 0) + t := by linarith
  have hr1 := circlePt_radicand_nonneg (x₀ := x 0) (x₁ := x 1) (x₂ := x 2) (t := t)
    hs (by linarith) (by linarith) (by linarith) (by linarith)
  have hr3 := circlePt_radicand_nonneg (x₀ := x 0) (x₁ := x 3) (x₂ := x 2) (t := t)
    hs (by linarith) (by linarith) (by linarith) (by linarith)
  have h01 : ‖altCycle4Deform x t 0 - altCycle4Deform x t 1‖ =
      ‖altCycle4Config x 0 - altCycle4Config x 1‖ := by
    rw [altCycle4Config_def, norm_lineConfig_sub]
    exact circlePt_dist_left hr1
  have h12 : ‖altCycle4Deform x t 1 - altCycle4Deform x t 2‖ =
      ‖altCycle4Config x 1 - altCycle4Config x 2‖ := by
    rw [altCycle4Config_def, norm_lineConfig_sub]
    exact circlePt_dist_right hs.ne' hr1
  have h32 : ‖altCycle4Deform x t 3 - altCycle4Deform x t 2‖ =
      ‖altCycle4Config x 3 - altCycle4Config x 2‖ := by
    rw [altCycle4Config_def, norm_lineConfig_sub]
    exact circlePt_dist_right hs.ne' hr3
  have h03 : ‖altCycle4Deform x t 0 - altCycle4Deform x t 3‖ =
      ‖altCycle4Config x 0 - altCycle4Config x 3‖ := by
    rw [altCycle4Config_def, norm_lineConfig_sub]
    exact circlePt_dist_left hr3
  intro i j hij
  rcases cycle4_adj_cases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01.symm
  · exact norm_sub_eq_symm h01.symm
  · exact h12.symm
  · exact norm_sub_eq_symm h12.symm
  · exact h32.symm
  · exact norm_sub_eq_symm h32.symm
  · exact h03.symm
  · exact norm_sub_eq_symm h03.symm

private lemma altCycle4Deform_not_congruent {x : Fin 4 → ℝ} (h02 : x 0 < x 2)
    {t : ℝ} (ht : 0 < t) :
    ¬ AreFrameworkCongruent (altCycle4Config x) (altCycle4Deform x t) := by
  intro hcong
  have h02_norm := congrArg (· ^ 2) (hcong 0 2)
  have hl : ‖altCycle4Config x 0 - altCycle4Config x 2‖ ^ 2 = (x 0 - x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
    simp [altCycle4Config_apply, sq_abs]
  have hr : ‖altCycle4Deform x t 0 - altCycle4Deform x t 2‖ ^ 2 = (x 2 - x 0 + t) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [altCycle4Deform, sq_abs]
    ring
  rw [hl, hr] at h02_norm
  nlinarith

/-- Any alternating $4$-cycle ($x_0 < x_2 < x_1 < x_3$) on the line admits an equivalent but
non-congruent realization in $\mathbb{R}^2$. -/
theorem exists_planar_flex_altCycle4Config {x : Fin 4 → ℝ} (h02 : x 0 < x 2) (h21 : x 2 < x 1)
    (h13 : x 1 < x 3) :
    ∃ q : Fin 4 → EuclideanSpace ℝ (Fin 2),
      AreFrameworkEquivalent (SimpleGraph.cycleGraph 4) (altCycle4Config x) q ∧
      ¬ AreFrameworkCongruent (altCycle4Config x) q :=
  ⟨altCycle4Deform x (x 1 - x 2),
    altCycle4Deform_equivalent h02 h21 h13 (sub_nonneg.mpr h21.le) (by linarith),
    altCycle4Deform_not_congruent h02 (sub_pos.mpr h21)⟩

/-- Any alternating $4$-cycle ($x_0 < x_2 < x_1 < x_3$) on the line fails universal rigidity. -/
theorem not_isUniversallyRigid_altCycle4Config {x : Fin 4 → ℝ} (h02 : x 0 < x 2) (h21 : x 2 < x 1)
    (h13 : x 1 < x 3) :
    ¬ IsUniversallyRigid (SimpleGraph.cycleGraph 4) (altCycle4Config x) := by
  intro hur
  obtain ⟨q, heq, hnot⟩ := exists_planar_flex_altCycle4Config h02 h21 h13
  exact hnot (hur 2 q heq)

private lemma circlePt_zero {x₀ x₁ x₂ : ℝ} (h02 : x₂ - x₀ ≠ 0) :
    circlePt x₀ x₁ x₂ 0 = !₂[x₁, 0] := by
  ext k
  rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
  · change x₀ + ((x₂ - x₀ + 0) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
      (2 * (x₂ - x₀ + 0)) = x₁
    rw [add_zero]
    field_simp [h02]
    ring
  · change Real.sqrt ((x₁ - x₀) ^ 2 -
      (((x₂ - x₀ + 0) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * (x₂ - x₀ + 0))) ^ 2) = 0
    rw [add_zero, show (x₁ - x₀) ^ 2 - (((x₂ - x₀) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * (x₂ - x₀))) ^ 2 = 0 by field_simp [h02]; ring, Real.sqrt_zero]

private lemma continuousAt_circlePt (x₀ x₁ x₂ : ℝ) (h02 : x₂ - x₀ ≠ 0) :
    ContinuousAt (fun t : ℝ ↦ circlePt x₀ x₁ x₂ t) 0 := by
  have hden : ContinuousAt (fun t : ℝ ↦ 2 * ((x₂ - x₀) + t)) 0 :=
    continuousAt_const.mul (continuousAt_const.add continuousAt_id)
  have hden_ne : 2 * ((x₂ - x₀) + (0 : ℝ)) ≠ 0 := by simpa using h02
  have hu : ContinuousAt
      (fun t : ℝ ↦ (((x₂ - x₀) + t) ^ 2 + (x₁ - x₀) ^ 2 - (x₁ - x₂) ^ 2) /
        (2 * ((x₂ - x₀) + t))) 0 :=
    ((((continuousAt_const.add continuousAt_id).pow 2).add continuousAt_const).sub
      continuousAt_const).div hden hden_ne
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp <| continuousAt_pi.mpr fun k ↦ ?_
  fin_cases k
  · exact continuousAt_const.add hu
  · exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub (hu.pow 2))

/-- Embedded into $\mathbb{R}^2$ along the first coordinate axis, any alternating $4$-cycle
($x_0 < x_2 < x_1 < x_3$) is continuously flexible (not locally rigid) in $\mathbb{R}^2$. -/
theorem not_isLocallyRigid_cycleGraph_four_planar_of_altOrder {x : Fin 4 → ℝ} (h02 : x 0 < x 2)
    (h21 : x 2 < x 1) (h13 : x 1 < x 3) :
    ¬ IsLocallyRigid (SimpleGraph.cycleGraph 4)
      (fun i : Fin 4 ↦ (!₂[x i, 0] : EuclideanSpace ℝ (Fin 2))) := by
  intro hloc
  let p₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦ !₂[x i, 0]
  have hp2_norm : ∀ u v : Fin 4, ‖p₂ u - p₂ v‖ = ‖altCycle4Config x u - altCycle4Config x v‖ :=
    fun u v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [p₂, altCycle4Config_apply, sq_abs]
  have hs0' : x 2 - x 0 ≠ 0 := sub_ne_zero.mpr h02.ne'
  have hdeform_zero : altCycle4Deform x 0 = p₂ := by
    funext i
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rfl
    · exact circlePt_zero hs0'
    · ext k
      rcases (by fin_cases k <;> simp : k = 0 ∨ k = 1) with rfl | rfl
      · change x 0 + (x 2 - x 0 + 0) = x 2; ring
      · rfl
    · exact circlePt_zero hs0'
  have hcont_at : ContinuousAt (fun t : ℝ ↦ altCycle4Deform x t) 0 := by
    refine continuousAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact continuousAt_const
    · exact continuousAt_circlePt (x 0) (x 1) (x 2) hs0'
    · refine (PiLp.continuous_toLp 2 _).continuousAt.comp <| continuousAt_pi.mpr fun k ↦ ?_
      fin_cases k
      · exact continuousAt_const.add (continuousAt_const.add continuousAt_id)
      · exact continuousAt_const
    · exact continuousAt_circlePt (x 0) (x 3) (x 2) hs0'
  have htend : Filter.Tendsto (fun t : ℝ ↦ altCycle4Deform x t) (𝓝 0) (𝓝 p₂) := by
    convert hcont_at.tendsto using 2
    exact hdeform_zero.symm
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (htend.eventually hloc)
  let t := min (ε / 2) (x 1 - x 2)
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) (sub_pos.mpr h21)
  have ht_dist : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have heq : AreFrameworkEquivalent (SimpleGraph.cycleGraph 4) p₂ (altCycle4Deform x t) :=
    fun u v hij ↦ (hp2_norm u v).trans
      (altCycle4Deform_equivalent h02 h21 h13 ht_pos.le
        (by linarith [min_le_right (ε / 2) (x 1 - x 2)]) hij)
  have hcong := hε ht_dist heq
  exact altCycle4Deform_not_congruent h02 ht_pos fun u v ↦ (hp2_norm u v).symm.trans (hcong u v)

/-- There exists a $\mathbb{Q}$-generic alternating $4$-cycle in $\mathbb{R}^1$ with the same line
order as `(0, 2, 1, 3)` that is not universally rigid. -/
theorem exists_isGenericConfig_altCycle4 :
    ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 1),
      IsGenericConfig p ∧
      SameLineOrder p (altCycle4Config ![0, 2, 1, 3]) ∧
      ¬ IsUniversallyRigid (SimpleGraph.cycleGraph 4) p := by
  let p₀ := altCycle4Config ![0, 2, 1, 3]
  obtain ⟨p, hp_ball, hp_gen⟩ := exists_isGenericConfig_mem_ball p₀ (by norm_num : (0 : ℝ) < 1 / 2)
  have hdist : ∀ i : Fin 4, |p i 0 - (![0, 2, 1, 3] : Fin 4 → ℝ) i| < 1 / 2 := fun i ↦ by
    have hi : dist (p i) (p₀ i) < 1 / 2 := (dist_pi_lt_iff (by norm_num)).mp hp_ball i
    rw [dist_eq_norm] at hi
    have hnorm : |p i 0 - (![0, 2, 1, 3] : Fin 4 → ℝ) i| = ‖p i - p₀ i‖ := by
      rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp [p₀, altCycle4Config_apply, sq_abs]
    linarith
  have hd0 : -(1 / 2) < p 0 0 - 0 ∧ p 0 0 - 0 < 1 / 2 := abs_lt.mp (hdist 0)
  have hd1 : -(1 / 2) < p 1 0 - 2 ∧ p 1 0 - 2 < 1 / 2 := abs_lt.mp (hdist 1)
  have hd2 : -(1 / 2) < p 2 0 - 1 ∧ p 2 0 - 1 < 1 / 2 := abs_lt.mp (hdist 2)
  have hd3 : -(1 / 2) < p 3 0 - 3 ∧ p 3 0 - 3 < 1 / 2 := abs_lt.mp (hdist 3)
  have h02 : p 0 0 < p 2 0 := by linarith
  have h21 : p 2 0 < p 1 0 := by linarith
  have h13 : p 1 0 < p 3 0 := by linarith
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hσ0 : σ 0 = 0 := by decide
  have hσ1 : σ 1 = 2 := by decide
  have hσ2 : σ 2 = 1 := by decide
  have hσ3 : σ 3 = 3 := by decide
  have hp_mono : StrictMono (fun k : Fin 4 ↦ p (σ k) 0) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      fin_cases k
      · exact h02
      · exact h21
      · exact h13
  have hp0_mono : StrictMono (fun k : Fin 4 ↦ p₀ (σ k) 0) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      fin_cases k
      · simp [p₀, hσ0, hσ1]
      · simp [p₀, hσ1, hσ2]
      · simp [p₀, hσ2, hσ3]; norm_num
  have hord_perm := SameLineOrder.of_strictMono hp_mono hp0_mono
  have hord : SameLineOrder p p₀ := fun i j ↦ by
    simpa [Equiv.apply_symm_apply] using hord_perm (σ.symm i) (σ.symm j)
  have hp_eq : p = altCycle4Config (fun i ↦ p i 0) := by
    ext i k
    obtain rfl : k = 0 := Subsingleton.elim k 0
    rfl
  refine ⟨p, hp_gen, hord, ?_⟩
  rw [hp_eq]
  exact not_isUniversallyRigid_altCycle4Config h02 h21 h13

end AlternatingCycle4

/-! ### Triangular Prism and Infinite Chain Family -/

section TriangularPrismAndChain

/-- The triangular prism graph $T = K_3 \square K_2$ on vertex set $\mathrm{Fin}\,3 \times
\mathrm{Fin}\,2$. -/
def triangularPrismGraph : SimpleGraph (Fin 3 × Fin 2) :=
  (⊤ : SimpleGraph (Fin 3)).boxProd (⊤ : SimpleGraph (Fin 2))

/-- Definitional unfolding of `triangularPrismGraph`. -/
theorem triangularPrismGraph_def :
    triangularPrismGraph = (⊤ : SimpleGraph (Fin 3)).boxProd (⊤ : SimpleGraph (Fin 2)) := rfl

/-- Decidable adjacency relation for `triangularPrismGraph`. -/
instance instDecidableRelTriangularPrismGraphAdj : DecidableRel triangularPrismGraph.Adj :=
  fun x y ↦ decidable_of_iff ((x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1)) <| by
    simp only [triangularPrismGraph, SimpleGraph.boxProd_adj, SimpleGraph.top_adj]

/-- Interleaved ordering bijection $\mathrm{Fin}\,6 \simeq \mathrm{Fin}\,3 \times \mathrm{Fin}\,2$
mapping $(a_1, b_1, a_2, b_2, a_3, b_3) = (0, 1, 2, 3, 4, 5)$ to
$((0,0), (0,1), (1,0), (1,1), (2,0), (2,1))$. -/
def prismOrderEquiv : Fin 6 ≃ Fin 3 × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Forward evaluation of `prismOrderEquiv`. -/
theorem prismOrderEquiv_apply (i : Fin 6) :
    prismOrderEquiv i = (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩) := rfl

/-- Inverse evaluation of `prismOrderEquiv`. -/
theorem prismOrderEquiv_symm_apply (p : Fin 3 × Fin 2) :
    prismOrderEquiv.symm p = ⟨2 * p.1.val + p.2.val, by omega⟩ := rfl

/-- The triangular prism graph $T$ on `Fin 6` induced by `prismOrderEquiv` so that the rungs are
$\{0, 1\}, \{2, 3\}, \{4, 5\}$ and the two triangles are $\{0, 2, 4\}$ and $\{1, 3, 5\}$. -/
def triangularPrism : SimpleGraph (Fin 6) :=
  SimpleGraph.comap prismOrderEquiv triangularPrismGraph

/-- Definitional unfolding of `triangularPrism`. -/
theorem triangularPrism_def :
    triangularPrism = SimpleGraph.comap prismOrderEquiv triangularPrismGraph := rfl

/-- Adjacency characterization for `triangularPrism`. -/
@[grind =] theorem triangularPrism_adj (i j : Fin 6) :
    triangularPrism.Adj i j ↔
      (i.val / 2 ≠ j.val / 2 ∧ i.val % 2 = j.val % 2) ∨
        (i.val % 2 ≠ j.val % 2 ∧ i.val / 2 = j.val / 2) := by
  simp only [triangularPrism_def, SimpleGraph.comap_adj, triangularPrismGraph_def,
    SimpleGraph.boxProd_adj, SimpleGraph.top_adj, prismOrderEquiv, Equiv.coe_fn_mk, ne_eq,
    Fin.ext_iff]

/-- Decidable adjacency relation for `triangularPrism`. -/
instance instDecidableRelTriangularPrismAdj : DecidableRel triangularPrism.Adj := fun i j ↦
  decidable_of_iff _ (triangularPrism_adj i j).symm

/-- Canonical graph isomorphism `triangularPrism ≃g triangularPrismGraph`. -/
def triangularPrismIso : triangularPrism ≃g triangularPrismGraph where
  toEquiv := prismOrderEquiv
  map_rel_iff' := Iff.rfl

/-- The triangular prism has $9$ edges. -/
theorem card_edgeFinset_triangularPrism : triangularPrism.edgeFinset.card = 9 := by
  decide

/-- Alternating prism ordering on `Fin 6` in $\mathbb{R}^1$:
$p(0) < p(1) < p(2) < p(3) < p(4) < p(5)$, i.e. $p(a_1) < p(b_1) < p(a_2) < p(b_2) < p(a_3) <
p(b_3)$. -/
def HasAlternatingPrismOrder (p : Fin 6 → EuclideanSpace ℝ (Fin 1)) : Prop :=
  StrictMono (fun i : Fin 6 ↦ p i 0)

/-- Definitional unfolding of `HasAlternatingPrismOrder`. -/
theorem hasAlternatingPrismOrder_def (p : Fin 6 → EuclideanSpace ℝ (Fin 1)) :
    HasAlternatingPrismOrder p = StrictMono (fun i : Fin 6 ↦ p i 0) := rfl

/-- Equivalence unfolding of `HasAlternatingPrismOrder`. -/
@[grind =] theorem hasAlternatingPrismOrder_iff {p : Fin 6 → EuclideanSpace ℝ (Fin 1)} :
    HasAlternatingPrismOrder p ↔ StrictMono (fun i : Fin 6 ↦ p i 0) := Iff.rfl

/-- Any two configurations on `Fin 6` satisfying `HasAlternatingPrismOrder` have the same line
order. -/
theorem HasAlternatingPrismOrder.sameLineOrder {p q : Fin 6 → EuclideanSpace ℝ (Fin 1)}
    (hp : HasAlternatingPrismOrder p) (hq : HasAlternatingPrismOrder q) :
    SameLineOrder p q :=
  SameLineOrder.of_strictMono hp hq

/-- Infinite family $G_k$ on $6 + k$ vertices obtained from the triangular prism on $\{0,\dots,5\}$
by iteratively attaching each new vertex $6 + m$ ($0 \le m < k$) to $4 + m$ and $5 + m$. -/
def prismChainGraph (k : ℕ) : SimpleGraph (Fin (6 + k)) where
  Adj u v :=
    (∃ (hu : u.val < 6) (hv : v.val < 6), triangularPrism.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
      (6 ≤ max u.val v.val ∧
        (min u.val v.val = max u.val v.val - 2 ∨ min u.val v.val = max u.val v.val - 1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hu, hv, hadj⟩ | ⟨hm, hmin⟩
    · exact Or.inl ⟨hv, hu, hadj.symm⟩
    · rw [Nat.max_comm] at hm hmin
      rw [Nat.min_comm] at hmin
      exact Or.inr ⟨hm, hmin⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, _, hadj⟩ | ⟨hm, hmin⟩
    · exact triangularPrism.loopless.irrefl ⟨u.val, hu⟩ hadj
    · simp only [max_self, min_self] at hm hmin
      omega⟩

/-- Adjacency characterization for `prismChainGraph k`. -/
theorem prismChainGraph_adj_iff {k : ℕ} (u v : Fin (6 + k)) :
    (prismChainGraph k).Adj u v ↔
      (∃ (hu : u.val < 6) (hv : v.val < 6), triangularPrism.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩) ∨
        (6 ≤ max u.val v.val ∧
          (min u.val v.val = max u.val v.val - 2 ∨ min u.val v.val = max u.val v.val - 1)) :=
  Iff.rfl

/-- Decidable adjacency relation for `prismChainGraph k`. -/
instance instDecidableRelPrismChainGraphAdj (k : ℕ) :
    DecidableRel (prismChainGraph k).Adj := fun u v ↦
  decidable_of_iff
    ((if h : u.val < 6 ∧ v.val < 6 then triangularPrism.Adj ⟨u.val, h.1⟩ ⟨v.val, h.2⟩ else False) ∨
      (6 ≤ max u.val v.val ∧
        (min u.val v.val = max u.val v.val - 2 ∨ min u.val v.val = max u.val v.val - 1)))
    (by
      rw [prismChainGraph_adj_iff]
      refine or_congr ?_ Iff.rfl
      constructor
      · intro h
        split_ifs at h with huv
        exact ⟨huv.1, huv.2, h⟩
      · rintro ⟨hu, hv, hadj⟩
        simpa [hu, hv] using hadj)

/-- Base isomorphism $G_0 \simeq T$ identifying `prismChainGraph 0` with `triangularPrism`. -/
def prismChainGraph_zero_iso : prismChainGraph 0 ≃g triangularPrism where
  toEquiv := finCongr (Nat.add_zero 6)
  map_rel_iff' {u v} := by
    rw [prismChainGraph_adj_iff]
    have hu : u.val < 6 := u.isLt
    have hv : v.val < 6 := v.isLt
    have hmax : ¬ (6 ≤ max u.val v.val) := by omega
    simp only [hmax, false_and, or_false, finCongr_apply]
    exact ⟨fun h ↦ ⟨hu, hv, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- Adjacency on the base prism vertices `Fin.castAdd k` in `prismChainGraph k` coincides with
adjacency in `triangularPrism`. -/
theorem prismChainGraph_adj_castAdd {k : ℕ} {i j : Fin 6} :
    (prismChainGraph k).Adj (Fin.castAdd k i) (Fin.castAdd k j) ↔ triangularPrism.Adj i j := by
  rw [prismChainGraph_adj_iff]
  have hi : (Fin.castAdd k i).val < 6 := i.isLt
  have hj : (Fin.castAdd k j).val < 6 := j.isLt
  have hmax : ¬ (6 ≤ max (Fin.castAdd k i).val (Fin.castAdd k j).val) := by
    simp only [Fin.val_castAdd]
    omega
  simp only [hmax, false_and, or_false]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa [Fin.val_castAdd] using h,
    fun h ↦ ⟨hi, hj, by simpa [Fin.val_castAdd] using h⟩⟩

/-- Induced embedding of `triangularPrism` into `prismChainGraph k`. -/
def prismChainEmbed (k : ℕ) : triangularPrism ↪g prismChainGraph k where
  toFun := Fin.castAdd k
  inj' := Fin.castAdd_injective 6 k
  map_rel_iff' := prismChainGraph_adj_castAdd

/-- Induced embedding of `prismChainGraph m` into `prismChainGraph k` for `m ≤ k`. -/
def prismChainGraph_castLE {m k : ℕ} (h : m ≤ k) :
    prismChainGraph m ↪g prismChainGraph k where
  toFun := Fin.castLE (by omega)
  inj' := Fin.castLE_injective (by omega)
  map_rel_iff' {u v} := by
    rw [prismChainGraph_adj_iff, prismChainGraph_adj_iff]
    rfl

/-- Step-attachment structure for `prismChainGraph k` at index `m < k`:
among vertices `u ≤ 6 + m`, `6 + m` is adjacent precisely to `4 + m` and `5 + m`;
moreover `{4 + m, 5 + m, 6 + m}` forms a triangle ($K_3$) in `prismChainGraph k`. -/
theorem prismChainGraph_adj_step {k m : ℕ} (hm : m < k) :
    (∀ u : Fin (6 + k), u.val ≤ 6 + m →
      ((prismChainGraph k).Adj ⟨6 + m, by omega⟩ u ↔
        u = ⟨4 + m, by omega⟩ ∨ u = ⟨5 + m, by omega⟩)) ∧
    (prismChainGraph k).Adj ⟨4 + m, by omega⟩ ⟨5 + m, by omega⟩ ∧
    (prismChainGraph k).Adj ⟨6 + m, by omega⟩ ⟨4 + m, by omega⟩ ∧
    (prismChainGraph k).Adj ⟨6 + m, by omega⟩ ⟨5 + m, by omega⟩ := by
  have h_le : ∀ u : Fin (6 + k), u.val ≤ 6 + m →
      ((prismChainGraph k).Adj ⟨6 + m, by omega⟩ u ↔
        u = ⟨4 + m, by omega⟩ ∨ u = ⟨5 + m, by omega⟩) := fun u hu ↦ by
    rw [prismChainGraph_adj_iff]
    have hnot6 : ¬ ((⟨6 + m, by omega⟩ : Fin (6 + k)).val < 6) := by simp
    have hmax : max (6 + m) u.val = 6 + m := max_eq_left hu
    have hmin : min (6 + m) u.val = u.val := min_eq_right hu
    simp only [hnot6, IsEmpty.exists_iff, false_or, hmax, hmin, Fin.ext_iff]
    constructor
    · rintro ⟨_, h45⟩; omega
    · intro h45; refine ⟨by omega, ?_⟩; rcases h45 with h4 | h5 <;> omega
  have h45 : (prismChainGraph k).Adj ⟨4 + m, by omega⟩ ⟨5 + m, by omega⟩ := by
    rw [prismChainGraph_adj_iff]
    by_cases hm0 : m = 0
    · subst hm0
      refine Or.inl ⟨by simp, by simp, ?_⟩
      have h : triangularPrism.Adj 4 5 := by decide
      simpa using h
    · refine Or.inr ⟨?_, Or.inr ?_⟩
      · change 6 ≤ max (4 + m) (5 + m)
        rw [max_eq_right (by omega)]
        omega
      · change min (4 + m) (5 + m) = max (4 + m) (5 + m) - 1
        rw [max_eq_right (by omega), min_eq_left (by omega)]
        omega
  have h64 : (prismChainGraph k).Adj ⟨6 + m, by omega⟩ ⟨4 + m, by omega⟩ :=
    (h_le ⟨4 + m, by omega⟩ (by simp)).mpr (Or.inl rfl)
  have h65 : (prismChainGraph k).Adj ⟨6 + m, by omega⟩ ⟨5 + m, by omega⟩ :=
    (h_le ⟨5 + m, by omega⟩ (by simp)).mpr (Or.inr rfl)
  exact ⟨h_le, h45, h64, h65⟩

/-- In `prismChainGraph (m + 1)`, the final vertex `6 + m` is adjacent precisely to `4 + m` and
`5 + m`. -/
theorem prismChainGraph_succ_adj_last (m : ℕ) (u : Fin (6 + (m + 1))) :
    (prismChainGraph (m + 1)).Adj ⟨6 + m, by omega⟩ u ↔
      u = ⟨4 + m, by omega⟩ ∨ u = ⟨5 + m, by omega⟩ :=
  (prismChainGraph_adj_step (Nat.lt_succ_self m)).1 u (by omega)

/-- Canonical `Fin 3 ↪ Fin (6 + k)` triangle embedding onto `{4 + m, 5 + m, 6 + m}` for
`m < k`. -/
def prismChainTriangleEmb {k m : ℕ} (hm : m < k) : Fin 3 ↪ Fin (6 + k) where
  toFun
    | 0 => ⟨4 + m, by omega⟩
    | 1 => ⟨5 + m, by omega⟩
    | 2 => ⟨6 + m, by omega⟩
  inj' a b hab := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

/-- Every `prismChainTriangleEmb hm` sends distinct vertices of `Fin 3` to adjacent vertices in
`prismChainGraph k`. -/
theorem prismChainGraph_adj_triangle {k m : ℕ} (hm : m < k) {i j : Fin 3}
    (hij : (⊤ : SimpleGraph (Fin 3)).Adj i j) :
    (prismChainGraph k).Adj (prismChainTriangleEmb hm i) (prismChainTriangleEmb hm j) := by
  obtain ⟨_, h45, h64, h65⟩ := prismChainGraph_adj_step hm
  fin_cases i <;> fin_cases j <;> simp only [prismChainTriangleEmb] <;>
    first
    | (exfalso; revert hij; decide)
    | exact h45
    | exact h45.symm
    | exact h64
    | exact h64.symm
    | exact h65
    | exact h65.symm

/-- Monotone chain ordering on `Fin (6 + k)` in $\mathbb{R}^1$:
$p(0) < p(1) < \dots < p(5 + k)$. -/
def HasChainOrder {k : ℕ} (p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)) : Prop :=
  StrictMono (fun i : Fin (6 + k) ↦ p i 0)

/-- Definitional unfolding of `HasChainOrder`. -/
theorem hasChainOrder_def {k : ℕ} (p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)) :
    HasChainOrder p = StrictMono (fun i : Fin (6 + k) ↦ p i 0) := rfl

/-- Equivalence unfolding of `HasChainOrder`. -/
@[grind =] theorem hasChainOrder_iff {k : ℕ} {p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)} :
    HasChainOrder p ↔ StrictMono (fun i : Fin (6 + k) ↦ p i 0) := Iff.rfl

/-- Any two configurations on `Fin (6 + k)` satisfying `HasChainOrder` have the same line order. -/
theorem HasChainOrder.sameLineOrder {k : ℕ} {p q : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)}
    (hp : HasChainOrder p) (hq : HasChainOrder q) : SameLineOrder p q :=
  SameLineOrder.of_strictMono hp hq

/-- Restricting a chain-ordered configuration on `Fin (6 + k)` to the base prism vertices `Fin 6`
yields an alternating prism order. -/
theorem HasChainOrder.hasAlternatingPrismOrder {k : ℕ}
    {p : Fin (6 + k) → EuclideanSpace ℝ (Fin 1)} (hp : HasChainOrder p) :
    HasAlternatingPrismOrder (p ∘ Fin.castAdd k) :=
  fun i j hij ↦ hp (Fin.lt_def.mpr (by simpa [Fin.val_castAdd] using Fin.lt_def.mp hij))

end TriangularPrismAndChain

end Papers.arxiv_2104_01892
