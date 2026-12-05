/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bianchi, Alberto G. Setti, Radosław
   K. Wojciechowski, "The generalized porous medium equation on graphs: existence and uniqueness
   of solutions with $$\ell ^1$$ data", arXiv:2112.01733, https://arxiv.org/abs/2112.01733, DOI:
   https://doi.org/10.1007/s00526-022-02249-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.AccretiveOperator.Defs
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Combinatorics.WeightedGraph.WeightedLp
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Filtration Nonlinearity, Dirichlet Subgraphs, and Exhaustions on Weighted Graphs

Formalizes the foundational graph-operator setup, Dirichlet subgraphs, commutative
embedding-projection diagrams, exhaustion sequences, and filtration nonlinearities for the
generalized porous medium equation (GPME) on weighted graphs from Section 1 (`lines 244–308`),
Section 2.1 (`lines 384–390`), Section 2.2 (`lines 445–835`), Appendix A Lemma A.1
(`lines 1813–1888`), Lemma A.4 (`lines 2255–2281`), Lemma A.5 (`lines 2287–2301`), and
Appendix B Definition B.1 (`lines 2306–2344`) of Davide Bianchi, Alberto G. Setti, and
Radosław K. Wojciechowski, *The generalized porous medium equation on graphs: existence and
uniqueness of solutions with $\ell^1$ data* (`arXiv:2112.01733v2`).

In Lemma A.1 (`\label{lem:A1}`), the source hypothesis $\mathbullet{\partial} A \neq \emptyset$ is
not needed and is omitted so the identities apply to every subset $A \subseteq X$. Exhaustions in
Lemma A.4 (`\label{lem:chain1}`) are indexed by `n : ℕ` starting at $X_0 = \{x_0\}$.

## Main declarations

- **Filtration nonlinearities and Nemytskii operators**: `GPME.IsFiltrationMap`,
  `GPME.IsFiltrationMap.orderIso`, `GPME.IsFiltrationMap.continuous`, `GPME.IsFiltrationMap.inv`,
  `GPME.IsFiltrationMap.isFiltrationMap_inv`, `GPME.nemytskii`, `GPME.pmeFiltration`,
  `GPME.isFiltrationMap_pmeFiltration`, `GPME.exists_isFiltrationMap_and_not`.
- **Vertex degrees, interior, and interior/exterior boundaries**: `GPME.nodeDegree`,
  `GPME.relNodeDegree`, `GPME.vertexInterior`, `GPME.interiorBoundary`, `GPME.exteriorBoundary`,
  `GPME.vertexInterior_union_interiorBoundary`.
- **Embedding, projection, and induced/Dirichlet subgraphs**: `GPME.extendByZero`,
  `GPME.restrictToSet`, `GPME.extendByZero_ofFinsupp`, `GPME.IsInducedSubgraph`,
  `GPME.dirichletBoundaryWeight`, `GPME.dirichletKilling`, `GPME.isGraphWeight_restrict`,
  `GPME.isInducedSubgraph_dirichlet`, `GPME.exists_isInducedSubgraph_and_not`.
- **Restricted and Dirichlet Laplacians (Lemma A.1)**: `GPME.InRestrictedDomain`,
  `GPME.inFormalDomain_restrict_iff`, `GPME.dirichletSchrodinger`,
  `GPME.dirichletSchrodinger_extendByZero_eq`, `GPME.dirichletSchrodinger_restrictToSet_eq`,
  `GPME.inRestrictedDomain_iff_inFormalDomain_of_finite`.
- **Graph exhaustions (Lemmas A.4 and A.5)**: `GPME.IsFiniteExhaustion`,
  `GPME.HasBoundaryProgress`, `GPME.exists_connected_finite_exhaustion`,
  `GPME.exists_locallyFinite_ball_exhaustion`.
- **Nonlinear GPME operator $\mathcal{L}$ and Dirichlet approximations $\mathcal{L}_n$
  (Definition B.1)**: `GPME.InGpmeDomain`, `GPME.gpmeOp`, `GPME.gpmePartialOp`,
  `GPME.approxGpmeRaw`, `GPME.approxGpmeOp`.

## Source correspondence

- `GPMEgraphs_REVISED-FINAL.tex` (`arXiv:2112.01733v2`):
  - Section 1 (`lines 244–308`) & Section 2.1 (`lines 384–390`): `GPME.IsFiltrationMap`,
    `GPME.nemytskii`, `GPME.pmeFiltration`, `GPME.isFiltrationMap_pmeFiltration`,
    `GPME.InGpmeDomain`, `GPME.gpmeOp`, `GPME.gpmePartialOp`.
  - Section 2.2 (`lines 447–662`), `\label{def:induced_subgraph}` (`lines 665–676`),
    `\label{def:dir_subgraph}`, `\label{def:dir_potential}`, `\label{eq:embedding-projection}`
    (`lines 802–833`): `GPME.nodeDegree`, `GPME.relNodeDegree`, `GPME.vertexInterior`,
    `GPME.interiorBoundary`, `GPME.exteriorBoundary`, `GPME.extendByZero`, `GPME.restrictToSet`,
    `GPME.IsInducedSubgraph`, `GPME.dirichletBoundaryWeight`, `GPME.dirichletKilling`,
    `GPME.isInducedSubgraph_dirichlet`.
  - `\label{lem:A1}` (`lines 1813–1888`): `GPME.InRestrictedDomain`,
    `GPME.inFormalDomain_restrict_iff`, `GPME.dirichletSchrodinger_extendByZero_eq`,
    `GPME.dirichletSchrodinger_restrictToSet_eq`,
    `GPME.inRestrictedDomain_iff_inFormalDomain_of_finite`.
  - `\label{lem:chain1}` (`lines 2255–2281`): `GPME.exists_connected_finite_exhaustion`.
  - `\label{lem:chain2}` (`lines 2287–2301`): `GPME.exists_locallyFinite_ball_exhaustion`.
  - `\label{def:Lmin}` (`lines 2334–2344`): `GPME.approxGpmeRaw`, `GPME.approxGpmeOp`.

## References

- D. Bianchi, A. G. Setti, and R. K. Wojciechowski, *The generalized porous medium equation on
  graphs: existence and uniqueness of solutions with $\ell^1$ data*, Calc. Var. Partial
  Differential Equations 61 (2022), Art. 171, `arXiv:2112.01733v2`.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
-/

@[expose] public section

open WeightedGraph
open scoped ENNReal

namespace Papers.arxiv_2112_01733.GPME

/-! ### Filtration Nonlinearities and Nemytskii Extension -/

section Filtration

/-- A map $\phi : \mathbb{R} \to \mathbb{R}$ is an admissible GPME filtration nonlinearity if it is
strictly monotone increasing, surjective onto $\mathbb{R}$, and satisfies $\phi(0) = 0$. -/
def IsFiltrationMap (φ : ℝ → ℝ) : Prop :=
  StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0

lemma isFiltrationMap_def (φ : ℝ → ℝ) :
    IsFiltrationMap φ = (StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0) := rfl

@[simp, grind =]
lemma isFiltrationMap_iff (φ : ℝ → ℝ) :
    IsFiltrationMap φ ↔ StrictMono φ ∧ Function.Surjective φ ∧ φ 0 = 0 := Iff.rfl

namespace IsFiltrationMap

variable {φ : ℝ → ℝ}

lemma strictMono (hφ : IsFiltrationMap φ) : StrictMono φ := hφ.1

lemma surjective (hφ : IsFiltrationMap φ) : Function.Surjective φ := hφ.2.1

lemma map_zero (hφ : IsFiltrationMap φ) : φ 0 = 0 := hφ.2.2

lemma injective (hφ : IsFiltrationMap φ) : Function.Injective φ := hφ.strictMono.injective

lemma bijective (hφ : IsFiltrationMap φ) : Function.Bijective φ := ⟨hφ.injective, hφ.surjective⟩

lemma monotone (hφ : IsFiltrationMap φ) : Monotone φ := hφ.strictMono.monotone

/-- Canonical order isomorphism $\mathbb{R} \simeq_o \mathbb{R}$ induced by an admissible
filtration nonlinearity $\phi$. -/
noncomputable def orderIso (hφ : IsFiltrationMap φ) : ℝ ≃o ℝ :=
  hφ.strictMono.orderIsoOfSurjective φ hφ.surjective

lemma orderIso_def (hφ : IsFiltrationMap φ) :
    hφ.orderIso = hφ.strictMono.orderIsoOfSurjective φ hφ.surjective := rfl

@[simp, grind =]
lemma orderIso_apply (hφ : IsFiltrationMap φ) (s : ℝ) : hφ.orderIso s = φ s := rfl

/-- Every strictly monotone surjective map $\phi : \mathbb{R} \to \mathbb{R}$ is automatically
continuous on $\mathbb{R}$ because its induced order isomorphism is a homeomorphism in the order
topology. -/
theorem continuous (hφ : IsFiltrationMap φ) : Continuous φ :=
  hφ.orderIso.continuous

/-- The inverse map $\psi = \phi^{-1} : \mathbb{R} \to \mathbb{R}$ of an admissible filtration
nonlinearity $\phi$. -/
noncomputable def inv (hφ : IsFiltrationMap φ) : ℝ → ℝ :=
  hφ.orderIso.symm

lemma inv_def (hφ : IsFiltrationMap φ) : hφ.inv = hφ.orderIso.symm := rfl

@[simp]
lemma inv_apply_self (hφ : IsFiltrationMap φ) (s : ℝ) : hφ.inv (φ s) = s :=
  hφ.orderIso.symm_apply_apply s

lemma self_apply_inv (hφ : IsFiltrationMap φ) (s : ℝ) : φ (hφ.inv s) = s :=
  hφ.orderIso.apply_symm_apply s

/-- The inverse $\psi = \phi^{-1}$ of an admissible filtration nonlinearity is again an admissible
filtration nonlinearity. -/
theorem isFiltrationMap_inv (hφ : IsFiltrationMap φ) : IsFiltrationMap hφ.inv :=
  ⟨hφ.orderIso.symm.strictMono, hφ.orderIso.symm.surjective, by
    simpa [hφ.map_zero] using hφ.inv_apply_self 0⟩

lemma continuous_inv (hφ : IsFiltrationMap φ) : Continuous hφ.inv :=
  hφ.isFiltrationMap_inv.continuous

lemma apply_eq_zero_iff (hφ : IsFiltrationMap φ) {s : ℝ} : φ s = 0 ↔ s = 0 := by
  conv_lhs => rw [← hφ.map_zero]
  exact hφ.injective.eq_iff

lemma apply_pos_iff (hφ : IsFiltrationMap φ) {s : ℝ} : 0 < φ s ↔ 0 < s := by
  conv_lhs => rw [← hφ.map_zero]
  exact hφ.strictMono.lt_iff_lt

lemma apply_neg_iff (hφ : IsFiltrationMap φ) {s : ℝ} : φ s < 0 ↔ s < 0 := by
  conv_lhs => rw [← hφ.map_zero]
  exact hφ.strictMono.lt_iff_lt

lemma apply_nonneg_iff (hφ : IsFiltrationMap φ) {s : ℝ} : 0 ≤ φ s ↔ 0 ≤ s := by
  conv_lhs => rw [← hφ.map_zero]
  exact hφ.strictMono.le_iff_le

lemma apply_nonpos_iff (hφ : IsFiltrationMap φ) {s : ℝ} : φ s ≤ 0 ↔ s ≤ 0 := by
  conv_lhs => rw [← hφ.map_zero]
  exact hφ.strictMono.le_iff_le

/-- Pointwise sign preservation $\mathrm{sgn}(\phi(s)) = \mathrm{sgn}(s)$ for any admissible
filtration nonlinearity $\phi$. -/
theorem sign_apply (hφ : IsFiltrationMap φ) (s : ℝ) : Real.sign (φ s) = Real.sign s := by
  obtain hs | rfl | hs := lt_trichotomy s 0
  · rw [Real.sign_of_neg hs, Real.sign_of_neg (hφ.apply_neg_iff.mpr hs)]
  · rw [hφ.map_zero]
  · rw [Real.sign_of_pos hs, Real.sign_of_pos (hφ.apply_pos_iff.mpr hs)]

end IsFiltrationMap

/-- The canonical Nemytskii composition operator $(\Phi u)(x) = \phi(u(x))$ extending a scalar map
$\phi : \mathbb{R} \to \mathbb{R}$ to functions on $X$. -/
def nemytskii {X : Type*} (φ : ℝ → ℝ) (u : X → ℝ) (x : X) : ℝ :=
  φ (u x)

lemma nemytskii_def {X : Type*} (φ : ℝ → ℝ) (u : X → ℝ) (x : X) :
    nemytskii φ u x = φ (u x) := rfl

@[simp, grind =]
lemma nemytskii_apply {X : Type*} (φ : ℝ → ℝ) (u : X → ℝ) (x : X) :
    nemytskii φ u x = φ (u x) := rfl

@[simp]
lemma nemytskii_zero {X : Type*} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    nemytskii φ (0 : X → ℝ) = 0 := by
  ext x; simp [hφ0]

@[simp]
lemma nemytskii_inv_comp {X : Type*} {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) (u : X → ℝ) :
    nemytskii hφ.inv (nemytskii φ u) = u := by
  ext x; simp

@[simp]
lemma nemytskii_comp_inv {X : Type*} {φ : ℝ → ℝ} (hφ : IsFiltrationMap φ) (v : X → ℝ) :
    nemytskii φ (nemytskii hφ.inv v) = v := by
  ext x; simp [hφ.self_apply_inv]

/-- The signed power filtration map $\phi_m(s) = s |s|^{m - 1}$ governing the porous medium
equation ($m > 1$), heat equation ($m = 1$), and fast diffusion equation ($0 < m < 1$). -/
noncomputable def pmeFiltration (m : ℝ) (s : ℝ) : ℝ :=
  s * |s| ^ (m - 1)

lemma pmeFiltration_def (m : ℝ) (s : ℝ) :
    pmeFiltration m s = s * |s| ^ (m - 1) := rfl

@[simp, grind =]
lemma pmeFiltration_zero {m : ℝ} : pmeFiltration m 0 = 0 := by
  simp [pmeFiltration_def]

lemma pmeFiltration_of_nonneg {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) :
    pmeFiltration m s = s ^ m := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [pmeFiltration_zero, Real.zero_rpow hm.ne']
  · have hm1 : 1 + (m - 1) ≠ 0 := by linarith
    rw [pmeFiltration_def, abs_of_pos hpos, ← Real.rpow_one_add' hpos.le hm1]
    ring_nf

lemma pmeFiltration_neg (m s : ℝ) :
    pmeFiltration m (-s) = -pmeFiltration m s := by
  simp [pmeFiltration_def, abs_neg]

lemma pmeFiltration_of_nonpos {m s : ℝ} (hm : 0 < m) (hs : s ≤ 0) :
    pmeFiltration m s = -((-s) ^ m) := by
  have h := pmeFiltration_of_nonneg hm (neg_nonneg.mpr hs)
  rw [pmeFiltration_neg] at h
  linarith

/-- For every $m > 0$, the signed power map $\phi_m(s) = s |s|^{m - 1}$ is an admissible filtration
nonlinearity, with explicit inverse $\phi_{m^{-1}}$. -/
theorem isFiltrationMap_pmeFiltration {m : ℝ} (hm : 0 < m) :
    IsFiltrationMap (pmeFiltration m) := by
  refine ⟨?_, ?_, pmeFiltration_zero⟩
  · intro a b hab
    rcases lt_or_ge a 0 with ha | ha
    · rcases le_or_gt b 0 with hb | hb
      · rw [pmeFiltration_of_nonpos hm ha.le, pmeFiltration_of_nonpos hm hb, neg_lt_neg_iff]
        exact Real.rpow_lt_rpow (neg_nonneg.mpr hb) (neg_lt_neg hab) hm
      · have h1 : pmeFiltration m a < 0 := by
          rw [pmeFiltration_of_nonpos hm ha.le, neg_lt_zero]
          exact Real.rpow_pos_of_pos (neg_pos.mpr ha) m
        have h2 : 0 < pmeFiltration m b := by
          rw [pmeFiltration_of_nonneg hm hb.le]
          exact Real.rpow_pos_of_pos hb m
        exact h1.trans h2
    · have hb : 0 < b := ha.trans_lt hab
      rw [pmeFiltration_of_nonneg hm ha, pmeFiltration_of_nonneg hm hb.le]
      exact Real.rpow_lt_rpow ha hab hm
  · intro y
    rcases le_or_gt 0 y with hy | hy
    · refine ⟨y ^ m⁻¹, ?_⟩
      rw [pmeFiltration_of_nonneg hm (Real.rpow_nonneg hy _), ← Real.rpow_mul hy,
        inv_mul_cancel₀ hm.ne', Real.rpow_one]
    · refine ⟨-((-y) ^ m⁻¹), ?_⟩
      have hyn : 0 ≤ -y := (neg_pos.mpr hy).le
      rw [pmeFiltration_neg, pmeFiltration_of_nonneg hm (Real.rpow_nonneg hyn _),
        ← Real.rpow_mul hyn, inv_mul_cancel₀ hm.ne', Real.rpow_one, neg_neg]

/-- Positive and negative witnesses for `IsFiltrationMap` on $\mathbb{R}$: the cubic porous medium
nonlinearity $s \mapsto s |s|^2 = s^3$ satisfies `IsFiltrationMap`, whereas $\arctan$ is strictly
monotone and fixes $0$ but fails surjectivity onto $\mathbb{R}$. -/
theorem exists_isFiltrationMap_and_not :
    ∃ φ ψ : ℝ → ℝ, IsFiltrationMap φ ∧ ¬ IsFiltrationMap ψ := by
  refine ⟨pmeFiltration 3, fun s ↦ s / (1 + |s|), isFiltrationMap_pmeFiltration (by norm_num), ?_⟩
  intro hψ
  obtain ⟨s, hs⟩ := hψ.surjective 1
  have hden : 0 < 1 + |s| := by positivity
  have hlt : s / (1 + |s|) < 1 := by
    rw [div_lt_one hden]
    linarith [le_abs_self s]
  linarith

end Filtration

/-! ### Vertex Degrees, Interior, Boundaries, and Subgraph Embeddings -/

section SubgraphsAndBoundaries

variable {X : Type*}

/-- The total node degree $\deg(x) = \sum_{y \in X} w(x, y) + \kappa(x)$ of
$G = (X, w, \kappa, \mu)$ including the killing term. -/
noncomputable def nodeDegree (w : X → X → ℝ) (κ : X → ℝ) (x : X) : ℝ :=
  weightedDegree w x + κ x

lemma nodeDegree_def (w : X → X → ℝ) (κ : X → ℝ) (x : X) :
    nodeDegree w κ x = weightedDegree w x + κ x := rfl

lemma nodeDegree_nonneg {w : X → X → ℝ} (hw : IsGraphWeight w) {κ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (x : X) : 0 ≤ nodeDegree w κ x :=
  add_nonneg (weightedDegree_nonneg hw x) (hκ x)

/-- The measure-normalized weighted degree $\mathrm{Deg}(x) = \deg(x) / \mu(x)$. -/
noncomputable def relNodeDegree (w : X → X → ℝ) (κ μ : X → ℝ) (x : X) : ℝ :=
  nodeDegree w κ x / μ x

lemma relNodeDegree_def (w : X → X → ℝ) (κ μ : X → ℝ) (x : X) :
    relNodeDegree w κ μ x = nodeDegree w κ x / μ x := rfl

/-- Splitting formula
$(\Delta u)(x) = \mathrm{Deg}(x) u(x) - \mu(x)^{-1} \sum_{y \in X} w(x, y) u(y)$ for
$u \in \mathrm{dom}(\Delta)$. -/
theorem weightedSchrodinger_eq_relNodeDegree_mul_sub {w : X → X → ℝ} (hw : IsGraphWeight w)
    (κ μ : X → ℝ) {u : X → ℝ} (hu : InFormalDomain w u) (x : X) :
    weightedSchrodinger w κ μ u x =
      relNodeDegree w κ μ x * u x - (∑' y, w x y * u y) / μ x := by
  rw [weightedSchrodinger_def, formalSchrodinger_def, formalLaplacian_eq_deg_mul_sub hw hu x,
    relNodeDegree_def, nodeDegree_def]
  ring

/-- For $u \ge 0$, membership $u \in \mathrm{dom}(\Delta)$ is equivalent to summability of the
nonnegative neighbor series $y \mapsto w(x, y) u(y)$ at every $x \in X$ (Remark 1). -/
theorem inFormalDomain_nonneg_iff {w : X → X → ℝ} {u : X → ℝ} (hu0 : ∀ x, 0 ≤ u x) :
    InFormalDomain w u ↔ ∀ x, Summable (fun y ↦ w x y * u y) := by
  rw [inFormalDomain_iff]
  exact forall_congr' fun x ↦ summable_congr fun y ↦ by rw [abs_of_nonneg (hu0 y)]

/-- The interior $\mathring{A} = \{x \in A \mid \forall y \in X \setminus A,\, w(x, y) = 0\}$ of a
vertex subset $A \subseteq X$. -/
def vertexInterior (w : X → X → ℝ) (A : Set X) : Set X :=
  {x ∈ A | ∀ y ∉ A, w x y = 0}

lemma vertexInterior_def (w : X → X → ℝ) (A : Set X) :
    vertexInterior w A = {x ∈ A | ∀ y ∉ A, w x y = 0} := rfl

@[simp, grind =]
lemma mem_vertexInterior_iff {w : X → X → ℝ} {A : Set X} {x : X} :
    x ∈ vertexInterior w A ↔ x ∈ A ∧ ∀ y ∉ A, w x y = 0 := Iff.rfl

lemma vertexInterior_subset (w : X → X → ℝ) (A : Set X) : vertexInterior w A ⊆ A :=
  fun _ hx ↦ hx.1

/-- The interior boundary
$\mathring{\partial} A = \{x \in A \mid \exists y \in X \setminus A,\, w(x, y) \neq 0\}$. -/
def interiorBoundary (w : X → X → ℝ) (A : Set X) : Set X :=
  {x ∈ A | ∃ y ∉ A, w x y ≠ 0}

lemma interiorBoundary_def (w : X → X → ℝ) (A : Set X) :
    interiorBoundary w A = {x ∈ A | ∃ y ∉ A, w x y ≠ 0} := rfl

@[simp, grind =]
lemma mem_interiorBoundary_iff {w : X → X → ℝ} {A : Set X} {x : X} :
    x ∈ interiorBoundary w A ↔ x ∈ A ∧ ∃ y ∉ A, w x y ≠ 0 := Iff.rfl

/-- The exterior boundary
$\mathbullet{\partial} A = \{y \in X \setminus A \mid \exists x \in A,\, w(y, x) \neq 0\}$. -/
def exteriorBoundary (w : X → X → ℝ) (A : Set X) : Set X :=
  {y | y ∉ A ∧ ∃ x ∈ A, w y x ≠ 0}

lemma exteriorBoundary_def (w : X → X → ℝ) (A : Set X) :
    exteriorBoundary w A = {y | y ∉ A ∧ ∃ x ∈ A, w y x ≠ 0} := rfl

@[simp, grind =]
lemma mem_exteriorBoundary_iff {w : X → X → ℝ} {A : Set X} {y : X} :
    y ∈ exteriorBoundary w A ↔ y ∉ A ∧ ∃ x ∈ A, w y x ≠ 0 := Iff.rfl

/-- Every vertex set $A \subseteq X$ partitions disjointly into its interior $\mathring{A}$ and
interior boundary $\mathring{\partial} A$. -/
theorem vertexInterior_union_interiorBoundary (w : X → X → ℝ) (A : Set X) :
    vertexInterior w A ∪ interiorBoundary w A = A ∧
      Disjoint (vertexInterior w A) (interiorBoundary w A) := by
  refine ⟨Set.ext fun x ↦ ?_, Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_⟩
  · simp only [Set.mem_union, mem_vertexInterior_iff, mem_interiorBoundary_iff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : ∀ y ∉ A, w x y = 0
      · exact Or.inl ⟨hx, h⟩
      · push Not at h
        exact Or.inr ⟨hx, h⟩
  · obtain ⟨y, hy, hne⟩ := hx2.2
    exact hne (hx1.2 y hy)

/-- Monotonicity of the vertex interior: if $A \subseteq B$, then $\mathring{A} \subseteq
\mathring{B}$ since $X \setminus B \subseteq X \setminus A$. -/
theorem vertexInterior_mono (w : X → X → ℝ) {A B : Set X} (hAB : A ⊆ B) :
    vertexInterior w A ⊆ vertexInterior w B := fun _ hx ↦
  ⟨hAB hx.1, fun y hyB ↦ hx.2 y fun hyA ↦ hyB (hAB hyA)⟩

/-- Canonical zero-extension embedding $\boldsymbol{\mathfrak{i}} : (A \to \mathbb{R}) \to
(X \to \mathbb{R})$ of functions on $A$ to $X$. -/
noncomputable def extendByZero (A : Set X) (v : A → ℝ) (x : X) : ℝ := by
  classical exact if hx : x ∈ A then v ⟨x, hx⟩ else 0

lemma extendByZero_def (A : Set X) (v : A → ℝ) (x : X) :
    extendByZero A v x = by classical exact if hx : x ∈ A then v ⟨x, hx⟩ else 0 := rfl

@[simp, grind =]
lemma extendByZero_coe {A : Set X} (v : A → ℝ) (x : A) :
    extendByZero A v x = v x := by
  classical simp [extendByZero_def, x.2]

lemma extendByZero_of_mem {A : Set X} (v : A → ℝ) {x : X} (hx : x ∈ A) :
    extendByZero A v x = v ⟨x, hx⟩ := by
  classical simp [extendByZero_def, hx]

@[simp, grind =]
lemma extendByZero_of_notMem {A : Set X} (v : A → ℝ) {x : X} (hx : x ∉ A) :
    extendByZero A v x = 0 := by
  classical simp [extendByZero_def, hx]

/-- Canonical restriction projection
$\boldsymbol{\pi} : (X \to \mathbb{R}) \to (A \to \mathbb{R})$. -/
def restrictToSet (A : Set X) (u : X → ℝ) (x : A) : ℝ :=
  u x

lemma restrictToSet_def (A : Set X) (u : X → ℝ) (x : A) :
    restrictToSet A u x = u x := rfl

@[simp, grind =]
lemma restrictToSet_apply (A : Set X) (u : X → ℝ) (x : A) :
    restrictToSet A u x = u x := rfl

@[simp]
lemma restrictToSet_extendByZero (A : Set X) (v : A → ℝ) :
    restrictToSet A (extendByZero A v) = v := by
  ext x; simp

lemma extendByZero_restrictToSet_eq {A : Set X} {u : X → ℝ} (hu : ∀ x ∉ A, u x = 0) :
    extendByZero A (restrictToSet A u) = u := by
  ext x
  by_cases hx : x ∈ A
  · simp [extendByZero_of_mem, hx]
  · rw [extendByZero_of_notMem _ hx, hu x hx]

/-- On a finite vertex subset $A \subseteq X$, `extendByZero A v` has finite support and hence
canonical `Finsupp` lift `extendByZeroFinsupp`. -/
noncomputable def extendByZeroFinsupp {A : Set X} (hA : A.Finite) (v : A → ℝ) : X →₀ ℝ := by
  classical
  exact Finsupp.onFinset hA.toFinset (extendByZero A v) fun x hx ↦ by
    by_contra hmem
    have hxnotA : x ∉ A := fun h ↦ hmem (hA.mem_toFinset.mpr h)
    exact hx (extendByZero_of_notMem v hxnotA)

@[simp, grind =]
lemma coe_extendByZeroFinsupp {A : Set X} (hA : A.Finite) (v : A → ℝ) (x : X) :
    extendByZeroFinsupp hA v x = extendByZero A v x := rfl

lemma coeFn_extendByZeroFinsupp {A : Set X} (hA : A.Finite) (v : A → ℝ) :
    ⇑(extendByZeroFinsupp hA v) = extendByZero A v := rfl

/-- Canonical embedding of functions on a finite set $A$ into $\ell^p(X, \mu)$ by zero extension. -/
noncomputable def extendByZeroWeightedLp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞)
    {A : Set X} (hA : A.Finite) (v : A → ℝ) : WeightedLp μ hμ p :=
  WeightedLp.ofFinsupp μ hμ p (extendByZeroFinsupp hA v)

@[simp, grind =]
lemma coe_extendByZeroWeightedLp {μ : X → ℝ} (hμ : ∀ x, 0 < μ x) (p : ℝ≥0∞)
    {A : Set X} (hA : A.Finite) (v : A → ℝ) (x : X) :
    extendByZeroWeightedLp hμ p hA v x = extendByZero A v x := by
  simp [extendByZeroWeightedLp]

/-- Definition 2.2 (`\label{def:induced_subgraph}`): a quadruple $(A, w', \kappa', \mu')$ is an
induced subgraph of $G = (X, w, \kappa, \mu)$ if $w'$ and $\mu'$ are the restrictions of $w$ and
$\mu$ to $A \times A$ and $A$, $\kappa' \ge 0$, and $\kappa'(x) = \kappa(x)$ on the interior
$\mathring{A}$. -/
def IsInducedSubgraph (w : X → X → ℝ) (κ μ : X → ℝ) (A : Set X)
    (w' : A → A → ℝ) (κ' μ' : A → ℝ) : Prop :=
  (∀ x y : A, w' x y = w x y) ∧
    (∀ x : A, 0 ≤ κ' x) ∧
    (∀ x : A, (x : X) ∈ vertexInterior w A → κ' x = κ x) ∧
    ∀ x : A, μ' x = μ x

lemma isInducedSubgraph_def (w : X → X → ℝ) (κ μ : X → ℝ) (A : Set X)
    (w' : A → A → ℝ) (κ' μ' : A → ℝ) :
    IsInducedSubgraph w κ μ A w' κ' μ' =
      ((∀ x y : A, w' x y = w x y) ∧
        (∀ x : A, 0 ≤ κ' x) ∧
        (∀ x : A, (x : X) ∈ vertexInterior w A → κ' x = κ x) ∧
        ∀ x : A, μ' x = μ x) := rfl

@[simp, grind =]
lemma isInducedSubgraph_iff (w : X → X → ℝ) (κ μ : X → ℝ) (A : Set X)
    (w' : A → A → ℝ) (κ' μ' : A → ℝ) :
    IsInducedSubgraph w κ μ A w' κ' μ' ↔
      (∀ x y : A, w' x y = w x y) ∧
        (∀ x : A, 0 ≤ κ' x) ∧
        (∀ x : A, (x : X) ∈ vertexInterior w A → κ' x = κ x) ∧
        ∀ x : A, μ' x = μ x := Iff.rfl

/-- Restricting a locally summable graph weight $w$ to $A \times A$ yields a locally summable
graph weight on the subtype $A$. -/
theorem isGraphWeight_restrict {w : X → X → ℝ} (hw : IsGraphWeight w) (A : Set X) :
    IsGraphWeight (fun x y : A ↦ w x y) :=
  ⟨fun x y ↦ hw.nonneg x y, fun x y ↦ hw.symm x y, fun x ↦ hw.diag x,
    fun x ↦ (hw.summable x).comp_injective Subtype.val_injective⟩

/-- The boundary (Dirichlet) weight function
$b_{\mathrm{dir}}(x) = \sum_{y \in X \setminus A} w(x, y)$ measuring edge weight from $x \in A$
to the complement $X \setminus A$. -/
noncomputable def dirichletBoundaryWeight (w : X → X → ℝ) (A : Set X) (x : A) : ℝ :=
  ∑' y : ↑Aᶜ, w x y

lemma dirichletBoundaryWeight_def (w : X → X → ℝ) (A : Set X) (x : A) :
    dirichletBoundaryWeight w A x = ∑' y : ↑Aᶜ, w x y := rfl

lemma dirichletBoundaryWeight_nonneg {w : X → X → ℝ} (hw : IsGraphWeight w) (A : Set X) (x : A) :
    0 ≤ dirichletBoundaryWeight w A x :=
  tsum_nonneg fun y ↦ hw.nonneg x y

/-- At any interior node $x \in \mathring{A}$, the Dirichlet boundary weight vanishes:
$b_{\mathrm{dir}}(x) = 0$. -/
theorem dirichletBoundaryWeight_eq_zero_of_mem_interior {w : X → X → ℝ} {A : Set X} {x : A}
    (hx : (x : X) ∈ vertexInterior w A) :
    dirichletBoundaryWeight w A x = 0 := by
  rw [dirichletBoundaryWeight_def]
  convert tsum_zero with y
  exact hx.2 y y.2

/-- Splitting of the full vertex degree into internal and Dirichlet boundary sums:
$\sum_{y \in X} w(x, y) = \sum_{y \in A} w(x, y) + b_{\mathrm{dir}}(x)$ for $x \in A$. -/
theorem weightedDegree_eq_restrict_add_dirichlet {w : X → X → ℝ} (hw : IsGraphWeight w)
    (A : Set X) (x : A) :
    weightedDegree w x =
      weightedDegree (fun a b : A ↦ w a b) x + dirichletBoundaryWeight w A x := by
  classical
  rw [weightedDegree_def, weightedDegree_def, dirichletBoundaryWeight_def]
  exact ((hw.summable x).tsum_subtype_add_tsum_subtype_compl (s := A)).symm

/-- The Dirichlet boundary weight equals the sum over the exterior boundary
$\mathbullet{\partial} A$: $b_{\mathrm{dir}}(x) = \sum_{y \in \mathbullet{\partial} A} w(x, y)$. -/
theorem dirichletBoundaryWeight_eq_tsum_exteriorBoundary {w : X → X → ℝ} (hw : IsGraphWeight w)
    (A : Set X) (x : A) :
    dirichletBoundaryWeight w A x = ∑' y : exteriorBoundary w A, w x y := by
  classical
  rw [dirichletBoundaryWeight_def, tsum_subtype (s := Aᶜ),
    tsum_subtype (s := exteriorBoundary w A)]
  refine tsum_congr fun y ↦ ?_
  by_cases hyA : y ∈ A
  · have hy_not_ext : y ∉ exteriorBoundary w A := fun h ↦ h.1 hyA
    simp [hyA, hy_not_ext]
  · by_cases hy_ext : y ∈ exteriorBoundary w A
    · simp [hyA, hy_ext]
    · have h0 : w x y = 0 := by
        by_contra hne
        exact hy_ext ⟨hyA, x, x.2, by rwa [hw.symm y x]⟩
      simp [hyA, hy_ext, h0]

/-- The Dirichlet killing term $\kappa_{\mathrm{dir}}(x) = \kappa(x) + b_{\mathrm{dir}}(x)$ on $A$
(Definition 2.3, `\label{def:dir_potential}`). -/
noncomputable def dirichletKilling (w : X → X → ℝ) (κ : X → ℝ) (A : Set X) (x : A) : ℝ :=
  κ x + dirichletBoundaryWeight w A x

lemma dirichletKilling_def (w : X → X → ℝ) (κ : X → ℝ) (A : Set X) (x : A) :
    dirichletKilling w κ A x = κ x + dirichletBoundaryWeight w A x := rfl

lemma dirichletKilling_nonneg {w : X → X → ℝ} (hw : IsGraphWeight w) {κ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (A : Set X) (x : A) :
    0 ≤ dirichletKilling w κ A x :=
  add_nonneg (hκ x) (dirichletBoundaryWeight_nonneg hw A x)

/-- Every Dirichlet subgraph
$G_{\mathrm{dir}} = (A, w|_{A \times A}, \kappa_{\mathrm{dir}}, \mu|_A)$ is an induced subgraph of
$G = (X, w, \kappa, \mu)$ (`\label{def:dir_subgraph}`). -/
theorem isInducedSubgraph_dirichlet {w : X → X → ℝ} (hw : IsGraphWeight w) {κ : X → ℝ}
    (hκ : ∀ x, 0 ≤ κ x) (μ : X → ℝ) (A : Set X) :
    IsInducedSubgraph w κ μ A (fun x y : A ↦ w x y) (dirichletKilling w κ A) (fun x : A ↦ μ x) := by
  refine ⟨fun _ _ ↦ rfl, dirichletKilling_nonneg hw hκ A, fun x hx ↦ ?_, fun _ ↦ rfl⟩
  rw [dirichletKilling_def, dirichletBoundaryWeight_eq_zero_of_mem_interior hx, add_zero]

/-- Positive and negative witnesses for `IsInducedSubgraph` on $\mathbb{N}$: on the path graph,
$A = \{0, 1\}$ has interior $\{0\}$, so the Dirichlet subgraph on $A$ satisfies
`IsInducedSubgraph`, whereas altering the killing term at the interior vertex $0$ violates
`IsInducedSubgraph`. -/
theorem exists_isInducedSubgraph_and_not :
    ∃ (w : ℕ → ℕ → ℝ) (κ μ : ℕ → ℝ) (A : Set ℕ)
      (w' : A → A → ℝ) (κ₁ κ₂ μ' : A → ℝ),
      IsGraphWeight w ∧ A.Nonempty ∧
      IsInducedSubgraph w κ μ A w' κ₁ μ' ∧ ¬ IsInducedSubgraph w κ μ A w' κ₂ μ' := by
  let w := simpleGraphWeight SimpleGraph.natRayGraph
  have hw : IsGraphWeight w := isGraphWeight_simpleGraphWeight SimpleGraph.natRayGraph
  let A : Set ℕ := {0, 1}
  let w' : A → A → ℝ := fun x y ↦ w x y
  let μ' : A → ℝ := fun _ ↦ 1
  refine ⟨w, 0, fun _ ↦ 1, A, w', dirichletKilling w 0 A, fun _ ↦ 1, μ', hw,
    ⟨0, by simp [A]⟩, isInducedSubgraph_dirichlet hw (fun _ ↦ le_rfl) _ A, ?_⟩
  intro hbad
  have h0int : (0 : ℕ) ∈ vertexInterior w A := by
    refine ⟨by simp [A], fun y hyA ↦ ?_⟩
    have hnot : ¬ SimpleGraph.natRayGraph.Adj 0 y := by
      rw [SimpleGraph.natRayGraph_adj]
      rintro (rfl | h)
      · exact hyA (by simp [A])
      · omega
    exact simpleGraphWeight_of_not_adj hnot
  have h1 := hbad.2.2.1 ⟨0, by simp [A]⟩ h0int
  norm_num at h1

end SubgraphsAndBoundaries

/-! ### Lemma A.1: Commutative Diagrams for Restricted and Dirichlet Laplacians -/

section LemmaA1

variable {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ}

/-- Domain $\mathrm{dom}(\Delta|_A)$ from Lemma A.1 (`\label{lem:A1}`): functions
$u : X \to \mathbb{R}$ that vanish outside $A$ and have summable neighbor series
$\sum_{y \in A} w(x, y) |u(y)| < \infty$ at every $x \in A$. -/
def InRestrictedDomain (w : X → X → ℝ) (A : Set X) (u : X → ℝ) : Prop :=
  (∀ x ∉ A, u x = 0) ∧ ∀ x : A, Summable (fun y : A ↦ w x y * |u y|)

lemma inRestrictedDomain_def (w : X → X → ℝ) (A : Set X) (u : X → ℝ) :
    InRestrictedDomain w A u =
      ((∀ x ∉ A, u x = 0) ∧ ∀ x : A, Summable (fun y : A ↦ w x y * |u y|)) := rfl

@[simp, grind =]
lemma inRestrictedDomain_iff (w : X → X → ℝ) (A : Set X) (u : X → ℝ) :
    InRestrictedDomain w A u ↔
      (∀ x ∉ A, u x = 0) ∧ ∀ x : A, Summable (fun y : A ↦ w x y * |u y|) := Iff.rfl

/-- Domain correspondence $\mathrm{dom}(\Delta_{\mathrm{dir}}) = \mathrm{dom}(\Delta|_A \circ
\boldsymbol{\mathfrak{i}})$ from Lemma A.1. -/
theorem inFormalDomain_restrict_iff (w : X → X → ℝ) (A : Set X) (v : A → ℝ) :
    InFormalDomain (fun x y : A ↦ w x y) v ↔ InRestrictedDomain w A (extendByZero A v) := by
  rw [inFormalDomain_iff, inRestrictedDomain_iff]
  refine ⟨fun hv ↦ ⟨fun x hx ↦ extendByZero_of_notMem v hx, fun x ↦ ?_⟩, fun ⟨_, hv⟩ x ↦ ?_⟩
  · exact (hv x).congr fun y ↦ by simp
  · exact (hv x).congr fun y ↦ by simp

/-- Projection domain preservation $\boldsymbol{\pi}(\mathrm{dom}(\Delta|_A)) \subseteq
\mathrm{dom}(\Delta_{\mathrm{dir}})$ from Lemma A.1. -/
theorem inFormalDomain_restrictToSet {A : Set X} {u : X → ℝ} (hu : InRestrictedDomain w A u) :
    InFormalDomain (fun x y : A ↦ w x y) (restrictToSet A u) :=
  fun x ↦ hu.2 x

/-- Every function in $\mathrm{dom}(\Delta)$ vanishing outside $A$ belongs to
$\mathrm{dom}(\Delta|_A)$. -/
theorem inRestrictedDomain_of_inFormalDomain {A : Set X} {u : X → ℝ}
    (hu : InFormalDomain w u) (hzero : ∀ x ∉ A, u x = 0) :
    InRestrictedDomain w A u :=
  ⟨hzero, fun x ↦ (hu x).comp_injective Subtype.val_injective⟩

/-- The Dirichlet subgraph Laplacian $\Delta_{\mathrm{dir}}$ associated with $A \subseteq X$ on
$G = (X, w, \kappa, \mu)$. -/
noncomputable def dirichletSchrodinger (w : X → X → ℝ) (κ μ : X → ℝ) (A : Set X)
    (v : A → ℝ) (x : A) : ℝ :=
  weightedSchrodinger (fun a b : A ↦ w a b) (dirichletKilling w κ A) (fun a : A ↦ μ a) v x

lemma dirichletSchrodinger_def (w : X → X → ℝ) (κ μ : X → ℝ) (A : Set X) (v : A → ℝ) (x : A) :
    dirichletSchrodinger w κ μ A v x =
      weightedSchrodinger (fun a b : A ↦ w a b) (dirichletKilling w κ A) (fun a : A ↦ μ a) v x :=
  rfl

/-- **Lemma A.1, Diagram $D_1$** (`\label{lem:A1}`): for every
$v \in \mathrm{dom}(\Delta_{\mathrm{dir}})$ and $x \in A$,
$(\Delta_{\mathrm{dir}} v)(x) = (\Delta \boldsymbol{\mathfrak{i}} v)(x)$. -/
theorem dirichletSchrodinger_extendByZero_eq (hw : IsGraphWeight w) {A : Set X} {v : A → ℝ}
    (hv : InFormalDomain (fun a b : A ↦ w a b) v) (x : A) :
    dirichletSchrodinger w κ μ A v x = weightedSchrodinger w κ μ (extendByZero A v) x := by
  classical
  have hsum_ext : Summable (fun y : X ↦ w x y * (extendByZero A v x - extendByZero A v y)) := by
    have h1 : Summable (fun y : X ↦ w x y * |extendByZero A v y|) := by
      rw [← summable_subtype_and_compl (s := A)]
      refine ⟨(hv x).congr fun y ↦ by simp, ?_⟩
      refine summable_zero.congr fun y ↦ ?_
      simp [extendByZero_of_notMem v y.2]
    have hmul : Summable (fun y : X ↦ w x y * extendByZero A v y) :=
      Summable.of_abs (h1.congr fun y ↦ by rw [abs_mul, abs_of_nonneg (hw.nonneg x y)])
    exact (((hw.summable x).mul_right (extendByZero A v x)).sub hmul).congr fun y ↦ by ring
  rw [dirichletSchrodinger_def, weightedSchrodinger_def, weightedSchrodinger_def]
  congr 1
  rw [formalSchrodinger_def, formalSchrodinger_def, formalLaplacian_def, formalLaplacian_def,
    ← hsum_ext.tsum_subtype_add_tsum_subtype_compl (s := A), extendByZero_coe]
  have hA : (∑' y : A, w x y * (v x - extendByZero A v y)) =
      ∑' y : A, w x y * (v x - v y) :=
    tsum_congr fun y ↦ by rw [extendByZero_coe]
  have hAc : (∑' y : ↑Aᶜ, w x y * (v x - extendByZero A v y)) =
      dirichletBoundaryWeight w A x * v x := by
    rw [dirichletBoundaryWeight_def, ← tsum_mul_right]
    exact tsum_congr fun y ↦ by rw [extendByZero_of_notMem v y.2, sub_zero]
  rw [hA, hAc, dirichletKilling_def]
  ring

/-- **Lemma A.1, Diagram $D_2$** (`\label{lem:A1}`): for every $u \in \mathrm{dom}(\Delta|_A)$ and
$x \in A$, $(\Delta_{\mathrm{dir}} \boldsymbol{\pi} u)(x) = (\Delta u)(x)$. -/
theorem dirichletSchrodinger_restrictToSet_eq (hw : IsGraphWeight w) {A : Set X} {u : X → ℝ}
    (hu : InRestrictedDomain w A u) (x : A) :
    dirichletSchrodinger w κ μ A (restrictToSet A u) x = weightedSchrodinger w κ μ u x := by
  have hv : InFormalDomain (fun a b : A ↦ w a b) (restrictToSet A u) :=
    inFormalDomain_restrictToSet hu
  rw [dirichletSchrodinger_extendByZero_eq hw hv x, extendByZero_restrictToSet_eq hu.1]

/-- **Lemma A.1, Domain Equality under Finite Exterior-Boundary Degree** (`\label{lem:A1}`): if
every vertex in $\mathbullet{\partial} A$ has only finitely many neighbors in $A$, then
$\mathrm{dom}(\Delta|_A) = \mathrm{dom}(\Delta) \cap
\{u \mid u \equiv 0 \text{ on } X \setminus A\}$. -/
theorem inRestrictedDomain_iff_inFormalDomain_of_finite {A : Set X}
    (hfin : ∀ x ∈ exteriorBoundary w A, {y ∈ A | w x y ≠ 0}.Finite) (u : X → ℝ) :
    InRestrictedDomain w A u ↔ InFormalDomain w u ∧ ∀ x ∉ A, u x = 0 := by
  refine ⟨fun ⟨hzero, hsum⟩ ↦ ⟨fun x ↦ ?_, hzero⟩,
    fun ⟨hu, hzero⟩ ↦ inRestrictedDomain_of_inFormalDomain hu hzero⟩
  by_cases hxA : x ∈ A
  · classical
    rw [← summable_subtype_and_compl (s := A)]
    refine ⟨hsum ⟨x, hxA⟩, summable_zero.congr fun y ↦ ?_⟩
    simp [hzero y y.2]
  · by_cases hxext : x ∈ exteriorBoundary w A
    · refine summable_of_ne_finset_zero (s := (hfin x hxext).toFinset) fun y hy ↦ ?_
      by_cases hyA : y ∈ A
      · have hw0 : w x y = 0 := by
          by_contra hne
          exact hy ((hfin x hxext).mem_toFinset.mpr ⟨hyA, hne⟩)
        rw [hw0, zero_mul]
      · rw [hzero y hyA, abs_zero, mul_zero]
    · refine summable_zero.congr fun y ↦ ?_
      by_cases hyA : y ∈ A
      · have hw0 : w x y = 0 := by
          by_contra hne
          exact hxext ⟨hxA, y, hyA, hne⟩
        rw [hw0, zero_mul]
      · rw [hzero y hyA, abs_zero, mul_zero]

end LemmaA1

/-! ### Lemmas A.4 and A.5: Exhaustions of Connected Infinite Graphs -/

section Exhaustions

variable {X : Type*}

/-- A sequence of vertex subsets $(X_n)_{n \in \mathbb{N}}$ is a finite exhaustion of $X$ if each
$X_n$ is finite, $X_n \subseteq X_{n + 1}$ for all $n$, and $\bigcup_{n = 0}^\infty X_n = X$. -/
def IsFiniteExhaustion (Xseq : ℕ → Set X) : Prop :=
  (∀ n, (Xseq n).Finite) ∧ Monotone Xseq ∧ (⋃ n, Xseq n) = Set.univ

lemma isFiniteExhaustion_def (Xseq : ℕ → Set X) :
    IsFiniteExhaustion Xseq =
      ((∀ n, (Xseq n).Finite) ∧ Monotone Xseq ∧ (⋃ n, Xseq n) = Set.univ) := rfl

@[simp, grind =]
lemma isFiniteExhaustion_iff (Xseq : ℕ → Set X) :
    IsFiniteExhaustion Xseq ↔
      (∀ n, (Xseq n).Finite) ∧ Monotone Xseq ∧ (⋃ n, Xseq n) = Set.univ := Iff.rfl

/-- Strict boundary progress condition from Lemmas A.5 and A.6: at every stage $n$, there exist
$x \in X_n$ and $y \in X_{n + 1} \setminus X_n$ with $w(x, y) > 0$. -/
def HasBoundaryProgress (w : X → X → ℝ) (Xseq : ℕ → Set X) : Prop :=
  ∀ n, ∃ x ∈ Xseq n, ∃ y ∈ Xseq (n + 1) \ Xseq n, 0 < w x y

lemma hasBoundaryProgress_def (w : X → X → ℝ) (Xseq : ℕ → Set X) :
    HasBoundaryProgress w Xseq =
      ∀ n, ∃ x ∈ Xseq n, ∃ y ∈ Xseq (n + 1) \ Xseq n, 0 < w x y := rfl

@[simp, grind =]
lemma hasBoundaryProgress_iff (w : X → X → ℝ) (Xseq : ℕ → Set X) :
    HasBoundaryProgress w Xseq ↔
      ∀ n, ∃ x ∈ Xseq n, ∃ y ∈ Xseq (n + 1) \ Xseq n, 0 < w x y := Iff.rfl

private lemma exists_edge_from_finite_to_compl {G : SimpleGraph X} (hconn : G.Connected)
    [Infinite X] {S : Finset X} (hS : S.Nonempty) :
    ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset S
  obtain ⟨p⟩ := hconn x₀ z
  have walk_step : ∀ {u v : X} (q : G.Walk u v), u ∈ S → v ∉ S →
      ∃ x ∈ S, ∃ y ∉ S, G.Adj x y := by
    intro u v q
    induction q with
    | nil => intro hu hv; exact (hv hu).elim
    | @cons a b c hadj rest ih =>
      intro ha hc
      by_cases hb : b ∈ S
      · exact ih hb hc
      · exact ⟨a, ha, b, hb, hadj⟩
  exact walk_step p hx₀ hz

/-- **Lemma A.4** (`\label{lem:chain1}`): every connected infinite countable weighted graph
$G = (X, w, \kappa, \mu)$ admits an exhaustion $(X_n)_{n \in \mathbb{N}}$ by finite, connected,
strictly increasing vertex subsets $X_n \subsetneq X_{n + 1}$ whose union is $X$ and which satisfy
the strict boundary progress condition $\{x \in X_n \mid \exists y \in X_{n + 1} \setminus X_n,\,
x \sim y\} \neq \emptyset$ for all $n \in \mathbb{N}$. -/
theorem exists_connected_finite_exhaustion [Countable X] [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected) :
    ∃ Xseq : ℕ → Set X,
      IsFiniteExhaustion Xseq ∧
      (∀ n, Xseq n ⊂ Xseq (n + 1)) ∧
      (∀ n, ((supportGraph w hw).induce (Xseq n)).Connected) ∧
      HasBoundaryProgress w Xseq := by
  classical
  let G := supportGraph w hw
  obtain ⟨e, he_surj⟩ := exists_surjective_nat X
  let Pack := {S : Finset X // S.Nonempty ∧ (G.induce (S : Set X)).Connected}
  have hex_mem : ∀ S : Finset X, S.Nonempty → ∃ n, ∃ u ∈ S, G.Adj u (e n) ∧ e n ∉ S := by
    intro S hS
    obtain ⟨u₀, hu₀, v₀, hv₀, hadj₀⟩ := exists_edge_from_finite_to_compl hconn hS
    obtain ⟨n₀, rfl⟩ := he_surj v₀
    exact ⟨n₀, u₀, hu₀, hadj₀, hv₀⟩
  let stepFn : Pack → Pack := fun ⟨S, hS, hSc⟩ ↦
    let hex := hex_mem S hS
    let m := Nat.find hex
    let S' := insert (e m) S
    Subtype.mk S' ⟨Finset.insert_nonempty _ _, by
      obtain ⟨u_m, hu_m, hadj_m, _⟩ := Nat.find_spec hex
      have reach_S : ∀ a b : (S' : Set X), (a : X) ∈ S → (b : X) ∈ S →
          (G.induce (S' : Set X)).Reachable a b := by
        intro a b ha hb
        obtain ⟨p⟩ := hSc ⟨a, ha⟩ ⟨b, hb⟩
        let hom : G.induce (S : Set X) →g G.induce (S' : Set X) :=
          { toFun z := ⟨z.1, Finset.mem_insert_of_mem z.2⟩
            map_rel' h := h }
        exact ⟨p.map hom⟩
      let u0 : (S' : Set X) := ⟨u_m, Finset.mem_insert_of_mem hu_m⟩
      have hreach0 : ∀ z : (S' : Set X), (G.induce (S' : Set X)).Reachable u0 z := fun z ↦ by
        rcases Finset.mem_insert.mp z.2 with hzeq | hzS
        · have hadj_ind : (G.induce (S' : Set X)).Adj u0 z := by
            change G.Adj u_m z.1
            rwa [hzeq]
          exact hadj_ind.reachable
        · exact reach_S u0 z hu_m hzS
      exact (G.induce (S' : Set X)).connected_iff_exists_forall_reachable.mpr ⟨u0, hreach0⟩⟩
  let P0 : Pack := Subtype.mk {e 0} ⟨Finset.singleton_nonempty _, by
    let v0 : (({e 0} : Finset X) : Set X) := ⟨e 0, Finset.mem_singleton_self _⟩
    refine (G.induce (({e 0} : Finset X) : Set X)).connected_iff_exists_forall_reachable.mpr
      ⟨v0, fun z ↦ ?_⟩
    have hz : z = v0 := by ext; exact Finset.mem_singleton.mp z.2
    rw [hz]⟩
  let chain : ℕ → Pack := fun n ↦ stepFn^[n] P0
  let Xseq : ℕ → Set X := fun n ↦ ((chain n).1 : Set X)
  have hstep_eq : ∀ n, chain (n + 1) = stepFn (chain n) := fun n ↦
    Function.iterate_succ_apply' stepFn n P0
  have hprog : ∀ n, ∃ x ∈ (chain n).1, ∃ m,
      G.Adj x (e m) ∧ e m ∉ (chain n).1 ∧ (chain (n + 1)).1 = insert (e m) (chain n).1 ∧
      ∀ k, (∃ u ∈ (chain n).1, G.Adj u (e k) ∧ e k ∉ (chain n).1) → m ≤ k := by
    intro n
    rw [hstep_eq n]
    rcases chain n with ⟨S, hS, hSc⟩
    dsimp only [stepFn]
    obtain ⟨u_m, hu_m, hadj_m, hnot_m⟩ := Nat.find_spec (hex_mem S hS)
    exact ⟨u_m, hu_m, Nat.find (hex_mem S hS), hadj_m, hnot_m, rfl,
      fun k hk ↦ Nat.find_min' (hex_mem S hS) hk⟩
  have hmono_fin : Monotone (fun n ↦ (chain n).1) :=
    monotone_nat_of_le_succ fun n ↦ by
      obtain ⟨_, _, m, _, _, hins, _⟩ := hprog n
      rw [hins]
      exact Finset.subset_insert _ _
  have hmono : Monotone Xseq := fun a b hab ↦ Finset.coe_subset.mpr (hmono_fin hab)
  have hssub : ∀ n, Xseq n ⊂ Xseq (n + 1) := fun n ↦ by
    obtain ⟨_, _, m, _, hnot, hins, _⟩ := hprog n
    refine Set.ssubset_iff_subset_ne.mpr ⟨hmono (Nat.le_succ n), fun heq ↦ hnot ?_⟩
    have hmem : e m ∈ Xseq (n + 1) := by change e m ∈ (chain (n + 1)).1; rw [hins]; simp
    rwa [← heq] at hmem
  have hbnd : HasBoundaryProgress w Xseq := fun n ↦ by
    obtain ⟨x, hx, m, hadj, hnot, hins, _⟩ := hprog n
    refine ⟨x, hx, e m, ⟨?_, hnot⟩, hadj⟩
    change e m ∈ (chain (n + 1)).1
    rw [hins]; simp
  have hunion : (⋃ n, Xseq n) = Set.univ := by
    -- If some neighbor of S_{n_0} is e k, then at each step n ≥ n_0 until e k enters S_n,
    -- the chosen index m_n ≤ k is distinct across steps (since e m_n is newly added to S),
    -- so e k must enter within at most k + 1 steps!
    have neighbor_enters : ∀ n₀ u k, u ∈ (chain n₀).1 → G.Adj u (e k) →
        ∃ n, e k ∈ (chain n).1 := by
      intro n₀ u k hu hadj
      by_contra hnever
      push Not at hnever
      let f : Fin (k + 2) → ℕ := fun i ↦ (hprog (n₀ + i)).choose_spec.2.choose
      have hf_le : ∀ i : Fin (k + 2), f i ≤ k := fun i ↦ by
        have hspec := (hprog (n₀ + i)).choose_spec.2.choose_spec
        exact hspec.2.2.2 k ⟨u, hmono_fin (Nat.le_add_right n₀ i) hu, hadj, hnever (n₀ + i)⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        by_contra hne
        wlog hlt : i < j generalizing i j
        · exact this hij.symm (Ne.symm hne) ( lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne) )
        have hspec_i := (hprog (n₀ + i)).choose_spec.2.choose_spec
        have hspec_j := (hprog (n₀ + j)).choose_spec.2.choose_spec
        have hmem_succ : e (f i) ∈ (chain (n₀ + i + 1)).1 := by
          rw [hspec_i.2.2.1]; exact Finset.mem_insert_self _ _
        have hle_idx : n₀ + i + 1 ≤ n₀ + j := by omega
        have hmem_j : e (f j) ∈ (chain (n₀ + j)).1 := by
          rw [← hij]
          exact hmono_fin hle_idx hmem_succ
        exact hspec_j.2.1 hmem_j
      let f' : Fin (k + 2) → Fin (k + 1) := fun i ↦ ⟨f i, Nat.lt_succ_of_le (hf_le i)⟩
      have hf'_inj : Function.Injective f' := fun i j h ↦ hf_inj (Fin.ext_iff.mp h)
      have hcard := Fintype.card_le_of_injective f' hf'_inj
      simp only [Fintype.card_fin] at hcard
      omega
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨p⟩ := hconn (e 0) z
    have walk_mem : ∀ {a b : X} (q : G.Walk a b), (∃ n, a ∈ (chain n).1) →
        ∃ n, b ∈ (chain n).1 := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons u v c hadj rest ih =>
        rintro ⟨n₀, hu⟩
        obtain ⟨k, hek⟩ := he_surj v
        rw [← hek] at hadj
        obtain ⟨n₁, hv⟩ := neighbor_enters n₀ u k hu hadj
        rw [hek] at hv
        exact ih ⟨n₁, hv⟩
    exact walk_mem p ⟨0, Finset.mem_singleton_self (e 0)⟩
  refine ⟨Xseq, ⟨fun n ↦ (chain n).1.finite_toSet, hmono, hunion⟩, hssub,
    fun n ↦ (chain n).2.2, hbnd⟩

/-- **Lemma A.5** (`\label{lem:chain2}`): if $G = (X, w, \kappa, \mu)$ is connected, infinite, and
locally finite, then the metric balls $X_n = B_n(x_0) = \{x \in X \mid d(x, x_0) \le n\}$ around any
base vertex $x_0 \in X$ form an exhaustion by finite, connected subsets satisfying
$\mathring{X}_n \subsetneq \mathring{X}_{n + 1}$, $X_n \subsetneq X_{n + 1}$,
$\bigcup_{n = 0}^\infty \mathring{X}_n = X$, and the strict boundary progress condition. -/
theorem exists_locallyFinite_ball_exhaustion [Infinite X]
    {w : X → X → ℝ} (hw : IsGraphWeight w) (hconn : (supportGraph w hw).Connected)
    (hloc : (supportGraph w hw).LocallyFinite) (x₀ : X) :
    ∃ Xseq : ℕ → Set X,
      Xseq 0 = {x₀} ∧
      IsFiniteExhaustion Xseq ∧
      (∀ n, Xseq n ⊂ Xseq (n + 1)) ∧
      (∀ n, vertexInterior w (Xseq n) ⊂ vertexInterior w (Xseq (n + 1))) ∧
      (⋃ n, vertexInterior w (Xseq n)) = Set.univ ∧
      (∀ n, ((supportGraph w hw).induce (Xseq n)).Connected) ∧
      HasBoundaryProgress w Xseq := by
  classical
  let G := supportGraph w hw
  let nbr : X → Finset X := fun x ↦ @SimpleGraph.neighborFinset X G x (hloc x)
  have mem_nbr : ∀ x y, y ∈ nbr x ↔ G.Adj x y := fun x y ↦
    @SimpleGraph.mem_neighborFinset X G x (hloc x) y
  let Bfin : ℕ → Finset X := fun n ↦ Nat.rec {x₀} (fun _ S ↦ S ∪ S.biUnion nbr) n
  let Xseq : ℕ → Set X := fun n ↦ {x | x ∈ Bfin n}
  have hB0 : Bfin 0 = {x₀} := rfl
  have hBsucc : ∀ n, Bfin (n + 1) = Bfin n ∪ (Bfin n).biUnion nbr := fun _ ↦ rfl
  have hB_nonempty : ∀ n, (Bfin n).Nonempty := by
    intro n
    induction n with
    | zero => exact Finset.singleton_nonempty x₀
    | succ n ih => rw [hBsucc]; exact ih.mono Finset.subset_union_left
  have hB_dist : ∀ n x, x ∈ Bfin n ↔ G.dist x₀ x ≤ n := by
    intro n
    induction n with
    | zero =>
      intro x
      rw [hB0, Finset.mem_singleton, Nat.le_zero, hconn.dist_eq_zero_iff, eq_comm]
    | succ n ih =>
      intro x
      rw [hBsucc, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro (hx | ⟨y, hy, hadj⟩)
        · exact (ih x).mp hx |>.trans (Nat.le_succ n)
        · have hy_le : G.dist x₀ y ≤ n := (ih y).mp hy
          have htri : G.dist x₀ x ≤ G.dist x₀ y + G.dist y x :=
            hconn.dist_triangle (u := x₀) (v := y) (w := x)
          have hadj' : G.Adj y x := (mem_nbr y x).mp hadj
          have hd1 : G.dist y x = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj'
          omega
      · intro hle
        rcases Nat.of_le_succ hle with hle_n | heq
        · exact Or.inl ((ih x).mpr hle_n)
        · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ x
          have hnil : ¬ p.Nil := by
            intro hn
            rw [SimpleGraph.Walk.length_eq_zero_iff.mpr hn] at hp
            change 0 = G.dist x₀ x at hp
            omega
          let y := p.penultimate
          have hadj_yx : G.Adj y x := p.adj_penultimate hnil
          let q : G.Walk x₀ y := p.dropLast
          have hq_len : q.length + 1 = p.length := SimpleGraph.Walk.length_dropLast_add_one hnil
          have hy_dist : G.dist x₀ y ≤ n := by
            have hd : G.dist x₀ y ≤ q.length := SimpleGraph.dist_le q
            change p.length = G.dist x₀ x at hp
            omega
          exact Or.inr ⟨y, (ih y).mpr hy_dist, (mem_nbr y x).mpr hadj_yx⟩
  have hmono_fin : Monotone Bfin := monotone_nat_of_le_succ fun n ↦ by
    rw [hBsucc]; exact Finset.subset_union_left
  have hmono : Monotone Xseq := fun a b hab ↦ Finset.coe_subset.mpr (hmono_fin hab)
  have hbnd : HasBoundaryProgress w Xseq := fun n ↦ by
    obtain ⟨x, hx, y, hy_not, hadj⟩ := exists_edge_from_finite_to_compl hconn (hB_nonempty n)
    refine ⟨x, hx, y, ⟨?_, hy_not⟩, hadj⟩
    change y ∈ Bfin (n + 1)
    rw [hBsucc, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨x, hx, (mem_nbr x y).mpr hadj⟩
  have hssub : ∀ n, Xseq n ⊂ Xseq (n + 1) := fun n ↦ by
    obtain ⟨_, _, y, ⟨hy1, hy0⟩, _⟩ := hbnd n
    exact Set.ssubset_iff_subset_ne.mpr ⟨hmono (Nat.le_succ n), fun h ↦ hy0 (h ▸ hy1)⟩
  have hsub_int : ∀ n, Xseq n ⊆ vertexInterior w (Xseq (n + 1)) := by
    intro n x hx
    refine ⟨hmono (Nat.le_succ n) hx, fun y hy_not ↦ ?_⟩
    by_contra hne
    have hpos : 0 < w x y := lt_of_le_of_ne (hw.nonneg x y) (Ne.symm hne)
    have hadj : G.Adj x y := hpos
    have hy_in : y ∈ Bfin (n + 1) := by
      rw [hBsucc, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨x, hx, (mem_nbr x y).mpr hadj⟩
    exact hy_not hy_in
  have hint_ssub : ∀ n, vertexInterior w (Xseq n) ⊂ vertexInterior w (Xseq (n + 1)) := by
    intro n
    have hle : vertexInterior w (Xseq n) ⊆ vertexInterior w (Xseq (n + 1)) :=
      vertexInterior_mono w (hmono (Nat.le_succ n))
    obtain ⟨x, hx, y, ⟨_, hy_not⟩, hadj⟩ := hbnd n
    have hx_not_int : x ∉ vertexInterior w (Xseq n) := fun hint ↦
      hadj.ne' (hint.2 y hy_not)
    have hx_in_next : x ∈ vertexInterior w (Xseq (n + 1)) := hsub_int n hx
    exact Set.ssubset_iff_subset_ne.mpr ⟨hle, fun heq ↦ hx_not_int (heq ▸ hx_in_next)⟩
  have hunion_int : (⋃ n, vertexInterior w (Xseq n)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨G.dist x₀ x + 1, hsub_int (G.dist x₀ x) ?_⟩
    change x ∈ Bfin (G.dist x₀ x)
    exact (hB_dist _ _).mpr le_rfl
  have hunion : (⋃ n, Xseq n) = Set.univ := by
    refine Set.Subset.antisymm (Set.subset_univ _) ?_
    rw [← hunion_int]
    exact Set.iUnion_mono fun n ↦ vertexInterior_subset w (Xseq n)
  have hconn_n : ∀ n, (G.induce (Xseq n)).Connected := by
    intro n
    induction n with
    | zero =>
      let u0 : Xseq 0 := ⟨x₀, by simp [Xseq, hB0]⟩
      refine (G.induce (Xseq 0)).connected_iff_exists_forall_reachable.mpr ⟨u0, fun z ↦ ?_⟩
      have hz : z = u0 := by
        ext
        have hz0 : (z : X) ∈ Bfin 0 := z.2
        rw [hB0, Finset.mem_singleton] at hz0
        exact hz0
      rw [hz]
    | succ n ih =>
      have reach_prev : ∀ a b : Xseq (n + 1), (a : X) ∈ Bfin n → (b : X) ∈ Bfin n →
          (G.induce (Xseq (n + 1))).Reachable a b := by
        intro a b ha hb
        obtain ⟨p⟩ := ih ⟨a, ha⟩ ⟨b, hb⟩
        let hom : G.induce (Xseq n) →g G.induce (Xseq (n + 1)) :=
          { toFun z := ⟨z.1, hmono (Nat.le_succ n) z.2⟩
            map_rel' h := h }
        exact ⟨p.map hom⟩
      have hx₀_n : x₀ ∈ Bfin n := hmono_fin (Nat.zero_le n) (by simp [hB0])
      let u₀ : Xseq (n + 1) := ⟨x₀, hmono (Nat.le_succ n) hx₀_n⟩
      refine (G.induce (Xseq (n + 1))).connected_iff_exists_forall_reachable.mpr ⟨u₀, fun z ↦ ?_⟩
      have hz_mem : (z : X) ∈ Bfin (n + 1) := z.2
      rw [hBsucc, Finset.mem_union, Finset.mem_biUnion] at hz_mem
      rcases hz_mem with hzn | ⟨y, hy, hadj⟩
      · exact reach_prev u₀ z hx₀_n hzn
      · let y' : Xseq (n + 1) := ⟨y, hmono (Nat.le_succ n) hy⟩
        have hadj_ind : (G.induce (Xseq (n + 1))).Adj y' z := (mem_nbr y z).mp hadj
        exact (reach_prev u₀ y' hx₀_n hy).trans hadj_ind.reachable
  exact ⟨Xseq, by simp [Xseq, hB0], ⟨fun n ↦ (Bfin n).finite_toSet, hmono, hunion⟩,
    hssub, hint_ssub, hunion_int, hconn_n, hbnd⟩

end Exhaustions

/-! ### Nonlinear GPME Operator $\mathcal{L} = \Delta \Phi$ and Approximations $\mathcal{L}_n$ -/

section GPMEOperators

variable {X : Type*} {w : X → X → ℝ} {κ μ : X → ℝ} {hμ : ∀ x, 0 < μ x}

/-- Maximal $\ell^1(X, \mu)$ domain $\mathrm{dom}(\mathcal{L}) = \{u \in \ell^1(X, \mu) \mid
\Phi u \in \mathrm{dom}(\Delta),\ \Delta \Phi u \in \ell^1(X, \mu)\}$ of the nonlinear GPME
operator $\mathcal{L} = \Delta \Phi$. -/
def InGpmeDomain (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (u : WeightedLp μ hμ 1) : Prop :=
  InFormalDomain w (nemytskii φ u) ∧
    MemWeightedLp μ 1 (weightedSchrodinger w κ μ (nemytskii φ u))

lemma inGpmeDomain_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (u : WeightedLp μ hμ 1) :
    InGpmeDomain w κ μ hμ φ u =
      (InFormalDomain w (nemytskii φ u) ∧
        MemWeightedLp μ 1 (weightedSchrodinger w κ μ (nemytskii φ u))) := rfl

@[grind =]
lemma inGpmeDomain_iff (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (u : WeightedLp μ hμ 1) :
    InGpmeDomain w κ μ hμ φ u ↔
      InFormalDomain w (nemytskii φ u) ∧
        MemWeightedLp μ 1 (weightedSchrodinger w κ μ (nemytskii φ u)) := Iff.rfl

lemma inGpmeDomain_zero (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) {φ : ℝ → ℝ}
    (hφ0 : φ 0 = 0) :
    InGpmeDomain w κ μ hμ φ 0 := by
  have hz : nemytskii φ (⇑(0 : WeightedLp μ hμ 1)) = 0 := by
    ext x; simp [hφ0]
  rw [inGpmeDomain_iff, hz]
  exact ⟨inFormalDomain_zero, by
    have h0 : weightedSchrodinger w κ μ 0 = 0 := funext (weightedSchrodinger_zero w κ μ)
    rw [h0]
    exact memWeightedLp_zero μ 1⟩

/-- Totalized action of the GPME operator $\mathcal{L} u = \Delta \Phi u$ in $\ell^1(X, \mu)$
(returning $\Delta \Phi u$ when $u \in \mathrm{dom}(\mathcal{L})$ and $0$ otherwise), paired with
explicit domain restriction `gpmePartialOp` via `AccretiveOperator.ofPartFun`. -/
noncomputable def gpmeOp (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (u : WeightedLp μ hμ 1) : WeightedLp μ hμ 1 := by
  classical
  exact if hu : InGpmeDomain w κ μ hμ φ u then
    WeightedLp.ofMem hμ (weightedSchrodinger w κ μ (nemytskii φ u)) hu.2
  else 0

lemma gpmeOp_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (u : WeightedLp μ hμ 1) :
    gpmeOp w κ μ hμ φ u = by
      classical
      exact if hu : InGpmeDomain w κ μ hμ φ u then
        WeightedLp.ofMem hμ (weightedSchrodinger w κ μ (nemytskii φ u)) hu.2
      else 0 := rfl

@[grind =]
lemma gpmeOp_apply_of_mem {φ : ℝ → ℝ} {u : WeightedLp μ hμ 1}
    (hu : InGpmeDomain w κ μ hμ φ u) (x : X) :
    gpmeOp w κ μ hμ φ u x = weightedSchrodinger w κ μ (nemytskii φ u) x := by
  classical
  rw [gpmeOp_def, dite_eq_left hu, WeightedLp.coe_ofMem]

@[simp]
lemma gpmeOp_zero {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) :
    gpmeOp w κ μ hμ φ 0 = 0 := by
  ext x
  rw [gpmeOp_apply_of_mem (inGpmeDomain_zero w κ μ hμ hφ0)]
  have hz : nemytskii φ (⇑(0 : WeightedLp μ hμ 1)) = 0 := by ext y; simp [hφ0]
  rw [hz, weightedSchrodinger_zero, WeightedLp.zero_apply]

/-- Restriction $\mathcal{L}|_\Omega$ of the GPME operator to a subset
$\Omega \subseteq \mathrm{dom}(\mathcal{L})$ as a canonical partial operator
`AccretiveOperator.ofPartFun Ω (gpmeOp w κ μ hμ φ)` on $\ell^1(X, \mu)$ (`lines 306–308`,
`432–435`). -/
noncomputable def gpmePartialOp (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (Ω : Set (WeightedLp μ hμ 1)) : WeightedLp μ hμ 1 → Set (WeightedLp μ hμ 1) :=
  AccretiveOperator.ofPartFun Ω (gpmeOp w κ μ hμ φ)

lemma gpmePartialOp_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    (Ω : Set (WeightedLp μ hμ 1)) :
    gpmePartialOp w κ μ hμ φ Ω = AccretiveOperator.ofPartFun Ω (gpmeOp w κ μ hμ φ) := rfl

@[simp, grind =]
lemma mem_gpmePartialOp_iff {φ : ℝ → ℝ} {Ω : Set (WeightedLp μ hμ 1)}
    {u z : WeightedLp μ hμ 1} :
    z ∈ gpmePartialOp w κ μ hμ φ Ω u ↔ u ∈ Ω ∧ z = gpmeOp w κ μ hμ φ u :=
  AccretiveOperator.mem_ofPartFun_iff

/-- Pointwise approximating operator $(\mathcal{L}_{A} u)(x) =
(\boldsymbol{\mathfrak{i}}_A \Delta_{\mathrm{dir}, A} \Phi \boldsymbol{\pi}_A u)(x)$ associated with
a finite vertex set $A \subseteq X$ (Definition B.1, `\label{def:Lmin}`). -/
noncomputable def approxGpmeRaw (w : X → X → ℝ) (κ μ : X → ℝ) (φ : ℝ → ℝ) (A : Set X)
    (u : X → ℝ) : X → ℝ :=
  extendByZero A (dirichletSchrodinger w κ μ A (nemytskii φ (restrictToSet A u)))

lemma approxGpmeRaw_def (w : X → X → ℝ) (κ μ : X → ℝ) (φ : ℝ → ℝ) (A : Set X) (u : X → ℝ) :
    approxGpmeRaw w κ μ φ A u =
      extendByZero A (dirichletSchrodinger w κ μ A (nemytskii φ (restrictToSet A u))) := rfl

@[simp, grind =]
lemma approxGpmeRaw_of_mem (w : X → X → ℝ) (κ μ : X → ℝ) (φ : ℝ → ℝ) {A : Set X}
    (u : X → ℝ) {x : X} (hx : x ∈ A) :
    approxGpmeRaw w κ μ φ A u x =
      dirichletSchrodinger w κ μ A (nemytskii φ (restrictToSet A u)) ⟨x, hx⟩ := by
  rw [approxGpmeRaw_def, extendByZero_of_mem _ hx]

@[simp, grind =]
lemma approxGpmeRaw_of_notMem (w : X → X → ℝ) (κ μ : X → ℝ) (φ : ℝ → ℝ) {A : Set X}
    (u : X → ℝ) {x : X} (hx : x ∉ A) :
    approxGpmeRaw w κ μ φ A u x = 0 := by
  rw [approxGpmeRaw_def, extendByZero_of_notMem _ hx]

/-- Bundled $\ell^1(X, \mu)$-valued approximating operator
$\mathcal{L}_n u = \boldsymbol{\mathfrak{i}}_{n, \infty} \Delta_{\mathrm{dir}, n} \Phi
\boldsymbol{\pi}_n u$ on a finite exhaustion stage $X_n$ (Definition B.1, `\label{def:Lmin}`). -/
noncomputable def approxGpmeOp (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    {A : Set X} (hA : A.Finite) (u : WeightedLp μ hμ 1) : WeightedLp μ hμ 1 :=
  extendByZeroWeightedLp hμ 1 hA (dirichletSchrodinger w κ μ A (nemytskii φ (restrictToSet A u)))

lemma approxGpmeOp_def (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    {A : Set X} (hA : A.Finite) (u : WeightedLp μ hμ 1) :
    approxGpmeOp w κ μ hμ φ hA u =
      extendByZeroWeightedLp hμ 1 hA
        (dirichletSchrodinger w κ μ A (nemytskii φ (restrictToSet A u))) := rfl

@[simp, grind =]
lemma approxGpmeOp_apply (w : X → X → ℝ) (κ μ : X → ℝ) (hμ : ∀ x, 0 < μ x) (φ : ℝ → ℝ)
    {A : Set X} (hA : A.Finite) (u : WeightedLp μ hμ 1) (x : X) :
    approxGpmeOp w κ μ hμ φ hA u x = approxGpmeRaw w κ μ φ A u x := by
  rw [approxGpmeOp_def, coe_extendByZeroWeightedLp, approxGpmeRaw_def]

end GPMEOperators

end Papers.arxiv_2112_01733.GPME
