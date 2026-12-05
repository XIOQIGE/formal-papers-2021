module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski, Yair Censor, "On
   Componental Operators in Hilbert Space", arXiv:2111.02830, https://arxiv.org/abs/2111.02830.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Andrzej Cegielski and Yair Censor,
"On Componental Operators in Hilbert Space", arXiv:2111.02830 (v2),
https://arxiv.org/abs/2111.02830. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2111_02830.Defs

/-!
# Componental Operators in Hilbert Space: Componental Contractions

Componental contraction theory and the componental Banach fixed-point principle on `PiLp 2 H` for
Cegielski and Censor, *On Componental Operators in Hilbert Space* (`arXiv:2111.02830v2`,
Subsection 2.3):

- **Componental and componentwise contractions**: `IsCompContractionWith`, `IsCompContraction`,
  `IsCWContractionWith`, and `IsCWContraction`, together with componental nonexpansiveness, induced
  coordinate contractions `IsCompContractionWith.contractingWith_componentOp`, diagonal operator
  characterizations, and coordinate iterate decoupling `IsCompContractionWith.iterate_coord_eq`.
- **Global contraction from componentwise contraction and separation**: maximum-constant global
  contractivity `IsCWContractionWith.contractingWith_sup` and
  `IsCWContraction.exists_contractingWith`, paired with the planar counterexample `halfSwapPlaneOp`
  showing that a global contraction need not be a componental contraction in any coordinate.
- **Componental Banach fixed-point principle**: canonical fixed coordinate
  `IsCompContractionWith.compFixedCoord` requiring completeness only on the $j$-th factor `H j`,
  nonemptiness and coordinate uniqueness of `compFixedPoints`, convergence of $j$-th Picard
  iterates, *a priori* and *a posteriori* error estimates, geometric convergence rates, and the
  combined four-part principle `IsCompContractionWith.banach_fixedPoint`.
- **Non-contractive componental contraction witnesses**: the planar operator `affineExpandPlaneOp`
  on `EuclideanSpace ℝ (Fin 2)` and the infinite-dimensional Hilbert-space operator
  `l2CompContractionOp` on `PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)`.

## Main declarations

Unless prefixed otherwise, declarations live in namespace `Papers.arxiv_2111_02830`:

- `IsCompContractionWith`, `IsCompContraction`, `IsCWContractionWith`, `IsCWContraction`
- `IsCompContractionWith.mono`, `IsCompContractionWith.nonneg`, `IsCompContractionWith.lt_one`,
  `IsCompContractionWith.isCompNonexpansive`, `IsCompContraction.isCompNonexpansive`,
  `IsCWContractionWith.isCWNonexpansive`, `IsCWContraction.isCWNonexpansive`,
  `IsCompContractionWith.contractingWith_componentOp`,
  `IsCompNonexpansive.iterate_coord_eq`, `IsCompContractionWith.iterate_coord_eq`,
  `isCompContractionWith_diagOp_iff`, `isCWContractionWith_diagOp_iff`
- `IsCWContractionWith.sup_nonneg`, `IsCWContractionWith.sup_lt_one`,
  `IsCWContractionWith.sup_mem_Ico`, `IsCWContractionWith.norm_sub_le_sup`,
  `IsCWContractionWith.contractingWith_sup`, `IsCWContraction.exists_contractingWith`
- `halfSwapPlaneOp`, `norm_halfSwapPlaneOp_sub`, `contractingWith_halfSwapPlaneOp`,
  `not_exists_halfSwapPlaneOp_zero_le_one_five`, `not_isCompContraction_zero_halfSwapPlaneOp`,
  `not_isCWContraction_halfSwapPlaneOp`
- `IsCompContractionWith.coord_eq_of_mem_compFixedPoints`,
  `IsCompContractionWith.compFixedCoord`, `IsCompContractionWith.componentOp_compFixedCoord`,
  `IsCompContractionWith.mem_compFixedPoints_iff_coord_eq`,
  `IsCompContractionWith.singleLp_compFixedCoord_mem_compFixedPoints`,
  `IsCompContractionWith.nonempty_compFixedPoints`,
  `IsCompContractionWith.tendsto_iterate_coord`, `IsCompContractionWith.tendsto_picard_coord`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_apriori`,
  `IsCompContractionWith.norm_picard_coord_sub_le_apriori`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_aposteriori`,
  `IsCompContractionWith.norm_picard_coord_sub_le_aposteriori`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_step`,
  `IsCompContractionWith.norm_picard_coord_sub_le_step`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_pow`,
  `IsCompContractionWith.norm_picard_coord_sub_le_pow`,
  `IsCompContractionWith.banach_fixedPoint`
- `affineExpandPlaneOp`, `abs_affineExpandPlaneOp_zero_sub`,
  `isCompContractionWith_zero_affineExpandPlaneOp`, `compFixedCoord_zero_affineExpandPlaneOp`,
  `tendsto_iterate_zero_affineExpandPlaneOp`, `norm_affineExpandPlaneOp_sub_sq`,
  `not_exists_affineExpandPlaneOp_sq_le`, `not_exists_norm_affineExpandPlaneOp_sub_le`,
  `not_contractingWith_affineExpandPlaneOp`, `not_isCompContraction_one_affineExpandPlaneOp`
- `l2CompContractionOp`, `not_finiteDimensional_piLp_l2`,
  `isCompContractionWith_zero_l2CompContractionOp`,
  `not_exists_lipschitzWith_lt_one_l2CompContractionOp`,
  `not_contractingWith_l2CompContractionOp`, `compFixedCoord_zero_l2CompContractionOp`,
  `tendsto_iterate_zero_l2CompContractionOp`, `norm_iterate_zero_l2CompContractionOp_le_pow`,
  `norm_iterate_zero_l2CompContractionOp_le_apriori`

## Source correspondence

- ``, Definition 21 and remarks (lines 821–846):
  `IsCompContractionWith`, `IsCompContraction`, `IsCWContractionWith`, `IsCWContraction`,
  `IsCompContractionWith.isCompNonexpansive`, `IsCWContraction.isCWNonexpansive`,
  `IsCompContractionWith.contractingWith_componentOp`, `IsCompContractionWith.iterate_coord_eq`,
  `IsCWContractionWith.sup_mem_Ico`, `IsCWContractionWith.norm_sub_le_sup`,
  `IsCWContractionWith.contractingWith_sup`, `IsCWContraction.exists_contractingWith`,
  `halfSwapPlaneOp`, `norm_halfSwapPlaneOp_sub`, `contractingWith_halfSwapPlaneOp`,
  `not_exists_halfSwapPlaneOp_zero_le_one_five`, `not_isCompContraction_zero_halfSwapPlaneOp`,
  `not_isCWContraction_halfSwapPlaneOp`.
- ``: `IsCompContractionWith.compFixedCoord`,
  `IsCompContractionWith.componentOp_compFixedCoord`,
  `IsCompContractionWith.mem_compFixedPoints_iff_coord_eq`,
  `IsCompContractionWith.nonempty_compFixedPoints`,
  `IsCompContractionWith.coord_eq_of_mem_compFixedPoints`,
  `IsCompContractionWith.tendsto_iterate_coord`, `IsCompContractionWith.tendsto_picard_coord`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_apriori`,
  `IsCompContractionWith.norm_picard_coord_sub_le_apriori`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_aposteriori`,
  `IsCompContractionWith.norm_picard_coord_sub_le_aposteriori`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_step`,
  `IsCompContractionWith.norm_picard_coord_sub_le_step`,
  `IsCompContractionWith.norm_iterate_coord_sub_le_pow`,
  `IsCompContractionWith.norm_picard_coord_sub_le_pow`,
  `IsCompContractionWith.banach_fixedPoint`.
- Example 23 after `` (lines 909–961): `affineExpandPlaneOp`,
  `abs_affineExpandPlaneOp_zero_sub`, `isCompContractionWith_zero_affineExpandPlaneOp`,
  `compFixedCoord_zero_affineExpandPlaneOp`, `tendsto_iterate_zero_affineExpandPlaneOp`,
  `norm_affineExpandPlaneOp_sub_sq`, `not_exists_affineExpandPlaneOp_sq_le`,
  `not_exists_norm_affineExpandPlaneOp_sub_le`, `not_contractingWith_affineExpandPlaneOp`,
  `not_isCompContraction_one_affineExpandPlaneOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_02830

open Filter Function MonotoneOperator Set Topology WithLp
open scoped NNReal

/-! ### Componental and Componentwise Contractions -/

section ComponentalContractions

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is an *$(\alpha, j)$-contraction* if
$\alpha \in [0, 1)$ and $\|(T(x))_j - (T(y))_j\|_j \le \alpha \|x_j - y_j\|_j$ for all
$x, y \in \mathcal{H}$. -/
def IsCompContractionWith (α : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  α ∈ Set.Ico 0 1 ∧ ∀ x y, ‖T x j - T y j‖ ≤ α * ‖x j - y j‖
theorem isCompContractionWith_def (α : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompContractionWith α j T =
      (α ∈ Set.Ico 0 1 ∧ ∀ x y, ‖T x j - T y j‖ ≤ α * ‖x j - y j‖) := rfl
@[simp, grind =] theorem isCompContractionWith_iff {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompContractionWith α j T ↔
      α ∈ Set.Ico 0 1 ∧ ∀ x y, ‖T x j - T y j‖ ≤ α * ‖x j - y j‖ := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is a *$j$-contraction* ($j$-CONT) if it is an
$(\alpha, j)$-contraction for some $\alpha \in [0, 1)$. -/
def IsCompContraction (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∃ α, IsCompContractionWith α j T
theorem isCompContraction_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompContraction j T = ∃ α, IsCompContractionWith α j T := rfl
@[simp, grind =] theorem isCompContraction_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompContraction j T ↔ ∃ α, IsCompContractionWith α j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is a *componentwise contraction with coordinate
constants $\alpha : J \to \mathbb{R}$* if it is an $(\alpha_j, j)$-contraction for every
$j \in J$. -/
def IsCWContractionWith (α : J → ℝ) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompContractionWith (α j) j T
theorem isCWContractionWith_def (α : J → ℝ) (T : PiLp 2 H → PiLp 2 H) :
    IsCWContractionWith α T = ∀ j, IsCompContractionWith (α j) j T := rfl
@[simp, grind =] theorem isCWContractionWith_iff {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H} :
    IsCWContractionWith α T ↔ ∀ j, IsCompContractionWith (α j) j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is a *componentwise contraction* (CW-CONT) if it
is a $j$-contraction for every $j \in J$. -/
def IsCWContraction (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompContraction j T
theorem isCWContraction_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWContraction T = ∀ j, IsCompContraction j T := rfl
@[simp, grind =] theorem isCWContraction_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWContraction T ↔ ∀ j, IsCompContraction j T := Iff.rfl

/-- Parameter monotonicity for $(\alpha, j)$-contractions on $[0, 1)$. -/
theorem IsCompContractionWith.mono {α₁ α₂ : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α₁ j T) (h12 : α₁ ≤ α₂) (h2 : α₂ < 1) :
    IsCompContractionWith α₂ j T :=
  ⟨⟨hT.1.1.trans h12, h2⟩, fun x y ↦
    (hT.2 x y).trans (mul_le_mul_of_nonneg_right h12 (norm_nonneg _))⟩

/-- Every $(\alpha, j)$-contraction is a $j$-contraction. -/
theorem IsCompContractionWith.isCompContraction {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α j T) : IsCompContraction j T :=
  ⟨α, hT⟩

/-- Every componentwise contraction with constants $\alpha$ is a componentwise contraction. -/
theorem IsCWContractionWith.isCWContraction {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) : IsCWContraction T :=
  fun j ↦ (hT j).isCompContraction

/-- Every $(\alpha, j)$-contraction is $j$-nonexpansive. -/
theorem IsCompContractionWith.isCompNonexpansive {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α j T) : IsCompNonexpansive j T := by
  rw [isCompNonexpansive_iff]
  intro x y
  exact (hT.2 x y).trans (mul_le_of_le_one_left (norm_nonneg _) hT.1.2.le)

/-- Every $j$-contraction is $j$-nonexpansive. -/
theorem IsCompContraction.isCompNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContraction j T) : IsCompNonexpansive j T := by
  obtain ⟨_, hα⟩ := hT
  exact hα.isCompNonexpansive

/-- Every componentwise contraction with constants $\alpha$ is componentwise nonexpansive. -/
theorem IsCWContractionWith.isCWNonexpansive {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) : IsCWNonexpansive T :=
  isCWNonexpansive_iff.mpr fun j ↦ (hT j).isCompNonexpansive

/-- Every componentwise contraction is componentwise nonexpansive. -/
theorem IsCWContraction.isCWNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContraction T) : IsCWNonexpansive T :=
  isCWNonexpansive_iff.mpr fun j ↦ (hT j).isCompNonexpansive

/-- Nonnegativity $\alpha \ge 0$ of the contraction constant in `IsCompContractionWith`. -/
theorem IsCompContractionWith.nonneg {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α j T) : 0 ≤ α :=
  hT.1.1

/-- Strict upper bound $\alpha < 1$ of the contraction constant in `IsCompContractionWith`. -/
theorem IsCompContractionWith.lt_one {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α j T) : α < 1 :=
  hT.1.2

/-- If $T$ is an $(\alpha, j)$-contraction, its $j$-th induced coordinate operator
$T^j : H_j \to H_j$ is a contraction with constant $\alpha$. -/
theorem IsCompContractionWith.contractingWith_componentOp {α : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    ContractingWith ⟨α, hT.nonneg⟩ (componentOp T j) := by
  refine ⟨NNReal.coe_lt_one.mp hT.lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  change dist (componentOp T j u) (componentOp T j v) ≤ α * dist u v
  rw [dist_eq_norm, dist_eq_norm, componentOp_apply, componentOp_apply]
  simpa using hT.2 (singleLp j u) (singleLp j v)

/-- For a $j$-nonexpansive operator $T$, the $j$-th coordinate of every iterate $T^{[k]}(x_0)$
coincides with the iterate $(T^j)^{[k]}((x_0)_j)$ of the induced coordinate operator $T^j$. -/
theorem IsCompNonexpansive.iterate_coord_eq {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) (x₀ : PiLp 2 H) (k : ℕ) :
    (T^[k] x₀) j = (componentOp T j)^[k] (x₀ j) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← hT.componentOp_apply_coord (T^[k] x₀), ih,
      Function.iterate_succ_apply']

/-- For an $(\alpha, j)$-contraction $T$, the $j$-th coordinate of every iterate $T^{[k]}(x_0)$
coincides with $(T^j)^{[k]}((x_0)_j)$. -/
theorem IsCompContractionWith.iterate_coord_eq {α : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompContractionWith α j T) (x₀ : PiLp 2 H) (k : ℕ) :
    (T^[k] x₀) j = (componentOp T j)^[k] (x₀ j) :=
  hT.isCompNonexpansive.iterate_coord_eq x₀ k

/-- A diagonal operator `diagOp U` is a $(K, j)$-contraction if and only if $U_j : H_j \to H_j$ is
a contraction with constant $K$. -/
theorem isCompContractionWith_diagOp_iff {K : ℝ≥0} {j : J} {U : ∀ k, H k → H k} :
    IsCompContractionWith (K : ℝ) j (diagOp U) ↔ ContractingWith K (U j) := by
  constructor
  · intro h
    have hc := h.contractingWith_componentOp
    have hK : (⟨(K : ℝ), h.nonneg⟩ : ℝ≥0) = K := Subtype.ext rfl
    rwa [hK, componentOp_diagOp] at hc
  · rintro ⟨hK, hLip⟩
    refine ⟨⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK⟩, fun x y ↦ ?_⟩
    rw [diagOp_apply, diagOp_apply, ← dist_eq_norm, ← dist_eq_norm]
    exact hLip.dist_le_mul (x j) (y j)

/-- A diagonal operator `diagOp U` is a componentwise contraction with constants
$K : J \to \mathbb{R}_{\ge 0}$ if and only if every $U_j : H_j \to H_j$ is a contraction with
constant $K_j$. -/
theorem isCWContractionWith_diagOp_iff {K : J → ℝ≥0} {U : ∀ j, H j → H j} :
    IsCWContractionWith (fun j ↦ (K j : ℝ)) (diagOp U) ↔ ∀ j, ContractingWith (K j) (U j) :=
  forall_congr' fun _ ↦ isCompContractionWith_diagOp_iff

end ComponentalContractions

/-! ### Global Contraction from Componentwise Contraction and Planar Separation -/

section GlobalContractionFromCW

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Nonnegativity of $\max_{j \in J} \alpha_j$ for `IsCWContractionWith`. -/
theorem IsCWContractionWith.sup_nonneg [Nonempty J] {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) :
    0 ≤ Finset.univ.sup' Finset.univ_nonempty α := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact (hT j₀).nonneg.trans (Finset.le_sup' α (Finset.mem_univ j₀))

/-- Strict upper bound $\max_{j \in J} \alpha_j < 1$ for `IsCWContractionWith`. -/
theorem IsCWContractionWith.sup_lt_one [Nonempty J] {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) :
    Finset.univ.sup' Finset.univ_nonempty α < 1 :=
  (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦ (hT j).lt_one

/-- For a componentwise contraction on a nonempty finite product `PiLp 2 H` with coordinate
constants $\alpha : J \to \mathbb{R}$, the maximum $\max_{j \in J} \alpha_j$ lies in $[0, 1)$. -/
theorem IsCWContractionWith.sup_mem_Ico [Nonempty J] {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) :
    Finset.univ.sup' Finset.univ_nonempty α ∈ Set.Ico 0 1 :=
  ⟨hT.sup_nonneg, hT.sup_lt_one⟩

/-- Every componentwise contraction on a nonempty finite product `PiLp 2 H` with coordinate
constants $\alpha : J \to \mathbb{R}$ satisfies
$\|T(x) - T(y)\| \le (\max_{j \in J} \alpha_j) \|x - y\|$ for all $x, y$. -/
theorem IsCWContractionWith.norm_sub_le_sup [Nonempty J] {α : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContractionWith α T) (x y : PiLp 2 H) :
    ‖T x - T y‖ ≤ Finset.univ.sup' Finset.univ_nonempty α * ‖x - y‖ := by
  set αMax : ℝ := Finset.univ.sup' Finset.univ_nonempty α
  have hsq : ‖T x - T y‖ ^ 2 ≤ (αMax * ‖x - y‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 H, mul_pow, PiLp.norm_sq_eq_of_L2 H, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj : ‖T x j - T y j‖ ≤ αMax * ‖x j - y j‖ :=
      ((hT j).2 x y).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' α (Finset.mem_univ j)) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) hj 2).trans_eq (mul_pow _ _ 2)
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hT.sup_nonneg (norm_nonneg _))] at habs

/-- Every componentwise contraction on a nonempty finite product `PiLp 2 H` with coordinate
constants $\alpha : J \to \mathbb{R}$ is globally contractive with constant
$\max_{j \in J} \alpha_j$. -/
theorem IsCWContractionWith.contractingWith_sup [Nonempty J] {α : J → ℝ}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCWContractionWith α T) :
    ContractingWith ⟨Finset.univ.sup' Finset.univ_nonempty α, hT.sup_nonneg⟩ T := by
  refine ⟨NNReal.coe_lt_one.mp hT.sup_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  change dist (T x) (T y) ≤ Finset.univ.sup' Finset.univ_nonempty α * dist x y
  rw [dist_eq_norm, dist_eq_norm]
  exact hT.norm_sub_le_sup x y

/-- Every componentwise contraction on a finite product `PiLp 2 H` is globally contractive for some
constant $K \in [0, 1)$. -/
theorem IsCWContraction.exists_contractingWith {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWContraction T) : ∃ K : ℝ≥0, ContractingWith K T := by
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · refine ⟨0, zero_lt_one, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    have hxy : x = y := by ext j; exact isEmptyElim j
    simp [hxy]
  · have : Nonempty J := hNonempty
    choose α hα using hT
    have hCW : IsCWContractionWith α T := hα
    exact ⟨⟨Finset.univ.sup' Finset.univ_nonempty α, hCW.sup_nonneg⟩, hCW.contractingWith_sup⟩

end GlobalContractionFromCW

section HalfSwapPlaneExample

/-- The scaled coordinate-swap operator $(x_0, x_1) \mapsto (\frac{1}{2} x_1, \frac{1}{2} x_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfSwapPlaneOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![(1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 0]
theorem halfSwapPlaneOp_def :
    halfSwapPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ![(1 / 2 : ℝ) * x 1, (1 / 2 : ℝ) * x 0] := rfl
@[simp, grind =] theorem halfSwapPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    halfSwapPlaneOp x 0 = (1 / 2 : ℝ) * x 1 := rfl
@[simp, grind =] theorem halfSwapPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    halfSwapPlaneOp x 1 = (1 / 2 : ℝ) * x 0 := rfl

/-- Exact $\frac{1}{2}$-scaling of Euclidean distance under `halfSwapPlaneOp`:
$\|T(x) - T(y)\| = \frac{1}{2} \|x - y\|$ for all $x, y \in \mathbb{R}^2$. -/
theorem norm_halfSwapPlaneOp_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖halfSwapPlaneOp x - halfSwapPlaneOp y‖ = (1 / 2 : ℝ) * ‖x - y‖ := by
  have hsq : ‖halfSwapPlaneOp x - halfSwapPlaneOp y‖ ^ 2 = ((1 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [PiLp.sub_apply, halfSwapPlaneOp_apply_zero, halfSwapPlaneOp_apply_one,
      Real.norm_eq_abs, sq_abs]
    ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (by norm_num) (norm_nonneg _))] at h

/-- `halfSwapPlaneOp` is a global $\frac{1}{2}$-contraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contractingWith_halfSwapPlaneOp : ContractingWith (1 / 2) halfSwapPlaneOp := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, norm_halfSwapPlaneOp_sub]
  push_cast
  exact le_rfl

/-- At the pair of points $(0, 0)$ and $(1, 5)$ in `EuclideanSpace ℝ (Fin 2)`, no constant
$\alpha \in [0, 1)$ satisfies $\|(T(0, 0))_0 - (T(1, 5))_0\| \le \alpha \|0 - 1\|$. -/
theorem not_exists_halfSwapPlaneOp_zero_le_one_five :
    ¬ ∃ α ∈ Set.Ico (0 : ℝ) 1,
      ‖halfSwapPlaneOp 0 0 - halfSwapPlaneOp (toLp 2 ![1, 5]) 0‖ ≤
        α * ‖(0 : EuclideanSpace ℝ (Fin 2)) 0 -
          (toLp 2 ![1, 5] : EuclideanSpace ℝ (Fin 2)) 0‖ := by
  rintro ⟨α, ⟨_, hα1⟩, hle⟩
  simp only [halfSwapPlaneOp_apply_zero, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs] at hle
  norm_num at hle
  linarith

/-- `halfSwapPlaneOp` is not a $0$-contraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isCompContraction_zero_halfSwapPlaneOp :
    ¬ IsCompContraction (0 : Fin 2) halfSwapPlaneOp := by
  rintro ⟨α, hα, hle⟩
  exact not_exists_halfSwapPlaneOp_zero_le_one_five ⟨α, hα, hle 0 (toLp 2 ![1, 5])⟩

/-- `halfSwapPlaneOp` is a global $\frac{1}{2}$-contraction on `EuclideanSpace ℝ (Fin 2)` that is
not a componentwise contraction. -/
theorem not_isCWContraction_halfSwapPlaneOp : ¬ IsCWContraction halfSwapPlaneOp :=
  fun h ↦ not_isCompContraction_zero_halfSwapPlaneOp (h 0)

end HalfSwapPlaneExample

/-! ### Componental Banach Fixed-Point Principle -/

section ComponentalBanachFixedPoint

private lemma picard_eq_iterate {X : Type*} {T : X → X} {x : ℕ → X}
    (hx : ∀ k, x (k + 1) = T (x k)) (k : ℕ) : x k = T^[k] (x 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hx k, ih, Function.iterate_succ_apply']

variable {J : Type*} {H : J → Type*} [∀ k, NormedAddCommGroup (H k)]

/-- For an $(\alpha, j)$-contraction $T$, any two elements of $\mathrm{Fix}^j T$ share the same
$j$-th coordinate. -/
theorem IsCompContractionWith.coord_eq_of_mem_compFixedPoints {α : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) {x y : PiLp 2 H}
    (hx : x ∈ compFixedPoints j T) (hy : y ∈ compFixedPoints j T) : x j = y j := by
  rw [mem_compFixedPoints_iff] at hx hy
  have hle : ‖x j - y j‖ ≤ α * ‖x j - y j‖ := by
    calc ‖x j - y j‖ = ‖T x j - T y j‖ := by rw [hx, hy]
      _ ≤ α * ‖x j - y j‖ := hT.2 x y
  have hpos : 0 < 1 - α := sub_pos.mpr hT.1.2
  have hzero : ‖x j - y j‖ ≤ 0 := by
    nlinarith [norm_nonneg (x j - y j)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)

/-- The canonical unique $j$-th fixed coordinate $x_{j\ast} \in H_j$ of an $(\alpha, j)$-contraction
$T$ when $H_j$ is complete, defined as the Banach fixed point of $T^j : H_j \to H_j$. -/
noncomputable def IsCompContractionWith.compFixedCoord {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) : H j :=
  hT.contractingWith_componentOp.fixedPoint (componentOp T j)

theorem IsCompContractionWith.compFixedCoord_def {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    hT.compFixedCoord = hT.contractingWith_componentOp.fixedPoint (componentOp T j) := rfl

/-- `compFixedCoord` is a fixed point of the induced coordinate operator $T^j$. -/
@[simp, grind =]
theorem IsCompContractionWith.componentOp_compFixedCoord {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    componentOp T j hT.compFixedCoord = hT.compFixedCoord :=
  hT.contractingWith_componentOp.fixedPoint_isFixedPt.eq

/-- Characterization of $\mathrm{Fix}^j T$ for an $(\alpha, j)$-contraction $T$ with complete
$H_j$: a vector $x \in \mathcal{H}$ belongs to $\mathrm{Fix}^j T$ if and only if
$x_j = x_{j\ast}$. -/
theorem IsCompContractionWith.mem_compFixedPoints_iff_coord_eq {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    {x : PiLp 2 H} :
    x ∈ compFixedPoints j T ↔ x j = hT.compFixedCoord := by
  rw [mem_compFixedPoints_iff, ← hT.isCompNonexpansive.componentOp_apply_coord x]
  exact ⟨fun hx ↦ hT.contractingWith_componentOp.fixedPoint_unique hx,
    fun hx ↦ by rw [hx, hT.componentOp_compFixedCoord]⟩

/-- The coordinate injection `singleLp j hT.compFixedCoord` belongs to $\mathrm{Fix}^j T$. -/
theorem IsCompContractionWith.singleLp_compFixedCoord_mem_compFixedPoints {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    singleLp j hT.compFixedCoord ∈ compFixedPoints j T := by
  rw [hT.mem_compFixedPoints_iff_coord_eq, singleLp_same]

/-- For an $(\alpha, j)$-contraction $T$ with complete $H_j$, the $j$-th componental fixed-point
set $\mathrm{Fix}^j T$ is nonempty. -/
theorem IsCompContractionWith.nonempty_compFixedPoints {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    (compFixedPoints j T).Nonempty :=
  ⟨singleLp j hT.compFixedCoord, hT.singleLp_compFixedCoord_mem_compFixedPoints⟩

/-- For any initial point $x_0 \in \mathcal{H}$, the $j$-th coordinates $(T^{[k]}(x_0))_j$ converge
to $x_{j\ast}$ as $k \to \infty$. -/
theorem IsCompContractionWith.tendsto_iterate_coord {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) (x₀ : PiLp 2 H) :
    Tendsto (fun k ↦ (T^[k] x₀) j) atTop (𝓝 hT.compFixedCoord) := by
  simp_rw [hT.iterate_coord_eq x₀]
  exact hT.contractingWith_componentOp.tendsto_iterate_fixedPoint (x₀ j)

/-- For any Picard sequence $x^{k + 1} = T(x^k)$ in $\mathcal{H}$, the $j$-th components $x_j^k$
converge to $x_{j\ast}$ as $k \to \infty$. -/
theorem IsCompContractionWith.tendsto_picard_coord {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) {x : ℕ → PiLp 2 H}
    (hx : ∀ k, x (k + 1) = T (x k)) :
    Tendsto (fun k ↦ x k j) atTop (𝓝 hT.compFixedCoord) := by
  have heq : (fun k ↦ x k j) = fun k ↦ (T^[k] (x 0)) j :=
    funext fun k ↦ by rw [picard_eq_iterate hx k]
  rw [heq]
  exact hT.tendsto_iterate_coord (x 0)

/-- *A priori* error estimate for the $j$-th coordinate of Picard iterates $T^{[k]}(x_0)$:
$\|(T^{[k]}(x_0))_j - x_{j\ast}\|_j \le \frac{\alpha^k}{1 - \alpha} \|(x_0)_j - (T(x_0))_j\|_j$
for all $k \in \mathbb{N}$. -/
theorem IsCompContractionWith.norm_iterate_coord_sub_le_apriori {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    (x₀ : PiLp 2 H) (k : ℕ) :
    ‖(T^[k] x₀) j - hT.compFixedCoord‖ ≤ α ^ k / (1 - α) * ‖x₀ j - (T x₀) j‖ := by
  have hap : dist ((componentOp T j)^[k] (x₀ j)) hT.compFixedCoord ≤
      dist (x₀ j) (componentOp T j (x₀ j)) * α ^ k / (1 - α) :=
    hT.contractingWith_componentOp.apriori_dist_iterate_fixedPoint_le (x₀ j) k
  rw [← hT.iterate_coord_eq x₀ k, hT.isCompNonexpansive.componentOp_apply_coord x₀,
    dist_eq_norm, dist_eq_norm] at hap
  exact hap.trans_eq (by ring)

/-- *A priori* error estimate for any Picard sequence $x^{k + 1} = T(x^k)$:
$\|x_j^k - x_{j\ast}\|_j \le \frac{\alpha^k}{1 - \alpha} \|x_j^0 - x_j^1\|_j$ for all
$k \in \mathbb{N}$. -/
theorem IsCompContractionWith.norm_picard_coord_sub_le_apriori {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    {x : ℕ → PiLp 2 H} (hx : ∀ n, x (n + 1) = T (x n)) (k : ℕ) :
    ‖x k j - hT.compFixedCoord‖ ≤ α ^ k / (1 - α) * ‖x 0 j - x 1 j‖ := by
  rw [picard_eq_iterate hx k, hx 0]
  exact hT.norm_iterate_coord_sub_le_apriori (x 0) k

/-- *A posteriori* error estimate for the $j$-th coordinate of Picard iterates $T^{[k]}(x_0)$:
for $k \ge 1$, $\|(T^{[k]}(x_0))_j - x_{j\ast}\|_j \le
\frac{\alpha}{1 - \alpha} \|(T^{[k - 1]}(x_0))_j - (T^{[k]}(x_0))_j\|_j$. -/
theorem IsCompContractionWith.norm_iterate_coord_sub_le_aposteriori {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    (x₀ : PiLp 2 H) {k : ℕ} (hk : 1 ≤ k) :
    ‖(T^[k] x₀) j - hT.compFixedCoord‖ ≤
      α / (1 - α) * ‖(T^[k - 1] x₀) j - (T^[k] x₀) j‖ := by
  have hf := hT.contractingWith_componentOp
  have h1 : 0 < 1 - α := sub_pos.mpr hT.lt_one
  have hap : dist ((componentOp T j)^[k] (x₀ j)) hT.compFixedCoord ≤
      dist ((componentOp T j)^[k] (x₀ j)) ((componentOp T j)^[k + 1] (x₀ j)) / (1 - α) :=
    hf.aposteriori_dist_iterate_fixedPoint_le (x₀ j) k
  have hstep : dist ((componentOp T j)^[k] (x₀ j)) ((componentOp T j)^[k + 1] (x₀ j)) ≤
      α * dist ((componentOp T j)^[k - 1] (x₀ j)) ((componentOp T j)^[k] (x₀ j)) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel hk, Function.iterate_succ_apply' (componentOp T j) (k - 1),
        Nat.sub_add_cancel hk, Function.iterate_succ_apply' (componentOp T j) k]
    exact hf.dist_le_mul ((componentOp T j)^[k - 1] (x₀ j)) ((componentOp T j)^[k] (x₀ j))
  have hcomb : dist ((componentOp T j)^[k] (x₀ j)) hT.compFixedCoord ≤
      α * dist ((componentOp T j)^[k - 1] (x₀ j)) ((componentOp T j)^[k] (x₀ j)) / (1 - α) :=
    hap.trans (div_le_div_of_nonneg_right hstep h1.le)
  rw [← hT.iterate_coord_eq x₀ k, ← hT.iterate_coord_eq x₀ (k - 1), dist_eq_norm, dist_eq_norm]
    at hcomb
  exact hcomb.trans_eq (by ring)

/-- *A posteriori* error estimate for any Picard sequence $x^{k + 1} = T(x^k)$:
for $k \ge 1$,
$\|x_j^k - x_{j\ast}\|_j \le \frac{\alpha}{1 - \alpha} \|x_j^{k - 1} - x_j^k\|_j$. -/
theorem IsCompContractionWith.norm_picard_coord_sub_le_aposteriori {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    {x : ℕ → PiLp 2 H} (hx : ∀ n, x (n + 1) = T (x n)) {k : ℕ} (hk : 1 ≤ k) :
    ‖x k j - hT.compFixedCoord‖ ≤ α / (1 - α) * ‖x (k - 1) j - x k j‖ := by
  rw [picard_eq_iterate hx k, picard_eq_iterate hx (k - 1)]
  exact hT.norm_iterate_coord_sub_le_aposteriori (x 0) hk

/-- Single-step contraction rate toward $x_{j\ast}$ for $k \ge 1$:
$\|(T^{[k]}(x_0))_j - x_{j\ast}\|_j \le \alpha \|(T^{[k - 1]}(x_0))_j - x_{j\ast}\|_j$. -/
theorem IsCompContractionWith.norm_iterate_coord_sub_le_step {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    (x₀ : PiLp 2 H) {k : ℕ} (hk : 1 ≤ k) :
    ‖(T^[k] x₀) j - hT.compFixedCoord‖ ≤ α * ‖(T^[k - 1] x₀) j - hT.compFixedCoord‖ := by
  rw [hT.iterate_coord_eq x₀ k, hT.iterate_coord_eq x₀ (k - 1)]
  conv_lhs =>
    rw [← Nat.sub_add_cancel hk, Function.iterate_succ_apply', ← hT.componentOp_compFixedCoord]
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hT.contractingWith_componentOp.dist_le_mul
    ((componentOp T j)^[k - 1] (x₀ j)) hT.compFixedCoord

/-- Single-step contraction rate toward $x_{j\ast}$ for any Picard sequence $x^{k + 1} = T(x^k)$
and $k \ge 1$:
$\|x_j^k - x_{j\ast}\|_j \le \alpha \|x_j^{k - 1} - x_{j\ast}\|_j$. -/
theorem IsCompContractionWith.norm_picard_coord_sub_le_step {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    {x : ℕ → PiLp 2 H} (hx : ∀ n, x (n + 1) = T (x n)) {k : ℕ} (hk : 1 ≤ k) :
    ‖x k j - hT.compFixedCoord‖ ≤ α * ‖x (k - 1) j - hT.compFixedCoord‖ := by
  rw [picard_eq_iterate hx k, picard_eq_iterate hx (k - 1)]
  exact hT.norm_iterate_coord_sub_le_step (x 0) hk

/-- Geometric convergence rate toward $x_{j\ast}$ for all $k \in \mathbb{N}$:
$\|(T^{[k]}(x_0))_j - x_{j\ast}\|_j \le \alpha^k \|(x_0)_j - x_{j\ast}\|_j$. -/
theorem IsCompContractionWith.norm_iterate_coord_sub_le_pow {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    (x₀ : PiLp 2 H) (k : ℕ) :
    ‖(T^[k] x₀) j - hT.compFixedCoord‖ ≤ α ^ k * ‖x₀ j - hT.compFixedCoord‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖(T^[k + 1] x₀) j - hT.compFixedCoord‖
        ≤ α * ‖(T^[k] x₀) j - hT.compFixedCoord‖ := by
          simpa using hT.norm_iterate_coord_sub_le_step x₀ (Nat.succ_pos k)
      _ ≤ α * (α ^ k * ‖x₀ j - hT.compFixedCoord‖) := mul_le_mul_of_nonneg_left ih hT.nonneg
      _ = α ^ (k + 1) * ‖x₀ j - hT.compFixedCoord‖ := by rw [pow_succ', mul_assoc]

/-- Geometric convergence rate toward $x_{j\ast}$ for any Picard sequence $x^{k + 1} = T(x^k)$ and
all $k \in \mathbb{N}$:
$\|x_j^k - x_{j\ast}\|_j \le \alpha^k \|x_j^0 - x_{j\ast}\|_j$. -/
theorem IsCompContractionWith.norm_picard_coord_sub_le_pow {α : ℝ} {j : J}
    [CompleteSpace (H j)] {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T)
    {x : ℕ → PiLp 2 H} (hx : ∀ n, x (n + 1) = T (x n)) (k : ℕ) :
    ‖x k j - hT.compFixedCoord‖ ≤ α ^ k * ‖x 0 j - hT.compFixedCoord‖ := by
  rw [picard_eq_iterate hx k]
  exact hT.norm_iterate_coord_sub_le_pow (x 0) k

/-- **Componental Banach fixed-point principle**: if $T : \mathcal{H} \to \mathcal{H}$ is an
$(\alpha, j)$-contraction and $H_j$ is complete, then:
1. $\mathrm{Fix}^j T$ is nonempty and every $z \in \mathrm{Fix}^j T$ has unique $j$-th coordinate
   $z_j = x_{j\ast}$;
2. for every Picard sequence $x^{k + 1} = T(x^k)$, $x_j^k \to x_{j\ast}$ as $k \to \infty$;
3. the *a priori* and *a posteriori* bounds hold for all $k \ge 1$; and
4. the chained geometric rate $\|x_j^k - x_{j\ast}\|_j \le
   \alpha \|x_j^{k - 1} - x_{j\ast}\|_j \le \alpha^k \|x_j^0 - x_{j\ast}\|_j$ holds for all
   $k \ge 1$. -/
theorem IsCompContractionWith.banach_fixedPoint {α : ℝ} {j : J} [CompleteSpace (H j)]
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompContractionWith α j T) :
    ((compFixedPoints j T).Nonempty ∧
      ∀ z : PiLp 2 H, z ∈ compFixedPoints j T ↔ z j = hT.compFixedCoord) ∧
    (∀ x : ℕ → PiLp 2 H, (∀ k, x (k + 1) = T (x k)) →
      Tendsto (fun k ↦ x k j) atTop (𝓝 hT.compFixedCoord) ∧
      (∀ k ≥ 1, ‖x k j - hT.compFixedCoord‖ ≤ α ^ k / (1 - α) * ‖x 0 j - x 1 j‖ ∧
        ‖x k j - hT.compFixedCoord‖ ≤ α / (1 - α) * ‖x (k - 1) j - x k j‖) ∧
      (∀ k ≥ 1, ‖x k j - hT.compFixedCoord‖ ≤ α * ‖x (k - 1) j - hT.compFixedCoord‖ ∧
        α * ‖x (k - 1) j - hT.compFixedCoord‖ ≤ α ^ k * ‖x 0 j - hT.compFixedCoord‖)) := by
  refine ⟨⟨hT.nonempty_compFixedPoints, fun _ ↦ hT.mem_compFixedPoints_iff_coord_eq⟩,
    fun x hx ↦ ⟨hT.tendsto_picard_coord hx,
      fun k hk ↦ ⟨hT.norm_picard_coord_sub_le_apriori hx k,
        hT.norm_picard_coord_sub_le_aposteriori hx hk⟩,
      fun k hk ↦ ⟨hT.norm_picard_coord_sub_le_step hx hk, ?_⟩⟩⟩
  calc α * ‖x (k - 1) j - hT.compFixedCoord‖
      ≤ α * (α ^ (k - 1) * ‖x 0 j - hT.compFixedCoord‖) :=
        mul_le_mul_of_nonneg_left (hT.norm_picard_coord_sub_le_pow hx (k - 1)) hT.nonneg
    _ = α ^ k * ‖x 0 j - hT.compFixedCoord‖ := by
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]

end ComponentalBanachFixedPoint

/-! ### Planar Componental Contraction Not Globally Contractive -/

section AffineExpandPlaneExample

/-- The planar operator $T(x_0, x_1) = (\frac{1}{2} x_0 + 3, 8 x_1)$ on `EuclideanSpace ℝ (Fin 2)`,
which contracts coordinate $0$ by $\frac{1}{2}$ while expanding coordinate $1$ by $8$. -/
noncomputable def affineExpandPlaneOp
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![x 0 / 2 + 3, 8 * x 1]
theorem affineExpandPlaneOp_def :
    affineExpandPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ![x 0 / 2 + 3, 8 * x 1] := rfl
@[simp, grind =] theorem affineExpandPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    affineExpandPlaneOp x 0 = x 0 / 2 + 3 := rfl
@[simp, grind =] theorem affineExpandPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    affineExpandPlaneOp x 1 = 8 * x 1 := rfl

/-- Exact $\frac{1}{2}$-contraction identity in coordinate $0$ for `affineExpandPlaneOp`:
$|(T(x))_0 - (T(y))_0| = \frac{1}{2} |x_0 - y_0|$. -/
theorem abs_affineExpandPlaneOp_zero_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    |affineExpandPlaneOp x 0 - affineExpandPlaneOp y 0| = (1 / 2 : ℝ) * |x 0 - y 0| := by
  have hsub : affineExpandPlaneOp x 0 - affineExpandPlaneOp y 0 = (1 / 2 : ℝ) * (x 0 - y 0) := by
    simp only [affineExpandPlaneOp_apply_zero]
    ring
  rw [hsub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- `affineExpandPlaneOp` is a $(\frac{1}{2}, 0)$-contraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompContractionWith_zero_affineExpandPlaneOp :
    IsCompContractionWith (1 / 2) (0 : Fin 2) affineExpandPlaneOp := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_affineExpandPlaneOp_zero_sub, le_rfl]

/-- `affineExpandPlaneOp` is a $0$-contraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCompContraction_zero_affineExpandPlaneOp :
    IsCompContraction (0 : Fin 2) affineExpandPlaneOp :=
  isCompContractionWith_zero_affineExpandPlaneOp.isCompContraction

/-- The unique $0$-th componental fixed coordinate of `affineExpandPlaneOp` equals $6$. -/
theorem compFixedCoord_zero_affineExpandPlaneOp :
    isCompContractionWith_zero_affineExpandPlaneOp.compFixedCoord = 6 := by
  have hmem : singleLp (0 : Fin 2) (6 : ℝ) ∈ compFixedPoints (0 : Fin 2) affineExpandPlaneOp := by
    rw [mem_compFixedPoints_iff, affineExpandPlaneOp_apply_zero, singleLp_same]
    norm_num
  have heq :=
    (isCompContractionWith_zero_affineExpandPlaneOp.mem_compFixedPoints_iff_coord_eq.mp hmem).symm
  rwa [singleLp_same] at heq

/-- For every initial point $x_0 \in \mathbb{R}^2$, the $0$-th coordinate of the Picard iterates
`affineExpandPlaneOp^[k] x₀` converges to $6$. -/
theorem tendsto_iterate_zero_affineExpandPlaneOp (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun k ↦ (affineExpandPlaneOp^[k] x₀) 0) atTop (𝓝 6) := by
  rw [← compFixedCoord_zero_affineExpandPlaneOp]
  exact isCompContractionWith_zero_affineExpandPlaneOp.tendsto_iterate_coord x₀

/-- Squared Euclidean norm identity for `affineExpandPlaneOp`:
$\|T(x) - T(y)\|^2 = \frac{1}{4} (x_0 - y_0)^2 + 64 (x_1 - y_1)^2$. -/
theorem norm_affineExpandPlaneOp_sub_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖affineExpandPlaneOp x - affineExpandPlaneOp y‖ ^ 2 =
      (1 / 4 : ℝ) * (x 0 - y 0) ^ 2 + 64 * (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, affineExpandPlaneOp_apply_zero, affineExpandPlaneOp_apply_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- No constant $\alpha \in [0, 1)$ satisfies
$\frac{1}{4} (x_0 - y_0)^2 + 64 (x_1 - y_1)^2 \le \alpha^2 ((x_0 - y_0)^2 + (x_1 - y_1)^2)$ for all
$x, y \in \mathbb{R}^2$. -/
theorem not_exists_affineExpandPlaneOp_sq_le :
    ¬ ∃ α ∈ Set.Ico (0 : ℝ) 1, ∀ x y : EuclideanSpace ℝ (Fin 2),
      (1 / 4 : ℝ) * (x 0 - y 0) ^ 2 + 64 * (x 1 - y 1) ^ 2 ≤
        α ^ 2 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rintro ⟨α, ⟨hα0, hα1⟩, hle⟩
  have h01 := hle (toLp 2 ![0, 1]) 0
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one] at h01
  have hαsq : α ^ 2 < 1 := by nlinarith
  linarith

/-- `affineExpandPlaneOp` satisfies no global contraction bound with $\alpha \in [0, 1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_norm_affineExpandPlaneOp_sub_le :
    ¬ ∃ α ∈ Set.Ico (0 : ℝ) 1, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖affineExpandPlaneOp x - affineExpandPlaneOp y‖ ≤ α * ‖x - y‖ := by
  rintro ⟨α, hα, hle⟩
  refine not_exists_affineExpandPlaneOp_sq_le ⟨α, hα, fun x y ↦ ?_⟩
  have hsq : ‖affineExpandPlaneOp x - affineExpandPlaneOp y‖ ^ 2 ≤ (α * ‖x - y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle x y) 2
  rw [norm_affineExpandPlaneOp_sub_sq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
  simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hsq

/-- `affineExpandPlaneOp` is not globally contractive for any constant
$K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_affineExpandPlaneOp (K : ℝ≥0) :
    ¬ ContractingWith K affineExpandPlaneOp := by
  intro hK
  refine not_exists_norm_affineExpandPlaneOp_sub_le
    ⟨K, ⟨K.coe_nonneg, NNReal.coe_lt_one.mpr hK.1⟩, fun x y ↦ ?_⟩
  simpa only [dist_eq_norm] using hK.dist_le_mul x y

/-- `affineExpandPlaneOp` is not a $1$-contraction on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isCompContraction_one_affineExpandPlaneOp :
    ¬ IsCompContraction (1 : Fin 2) affineExpandPlaneOp := by
  rintro ⟨α, ⟨_, hα1⟩, hle⟩
  have h01 := hle (toLp 2 ![0, 1]) 0
  simp only [affineExpandPlaneOp_apply_one, PiLp.zero_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Real.norm_eq_abs] at h01
  norm_num at h01
  linarith

end AffineExpandPlaneExample

/-! ### Infinite-Dimensional Hilbert-Space Witness on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ -/

section InfiniteDimensionalL2Witness

/-- Concrete operator on the infinite-dimensional Hilbert product
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ that contracts coordinate $0$ by $\frac{1}{3}$
toward $e_0 = \mathrm{lp.single}\;2\;0\;1$ while scaling coordinate $1$ by $2$. -/
noncomputable def l2CompContractionOp
    (x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) :=
  toLp 2 ![(1 / 3 : ℝ) • x 0 + (2 / 3 : ℝ) • lp.single 2 0 (1 : ℝ), (2 : ℝ) • x 1]

theorem l2CompContractionOp_def :
    l2CompContractionOp =
      fun x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) ↦
        toLp 2 ![(1 / 3 : ℝ) • x 0 + (2 / 3 : ℝ) • lp.single 2 0 (1 : ℝ), (2 : ℝ) • x 1] := rfl

@[simp, grind =]
theorem l2CompContractionOp_apply_zero
    (x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    l2CompContractionOp x 0 = (1 / 3 : ℝ) • x 0 + (2 / 3 : ℝ) • lp.single 2 0 (1 : ℝ) := rfl

@[simp, grind =]
theorem l2CompContractionOp_apply_one
    (x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    l2CompContractionOp x 1 = (2 : ℝ) • x 1 := rfl

/-- The product Hilbert space $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ is infinite-dimensional
over $\mathbb{R}$. -/
theorem not_finiteDimensional_piLp_l2 :
    ¬ FiniteDimensional ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) := by
  intro hfd
  let v : ℕ → PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) :=
    fun n ↦ singleLp (0 : Fin 2) (lp.single 2 n (1 : ℝ))
  have hv : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    let evalAt : lp (fun _ : ℕ ↦ ℝ) 2 →+ ℝ := ⟨⟨fun u ↦ u i, rfl⟩, fun _ _ ↦ rfl⟩
    have h0 : evalAt ((∑ j ∈ s, g j • v j) 0) = 0 := by rw [hsum]; rfl
    rw [ofLp_sum, Finset.sum_apply, map_sum] at h0
    have h2 : ∑ j ∈ s, g j * (Pi.single j (1 : ℝ) : ℕ → ℝ) i = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans h0
      have hvj : (g j • v j) 0 = g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ) := by simp [v]
      rw [hvj]
      change ((g j • lp.single (E := fun _ : ℕ ↦ ℝ) 2 j (1 : ℝ)) : ℕ → ℝ) i = _
      simp
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by simp [Pi.single_eq_of_ne (Ne.symm hji)])
      (fun hni ↦ (hni hi).elim)] at h2
    simpa using h2
  exact Infinite.not_finite hv.finite

/-- `l2CompContractionOp` is a $(\frac{1}{3}, 0)$-contraction on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem isCompContractionWith_zero_l2CompContractionOp :
    IsCompContractionWith (1 / 3) (0 : Fin 2) l2CompContractionOp := by
  refine ⟨by norm_num, fun x y ↦ ?_⟩
  have hsub : l2CompContractionOp x 0 - l2CompContractionOp y 0 =
      (1 / 3 : ℝ) • (x 0 - y 0) := by
    simp only [l2CompContractionOp_apply_zero]
    module
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]

/-- `l2CompContractionOp` admits no global Lipschitz constant $K < 1$ on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem not_exists_lipschitzWith_lt_one_l2CompContractionOp :
    ¬ ∃ K : ℝ≥0, (K : ℝ) < 1 ∧ LipschitzWith K l2CompContractionOp := by
  rintro ⟨K, hKlt, hLip⟩
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  let x : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) := singleLp (1 : Fin 2) e₀
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have hx : ‖x - 0‖ = 1 := by
    rw [sub_zero, norm_singleLp, he₀]
  have hdiff : l2CompContractionOp x - l2CompContractionOp 0 =
      singleLp (1 : Fin 2) ((2 : ℝ) • e₀) := by
    ext j
    fin_cases j <;> simp [x]
  have hTx : ‖l2CompContractionOp x - l2CompContractionOp 0‖ = 2 := by
    rw [hdiff, norm_singleLp, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he₀,
      mul_one]
  have hle : ‖l2CompContractionOp x - l2CompContractionOp 0‖ ≤ (K : ℝ) * ‖x - 0‖ := by
    simpa only [dist_eq_norm] using hLip.dist_le_mul x 0
  rw [hTx, hx, mul_one] at hle
  linarith

/-- `l2CompContractionOp` is not globally contractive for any constant
$K \in \mathbb{R}_{\ge 0}$. -/
theorem not_contractingWith_l2CompContractionOp (K : ℝ≥0) :
    ¬ ContractingWith K l2CompContractionOp := fun hK ↦
  not_exists_lipschitzWith_lt_one_l2CompContractionOp
    ⟨K, NNReal.coe_lt_one.mpr hK.1, hK.toLipschitzWith⟩

/-- The unique $0$-th componental fixed coordinate of `l2CompContractionOp` is the standard unit
vector `lp.single 2 0 1` in $\ell^2(\mathbb{N})$. -/
theorem compFixedCoord_zero_l2CompContractionOp :
    isCompContractionWith_zero_l2CompContractionOp.compFixedCoord = lp.single 2 0 (1 : ℝ) := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hmem : singleLp (0 : Fin 2) e₀ ∈ compFixedPoints (0 : Fin 2) l2CompContractionOp := by
    rw [mem_compFixedPoints_iff, l2CompContractionOp_apply_zero, singleLp_same]
    module
  have heq :=
    (isCompContractionWith_zero_l2CompContractionOp.mem_compFixedPoints_iff_coord_eq.mp hmem).symm
  rwa [singleLp_same] at heq

/-- For every initial point $x_0 \in \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$, the $0$-th
coordinate of the Picard iterates `l2CompContractionOp^[k] x₀` converges to
`lp.single 2 0 1`. -/
theorem tendsto_iterate_zero_l2CompContractionOp
    (x₀ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    Tendsto (fun k ↦ (l2CompContractionOp^[k] x₀) 0) atTop (𝓝 (lp.single 2 0 (1 : ℝ))) := by
  rw [← compFixedCoord_zero_l2CompContractionOp]
  exact isCompContractionWith_zero_l2CompContractionOp.tendsto_iterate_coord x₀

/-- Geometric error decay at rate $(\frac{1}{3})^k$ for coordinate $0$ of the Picard iterates of
`l2CompContractionOp` on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem norm_iterate_zero_l2CompContractionOp_le_pow
    (x₀ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) (k : ℕ) :
    ‖(l2CompContractionOp^[k] x₀) 0 - lp.single 2 0 (1 : ℝ)‖ ≤
      (1 / 3 : ℝ) ^ k * ‖x₀ 0 - lp.single 2 0 (1 : ℝ)‖ := by
  rw [← compFixedCoord_zero_l2CompContractionOp]
  exact isCompContractionWith_zero_l2CompContractionOp.norm_iterate_coord_sub_le_pow x₀ k

/-- *A priori* error estimate for coordinate $0$ of the Picard iterates of `l2CompContractionOp` on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem norm_iterate_zero_l2CompContractionOp_le_apriori
    (x₀ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) (k : ℕ) :
    ‖(l2CompContractionOp^[k] x₀) 0 - lp.single 2 0 (1 : ℝ)‖ ≤
      (1 / 3 : ℝ) ^ k / (1 - 1 / 3) * ‖x₀ 0 - (l2CompContractionOp x₀) 0‖ := by
  rw [← compFixedCoord_zero_l2CompContractionOp]
  exact isCompContractionWith_zero_l2CompContractionOp.norm_iterate_coord_sub_le_apriori x₀ k

end InfiniteDimensionalL2Witness

end Papers.arxiv_2111_02830
