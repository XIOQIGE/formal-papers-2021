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
public import Papers.arxiv_2111_02830.QuasiNonexpansive

import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Componental Weak Regularity and Weak Convergence of Picard Iterations

Componental weak regularity ($j$-WR, CW-WR, WR) and weak convergence of componentwise Picard
iterations on `PiLp 2 H` for Cegielski and Censor, *On Componental Operators in Hilbert Space*
(`arXiv:2111.02830v2`, Section 3):

- **Product weak-topology bridge on `PiLp 2 H`**: coordinatewise characterization of weak
  convergence `tendsto_toWeakSpace_piLp_two_iff` using Mathlib's `PiLp.proj` and finite direct-sum
  coordinate embeddings.
- **Componental and global weak regularity**: `IsCompWeaklyRegular`, `IsCWWeaklyRegular`, and
  `IsWeaklyRegular`, equivalence of global weak regularity with
  `MonotoneOperator.IsWeaklyDemiclosedAtZero`, Browder demiclosedness consequences for componental
  and componentwise nonexpansive / firmly nonexpansive operators, and diagonal/assembled operator
  characterizations.
- **Relationship between CW-WR and WR**: the unconditional forward implication
  `IsCWWeaklyRegular.isWeaklyRegular`, the decoupled equivalence
  `isCWWeaklyRegular_diagOp_iff_isWeaklyRegular` for `diagOp U` with nonempty coordinate
  fixed-point sets, and two planar counterexamples (`skewShiftPlaneOp` and
  `coupledShrinkPlaneOp`) to the converse for coupled operators.
- **Weak convergence of $r$-CW-SQNE iterations**: coordinate squared-norm descent, asymptotic
  regularity, and weak convergence to a unique fixed point in `Function.fixedPoints T` under global
  weak regularity (`existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular`) and componentwise weak
  regularity (`IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace`), together with an infinite-dimensional
  realization `l2CWRegOp` on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$.

## Main declarations

Unless prefixed otherwise, declarations live in namespace `Papers.arxiv_2111_02830`:

- `tendsto_toWeakSpace_piLp_two_iff`
- `IsCompWeaklyRegular`, `isCompWeaklyRegular_def`, `isCompWeaklyRegular_iff`,
  `IsCWWeaklyRegular`, `isCWWeaklyRegular_def`, `isCWWeaklyRegular_iff`,
  `IsWeaklyRegular`, `isWeaklyRegular_def`, `isWeaklyRegular_iff`,
  `isWeaklyRegular_iff_isWeaklyDemiclosedAtZero`
- `IsCompNonexpansive.isCompWeaklyRegular`, `IsCWNonexpansive.isCWWeaklyRegular`,
  `IsCompFirmlyNonexpansive.isCompWeaklyRegular`, `IsCWFirmlyNonexpansive.isCWWeaklyRegular`,
  `isCompWeaklyRegular_diagOp_iff`, `isCWWeaklyRegular_diagOp_iff`,
  `isCompWeaklyRegular_assembleOp_iff`, `isCWWeaklyRegular_assembleOp_iff`,
  `isWeaklyRegular_of_lipschitzWith_one`, `IsCWNonexpansive.isWeaklyRegular`
- `IsCWWeaklyRegular.isWeaklyRegular`, `isCWWeaklyRegular_diagOp_iff_isWeaklyRegular`,
  `skewShiftPlaneOp`, `fixedPoints_skewShiftPlaneOp`, `lipschitzWith_one_skewShiftPlaneOp`,
  `isFixedQuasiNonexpansive_skewShiftPlaneOp`, `isWeaklyRegular_skewShiftPlaneOp`,
  `not_isCompWeaklyRegular_one_skewShiftPlaneOp`, `not_isCWWeaklyRegular_skewShiftPlaneOp`,
  `coupledShrinkPlaneOp`, `isCWCutter_coupledShrinkPlaneOp`,
  `isCWStrictlyQuasiNonexpansive_coupledShrinkPlaneOp`,
  `isCWQuasiNonexpansive_coupledShrinkPlaneOp`, `isFixedQuasiNonexpansive_coupledShrinkPlaneOp`,
  `isWeaklyRegular_coupledShrinkPlaneOp`, `not_isCompWeaklyRegular_one_coupledShrinkPlaneOp`,
  `not_isCWWeaklyRegular_coupledShrinkPlaneOp`
- `IsCWStronglyQuasiNonexpansiveWith.norm_picard_coord_sub_sq_le`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_sub_picard_zero`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_sub_picard_coord_zero`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace_of_isWeaklyRegular`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace_of_eq`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace_iterate`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace_iterate`
- `l2CWRegOp`, `isCWStronglyQuasiNonexpansiveWith_l2CWRegOp`,
  `isCWNonexpansive_l2CWRegOp`, `isCWWeaklyRegular_l2CWRegOp`, `fixedPoints_l2CWRegOp`,
  `tendsto_toWeakSpace_iterate_l2CWRegOp`

## Source correspondence

- ``, Definition 24 (``): `tendsto_toWeakSpace_piLp_two_iff`,
  `IsCompWeaklyRegular`, `IsCWWeaklyRegular`, `IsWeaklyRegular`,
  `isWeaklyRegular_iff_isWeaklyDemiclosedAtZero`, `IsCompNonexpansive.isCompWeaklyRegular`,
  `IsCWNonexpansive.isCWWeaklyRegular`, `isWeaklyRegular_of_lipschitzWith_one`.
- Fact 25 (``): `IsCWWeaklyRegular.isWeaklyRegular`,
  `isCWWeaklyRegular_diagOp_iff_isWeaklyRegular`, `skewShiftPlaneOp`,
  `isFixedQuasiNonexpansive_skewShiftPlaneOp`, `isWeaklyRegular_skewShiftPlaneOp`,
  `not_isCompWeaklyRegular_one_skewShiftPlaneOp`, `not_isCWWeaklyRegular_skewShiftPlaneOp`,
  `coupledShrinkPlaneOp`, `isCWStrictlyQuasiNonexpansive_coupledShrinkPlaneOp`,
  `isCWQuasiNonexpansive_coupledShrinkPlaneOp`, `isWeaklyRegular_coupledShrinkPlaneOp`,
  `not_isCompWeaklyRegular_one_coupledShrinkPlaneOp`,
  `not_isCWWeaklyRegular_coupledShrinkPlaneOp`.
- Theorem 26 (``, ``):
  `IsCWStronglyQuasiNonexpansiveWith.norm_picard_coord_sub_sq_le`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_sub_picard_zero`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_sub_picard_coord_zero`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace_of_isWeaklyRegular`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace`,
  `IsCWStronglyQuasiNonexpansiveWith.existsUnique_tendsto_toWeakSpace_iterate`,
  `IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace_iterate`, `l2CWRegOp`,
  `tendsto_toWeakSpace_iterate_l2CWRegOp`.

## Formalization Notes

A formalization note applies to Fact 25 (``) in Section 3 of `arXiv:2111.02830v2`:
- **Converse direction (`WR → CW-WR`) for coupled operators in ``**: The forward
  implication `CW-WR → WR` holds unconditionally (`IsCWWeaklyRegular.isWeaklyRegular`), and the
  full equivalence holds for decoupled operators `diagOp U` with nonempty coordinate fixed-point
  sets (`isCWWeaklyRegular_diagOp_iff_isWeaklyRegular`), while every CW-NE operator is
  unconditionally CW-WR (`IsCWNonexpansive.isCWWeaklyRegular`). For coupled operators on
  $\mathbb{R}^2$, however, `` constrains only the $j$-th coordinate sequence $x_j^k$,
  so `WR` need not imply `CW-WR` either for bounded linear QNE operators (`skewShiftPlaneOp`:
  $(x_0, x_1) \mapsto (0, x_0)$) or for continuous CW-cutters / CW-sQNE operators
  (`coupledShrinkPlaneOp`: $(x_0, x_1) \mapsto (0, \frac{x_0^2}{1 + x_0^2} x_1)$). The weak
  convergence result Theorem 26 (``) is unaffected, as it uses only the valid forward
  direction `CW-WR → WR` (`IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace`) and already holds
  assuming `WR` alone (`IsCWStronglyQuasiNonexpansiveWith.tendsto_toWeakSpace_of_isWeaklyRegular`).
-/

@[expose] public section

namespace Papers.arxiv_2111_02830

open Filter Function MonotoneOperator Set Topology WithLp
open scoped InnerProductSpace

/-! ### Product Norm and Weak-Topology Bridges on `PiLp 2 H` -/

section PiLpTopologyBridge

variable {J : Type*} {H : J → Type*} [∀ j, TopologicalSpace (H j)]

private lemma tendsto_piLp_iff {α : Type*} {l : Filter α} {x : α → PiLp 2 H} {y : PiLp 2 H} :
    Tendsto x l (𝓝 y) ↔ ∀ j, Tendsto (fun k ↦ x k j) l (𝓝 (y j)) :=
  (PiLp.homeomorph 2 H).isInducing.tendsto_nhds_iff.trans tendsto_pi_nhds

end PiLpTopologyBridge

private lemma tendsto_piLp_zero_iff {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
    {α : Type*} {l : Filter α} {u : α → PiLp 2 H} :
    Tendsto u l (𝓝 0) ↔ ∀ j, Tendsto (fun k ↦ u k j) l (𝓝 0) :=
  tendsto_piLp_iff

section PiLpCoordCLM

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, NormedSpace ℝ (H j)]

private noncomputable def singleLpCLM (j : J) : H j →L[ℝ] PiLp 2 H where
  toFun := singleLp j
  map_add' u v := by
    ext k; rcases eq_or_ne k j with rfl | hkj <;> simp [*]
  map_smul' c u := by
    ext k; rcases eq_or_ne k j with rfl | hkj <;> simp [*]
  cont := continuous_induced_rng.mpr <| continuous_pi fun k ↦ by
    rcases eq_or_ne k j with rfl | hkj
    · simpa only [Function.comp_def, singleLp_same] using continuous_id'
    · simpa only [Function.comp_def, singleLp_of_ne hkj] using continuous_const

@[simp] private lemma singleLpCLM_apply (j : J) (u : H j) :
    singleLpCLM j u = singleLp j u := rfl

end PiLpCoordCLM

section PiLpFintypeSum

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

private lemma sum_singleLpCLM [∀ j, NormedSpace ℝ (H j)] (x : PiLp 2 H) :
    ∑ j, singleLpCLM j (x j) = x := by
  ext k
  rw [ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ k)).elim)).trans (singleLp_same k (x k))
  exact singleLp_of_ne hjk.symm (x j)

end PiLpFintypeSum

section PiLpFiniteWeakBridge

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, NormedSpace ℝ (H j)]

/-- Weak convergence in the finite Banach/Hilbert product `PiLp 2 H` is equivalent to weak
convergence in every factor `H j`. -/
theorem tendsto_toWeakSpace_piLp_two_iff {α : Type*} {l : Filter α} {x : α → PiLp 2 H}
    {y : PiLp 2 H} :
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) l (𝓝 (toWeakSpace ℝ (PiLp 2 H) y)) ↔
      ∀ j, Tendsto (fun k ↦ toWeakSpace ℝ (H j) (x k j)) l (𝓝 (toWeakSpace ℝ (H j) (y j))) := by
  let _ : Fintype J := Fintype.ofFinite J
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  simp_rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro hx j g
    exact hx (g.comp (PiLp.proj (𝕜 := ℝ) 2 H j))
  · intro hcoord f
    have hsum : Tendsto (fun k ↦ ∑ j : J, (f.comp (singleLpCLM j)) (x k j)) l
        (𝓝 (∑ j : J, (f.comp (singleLpCLM j)) (y j))) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ hcoord j (f.comp (singleLpCLM j))
    have heval : ∀ z : PiLp 2 H, ∑ j : J, (f.comp (singleLpCLM j)) (z j) = f z := fun z ↦ by
      simp only [ContinuousLinearMap.comp_apply]
      rw [← map_sum, sum_singleLpCLM]
    rw [heval y] at hsum
    exact hsum.congr fun k ↦ heval (x k)

end PiLpFiniteWeakBridge

/-! ### Componental and Global Weak Regularity -/

section CompAndGlobalWeakRegularity

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *$j$-weakly regular* ($j$-WR) if whenever
$x_j^k \rightharpoonup y_j$ weakly in $H_j$ and $\|(T(x^k))_j - x_j^k\|_j \to 0$, one has
$y \in \mathrm{Fix}^j T$. -/
def IsCompWeaklyRegular (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
    Tendsto (fun k ↦ toWeakSpace ℝ (H j) (x k j)) atTop (𝓝 (toWeakSpace ℝ (H j) (y j))) →
    Tendsto (fun k ↦ T (x k) j - x k j) atTop (𝓝 0) →
    y ∈ compFixedPoints j T

theorem isCompWeaklyRegular_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompWeaklyRegular j T =
      (∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
        Tendsto (fun k ↦ toWeakSpace ℝ (H j) (x k j)) atTop (𝓝 (toWeakSpace ℝ (H j) (y j))) →
        Tendsto (fun k ↦ T (x k) j - x k j) atTop (𝓝 0) →
        y ∈ compFixedPoints j T) := rfl

@[simp, grind =] theorem isCompWeaklyRegular_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompWeaklyRegular j T ↔
      ∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
        Tendsto (fun k ↦ toWeakSpace ℝ (H j) (x k j)) atTop (𝓝 (toWeakSpace ℝ (H j) (y j))) →
        Tendsto (fun k ↦ T (x k) j - x k j) atTop (𝓝 0) →
        y ∈ compFixedPoints j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ is *componentwise weakly regular* (CW-WR) if it is
$j$-weakly regular for every $j \in J$. -/
def IsCWWeaklyRegular (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompWeaklyRegular j T

theorem isCWWeaklyRegular_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWWeaklyRegular T = ∀ j, IsCompWeaklyRegular j T := rfl

@[simp, grind =] theorem isCWWeaklyRegular_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWWeaklyRegular T ↔ ∀ j, IsCompWeaklyRegular j T := Iff.rfl

/-- An operator $T : \mathcal{H} \to \mathcal{H}$ on `PiLp 2 H` is *weakly regular* (WR) if whenever
$x^k \rightharpoonup y$ weakly in $\mathcal{H}$ and $T(x^k) - x^k \to 0$ in `PiLp 2 H`, one has
$y \in \mathrm{Fix}(T)$. -/
def IsWeaklyRegular (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop (𝓝 (toWeakSpace ℝ (PiLp 2 H) y)) →
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
    y ∈ Function.fixedPoints T

theorem isWeaklyRegular_def (T : PiLp 2 H → PiLp 2 H) :
    IsWeaklyRegular T =
      (∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
          (𝓝 (toWeakSpace ℝ (PiLp 2 H) y)) →
        Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
        y ∈ Function.fixedPoints T) := rfl

@[simp, grind =] theorem isWeaklyRegular_iff {T : PiLp 2 H → PiLp 2 H} :
    IsWeaklyRegular T ↔
      ∀ (x : ℕ → PiLp 2 H) (y : PiLp 2 H),
        Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
          (𝓝 (toWeakSpace ℝ (PiLp 2 H) y)) →
        Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) →
        y ∈ Function.fixedPoints T := Iff.rfl

/-- Every $j$-nonexpansive operator is $j$-weakly regular via Browder's demiclosedness theorem
applied to the $1$-Lipschitz coordinate operator `componentOp T j`. -/
theorem IsCompNonexpansive.isCompWeaklyRegular {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) : IsCompWeaklyRegular j T := by
  intro x y hw hres
  have hdemi : IsWeaklyDemiclosedAtZero (componentOp T j) :=
    hT.lipschitzWith_one_componentOp.isWeaklyDemiclosedAtZero
  have hres' : Tendsto (fun k ↦ x k j - componentOp T j (x k j)) atTop (𝓝 0) := by
    have hneg := hres.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun k ↦ ?_
    rw [hT.componentOp_apply_coord (x k), neg_sub]
  have hfix : y j ∈ Function.fixedPoints (componentOp T j) :=
    hdemi (fun k ↦ x k j) (y j) hw hres'
  rw [mem_compFixedPoints_iff, ← hT.componentOp_apply_coord y]
  exact Function.mem_fixedPoints_iff.mp hfix

/-- Every componentwise nonexpansive operator is componentwise weakly regular. -/
theorem IsCWNonexpansive.isCWWeaklyRegular {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWNonexpansive T) : IsCWWeaklyRegular T :=
  fun j ↦ (hT j).isCompWeaklyRegular

/-- Every $j$-firmly nonexpansive operator is $j$-weakly regular. -/
theorem IsCompFirmlyNonexpansive.isCompWeaklyRegular {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompFirmlyNonexpansive j T) : IsCompWeaklyRegular j T :=
  hT.isCompNonexpansive.isCompWeaklyRegular

/-- Every componentwise firmly nonexpansive operator is componentwise weakly regular. -/
theorem IsCWFirmlyNonexpansive.isCWWeaklyRegular {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWFirmlyNonexpansive T) : IsCWWeaklyRegular T :=
  hT.isCWNonexpansive.isCWWeaklyRegular

/-- A diagonal operator `diagOp U` is $j$-weakly regular if and only if $U_j$ is weakly demiclosed
at zero. -/
@[grind =] theorem isCompWeaklyRegular_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompWeaklyRegular j (diagOp U) ↔ IsWeaklyDemiclosedAtZero (U j) := by
  constructor
  · intro h u v hw hres
    have hw' : Tendsto (fun k ↦ toWeakSpace ℝ (H j) (singleLp j (u k) j)) atTop
        (𝓝 (toWeakSpace ℝ (H j) (singleLp j v j))) := by
      simpa only [singleLp_same] using hw
    have hres' : Tendsto (fun k ↦ diagOp U (singleLp j (u k)) j - singleLp j (u k) j)
        atTop (𝓝 0) := by
      have hneg := hres.neg
      rw [neg_zero] at hneg
      refine hneg.congr fun k ↦ ?_
      simp only [diagOp_apply, singleLp_same, neg_sub]
    have hmem := h (fun k ↦ singleLp j (u k)) (singleLp j v) hw' hres'
    simpa only [mem_compFixedPoints_diagOp_iff, singleLp_same] using hmem
  · intro hU x y hw hres
    have hres' : Tendsto (fun k ↦ x k j - U j (x k j)) atTop (𝓝 0) := by
      have hneg := hres.neg
      rw [neg_zero] at hneg
      exact hneg.congr fun k ↦ by simp only [diagOp_apply, neg_sub]
    exact mem_compFixedPoints_diagOp_iff.mpr (hU (fun k ↦ x k j) (y j) hw hres')

/-- A diagonal operator `diagOp U` is componentwise weakly regular if and only if every $U_j$ is
weakly demiclosed at zero. -/
@[grind =] theorem isCWWeaklyRegular_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWWeaklyRegular (diagOp U) ↔ ∀ j, IsWeaklyDemiclosedAtZero (U j) :=
  forall_congr' fun _ ↦ isCompWeaklyRegular_diagOp_iff

/-- `assembleOp S` is $j$-weakly regular if and only if $S_j$ is $j$-weakly regular. -/
@[grind =] theorem isCompWeaklyRegular_assembleOp_iff {j : J} {S : J → PiLp 2 H → PiLp 2 H} :
    IsCompWeaklyRegular j (assembleOp S) ↔ IsCompWeaklyRegular j (S j) := Iff.rfl

/-- `assembleOp S` is componentwise weakly regular if and only if each $S_j$ is $j$-weakly
regular. -/
@[grind =] theorem isCWWeaklyRegular_assembleOp_iff {S : J → PiLp 2 H → PiLp 2 H} :
    IsCWWeaklyRegular (assembleOp S) ↔ ∀ j, IsCompWeaklyRegular j (S j) := Iff.rfl

end CompAndGlobalWeakRegularity

section FintypeDemiclosedBridge

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- Weak regularity of $T$ on `PiLp 2 H` is equivalent to demiclosedness of $\mathrm{Id} - T$ at
zero (`IsWeaklyDemiclosedAtZero T`). -/
theorem isWeaklyRegular_iff_isWeaklyDemiclosedAtZero {T : PiLp 2 H → PiLp 2 H} :
    IsWeaklyRegular T ↔ IsWeaklyDemiclosedAtZero T := by
  rw [isWeaklyRegular_iff, isWeaklyDemiclosedAtZero_iff]
  refine forall₂_congr fun x y ↦ imp_congr_right fun _ ↦ imp_congr_left ?_
  constructor <;> intro h
  · have hneg := h.neg; rw [neg_zero] at hneg
    exact hneg.congr fun k ↦ neg_sub (T (x k)) (x k)
  · have hneg := h.neg; rw [neg_zero] at hneg
    exact hneg.congr fun k ↦ neg_sub (x k) (T (x k))

/-- Every globally $1$-Lipschitz operator on `PiLp 2 H` is weakly regular. -/
theorem isWeaklyRegular_of_lipschitzWith_one {T : PiLp 2 H → PiLp 2 H}
    (hT : LipschitzWith 1 T) : IsWeaklyRegular T :=
  isWeaklyRegular_iff_isWeaklyDemiclosedAtZero.mpr hT.isWeaklyDemiclosedAtZero

end FintypeDemiclosedBridge

section FiniteFact25

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- **Componentwise weak regularity implies global weak regularity**: if $T$ is CW-WR on
`PiLp 2 H`, then $T$ is WR (requiring no quasi-nonexpansiveness hypothesis). -/
theorem IsCWWeaklyRegular.isWeaklyRegular {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWWeaklyRegular T) : IsWeaklyRegular T := by
  intro x y hw hres
  have hw_coord := tendsto_toWeakSpace_piLp_two_iff.mp hw
  have hres_coord := tendsto_piLp_zero_iff.mp hres
  rw [fixedPoints_eq_iInter_compFixedPoints, mem_iInter]
  exact fun j ↦ hT j x y (hw_coord j) (hres_coord j)

/-- Every componentwise nonexpansive operator on a finite product `PiLp 2 H` is globally weakly
regular. -/
theorem IsCWNonexpansive.isWeaklyRegular {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWNonexpansive T) : IsWeaklyRegular T :=
  hT.isCWWeaklyRegular.isWeaklyRegular

/-- **Decoupled equivalence of CW-WR and WR**: for a diagonal operator `diagOp U` whose coordinate
operators $U_j : H_j \to H_j$ each admit at least one fixed point, `diagOp U` is componentwise
weakly regular if and only if `diagOp U` is globally weakly regular. -/
theorem isCWWeaklyRegular_diagOp_iff_isWeaklyRegular {U : ∀ j, H j → H j}
    (hfix : ∀ j, (Function.fixedPoints (U j)).Nonempty) :
    IsCWWeaklyRegular (diagOp U) ↔ IsWeaklyRegular (diagOp U) := by
  refine ⟨IsCWWeaklyRegular.isWeaklyRegular, fun hWR j x y hw hres ↦ ?_⟩
  let z : PiLp 2 H := toLp 2 fun i ↦ (hfix i).some
  have hz : ∀ i, U i (z i) = z i := fun i ↦ Function.mem_fixedPoints_iff.mp (hfix i).some_mem
  let x' : ℕ → PiLp 2 H := fun k ↦ updateLp z j (x k j)
  let y' : PiLp 2 H := updateLp z j (y j)
  have hw' : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x' k)) atTop
      (𝓝 (toWeakSpace ℝ (PiLp 2 H) y')) := by
    rw [tendsto_toWeakSpace_piLp_two_iff]
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simpa only [x', y', updateLp_same] using hw
    · simp only [x', y', updateLp_of_ne _ hij]
      exact tendsto_const_nhds
  have hres' : Tendsto (fun k ↦ diagOp U (x' k) - x' k) atTop (𝓝 0) := by
    rw [tendsto_piLp_zero_iff]
    intro i
    rcases eq_or_ne i j with rfl | hij
    · simpa only [x', PiLp.sub_apply, diagOp_apply, updateLp_same] using hres
    · simp only [x', PiLp.sub_apply, diagOp_apply, updateLp_of_ne _ hij, hz i, sub_self]
      exact tendsto_const_nhds
  have hy' : y' ∈ Function.fixedPoints (diagOp U) := hWR x' y' hw' hres'
  have hy'j : y' ∈ compFixedPoints j (diagOp U) := mem_compFixedPoints_of_mem_fixedPoints hy' j
  rw [mem_compFixedPoints_diagOp_iff] at hy'j ⊢
  simpa only [y', updateLp_same] using hy'j

end FiniteFact25

/-! ### Planar Counterexamples to `WR → CW-WR` for Coupled QNE and CW-sQNE Operators -/

section PlanarRegularityCounterexamples

/-- Bounded linear shift operator $(x_0, x_1) \mapsto (0, x_0)$ on `EuclideanSpace ℝ (Fin 2)`. -/
def skewShiftPlaneOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![0, x 0]

theorem skewShiftPlaneOp_def :
    skewShiftPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦ toLp 2 ![0, x 0] := rfl

@[simp, grind =] theorem skewShiftPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    skewShiftPlaneOp x 0 = 0 := rfl

@[simp, grind =] theorem skewShiftPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    skewShiftPlaneOp x 1 = x 0 := rfl

/-- The global fixed-point set of `skewShiftPlaneOp` is `{0}`. -/
theorem fixedPoints_skewShiftPlaneOp :
    Function.fixedPoints skewShiftPlaneOp = {0} := by
  ext z
  simp only [Function.mem_fixedPoints_iff, mem_singleton_iff]
  constructor
  · intro hz
    have hz0 : z 0 = 0 := by
      have h0 := congrArg (fun u ↦ u 0) hz
      simpa only [skewShiftPlaneOp_apply_zero] using h0.symm
    have hz1 : z 1 = 0 := by
      have h1 := congrArg (fun u ↦ u 1) hz
      rw [skewShiftPlaneOp_apply_one, hz0] at h1
      exact h1.symm
    ext j; fin_cases j <;> simp [hz0, hz1]
  · rintro rfl
    ext j; fin_cases j <;> simp

/-- `skewShiftPlaneOp` is globally $1$-Lipschitz (nonexpansive) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem lipschitzWith_one_skewShiftPlaneOp : LipschitzWith 1 skewShiftPlaneOp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖skewShiftPlaneOp x - skewShiftPlaneOp y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, skewShiftPlaneOp_apply_zero, skewShiftPlaneOp_apply_one, sub_self,
      Real.norm_eq_abs, abs_zero]
    nlinarith [sq_nonneg |x 1 - y 1|]
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

/-- `skewShiftPlaneOp` is a fixed-point-nonempty quasi-nonexpansive (QNE) operator. -/
theorem isFixedQuasiNonexpansive_skewShiftPlaneOp :
    IsFixedQuasiNonexpansive skewShiftPlaneOp :=
  ⟨⟨0, by rw [fixedPoints_skewShiftPlaneOp]; exact mem_singleton 0⟩,
    lipschitzWith_one_skewShiftPlaneOp.isQuasiNonexpansive⟩

/-- `skewShiftPlaneOp` is globally weakly regular (WR) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isWeaklyRegular_skewShiftPlaneOp : IsWeaklyRegular skewShiftPlaneOp :=
  isWeaklyRegular_of_lipschitzWith_one lipschitzWith_one_skewShiftPlaneOp

/-- `skewShiftPlaneOp` fails to be $1$-weakly regular: for $x^k = (0, 0)$ and $y = (1, 0)$,
$x_1^k = 0 \rightharpoonup 0 = y_1$ and $(T(x^k))_1 - x_1^k = 0 \to 0$, yet
$(T(y))_1 = 1 \ne 0 = y_1$. -/
theorem not_isCompWeaklyRegular_one_skewShiftPlaneOp :
    ¬ IsCompWeaklyRegular (1 : Fin 2) skewShiftPlaneOp := by
  intro h
  let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have hy1 : y 1 = 0 := rfl
  have hw : Tendsto (fun _ : ℕ ↦ toWeakSpace ℝ ℝ ((0 : EuclideanSpace ℝ (Fin 2)) 1)) atTop
      (𝓝 (toWeakSpace ℝ ℝ (y 1))) := by
    rw [hy1]; exact tendsto_const_nhds
  have hres : Tendsto (fun _ : ℕ ↦ skewShiftPlaneOp 0 1 - (0 : EuclideanSpace ℝ (Fin 2)) 1)
      atTop (𝓝 0) := by
    simp only [skewShiftPlaneOp_apply_one, PiLp.zero_apply, sub_self]
    exact tendsto_const_nhds
  have hmem := h (fun _ ↦ 0) y hw hres
  rw [mem_compFixedPoints_iff, skewShiftPlaneOp_apply_one, hy1] at hmem
  norm_num [y, PiLp.toLp_apply] at hmem

/-- Consequently, the QNE and WR operator `skewShiftPlaneOp` is not componentwise weakly regular. -/
theorem not_isCWWeaklyRegular_skewShiftPlaneOp : ¬ IsCWWeaklyRegular skewShiftPlaneOp :=
  fun h ↦ not_isCompWeaklyRegular_one_skewShiftPlaneOp (h 1)

/-- Coupled nonlinear operator $(x_0, x_1) \mapsto (0, \frac{x_0^2}{1 + x_0^2} x_1)$ on
`EuclideanSpace ℝ (Fin 2)`, which is continuous, a CW-cutter (hence CW-sQNE, CW-QNE, and QNE), and
globally WR, yet not $1$-WR or CW-WR. -/
noncomputable def coupledShrinkPlaneOp (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![0, (x 0 ^ 2 / (1 + x 0 ^ 2)) * x 1]

theorem coupledShrinkPlaneOp_def :
    coupledShrinkPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ![0, (x 0 ^ 2 / (1 + x 0 ^ 2)) * x 1] := rfl

@[simp, grind =] theorem coupledShrinkPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coupledShrinkPlaneOp x 0 = 0 := rfl

@[simp, grind =] theorem coupledShrinkPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coupledShrinkPlaneOp x 1 = (x 0 ^ 2 / (1 + x 0 ^ 2)) * x 1 := rfl

/-- `coupledShrinkPlaneOp` is a componentwise cutter on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCWCutter_coupledShrinkPlaneOp : IsCWCutter coupledShrinkPlaneOp := by
  intro j; fin_cases j
  · dsimp only; simp only [Fin.zero_eta]
    refine ⟨⟨0, by simp⟩, fun x z hz ↦ ?_⟩
    rw [mem_compFixedPoints_iff, coupledShrinkPlaneOp_apply_zero] at hz
    simp [← hz]
  · dsimp only; simp only [Fin.mk_one]
    refine ⟨⟨0, by simp⟩, fun x z hz ↦ ?_⟩
    rw [mem_compFixedPoints_iff, coupledShrinkPlaneOp_apply_one] at hz
    have hden_pos : 0 < 1 + z 0 ^ 2 := by positivity
    have hz1 : z 1 = 0 := by
      have hdiff : z 1 / (1 + z 0 ^ 2) = 0 := by
        have hne : 1 + z 0 ^ 2 ≠ 0 := hden_pos.ne'
        field_simp [hne] at hz ⊢
        linarith
      exact (div_eq_zero_iff.mp hdiff).resolve_right hden_pos.ne'
    set c : ℝ := x 0 ^ 2 / (1 + x 0 ^ 2)
    have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
    have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [coupledShrinkPlaneOp_apply_one, hz1, RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1)) (sq_nonneg (x 1))]

/-- `coupledShrinkPlaneOp` is componentwise strictly quasi-nonexpansive (CW-sQNE). -/
theorem isCWStrictlyQuasiNonexpansive_coupledShrinkPlaneOp :
    IsCWStrictlyQuasiNonexpansive coupledShrinkPlaneOp :=
  isCWCutter_coupledShrinkPlaneOp.isCWStrictlyQuasiNonexpansive

/-- `coupledShrinkPlaneOp` is componentwise quasi-nonexpansive (CW-QNE). -/
theorem isCWQuasiNonexpansive_coupledShrinkPlaneOp :
    IsCWQuasiNonexpansive coupledShrinkPlaneOp :=
  isCWCutter_coupledShrinkPlaneOp.isCWQuasiNonexpansive

/-- `coupledShrinkPlaneOp` is fixed-point-nonempty quasi-nonexpansive (QNE). -/
theorem isFixedQuasiNonexpansive_coupledShrinkPlaneOp :
    IsFixedQuasiNonexpansive coupledShrinkPlaneOp :=
  isCWQuasiNonexpansive_coupledShrinkPlaneOp.isFixedQuasiNonexpansive

/-- `coupledShrinkPlaneOp` is globally weakly regular (WR) on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isWeaklyRegular_coupledShrinkPlaneOp : IsWeaklyRegular coupledShrinkPlaneOp := by
  intro x y hw hres
  have hw_coord := tendsto_toWeakSpace_piLp_two_iff.mp hw
  have hres_coord := tendsto_piLp_zero_iff.mp hres
  have hx0 : Tendsto (fun k ↦ x k 0) atTop (𝓝 (y 0)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hw_coord 0))
      (ContinuousLinearMap.id ℝ ℝ)
  have hx1 : Tendsto (fun k ↦ x k 1) atTop (𝓝 (y 1)) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hw_coord 1))
      (ContinuousLinearMap.id ℝ ℝ)
  have hy0 : y 0 = 0 := by
    have h0_lim : Tendsto (fun k ↦ coupledShrinkPlaneOp (x k) 0 - x k 0) atTop (𝓝 (-y 0)) := by
      simpa only [coupledShrinkPlaneOp_apply_zero, zero_sub] using hx0.neg
    have hneg0 : -y 0 = 0 := tendsto_nhds_unique h0_lim (hres_coord 0)
    linarith
  have hy1 : y 1 = 0 := by
    have hden_ne : 1 + y 0 ^ 2 ≠ 0 := by positivity
    have hfrac : Tendsto (fun k ↦ x k 0 ^ 2 / (1 + x k 0 ^ 2)) atTop
        (𝓝 (y 0 ^ 2 / (1 + y 0 ^ 2))) :=
      (hx0.pow 2).div (tendsto_const_nhds.add (hx0.pow 2)) hden_ne
    have h1_lim : Tendsto (fun k ↦ coupledShrinkPlaneOp (x k) 1 - x k 1) atTop
        (𝓝 ((y 0 ^ 2 / (1 + y 0 ^ 2)) * y 1 - y 1)) :=
      (hfrac.mul hx1).sub hx1
    have h1_eq : (y 0 ^ 2 / (1 + y 0 ^ 2)) * y 1 - y 1 = 0 :=
      tendsto_nhds_unique h1_lim (hres_coord 1)
    rw [hy0] at h1_eq
    norm_num at h1_eq
    linarith
  have hy_zero : y = 0 := by
    ext j; fin_cases j <;> simp [hy0, hy1]
  rw [hy_zero, Function.mem_fixedPoints_iff]
  ext j; fin_cases j <;> simp

/-- `coupledShrinkPlaneOp` fails to be $1$-weakly regular: along $x^k = (k, 1)$ and $y = (0, 1)$,
$x_1^k = 1 \rightharpoonup 1 = y_1$ and $(T(x^k))_1 - x_1^k = -\frac{1}{1 + k^2} \to 0$, yet
$(T(y))_1 = 0 \ne 1 = y_1$. -/
theorem not_isCompWeaklyRegular_one_coupledShrinkPlaneOp :
    ¬ IsCompWeaklyRegular (1 : Fin 2) coupledShrinkPlaneOp := by
  intro h
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ toLp 2 ![(k : ℝ), 1]
  let y : EuclideanSpace ℝ (Fin 2) := toLp 2 ![0, 1]
  have hw : Tendsto (fun k ↦ toWeakSpace ℝ ℝ (x k 1)) atTop (𝓝 (toWeakSpace ℝ ℝ (y 1))) :=
    tendsto_const_nhds
  have hinv : Tendsto (fun k : ℕ ↦ 1 / (1 + (k : ℝ) ^ 2)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ by positivity) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    refine one_div_le_one_div_of_le (by positivity) ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hk0)
      nlinarith
  have hres : Tendsto (fun k ↦ coupledShrinkPlaneOp (x k) 1 - x k 1) atTop (𝓝 0) := by
    have hneg := hinv.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun k ↦ ?_
    simp only [x, coupledShrinkPlaneOp_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one]
    have hden : 1 + (k : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hden]
    ring
  have hmem := h x y hw hres
  rw [mem_compFixedPoints_iff, coupledShrinkPlaneOp_apply_one] at hmem
  norm_num [y, PiLp.toLp_apply] at hmem

/-- Consequently, the continuous CW-cutter / CW-sQNE and WR operator `coupledShrinkPlaneOp` is not
componentwise weakly regular. -/
theorem not_isCWWeaklyRegular_coupledShrinkPlaneOp :
    ¬ IsCWWeaklyRegular coupledShrinkPlaneOp :=
  fun h ↦ not_isCompWeaklyRegular_one_coupledShrinkPlaneOp (h 1)

end PlanarRegularityCounterexamples

/-! ### Weak Convergence of Componentwise Strongly Quasi-Nonexpansive Iterations -/

namespace IsCWStronglyQuasiNonexpansiveWith

section CoordDescent

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Coordinatewise one-step squared-norm descent along a componentwise Picard sequence
$x_j^{k+1} = (T(x^k))_j$ of an $r$-CW-SQNE operator $T$: for every $z \in \mathrm{Fix}^j T$,
$\|x_j^{k+1} - z_j\|_j^2 \le \|x_j^k - z_j\|_j^2 - r_j \|(T(x^k))_j - x_j^k\|_j^2$. -/
theorem norm_picard_coord_sub_sq_le {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = T (x k) j) (k : ℕ) (j : J)
    {z : PiLp 2 H} (hz : z ∈ compFixedPoints j T) :
    ‖x (k + 1) j - z j‖ ^ 2 ≤ ‖x k j - z j‖ ^ 2 - r j * ‖T (x k) j - x k j‖ ^ 2 := by
  rw [hx k j]
  exact (hT j).2.2 (x k) z hz

end CoordDescent

section AsymptoticRegularity

private lemma eq_krasnoselskiiMann_one {J : Type*} {H : J → Type*}
    [∀ j, AddCommGroup (H j)] [∀ j, Module ℝ (H j)]
    {T : PiLp 2 H → PiLp 2 H} {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = T (x k) j) (k : ℕ) :
    x k = krasnoselskiiMann T (fun _ ↦ 1) (x 0) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    ext j
    rw [hx k j, ih, krasnoselskiiMann_succ, sub_self, zero_smul, zero_add, one_smul]

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- Global asymptotic regularity $T(x^k) - x^k \to 0$ for any Picard sequence
$x_j^{k+1} = (T(x^k))_j$ of an $r$-CW-SQNE operator $T$ on `PiLp 2 H`. -/
theorem tendsto_sub_picard_zero {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = T (x k) j) :
    Tendsto (fun k ↦ T (x k) - x k) atTop (𝓝 0) := by
  let _ : Fintype J := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · rw [tendsto_piLp_zero_iff]
    exact fun j ↦ isEmptyElim j
  · have : Nonempty J := hNonempty
    obtain ⟨hρ, hfix, hsqne⟩ := hT.isFixedStronglyQuasiNonexpansiveWith
    set ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hkm := tendsto_sub_krasnoselskiiMann_zero_of_isStronglyQuasiNonexpansive
      hsqne hfix (γ := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, by linarith⟩)
      ⟨ρ, hρ, fun _ ↦ by ring_nf; exact le_rfl⟩ (x 0)
    have hneg := hkm.neg
    rw [neg_zero] at hneg
    refine hneg.congr fun k ↦ ?_
    rw [← eq_krasnoselskiiMann_one hx k, neg_sub]

/-- Coordinatewise asymptotic regularity $\|(T(x^k))_j - x_j^k\|_j \to 0$ for any Picard sequence
$x_j^{k+1} = (T(x^k))_j$ of an $r$-CW-SQNE operator $T$. -/
theorem tendsto_sub_picard_coord_zero {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) {x : ℕ → PiLp 2 H}
    (hx : ∀ k j, x (k + 1) j = T (x k) j) (j : J) :
    Tendsto (fun k ↦ T (x k) j - x k j) atTop (𝓝 0) :=
  tendsto_piLp_zero_iff.mp (hT.tendsto_sub_picard_zero hx) j

end AsymptoticRegularity

section WeakConvergence

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)] [∀ j, CompleteSpace (H j)]

/-- **Weak convergence of $r$-CW-SQNE Picard iterations under global weak regularity**: if $T$ is
$r$-CW-SQNE and globally WR on `PiLp 2 H`, then any sequence satisfying $x_j^{k+1} = (T(x^k))_j$
for all $k \ge 0$ and $j \in J$ converges weakly to a unique fixed point
$x^* \in \mathrm{Fix}(T)$. -/
theorem existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular {r : J → ℝ}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCWStronglyQuasiNonexpansiveWith r T)
    (hWR : IsWeaklyRegular T) {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = T (x k) j) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  let _ : Fintype J := Fintype.ofFinite J
  rcases isEmpty_or_nonempty J with hEmpty | hNonempty
  · have hsub : ∀ u v : PiLp 2 H, u = v := fun _ _ ↦ PiLp.ext fun j ↦ isEmptyElim j
    refine ⟨0, ⟨Function.mem_fixedPoints_iff.mpr (hsub _ _), ?_⟩, fun y _ ↦ hsub y 0⟩
    have hconst : (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) =
        fun _ ↦ toWeakSpace ℝ (PiLp 2 H) 0 := funext fun k ↦ congrArg _ (hsub (x k) 0)
    rw [hconst]
    exact tendsto_const_nhds
  · have : Nonempty J := hNonempty
    obtain ⟨hρ, hfix, hsqne⟩ := hT.isFixedStronglyQuasiNonexpansiveWith
    set ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
    have hdemi : IsWeaklyDemiclosedAtZero T :=
      isWeaklyRegular_iff_isWeaklyDemiclosedAtZero.mp hWR
    obtain ⟨xStar, ⟨hxFix, hxLim⟩, hxUniq⟩ :=
      existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isStronglyQuasiNonexpansive
        hsqne hfix hdemi (γ := fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, by linarith⟩)
        ⟨ρ, hρ, fun _ ↦ by ring_nf; exact le_rfl⟩ (x 0)
    have hlim' : Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
      hxLim.congr fun k ↦ by rw [← eq_krasnoselskiiMann_one hx k]
    refine ⟨xStar, ⟨hxFix, hlim'⟩, fun y ⟨hyFix, hyLim⟩ ↦ hxUniq y ⟨hyFix, ?_⟩⟩
    exact hyLim.congr fun k ↦ by rw [eq_krasnoselskiiMann_one hx k]

/-- Existential weak convergence of $r$-CW-SQNE Picard iterations under global weak regularity. -/
theorem tendsto_toWeakSpace_of_isWeaklyRegular {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hWR : IsWeaklyRegular T)
    {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = T (x k) j) :
    ∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  obtain ⟨xStar, ⟨hxFix, hxLim⟩, -⟩ :=
    hT.existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular hWR hx
  exact ⟨xStar, hxFix, hxLim⟩

/-- **Weak convergence of $r$-CW-SQNE and CW-WR Picard iterations (with uniqueness)**: if $T$ is
$r$-CW-SQNE and CW-WR on `PiLp 2 H`, then any sequence generated by $x_j^{k+1} = (T(x^k))_j$
($k \ge 0$, $j \in J$) converges weakly to a unique fixed point $x^* \in \mathrm{Fix}(T)$. -/
theorem existsUnique_tendsto_toWeakSpace {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hCWWR : IsCWWeaklyRegular T)
    {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = T (x k) j) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  hT.existsUnique_tendsto_toWeakSpace_of_isWeaklyRegular hCWWR.isWeaklyRegular hx

/-- **Weak convergence of $r$-CW-SQNE and CW-WR Picard iterations**: if $T$ is $r$-CW-SQNE and
CW-WR on `PiLp 2 H`, then any sequence generated by $x_j^{k+1} = (T(x^k))_j$ ($k \ge 0$, $j \in J$)
converges weakly to some $x^* \in \mathrm{Fix}(T)$. -/
theorem tendsto_toWeakSpace {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hCWWR : IsCWWeaklyRegular T)
    {x : ℕ → PiLp 2 H} (hx : ∀ k j, x (k + 1) j = T (x k) j) :
    ∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  hT.tendsto_toWeakSpace_of_isWeaklyRegular hCWWR.isWeaklyRegular hx

/-- Vector-recurrence specialization (`∀ k, x (k + 1) = T (x k)`) of
`existsUnique_tendsto_toWeakSpace`. -/
theorem existsUnique_tendsto_toWeakSpace_of_eq {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hCWWR : IsCWWeaklyRegular T)
    {x : ℕ → PiLp 2 H} (hx : ∀ k, x (k + 1) = T (x k)) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (x k)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  hT.existsUnique_tendsto_toWeakSpace hCWWR fun k j ↦ congrArg (fun z ↦ z j) (hx k)

/-- Explicit iterate specialization (`k ↦ T^[k] x₀`) of `existsUnique_tendsto_toWeakSpace`. -/
theorem existsUnique_tendsto_toWeakSpace_iterate {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hCWWR : IsCWWeaklyRegular T)
    (x₀ : PiLp 2 H) :
    ∃! xStar : PiLp 2 H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (T^[k] x₀)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) :=
  hT.existsUnique_tendsto_toWeakSpace_of_eq hCWWR fun k ↦ Function.iterate_succ_apply' T k x₀

/-- Explicit iterate specialization (`k ↦ T^[k] x₀`) of `tendsto_toWeakSpace`. -/
theorem tendsto_toWeakSpace_iterate {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hCWWR : IsCWWeaklyRegular T)
    (x₀ : PiLp 2 H) :
    ∃ xStar ∈ Function.fixedPoints T,
      Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 H) (T^[k] x₀)) atTop
        (𝓝 (toWeakSpace ℝ (PiLp 2 H) xStar)) := by
  obtain ⟨xStar, ⟨hxFix, hxLim⟩, -⟩ := hT.existsUnique_tendsto_toWeakSpace_iterate hCWWR x₀
  exact ⟨xStar, hxFix, hxLim⟩

end WeakConvergence

end IsCWStronglyQuasiNonexpansiveWith

/-! ### Infinite-Dimensional Hilbert Witness on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ -/

section InfiniteDimensionalRegularityWitness

/-- Componentwise-relaxed operator on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with
anisotropic relaxation vector $(\frac{1}{2}, \frac{3}{2})$ toward the nonzero anchor
$(\mathrm{single}(0, 1), 0)$. -/
noncomputable def l2CWRegOp :
    PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) →
      PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) :=
  cwRelaxOp ![1 / 2, 3 / 2] (fun _ ↦ singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ)))

theorem l2CWRegOp_def :
    l2CWRegOp = cwRelaxOp ![1 / 2, 3 / 2]
      (fun _ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) ↦
        singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ))) := rfl

private lemma isCWFirmlyNonexpansive_const_anchor :
    IsCWFirmlyNonexpansive
      (fun _ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) ↦
        singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ))) :=
  fun _ _ _ ↦ by simp

/-- `l2CWRegOp` is $r$-CW-SQNE on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$ with distinct
positive coordinate moduli $r = (3, \frac{1}{3})$. -/
theorem isCWStronglyQuasiNonexpansiveWith_l2CWRegOp :
    IsCWStronglyQuasiNonexpansiveWith ![3, 1 / 3] l2CWRegOp := by
  have hcut : IsCWCutter
      (fun _ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2) ↦
        singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ))) :=
    isCWFirmlyNonexpansive_const_anchor.isCWCutter
      ⟨singleLp 0 (lp.single 2 0 1), rfl⟩
  have hy : ∀ j : Fin 2, (![1 / 2, 3 / 2] : Fin 2 → ℝ) j ∈ Set.Ioo 0 2 := by
    intro j; fin_cases j <;> norm_num
  have hsq := hcut.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp hy
  have hr : (fun j : Fin 2 ↦
      (2 - (![1 / 2, 3 / 2] : Fin 2 → ℝ) j) / (![1 / 2, 3 / 2] : Fin 2 → ℝ) j) = ![3, 1 / 3] := by
    ext j; fin_cases j <;> norm_num
  rwa [hr] at hsq

/-- `l2CWRegOp` is componentwise nonexpansive on $\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem isCWNonexpansive_l2CWRegOp : IsCWNonexpansive l2CWRegOp := by
  intro j
  have hrel := isCompFirmlyNonexpansive_iff_forall_relaxOp.mp
    (isCWFirmlyNonexpansive_const_anchor j) ((![1 / 2, 3 / 2] : Fin 2 → ℝ) j)
    (by fin_cases j <;> norm_num)
  intro x y
  simpa only [l2CWRegOp_def, cwRelaxOp_apply, relaxOp_apply, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply] using hrel x y

/-- `l2CWRegOp` is componentwise weakly regular on
$\ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$. -/
theorem isCWWeaklyRegular_l2CWRegOp : IsCWWeaklyRegular l2CWRegOp :=
  isCWNonexpansive_l2CWRegOp.isCWWeaklyRegular

/-- The unique global fixed point of `l2CWRegOp` is the nonzero anchor
`singleLp 0 (lp.single 2 0 1)`. -/
theorem fixedPoints_l2CWRegOp :
    Function.fixedPoints l2CWRegOp = {singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ))} := by
  rw [l2CWRegOp_def, fixedPoints_cwRelaxOp (by intro j; fin_cases j <;> norm_num)]
  ext z
  simp only [Function.mem_fixedPoints_iff, mem_singleton_iff, eq_comm]

/-- For every initial point $x_0 \in \ell^2(\mathbb{N}) \times \ell^2(\mathbb{N})$, the Picard
iterates `l2CWRegOp^[k] x₀` converge weakly to `singleLp 0 (lp.single 2 0 1)`. -/
theorem tendsto_toWeakSpace_iterate_l2CWRegOp
    (x₀ : PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2)) :
    Tendsto (fun k ↦ toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2))
      (l2CWRegOp^[k] x₀)) atTop
      (𝓝 (toWeakSpace ℝ (PiLp 2 (fun _ : Fin 2 ↦ lp (fun _ : ℕ ↦ ℝ) 2))
        (singleLp (0 : Fin 2) (lp.single 2 0 (1 : ℝ))))) := by
  obtain ⟨xStar, hxFix, hxLim⟩ :=
    isCWStronglyQuasiNonexpansiveWith_l2CWRegOp.tendsto_toWeakSpace_iterate
      isCWWeaklyRegular_l2CWRegOp x₀
  rw [fixedPoints_l2CWRegOp, mem_singleton_iff] at hxFix
  rwa [← hxFix]

end InfiniteDimensionalRegularityWitness

end Papers.arxiv_2111_02830
