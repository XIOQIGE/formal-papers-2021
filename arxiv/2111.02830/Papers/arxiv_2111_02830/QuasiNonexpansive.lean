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

public import Papers.arxiv_2111_02830.Defs

/-!
# Componental Cutters and Quasi-Nonexpansive Operator Classes

Componental fixed-point operator theory on `PiLp 2 H` for Cegielski and Censor, *On Componental
Operators in Hilbert Space* (`arXiv:2111.02830v2`, Subsection 2.2):
- **Componental cutter and QNE classes**: $j$-cutters, $j$-QNE, $(\rho, j)$-SQNE, $j$-sQNE, and
  componentwise counterparts, with parameter monotonicity, common positive constant selection across
  finite index sets, inner-product cutter characterizations, and hierarchy implications.
- **Diagonal, assembled, and half-space structure**: coordinatewise equivalences for `diagOp` and
  `assembleOp`; closed half-space representation, closedness, and convexity of $F_j(T)$ and
  $F^j(T)$; non-decomposability of CW-cutters on `EuclideanSpace ℝ (Fin 2)`; fixed-point existence
  and product decomposition $\mathrm{Fix}(T) = \prod_{j \in J} F_j(T)$ for CW-QNE operators; and
  passage from componentwise classes to global classes on `PiLp 2 H`.
- **Componentwise relaxations and simultaneous combinations**: squared-norm descent on $(0, 2]$ and
  sharp strong quasi-nonexpansiveness on $(0, 2)^J$ for `cwRelaxOp` of CW-cutters, convex
  combinations of $j$-sQNE and $j$-cutter families over `simplexWeights` and `intrinsicInterior ℝ`,
  and strong quasi-nonexpansiveness of `nonlinDropOp` together with sharpness counterexamples.

## Main declarations

Unless prefixed otherwise, declarations live in namespace `Papers.arxiv_2111_02830`:
- `isCutter_iff_norm_sub_sq_le_inner`, `IsCompQuasiNonexpansive`, `IsCWQuasiNonexpansive`,
  `IsCompStronglyQuasiNonexpansiveWith`, `IsCompStronglyQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansiveWith`, `IsCWStronglyQuasiNonexpansive`,
  `IsCompStrictlyQuasiNonexpansive`, `IsCWStrictlyQuasiNonexpansive`, `IsCompCutter`, `IsCWCutter`,
  `isCompCutter_iff_norm_sub_sq_le_inner`, `isCWCutter_const_zero`
- `IsCompStronglyQuasiNonexpansiveWith.mono`, `IsCWStronglyQuasiNonexpansiveWith.mono`,
  `isCWStronglyQuasiNonexpansive_iff_exists_const`, `IsCompFirmlyNonexpansive.isCompCutter`,
  `IsCWFirmlyNonexpansive.isCWCutter`, `IsCompCutter.isCompStronglyQuasiNonexpansiveWith_one`,
  `IsCompCutter.isCompStronglyQuasiNonexpansive`, `IsCompCutter.isCompStrictlyQuasiNonexpansive`,
  `IsCompCutter.isCompQuasiNonexpansive`, `IsCWCutter.isCWStronglyQuasiNonexpansiveWith_one`,
  `IsCWCutter.isCWStronglyQuasiNonexpansive`, `IsCWCutter.isCWStrictlyQuasiNonexpansive`,
  `IsCWCutter.isCWQuasiNonexpansive`,
  `IsCompStronglyQuasiNonexpansiveWith.isCompStrictlyQuasiNonexpansive`,
  `IsCompStronglyQuasiNonexpansive.isCompStrictlyQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansiveWith.isCWStrictlyQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansive.isCWStrictlyQuasiNonexpansive`,
  `IsCompStrictlyQuasiNonexpansive.isCompQuasiNonexpansive`,
  `IsCWStrictlyQuasiNonexpansive.isCWQuasiNonexpansive`,
  `IsCompStronglyQuasiNonexpansiveWith.isCompQuasiNonexpansive`,
  `IsCompStronglyQuasiNonexpansive.isCompQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansiveWith.isCWQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansive.isCWQuasiNonexpansive`
- `compFixedPoints_diagOp_nonempty_iff`, `isCompCutter_diagOp_iff`, `isCWCutter_diagOp_iff`,
  `isCompQuasiNonexpansive_diagOp_iff`, `isCWQuasiNonexpansive_diagOp_iff`,
  `isCompStronglyQuasiNonexpansiveWith_diagOp_iff`, `isCompStronglyQuasiNonexpansive_diagOp_iff`,
  `isCWStronglyQuasiNonexpansiveWith_diagOp_iff`, `isCWStronglyQuasiNonexpansive_diagOp_iff`,
  `isCompStrictlyQuasiNonexpansive_diagOp_iff`, `isCWStrictlyQuasiNonexpansive_diagOp_iff`,
  `isCompCutter_assembleOp_iff`, `isCWCutter_assembleOp_iff`,
  `isCompStronglyQuasiNonexpansiveWith_assembleOp_iff`,
  `isCWStronglyQuasiNonexpansiveWith_assembleOp_iff`
- `compQNESlice_eq_iInter`, `compQNESlice_halfspace_eq`, `isClosed_compQNESlice`,
  `convex_compQNESlice`, `isClosed_compQNESet`, `convex_compQNESet`, `coupledQNEPlaneOp`,
  `isCWCutter_coupledQNEPlaneOp`, `isCWQuasiNonexpansive_coupledQNEPlaneOp`,
  `exists_coord_eq_apply_ne_coupledQNEPlaneOp`, `coupledQNEPlaneOp_ne_diagOp`
- `IsCompQuasiNonexpansive.compFixedPoints_eq_compQNESet`,
  `IsCWQuasiNonexpansive.nonempty_fixedPoints`,
  `IsCWQuasiNonexpansive.fixedPoints_eq_iInter_compQNESet`,
  `IsCWQuasiNonexpansive.fixedPoints_eq_pi_compQNESlice`,
  `IsCWQuasiNonexpansive.isClosed_fixedPoints`, `IsCWQuasiNonexpansive.convex_fixedPoints`,
  `IsCWCutter.isCutter`, `IsCWQuasiNonexpansive.isFixedQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansiveWith.isFixedStronglyQuasiNonexpansiveWith`,
  `IsCWStronglyQuasiNonexpansive.isFixedStronglyQuasiNonexpansive`,
  `IsCWStrictlyQuasiNonexpansive.isStrictlyQuasiNonexpansive`
- `IsCompCutter.norm_cwRelaxOp_sub_sq_le`, `IsCompCutter.isCompQuasiNonexpansive_cwRelaxOp`,
  `IsCWCutter.isCWQuasiNonexpansive_cwRelaxOp`,
  `IsCompCutter.isCompStronglyQuasiNonexpansiveWith_cwRelaxOp`,
  `IsCWCutter.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp`,
  `not_isCompStronglyQuasiNonexpansive_zero_cwRelaxOp_two`,
  `not_isCWStronglyQuasiNonexpansive_cwRelaxOp_two`
- `IsCompNonexpansive.isCompQuasiNonexpansive_of_nonempty`,
  `IsCompNonexpansive.isCompQuasiNonexpansive`, `IsCWNonexpansive.isCWQuasiNonexpansive`,
  `compQNESet_sum_eq_iInter_of_mem_intrinsicInterior`,
  `isCompStrictlyQuasiNonexpansive_sum_of_mem_intrinsicInterior`,
  `compFixedPoints_sum_of_mem_simplexWeights`, `isCompCutter_sum_of_mem_simplexWeights`,
  `compFixedPoints_sum_eq_iInter_of_mem_intrinsicInterior`,
  `isCompCutter_sum_of_compFixedPoints_nonempty`, `isCompCutter_sum_of_mem_intrinsicInterior`,
  `isCWCutter_sum_of_mem_simplexWeights`, `fixedPoints_sum_eq_iInter_of_pos`,
  `compFixedPoints_nonlinDropOp`, `isCWStronglyQuasiNonexpansiveWith_nonlinDropOp`,
  `isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one`,
  `not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_four`,
  `not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_half`

## Source correspondence

- ``, ``: `compFixedPoints`,
  `fixedPoints_eq_iInter_compFixedPoints` (imported from `Papers.arxiv_2111_02830.Defs`).
- Definition 11 (``, ``, ``, ``,
  ``): `IsCompCutter`, `IsCWCutter`, `IsCompQuasiNonexpansive`,
  `IsCWQuasiNonexpansive`, `IsCompStronglyQuasiNonexpansiveWith`,
  `IsCompStronglyQuasiNonexpansive`, `IsCWStronglyQuasiNonexpansiveWith`,
  `IsCWStronglyQuasiNonexpansive`, `IsCompStrictlyQuasiNonexpansive`,
  `IsCWStrictlyQuasiNonexpansive`, `IsCompStronglyQuasiNonexpansiveWith.mono`,
  `isCWStronglyQuasiNonexpansive_iff_exists_const`.
- Examples 12–13 (``, ``, ``): `isCompCutter_diagOp_iff`,
  `isCWCutter_diagOp_iff`, `isCompQuasiNonexpansive_diagOp_iff`,
  `isCWQuasiNonexpansive_diagOp_iff`, `isCompStronglyQuasiNonexpansiveWith_diagOp_iff`,
  `isCompStronglyQuasiNonexpansive_diagOp_iff`, `isCWStronglyQuasiNonexpansive_diagOp_iff`,
  `isCompStrictlyQuasiNonexpansive_diagOp_iff`, `isCWStrictlyQuasiNonexpansive_diagOp_iff`,
  `isCompCutter_assembleOp_iff`, `isCWCutter_assembleOp_iff`,
  `isCompStronglyQuasiNonexpansiveWith_assembleOp_iff`,
  `isCWStronglyQuasiNonexpansiveWith_assembleOp_iff`.
- ``, ``, ``: `compQNESet`, `compQNESlice`,
  `compQNESlice_eq_iInter`, `compQNESlice_halfspace_eq`, `isClosed_compQNESlice`,
  `convex_compQNESlice`, `isClosed_compQNESet`, `convex_compQNESet`, `coupledQNEPlaneOp`,
  `exists_coord_eq_apply_ne_coupledQNEPlaneOp`, `coupledQNEPlaneOp_ne_diagOp`.
- Fact 14 (``, ``, ``):
  `compQNESet_subset_compFixedPoints` (in `Defs.lean`),
  `IsCompQuasiNonexpansive.compFixedPoints_eq_compQNESet`,
  `IsCWQuasiNonexpansive.nonempty_fixedPoints`,
  `IsCWQuasiNonexpansive.fixedPoints_eq_iInter_compQNESet`,
  `IsCWQuasiNonexpansive.fixedPoints_eq_pi_compQNESlice`, `IsCWCutter.isCutter`,
  `IsCWQuasiNonexpansive.isFixedQuasiNonexpansive`,
  `IsCWStronglyQuasiNonexpansiveWith.isFixedStronglyQuasiNonexpansiveWith`,
  `IsCWStronglyQuasiNonexpansive.isFixedStronglyQuasiNonexpansive`,
  `IsCWStrictlyQuasiNonexpansive.isStrictlyQuasiNonexpansive`.
- Fact 15 (``): `IsCompCutter.norm_cwRelaxOp_sub_sq_le`,
  `IsCWCutter.isCWQuasiNonexpansive_cwRelaxOp`,
  `IsCWCutter.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp`,
  `not_isCompStronglyQuasiNonexpansive_zero_cwRelaxOp_two`,
  `not_isCWStronglyQuasiNonexpansive_cwRelaxOp_two`.
- Fact 16 (``) and Fact 17 (``, ``, ``):
  `IsCompNonexpansive.isCompQuasiNonexpansive_of_nonempty`,
  `IsCompNonexpansive.isCompQuasiNonexpansive`, `IsCWNonexpansive.isCWQuasiNonexpansive`,
  `compQNESet_sum_eq_iInter_of_mem_intrinsicInterior`,
  `isCompStrictlyQuasiNonexpansive_sum_of_mem_intrinsicInterior`.
- Fact 18 (``), Corollary 19 (lines 770–776), and Fact 20 (``,
  ``, ``):
  `isCompCutter_sum_of_mem_intrinsicInterior`,
  `compFixedPoints_sum_eq_iInter_of_mem_intrinsicInterior`,
  `isCWCutter_sum_of_mem_simplexWeights`, `fixedPoints_sum_eq_iInter_of_pos`,
  `compFixedPoints_nonlinDropOp`, `isCWStronglyQuasiNonexpansiveWith_nonlinDropOp`,
  `isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one`,
  `not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_four`,
  `not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_half`.

## Formalization Notes

Two formalization notes apply to Subsection 2.2 of `arXiv:2111.02830v2`:
1. **Upper relaxation endpoint $\lambda_j = 2$ in Fact 15 (``)**: The stated range is
   $y = (\lambda_j)_{j \in J} \in (0, 2]^n$ with $\rho_j = (2 - \lambda_j) / \lambda_j$. The proof's
   squared-norm descent holds on $(0, 2]$ (`IsCompCutter.norm_cwRelaxOp_sub_sq_le`, giving
   `IsCWCutter.isCWQuasiNonexpansive_cwRelaxOp`), whereas at $\lambda_j = 2$ one has $\rho_j = 0$,
   outside Definition 11 (``)(iii) ($\rho_j > 0$); on $\mathbb{R}^2$, relaxing the zero
   cutter by $y = (2, 2)$ gives $-\mathrm{Id}$, which is not $j$-SQNE for any $\rho > 0$
   (`not_isCompStronglyQuasiNonexpansive_zero_cwRelaxOp_two`,
   `not_isCWStronglyQuasiNonexpansive_cwRelaxOp_two`). Restricting to $y \in (0, 2)^J$ yields
   $r$-CW-SQNE (`IsCWCutter.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp`).
2. **Column-sum scaling in Fact 20 (``)**: For $w_{\cdot j} = \sum_{i \in I} w_{ij} > 0$
   and $\lambda_j \in (0, 2 / w_{\cdot j})$, the proof writes $T = S_y$ with
   $y_j = \lambda_j w_{\cdot j} \in (0, 2)$, so Fact 15 (``) gives
   $\rho_j = (2 - \lambda_j w_{\cdot j}) / (\lambda_j w_{\cdot j})$
   (`isCWStronglyQuasiNonexpansiveWith_nonlinDropOp`), reducing to $(2 - \lambda_j) / \lambda_j$
   when $w_{\cdot j} = 1$ (`isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one`). For
   general $w_{\cdot j} > 0$, $(2 - \lambda_j) / \lambda_j$ can exceed the true modulus when
   $w_{\cdot j} > 1$ (`not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_four`) or be
   negative when $w_{\cdot j} < 1$ and $\lambda_j \in (2, 2 / w_{\cdot j})$
   (`not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_half`).
-/

@[expose] public section

namespace Papers.arxiv_2111_02830

open MonotoneOperator Set WithLp
open scoped InnerProductSpace

section GlobalCutter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalent inner-product characterization of a cutter: $T : E \to E$ is a cutter iff
$\mathrm{Fix}(T) \ne \emptyset$ and $\|T(x) - x\|^2 \le \langle T(x) - x, z - x \rangle$ for all $x$
and $z \in \mathrm{Fix}(T)$. -/
theorem isCutter_iff_norm_sub_sq_le_inner {T : E → E} :
    IsCutter T ↔ (Function.fixedPoints T).Nonempty ∧
      ∀ x, ∀ z ∈ Function.fixedPoints T, ‖T x - x‖ ^ 2 ≤ ⟪T x - x, z - x⟫_ℝ := by
  rw [isCutter_iff]
  refine and_congr_right' (forall_congr' fun x ↦ forall₂_congr fun z _ ↦ ?_)
  have hid : ⟪x - T x, z - T x⟫_ℝ = ‖T x - x‖ ^ 2 - ⟪T x - x, z - x⟫_ℝ := by
    have h1 : x - T x = -(T x - x) := by abel
    have h2 : z - T x = (z - x) - (T x - x) := by abel
    rw [h1, h2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [hid]; constructor <;> intro h <;> linarith

end GlobalCutter

/-! ### Componental Quasi-Nonexpansive Classes (Normed Coordinate Structure) -/

section CompNormedClasses

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- $T$ is *$j$-quasi-nonexpansive* ($j$-QNE) if $\mathrm{Fix}^j T \ne \emptyset$ and
$\|(T(x))_j - z_j\|_j \le \|x_j - z_j\|_j$ for all $x$ and $z \in \mathrm{Fix}^j T$. -/
def IsCompQuasiNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  (compFixedPoints j T).Nonempty ∧ ∀ x, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ ≤ ‖x j - z j‖
theorem isCompQuasiNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompQuasiNonexpansive j T = ((compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ ≤ ‖x j - z j‖) := rfl
@[simp, grind =] theorem isCompQuasiNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompQuasiNonexpansive j T ↔ (compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ ≤ ‖x j - z j‖ := Iff.rfl

/-- $T$ is *componentwise quasi-nonexpansive* (CW-QNE) if it is $j$-QNE for all $j \in J$. -/
def IsCWQuasiNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompQuasiNonexpansive j T
theorem isCWQuasiNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWQuasiNonexpansive T = ∀ j, IsCompQuasiNonexpansive j T := rfl
@[simp, grind =] theorem isCWQuasiNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWQuasiNonexpansive T ↔ ∀ j, IsCompQuasiNonexpansive j T := Iff.rfl

/-- $T$ is *$(\rho, j)$-strongly quasi-nonexpansive* ($(\rho, j)$-SQNE) if $\rho > 0$,
$\mathrm{Fix}^j T \ne \emptyset$, and
$\|(T(x))_j - z_j\|_j^2 \le \|x_j - z_j\|_j^2 - \rho \|(T(x))_j - x_j\|_j^2$ for all $x$ and
$z \in \mathrm{Fix}^j T$. -/
def IsCompStronglyQuasiNonexpansiveWith (ρ : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  0 < ρ ∧ (compFixedPoints j T).Nonempty ∧
    ∀ x, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ ^ 2 ≤ ‖x j - z j‖ ^ 2 - ρ * ‖T x j - x j‖ ^ 2
theorem isCompStronglyQuasiNonexpansiveWith_def (ρ : ℝ) (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompStronglyQuasiNonexpansiveWith ρ j T = (0 < ρ ∧ (compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T,
        ‖T x j - z j‖ ^ 2 ≤ ‖x j - z j‖ ^ 2 - ρ * ‖T x j - x j‖ ^ 2) := rfl
@[simp, grind =] theorem isCompStronglyQuasiNonexpansiveWith_iff {ρ : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCompStronglyQuasiNonexpansiveWith ρ j T ↔ 0 < ρ ∧ (compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T,
        ‖T x j - z j‖ ^ 2 ≤ ‖x j - z j‖ ^ 2 - ρ * ‖T x j - x j‖ ^ 2 := Iff.rfl

/-- $T$ is *$j$-strongly quasi-nonexpansive* ($j$-SQNE) if it is $(\rho, j)$-SQNE for some
$\rho > 0$. -/
def IsCompStronglyQuasiNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∃ ρ, IsCompStronglyQuasiNonexpansiveWith ρ j T
theorem isCompStronglyQuasiNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompStronglyQuasiNonexpansive j T = ∃ ρ, IsCompStronglyQuasiNonexpansiveWith ρ j T := rfl
@[simp, grind =] theorem isCompStronglyQuasiNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompStronglyQuasiNonexpansive j T ↔ ∃ ρ, IsCompStronglyQuasiNonexpansiveWith ρ j T := Iff.rfl

/-- $T$ is *$r$-componentwise strongly quasi-nonexpansive* ($r$-CW-SQNE) if it is $(r_j, j)$-SQNE
for all $j \in J$. -/
def IsCWStronglyQuasiNonexpansiveWith (r : J → ℝ) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompStronglyQuasiNonexpansiveWith (r j) j T
theorem isCWStronglyQuasiNonexpansiveWith_def (r : J → ℝ) (T : PiLp 2 H → PiLp 2 H) :
    IsCWStronglyQuasiNonexpansiveWith r T = ∀ j, IsCompStronglyQuasiNonexpansiveWith (r j) j T :=
  rfl
@[simp, grind =] theorem isCWStronglyQuasiNonexpansiveWith_iff {r : J → ℝ}
    {T : PiLp 2 H → PiLp 2 H} :
    IsCWStronglyQuasiNonexpansiveWith r T ↔ ∀ j, IsCompStronglyQuasiNonexpansiveWith (r j) j T :=
  Iff.rfl

/-- $T$ is *componentwise strongly quasi-nonexpansive* (CW-SQNE) if it is $j$-SQNE for all
$j \in J$. -/
def IsCWStronglyQuasiNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompStronglyQuasiNonexpansive j T
theorem isCWStronglyQuasiNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWStronglyQuasiNonexpansive T = ∀ j, IsCompStronglyQuasiNonexpansive j T := rfl
@[simp, grind =] theorem isCWStronglyQuasiNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWStronglyQuasiNonexpansive T ↔ ∀ j, IsCompStronglyQuasiNonexpansive j T := Iff.rfl

/-- $T$ is *$j$-strictly quasi-nonexpansive* ($j$-sQNE) if $\mathrm{Fix}^j T \ne \emptyset$ and
$\|(T(x))_j - z_j\|_j < \|x_j - z_j\|_j$ for all $x \notin \mathrm{Fix}^j T$ and
$z \in \mathrm{Fix}^j T$. -/
def IsCompStrictlyQuasiNonexpansive (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  (compFixedPoints j T).Nonempty ∧
    ∀ x ∉ compFixedPoints j T, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ < ‖x j - z j‖
theorem isCompStrictlyQuasiNonexpansive_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompStrictlyQuasiNonexpansive j T = ((compFixedPoints j T).Nonempty ∧
      ∀ x ∉ compFixedPoints j T, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ < ‖x j - z j‖) := rfl
@[simp, grind =] theorem isCompStrictlyQuasiNonexpansive_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompStrictlyQuasiNonexpansive j T ↔ (compFixedPoints j T).Nonempty ∧
      ∀ x ∉ compFixedPoints j T, ∀ z ∈ compFixedPoints j T, ‖T x j - z j‖ < ‖x j - z j‖ := Iff.rfl

/-- $T$ is *componentwise strictly quasi-nonexpansive* (CW-sQNE) if it is $j$-sQNE for all
$j \in J$. -/
def IsCWStrictlyQuasiNonexpansive (T : PiLp 2 H → PiLp 2 H) : Prop :=
  ∀ j, IsCompStrictlyQuasiNonexpansive j T
theorem isCWStrictlyQuasiNonexpansive_def (T : PiLp 2 H → PiLp 2 H) :
    IsCWStrictlyQuasiNonexpansive T = ∀ j, IsCompStrictlyQuasiNonexpansive j T := rfl
@[simp, grind =] theorem isCWStrictlyQuasiNonexpansive_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWStrictlyQuasiNonexpansive T ↔ ∀ j, IsCompStrictlyQuasiNonexpansive j T := Iff.rfl

/-- Antitonicity of $(\rho, j)$-SQNE in $\rho > 0$: $0 < \rho' \le \rho$ gives $(\rho', j)$-SQNE. -/
theorem IsCompStronglyQuasiNonexpansiveWith.mono {ρ ρ' : ℝ} {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompStronglyQuasiNonexpansiveWith ρ j T) (hρ' : 0 < ρ') (hle : ρ' ≤ ρ) :
    IsCompStronglyQuasiNonexpansiveWith ρ' j T :=
  ⟨hρ', hT.2.1, fun x z hz ↦ by
    linarith [hT.2.2 x z hz, mul_le_mul_of_nonneg_right hle (sq_nonneg ‖T x j - x j‖)]⟩
/-- Coordinatewise antitonicity of $r$-CW-SQNE in the positive parameter vector $r$. -/
theorem IsCWStronglyQuasiNonexpansiveWith.mono {r r' : J → ℝ} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansiveWith r T) (hr' : ∀ j, 0 < r' j) (hle : ∀ j, r' j ≤ r j) :
    IsCWStronglyQuasiNonexpansiveWith r' T := fun j ↦ (hT j).mono (hr' j) (hle j)

/-- Every $(\rho, j)$-SQNE operator is $j$-strictly quasi-nonexpansive. -/
theorem IsCompStronglyQuasiNonexpansiveWith.isCompStrictlyQuasiNonexpansive {ρ : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompStronglyQuasiNonexpansiveWith ρ j T) :
    IsCompStrictlyQuasiNonexpansive j T := by
  obtain ⟨hρ, hfix, hsq⟩ := hT; refine ⟨hfix, fun x hx z hz ↦ ?_⟩
  have hne : T x j - x j ≠ 0 := fun h ↦ hx (mem_compFixedPoints_iff.mpr (sub_eq_zero.mp h))
  have hpos : 0 < ρ * ‖T x j - x j‖ ^ 2 := mul_pos hρ (sq_pos_of_pos (norm_pos_iff.mpr hne))
  by_contra! hle; linarith [hsq x z hz, pow_le_pow_left₀ (norm_nonneg _) hle 2]
/-- Every $j$-SQNE operator is $j$-sQNE. -/
theorem IsCompStronglyQuasiNonexpansive.isCompStrictlyQuasiNonexpansive {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompStronglyQuasiNonexpansive j T) :
    IsCompStrictlyQuasiNonexpansive j T := let ⟨_, h⟩ := hT; h.isCompStrictlyQuasiNonexpansive
/-- Every $r$-CW-SQNE operator is CW-sQNE. -/
theorem IsCWStronglyQuasiNonexpansiveWith.isCWStrictlyQuasiNonexpansive {r : J → ℝ}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCWStronglyQuasiNonexpansiveWith r T) :
    IsCWStrictlyQuasiNonexpansive T := fun j ↦ (hT j).isCompStrictlyQuasiNonexpansive
/-- Every CW-SQNE operator is CW-sQNE. -/
theorem IsCWStronglyQuasiNonexpansive.isCWStrictlyQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansive T) : IsCWStrictlyQuasiNonexpansive T :=
  fun j ↦ (hT j).isCompStrictlyQuasiNonexpansive

/-- Every $j$-sQNE operator is $j$-QNE. -/
theorem IsCompStrictlyQuasiNonexpansive.isCompQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompStrictlyQuasiNonexpansive j T) : IsCompQuasiNonexpansive j T := by
  refine ⟨hT.1, fun x z hz ↦ ?_⟩
  by_cases hx : x ∈ compFixedPoints j T
  · rw [mem_compFixedPoints_iff.mp hx]
  · exact (hT.2 x hx z hz).le
/-- Every CW-sQNE operator is CW-QNE. -/
theorem IsCWStrictlyQuasiNonexpansive.isCWQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStrictlyQuasiNonexpansive T) : IsCWQuasiNonexpansive T :=
  fun j ↦ (hT j).isCompQuasiNonexpansive
/-- Every $(\rho, j)$-SQNE operator is $j$-QNE. -/
theorem IsCompStronglyQuasiNonexpansiveWith.isCompQuasiNonexpansive {ρ : ℝ} {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompStronglyQuasiNonexpansiveWith ρ j T) :
    IsCompQuasiNonexpansive j T := hT.isCompStrictlyQuasiNonexpansive.isCompQuasiNonexpansive
/-- Every $j$-SQNE operator is $j$-QNE. -/
theorem IsCompStronglyQuasiNonexpansive.isCompQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompStronglyQuasiNonexpansive j T) : IsCompQuasiNonexpansive j T :=
  hT.isCompStrictlyQuasiNonexpansive.isCompQuasiNonexpansive
/-- Every $r$-CW-SQNE operator is CW-QNE. -/
theorem IsCWStronglyQuasiNonexpansiveWith.isCWQuasiNonexpansive {r : J → ℝ}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCWStronglyQuasiNonexpansiveWith r T) :
    IsCWQuasiNonexpansive T := fun j ↦ (hT j).isCompQuasiNonexpansive
/-- Every CW-SQNE operator is CW-QNE. -/
theorem IsCWStronglyQuasiNonexpansive.isCWQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansive T) : IsCWQuasiNonexpansive T :=
  fun j ↦ (hT j).isCompQuasiNonexpansive

/-- Every $j$-NE operator with $\mathrm{Fix}^j T \ne \emptyset$ is $j$-QNE. -/
theorem IsCompNonexpansive.isCompQuasiNonexpansive_of_nonempty {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) (hfix : (compFixedPoints j T).Nonempty) :
    IsCompQuasiNonexpansive j T :=
  ⟨hfix, fun x z hz ↦ by simpa only [mem_compFixedPoints_iff.mp hz] using hT x z⟩
/-- Every $j$-NE operator having a global fixed point is $j$-QNE. -/
theorem IsCompNonexpansive.isCompQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompNonexpansive j T) (hfix : (Function.fixedPoints T).Nonempty) :
    IsCompQuasiNonexpansive j T :=
  let ⟨z, hz⟩ := hfix
  hT.isCompQuasiNonexpansive_of_nonempty ⟨z, mem_compFixedPoints_of_mem_fixedPoints hz j⟩
/-- Every CW-NE operator having a global fixed point is CW-QNE. -/
theorem IsCWNonexpansive.isCWQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty) :
    IsCWQuasiNonexpansive T := fun j ↦ (hT j).isCompQuasiNonexpansive hfix

/-! ### Diagonal and Assembled Operators (Normed Classes) -/

/-- $\mathrm{Fix}^j(\mathrm{diagOp}\,U)$ is nonempty iff $\mathrm{Fix}(U_j)$ is nonempty. -/
theorem compFixedPoints_diagOp_nonempty_iff {j : J} {U : ∀ k, H k → H k} :
    (compFixedPoints j (diagOp U)).Nonempty ↔ (Function.fixedPoints (U j)).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨z j, mem_compFixedPoints_diagOp_iff.mp hz⟩,
    fun ⟨u, hu⟩ ↦ ⟨singleLp j u, by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same]⟩⟩

/-- `diagOp U` is $j$-QNE iff $U_j$ satisfies `IsFixedQuasiNonexpansive`. -/
@[grind =] theorem isCompQuasiNonexpansive_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompQuasiNonexpansive j (diagOp U) ↔ IsFixedQuasiNonexpansive (U j) := by
  rw [isCompQuasiNonexpansive_iff, isFixedQuasiNonexpansive_iff, isQuasiNonexpansive_iff,
    compFixedPoints_diagOp_nonempty_iff]
  refine and_congr_right' ⟨fun h u v hv ↦ ?_, fun h x z hz ↦ ?_⟩
  · simpa only [diagOp_apply, singleLp_same] using h (singleLp j u) (singleLp j v)
      (by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same])
  · simpa only [diagOp_apply] using h (x j) (z j) (mem_compFixedPoints_diagOp_iff.mp hz)
/-- `diagOp U` is CW-QNE iff every $U_j$ satisfies `IsFixedQuasiNonexpansive`. -/
@[grind =] theorem isCWQuasiNonexpansive_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWQuasiNonexpansive (diagOp U) ↔ ∀ j, IsFixedQuasiNonexpansive (U j) :=
  forall_congr' fun _ ↦ isCompQuasiNonexpansive_diagOp_iff

/-- `diagOp U` is $(\rho, j)$-SQNE iff $U_j$ satisfies `IsFixedStronglyQuasiNonexpansiveWith ρ`. -/
@[grind =] theorem isCompStronglyQuasiNonexpansiveWith_diagOp_iff {ρ : ℝ} {j : J}
    {U : ∀ k, H k → H k} :
    IsCompStronglyQuasiNonexpansiveWith ρ j (diagOp U) ↔
      IsFixedStronglyQuasiNonexpansiveWith ρ (U j) := by
  rw [isCompStronglyQuasiNonexpansiveWith_iff, isFixedStronglyQuasiNonexpansiveWith_iff,
    isStronglyQuasiNonexpansive_iff, compFixedPoints_diagOp_nonempty_iff]
  refine and_congr_right' (and_congr_right' ⟨fun h u v hv ↦ ?_, fun h x z hz ↦ ?_⟩)
  · have h' := h (singleLp j u) (singleLp j v)
      (by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same])
    simp only [diagOp_apply, singleLp_same] at h'; rw [norm_sub_rev u (U j u)]; linarith
  · have h' := h (x j) (z j) (mem_compFixedPoints_diagOp_iff.mp hz)
    simp only [diagOp_apply]; rw [norm_sub_rev (U j (x j)) (x j)]; linarith
/-- `diagOp U` is $j$-SQNE iff $U_j$ satisfies `IsFixedStronglyQuasiNonexpansive`. -/
@[grind =] theorem isCompStronglyQuasiNonexpansive_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompStronglyQuasiNonexpansive j (diagOp U) ↔ IsFixedStronglyQuasiNonexpansive (U j) :=
  exists_congr fun _ ↦ isCompStronglyQuasiNonexpansiveWith_diagOp_iff
/-- `diagOp U` is $r$-CW-SQNE iff each $U_j$ satisfies
`IsFixedStronglyQuasiNonexpansiveWith (r j)`. -/
@[grind =] theorem isCWStronglyQuasiNonexpansiveWith_diagOp_iff {r : J → ℝ} {U : ∀ j, H j → H j} :
    IsCWStronglyQuasiNonexpansiveWith r (diagOp U) ↔
      ∀ j, IsFixedStronglyQuasiNonexpansiveWith (r j) (U j) :=
  forall_congr' fun _ ↦ isCompStronglyQuasiNonexpansiveWith_diagOp_iff
/-- `diagOp U` is CW-SQNE iff every $U_j$ satisfies `IsFixedStronglyQuasiNonexpansive`. -/
@[grind =] theorem isCWStronglyQuasiNonexpansive_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWStronglyQuasiNonexpansive (diagOp U) ↔ ∀ j, IsFixedStronglyQuasiNonexpansive (U j) :=
  forall_congr' fun _ ↦ isCompStronglyQuasiNonexpansive_diagOp_iff

/-- `diagOp U` is $j$-sQNE iff $U_j$ is strictly quasi-nonexpansive. -/
@[grind =] theorem isCompStrictlyQuasiNonexpansive_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompStrictlyQuasiNonexpansive j (diagOp U) ↔ IsStrictlyQuasiNonexpansive (U j) := by
  rw [isCompStrictlyQuasiNonexpansive_iff, isStrictlyQuasiNonexpansive_iff,
    compFixedPoints_diagOp_nonempty_iff]
  refine and_congr_right' ⟨fun h u hu v hv ↦ ?_, fun h x hx z hz ↦ ?_⟩
  · simpa only [diagOp_apply, singleLp_same] using h (singleLp j u)
      (by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same]) (singleLp j v)
      (by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same])
  · simpa only [diagOp_apply] using h (x j) (fun hx' ↦ hx (mem_compFixedPoints_diagOp_iff.mpr hx'))
      (z j) (mem_compFixedPoints_diagOp_iff.mp hz)
/-- `diagOp U` is CW-sQNE iff every $U_j$ is strictly quasi-nonexpansive. -/
@[grind =] theorem isCWStrictlyQuasiNonexpansive_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWStrictlyQuasiNonexpansive (diagOp U) ↔ ∀ j, IsStrictlyQuasiNonexpansive (U j) :=
  forall_congr' fun _ ↦ isCompStrictlyQuasiNonexpansive_diagOp_iff

/-- `assembleOp S` is $(\rho, j)$-SQNE iff $S_j$ is $(\rho, j)$-SQNE. -/
@[grind =] theorem isCompStronglyQuasiNonexpansiveWith_assembleOp_iff {ρ : ℝ} {j : J}
    {S : J → PiLp 2 H → PiLp 2 H} :
    IsCompStronglyQuasiNonexpansiveWith ρ j (assembleOp S) ↔
      IsCompStronglyQuasiNonexpansiveWith ρ j (S j) := Iff.rfl
/-- `assembleOp S` is $r$-CW-SQNE iff each $S_j$ is $(r_j, j)$-SQNE. -/
@[grind =] theorem isCWStronglyQuasiNonexpansiveWith_assembleOp_iff {r : J → ℝ}
    {S : J → PiLp 2 H → PiLp 2 H} :
    IsCWStronglyQuasiNonexpansiveWith r (assembleOp S) ↔
      ∀ j, IsCompStronglyQuasiNonexpansiveWith (r j) j (S j) := Iff.rfl

/-! ### Componental QNE Sets and Fixed-Point Product Structure -/

/-- Intersection representation
$F_j(T) = \bigcap_{x \in \mathcal{H}} \{u \in H_j \mid \|(T(x))_j - u\|_j \le \|x_j - u\|_j\}$. -/
theorem compQNESlice_eq_iInter (j : J) (T : PiLp 2 H → PiLp 2 H) :
    compQNESlice j T = ⋂ x : PiLp 2 H, {z_j : H j | ‖T x j - z_j‖ ≤ ‖x j - z_j‖} := by
  ext z_j; simp [mem_compQNESlice_iff]
/-- For every coordinate $j$ and operator $T$, the slice $F_j(T)$ is closed in $H_j$. -/
theorem isClosed_compQNESlice (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsClosed (compQNESlice j T) := by
  rw [compQNESlice_eq_iInter]; exact isClosed_iInter fun x ↦ isClosed_le (by fun_prop) (by fun_prop)
/-- For every coordinate $j$ and operator $T$, $F^j(T)$ is closed in `PiLp 2 H`. -/
theorem isClosed_compQNESet (j : J) (T : PiLp 2 H → PiLp 2 H) : IsClosed (compQNESet j T) :=
  (isClosed_compQNESlice j T).preimage (PiLp.continuous_apply 2 H j)

/-- If $T$ is $j$-quasi-nonexpansive, then $\mathrm{Fix}^j T = F^j(T)$. -/
theorem IsCompQuasiNonexpansive.compFixedPoints_eq_compQNESet {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompQuasiNonexpansive j T) : compFixedPoints j T = compQNESet j T :=
  Subset.antisymm (fun z hz ↦ mem_compQNESet_iff.mpr fun x ↦ hT.2 x z hz)
    (compQNESet_subset_compFixedPoints j T)

/-- Every CW-QNE operator on `PiLp 2 H` possesses a global fixed point, assembled from the $j$-th
coordinates of witnesses $z^{(j)} \in \mathrm{Fix}^j T$. -/
theorem IsCWQuasiNonexpansive.nonempty_fixedPoints {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) : (Function.fixedPoints T).Nonempty := by
  let zStar : PiLp 2 H := toLp 2 (fun j ↦ (hT j).1.some j)
  refine ⟨zStar, Function.mem_fixedPoints_iff.mpr (PiLp.ext fun j ↦ ?_)⟩
  have hle := (hT j).2 zStar (hT j).1.some (hT j).1.some_mem
  have hzj : zStar j = (hT j).1.some j := rfl
  rw [← hzj, sub_self, norm_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- For a CW-QNE operator $T$, $\mathrm{Fix}(T) = \bigcap_{j \in J} F^j(T)$. -/
theorem IsCWQuasiNonexpansive.fixedPoints_eq_iInter_compQNESet {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) : Function.fixedPoints T = ⋂ j, compQNESet j T := by
  rw [fixedPoints_eq_iInter_compFixedPoints]
  exact iInter_congr fun j ↦ (hT j).compFixedPoints_eq_compQNESet
/-- Product decomposition $\mathrm{Fix}(T) = \prod_{j \in J} F_j(T)$ for a CW-QNE operator $T$. -/
theorem IsCWQuasiNonexpansive.fixedPoints_eq_pi_compQNESlice {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) :
    Function.fixedPoints T = {z | ∀ j, z j ∈ compQNESlice j T} := by
  rw [hT.fixedPoints_eq_iInter_compQNESet]; ext z; simp
/-- For every CW-QNE operator $T$, $\mathrm{Fix}(T)$ is closed in `PiLp 2 H`. -/
theorem IsCWQuasiNonexpansive.isClosed_fixedPoints {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) : IsClosed (Function.fixedPoints T) := by
  rw [hT.fixedPoints_eq_iInter_compQNESet]; exact isClosed_iInter fun j ↦ isClosed_compQNESet j T

end CompNormedClasses

/-! ### Finite-Product Normed Consequences -/

section CompFiniteNormed

variable {J : Type*} [Finite J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- On a finite index type `J`, $T$ is CW-SQNE iff it is $(\rho)_{j \in J}$-CW-SQNE for a common
constant $\rho > 0$ independent of $j$. -/
theorem isCWStronglyQuasiNonexpansive_iff_exists_const {T : PiLp 2 H → PiLp 2 H} :
    IsCWStronglyQuasiNonexpansive T ↔
      ∃ ρ > 0, IsCWStronglyQuasiNonexpansiveWith (fun _ ↦ ρ) T := by
  let _ : Fintype J := Fintype.ofFinite J
  constructor
  · intro hT
    rcases isEmpty_or_nonempty J with hEmpty | hNonempty
    · exact ⟨1, zero_lt_one, fun j ↦ isEmptyElim j⟩
    · have : Nonempty J := hNonempty
      choose rf hrf using hT
      let ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty rf
      have hρ : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hrf j).1
      exact ⟨ρ, hρ, fun j ↦ (hrf j).mono hρ (Finset.inf'_le rf (Finset.mem_univ j))⟩
  · rintro ⟨ρ, _, hT⟩ j; exact ⟨ρ, hT j⟩

end CompFiniteNormed

section CompFintypeNormed

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]

/-- Every CW-QNE operator on a finite product `PiLp 2 H` satisfies `IsFixedQuasiNonexpansive`. -/
theorem IsCWQuasiNonexpansive.isFixedQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) : IsFixedQuasiNonexpansive T := by
  refine ⟨hT.nonempty_fixedPoints, fun x z hz ↦ ?_⟩
  have hsq : ‖T x - z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 H, PiLp.norm_sq_eq_of_L2 H]
    exact Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((hT j).2 x z (mem_compFixedPoints_of_mem_fixedPoints hz j)) 2
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma isFixedStronglyQuasiNonexpansiveWith_of_const {ρ : ℝ} (hρ : 0 < ρ)
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCWStronglyQuasiNonexpansiveWith (fun _ ↦ ρ) T) :
    IsFixedStronglyQuasiNonexpansiveWith ρ T := by
  refine ⟨hρ, hT.isCWQuasiNonexpansive.nonempty_fixedPoints, fun x z hz ↦ ?_⟩
  rw [PiLp.norm_sq_eq_of_L2 H, PiLp.norm_sq_eq_of_L2 H, PiLp.norm_sq_eq_of_L2 H,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hj := (hT j).2.2 x z (mem_compFixedPoints_of_mem_fixedPoints hz j)
  simp only [PiLp.sub_apply]; rw [norm_sub_rev (x j) (T x j)]; linarith

/-- Every $r$-CW-SQNE operator on a nonempty finite product `PiLp 2 H` satisfies
`IsFixedStronglyQuasiNonexpansiveWith (Finset.univ.inf' Finset.univ_nonempty r)`. -/
theorem IsCWStronglyQuasiNonexpansiveWith.isFixedStronglyQuasiNonexpansiveWith [Nonempty J]
    {r : J → ℝ} {T : PiLp 2 H → PiLp 2 H} (hT : IsCWStronglyQuasiNonexpansiveWith r T) :
    IsFixedStronglyQuasiNonexpansiveWith (Finset.univ.inf' Finset.univ_nonempty r) T := by
  set ρ : ℝ := Finset.univ.inf' Finset.univ_nonempty r
  have hρ : 0 < ρ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ (hT j).1
  exact isFixedStronglyQuasiNonexpansiveWith_of_const hρ
    (hT.mono (fun _ ↦ hρ) fun j ↦ Finset.inf'_le r (Finset.mem_univ j))
/-- Every CW-SQNE operator on a finite product `PiLp 2 H` satisfies
`IsFixedStronglyQuasiNonexpansive`. -/
theorem IsCWStronglyQuasiNonexpansive.isFixedStronglyQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStronglyQuasiNonexpansive T) : IsFixedStronglyQuasiNonexpansive T :=
  let ⟨ρ, hρ, hTρ⟩ := isCWStronglyQuasiNonexpansive_iff_exists_const.mp hT
  ⟨ρ, isFixedStronglyQuasiNonexpansiveWith_of_const hρ hTρ⟩

/-- Every CW-sQNE operator on a finite product `PiLp 2 H` is globally strictly
quasi-nonexpansive. -/
theorem IsCWStrictlyQuasiNonexpansive.isStrictlyQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWStrictlyQuasiNonexpansive T) : IsStrictlyQuasiNonexpansive T := by
  refine ⟨hT.isCWQuasiNonexpansive.nonempty_fixedPoints, fun x hx z hz ↦ ?_⟩
  have hex : ∃ j₀, x ∉ compFixedPoints j₀ T := by
    by_contra! hall
    exact hx (by rw [fixedPoints_eq_iInter_compFixedPoints]; exact mem_iInter.mpr hall)
  obtain ⟨j₀, hj₀⟩ := hex
  have hsq : ‖T x - z‖ ^ 2 < ‖x - z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 H, PiLp.norm_sq_eq_of_L2 H]
    refine Finset.sum_lt_sum (fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      ((hT j).isCompQuasiNonexpansive.2 x z (mem_compFixedPoints_of_mem_fixedPoints hz j)) 2)
      ⟨j₀, Finset.mem_univ j₀, pow_lt_pow_left₀
        ((hT j₀).2 x hj₀ z (mem_compFixedPoints_of_mem_fixedPoints hz j₀))
        (norm_nonneg _) two_ne_zero⟩
  by_contra! hle; linarith [pow_le_pow_left₀ (norm_nonneg _) hle 2]

end CompFintypeNormed

/-! ### Componental Cutters, Half-Spaces, Relaxations, and Convex Combinations -/

section CompInnerCoord

variable {J : Type*} {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- $T$ is a *$j$-cutter* if $\mathrm{Fix}^j T \ne \emptyset$ and
$\langle x_j - (T(x))_j, z_j - (T(x))_j \rangle_j \le 0$ for all $x$ and
$z \in \mathrm{Fix}^j T$. -/
def IsCompCutter (j : J) (T : PiLp 2 H → PiLp 2 H) : Prop :=
  (compFixedPoints j T).Nonempty ∧ ∀ x, ∀ z ∈ compFixedPoints j T, ⟪x j - T x j, z j - T x j⟫_ℝ ≤ 0
theorem isCompCutter_def (j : J) (T : PiLp 2 H → PiLp 2 H) :
    IsCompCutter j T = ((compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T, ⟪x j - T x j, z j - T x j⟫_ℝ ≤ 0) := rfl
@[simp, grind =] theorem isCompCutter_iff {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompCutter j T ↔ (compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T, ⟪x j - T x j, z j - T x j⟫_ℝ ≤ 0 := Iff.rfl

/-- $T$ is a *componentwise cutter* (CW-cutter) if it is a $j$-cutter for all $j \in J$. -/
def IsCWCutter (T : PiLp 2 H → PiLp 2 H) : Prop := ∀ j, IsCompCutter j T
theorem isCWCutter_def (T : PiLp 2 H → PiLp 2 H) : IsCWCutter T = ∀ j, IsCompCutter j T := rfl
@[simp, grind =] theorem isCWCutter_iff {T : PiLp 2 H → PiLp 2 H} :
    IsCWCutter T ↔ ∀ j, IsCompCutter j T := Iff.rfl

/-- Residual-inner-product characterization of a $j$-cutter: $T$ is a $j$-cutter iff
$\mathrm{Fix}^j T \ne \emptyset$ and
$\|(T(x))_j - x_j\|_j^2 \le \langle (T(x))_j - x_j, z_j - x_j \rangle_j$ for all $x$ and
$z \in \mathrm{Fix}^j T$. -/
theorem isCompCutter_iff_norm_sub_sq_le_inner {j : J} {T : PiLp 2 H → PiLp 2 H} :
    IsCompCutter j T ↔ (compFixedPoints j T).Nonempty ∧
      ∀ x, ∀ z ∈ compFixedPoints j T, ‖T x j - x j‖ ^ 2 ≤ ⟪T x j - x j, z j - x j⟫_ℝ := by
  rw [isCompCutter_iff]
  refine and_congr_right' (forall_congr' fun x ↦ forall₂_congr fun z _ ↦ ?_)
  have hid : ⟪x j - T x j, z j - T x j⟫_ℝ = ‖T x j - x j‖ ^ 2 - ⟪T x j - x j, z j - x j⟫_ℝ := by
    have h1 : x j - T x j = -(T x j - x j) := by abel
    have h2 : z j - T x j = (z j - x j) - (T x j - x j) := by abel
    rw [h1, h2, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq]; ring
  rw [hid]; constructor <;> intro h <;> linarith

/-- The constant zero operator on `PiLp 2 H` is a componentwise cutter. -/
theorem isCWCutter_const_zero : IsCWCutter (fun _ : PiLp 2 H ↦ 0) :=
  fun _ ↦ ⟨⟨0, by simp⟩, fun _ z hz ↦ by simp [(mem_compFixedPoints_iff.mp hz).symm]⟩

/-- Every $j$-FNE operator with $\mathrm{Fix}^j T \ne \emptyset$ is a $j$-cutter. -/
theorem IsCompFirmlyNonexpansive.isCompCutter {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompFirmlyNonexpansive j T) (hfix : (compFixedPoints j T).Nonempty) :
    IsCompCutter j T := by
  refine ⟨hfix, fun x z hz ↦ ?_⟩
  have hfne := hT x z; rw [mem_compFixedPoints_iff.mp hz] at hfne
  have hid : ⟪x j - T x j, z j - T x j⟫_ℝ =
      ‖T x j - z j‖ ^ 2 - ⟪T x j - z j, x j - z j⟫_ℝ := by
    have h1 : x j - T x j = (x j - z j) - (T x j - z j) := by abel
    have h2 : z j - T x j = -(T x j - z j) := by abel
    rw [h1, h2, inner_neg_right, inner_sub_left, real_inner_comm (x j - z j),
      real_inner_self_eq_norm_sq]; ring
  linarith
/-- Every CW-FNE operator having a global fixed point is a CW-cutter. -/
theorem IsCWFirmlyNonexpansive.isCWCutter {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWFirmlyNonexpansive T) (hfix : (Function.fixedPoints T).Nonempty) : IsCWCutter T :=
  let ⟨z, hz⟩ := hfix
  fun j ↦ (hT j).isCompCutter ⟨z, mem_compFixedPoints_of_mem_fixedPoints hz j⟩

/-- Every $j$-cutter is $(1, j)$-SQNE. -/
theorem IsCompCutter.isCompStronglyQuasiNonexpansiveWith_one {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) : IsCompStronglyQuasiNonexpansiveWith 1 j T := by
  obtain ⟨hfix, hcut⟩ := isCompCutter_iff_norm_sub_sq_le_inner.mp hT
  refine ⟨zero_lt_one, hfix, fun x z hz ↦ ?_⟩
  have hsub : T x j - z j = (T x j - x j) - (z j - x j) := by abel
  rw [hsub, norm_sub_sq_real, norm_sub_rev (z j) (x j), one_mul]; linarith [hcut x z hz]
/-- Every $j$-cutter is $j$-SQNE. -/
theorem IsCompCutter.isCompStronglyQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) : IsCompStronglyQuasiNonexpansive j T :=
  ⟨1, hT.isCompStronglyQuasiNonexpansiveWith_one⟩
/-- Every $j$-cutter is $j$-sQNE. -/
theorem IsCompCutter.isCompStrictlyQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) : IsCompStrictlyQuasiNonexpansive j T :=
  hT.isCompStronglyQuasiNonexpansiveWith_one.isCompStrictlyQuasiNonexpansive
/-- Every $j$-cutter is $j$-QNE. -/
theorem IsCompCutter.isCompQuasiNonexpansive {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) : IsCompQuasiNonexpansive j T :=
  hT.isCompStrictlyQuasiNonexpansive.isCompQuasiNonexpansive
/-- Every CW-cutter is $(1)_{j \in J}$-CW-SQNE. -/
theorem IsCWCutter.isCWStronglyQuasiNonexpansiveWith_one {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWCutter T) : IsCWStronglyQuasiNonexpansiveWith (fun _ ↦ 1) T :=
  fun j ↦ (hT j).isCompStronglyQuasiNonexpansiveWith_one
/-- Every CW-cutter is CW-SQNE. -/
theorem IsCWCutter.isCWStronglyQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H} (hT : IsCWCutter T) :
    IsCWStronglyQuasiNonexpansive T := fun j ↦ (hT j).isCompStronglyQuasiNonexpansive
/-- Every CW-cutter is CW-sQNE. -/
theorem IsCWCutter.isCWStrictlyQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H} (hT : IsCWCutter T) :
    IsCWStrictlyQuasiNonexpansive T := fun j ↦ (hT j).isCompStrictlyQuasiNonexpansive
/-- Every CW-cutter is CW-QNE. -/
theorem IsCWCutter.isCWQuasiNonexpansive {T : PiLp 2 H → PiLp 2 H} (hT : IsCWCutter T) :
    IsCWQuasiNonexpansive T := fun j ↦ (hT j).isCompQuasiNonexpansive

/-- `diagOp U` is a $j$-cutter iff $U_j$ is a cutter. -/
@[grind =] theorem isCompCutter_diagOp_iff {j : J} {U : ∀ k, H k → H k} :
    IsCompCutter j (diagOp U) ↔ IsCutter (U j) := by
  rw [isCompCutter_iff, isCutter_iff, compFixedPoints_diagOp_nonempty_iff]
  refine and_congr_right' ⟨fun h u v hv ↦ ?_, fun h x z hz ↦ ?_⟩
  · simpa only [diagOp_apply, singleLp_same] using h (singleLp j u) (singleLp j v)
      (by rwa [mem_compFixedPoints_diagOp_iff, singleLp_same])
  · simpa only [diagOp_apply] using h (x j) (z j) (mem_compFixedPoints_diagOp_iff.mp hz)
/-- `diagOp U` is a CW-cutter iff every $U_j$ is a cutter. -/
@[grind =] theorem isCWCutter_diagOp_iff {U : ∀ j, H j → H j} :
    IsCWCutter (diagOp U) ↔ ∀ j, IsCutter (U j) := forall_congr' fun _ ↦ isCompCutter_diagOp_iff
/-- `assembleOp S` is a $j$-cutter iff $S_j$ is a $j$-cutter. -/
@[grind =] theorem isCompCutter_assembleOp_iff {j : J} {S : J → PiLp 2 H → PiLp 2 H} :
    IsCompCutter j (assembleOp S) ↔ IsCompCutter j (S j) := Iff.rfl
/-- `assembleOp S` is a CW-cutter iff each $S_j$ is a $j$-cutter. -/
@[grind =] theorem isCWCutter_assembleOp_iff {S : J → PiLp 2 H → PiLp 2 H} :
    IsCWCutter (assembleOp S) ↔ ∀ j, IsCompCutter j (S j) := Iff.rfl

/-! ### Half-Space Characterization and Convexity of $F_j(T)$ and $F^j(T)$ -/

/-- Closed half-space representation of each point-wise bisector sublevel set in $H_j$:
$\{u \in H_j \mid \|(T(x))_j - u\|_j \le \|x_j - u\|_j\} =
\{u \in H_j \mid 2 \langle x_j - (T(x))_j, u \rangle_j \le \|x_j\|_j^2 - \|(T(x))_j\|_j^2\}$. -/
theorem compQNESlice_halfspace_eq (j : J) (T : PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) :
    {z_j : H j | ‖T x j - z_j‖ ≤ ‖x j - z_j‖} =
      {z_j : H j | 2 * ⟪x j - T x j, z_j⟫_ℝ ≤ ‖x j‖ ^ 2 - ‖T x j‖ ^ 2} := by
  ext z_j; simp only [Set.mem_ofPred_eq]
  have hsq_iff : ‖T x j - z_j‖ ≤ ‖x j - z_j‖ ↔ ‖T x j - z_j‖ ^ 2 ≤ ‖x j - z_j‖ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2, fun h ↦ by
      have habs := sq_le_sq.mp h
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs⟩
  rw [hsq_iff, norm_sub_sq_real, norm_sub_sq_real, inner_sub_left]
  constructor <;> intro h <;> linarith

/-- For every coordinate $j$ and operator $T$, $F_j(T)$ is convex as an intersection of closed
half-spaces. -/
theorem convex_compQNESlice (j : J) (T : PiLp 2 H → PiLp 2 H) : Convex ℝ (compQNESlice j T) := by
  rw [compQNESlice_eq_iInter]; refine convex_iInter fun x ↦ ?_; rw [compQNESlice_halfspace_eq]
  intro u hu v hv a b ha hb hab; simp only [Set.mem_ofPred_eq] at hu hv ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
/-- For every coordinate $j$ and operator $T$, $F^j(T)$ is convex in `PiLp 2 H`. -/
theorem convex_compQNESet (j : J) (T : PiLp 2 H → PiLp 2 H) : Convex ℝ (compQNESet j T) := by
  intro u hu v hv a b ha hb hab; rw [mem_compQNESet_iff_mem_compQNESlice] at hu hv ⊢
  simpa only [PiLp.add_apply, PiLp.smul_apply] using convex_compQNESlice j T hu hv ha hb hab
/-- For every CW-QNE operator $T$, $\mathrm{Fix}(T)$ is convex. -/
theorem IsCWQuasiNonexpansive.convex_fixedPoints {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWQuasiNonexpansive T) : Convex ℝ (Function.fixedPoints T) := by
  rw [hT.fixedPoints_eq_iInter_compQNESet]; exact convex_iInter fun j ↦ convex_compQNESet j T

/-! ### Componentwise Relaxation of Cutters -/

/-- Coordinatewise squared-norm descent for `cwRelaxOp y T` of a $j$-cutter $T$ when $y_j > 0$: for
all $x$ and $z \in \mathrm{Fix}^j(T_y)$,
$\|(T_y(x))_j - z_j\|_j^2 \le \|x_j - z_j\|_j^2 - \frac{2 - y_j}{y_j} \|(T_y(x))_j - x_j\|_j^2$. -/
theorem IsCompCutter.norm_cwRelaxOp_sub_sq_le {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) {y : J → ℝ} (hy : 0 < y j) (x : PiLp 2 H)
    {z : PiLp 2 H} (hz : z ∈ compFixedPoints j (cwRelaxOp y T)) :
    ‖cwRelaxOp y T x j - z j‖ ^ 2 ≤
      ‖x j - z j‖ ^ 2 - ((2 - y j) / y j) * ‖cwRelaxOp y T x j - x j‖ ^ 2 := by
  rw [compFixedPoints_cwRelaxOp hy.ne' T] at hz
  have hcut := (isCompCutter_iff_norm_sub_sq_le_inner.mp hT).2 x z hz
  have hres : cwRelaxOp y T x j - x j = y j • (T x j - x j) := by
    rw [cwRelaxOp_apply, add_sub_cancel_left]
  have hsub : cwRelaxOp y T x j - z j = (x j - z j) + y j • (T x j - x j) := by
    rw [cwRelaxOp_apply]; abel
  have hexp : ‖(x j - z j) + y j • (T x j - x j)‖ ^ 2 =
      ‖x j - z j‖ ^ 2 + 2 * y j * ⟪x j - z j, T x j - x j⟫_ℝ + y j ^ 2 * ‖T x j - x j‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hy.le, real_inner_smul_right]; ring
  have hinner : ⟪x j - z j, T x j - x j⟫_ℝ = -⟪T x j - x j, z j - x j⟫_ℝ := by
    have hneg : x j - z j = -(z j - x j) := by abel
    rw [hneg, inner_neg_left, real_inner_comm]
  have hres_sq : ((2 - y j) / y j) * ‖cwRelaxOp y T x j - x j‖ ^ 2 =
      y j * (2 - y j) * ‖T x j - x j‖ ^ 2 := by
    rw [hres, norm_smul, Real.norm_of_nonneg hy.le, mul_pow]
    have hne : y j ≠ 0 := hy.ne'; field_simp [hne]
  rw [hsub, hexp, hinner, hres_sq]
  nlinarith [mul_le_mul_of_nonneg_left hcut (by positivity : 0 ≤ 2 * y j)]

/-- If $T$ is a $j$-cutter and $y_j \in (0, 2]$, then `cwRelaxOp y T` is $j$-QNE. -/
theorem IsCompCutter.isCompQuasiNonexpansive_cwRelaxOp {j : J} {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCompCutter j T) {y : J → ℝ} (hy : y j ∈ Set.Ioc 0 2) :
    IsCompQuasiNonexpansive j (cwRelaxOp y T) := by
  refine ⟨by rw [compFixedPoints_cwRelaxOp hy.1.ne' T]; exact hT.1, fun x z hz ↦ ?_⟩
  have hdesc := hT.norm_cwRelaxOp_sub_sq_le hy.1 x hz
  have hnonneg : 0 ≤ ((2 - y j) / y j) * ‖cwRelaxOp y T x j - x j‖ ^ 2 :=
    mul_nonneg (div_nonneg (sub_nonneg.mpr hy.2) hy.1.le) (sq_nonneg _)
  have habs := sq_le_sq.mp (by linarith : ‖cwRelaxOp y T x j - z j‖ ^ 2 ≤ ‖x j - z j‖ ^ 2)
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs
/-- If $T$ is a CW-cutter and $y_j \in (0, 2]$ for all $j \in J$, then `cwRelaxOp y T` is CW-QNE. -/
theorem IsCWCutter.isCWQuasiNonexpansive_cwRelaxOp {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWCutter T) {y : J → ℝ} (hy : ∀ j, y j ∈ Set.Ioc 0 2) :
    IsCWQuasiNonexpansive (cwRelaxOp y T) :=
  fun j ↦ (hT j).isCompQuasiNonexpansive_cwRelaxOp (hy j)

/-- If $T$ is a $j$-cutter and $y_j \in (0, 2)$, then `cwRelaxOp y T` is
$((2 - y_j) / y_j, j)$-SQNE. -/
theorem IsCompCutter.isCompStronglyQuasiNonexpansiveWith_cwRelaxOp {j : J}
    {T : PiLp 2 H → PiLp 2 H} (hT : IsCompCutter j T) {y : J → ℝ} (hy : y j ∈ Set.Ioo 0 2) :
    IsCompStronglyQuasiNonexpansiveWith ((2 - y j) / y j) j (cwRelaxOp y T) :=
  ⟨div_pos (sub_pos.mpr hy.2) hy.1, by rw [compFixedPoints_cwRelaxOp hy.1.ne' T]; exact hT.1,
    fun x _ hz ↦ hT.norm_cwRelaxOp_sub_sq_le hy.1 x hz⟩
/-- If $T$ is a CW-cutter and $y_j \in (0, 2)$ for every $j \in J$, then `cwRelaxOp y T` is
$r$-CW-SQNE with $r_j = (2 - y_j) / y_j$. -/
theorem IsCWCutter.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp {T : PiLp 2 H → PiLp 2 H}
    (hT : IsCWCutter T) {y : J → ℝ} (hy : ∀ j, y j ∈ Set.Ioo 0 2) :
    IsCWStronglyQuasiNonexpansiveWith (fun j ↦ (2 - y j) / y j) (cwRelaxOp y T) :=
  fun j ↦ (hT j).isCompStronglyQuasiNonexpansiveWith_cwRelaxOp (hy j)

/-! ### Convex Combinations of Componental Strictly QNE Operators and Cutters -/

private lemma sum_smul_coord {I : Type*} [Fintype I] (w : I → ℝ)
    (T : I → PiLp 2 H → PiLp 2 H) (x : PiLp 2 H) (j : J) :
    (∑ i, w i • T i x) j = ∑ i, w i • T i x j := by simp [ofLp_sum]

private lemma sum_smul_sub_coord {I : Type*} [Fintype I] {w : I → ℝ} (hw : ∑ i, w i = 1)
    (T : I → PiLp 2 H → PiLp 2 H) (x z : PiLp 2 H) (j : J) :
    (∑ i, w i • T i x) j - z j = ∑ i, w i • (T i x j - z j) := by
  have hz : z j = ∑ i, w i • z j := by rw [← Finset.sum_smul, hw, one_smul]
  rw [sum_smul_coord]; conv_lhs => rhs; rw [hz]
  simp [← Finset.sum_sub_distrib, smul_sub]

private lemma norm_sum_smul_sq_le {I : Type*} [Fintype I] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w : I → ℝ} (hw : w ∈ simplexWeights I) (u : I → E) :
    ‖∑ i, w i • u i‖ ^ 2 ≤ ∑ i, w i * ‖u i‖ ^ 2 := by
  obtain ⟨hw0, hw1⟩ := mem_simplexWeights_iff.mp hw; set v : E := ∑ i, w i • u i
  have hnonneg : 0 ≤ ∑ i, w i * ‖u i - v‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw0 i) (sq_nonneg _)
  have hexp : ∑ i, w i * ‖u i - v‖ ^ 2 =
      (∑ i, w i * ‖u i‖ ^ 2) - 2 * ∑ i, ⟪w i • u i, v⟫_ℝ + (∑ i, w i) * ‖v‖ ^ 2 := by
    have hterm : ∀ i : I, w i * ‖u i - v‖ ^ 2 =
        w i * ‖u i‖ ^ 2 - 2 * ⟪w i • u i, v⟫_ℝ + w i * ‖v‖ ^ 2 := fun i ↦ by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
  rw [hexp, ← sum_inner, hw1, one_mul, real_inner_self_eq_norm_sq] at hnonneg; linarith

private lemma norm_sum_sub_lt_of_not_mem_iInter {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompStrictlyQuasiNonexpansive j (T i))
    {w : I → ℝ} (hw : w ∈ intrinsicInterior ℝ (simplexWeights I))
    {x : PiLp 2 H} (hx : x ∉ ⋂ i, compQNESet j (T i))
    {z : PiLp 2 H} (hz : z ∈ ⋂ i, compQNESet j (T i)) :
    ‖(∑ i, w i • T i x) j - z j‖ < ‖x j - z j‖ := by
  obtain ⟨hw_pos, hw_sum⟩ := mem_intrinsicInterior_simplexWeights_iff.mp hw
  have hex : ∃ i₀, x ∉ compQNESet j (T i₀) := by by_contra! hall; exact hx (mem_iInter.mpr hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hi₀_fix : x ∉ compFixedPoints j (T i₀) := by
    rwa [(hT i₀).isCompQuasiNonexpansive.compFixedPoints_eq_compQNESet]
  have hzi : ∀ i, z ∈ compQNESet j (T i) := mem_iInter.mp hz
  calc ‖(∑ i, w i • T i x) j - z j‖
      = ‖∑ i, w i • (T i x j - z j)‖ := by rw [sum_smul_sub_coord hw_sum]
    _ ≤ ∑ i, ‖w i • (T i x j - z j)‖ := norm_sum_le _ _
    _ = ∑ i, w i * ‖T i x j - z j‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_pos i).le]
    _ < ∑ i, w i * ‖x j - z j‖ :=
        Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left
          (mem_compQNESet_iff.mp (hzi i) x) (hw_pos i).le) ⟨i₀, Finset.mem_univ i₀,
          mul_lt_mul_of_pos_left
            ((hT i₀).2 x hi₀_fix z (compQNESet_subset_compFixedPoints j (T i₀) (hzi i₀)))
            (hw_pos i₀)⟩
    _ = ‖x j - z j‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- For $j$-sQNE operators $T_i$ with $\bigcap_{i \in I} F^j(T_i) \ne \emptyset$ and
$w \in \mathrm{ri}\,\Delta_I$, $F^j(\sum_{i \in I} w_i T_i) = \bigcap_{i \in I} F^j(T_i)$. -/
theorem compQNESet_sum_eq_iInter_of_mem_intrinsicInterior {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompStrictlyQuasiNonexpansive j (T i))
    (hinter : (⋂ i, compQNESet j (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ intrinsicInterior ℝ (simplexWeights I)) :
    compQNESet j (fun x ↦ ∑ i, w i • T i x) = ⋂ i, compQNESet j (T i) := by
  obtain ⟨hw_pos, hw_sum⟩ := mem_intrinsicInterior_simplexWeights_iff.mp hw
  refine Subset.antisymm (fun x hx ↦ ?_) (fun z hz ↦ ?_)
  · by_contra hx_not; obtain ⟨z, hz⟩ := hinter
    have hlt := norm_sum_sub_lt_of_not_mem_iInter hT hw hx_not hz
    rw [mem_compFixedPoints_iff.mp
      (compQNESet_subset_compFixedPoints j (fun u ↦ ∑ i, w i • T i u) hx)] at hlt
    exact lt_irrefl _ hlt
  · rw [mem_compQNESet_iff]; intro x
    have hzi : ∀ i, z ∈ compQNESet j (T i) := mem_iInter.mp hz
    calc ‖(∑ i, w i • T i x) j - z j‖
        = ‖∑ i, w i • (T i x j - z j)‖ := by rw [sum_smul_sub_coord hw_sum]
      _ ≤ ∑ i, ‖w i • (T i x j - z j)‖ := norm_sum_le _ _
      _ = ∑ i, w i * ‖T i x j - z j‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hw_pos i).le]
      _ ≤ ∑ i, w i * ‖x j - z j‖ := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (mem_compQNESet_iff.mp (hzi i) x) (hw_pos i).le
      _ = ‖x j - z j‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- For $j$-sQNE operators $T_i$ with $\bigcap_{i \in I} F^j(T_i) \ne \emptyset$ and
$w \in \mathrm{ri}\,\Delta_I$, $\sum_{i \in I} w_i T_i$ is $j$-sQNE. -/
theorem isCompStrictlyQuasiNonexpansive_sum_of_mem_intrinsicInterior {I : Type*} [Fintype I]
    {j : J} {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompStrictlyQuasiNonexpansive j (T i))
    (hinter : (⋂ i, compQNESet j (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ intrinsicInterior ℝ (simplexWeights I)) :
    IsCompStrictlyQuasiNonexpansive j (fun x ↦ ∑ i, w i • T i x) := by
  set S : PiLp 2 H → PiLp 2 H := fun x ↦ ∑ i, w i • T i x
  have hF := compQNESet_sum_eq_iInter_of_mem_intrinsicInterior hT hinter hw
  have hFix_sub : compFixedPoints j S ⊆ ⋂ i, compQNESet j (T i) := fun x hx ↦ by
    by_contra hx_not; obtain ⟨z, hz⟩ := hinter
    have hlt := norm_sum_sub_lt_of_not_mem_iInter hT hw hx_not hz
    rw [mem_compFixedPoints_iff.mp hx] at hlt; exact lt_irrefl _ hlt
  have hFix_eq : compFixedPoints j S = ⋂ i, compQNESet j (T i) :=
    Subset.antisymm hFix_sub (hF ▸ compQNESet_subset_compFixedPoints j S)
  refine ⟨hFix_eq ▸ hinter, fun x hx z hz ↦ ?_⟩
  rw [hFix_eq] at hx hz; exact norm_sum_sub_lt_of_not_mem_iInter hT hw hx hz

/-- Support-indexed fixed-point set of a convex combination $w \in \Delta_I$ of $j$-cutters sharing
a common $j$-fixed point:
$\mathrm{Fix}^j(\sum_i w_i T_i) = \{z \mid \forall i,\; w_i > 0 \to z \in \mathrm{Fix}^j T_i\}$. -/
theorem compFixedPoints_sum_of_mem_simplexWeights {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hinter : (⋂ i, compFixedPoints j (T i)).Nonempty) {w : I → ℝ} (hw : w ∈ simplexWeights I) :
    compFixedPoints j (fun x ↦ ∑ i, w i • T i x) =
      {z | ∀ i, 0 < w i → z ∈ compFixedPoints j (T i)} := by
  obtain ⟨hw0, hw1⟩ := mem_simplexWeights_iff.mp hw; obtain ⟨z₀, hz₀⟩ := hinter
  ext z; simp only [mem_compFixedPoints_iff, Set.mem_ofPred_eq]
  constructor
  · intro hz i hwi
    have hdiff_zero : ∑ k, w k • (T k z j - z j) = 0 := by
      rw [← sum_smul_sub_coord hw1 T z z j, hz, sub_self]
    have hsum_le : ∑ k, w k * ‖T k z j - z j‖ ^ 2 ≤ 0 := calc
      ∑ k, w k * ‖T k z j - z j‖ ^ 2
        ≤ ∑ k, w k * ⟪T k z j - z j, z₀ j - z j⟫_ℝ := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left
            ((isCompCutter_iff_norm_sub_sq_le_inner.mp (hT k)).2 z z₀ (mem_iInter.mp hz₀ k)) (hw0 k)
      _ = ⟪∑ k, w k • (T k z j - z j), z₀ j - z j⟫_ℝ := by
          simp_rw [← real_inner_smul_left]; exact (sum_inner _ _ _).symm
      _ = 0 := by rw [hdiff_zero, inner_zero_left]
    have hall_zero : ∀ k ∈ Finset.univ, w k * ‖T k z j - z j‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg (hw0 k) (sq_nonneg _)).mp
        (le_antisymm hsum_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw0 k) (sq_nonneg _)))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hall_zero i (Finset.mem_univ i))).resolve_left hwi.ne')))
  · intro hz; refine sub_eq_zero.mp ?_; rw [sum_smul_sub_coord hw1]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hw0 i) with hwi0 | hwi_pos
    · rw [← hwi0, zero_smul]
    · rw [hz i hwi_pos, sub_self, smul_zero]

/-- Any convex combination $\sum_{i \in I} w_i T_i$ with $w \in \Delta_I$ of $j$-cutters sharing a
common $j$-fixed point is a $j$-cutter. -/
theorem isCompCutter_sum_of_mem_simplexWeights {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hinter : (⋂ i, compFixedPoints j (T i)).Nonempty) {w : I → ℝ} (hw : w ∈ simplexWeights I) :
    IsCompCutter j (fun x ↦ ∑ i, w i • T i x) := by
  obtain ⟨hw0, hw1⟩ := mem_simplexWeights_iff.mp hw
  set S : PiLp 2 H → PiLp 2 H := fun x ↦ ∑ i, w i • T i x
  have hFix := compFixedPoints_sum_of_mem_simplexWeights hT hinter hw; obtain ⟨z₀, hz₀⟩ := hinter
  rw [isCompCutter_iff_norm_sub_sq_le_inner]
  refine ⟨⟨z₀, by rw [hFix]; exact fun i _ ↦ mem_iInter.mp hz₀ i⟩, fun x z hz ↦ ?_⟩
  rw [hFix] at hz
  calc ‖S x j - x j‖ ^ 2
      = ‖∑ i, w i • (T i x j - x j)‖ ^ 2 := by rw [sum_smul_sub_coord hw1]
    _ ≤ ∑ i, w i * ‖T i x j - x j‖ ^ 2 := norm_sum_smul_sq_le hw _
    _ ≤ ∑ i, w i * ⟪T i x j - x j, z j - x j⟫_ℝ := Finset.sum_le_sum fun i _ ↦ by
        rcases eq_or_lt_of_le (hw0 i) with hwi0 | hwi_pos
        · simp [← hwi0]
        · exact mul_le_mul_of_nonneg_left
            ((isCompCutter_iff_norm_sub_sq_le_inner.mp (hT i)).2 x z (hz i hwi_pos)) hwi_pos.le
    _ = ⟪∑ i, w i • (T i x j - x j), z j - x j⟫_ℝ := by
        simp_rw [← real_inner_smul_left]; exact (sum_inner _ _ _).symm
    _ = ⟪S x j - x j, z j - x j⟫_ℝ := by rw [sum_smul_sub_coord hw1]

/-- For $j$-cutters $T_i$ with $\bigcap_{i \in I} \mathrm{Fix}^j T_i \ne \emptyset$ and
$w \in \mathrm{ri}\,\Delta_I$,
$\mathrm{Fix}^j(\sum_{i \in I} w_i T_i) = \bigcap_{i \in I} \mathrm{Fix}^j T_i$. -/
theorem compFixedPoints_sum_eq_iInter_of_mem_intrinsicInterior {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hinter : (⋂ i, compFixedPoints j (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ intrinsicInterior ℝ (simplexWeights I)) :
    compFixedPoints j (fun x ↦ ∑ i, w i • T i x) = ⋂ i, compFixedPoints j (T i) := by
  have hw_pos := (mem_intrinsicInterior_simplexWeights_iff.mp hw).1
  rw [compFixedPoints_sum_of_mem_simplexWeights hT hinter (intrinsicInterior_subset hw)]
  ext z; simp [hw_pos]
/-- For $j$-cutters $T_i$ with $\bigcap_{i \in I} \mathrm{Fix}^j T_i \ne \emptyset$ and
$w \in \mathrm{ri}\,\Delta_I$, $\sum_{i \in I} w_i T_i$ is a $j$-cutter. -/
theorem isCompCutter_sum_of_compFixedPoints_nonempty {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hinter : (⋂ i, compFixedPoints j (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ intrinsicInterior ℝ (simplexWeights I)) :
    IsCompCutter j (fun x ↦ ∑ i, w i • T i x) :=
  isCompCutter_sum_of_mem_simplexWeights hT hinter (intrinsicInterior_subset hw)
/-- For $j$-cutters $T_i$ sharing a global fixed point and $w \in \mathrm{ri}\,\Delta_I$,
$\sum_{i \in I} w_i T_i$ is a $j$-cutter. -/
theorem isCompCutter_sum_of_mem_intrinsicInterior {I : Type*} [Fintype I] {j : J}
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ intrinsicInterior ℝ (simplexWeights I)) :
    IsCompCutter j (fun x ↦ ∑ i, w i • T i x) :=
  let ⟨z, hz⟩ := hfix
  isCompCutter_sum_of_compFixedPoints_nonempty hT
    ⟨z, mem_iInter.mpr fun i ↦ mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz i) j⟩ hw
/-- Any convex combination $\sum_{i \in I} w_i T_i$ with $w \in \Delta_I$ of CW-cutters sharing a
global fixed point is a CW-cutter. -/
theorem isCWCutter_sum_of_mem_simplexWeights {I : Type*} [Fintype I]
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWCutter (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) {w : I → ℝ} (hw : w ∈ simplexWeights I) :
    IsCWCutter (fun x ↦ ∑ i, w i • T i x) :=
  let ⟨z, hz⟩ := hfix
  fun j ↦ isCompCutter_sum_of_mem_simplexWeights (fun i ↦ hT i j)
    ⟨z, mem_iInter.mpr fun i ↦ mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz i) j⟩ hw

/-- If $T_i$ are CW-cutters sharing a global fixed point and $w \in \Delta_I$ satisfies $w_i > 0$
for all $i$, then $\mathrm{Fix}(\sum_{i \in I} w_i T_i) = \bigcap_{i \in I} \mathrm{Fix}(T_i)$. -/
theorem fixedPoints_sum_eq_iInter_of_pos {I : Type*} [Fintype I]
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWCutter (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty) {w : I → ℝ}
    (hw : w ∈ simplexWeights I) (hw_pos : ∀ i, 0 < w i) :
    Function.fixedPoints (fun x ↦ ∑ i, w i • T i x) = ⋂ i, Function.fixedPoints (T i) := by
  have hw_ri : w ∈ intrinsicInterior ℝ (simplexWeights I) :=
    mem_intrinsicInterior_simplexWeights_iff.mpr ⟨hw_pos, (mem_simplexWeights_iff.mp hw).2⟩
  obtain ⟨z₀, hz₀⟩ := hfix; rw [fixedPoints_eq_iInter_compFixedPoints]
  have hcoord : ∀ j : J, compFixedPoints j (fun x ↦ ∑ i, w i • T i x) =
      ⋂ i, compFixedPoints j (T i) := fun j ↦
    compFixedPoints_sum_eq_iInter_of_mem_intrinsicInterior (fun i ↦ hT i j)
      ⟨z₀, mem_iInter.mpr fun i ↦ mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz₀ i) j⟩
      hw_ri
  simp_rw [hcoord, fixedPoints_eq_iInter_compFixedPoints]; exact iInter_comm _

/-! ### Diagonally-Relaxed Simultaneous Cutter Operator (`nonlinDropOp`) -/

private lemma nonlinDropOp_eq_cwRelaxOp_assembleOp {I : Type*} [Fintype I]
    {w : I → J → ℝ} (hw_pos : ∀ j, 0 < ∑ i, w i j) (lam : J → ℝ)
    (T : I → PiLp 2 H → PiLp 2 H) :
    nonlinDropOp w lam T =
      cwRelaxOp (fun j ↦ lam j * ∑ i, w i j)
        (assembleOp fun j x ↦ ∑ i, (w i j / ∑ k, w k j) • T i x) := by
  ext x j; set W : ℝ := ∑ i, w i j
  have hsum1 : ∑ i, w i j / W = 1 := by rw [← Finset.sum_div]; exact div_self (hw_pos j).ne'
  rw [nonlinDropOp_apply, cwRelaxOp_apply, assembleOp_apply,
    sum_smul_sub_coord hsum1 T x x j, mul_smul, Finset.smul_sum (r := W)]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ (hw_pos j).ne']

/-- Componental fixed-point set of `nonlinDropOp` when $w_{ij} \ge 0$,
$w_{\cdot j} = \sum_i w_{ij} > 0$, $\lambda_j \ne 0$, and $T_i$ are $j$-cutters sharing a common
$j$-fixed point. -/
theorem compFixedPoints_nonlinDropOp {I : Type*} [Fintype I] {j : J}
    {w : I → J → ℝ} (hw : ∀ i, 0 ≤ w i j) (hw_pos : 0 < ∑ i, w i j)
    {lam : J → ℝ} (hlam : lam j ≠ 0)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCompCutter j (T i))
    (hinter : (⋂ i, compFixedPoints j (T i)).Nonempty) :
    compFixedPoints j (nonlinDropOp w lam T) =
      {z | ∀ i, 0 < w i j → z ∈ compFixedPoints j (T i)} := by
  set W : ℝ := ∑ i, w i j
  let v : I → ℝ := fun i ↦ w i j / W
  have hv : v ∈ simplexWeights I := mem_simplexWeights_iff.mpr
    ⟨fun i ↦ div_nonneg (hw i) hw_pos.le, by
      simp only [v, ← Finset.sum_div]; exact div_self hw_pos.ne'⟩
  have hEq : ∀ z : PiLp 2 H, nonlinDropOp w lam T z j =
      z j + (lam j * W) • ((∑ i, v i • T i z) j - z j) := fun z ↦ by
    rw [nonlinDropOp_apply, sum_smul_sub_coord (mem_simplexWeights_iff.mp hv).2 T z z j,
      mul_smul, Finset.smul_sum (r := W)]
    congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hw_pos.ne']
  have hprod_ne : lam j * W ≠ 0 := mul_ne_zero hlam hw_pos.ne'
  have hsame : compFixedPoints j (nonlinDropOp w lam T) =
      compFixedPoints j (fun x ↦ ∑ i, v i • T i x) := by
    ext z; simp only [mem_compFixedPoints_iff, hEq z, add_eq_left, smul_eq_zero, hprod_ne,
      false_or, sub_eq_zero]
  rw [hsame, compFixedPoints_sum_of_mem_simplexWeights hT hinter hv]
  ext z; simp only [Set.mem_ofPred_eq, v]
  exact forall_congr' fun i ↦ imp_congr_left (div_pos_iff_of_pos_right hw_pos)

/-- **Strong quasi-nonexpansiveness of `nonlinDropOp`**: if $w_{ij} \ge 0$,
$w_{\cdot j} = \sum_{i \in I} w_{ij} > 0$, each $T_i$ is a CW-cutter,
$\bigcap_{i \in I} \mathrm{Fix}(T_i) \ne \emptyset$, and $\lambda_j \in (0, 2 / w_{\cdot j})$ for
all $j \in J$, then `nonlinDropOp w lam T` is $r$-CW-SQNE with
$r_j = (2 - \lambda_j w_{\cdot j}) / (\lambda_j w_{\cdot j})$. -/
theorem isCWStronglyQuasiNonexpansiveWith_nonlinDropOp {I : Type*} [Fintype I]
    {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw_pos : ∀ j, 0 < ∑ i, w i j)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWCutter (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {lam : J → ℝ} (hlam : ∀ j, lam j ∈ Set.Ioo 0 (2 / ∑ i, w i j)) :
    IsCWStronglyQuasiNonexpansiveWith
      (fun j ↦ (2 - lam j * ∑ i, w i j) / (lam j * ∑ i, w i j)) (nonlinDropOp w lam T) := by
  obtain ⟨z₀, hz₀⟩ := hfix
  let S : PiLp 2 H → PiLp 2 H := assembleOp fun j x ↦ ∑ i, (w i j / ∑ k, w k j) • T i x
  have hS : IsCWCutter S := isCWCutter_assembleOp_iff.mpr fun j ↦ by
    have hv : (fun i ↦ w i j / ∑ k, w k j) ∈ simplexWeights I := mem_simplexWeights_iff.mpr
      ⟨fun i ↦ div_nonneg (hw i j) (hw_pos j).le, by
        rw [← Finset.sum_div]; exact div_self (hw_pos j).ne'⟩
    exact isCompCutter_sum_of_mem_simplexWeights (fun i ↦ hT i j)
      ⟨z₀, mem_iInter.mpr fun i ↦ mem_compFixedPoints_of_mem_fixedPoints (mem_iInter.mp hz₀ i) j⟩ hv
  have hy : ∀ j, lam j * ∑ i, w i j ∈ Set.Ioo 0 2 := fun j ↦
    ⟨mul_pos (hlam j).1 (hw_pos j),
      (mul_lt_mul_of_pos_right (hlam j).2 (hw_pos j)).trans_eq (div_mul_cancel₀ 2 (hw_pos j).ne')⟩
  rw [nonlinDropOp_eq_cwRelaxOp_assembleOp hw_pos lam T]
  exact hS.isCWStronglyQuasiNonexpansiveWith_cwRelaxOp hy

/-- Unit-column-sum specialization of `isCWStronglyQuasiNonexpansiveWith_nonlinDropOp`: when
$\sum_{i \in I} w_{ij} = 1$ and $\lambda_j \in (0, 2)$ for all $j \in J$, `nonlinDropOp w lam T` is
$r$-CW-SQNE with $r_j = (2 - \lambda_j) / \lambda_j$. -/
theorem isCWStronglyQuasiNonexpansiveWith_nonlinDropOp_of_sum_eq_one {I : Type*} [Fintype I]
    {w : I → J → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hw_one : ∀ j, ∑ i, w i j = 1)
    {T : I → PiLp 2 H → PiLp 2 H} (hT : ∀ i, IsCWCutter (T i))
    (hfix : (⋂ i, Function.fixedPoints (T i)).Nonempty)
    {lam : J → ℝ} (hlam : ∀ j, lam j ∈ Set.Ioo 0 2) :
    IsCWStronglyQuasiNonexpansiveWith (fun j ↦ (2 - lam j) / lam j) (nonlinDropOp w lam T) := by
  simpa only [hw_one, mul_one] using isCWStronglyQuasiNonexpansiveWith_nonlinDropOp hw
    (fun j ↦ by rw [hw_one j]; exact zero_lt_one) hT hfix
    (fun j ↦ by rw [hw_one j, div_one]; exact hlam j)

end CompInnerCoord

section CompFintypeInner

variable {J : Type*} [Fintype J] {H : J → Type*} [∀ j, NormedAddCommGroup (H j)]
  [∀ j, InnerProductSpace ℝ (H j)]

/-- Every componentwise cutter on a finite product `PiLp 2 H` is a global cutter. -/
theorem IsCWCutter.isCutter {T : PiLp 2 H → PiLp 2 H} (hT : IsCWCutter T) : IsCutter T := by
  rw [isCutter_iff]; refine ⟨hT.isCWQuasiNonexpansive.nonempty_fixedPoints, fun x z hz ↦ ?_⟩
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun j _ ↦ (hT j).2 x z (mem_compFixedPoints_of_mem_fixedPoints hz j)

end CompFintypeInner

/-! ### Non-Decomposability Witness and Sharpness Counterexamples on $\mathbb{R}^2$ -/

section PlaneExamplesAndCounterexamples

/-- Coupled nonlinear operator $(x_0, x_1) \mapsto (\frac{x_1^2}{1 + x_1^2} x_0, 0)$ on
`EuclideanSpace ℝ (Fin 2)`, which is a CW-cutter (hence CW-QNE) yet fails coordinate decoupling. -/
noncomputable def coupledQNEPlaneOp (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toLp 2 ![(x 1 ^ 2 / (1 + x 1 ^ 2)) * x 0, 0]
theorem coupledQNEPlaneOp_def :
    coupledQNEPlaneOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
      toLp 2 ![(x 1 ^ 2 / (1 + x 1 ^ 2)) * x 0, 0] := rfl
@[simp, grind =] theorem coupledQNEPlaneOp_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQNEPlaneOp x 0 = (x 1 ^ 2 / (1 + x 1 ^ 2)) * x 0 := rfl
@[simp, grind =] theorem coupledQNEPlaneOp_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coupledQNEPlaneOp x 1 = 0 := rfl

/-- `coupledQNEPlaneOp` is a componentwise cutter on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCWCutter_coupledQNEPlaneOp : IsCWCutter coupledQNEPlaneOp := by
  intro j; fin_cases j
  · dsimp only; simp only [Fin.zero_eta]; refine ⟨⟨0, by simp⟩, fun x z hz ↦ ?_⟩
    rw [mem_compFixedPoints_iff, coupledQNEPlaneOp_apply_zero] at hz
    have hden_pos : 0 < 1 + z 1 ^ 2 := by positivity
    have hz0 : z 0 = 0 := by
      have hdiff : z 0 / (1 + z 1 ^ 2) = 0 := by
        have hne : 1 + z 1 ^ 2 ≠ 0 := hden_pos.ne'; field_simp [hne] at hz ⊢; linarith
      exact (div_eq_zero_iff.mp hdiff).resolve_right hden_pos.ne'
    set c : ℝ := x 1 ^ 2 / (1 + x 1 ^ 2)
    have hc0 : 0 ≤ c := div_nonneg (sq_nonneg _) (by positivity)
    have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    rw [coupledQNEPlaneOp_apply_zero, hz0, RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1)) (sq_nonneg (x 0))]
  · dsimp only; simp only [Fin.mk_one]; refine ⟨⟨0, by simp⟩, fun x z hz ↦ ?_⟩
    rw [mem_compFixedPoints_iff, coupledQNEPlaneOp_apply_one] at hz; simp [← hz]
/-- `coupledQNEPlaneOp` is componentwise quasi-nonexpansive on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isCWQuasiNonexpansive_coupledQNEPlaneOp : IsCWQuasiNonexpansive coupledQNEPlaneOp :=
  isCWCutter_coupledQNEPlaneOp.isCWQuasiNonexpansive
/-- The CW-cutter / CW-QNE operator `coupledQNEPlaneOp` maps two points with equal $0$-th coordinate
to distinct $0$-th output coordinates. -/
theorem exists_coord_eq_apply_ne_coupledQNEPlaneOp :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      x 0 = y 0 ∧ coupledQNEPlaneOp x 0 ≠ coupledQNEPlaneOp y 0 := by
  refine ⟨toLp 2 ![1, 0], toLp 2 ![1, 1], rfl, ?_⟩
  simp only [coupledQNEPlaneOp_apply_zero]; norm_num [PiLp.toLp_apply]
/-- Consequently, `coupledQNEPlaneOp` admits no diagonal decomposition `diagOp U`. -/
theorem coupledQNEPlaneOp_ne_diagOp (U : Fin 2 → ℝ → ℝ) : coupledQNEPlaneOp ≠ diagOp U := by
  obtain ⟨x, y, hxy0, hne⟩ := exists_coord_eq_apply_ne_coupledQNEPlaneOp
  intro hEq; apply hne; rw [hEq, diagOp_apply, diagOp_apply, hxy0]

/-- At the upper boundary $y = (2, 2) \in (0, 2]^2$, `cwRelaxOp y 0` on `EuclideanSpace ℝ (Fin 2)`
fails to be $0$-SQNE for any $\rho > 0$. -/
theorem not_isCompStronglyQuasiNonexpansive_zero_cwRelaxOp_two :
    ¬ IsCompStronglyQuasiNonexpansive (0 : Fin 2)
      (cwRelaxOp (fun _ ↦ (2 : ℝ)) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0)) := by
  rintro ⟨ρ, hρ, -, hsq⟩; have hx := hsq (toLp 2 ![1, 0]) 0 (by simp)
  simp only [cwRelaxOp_apply, PiLp.zero_apply, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hx
  norm_num [PiLp.toLp_apply] at hx; linarith
/-- At the upper boundary $y = (2, 2) \in (0, 2]^2$, `cwRelaxOp y 0` on `EuclideanSpace ℝ (Fin 2)`
fails to be CW-SQNE. -/
theorem not_isCWStronglyQuasiNonexpansive_cwRelaxOp_two :
    ¬ IsCWStronglyQuasiNonexpansive
      (cwRelaxOp (fun _ ↦ (2 : ℝ)) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0)) :=
  fun h ↦ not_isCompStronglyQuasiNonexpansive_zero_cwRelaxOp_two (h 0)

/-- Counterexample with $w_{\cdot j} = 4 > 1$ and $\lambda_j = 3 / 8 \in (0, 2 / 4)$ on
`EuclideanSpace ℝ (Fin 2)`: `nonlinDropOp` fails to be $r$-CW-SQNE for the unscaled parameter
$r_j = (2 - \lambda_j) / \lambda_j = 13 / 3 > 0$. -/
theorem not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_four :
    ¬ IsCWStronglyQuasiNonexpansiveWith
      (fun _ : Fin 2 ↦ (2 - (3 / 8 : ℝ)) / (3 / 8 : ℝ))
      (nonlinDropOp (fun (_ : Fin 1) (_ : Fin 2) ↦ (4 : ℝ)) (fun _ ↦ (3 / 8 : ℝ))
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))) := by
  intro h; have hx := (h 0).2.2 (toLp 2 ![1, 0]) 0 (by simp)
  simp only [nonlinDropOp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    PiLp.zero_apply, sub_zero, Real.norm_eq_abs, smul_eq_mul] at hx
  norm_num [PiLp.toLp_apply] at hx
/-- Counterexample with $w_{\cdot j} = 1 / 2 \in (0, 1)$ and $\lambda_j = 3 \in (0, 4)$ on
`EuclideanSpace ℝ (Fin 2)`: $(2 - \lambda_j) / \lambda_j = -1 / 3 < 0$, so `nonlinDropOp` fails to
be $r$-CW-SQNE for $r_j = (2 - \lambda_j) / \lambda_j$. -/
theorem not_isCWStronglyQuasiNonexpansiveWith_unscaled_nonlinDropOp_half :
    ¬ IsCWStronglyQuasiNonexpansiveWith
      (fun _ : Fin 2 ↦ (2 - (3 : ℝ)) / (3 : ℝ))
      (nonlinDropOp (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 / 2 : ℝ)) (fun _ ↦ (3 : ℝ))
        (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 2)))) := by
  intro h; have hpos := (h 0).1; norm_num at hpos

end PlaneExamplesAndCounterexamples

end Papers.arxiv_2111_02830
