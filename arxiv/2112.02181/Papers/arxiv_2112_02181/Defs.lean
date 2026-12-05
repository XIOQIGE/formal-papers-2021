module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Manish Krishan Lal,
   Xianfu Wang, "Projections onto hyperbolas or bilinear constraint sets in Hilbert spaces",
   arXiv:2112.02181, https://arxiv.org/abs/2112.02181. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.NearestPoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Definitions, Coordinate Transformations, and Secular Function

Core sets, quadratic objective, set-valued metric projections on `X × X` (anchored to
`VariationalAnalysis.nearestPts` on `WithLp 2 (X × X)`), planar rotations `A_φ`, reflection
symmetries `T₁` and `T₂`, scaling/rotation reformulations, and root existence/uniqueness for the
secular equation `H(λ) = 0` on `(-1, 1)`.

## Main declarations

- `Papers.arxiv_2112_02181.bilinearSet`, `Papers.arxiv_2112_02181.hyperbolaSet`:
  the bilinear constraint set
  $C_\gamma = \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$ and hyperbola
  $\tilde{C}_\gamma = \{(u, v) \in X \times X \mid \|u\|^2 - \|v\|^2 = 2\gamma\}$.
- `Papers.arxiv_2112_02181.quadObj`, `Papers.arxiv_2112_02181.projSet`:
  squared Euclidean product objective and set-valued nearest-point projection on `X × X`.
- `Papers.arxiv_2112_02181.rotOp`, `Papers.arxiv_2112_02181.swapLinearEquiv`,
  `Papers.arxiv_2112_02181.negSndLinearEquiv`: rotation $A_\phi$ and reflections $T_1, T_2$.
- `Papers.arxiv_2112_02181.projSet_hyperbolaSet_eq_smul`,
  `Papers.arxiv_2112_02181.projSet_bilinearSet_eq_rotOp`: scaling and $\pi/4$-rotation
  projection equivalences.
- `Papers.arxiv_2112_02181.secularFun`, `Papers.arxiv_2112_02181.secularRoot`,
  `Papers.arxiv_2112_02181.existsUnique_secularFun_eq_zero`: rational secular function
  $H(\lambda)$ and its unique root $\lambda \in (-1, 1)$.

## Source correspondence

Formalizes definitions and preliminary propositions from `BLW.tex`
(`arXiv:2112.02181`):

- Equation `\label{e:defC}`: `bilinearSet`.
- Section 3.1 (`\label{s:existence}`, problems `(P)`, `(\tilde{P}_1)`, `(\tilde{P}_\gamma)`):
  `quadObj`, `hyperbolaSet`, `projSet`.
- Definition `\label{f:rotation}`: `rotOp`, `rotOp_comp_neg`, `rotOp_symm`.
- Proposition `\label{p:reformulate}`: `projSet_hyperbolaSet_eq_smul`,
  `projSet_bilinearSet_eq_rotOp`.
- Section 3.2 (`\label{eq:main}`, Proposition `\label{p:2011d4.1}`(iii)): `secularFun`,
  `existsUnique_secularFun_eq_zero`, `secularRoot`.
- Section 5 (`T_1`, `T_2` identities in Theorems `\label{t:20114711}` and
  `\label{t:negativegamma}`): `swapLinearEquiv`, `negSndLinearEquiv`,
  `projSet_hyperbolaSet_neg_eq`, `projSet_bilinearSet_neg_eq`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2112_02181

/-! ### Constraint Sets, Quadratic Objective, and Set-Valued Projection -/

section BilinearSet

variable {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- The bilinear constraint set
$C_\gamma = \{(x, y) \in X \times X \mid \langle x, y \rangle = \gamma\}$. -/
def bilinearSet (γ : ℝ) : Set (X × X) :=
  {p : X × X | ⟪p.1, p.2⟫_ℝ = γ}

/-- Definitional unfolding of `bilinearSet`. -/
theorem bilinearSet_def (γ : ℝ) :
    bilinearSet (X := X) γ = {p : X × X | ⟪p.1, p.2⟫_ℝ = γ} :=
  rfl

/-- Membership characterization for `bilinearSet`. -/
@[simp, grind =]
theorem mem_bilinearSet_iff {γ : ℝ} {p : X × X} :
    p ∈ bilinearSet γ ↔ ⟪p.1, p.2⟫_ℝ = γ :=
  Iff.rfl

end BilinearSet

section HyperbolaAndProjection

variable {X : Type*} [SeminormedAddCommGroup X]

/-- The hyperbola set
$\tilde{C}_\gamma = \{(u, v) \in X \times X \mid \|u\|^2 - \|v\|^2 = 2\gamma\}$. -/
def hyperbolaSet (γ : ℝ) : Set (X × X) :=
  {p : X × X | ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = 2 * γ}

/-- Definitional unfolding of `hyperbolaSet`. -/
theorem hyperbolaSet_def (γ : ℝ) :
    hyperbolaSet (X := X) γ = {p : X × X | ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = 2 * γ} :=
  rfl

/-- Membership characterization for `hyperbolaSet`. -/
@[simp, grind =]
theorem mem_hyperbolaSet_iff {γ : ℝ} {p : X × X} :
    p ∈ hyperbolaSet γ ↔ ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = 2 * γ :=
  Iff.rfl

/-- The squared Euclidean product objective $f(x, y) = \|x - x_0\|^2 + \|y - y_0\|^2$. -/
def quadObj (x₀ y₀ x y : X) : ℝ :=
  ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2

/-- Definitional unfolding of `quadObj`. -/
theorem quadObj_def (x₀ y₀ x y : X) :
    quadObj x₀ y₀ x y = ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 :=
  rfl

/-- Evaluation formula for `quadObj`. -/
@[simp, grind =]
theorem quadObj_apply (x₀ y₀ x y : X) :
    quadObj x₀ y₀ x y = ‖x - x₀‖ ^ 2 + ‖y - y₀‖ ^ 2 :=
  rfl

/-- `quadObj` equals the squared `L²`-product distance on `WithLp 2 (X × X)`. -/
theorem quadObj_eq_dist_sq (p₀ p : X × X) :
    quadObj p₀.1 p₀.2 p.1 p.2 =
      dist (WithLp.toLp 2 p₀) (WithLp.toLp 2 p) ^ 2 := by
  rw [quadObj_apply, dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
  simp only [norm_sub_rev]
  rfl

/-- The set-valued metric projection $P_S(p_0)$ onto $S \subseteq X \times X$ with respect to the
Hilbert product norm $\|(x, y)\|_2 = \sqrt{\|x\|^2 + \|y\|^2}$, defined via
`VariationalAnalysis.nearestPts` on `WithLp 2 (X × X)`. -/
noncomputable def projSet (S : Set (X × X)) (p₀ : X × X) : Set (X × X) :=
  WithLp.ofLp '' VariationalAnalysis.nearestPts (WithLp.toLp 2 '' S) (WithLp.toLp 2 p₀)

/-- Definitional unfolding of `projSet`. -/
theorem projSet_def (S : Set (X × X)) (p₀ : X × X) :
    projSet S p₀ =
      WithLp.ofLp '' VariationalAnalysis.nearestPts (WithLp.toLp 2 '' S) (WithLp.toLp 2 p₀) :=
  rfl

/-- Membership in `projSet S p₀` in terms of `VariationalAnalysis.nearestPts`. -/
theorem mem_projSet_iff_mem_nearestPts {S : Set (X × X)} {p₀ p : X × X} :
    p ∈ projSet S p₀ ↔
      WithLp.toLp 2 p ∈ VariationalAnalysis.nearestPts (WithLp.toLp 2 '' S) (WithLp.toLp 2 p₀) := by
  simp only [projSet_def, Set.mem_image]
  exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨WithLp.toLp 2 p, hp, rfl⟩⟩

/-- Quadratic minimization characterization of `projSet S p₀`. -/
@[simp, grind =]
theorem mem_projSet_iff {S : Set (X × X)} {p₀ p : X × X} :
    p ∈ projSet S p₀ ↔ p ∈ S ∧ ∀ q ∈ S, quadObj p₀.1 p₀.2 p.1 p.2 ≤ quadObj p₀.1 p₀.2 q.1 q.2 := by
  rw [mem_projSet_iff_mem_nearestPts, VariationalAnalysis.mem_nearestPts_iff]
  constructor
  · rintro ⟨⟨p', hp', hpp'⟩, hmin⟩
    have hp : p ∈ S := by
      have : p' = p := congrArg WithLp.ofLp hpp'
      rwa [← this]
    refine ⟨hp, fun q hq ↦ ?_⟩
    have hle := hmin (WithLp.toLp 2 q) ⟨q, hq, rfl⟩
    rw [quadObj_eq_dist_sq, quadObj_eq_dist_sq]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])
  · rintro ⟨hp, hmin⟩
    refine ⟨⟨p, hp, rfl⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    have hle := hmin q hq
    rw [quadObj_eq_dist_sq, quadObj_eq_dist_sq] at hle
    nlinarith [dist_nonneg (x := WithLp.toLp 2 p₀) (y := WithLp.toLp 2 p),
      dist_nonneg (x := WithLp.toLp 2 p₀) (y := WithLp.toLp 2 q)]

/-- Transfer of `projSet` along a bijective map preserving `quadObj` up to a positive factor. -/
theorem projSet_image_of_quadObj_scale {Φ : X × X ≃ X × X} {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ p₀ p : X × X, quadObj (Φ p₀).1 (Φ p₀).2 (Φ p).1 (Φ p).2 =
      c * quadObj p₀.1 p₀.2 p.1 p.2)
    (S : Set (X × X)) (p₀ : X × X) :
    projSet (Φ '' S) (Φ p₀) = Φ '' projSet S p₀ := by
  ext y
  obtain ⟨p, rfl⟩ := Φ.surjective y
  simp only [mem_projSet_iff, Set.mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩, fun ⟨hp, hmin⟩ ↦ ⟨hp, ?_⟩⟩
  · have hle := hmin (Φ q) ⟨q, hq, rfl⟩
    rw [hΦ p₀ p, hΦ p₀ q] at hle
    exact (mul_le_mul_iff_right₀ hc).1 hle
  · rintro _ ⟨q, hq, rfl⟩
    rw [hΦ p₀ p, hΦ p₀ q]
    exact mul_le_mul_of_nonneg_left (hmin q hq) hc.le

end HyperbolaAndProjection

/-! ### Planar Rotations and Reflections on `X × X` -/

section Rotations

/-- Rotation by angle $\phi$ on $X \times X$:
$A_\phi(u, v) = (\cos\phi\, u - \sin\phi\, v,\; \sin\phi\, u + \cos\phi\, v)$. -/
noncomputable def rotOp (X : Type*) [AddCommGroup X] [Module ℝ X] (φ : ℝ) :
    (X × X) ≃ₗ[ℝ] (X × X) where
  toFun p := (Real.cos φ • p.1 - Real.sin φ • p.2, Real.sin φ • p.1 + Real.cos φ • p.2)
  invFun q := (Real.cos (-φ) • q.1 - Real.sin (-φ) • q.2,
    Real.sin (-φ) • q.1 + Real.cos (-φ) • q.2)
  left_inv p := by
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    ext
    · simp only [Real.cos_neg, Real.sin_neg, smul_sub, smul_add, smul_smul]
      calc (Real.cos φ * Real.cos φ) • p.1 - (Real.cos φ * Real.sin φ) • p.2 -
            ((-Real.sin φ * Real.sin φ) • p.1 + (-Real.sin φ * Real.cos φ) • p.2)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) • p.1 := by
            rw [sq, sq]
            module
        _ = p.1 := by rw [hcs, one_smul]
    · simp only [Real.cos_neg, Real.sin_neg, smul_sub, smul_add, smul_smul]
      calc (-Real.sin φ * Real.cos φ) • p.1 - (-Real.sin φ * Real.sin φ) • p.2 +
            ((Real.cos φ * Real.sin φ) • p.1 + (Real.cos φ * Real.cos φ) • p.2)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) • p.2 := by
            rw [sq, sq]
            module
        _ = p.2 := by rw [hcs, one_smul]
  right_inv q := by
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    ext
    · simp only [Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add,
        smul_smul]
      calc (Real.cos φ * Real.cos φ) • q.1 + (Real.cos φ * Real.sin φ) • q.2 -
            (-((Real.sin φ * Real.sin φ) • q.1) + (Real.sin φ * Real.cos φ) • q.2)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) • q.1 := by
            rw [sq, sq]
            module
        _ = q.1 := by rw [hcs, one_smul]
    · simp only [Real.cos_neg, Real.sin_neg, neg_smul, smul_neg, sub_neg_eq_add, smul_add,
        smul_smul]
      calc (Real.sin φ * Real.cos φ) • q.1 + (Real.sin φ * Real.sin φ) • q.2 +
            (-((Real.cos φ * Real.sin φ) • q.1) + (Real.cos φ * Real.cos φ) • q.2)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) • q.2 := by
            rw [sq, sq]
            module
        _ = q.2 := by rw [hcs, one_smul]
  map_add' p q := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, smul_add] <;> module
  map_smul' c p := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, smul_add,
      smul_comm c]

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Evaluation formula for `rotOp`. -/
@[simp, grind =]
theorem rotOp_apply (φ : ℝ) (p : X × X) :
    rotOp X φ p = (Real.cos φ • p.1 - Real.sin φ • p.2, Real.sin φ • p.1 + Real.cos φ • p.2) :=
  rfl

/-- Inverse of `rotOp X φ` is `rotOp X (-φ)`. -/
@[simp]
theorem rotOp_symm (φ : ℝ) : (rotOp X φ).symm = rotOp X (-φ) :=
  LinearEquiv.ext fun _ ↦ rfl

/-- Composition of `rotOp X φ` with `rotOp X (-φ)` is the identity. -/
theorem rotOp_comp_neg (φ : ℝ) (p : X × X) : rotOp X φ (rotOp X (-φ) p) = p :=
  (rotOp X φ).apply_symm_apply p

/-- Explicit formula for
$A_{\pi/4}(u, v) = (\frac{1}{\sqrt{2}}(u - v), \frac{1}{\sqrt{2}}(u + v))$. -/
theorem rotOp_pi_div_four_apply (p : X × X) :
    rotOp X (Real.pi / 4) p =
      ((√2)⁻¹ • (p.1 - p.2), (√2)⁻¹ • (p.1 + p.2)) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hinv : Real.sqrt 2 / 2 = (√2)⁻¹ := by
    rw [div_eq_iff two_ne_zero, eq_inv_mul_iff_mul_eq₀ hne]
    linarith
  ext <;> simp [rotOp_apply, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv, smul_sub, smul_add]

/-- Explicit formula for
$A_{-\pi/4}(x, y) = (\frac{1}{\sqrt{2}}(x + y), \frac{1}{\sqrt{2}}(-x + y))$. -/
theorem rotOp_neg_pi_div_four_apply (p : X × X) :
    rotOp X (-(Real.pi / 4)) p =
      ((√2)⁻¹ • (p.1 + p.2), (√2)⁻¹ • (-p.1 + p.2)) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : √2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  have hinv : Real.sqrt 2 / 2 = (√2)⁻¹ := by
    rw [div_eq_iff two_ne_zero, eq_inv_mul_iff_mul_eq₀ hne]
    linarith
  ext
  · simp [rotOp_apply, Real.cos_pi_div_four, Real.sin_pi_div_four, hinv, smul_add, sub_neg_eq_add]
  · simp only [rotOp_apply, Real.cos_neg, Real.cos_pi_div_four, Real.sin_neg,
      Real.sin_pi_div_four, hinv, neg_smul, smul_add]
    module

end Rotations

section Reflections

/-- Coordinate swap reflection $T_1(x, y) = (y, x)$ as a linear equivalence on $X \times X$. -/
def swapLinearEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] : (X × X) ≃ₗ[ℝ] (X × X) :=
  LinearEquiv.prodComm ℝ X X

/-- Sign-flip reflection $T_2(x, y) = (x, -y)$ as a linear equivalence on $X \times X$. -/
def negSndLinearEquiv (X : Type*) [AddCommGroup X] [Module ℝ X] : (X × X) ≃ₗ[ℝ] (X × X) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp

section ApplyLemmas
variable {X : Type*} [AddCommGroup X] [Module ℝ X]

@[simp, grind =]
theorem swapLinearEquiv_apply (p : X × X) : swapLinearEquiv X p = (p.2, p.1) := rfl

@[simp, grind =]
theorem negSndLinearEquiv_apply (p : X × X) : negSndLinearEquiv X p = (p.1, -p.2) := rfl

end ApplyLemmas

end Reflections

/-! ### Scaling, Rotation, and Reflection Reformulations -/

section Reformulations

variable {X : Type*} [SeminormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Rotation $A_\phi$ preserves `quadObj` (it is an orthogonal transformation of $X \times X$). -/
theorem quadObj_rotOp (φ : ℝ) (p₀ p : X × X) :
    quadObj (rotOp X φ p₀).1 (rotOp X φ p₀).2 (rotOp X φ p).1 (rotOp X φ p).2 =
      quadObj p₀.1 p₀.2 p.1 p.2 := by
  have hlin : ∀ q : X × X,
      ‖(rotOp X φ q).1‖ ^ 2 + ‖(rotOp X φ q).2‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
    intro q
    have hcs : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
    rw [rotOp_apply, norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right]
    have hc2 : |Real.cos φ| ^ 2 = Real.cos φ ^ 2 := sq_abs _
    have hs2 : |Real.sin φ| ^ 2 = Real.sin φ ^ 2 := sq_abs _
    calc (|Real.cos φ| * ‖q.1‖) ^ 2 - 2 * (Real.cos φ * (Real.sin φ * ⟪q.1, q.2⟫_ℝ)) +
          (|Real.sin φ| * ‖q.2‖) ^ 2 +
          ((|Real.sin φ| * ‖q.1‖) ^ 2 + 2 * (Real.sin φ * (Real.cos φ * ⟪q.1, q.2⟫_ℝ)) +
            (|Real.cos φ| * ‖q.2‖) ^ 2)
        = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) := by
          linear_combination (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) * hc2 + (‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) * hs2
      _ = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by rw [hcs, one_mul]
  have hsub : rotOp X φ p - rotOp X φ p₀ = rotOp X φ (p - p₀) :=
    ((rotOp X φ).map_sub p p₀).symm
  calc quadObj (rotOp X φ p₀).1 (rotOp X φ p₀).2 (rotOp X φ p).1 (rotOp X φ p).2
      = ‖(rotOp X φ p - rotOp X φ p₀).1‖ ^ 2 + ‖(rotOp X φ p - rotOp X φ p₀).2‖ ^ 2 := rfl
    _ = ‖(rotOp X φ (p - p₀)).1‖ ^ 2 + ‖(rotOp X φ (p - p₀)).2‖ ^ 2 := by rw [hsub]
    _ = ‖(p - p₀).1‖ ^ 2 + ‖(p - p₀).2‖ ^ 2 := hlin (p - p₀)
    _ = quadObj p₀.1 p₀.2 p.1 p.2 := rfl

/-- The $\pi/4$-rotation $A_{\pi/4}$ maps $\tilde{C}_\gamma$ onto $C_\gamma$. -/
theorem rotOp_pi_div_four_image_hyperbolaSet (γ : ℝ) :
    rotOp X (Real.pi / 4) '' hyperbolaSet γ = bilinearSet γ := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_bilinearSet_iff, rotOp_pi_div_four_apply, real_inner_smul_left, real_inner_smul_right,
      inner_sub_left, inner_add_right, inner_add_right, real_inner_comm p.2 p.1,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hp' : ‖p.1‖ ^ 2 - ‖p.2‖ ^ 2 = 2 * γ := hp
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    have hsq : (√2)⁻¹ * ((√2)⁻¹ * 2) = 1 := by
      field_simp [Real.sqrt_ne_zero'.mpr zero_lt_two]
      linarith
    calc (√2)⁻¹ * ((√2)⁻¹ * (‖p.1‖ ^ 2 + ⟪p.2, p.1⟫_ℝ - (⟪p.2, p.1⟫_ℝ + ‖p.2‖ ^ 2)))
        = (√2)⁻¹ * ((√2)⁻¹ * (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2)) := by ring
      _ = (√2)⁻¹ * ((√2)⁻¹ * (2 * γ)) := by rw [hp']
      _ = ((√2)⁻¹ * ((√2)⁻¹ * 2)) * γ := by ring
      _ = γ := by rw [hsq, one_mul]
  · intro hq
    refine ⟨rotOp X (-(Real.pi / 4)) q, ?_, rotOp_comp_neg (Real.pi / 4) q⟩
    rw [mem_hyperbolaSet_iff, rotOp_neg_pi_div_four_apply, norm_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), mul_pow, mul_pow, inv_pow,
      Real.sq_sqrt zero_le_two, norm_add_sq_real, norm_add_sq_real (-q.1) q.2, norm_neg,
      inner_neg_left]
    have hq' : ⟪q.1, q.2⟫_ℝ = γ := hq
    linarith

/-- **Proposition 3.2(i)**: For $\gamma > 0$,
$P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0) =
\sqrt{\gamma}\, P_{\tilde{C}_1}(\tilde{u}_0/\sqrt{\gamma}, \tilde{v}_0/\sqrt{\gamma})$. -/
theorem projSet_hyperbolaSet_eq_smul {γ : ℝ} (hγ : 0 < γ) (p₀ : X × X) :
    projSet (hyperbolaSet γ) p₀ =
      (fun p : X × X ↦ (√γ • p.1, √γ • p.2)) ''
        projSet (hyperbolaSet 1) ((√γ)⁻¹ • p₀.1, (√γ)⁻¹ • p₀.2) := by
  have hs_pos : 0 < √γ := Real.sqrt_pos.mpr hγ
  have hs_ne : √γ ≠ 0 := hs_pos.ne'
  let Φ : X × X ≃ X × X :=
    { toFun := fun p ↦ (√γ • p.1, √γ • p.2)
      invFun := fun q ↦ ((√γ)⁻¹ • q.1, (√γ)⁻¹ • q.2)
      left_inv := fun p ↦ by ext <;> simp [smul_smul, inv_mul_cancel₀ hs_ne]
      right_inv := fun q ↦ by ext <;> simp [smul_smul, mul_inv_cancel₀ hs_ne] }
  have hS : Φ '' hyperbolaSet 1 = hyperbolaSet γ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_hyperbolaSet_iff] at hp ⊢
      simp only [Φ, Equiv.coe_fn_mk, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow,
        Real.sq_sqrt hγ.le]
      calc γ * ‖p.1‖ ^ 2 - γ * ‖p.2‖ ^ 2 = γ * (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) := by ring
        _ = γ * (2 * 1) := by rw [hp]
        _ = 2 * γ := by ring
    · intro hq
      refine ⟨Φ.symm q, ?_, Φ.apply_symm_apply q⟩
      rw [mem_hyperbolaSet_iff] at hq ⊢
      simp only [Φ, Equiv.coe_fn_symm_mk, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hs_pos), mul_pow, inv_pow, Real.sq_sqrt hγ.le]
      field_simp [hγ.ne']
      linarith
  have hobj : ∀ a b : X × X,
      quadObj (Φ a).1 (Φ a).2 (Φ b).1 (Φ b).2 = γ * quadObj a.1 a.2 b.1 b.2 := by
    intro a b
    simp only [Φ, Equiv.coe_fn_mk, quadObj_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs_pos, mul_pow, Real.sq_sqrt hγ.le]
    ring
  have hp₀ : Φ ((√γ)⁻¹ • p₀.1, (√γ)⁻¹ • p₀.2) = p₀ := by
    ext <;> simp [Φ, smul_smul, mul_inv_cancel₀ hs_ne]
  have hmain := projSet_image_of_quadObj_scale hγ hobj (hyperbolaSet 1)
    ((√γ)⁻¹ • p₀.1, (√γ)⁻¹ • p₀.2)
  rw [hS, hp₀] at hmain
  exact hmain

/-- **Proposition 3.2(ii)**:
$P_{C_\gamma}(x_0, y_0) = A_{\pi/4}(P_{\tilde{C}_\gamma}(A_{-\pi/4}(x_0, y_0)))$. -/
theorem projSet_bilinearSet_eq_rotOp (γ : ℝ) (p₀ : X × X) :
    projSet (bilinearSet γ) p₀ =
      rotOp X (Real.pi / 4) '' projSet (hyperbolaSet γ) (rotOp X (-(Real.pi / 4)) p₀) := by
  have hmain := projSet_image_of_quadObj_scale (Φ := (rotOp X (Real.pi / 4)).toEquiv) zero_lt_one
    (fun a b ↦ by
      simpa only [LinearEquiv.coe_toEquiv, one_mul] using quadObj_rotOp (Real.pi / 4) a b)
    (hyperbolaSet γ) (rotOp X (-(Real.pi / 4)) p₀)
  change projSet (rotOp X (Real.pi / 4) '' hyperbolaSet γ)
      (rotOp X (Real.pi / 4) (rotOp X (-(Real.pi / 4)) p₀)) =
    rotOp X (Real.pi / 4) '' projSet (hyperbolaSet γ) (rotOp X (-(Real.pi / 4)) p₀) at hmain
  rw [rotOp_pi_div_four_image_hyperbolaSet, rotOp_comp_neg] at hmain
  exact hmain

/-- Symmetry
$P_{\tilde{C}_\gamma}(\tilde{u}_0, \tilde{v}_0) =
T_1(P_{\tilde{C}_{-\gamma}}(T_1(\tilde{u}_0, \tilde{v}_0)))$
used in Theorem 5.1. -/
theorem projSet_hyperbolaSet_neg_eq (γ : ℝ) (p₀ : X × X) :
    projSet (hyperbolaSet γ) p₀ =
      swapLinearEquiv X '' projSet (hyperbolaSet (-γ)) (swapLinearEquiv X p₀) := by
  have hS : swapLinearEquiv X '' hyperbolaSet (-γ) = hyperbolaSet γ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_hyperbolaSet_iff] at hp ⊢
      simp only [swapLinearEquiv_apply]
      linarith
    · intro hq
      refine ⟨swapLinearEquiv X q, ?_, by ext <;> simp⟩
      rw [mem_hyperbolaSet_iff] at hq ⊢
      simp only [swapLinearEquiv_apply]
      linarith
  have hmain := projSet_image_of_quadObj_scale (Φ := (swapLinearEquiv X).toEquiv) zero_lt_one
    (fun a b ↦ by simp [quadObj_apply, add_comm])
    (hyperbolaSet (-γ)) (swapLinearEquiv X p₀)
  change projSet (swapLinearEquiv X '' hyperbolaSet (-γ))
      (swapLinearEquiv X (swapLinearEquiv X p₀)) =
    swapLinearEquiv X '' projSet (hyperbolaSet (-γ)) (swapLinearEquiv X p₀) at hmain
  rw [hS, swapLinearEquiv_apply, swapLinearEquiv_apply] at hmain
  exact hmain

/-- Symmetry
$P_{C_\gamma}(x_0, y_0) = T_2(P_{C_{-\gamma}}(T_2(x_0, y_0)))$
used in Theorem 5.2. -/
theorem projSet_bilinearSet_neg_eq (γ : ℝ) (p₀ : X × X) :
    projSet (bilinearSet γ) p₀ =
      negSndLinearEquiv X '' projSet (bilinearSet (-γ)) (negSndLinearEquiv X p₀) := by
  have hS : negSndLinearEquiv X '' bilinearSet (-γ) = bilinearSet γ := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      rw [mem_bilinearSet_iff] at hp ⊢
      simp only [negSndLinearEquiv_apply, inner_neg_right]
      linarith
    · intro hq
      refine ⟨negSndLinearEquiv X q, ?_, by ext <;> simp⟩
      rw [mem_bilinearSet_iff] at hq ⊢
      simp only [negSndLinearEquiv_apply, inner_neg_right]
      linarith
  have hmain := projSet_image_of_quadObj_scale (Φ := (negSndLinearEquiv X).toEquiv) zero_lt_one
    (fun a b ↦ by
      simp only [LinearEquiv.coe_toEquiv, negSndLinearEquiv_apply, quadObj_apply]
      have : ‖-b.2 - -a.2‖ = ‖b.2 - a.2‖ := by
        rw [show -b.2 - -a.2 = -(b.2 - a.2) by abel, norm_neg]
      rw [this, one_mul])
    (bilinearSet (-γ)) (negSndLinearEquiv X p₀)
  change projSet (negSndLinearEquiv X '' bilinearSet (-γ))
      (negSndLinearEquiv X (negSndLinearEquiv X p₀)) =
    negSndLinearEquiv X '' projSet (bilinearSet (-γ)) (negSndLinearEquiv X p₀) at hmain
  rw [hS, negSndLinearEquiv_apply, negSndLinearEquiv_apply, neg_neg] at hmain
  exact hmain

end Reformulations

/-! ### The Secular Rational Function and Unique Root in `(-1, 1)` -/

section SecularEquation

/-- The secular rational function
$H(\lambda) = \frac{(\lambda^2 + 1) p - 2 \lambda q}{2 (1 - \lambda^2)^2} - \gamma$. -/
noncomputable def secularFun (p q γ lam : ℝ) : ℝ :=
  ((lam ^ 2 + 1) * p - 2 * lam * q) / (2 * (1 - lam ^ 2) ^ 2) - γ

/-- Definitional unfolding of `secularFun`. -/
theorem secularFun_def (p q γ lam : ℝ) :
    secularFun p q γ lam = ((lam ^ 2 + 1) * p - 2 * lam * q) / (2 * (1 - lam ^ 2) ^ 2) - γ :=
  rfl

/-- Evaluation formula for `secularFun`. -/
@[simp, grind =]
theorem secularFun_apply (p q γ lam : ℝ) :
    secularFun p q γ lam = ((lam ^ 2 + 1) * p - 2 * lam * q) / (2 * (1 - lam ^ 2) ^ 2) - γ :=
  rfl

/-- `secularFun p q γ lam = 0` cleared of denominators for `lam ∈ (-1, 1)`. -/
theorem secularFun_eq_zero_iff_of_mem_Ioo {p q γ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1) 1) :
    secularFun p q γ lam = 0 ↔ (lam ^ 2 + 1) * p - 2 * lam * q = 2 * γ * (1 - lam ^ 2) ^ 2 := by
  have h1 : 1 - lam ^ 2 ≠ 0 := by nlinarith [hlam.1, hlam.2]
  have hden : 2 * (1 - lam ^ 2) ^ 2 ≠ 0 := by positivity
  rw [secularFun_apply, sub_eq_zero, div_eq_iff hden]
  constructor <;> intro h <;> linarith

/-- Derivative of `secularFun p q γ` at `lam ∈ (-1, 1)`:
$H'(\lambda) = \frac{-q(1 + 3\lambda^2) + p(\lambda^3 + 3\lambda)}{(1 - \lambda^2)^3}$. -/
theorem hasDerivAt_secularFun {p q γ lam : ℝ} (hlam : lam ∈ Set.Ioo (-1) 1) :
    HasDerivAt (secularFun p q γ)
      ((-q * (1 + 3 * lam ^ 2) + p * (lam ^ 3 + 3 * lam)) / (1 - lam ^ 2) ^ 3) lam := by
  have h1 : 1 - lam ^ 2 ≠ 0 := by nlinarith [hlam.1, hlam.2]
  have hden : 2 * (1 - lam ^ 2) ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) * p - 2 * t * q)
      ((2 * lam) * p - 2 * q) lam := by
    convert (((hasDerivAt_pow 2 lam).add_const 1).mul_const p).sub
      (((hasDerivAt_id' lam).const_mul 2).mul_const q) using 1
    ring
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t ^ 2) ^ 2)
      (2 * (2 * (1 - lam ^ 2) ^ 1 * (- (2 * lam)))) lam := by
    convert (((hasDerivAt_pow 2 lam).const_sub 1).pow 2).const_mul 2 using 1
    ring
  have hdiv := (hnum.div hd hden).sub_const γ
  refine hdiv.congr_deriv ?_
  have h1_3 : (1 - lam ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1
  field_simp [h1, h1_3]
  ring

/-- Upper bound $H'(\lambda) \le \frac{-q}{(1 + |\lambda|)^3} < 0$ on `(-1, 1)` when `|p| < q`. -/
theorem deriv_secularFun_neg {p q lam : ℝ} (hpq : |p| < q) (hlam : lam ∈ Set.Ioo (-1) 1) :
    (-q * (1 + 3 * lam ^ 2) + p * (lam ^ 3 + 3 * lam)) / (1 - lam ^ 2) ^ 3 < 0 := by
  have habs : |lam| < 1 := abs_lt.mpr hlam
  have hq : 0 < q := (abs_nonneg p).trans_lt hpq
  have hden_pos : 0 < (1 - lam ^ 2) ^ 3 := by
    have : 0 < 1 - lam ^ 2 := by nlinarith [hlam.1, hlam.2]
    positivity
  have hterm : p * (lam ^ 3 + 3 * lam) ≤ q * |lam| * (lam ^ 2 + 3) := by
    have hfac : p * (lam ^ 3 + 3 * lam) = (p * lam) * (lam ^ 2 + 3) := by ring
    rw [hfac]
    have hpl : p * lam ≤ q * |lam| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hpq.le (abs_nonneg lam)
    exact mul_le_mul_of_nonneg_right hpl (by positivity)
  have hnum_neg : -q * (1 + 3 * lam ^ 2) + p * (lam ^ 3 + 3 * lam) < 0 := by
    have hsq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
    have hcube3 : |lam| ^ 3 = lam ^ 2 * |lam| := by rw [pow_succ, hsq]
    have hid : -q * (1 + 3 * lam ^ 2) + q * |lam| * (lam ^ 2 + 3) =
        q * (|lam| - 1) ^ 3 := by
      calc -q * (1 + 3 * lam ^ 2) + q * |lam| * (lam ^ 2 + 3)
          = -q * (1 + 3 * |lam| ^ 2) + q * |lam| ^ 3 + 3 * q * |lam| := by
            rw [hsq, hcube3]; ring
        _ = q * (|lam| - 1) ^ 3 := by ring
    have hcube : (|lam| - 1) ^ 3 < 0 := Odd.pow_neg (by decide) (by linarith)
    nlinarith
  exact div_neg_of_neg_of_pos hnum_neg hden_pos

/-- `secularFun p q γ` is strictly decreasing on `Set.Ioo (-1) 1` whenever `|p| < q`. -/
theorem strictAntiOn_secularFun {p q γ : ℝ} (hpq : |p| < q) :
    StrictAntiOn (secularFun p q γ) (Set.Ioo (-1) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo (-1) 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_secularFun hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]
    intro x hx
    rw [(hasDerivAt_secularFun hx).deriv]
    exact deriv_secularFun_neg hpq hx

/-- **Unique root of $H(\lambda) = 0$ in `(-1, 1)`** (`Proposition 3.5(iii)` / `\label{eq:main}`):
whenever `|p| < q`, `secularFun p q γ` has a unique zero in `Set.Ioo (-1) 1`. -/
theorem existsUnique_secularFun_eq_zero {p q : ℝ} (hpq : |p| < q) (γ : ℝ) :
    ∃! lam : ℝ, lam ∈ Set.Ioo (-1) 1 ∧ secularFun p q γ lam = 0 := by
  have hq : 0 < q := (abs_nonneg p).trans_lt hpq
  have hp_pos : 0 < p + q := by linarith [(abs_lt.mp hpq).1]
  have hp_neg : p - q < 0 := by linarith [(abs_lt.mp hpq).2]
  have hex_left : ∃ a ∈ Set.Ioo (-1 : ℝ) 0, 0 < secularFun p q γ a := by
    let δ : ℝ := min (1 / 2) ((p + q) / (4 * (|p| + q + |γ| + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hp_pos (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_bd : δ ≤ (p + q) / (4 * (|p| + q + |γ| + 1)) := min_le_right _ _
    refine ⟨-1 + δ, ⟨by linarith, by linarith⟩, ?_⟩
    have h1a : 0 < 1 - (-1 + δ) ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * (1 - (-1 + δ) ^ 2) ^ 2 := by positivity
    rw [secularFun_apply, sub_pos, lt_div_iff₀ hden_pos]
    have h1a_le : 1 - (-1 + δ) ^ 2 ≤ 2 * δ := by nlinarith
    have hden_le : 2 * γ * (2 * (1 - (-1 + δ) ^ 2) ^ 2) ≤ 16 * |γ| * δ ^ 2 := by
      have hsq : (1 - (-1 + δ) ^ 2) ^ 2 ≤ (2 * δ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos h1a, abs_of_pos (by positivity)]; exact h1a_le)
      calc 2 * γ * (2 * (1 - (-1 + δ) ^ 2) ^ 2)
          ≤ 4 * |γ| * (1 - (-1 + δ) ^ 2) ^ 2 := by
            have : γ ≤ |γ| := le_abs_self γ
            nlinarith [sq_nonneg (1 - (-1 + δ) ^ 2)]
        _ ≤ 4 * |γ| * (2 * δ) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 16 * |γ| * δ ^ 2 := by ring
    have hnum_ge : 2 * (p + q) - 2 * (|p| + q) * δ ≤
        ((-1 + δ) ^ 2 + 1) * p - 2 * (-1 + δ) * q := by
      have hid : ((-1 + δ) ^ 2 + 1) * p - 2 * (-1 + δ) * q =
          2 * (p + q) + δ * ((δ - 2) * p - 2 * q) := by ring
      have habs_term : |(δ - 2) * p| ≤ 2 * |p| := by
        rw [abs_mul, abs_of_neg (by linarith : δ - 2 < 0)]
        nlinarith [abs_nonneg p]
      have hlow : -(2 * |p|) ≤ (δ - 2) * p := (abs_le.mp habs_term).1
      rw [hid]
      nlinarith
    have hδ_mul : δ * (4 * (|p| + q + |γ| + 1)) ≤ p + q :=
      (le_div_iff₀ (by positivity)).mp hδ_bd
    have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [abs_nonneg p, abs_nonneg γ]
  have hex_right : ∃ b ∈ Set.Ioo (0 : ℝ) 1, secularFun p q γ b < 0 := by
    let δ : ℝ := min (1 / 2) ((q - p) / (4 * (|p| + q + |γ| + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_bd : δ ≤ (q - p) / (4 * (|p| + q + |γ| + 1)) := min_le_right _ _
    refine ⟨1 - δ, ⟨by linarith, by linarith⟩, ?_⟩
    have h1b : 0 < 1 - (1 - δ) ^ 2 := by nlinarith
    have hden_pos : 0 < 2 * (1 - (1 - δ) ^ 2) ^ 2 := by positivity
    rw [secularFun_apply, sub_neg, div_lt_iff₀ hden_pos]
    have h1b_le : 1 - (1 - δ) ^ 2 ≤ 2 * δ := by nlinarith
    have hden_ge : -16 * |γ| * δ ^ 2 ≤ 2 * γ * (2 * (1 - (1 - δ) ^ 2) ^ 2) := by
      have hsq : (1 - (1 - δ) ^ 2) ^ 2 ≤ (2 * δ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos h1b, abs_of_pos (by positivity)]; exact h1b_le)
      have hneg : -|γ| ≤ γ := neg_abs_le γ
      have : -4 * |γ| * (1 - (1 - δ) ^ 2) ^ 2 ≤ 2 * γ * (2 * (1 - (1 - δ) ^ 2) ^ 2) := by
        nlinarith [sq_nonneg (1 - (1 - δ) ^ 2)]
      nlinarith [abs_nonneg γ]
    have hnum_le : ((1 - δ) ^ 2 + 1) * p - 2 * (1 - δ) * q ≤
        2 * (p - q) + 2 * (|p| + q) * δ := by
      have hid : ((1 - δ) ^ 2 + 1) * p - 2 * (1 - δ) * q =
          2 * (p - q) + δ * ((δ - 2) * p + 2 * q) := by ring
      have habs_term : |(δ - 2) * p| ≤ 2 * |p| := by
        rw [abs_mul, abs_of_neg (by linarith : δ - 2 < 0)]
        nlinarith [abs_nonneg p]
      have hhigh : (δ - 2) * p ≤ 2 * |p| := (abs_le.mp habs_term).2
      rw [hid]
      nlinarith
    have hδ_mul : δ * (4 * (|p| + q + |γ| + 1)) ≤ q - p :=
      (le_div_iff₀ (by positivity)).mp hδ_bd
    have hδ_sq_le : δ ^ 2 ≤ δ := by nlinarith
    nlinarith [abs_nonneg p, abs_nonneg γ]
  obtain ⟨a, ha, ha_pos⟩ := hex_left
  obtain ⟨b, hb, hb_neg⟩ := hex_right
  have hab : a ≤ b := by linarith [ha.2, hb.1]
  have hcont : ContinuousOn (secularFun p q γ) (Set.Icc a b) := fun x hx ↦
    (hasDerivAt_secularFun ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩).continuousAt
      |>.continuousWithinAt
  obtain ⟨lam, hlam_ab, hlam_eq⟩ := intermediate_value_Icc' hab hcont ⟨hb_neg.le, ha_pos.le⟩
  have hlam_ioo : lam ∈ Set.Ioo (-1) 1 :=
    ⟨by linarith [ha.1, hlam_ab.1], by linarith [hb.2, hlam_ab.2]⟩
  refine ⟨lam, ⟨hlam_ioo, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_ioo, hlam'_eq⟩
  exact (strictAntiOn_secularFun hpq).injOn hlam'_ioo hlam_ioo (hlam'_eq.trans hlam_eq.symm)

/-- The unique root $\lambda \in (-1, 1)$ of $H(\lambda) = 0$ when `|p| < q`. -/
noncomputable def secularRoot (p q γ : ℝ) : ℝ :=
  Classical.epsilon (fun lam ↦ lam ∈ Set.Ioo (-1) 1 ∧ secularFun p q γ lam = 0)

/-- Specification of `secularRoot`: it lies in `(-1, 1)` and satisfies
`secularFun p q γ lam = 0`. -/
theorem secularRoot_spec {p q : ℝ} (hpq : |p| < q) (γ : ℝ) :
    secularRoot p q γ ∈ Set.Ioo (-1) 1 ∧ secularFun p q γ (secularRoot p q γ) = 0 :=
  Classical.epsilon_spec (existsUnique_secularFun_eq_zero hpq γ).exists

/-- Uniqueness characterization of `secularRoot`. -/
theorem eq_secularRoot_of_mem_Ioo {p q γ lam : ℝ} (hpq : |p| < q)
    (hlam : lam ∈ Set.Ioo (-1) 1) (heq : secularFun p q γ lam = 0) :
    lam = secularRoot p q γ :=
  (existsUnique_secularFun_eq_zero hpq γ).unique ⟨hlam, heq⟩ (secularRoot_spec hpq γ)

end SecularEquation

end Papers.arxiv_2112_02181
