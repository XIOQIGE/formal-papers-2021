module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Derevianko, Petr Vašík, "Solver-free
   optimal control for Linear Dynamical Switched System by means of Geometric Algebra",
   arXiv:2103.13803, https://arxiv.org/abs/2103.13803. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2103_13803.Defs
public import Papers.arxiv_2103_13803.Scalor
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Contact Points of Co-centric Ellipses (Propositions 2 & 3)

This module formalizes Section 3.2 (lines 781–812, Figure `\ref{contact_pts}`) of Anna Derevianko
and Petr Vašík, *"Solver-free optimal control for Linear Dynamical Switched System by means of
Geometric Algebra"* (`arXiv:2103.13803v1`), verified under standard Lean axioms:

* Quadratic-form ellipses `quadEllipse` (`ellipseQuadForm`, `ellipseBilinForm`, polarization,
  GAC IPNS representation `quadEllipseIPNS`, and exact equivalence with `ellipseIPNS`).
* Parallelogram symmetry (`coCentric_intersections_parallelogram`) and both CRA midline averages
  (`craMidline_craToConicSpace_avg`, `craMidline_ιCRA_avg`, and
  `craMidlines_pass_through_center_and_axes`) for the two pairs of opposite sides `(p₁, p₂)` and
  `(p₃, p₄)`.
* Analytic characterization of first-order contact (`IsFirstOrderContactPoint`) via Mathlib's
  Fréchet derivative (`hasFDerivAt_ellipseQuadForm_sub`,
  `isFirstOrderContactPoint_iff_tangent_collinear`, and identical tangent kernels).
* **Proposition 2** (`contactPoints_eq_parallelogram_axes` and `contactPoints_eq_craMidlines`),
  deriving non-degeneracy from distinctness of the two intersecting ellipses.
* **Proposition 3** (``, `scaleFactor_circumscribed_contact`),
  circumscribed/inscribed containment (`coCentric_circumscribed_and_inscribed`), and the Remark 2
  GAC scalor corollary for origin-centered ellipses (`scaleFactor_gacScalor_origin_ellipse`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

/-! ## 1. Quadratic-Form Ellipses and GAC Representation -/

/-- Binary quadratic form $Q(u) = a u_1^2 + 2 b u_1 u_2 + c u_2^2$ on $\mathbb{R}^2$. -/
def ellipseQuadForm (a b c : ℝ) (u : ℝ × ℝ) : ℝ :=
  a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2

theorem ellipseQuadForm_def (a b c : ℝ) (u : ℝ × ℝ) :
    ellipseQuadForm a b c u = a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2 := by rfl

theorem ellipseQuadForm_apply (a b c : ℝ) (u : ℝ × ℝ) :
    ellipseQuadForm a b c u = a * u.1 ^ 2 + 2 * b * u.1 * u.2 + c * u.2 ^ 2 := by rfl

/-- Symmetric bilinear form $B(u, v) = a u_1 v_1 + b (u_1 v_2 + u_2 v_1) + c u_2 v_2$ polarized
from `ellipseQuadForm a b c`. -/
def ellipseBilinForm (a b c : ℝ) (u v : ℝ × ℝ) : ℝ :=
  a * u.1 * v.1 + b * (u.1 * v.2 + u.2 * v.1) + c * u.2 * v.2

theorem ellipseBilinForm_def (a b c : ℝ) (u v : ℝ × ℝ) :
    ellipseBilinForm a b c u v =
      a * u.1 * v.1 + b * (u.1 * v.2 + u.2 * v.1) + c * u.2 * v.2 := by rfl

theorem ellipseBilinForm_apply (a b c : ℝ) (u v : ℝ × ℝ) :
    ellipseBilinForm a b c u v =
      a * u.1 * v.1 + b * (u.1 * v.2 + u.2 * v.1) + c * u.2 * v.2 := by rfl

/-- Polarization identity $B(u + v, u - v) = Q(u) - Q(v)$ for sum and difference vectors. -/
theorem ellipseBilinForm_add_sub (a b c : ℝ) (u v : ℝ × ℝ) :
    ellipseBilinForm a b c (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) =
      ellipseQuadForm a b c u - ellipseQuadForm a b c v := by
  simp only [ellipseBilinForm_apply, ellipseQuadForm_apply]; ring

/-- Parallelogram identity $Q(u + v) + Q(u - v) = 2 Q(u) + 2 Q(v)$. -/
theorem ellipseQuadForm_parallelogram (a b c : ℝ) (u v : ℝ × ℝ) :
    ellipseQuadForm a b c (u.1 + v.1, u.2 + v.2) +
      ellipseQuadForm a b c (u.1 - v.1, u.2 - v.2) =
      2 * ellipseQuadForm a b c u + 2 * ellipseQuadForm a b c v := by
  simp only [ellipseQuadForm_apply]; ring

/-- Co-centric ellipse centered at $S \in \mathbb{R}^2$ with quadratic form matrix
$\begin{pmatrix} a & b \\ b & c \end{pmatrix}$ and level radius $r$:
$\{p \in \mathbb{R}^2 : a (p_1 - S_1)^2 + 2 b (p_1 - S_1)(p_2 - S_2) + c (p_2 - S_2)^2 = r^2\}$. -/
def quadEllipse (S : ℝ × ℝ) (a b c r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | a * (p.1 - S.1) ^ 2 + 2 * b * (p.1 - S.1) * (p.2 - S.2) +
    c * (p.2 - S.2) ^ 2 = r ^ 2}

theorem quadEllipse_def (S : ℝ × ℝ) (a b c r : ℝ) :
    quadEllipse S a b c r =
      {p : ℝ × ℝ | a * (p.1 - S.1) ^ 2 + 2 * b * (p.1 - S.1) * (p.2 - S.2) +
        c * (p.2 - S.2) ^ 2 = r ^ 2} := by rfl

@[simp]
theorem mem_quadEllipse_iff (S : ℝ × ℝ) (a b c r : ℝ) (p : ℝ × ℝ) :
    p ∈ quadEllipse S a b c r ↔
      a * (p.1 - S.1) ^ 2 + 2 * b * (p.1 - S.1) * (p.2 - S.2) +
        c * (p.2 - S.2) ^ 2 = r ^ 2 := Iff.rfl

theorem mem_quadEllipse_iff_ellipseQuadForm (S : ℝ × ℝ) (a b c r : ℝ) (p : ℝ × ℝ) :
    p ∈ quadEllipse S a b c r ↔
      ellipseQuadForm a b c (p.1 - S.1, p.2 - S.2) = r ^ 2 := by
  simp only [mem_quadEllipse_iff, ellipseQuadForm_apply]

/-- GAC IPNS vector representing the shifted quadratic-form ellipse `quadEllipse S a b c r`
in $\mathbb{R}^{5,3}$ (`\eqref{conic}`, `sws_plain.tex`, lines 300–307). -/
def quadEllipseIPNS (S : ℝ × ℝ) (a b c r : ℝ) : ConicSpace :=
  conicIPNS
    (-(a + c)) (c - a) (-2 * b)
    (-2 * (a * S.1 + b * S.2)) (-2 * (b * S.1 + c * S.2))
    (r ^ 2 - (a * S.1 ^ 2 + 2 * b * S.1 * S.2 + c * S.2 ^ 2))

theorem quadEllipseIPNS_def (S : ℝ × ℝ) (a b c r : ℝ) :
    quadEllipseIPNS S a b c r =
      conicIPNS
        (-(a + c)) (c - a) (-2 * b)
        (-2 * (a * S.1 + b * S.2)) (-2 * (b * S.1 + c * S.2))
        (r ^ 2 - (a * S.1 ^ 2 + 2 * b * S.1 * S.2 + c * S.2 ^ 2)) := by rfl

/-- The IPNS null set of `quadEllipseIPNS S a b c r` in GAC coincides with
`quadEllipse S a b c r`. -/
theorem ipnsSet_quadEllipseIPNS (S : ℝ × ℝ) (a b c r : ℝ) :
    ipnsSet (quadEllipseIPNS S a b c r) = quadEllipse S a b c r := by
  ext p
  rw [mem_ipnsSet_iff, quadEllipseIPNS_def, gacInner_conicEmbed_eq_poly, mem_quadEllipse_iff]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five]
  constructor <;> intro h <;> linarith

/-- Central symmetry of `quadEllipse S a b c r` with respect to the center $S$:
$S - u \in E \iff S + u \in E$. -/
theorem symm_mem_quadEllipse_iff (S : ℝ × ℝ) (a b c r : ℝ) (u : ℝ × ℝ) :
    (S.1 - u.1, S.2 - u.2) ∈ quadEllipse S a b c r ↔
      (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a b c r := by
  simp only [mem_quadEllipse_iff]
  constructor <;> intro h <;> linarith

private theorem ellipseQuadForm_rotated_eq (a b θ : ℝ) (w : ℝ × ℝ) :
    ellipseQuadForm
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
        (Real.cos θ * Real.sin θ * (1 / a ^ 2 - 1 / b ^ 2))
        (Real.sin θ ^ 2 / a ^ 2 + Real.cos θ ^ 2 / b ^ 2) w =
      (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 / a ^ 2 +
        (-w.1 * Real.sin θ + w.2 * Real.cos θ) ^ 2 / b ^ 2 := by
  rw [ellipseQuadForm_apply]; ring

/-- The GAC IPNS locus `ipnsSet (ellipseIPNS a b u v θ)` ($a, b \neq 0$) coincides with
`quadEllipse (u, v) a' b' c' 1` for explicit quadratic-form coefficients `(a', b', c')`. -/
theorem ipnsSet_ellipseIPNS_eq_quadEllipse {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u v θ : ℝ) :
    ipnsSet (ellipseIPNS a b u v θ) =
      quadEllipse (u, v)
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
        (Real.cos θ * Real.sin θ * (1 / a ^ 2 - 1 / b ^ 2))
        (Real.sin θ ^ 2 / a ^ 2 + Real.cos θ ^ 2 / b ^ 2) 1 := by
  ext p
  rw [mem_ipnsSet_ellipseIPNS_iff ha hb, mem_quadEllipse_iff_ellipseQuadForm,
    ellipseQuadForm_rotated_eq, one_pow]

/-- Scaling the semi-axes of `ellipseIPNS a b u v θ` by `SP ≠ 0` preserves the quadratic-form
coefficients `(a', b', c')` and scales the radius parameter of `quadEllipse` to `SP`. -/
theorem ipnsSet_ellipseIPNS_scaled_eq_quadEllipse {a b SP : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hSP : SP ≠ 0) (u v θ : ℝ) :
    ipnsSet (ellipseIPNS (SP * a) (SP * b) u v θ) =
      quadEllipse (u, v)
        (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
        (Real.cos θ * Real.sin θ * (1 / a ^ 2 - 1 / b ^ 2))
        (Real.sin θ ^ 2 / a ^ 2 + Real.cos θ ^ 2 / b ^ 2) SP := by
  have hSP2 : SP ^ 2 ≠ 0 := pow_ne_zero 2 hSP
  ext p
  rw [mem_ipnsSet_ellipseIPNS_iff (mul_ne_zero hSP ha) (mul_ne_zero hSP hb),
    mem_quadEllipse_iff_ellipseQuadForm, ellipseQuadForm_rotated_eq]
  have hdiv :
      ((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 / (SP * a) ^ 2 +
          (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 / (SP * b) ^ 2 =
        (((p.1 - u) * Real.cos θ + (p.2 - v) * Real.sin θ) ^ 2 / a ^ 2 +
          (-(p.1 - u) * Real.sin θ + (p.2 - v) * Real.cos θ) ^ 2 / b ^ 2) / SP ^ 2 := by
    field_simp [hSP]
  rw [hdiv, div_eq_one_iff_eq hSP2]

/-- The rotated ellipse quadratic form is strictly positive on every nonzero vector
$w \neq (0, 0)$ whenever $a, b \neq 0$. -/
theorem ellipseQuadForm_ellipseIPNS_pos {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ)
    {w : ℝ × ℝ} (hw : w ≠ (0, 0)) :
    0 < ellipseQuadForm
      (Real.cos θ ^ 2 / a ^ 2 + Real.sin θ ^ 2 / b ^ 2)
      (Real.cos θ * Real.sin θ * (1 / a ^ 2 - 1 / b ^ 2))
      (Real.sin θ ^ 2 / a ^ 2 + Real.cos θ ^ 2 / b ^ 2) w := by
  rw [ellipseQuadForm_rotated_eq]
  set rx := w.1 * Real.cos θ + w.2 * Real.sin θ
  set ry := -w.1 * Real.sin θ + w.2 * Real.cos θ
  have hw2 : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    by_contra hle; push Not at hle
    exact hw (Prod.ext (by nlinarith [sq_nonneg w.1, sq_nonneg w.2])
      (by nlinarith [sq_nonneg w.1, sq_nonneg w.2]))
  have hrot : rx ^ 2 + ry ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
    dsimp [rx, ry]
    calc (w.1 * Real.cos θ + w.2 * Real.sin θ) ^ 2 + (-w.1 * Real.sin θ + w.2 * Real.cos θ) ^ 2
        = (w.1 ^ 2 + w.2 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = w.1 ^ 2 + w.2 ^ 2 := by rw [Real.sin_sq_add_cos_sq θ, mul_one]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero ha
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  rcases lt_or_ge 0 (rx ^ 2) with hrx | hrx
  · exact add_pos_of_pos_of_nonneg (div_pos hrx ha2) (div_nonneg (sq_nonneg ry) (le_of_lt hb2))
  · exact add_pos_of_nonneg_of_pos (div_nonneg (sq_nonneg rx) (le_of_lt ha2))
      (div_pos (by linarith [sq_nonneg rx]) hb2)

/-! ## 2. Parallelogram Symmetry and Both CRA Midlines -/

/-- **Parallelogram Property of Co-centric Ellipse Intersections** (Proof of Proposition 2,
`sws_plain.tex`, line 798): If $P_1 = S + u$ and $P_3 = S + v$ lie in the intersection of two
co-centric ellipses centered at $S$, then $P_2 = S - u$ and $P_4 = S - v$ also lie in their
intersection, the diagonals $P_1 P_2$ and $P_3 P_4$ bisect each other at $S$, and opposite sides
of $P_1 P_3 P_2 P_4$ are parallel and equal. -/
theorem coCentric_intersections_parallelogram {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂) :
    let P₁ : ℝ × ℝ := (S.1 + u.1, S.2 + u.2)
    let P₂ : ℝ × ℝ := (S.1 - u.1, S.2 - u.2)
    let P₃ : ℝ × ℝ := (S.1 + v.1, S.2 + v.2)
    let P₄ : ℝ × ℝ := (S.1 - v.1, S.2 - v.2)
    P₂ ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂ ∧
    P₄ ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂ ∧
    ((P₁.1 + P₂.1) / 2, (P₁.2 + P₂.2) / 2) = S ∧
    ((P₃.1 + P₄.1) / 2, (P₃.2 + P₄.2) / 2) = S ∧
    (P₁.1 - P₃.1, P₁.2 - P₃.2) = (P₄.1 - P₂.1, P₄.2 - P₂.2) ∧
    (P₁.1 - P₄.1, P₁.2 - P₄.2) = (P₃.1 - P₂.1, P₃.2 - P₂.2) := by
  dsimp only
  refine ⟨⟨(symm_mem_quadEllipse_iff S a₁ b₁ c₁ r₁ u).mpr hu.1,
           (symm_mem_quadEllipse_iff S a₂ b₂ c₂ r₂ u).mpr hu.2⟩,
          ⟨(symm_mem_quadEllipse_iff S a₁ b₁ c₁ r₁ v).mpr hv.1,
           (symm_mem_quadEllipse_iff S a₂ b₂ c₂ r₂ v).mpr hv.2⟩,
          ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> dsimp <;> ring)

/-- The embedded CRA line vector `craToConicSpace ![0, n₁, n₂, d]` has the same IPNS zero set as
`craLineIPNS n₁ n₂ d`. -/
theorem ipnsSet_craToConicSpace_line (n₁ n₂ d : ℝ) :
    ipnsSet (craToConicSpace ![0, n₁, n₂, d]) = ipnsSet (craLineIPNS n₁ n₂ d) := by
  ext p
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly, mem_ipnsSet_craLineIPNS_iff,
    craToConicSpace_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_smul, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    e1_apply, e2_apply, nPlus_apply]
  norm_num

/-- **CRA Midline Identity** (Proof of Proposition 2, `sws_plain.tex`, lines 798–799) in the
embedded CRA line subspace `craToConicSpace`: averaging two parallel CRA line vectors preserves the
normal $(n_1, n_2)$, averages their offsets $d_1, d_2$, and matches `craLineIPNS`. -/
theorem craMidline_craToConicSpace_avg (n₁ n₂ d₁ d₂ : ℝ) :
    (1 / 2 : ℝ) • (craToConicSpace ![0, n₁, n₂, d₁] + craToConicSpace ![0, n₁, n₂, d₂]) =
      craToConicSpace ![0, n₁, n₂, (d₁ + d₂) / 2] ∧
    ipnsSet ((1 / 2 : ℝ) • (craToConicSpace ![0, n₁, n₂, d₁] +
        craToConicSpace ![0, n₁, n₂, d₂])) =
      ipnsSet (craLineIPNS n₁ n₂ ((d₁ + d₂) / 2)) := by
  have hvec :
      (1 / 2 : ℝ) • (craToConicSpace ![0, n₁, n₂, d₁] + craToConicSpace ![0, n₁, n₂, d₂]) =
        craToConicSpace ![0, n₁, n₂, (d₁ + d₂) / 2] := by
    ext i
    fin_cases i <;>
      simp only [craToConicSpace_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_smul, zero_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, e1_apply, e2_apply,
        nPlus_apply] <;>
      norm_num <;> ring
  exact ⟨hvec, by rw [hvec, ipnsSet_craToConicSpace_line]⟩

/-- **CRA Midline Identity** inside the Clifford algebra `CRA` ($\mathbb{G}_{3,1}$): averaging two
parallel CRA 1-vectors yields the midline 1-vector. -/
theorem craMidline_ιCRA_avg (n₁ n₂ d₁ d₂ : ℝ) :
    (1 / 2 : ℝ) • (ιCRA ![0, n₁, n₂, d₁] + ιCRA ![0, n₁, n₂, d₂]) =
      ιCRA ![0, n₁, n₂, (d₁ + d₂) / 2] := by
  rw [← map_add, ← map_smul]
  congr 1; ext i; fin_cases i <;> simp <;> ring

/-- **CRA Midline Identity** (Proof of Proposition 2, `sws_plain.tex`, lines 798–799) via
`conicIPNS 0 0 0 n₁ n₂ d`: averaging two parallel line IPNS vectors yields the midline vector
and matches `craLineIPNS`. -/
theorem craMidline_conicIPNS_avg (n₁ n₂ d₁ d₂ : ℝ) :
    (1 / 2 : ℝ) • (conicIPNS 0 0 0 n₁ n₂ d₁ + conicIPNS 0 0 0 n₁ n₂ d₂) =
      conicIPNS 0 0 0 n₁ n₂ ((d₁ + d₂) / 2) ∧
    ipnsSet (conicIPNS 0 0 0 n₁ n₂ ((d₁ + d₂) / 2)) =
      ipnsSet (craLineIPNS n₁ n₂ ((d₁ + d₂) / 2)) := by
  refine ⟨by ext i; fin_cases i <;> simp <;> ring, ?_⟩
  ext p
  rw [mem_ipnsSet_iff, gacInner_conicEmbed_eq_poly, mem_ipnsSet_craLineIPNS_iff]
  simp only [conicIPNS_zero, conicIPNS_one, conicIPNS_two, conicIPNS_three, conicIPNS_four,
    conicIPNS_five]
  constructor <;> intro h <;> linarith

private theorem uv_plus_ne_zero_of_det {u v : ℝ × ℝ} (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    u.1 + v.1 ≠ 0 ∨ u.2 + v.2 ≠ 0 := by
  by_contra h; push Not at h; apply huv
  rw [show v.1 = -u.1 by linarith [h.1], show v.2 = -u.2 by linarith [h.2]]; ring

private theorem uv_minus_ne_zero_of_det {u v : ℝ × ℝ} (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    u.1 - v.1 ≠ 0 ∨ u.2 - v.2 ≠ 0 := by
  by_contra h; push Not at h; apply huv
  rw [show v.1 = u.1 by linarith [h.1], show v.2 = u.2 by linarith [h.2]]; ring

private theorem ipnsSet_craLineIPNS_center_axis (S w : ℝ × ℝ) (hw : w.1 ≠ 0 ∨ w.2 ≠ 0) :
    ipnsSet (craLineIPNS (-w.2) w.1 (-w.2 * S.1 + w.1 * S.2)) =
      {p : ℝ × ℝ | ∃ t : ℝ, p = (S.1 + t * w.1, S.2 + t * w.2)} := by
  ext p; rw [mem_ipnsSet_craLineIPNS_iff, Set.mem_ofPred_eq]; constructor
  · intro h
    have hcross : w.1 * (p.2 - S.2) = w.2 * (p.1 - S.1) := by linarith
    rcases hw with hw1 | hw2
    · refine ⟨(p.1 - S.1) / w.1, Prod.ext (by field_simp [hw1]; ring) ?_⟩
      have h2 : (p.1 - S.1) / w.1 * w.2 = p.2 - S.2 := by
        rw [div_mul_eq_mul_div, div_eq_iff hw1]; linarith
      linarith
    · refine ⟨(p.2 - S.2) / w.2, Prod.ext ?_ (by field_simp [hw2]; ring)⟩
      have h1 : (p.2 - S.2) / w.2 * w.1 = p.1 - S.1 := by
        rw [div_mul_eq_mul_div, div_eq_iff hw2]; linarith
      linarith
  · rintro ⟨t, rfl⟩; dsimp only; ring

private theorem craMidline_axis_pair (S w u : ℝ × ℝ) (hw : w.1 ≠ 0 ∨ w.2 ≠ 0)
    (huw : u.1 * w.2 - u.2 * w.1 ≠ 0) :
    let d₁ := -w.2 * (S.1 + u.1) + w.1 * (S.2 + u.2)
    let d₂ := -w.2 * (S.1 - u.1) + w.1 * (S.2 - u.2)
    let q₁ := craToConicSpace ![0, -w.2, w.1, d₁]
    let q₂ := craToConicSpace ![0, -w.2, w.1, d₂]
    let m := (1 / 2 : ℝ) • (q₁ + q₂)
    q₁ ≠ q₂ ∧ S ∈ ipnsSet m ∧
      ipnsSet m = {p : ℝ × ℝ | ∃ t : ℝ, p = (S.1 + t * w.1, S.2 + t * w.2)} := by
  dsimp only
  have hm :
      ipnsSet ((1 / 2 : ℝ) • (craToConicSpace ![0, -w.2, w.1, -w.2 * (S.1 + u.1) +
          w.1 * (S.2 + u.2)] +
        craToConicSpace ![0, -w.2, w.1, -w.2 * (S.1 - u.1) + w.1 * (S.2 - u.2)])) =
      {p : ℝ × ℝ | ∃ t : ℝ, p = (S.1 + t * w.1, S.2 + t * w.2)} := by
    rw [(craMidline_craToConicSpace_avg _ _ _ _).2]
    have hmid : (-w.2 * (S.1 + u.1) + w.1 * (S.2 + u.2) +
        (-w.2 * (S.1 - u.1) + w.1 * (S.2 - u.2))) / 2 = -w.2 * S.1 + w.1 * S.2 := by ring
    rw [hmid]; exact ipnsSet_craLineIPNS_center_axis S w hw
  refine ⟨fun heq => ?_, ?_, hm⟩
  · have h5 := congrFun heq 5
    simp only [craToConicSpace_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_smul, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1_apply, e2_apply,
      nPlus_apply] at h5
    norm_num at h5; apply huw; linarith
  · rw [hm, Set.mem_ofPred_eq]; exact ⟨0, by ext <;> dsimp <;> ring⟩

/-- **Both CRA Midlines of the Intersection Parallelogram** (Proof of Proposition 2,
`sws_plain.tex`, lines 793–799, Fig. `\ref{contact_pts}`):
* Parallel sides `p₁` (through $P_1 = S + u$ and $P_4 = S - v$) and `p₂` (through $P_2 = S - u$ and
  $P_3 = S + v$) have distinct CRA vectors whose midline $\frac{1}{2}(p_1 + p_2)$ passes through
  $S$ and has IPNS locus $\{S + t(u + v) : t \in \mathbb{R}\}$.
* Parallel sides `p₃` (through $P_1 = S + u$ and $P_3 = S + v$) and `p₄` (through $P_2 = S - u$ and
  $P_4 = S - v$) have distinct CRA vectors whose midline $\frac{1}{2}(p_3 + p_4)$ passes through
  $S$ and has IPNS locus $\{S + t(u - v) : t \in \mathbb{R}\}$. -/
theorem craMidlines_pass_through_center_and_axes {S u v : ℝ × ℝ}
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    let n₁p := -(u.2 + v.2)
    let n₂p := u.1 + v.1
    let d₁p := n₁p * (S.1 + u.1) + n₂p * (S.2 + u.2)
    let d₂p := n₁p * (S.1 - u.1) + n₂p * (S.2 - u.2)
    let p₁ := craToConicSpace ![0, n₁p, n₂p, d₁p]
    let p₂ := craToConicSpace ![0, n₁p, n₂p, d₂p]
    let m₁ := (1 / 2 : ℝ) • (p₁ + p₂)
    let n₁m := -(u.2 - v.2)
    let n₂m := u.1 - v.1
    let d₁m := n₁m * (S.1 + u.1) + n₂m * (S.2 + u.2)
    let d₂m := n₁m * (S.1 - u.1) + n₂m * (S.2 - u.2)
    let p₃ := craToConicSpace ![0, n₁m, n₂m, d₁m]
    let p₄ := craToConicSpace ![0, n₁m, n₂m, d₂m]
    let m₂ := (1 / 2 : ℝ) • (p₃ + p₄)
    (S.1 + u.1, S.2 + u.2) ∈ ipnsSet p₁ ∧ (S.1 - v.1, S.2 - v.2) ∈ ipnsSet p₁ ∧
    (S.1 - u.1, S.2 - u.2) ∈ ipnsSet p₂ ∧ (S.1 + v.1, S.2 + v.2) ∈ ipnsSet p₂ ∧
    p₁ ≠ p₂ ∧ S ∈ ipnsSet m₁ ∧
    ipnsSet m₁ = {p : ℝ × ℝ | ∃ t : ℝ, p = (S.1 + t * (u.1 + v.1), S.2 + t * (u.2 + v.2))} ∧
    (S.1 + u.1, S.2 + u.2) ∈ ipnsSet p₃ ∧ (S.1 + v.1, S.2 + v.2) ∈ ipnsSet p₃ ∧
    (S.1 - u.1, S.2 - u.2) ∈ ipnsSet p₄ ∧ (S.1 - v.1, S.2 - v.2) ∈ ipnsSet p₄ ∧
    p₃ ≠ p₄ ∧ S ∈ ipnsSet m₂ ∧
    ipnsSet m₂ =
      {p : ℝ × ℝ | ∃ t : ℝ, p = (S.1 + t * (u.1 - v.1), S.2 + t * (u.2 - v.2))} := by
  dsimp only
  have huw1 : u.1 * (u.2 + v.2) - u.2 * (u.1 + v.1) ≠ 0 := by
    intro h; apply huv; linarith
  have huw2 : u.1 * (u.2 - v.2) - u.2 * (u.1 - v.1) ≠ 0 := by
    intro h; apply huv; linarith
  obtain ⟨hne1, hS1, hm1⟩ := craMidline_axis_pair S (u.1 + v.1, u.2 + v.2) u
    (uv_plus_ne_zero_of_det huv) huw1
  obtain ⟨hne2, hS2, hm2⟩ := craMidline_axis_pair S (u.1 - v.1, u.2 - v.2) u
    (uv_minus_ne_zero_of_det huv) huw2
  refine ⟨?_, ?_, ?_, ?_, hne1, hS1, hm1, ?_, ?_, ?_, ?_, hne2, hS2, hm2⟩ <;>
    · rw [ipnsSet_craToConicSpace_line, mem_ipnsSet_craLineIPNS_iff]; ring

/-! ## 3. First-Order Contact and Analytic Gradient Collinearity -/

/-- First-order contact point condition (`sws_plain.tex`, lines 474, 783): two co-centric ellipse
families centered at $S$ with quadratic form matrices $\begin{pmatrix} a_1 & b_1 \\ b_1 & c_1
\end{pmatrix}$ and $\begin{pmatrix} a_2 & b_2 \\ b_2 & c_2 \end{pmatrix}$ have parallel tangent
lines (collinear gradients / identical first-order derivative) at $p \in \mathbb{R}^2$. -/
def IsFirstOrderContactPoint (S : ℝ × ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ) : Prop :=
  (a₁ * (p.1 - S.1) + b₁ * (p.2 - S.2)) * (b₂ * (p.1 - S.1) + c₂ * (p.2 - S.2)) =
    (b₁ * (p.1 - S.1) + c₁ * (p.2 - S.2)) * (a₂ * (p.1 - S.1) + b₂ * (p.2 - S.2))

theorem isFirstOrderContactPoint_def (S : ℝ × ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p =
      ((a₁ * (p.1 - S.1) + b₁ * (p.2 - S.2)) * (b₂ * (p.1 - S.1) + c₂ * (p.2 - S.2)) =
        (b₁ * (p.1 - S.1) + c₁ * (p.2 - S.2)) * (a₂ * (p.1 - S.1) + b₂ * (p.2 - S.2))) := by
  rfl

@[simp]
theorem isFirstOrderContactPoint_iff (S : ℝ × ℝ) (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      (a₁ * (p.1 - S.1) + b₁ * (p.2 - S.2)) * (b₂ * (p.1 - S.1) + c₂ * (p.2 - S.2)) =
        (b₁ * (p.1 - S.1) + c₁ * (p.2 - S.2)) * (a₂ * (p.1 - S.1) + b₂ * (p.2 - S.2)) :=
  Iff.rfl

/-- Fréchet derivative of $q \mapsto \mathrm{ellipseQuadForm}\, a\, b\, c\, (q - S)$ on
$\mathbb{R}^2$, establishing that the gradient at $p$ is
$(2(a(p_1 - S_1) + b(p_2 - S_2)), 2(b(p_1 - S_1) + c(p_2 - S_2)))$. -/
theorem hasFDerivAt_ellipseQuadForm_sub (S : ℝ × ℝ) (a b c : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt
      (fun q : ℝ × ℝ => ellipseQuadForm a b c (q.1 - S.1, q.2 - S.2))
      ((2 * (a * (p.1 - S.1) + b * (p.2 - S.2))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (b * (p.1 - S.1) + c * (p.2 - S.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      p := by
  have hx : HasFDerivAt (fun q : ℝ × ℝ => q.1 - S.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    hasFDerivAt_fst.sub_const S.1
  have hy : HasFDerivAt (fun q : ℝ × ℝ => q.2 - S.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    hasFDerivAt_snd.sub_const S.2
  have hsum := (((hx.pow 2).const_mul a).add ((hx.mul hy).const_mul (2 * b))).add
    ((hy.pow 2).const_mul c)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, Pi.mul_apply, ellipseQuadForm_apply]; ring
  · apply ContinuousLinearMap.ext; intro v
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, nsmul_eq_mul]
    ring

/-- Closed form for `fderiv ℝ (fun q => ellipseQuadForm a b c (q - S)) p`. -/
theorem fderiv_ellipseQuadForm_sub (S : ℝ × ℝ) (a b c : ℝ) (p : ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a b c (q.1 - S.1, q.2 - S.2)) p =
      (2 * (a * (p.1 - S.1) + b * (p.2 - S.2))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (b * (p.1 - S.1) + c * (p.2 - S.2))) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
  (hasFDerivAt_ellipseQuadForm_sub S a b c p).fderiv

/-- **Gradient Collinearity Characterization of First-Order Contact** (`sws_plain.tex`, lines 474,
783): `IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p` holds if and only if the Fréchet
derivatives `fderiv ℝ f₁ p` and `fderiv ℝ f₂ p` of the two shifted quadratic forms are linearly
dependent over $\mathbb{R}$. -/
theorem isFirstOrderContactPoint_iff_tangent_collinear (S : ℝ × ℝ)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      ∃ k₁ k₂ : ℝ, (k₁ ≠ 0 ∨ k₂ ≠ 0) ∧
        k₁ • fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₁ b₁ c₁ (q.1 - S.1, q.2 - S.2)) p +
          k₂ • fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₂ b₂ c₂ (q.1 - S.1, q.2 - S.2)) p =
            0 := by
  rw [fderiv_ellipseQuadForm_sub, fderiv_ellipseQuadForm_sub, isFirstOrderContactPoint_iff]
  set g₁₁ : ℝ := 2 * (a₁ * (p.1 - S.1) + b₁ * (p.2 - S.2))
  set g₁₂ : ℝ := 2 * (b₁ * (p.1 - S.1) + c₁ * (p.2 - S.2))
  set g₂₁ : ℝ := 2 * (a₂ * (p.1 - S.1) + b₂ * (p.2 - S.2))
  set g₂₂ : ℝ := 2 * (b₂ * (p.1 - S.1) + c₂ * (p.2 - S.2))
  have hclm_eq : ∀ k₁ k₂ : ℝ,
      k₁ • (g₁₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₁₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        k₂ • (g₂₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + g₂₂ • ContinuousLinearMap.snd ℝ ℝ ℝ) = 0 ↔
        k₁ * g₁₁ + k₂ * g₂₁ = 0 ∧ k₁ * g₁₂ + k₂ * g₂₂ = 0 := by
    intro k₁ k₂
    constructor
    · intro h
      have h10 := DFunLike.congr_fun h (1, 0)
      have h01 := DFunLike.congr_fun h (0, 1)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        zero_apply, smul_eq_mul] at h10 h01
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      apply ContinuousLinearMap.ext; intro v
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        zero_apply, smul_eq_mul]
      linear_combination v.1 * h1 + v.2 * h2
  constructor
  · intro h
    have hg : g₁₁ * g₂₂ = g₁₂ * g₂₁ := by
      dsimp [g₁₁, g₁₂, g₂₁, g₂₂]; linear_combination 4 * h
    by_cases h11 : g₁₁ = 0
    · by_cases h12 : g₁₂ = 0
      · refine ⟨1, 0, Or.inl one_ne_zero, (hclm_eq 1 0).mpr ⟨?_, ?_⟩⟩ <;> simp [h11, h12]
      · refine ⟨g₂₂, -g₁₂, Or.inr (neg_ne_zero.mpr h12), (hclm_eq g₂₂ (-g₁₂)).mpr ⟨?_, ?_⟩⟩
        · linarith
        · ring
    · refine ⟨g₂₁, -g₁₁, Or.inr (neg_ne_zero.mpr h11), (hclm_eq g₂₁ (-g₁₁)).mpr ⟨?_, ?_⟩⟩
      · ring
      · linarith
  · rintro ⟨k₁, k₂, hne, hzero⟩
    obtain ⟨h1, h2⟩ := (hclm_eq k₁ k₂).mp hzero
    have hg : g₁₁ * g₂₂ = g₁₂ * g₂₁ := by
      rcases hne with hk₁ | hk₂
      · have hmul : k₁ * (g₁₁ * g₂₂ - g₁₂ * g₂₁) = 0 := by
          linear_combination g₂₂ * h1 - g₂₁ * h2
        linarith [(mul_eq_zero.mp hmul).resolve_left hk₁]
      · have hmul : k₂ * (g₁₁ * g₂₂ - g₁₂ * g₂₁) = 0 := by
          linear_combination g₁₁ * h2 - g₁₂ * h1
        linarith [(mul_eq_zero.mp hmul).resolve_left hk₂]
    dsimp [g₁₁, g₁₂, g₂₁, g₂₂] at hg; linarith

/-- Equivalence with `¬ LinearIndependent ℝ ![fderiv ℝ f₁ p, fderiv ℝ f₂ p]`. -/
theorem isFirstOrderContactPoint_iff_not_linearIndependent (S : ℝ × ℝ)
    (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) (p : ℝ × ℝ) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      ¬ LinearIndependent ℝ
        ![fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₁ b₁ c₁ (q.1 - S.1, q.2 - S.2)) p,
          fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₂ b₂ c₂ (q.1 - S.1, q.2 - S.2)) p] := by
  rw [isFirstOrderContactPoint_iff_tangent_collinear, Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨k₁, k₂, hne, hzero⟩
    refine ⟨![k₁, k₂], by simpa [Fin.sum_univ_two] using hzero, ?_⟩
    rcases hne with h1 | h2
    · exact ⟨0, by simpa using h1⟩
    · exact ⟨1, by simpa using h2⟩
  · rintro ⟨g, hg, ⟨i, hi⟩⟩
    refine ⟨g 0, g 1, ?_, by simpa [Fin.sum_univ_two] using hg⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi

/-- When both gradients at $p$ are nonzero, first-order contact holds if and only if the two
curves share the exact same first-order tangent line (kernel of `fderiv`). -/
theorem isFirstOrderContactPoint_iff_tangentLine_eq {S : ℝ × ℝ}
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ} {p : ℝ × ℝ}
    (hf₁ : fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₁ b₁ c₁ (q.1 - S.1, q.2 - S.2)) p ≠ 0)
    (hf₂ : fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₂ b₂ c₂ (q.1 - S.1, q.2 - S.2)) p ≠ 0) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      ∀ v : ℝ × ℝ,
        fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₁ b₁ c₁ (q.1 - S.1, q.2 - S.2)) p v = 0 ↔
        fderiv ℝ (fun q : ℝ × ℝ => ellipseQuadForm a₂ b₂ c₂ (q.1 - S.1, q.2 - S.2)) p v = 0 := by
  constructor
  · intro hcontact v
    obtain ⟨k₁, k₂, hne, hzero⟩ :=
      (isFirstOrderContactPoint_iff_tangent_collinear S a₁ b₁ c₁ a₂ b₂ c₂ p).mp hcontact
    have hk₁ : k₁ ≠ 0 := fun h0 => by
      rw [h0, zero_smul, zero_add] at hzero
      exact hf₂ ((smul_eq_zero.mp hzero).resolve_left (hne.resolve_left (fun h => h h0)))
    have hk₂ : k₂ ≠ 0 := fun h0 => by
      rw [h0, zero_smul, add_zero] at hzero
      exact hf₁ ((smul_eq_zero.mp hzero).resolve_left (hne.resolve_right (fun h => h h0)))
    have hv := DFunLike.congr_fun hzero v
    simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at hv
    constructor <;> intro h0
    · rw [h0, mul_zero, zero_add] at hv; exact (mul_eq_zero.mp hv).resolve_left hk₂
    · rw [h0, mul_zero, add_zero] at hv; exact (mul_eq_zero.mp hv).resolve_left hk₁
  · intro hker
    rw [isFirstOrderContactPoint_iff]
    set dx := p.1 - S.1
    set dy := p.2 - S.2
    have h1 := hker (-(b₁ * dx + c₁ * dy), a₁ * dx + b₁ * dy)
    rw [fderiv_ellipseQuadForm_sub, fderiv_ellipseQuadForm_sub] at h1
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul] at h1
    have hleft :
        2 * (a₁ * dx + b₁ * dy) * -(b₁ * dx + c₁ * dy) +
          2 * (b₁ * dx + c₁ * dy) * (a₁ * dx + b₁ * dy) = 0 := by ring
    linarith [h1.mp hleft]

/-! ## 4. Proposition 2: Contact Point Locus = Parallelogram Midline Axes -/

private theorem cramer_decomp (u v d : ℝ × ℝ) (huv : u.1 * v.2 - u.2 * v.1 ≠ 0) :
    let e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
    let e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
    let α : ℝ := (d.1 * e₂.2 - d.2 * e₂.1) / (-2 * (u.1 * v.2 - u.2 * v.1))
    let β : ℝ := (e₁.1 * d.2 - e₁.2 * d.1) / (-2 * (u.1 * v.2 - u.2 * v.1))
    d.1 = α * e₁.1 + β * e₂.1 ∧ d.2 = α * e₁.2 + β * e₂.2 := by
  have hD2 : -2 * (u.1 * v.2 - u.2 * v.1) ≠ 0 := mul_ne_zero (by norm_num) huv
  dsimp only
  refine ⟨?_, ?_⟩ <;>
    (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD2]; ring)

private theorem ellipseQuadForm_linear_comb (a b c α β : ℝ) (e₁ e₂ w : ℝ × ℝ)
    (hw1 : w.1 = α * e₁.1 + β * e₂.1) (hw2 : w.2 = α * e₁.2 + β * e₂.2) :
    ellipseQuadForm a b c w =
      α ^ 2 * ellipseQuadForm a b c e₁ + 2 * α * β * ellipseBilinForm a b c e₁ e₂ +
        β ^ 2 * ellipseQuadForm a b c e₂ := by
  rw [ellipseQuadForm_apply, hw1, hw2, ellipseQuadForm_apply, ellipseQuadForm_apply,
    ellipseBilinForm_apply]; ring

private theorem intersection_parallelogram_quad {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂) :
    let e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
    let e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
    ellipseQuadForm a₁ b₁ c₁ e₁ + ellipseQuadForm a₁ b₁ c₁ e₂ = 4 * r₁ ^ 2 ∧
    ellipseQuadForm a₂ b₂ c₂ e₁ + ellipseQuadForm a₂ b₂ c₂ e₂ = 4 * r₂ ^ 2 ∧
    ellipseBilinForm a₁ b₁ c₁ e₁ e₂ = 0 ∧
    ellipseBilinForm a₂ b₂ c₂ e₁ e₂ = 0 := by
  rcases hu with ⟨hu1, hu2⟩; rcases hv with ⟨hv1, hv2⟩
  rw [mem_quadEllipse_iff_ellipseQuadForm] at hu1 hu2 hv1 hv2
  simp only [add_sub_cancel_left] at hu1 hu2 hv1 hv2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ellipseQuadForm_parallelogram, hu1, hv1]; ring
  · rw [ellipseQuadForm_parallelogram, hu2, hv2]; ring
  · rw [ellipseBilinForm_add_sub, hu1, hv1, sub_self]
  · rw [ellipseBilinForm_add_sub, hu2, hv2, sub_self]

private theorem cramer_quad_decomp {S u v p : ℝ × ℝ} {a₁ b₁ c₁ r₁ a₂ b₂ c₂ : ℝ}
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hB1 : ellipseBilinForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) = 0)
    (hB2 : ellipseBilinForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) = 0)
    (hp : p ∈ quadEllipse S a₁ b₁ c₁ r₁) :
    let e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
    let e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
    let α : ℝ := ((p.1 - S.1) * e₂.2 - (p.2 - S.2) * e₂.1) / (-2 * (u.1 * v.2 - u.2 * v.1))
    let β : ℝ := (e₁.1 * (p.2 - S.2) - e₁.2 * (p.1 - S.1)) / (-2 * (u.1 * v.2 - u.2 * v.1))
    p.1 - S.1 = α * e₁.1 + β * e₂.1 ∧
    p.2 - S.2 = α * e₁.2 + β * e₂.2 ∧
    α ^ 2 * ellipseQuadForm a₁ b₁ c₁ e₁ + β ^ 2 * ellipseQuadForm a₁ b₁ c₁ e₂ = r₁ ^ 2 ∧
    ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) =
      α ^ 2 * ellipseQuadForm a₂ b₂ c₂ e₁ + β ^ 2 * ellipseQuadForm a₂ b₂ c₂ e₂ := by
  dsimp only
  set e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2); set e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
  set α := ((p.1 - S.1) * e₂.2 - (p.2 - S.2) * e₂.1) / (-2 * (u.1 * v.2 - u.2 * v.1))
  set β := (e₁.1 * (p.2 - S.2) - e₁.2 * (p.1 - S.1)) / (-2 * (u.1 * v.2 - u.2 * v.1))
  have hp1 : p.1 - S.1 = α * e₁.1 + β * e₂.1 := (cramer_decomp u v (p.1 - S.1, p.2 - S.2) huv).1
  have hp2 : p.2 - S.2 = α * e₁.2 + β * e₂.2 := (cramer_decomp u v (p.1 - S.1, p.2 - S.2) huv).2
  rw [mem_quadEllipse_iff_ellipseQuadForm] at hp
  have hq1 := ellipseQuadForm_linear_comb a₁ b₁ c₁ α β e₁ e₂ (p.1 - S.1, p.2 - S.2) hp1 hp2
  have hq2 := ellipseQuadForm_linear_comb a₂ b₂ c₂ α β e₁ e₂ (p.1 - S.1, p.2 - S.2) hp1 hp2
  rw [hB1, mul_zero, add_zero] at hq1
  rw [hB2, mul_zero, add_zero] at hq2
  exact ⟨hp1, hp2, by linarith, hq2⟩

/-- Non-degeneracy of the midline quadratic-form determinant deduced solely from the four-point
intersection and non-proportionality of the two distinct co-centric ellipses. -/
theorem ellipseQuadForm_nondeg_of_distinct {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hdistinct : (r₂ ^ 2 * a₁, r₂ ^ 2 * b₁, r₂ ^ 2 * c₁) ≠
      (r₁ ^ 2 * a₂, r₁ ^ 2 * b₂, r₁ ^ 2 * c₂)) :
    ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) *
        ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2) ≠
      ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) *
        ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) := by
  intro heq
  obtain ⟨hP1, hP2, hB1, hB2⟩ := intersection_parallelogram_quad hu hv
  let e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2); let e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
  let da := r₂ ^ 2 * a₁ - r₁ ^ 2 * a₂
  let db := r₂ ^ 2 * b₁ - r₁ ^ 2 * b₂
  let dc := r₂ ^ 2 * c₁ - r₁ ^ 2 * c₂
  have hQe1 : ellipseQuadForm da db dc e₁ = 0 := by
    have hid : 4 * ellipseQuadForm da db dc e₁ =
        (4 * r₂ ^ 2) * ellipseQuadForm a₁ b₁ c₁ e₁ -
          (4 * r₁ ^ 2) * ellipseQuadForm a₂ b₂ c₂ e₁ := by
      simp only [da, db, dc, ellipseQuadForm_apply]; ring
    rw [← hP1, ← hP2] at hid; linarith [show 4 * ellipseQuadForm da db dc e₁ = 0 by
      rw [hid]; linear_combination heq]
  have hQe2 : ellipseQuadForm da db dc e₂ = 0 := by
    have hid : 4 * ellipseQuadForm da db dc e₂ =
        (4 * r₂ ^ 2) * ellipseQuadForm a₁ b₁ c₁ e₂ -
          (4 * r₁ ^ 2) * ellipseQuadForm a₂ b₂ c₂ e₂ := by
      simp only [da, db, dc, ellipseQuadForm_apply]; ring
    rw [← hP1, ← hP2] at hid; linarith [show 4 * ellipseQuadForm da db dc e₂ = 0 by
      rw [hid]; linear_combination -heq]
  have hBe : ellipseBilinForm da db dc e₁ e₂ = 0 := by
    have hid : ellipseBilinForm da db dc e₁ e₂ =
        r₂ ^ 2 * ellipseBilinForm a₁ b₁ c₁ e₁ e₂ - r₁ ^ 2 * ellipseBilinForm a₂ b₂ c₂ e₁ e₂ := by
      simp only [da, db, dc, ellipseBilinForm_apply]; ring
    rw [hid, hB1, hB2]; ring
  have hQall : ∀ w : ℝ × ℝ, ellipseQuadForm da db dc w = 0 := fun w => by
    have hexp := ellipseQuadForm_linear_comb da db dc _ _ e₁ e₂ w
      (cramer_decomp u v w huv).1 (cramer_decomp u v w huv).2
    rw [hexp, hQe1, hBe, hQe2]; ring
  have h10 := hQall (1, 0); have h01 := hQall (0, 1); have h11 := hQall (1, 1)
  simp only [ellipseQuadForm_apply] at h10 h01 h11
  apply hdistinct; ext <;> dsimp <;> linarith

/-- **Proposition 2** (`sws_plain.tex`, lines 793–799): Given two distinct co-centric ellipses
centered at $S$ intersecting at four non-collinear points $P_1 = S + u, P_2 = S - u, P_3 = S + v,
P_4 = S - v$ ($u_1 v_2 - u_2 v_1 \neq 0$), the locus of first-order contact points is precisely
the pair of intersecting midline axes
$\{S + t(u + v) : t \in \mathbb{R}\} \cup \{S + t(u - v) : t \in \mathbb{R}\}$ of the intersection
parallelogram. -/
theorem contactPoints_eq_parallelogram_axes {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hdistinct : (r₂ ^ 2 * a₁, r₂ ^ 2 * b₁, r₂ ^ 2 * c₁) ≠
      (r₁ ^ 2 * a₂, r₁ ^ 2 * b₂, r₁ ^ 2 * c₂))
    (p : ℝ × ℝ) :
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      (∃ t : ℝ, p = (S.1 + t * (u.1 + v.1), S.2 + t * (u.2 + v.2))) ∨
        (∃ t : ℝ, p = (S.1 + t * (u.1 - v.1), S.2 + t * (u.2 - v.2))) := by
  have hnondeg := ellipseQuadForm_nondeg_of_distinct hu hv huv hdistinct
  obtain ⟨_, _, hB1, hB2⟩ := intersection_parallelogram_quad hu hv
  have hD2 : -2 * (u.1 * v.2 - u.2 * v.1) ≠ 0 := mul_ne_zero (by norm_num) huv
  set α : ℝ := ((p.1 - S.1) * (u.2 - v.2) - (p.2 - S.2) * (u.1 - v.1)) /
    (-2 * (u.1 * v.2 - u.2 * v.1))
  set β : ℝ := ((u.1 + v.1) * (p.2 - S.2) - (u.2 + v.2) * (p.1 - S.1)) /
    (-2 * (u.1 * v.2 - u.2 * v.1))
  have hp1 : p.1 - S.1 = α * (u.1 + v.1) + β * (u.1 - v.1) :=
    (cramer_decomp u v (p.1 - S.1, p.2 - S.2) huv).1
  have hp2 : p.2 - S.2 = α * (u.2 + v.2) + β * (u.2 - v.2) :=
    (cramer_decomp u v (p.1 - S.1, p.2 - S.2) huv).2
  have hdet :
      ((a₁ * (p.1 - S.1) + b₁ * (p.2 - S.2)) * (b₂ * (p.1 - S.1) + c₂ * (p.2 - S.2)) -
        (b₁ * (p.1 - S.1) + c₁ * (p.2 - S.2)) * (a₂ * (p.1 - S.1) + b₂ * (p.2 - S.2))) *
        (-2 * (u.1 * v.2 - u.2 * v.1)) =
      α * β *
        (ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) *
            ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2) -
          ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) *
            ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2)) := by
    rw [hp1, hp2]
    have hring :
        ((a₁ * (α * (u.1 + v.1) + β * (u.1 - v.1)) +
            b₁ * (α * (u.2 + v.2) + β * (u.2 - v.2))) *
          (b₂ * (α * (u.1 + v.1) + β * (u.1 - v.1)) +
            c₂ * (α * (u.2 + v.2) + β * (u.2 - v.2))) -
          (b₁ * (α * (u.1 + v.1) + β * (u.1 - v.1)) +
            c₁ * (α * (u.2 + v.2) + β * (u.2 - v.2))) *
          (a₂ * (α * (u.1 + v.1) + β * (u.1 - v.1)) +
            b₂ * (α * (u.2 + v.2) + β * (u.2 - v.2)))) *
          (-2 * (u.1 * v.2 - u.2 * v.1)) =
        (α * ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) +
          β * ellipseBilinForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2)) *
        (α * ellipseBilinForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) +
          β * ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)) -
        (α * ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) +
          β * ellipseBilinForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2)) *
        (α * ellipseBilinForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) +
          β * ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2)) := by
      simp only [ellipseQuadForm_apply, ellipseBilinForm_apply]; ring
    rw [hring, hB1, hB2]; ring
  rw [isFirstOrderContactPoint_iff, ← sub_eq_zero]
  constructor
  · intro hcontact
    have h0 := hdet.symm; rw [hcontact, zero_mul] at h0
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hnondeg)) with
      hα | hβ
    · right; refine ⟨β, ?_⟩; rw [hα, zero_mul, zero_add] at hp1 hp2; ext <;> dsimp <;> linarith
    · left; refine ⟨α, ?_⟩; rw [hβ, zero_mul, add_zero] at hp1 hp2; ext <;> dsimp <;> linarith
  · intro haxes
    have hprod : α * β = 0 := by
      rcases haxes with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hβ0 : β = 0 := by
          dsimp only [β]; rw [ht]; simp only [add_sub_cancel_left]
          rw [show (u.1 + v.1) * (t * (u.2 + v.2)) - (u.2 + v.2) * (t * (u.1 + v.1)) = 0 by ring,
            zero_div]
        rw [hβ0, mul_zero]
      · have hα0 : α = 0 := by
          dsimp only [α]; rw [ht]; simp only [add_sub_cancel_left]
          rw [show t * (u.1 - v.1) * (u.2 - v.2) - t * (u.2 - v.2) * (u.1 - v.1) = 0 by ring,
            zero_div]
        rw [hα0, zero_mul]
    exact (mul_eq_zero.mp (by rw [hdet, hprod, zero_mul])).resolve_right hD2

/-- **Proposition 2 (CRA Midline Union Form)** (`sws_plain.tex`, lines 793–799): The locus of
first-order contact points equals the union of the IPNS zero sets of the two CRA parallelogram
midlines `m₁ = (1/2)(p₁ + p₂)` and `m₂ = (1/2)(p₃ + p₄)`. -/
theorem contactPoints_eq_craMidlines {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hdistinct : (r₂ ^ 2 * a₁, r₂ ^ 2 * b₁, r₂ ^ 2 * c₁) ≠
      (r₁ ^ 2 * a₂, r₁ ^ 2 * b₂, r₁ ^ 2 * c₂))
    (p : ℝ × ℝ) :
    let p₁ := craToConicSpace ![0, -(u.2 + v.2), u.1 + v.1,
      -(u.2 + v.2) * (S.1 + u.1) + (u.1 + v.1) * (S.2 + u.2)]
    let p₂ := craToConicSpace ![0, -(u.2 + v.2), u.1 + v.1,
      -(u.2 + v.2) * (S.1 - u.1) + (u.1 + v.1) * (S.2 - u.2)]
    let p₃ := craToConicSpace ![0, -(u.2 - v.2), u.1 - v.1,
      -(u.2 - v.2) * (S.1 + u.1) + (u.1 - v.1) * (S.2 + u.2)]
    let p₄ := craToConicSpace ![0, -(u.2 - v.2), u.1 - v.1,
      -(u.2 - v.2) * (S.1 - u.1) + (u.1 - v.1) * (S.2 - u.2)]
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ p ↔
      p ∈ ipnsSet ((1 / 2 : ℝ) • (p₁ + p₂)) ∪ ipnsSet ((1 / 2 : ℝ) • (p₃ + p₄)) := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, hm₁, _, _, _, _, _, _, hm₂⟩ :=
    craMidlines_pass_through_center_and_axes (S := S) huv
  rw [contactPoints_eq_parallelogram_axes hu hv huv hdistinct,
    Set.mem_union, hm₁, hm₂, Set.mem_ofPred_eq, Set.mem_ofPred_eq]

/-! ## 5. Proposition 3, Circumscribed/Inscribed Containment, and Remark 2 -/

/-- Planar Euclidean distance $\|p - q\|$ between two points $p, q \in \mathbb{R}^2$. -/
def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

theorem euclidDist_def (p q : ℝ × ℝ) :
    euclidDist p q = Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by rfl

/-- **Proposition 3** (``, `sws_plain.tex`, lines 801–807): Given two distinct
co-centric ellipses centered at $S$ intersecting at $S \pm u, S \pm v$ ($u_1 v_2 - u_2 v_1 \neq 0$),
if $K \in E_2$ and $K' \in E_1$ lie on either midline ray from $S$ with $K' - S = SP \cdot (K - S)$,
$SP > 0$, and $K \neq S$, then first-order contact at $K$ follows from Proposition 2,
$SP = \frac{|SK'|}{|SK|}$, and scaling $E_2$ by $SP$ yields the contact ellipse
$E'_2 = \mathrm{quadEllipse}(S, a_2, b_2, c_2, SP \cdot r_2)$ touching $E_1$ at $K'$ and
$2S - K'$. -/
theorem scaleFactor_circumscribed_contact {S u v K K' : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ SP : ℝ}
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hdistinct : (r₂ ^ 2 * a₁, r₂ ^ 2 * b₁, r₂ ^ 2 * c₁) ≠
      (r₁ ^ 2 * a₂, r₁ ^ 2 * b₂, r₁ ^ 2 * c₂))
    (hSP : 0 < SP) (hK_ne : K ≠ S)
    (hK_axis : (∃ t : ℝ, K = (S.1 + t * (u.1 + v.1), S.2 + t * (u.2 + v.2))) ∨
      (∃ t : ℝ, K = (S.1 + t * (u.1 - v.1), S.2 + t * (u.2 - v.2))))
    (hray : (K'.1 - S.1, K'.2 - S.2) = (SP * (K.1 - S.1), SP * (K.2 - S.2)))
    (hK : K ∈ quadEllipse S a₂ b₂ c₂ r₂)
    (hK' : K' ∈ quadEllipse S a₁ b₁ c₁ r₁) :
    euclidDist S K' / euclidDist S K = SP ∧
    K' ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (SP * r₂) ∧
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ K' ∧
    (2 * S.1 - K'.1, 2 * S.2 - K'.2) ∈
      quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (SP * r₂) ∧
    IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ (2 * S.1 - K'.1, 2 * S.2 - K'.2) := by
  have hcontact : IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ K :=
    (contactPoints_eq_parallelogram_axes hu hv huv hdistinct K).mpr hK_axis
  have hray1 : K'.1 - S.1 = SP * (K.1 - S.1) := congr_arg Prod.fst hray
  have hray2 : K'.2 - S.2 = SP * (K.2 - S.2) := congr_arg Prod.snd hray
  have hSK_pos : 0 < (S.1 - K.1) ^ 2 + (S.2 - K.2) ^ 2 := by
    by_contra hle; push Not at hle
    exact hK_ne (Prod.ext (by nlinarith [sq_nonneg (S.1 - K.1), sq_nonneg (S.2 - K.2)])
      (by nlinarith [sq_nonneg (S.1 - K.1), sq_nonneg (S.2 - K.2)]))
  have hK'_in_E2' : K' ∈ quadEllipse S a₂ b₂ c₂ (SP * r₂) := by
    rw [mem_quadEllipse_iff] at hK ⊢; rw [hray1, hray2]; linear_combination SP ^ 2 * hK
  have hK'_contact : IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ K' := by
    rw [isFirstOrderContactPoint_iff] at hcontact ⊢
    rw [hray1, hray2]; linear_combination SP ^ 2 * hcontact
  refine ⟨?_, ⟨hK', hK'_in_E2'⟩, hK'_contact, ⟨?_, ?_⟩, ?_⟩
  · rw [euclidDist_def, euclidDist_def]
    have hsq : (S.1 - K'.1) ^ 2 + (S.2 - K'.2) ^ 2 =
        SP ^ 2 * ((S.1 - K.1) ^ 2 + (S.2 - K.2) ^ 2) := by
      have hs1 : S.1 - K'.1 = -(K'.1 - S.1) := by ring
      have hs2 : S.2 - K'.2 = -(K'.2 - S.2) := by ring
      rw [hs1, hs2, hray1, hray2]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg SP), Real.sqrt_sq (le_of_lt hSP)]
    exact mul_div_cancel_right₀ SP (Real.sqrt_ne_zero'.mpr hSK_pos)
  · rw [mem_quadEllipse_iff] at hK' ⊢; linarith
  · rw [mem_quadEllipse_iff] at hK'_in_E2' ⊢; linarith
  · rw [isFirstOrderContactPoint_iff] at hK'_contact ⊢; linarith

private theorem quadEllipse_axis_points {S w : ℝ × ℝ} {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hw : w.1 ≠ 0 ∨ w.2 ≠ 0) (hr₁ : 0 < r₁ ^ 2) (hr₂ : 0 < r₂ ^ 2)
    (hQ₁ : 0 < ellipseQuadForm a₁ b₁ c₁ w) (hQ₂ : 0 < ellipseQuadForm a₂ b₂ c₂ w) :
    let t₁ := Real.sqrt (r₁ ^ 2 / ellipseQuadForm a₁ b₁ c₁ w)
    let t₂ := Real.sqrt (r₂ ^ 2 / ellipseQuadForm a₂ b₂ c₂ w)
    let sp := Real.sqrt ((r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ w) /
      (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ w))
    let K : ℝ × ℝ := (S.1 + t₂ * w.1, S.2 + t₂ * w.2)
    let K' : ℝ × ℝ := (S.1 + t₁ * w.1, S.2 + t₁ * w.2)
    0 < sp ∧ K ∈ quadEllipse S a₂ b₂ c₂ r₂ ∧ K' ∈ quadEllipse S a₁ b₁ c₁ r₁ ∧
    K ≠ S ∧ (K'.1 - S.1, K'.2 - S.2) = (sp * (K.1 - S.1), sp * (K.2 - S.2)) := by
  dsimp only
  set q₁ := ellipseQuadForm a₁ b₁ c₁ w; set q₂ := ellipseQuadForm a₂ b₂ c₂ w
  set t₁ := Real.sqrt (r₁ ^ 2 / q₁); set t₂ := Real.sqrt (r₂ ^ 2 / q₂)
  set sp := Real.sqrt ((r₁ ^ 2 * q₂) / (r₂ ^ 2 * q₁))
  have hr₂_ne : r₂ ≠ 0 := sq_pos_iff.mp hr₂
  refine ⟨Real.sqrt_pos.mpr (div_pos (mul_pos hr₁ hQ₂) (mul_pos hr₂ hQ₁)), ?_, ?_, ?_, ?_⟩
  · rw [mem_quadEllipse_iff_ellipseQuadForm]; simp only [add_sub_cancel_left]
    rw [show ellipseQuadForm a₂ b₂ c₂ (t₂ * w.1, t₂ * w.2) = t₂ ^ 2 * q₂ by
        simp only [q₂, ellipseQuadForm_apply]; ring,
      Real.sq_sqrt (le_of_lt (div_pos hr₂ hQ₂)), div_mul_cancel₀ _ (ne_of_gt hQ₂)]
  · rw [mem_quadEllipse_iff_ellipseQuadForm]; simp only [add_sub_cancel_left]
    rw [show ellipseQuadForm a₁ b₁ c₁ (t₁ * w.1, t₁ * w.2) = t₁ ^ 2 * q₁ by
        simp only [q₁, ellipseQuadForm_apply]; ring,
      Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁)), div_mul_cancel₀ _ (ne_of_gt hQ₁)]
  · intro heq
    have ht : 0 < t₂ := Real.sqrt_pos.mpr (div_pos hr₂ hQ₂)
    have h1 := mul_eq_zero.mp (by linarith [congrArg Prod.fst heq] : t₂ * w.1 = 0)
    have h2 := mul_eq_zero.mp (by linarith [congrArg Prod.snd heq] : t₂ * w.2 = 0)
    rcases hw with hw1 | hw2
    · exact hw1 (h1.resolve_left (ne_of_gt ht))
    · exact hw2 (h2.resolve_left (ne_of_gt ht))
  · have ht : sp * t₂ = t₁ := by
      rw [← Real.sqrt_mul (le_of_lt (div_pos (mul_pos hr₁ hQ₂) (mul_pos hr₂ hQ₁)))]
      congr 1; field_simp [hr₂_ne, ne_of_gt hQ₂]
    ext <;> dsimp <;> rw [← ht] <;> ring

private theorem quadEllipse_axis_bounds {S u v : ℝ × ℝ} {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hr₁ : 0 < r₁ ^ 2) (hr₂ : 0 < r₂ ^ 2)
    (hB1 : ellipseBilinForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) = 0)
    (hB2 : ellipseBilinForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) (u.1 - v.1, u.2 - v.2) = 0)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hQ₁p : 0 < ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2))
    (hQ₁m : 0 < ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2))
    (hQ₂p : 0 < ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2))
    (hQ₂m : 0 < ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2))
    (hgt : ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) *
        ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) >
      ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) *
        ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)) :
    let e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2)
    let e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
    let t₁p := Real.sqrt (r₁ ^ 2 / ellipseQuadForm a₁ b₁ c₁ e₁)
    let t₁m := Real.sqrt (r₁ ^ 2 / ellipseQuadForm a₁ b₁ c₁ e₂)
    let K'_max : ℝ × ℝ := (S.1 + t₁p * e₁.1, S.2 + t₁p * e₁.2)
    let K'_min : ℝ × ℝ := (S.1 + t₁m * e₂.1, S.2 + t₁m * e₂.2)
    let sp_max := Real.sqrt ((r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ e₁) /
      (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ e₁))
    let sp_min := Real.sqrt ((r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ e₂) /
      (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ e₂))
    (∀ p ∈ quadEllipse S a₁ b₁ c₁ r₁,
      ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ≤ (sp_max * r₂) ^ 2 ∧
      (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_max * r₂) ^ 2 ↔
        p = K'_max ∨ p = (2 * S.1 - K'_max.1, 2 * S.2 - K'_max.2))) ∧
    (∀ p ∈ quadEllipse S a₁ b₁ c₁ r₁,
      (sp_min * r₂) ^ 2 ≤ ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ∧
      (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_min * r₂) ^ 2 ↔
        p = K'_min ∨ p = (2 * S.1 - K'_min.1, 2 * S.2 - K'_min.2))) := by
  dsimp only
  set e₁ : ℝ × ℝ := (u.1 + v.1, u.2 + v.2); set e₂ : ℝ × ℝ := (u.1 - v.1, u.2 - v.2)
  set q₁p := ellipseQuadForm a₁ b₁ c₁ e₁; set q₁m := ellipseQuadForm a₁ b₁ c₁ e₂
  set q₂p := ellipseQuadForm a₂ b₂ c₂ e₁; set q₂m := ellipseQuadForm a₂ b₂ c₂ e₂
  set t₁p := Real.sqrt (r₁ ^ 2 / q₁p); set t₁m := Real.sqrt (r₁ ^ 2 / q₁m)
  set sp_max := Real.sqrt ((r₁ ^ 2 * q₂p) / (r₂ ^ 2 * q₁p))
  set sp_min := Real.sqrt ((r₁ ^ 2 * q₂m) / (r₂ ^ 2 * q₁m))
  have hr₂_ne : r₂ ≠ 0 := sq_pos_iff.mp hr₂
  have hdiff : 0 < q₁m * q₂p - q₁p * q₂m := sub_pos.mpr hgt
  have hsp_max : (sp_max * r₂) ^ 2 = r₁ ^ 2 * q₂p / q₁p := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos (mul_pos hr₁ hQ₂p) (mul_pos hr₂ hQ₁p)))]
    field_simp [hr₂_ne]
  have hsp_min : (sp_min * r₂) ^ 2 = r₁ ^ 2 * q₂m / q₁m := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos (mul_pos hr₁ hQ₂m) (mul_pos hr₂ hQ₁m)))]
    field_simp [hr₂_ne]
  have hcore : ∀ p ∈ quadEllipse S a₁ b₁ c₁ r₁,
      (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ≤ (sp_max * r₂) ^ 2 ∧
        (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_max * r₂) ^ 2 ↔
          p = (S.1 + t₁p * e₁.1, S.2 + t₁p * e₁.2) ∨
          p = (2 * S.1 - (S.1 + t₁p * e₁.1), 2 * S.2 - (S.2 + t₁p * e₁.2)))) ∧
      ((sp_min * r₂) ^ 2 ≤ ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ∧
        (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_min * r₂) ^ 2 ↔
          p = (S.1 + t₁m * e₂.1, S.2 + t₁m * e₂.2) ∨
          p = (2 * S.1 - (S.1 + t₁m * e₂.1), 2 * S.2 - (S.2 + t₁m * e₂.2)))) := by
    intro p hp
    set α := ((p.1 - S.1) * e₂.2 - (p.2 - S.2) * e₂.1) / (-2 * (u.1 * v.2 - u.2 * v.1))
    set β := (e₁.1 * (p.2 - S.2) - e₁.2 * (p.1 - S.1)) / (-2 * (u.1 * v.2 - u.2 * v.1))
    obtain ⟨hp1, hp2, hr1_eq, hq2⟩ := cramer_quad_decomp (a₂ := a₂) (b₂ := b₂) (c₂ := c₂)
      huv hB1 hB2 hp
    change p.1 - S.1 = α * e₁.1 + β * e₂.1 at hp1
    change p.2 - S.2 = α * e₁.2 + β * e₂.2 at hp2
    change α ^ 2 * q₁p + β ^ 2 * q₁m = r₁ ^ 2 at hr1_eq
    change ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = α ^ 2 * q₂p + β ^ 2 * q₂m at hq2
    have hid_max : q₁p * ((sp_max * r₂) ^ 2 - ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2)) =
        β ^ 2 * (q₁m * q₂p - q₁p * q₂m) := by
      rw [hsp_max, hq2, mul_sub, mul_div_cancel₀ _ (ne_of_gt hQ₁p)]
      linear_combination -q₂p * hr1_eq
    have hid_min : q₁m * (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) - (sp_min * r₂) ^ 2) =
        α ^ 2 * (q₁m * q₂p - q₁p * q₂m) := by
      rw [hsp_min, hq2, mul_sub, mul_div_cancel₀ _ (ne_of_gt hQ₁m)]
      linear_combination q₂m * hr1_eq
    refine ⟨⟨?_, ⟨?_, ?_⟩⟩, ⟨?_, ⟨?_, ?_⟩⟩⟩
    · have hnn : 0 ≤ q₁p * ((sp_max * r₂) ^ 2 - ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2)) :=
        hid_max ▸ mul_nonneg (sq_nonneg β) (le_of_lt hdiff)
      by_contra hlt; push Not at hlt; linarith [mul_pos hQ₁p (sub_pos.mpr hlt)]
    · intro heq; rw [heq, sub_self, mul_zero] at hid_max
      have hβ0 : β = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hid_max.symm).resolve_right (ne_of_gt hdiff))
      rw [hβ0, zero_mul, add_zero] at hp1 hp2
      rw [hβ0, zero_pow two_ne_zero, zero_mul, add_zero] at hr1_eq
      have hα_sq : α ^ 2 = t₁p ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁p)), eq_div_iff (ne_of_gt hQ₁p)]; exact hr1_eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hα_sq with hα | hα
      · left; rw [hα] at hp1 hp2; ext <;> dsimp <;> linarith
      · right; rw [hα] at hp1 hp2; ext <;> dsimp <;> linarith
    · rintro (rfl | rfl)
      · rw [hsp_max]; simp only [add_sub_cancel_left]
        rw [show ellipseQuadForm a₂ b₂ c₂ (t₁p * e₁.1, t₁p * e₁.2) = t₁p ^ 2 * q₂p by
            simp only [q₂p, ellipseQuadForm_apply]; ring,
          Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁p)), div_mul_eq_mul_div]
      · rw [hsp_max]
        rw [show ellipseQuadForm a₂ b₂ c₂
            (2 * S.1 - (S.1 + t₁p * e₁.1) - S.1, 2 * S.2 - (S.2 + t₁p * e₁.2) - S.2) =
            t₁p ^ 2 * q₂p by simp only [q₂p, ellipseQuadForm_apply]; ring,
          Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁p)), div_mul_eq_mul_div]
    · have hnn : 0 ≤ q₁m * (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) - (sp_min * r₂) ^ 2) :=
        hid_min ▸ mul_nonneg (sq_nonneg α) (le_of_lt hdiff)
      by_contra hlt; push Not at hlt; linarith [mul_pos hQ₁m (sub_pos.mpr hlt)]
    · intro heq; rw [← heq, sub_self, mul_zero] at hid_min
      have hα0 : α = 0 :=
        sq_eq_zero_iff.mp ((mul_eq_zero.mp hid_min.symm).resolve_right (ne_of_gt hdiff))
      rw [hα0, zero_mul, zero_add] at hp1 hp2
      rw [hα0, zero_pow two_ne_zero, zero_mul, zero_add] at hr1_eq
      have hβ_sq : β ^ 2 = t₁m ^ 2 := by
        rw [Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁m)), eq_div_iff (ne_of_gt hQ₁m)]; exact hr1_eq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hβ_sq with hβ | hβ
      · left; rw [hβ] at hp1 hp2; ext <;> dsimp <;> linarith
      · right; rw [hβ] at hp1 hp2; ext <;> dsimp <;> linarith
    · rintro (rfl | rfl)
      · rw [hsp_min]; simp only [add_sub_cancel_left]
        rw [show ellipseQuadForm a₂ b₂ c₂ (t₁m * e₂.1, t₁m * e₂.2) = t₁m ^ 2 * q₂m by
            simp only [q₂m, ellipseQuadForm_apply]; ring,
          Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁m)), div_mul_eq_mul_div]
      · rw [hsp_min]
        rw [show ellipseQuadForm a₂ b₂ c₂
            (2 * S.1 - (S.1 + t₁m * e₂.1) - S.1, 2 * S.2 - (S.2 + t₁m * e₂.2) - S.2) =
            t₁m ^ 2 * q₂m by simp only [q₂m, ellipseQuadForm_apply]; ring,
          Real.sq_sqrt (le_of_lt (div_pos hr₁ hQ₁m)), div_mul_eq_mul_div]
  exact ⟨fun p hp => (hcore p hp).1, fun p hp => (hcore p hp).2⟩

/-- **Circumscribed and Inscribed Contact Ellipses** (`sws_plain.tex`, lines 783, 801–807,
Figs. `\ref{contact_pts}` & `Vasik_picture`): Given two positive-definite distinct co-centric
ellipses $E_1, E_2$ centered at $S$ intersecting at four non-collinear points $S \pm u, S \pm v$,
one parallelogram midline yields a scaling factor $SP_{\max} > 1$ whose scaled ellipse
$E'_2(SP_{\max})$ **circumscribes** $E_1$ ($Q_2(p - S) \le (SP_{\max} r_2)^2$ for all
$p \in E_1$, with equality iff $p = K'_{\max}$ or $p = 2S - K'_{\max}$), and the other midline
yields a scaling factor $0 < SP_{\min} < 1$ whose scaled ellipse $E'_2(SP_{\min})$ is
**inscribed** in $E_1$ ($(SP_{\min} r_2)^2 \le Q_2(p - S)$ for all $p \in E_1$, with equality
iff $p = K'_{\min}$ or $p = 2S - K'_{\min}$). -/
theorem coCentric_circumscribed_and_inscribed {S u v : ℝ × ℝ}
    {a₁ b₁ c₁ r₁ a₂ b₂ c₂ r₂ : ℝ}
    (hr₁ : 0 < r₁ ^ 2) (hr₂ : 0 < r₂ ^ 2)
    (hu : (S.1 + u.1, S.2 + u.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (hv : (S.1 + v.1, S.2 + v.2) ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂)
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hdistinct : (r₂ ^ 2 * a₁, r₂ ^ 2 * b₁, r₂ ^ 2 * c₁) ≠
      (r₁ ^ 2 * a₂, r₁ ^ 2 * b₂, r₁ ^ 2 * c₂))
    (hQ₁p : 0 < ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2))
    (hQ₁m : 0 < ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2))
    (hQ₂p : 0 < ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2))
    (hQ₂m : 0 < ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)) :
    ∃ K_max K'_max K_min K'_min : ℝ × ℝ, ∃ sp_max sp_min : ℝ,
      1 < sp_max ∧ 0 < sp_min ∧ sp_min < 1 ∧
      (((∃ t : ℝ, K_max = (S.1 + t * (u.1 + v.1), S.2 + t * (u.2 + v.2))) ∧
          (∃ t : ℝ, K_min = (S.1 + t * (u.1 - v.1), S.2 + t * (u.2 - v.2)))) ∨
        ((∃ t : ℝ, K_max = (S.1 + t * (u.1 - v.1), S.2 + t * (u.2 - v.2))) ∧
          (∃ t : ℝ, K_min = (S.1 + t * (u.1 + v.1), S.2 + t * (u.2 + v.2))))) ∧
      K_max ∈ quadEllipse S a₂ b₂ c₂ r₂ ∧ K'_max ∈ quadEllipse S a₁ b₁ c₁ r₁ ∧
      K_max ≠ S ∧
      (K'_max.1 - S.1, K'_max.2 - S.2) = (sp_max * (K_max.1 - S.1), sp_max * (K_max.2 - S.2)) ∧
      euclidDist S K'_max / euclidDist S K_max = sp_max ∧
      K'_max ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (sp_max * r₂) ∧
      IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ K'_max ∧
      (2 * S.1 - K'_max.1, 2 * S.2 - K'_max.2) ∈
        quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (sp_max * r₂) ∧
      IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ (2 * S.1 - K'_max.1, 2 * S.2 - K'_max.2) ∧
      (∀ p ∈ quadEllipse S a₁ b₁ c₁ r₁,
        ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ≤ (sp_max * r₂) ^ 2 ∧
        (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_max * r₂) ^ 2 ↔
          p = K'_max ∨ p = (2 * S.1 - K'_max.1, 2 * S.2 - K'_max.2))) ∧
      K_min ∈ quadEllipse S a₂ b₂ c₂ r₂ ∧ K'_min ∈ quadEllipse S a₁ b₁ c₁ r₁ ∧
      K_min ≠ S ∧
      (K'_min.1 - S.1, K'_min.2 - S.2) = (sp_min * (K_min.1 - S.1), sp_min * (K_min.2 - S.2)) ∧
      euclidDist S K'_min / euclidDist S K_min = sp_min ∧
      K'_min ∈ quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (sp_min * r₂) ∧
      IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ K'_min ∧
      (2 * S.1 - K'_min.1, 2 * S.2 - K'_min.2) ∈
        quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ (sp_min * r₂) ∧
      IsFirstOrderContactPoint S a₁ b₁ c₁ a₂ b₂ c₂ (2 * S.1 - K'_min.1, 2 * S.2 - K'_min.2) ∧
      (∀ p ∈ quadEllipse S a₁ b₁ c₁ r₁,
        (sp_min * r₂) ^ 2 ≤ ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) ∧
        (ellipseQuadForm a₂ b₂ c₂ (p.1 - S.1, p.2 - S.2) = (sp_min * r₂) ^ 2 ↔
          p = K'_min ∨ p = (2 * S.1 - K'_min.1, 2 * S.2 - K'_min.2))) := by
  wlog hgt :
      ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) *
          ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) >
        ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) *
          ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)
      generalizing v hv huv hQ₁p hQ₁m hQ₂p hQ₂m with H
  · have hnondeg := ellipseQuadForm_nondeg_of_distinct hu hv huv hdistinct
    have hlt :
        ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) *
            ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) <
          ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) *
            ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2) :=
      lt_of_le_of_ne (le_of_not_gt hgt) (fun h => hnondeg h.symm)
    let v' : ℝ × ℝ := (-v.1, -v.2)
    have hp1 : u.1 + v'.1 = u.1 - v.1 := by dsimp [v']; ring
    have hp2 : u.2 + v'.2 = u.2 - v.2 := by dsimp [v']; ring
    have hm1 : u.1 - v'.1 = u.1 + v.1 := by dsimp [v']; ring
    have hm2 : u.2 - v'.2 = u.2 + v.2 := by dsimp [v']; ring
    have hp_eq : (u.1 + v'.1, u.2 + v'.2) = (u.1 - v.1, u.2 - v.2) := Prod.ext hp1 hp2
    have hm_eq : (u.1 - v'.1, u.2 - v'.2) = (u.1 + v.1, u.2 + v.2) := Prod.ext hm1 hm2
    have hv' : (S.1 + v'.1, S.2 + v'.2) ∈
        quadEllipse S a₁ b₁ c₁ r₁ ∩ quadEllipse S a₂ b₂ c₂ r₂ :=
      ⟨(symm_mem_quadEllipse_iff S a₁ b₁ c₁ r₁ v).mpr hv.1,
        (symm_mem_quadEllipse_iff S a₂ b₂ c₂ r₂ v).mpr hv.2⟩
    have huv' : u.1 * v'.2 - u.2 * v'.1 ≠ 0 := by dsimp [v']; intro h; apply huv; linarith
    obtain ⟨K_max, K'_max, K_min, K'_min, sp_max, sp_min, h1, h2, h3, hax, hrest⟩ :=
      H hv' huv' (by rw [hp_eq]; exact hQ₁m) (by rw [hm_eq]; exact hQ₁p)
        (by rw [hp_eq]; exact hQ₂m) (by rw [hm_eq]; exact hQ₂p) (by rw [hp_eq, hm_eq]; exact hlt)
    refine ⟨K_max, K'_max, K_min, K'_min, sp_max, sp_min, h1, h2, h3, ?_, hrest⟩
    rcases hax with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ | ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    · exact Or.inr ⟨⟨t₁, by simpa only [hp1, hp2] using ht₁⟩,
        ⟨t₂, by simpa only [hm1, hm2] using ht₂⟩⟩
    · exact Or.inl ⟨⟨t₁, by simpa only [hm1, hm2] using ht₁⟩,
        ⟨t₂, by simpa only [hp1, hp2] using ht₂⟩⟩
  have hr₁_ne : r₁ ≠ 0 := sq_pos_iff.mp hr₁
  have hr₂_ne : r₂ ≠ 0 := sq_pos_iff.mp hr₂
  obtain ⟨hP1, hP2, hB1, hB2⟩ := intersection_parallelogram_quad hu hv
  have hsp_max_gt_1 : 1 < Real.sqrt ((r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2)) /
      (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2))) := by
    rw [← Real.sqrt_one]; refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [one_lt_div (mul_pos hr₂ hQ₁p)]
    have hid : 4 * (r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) -
        r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2)) =
        (4 * r₁ ^ 2) * ellipseQuadForm a₂ b₂ c₂ (u.1 + v.1, u.2 + v.2) -
        (4 * r₂ ^ 2) * ellipseQuadForm a₁ b₁ c₁ (u.1 + v.1, u.2 + v.2) := by ring
    rw [← hP1, ← hP2] at hid; linarith
  have hsp_min_lt_1 : Real.sqrt ((r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)) /
      (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2))) < 1 := by
    rw [← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt (le_of_lt (div_pos (mul_pos hr₁ hQ₂m) (mul_pos hr₂ hQ₁m))) ?_
    rw [div_lt_one (mul_pos hr₂ hQ₁m)]
    have hid : 4 * (r₂ ^ 2 * ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) -
        r₁ ^ 2 * ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2)) =
        (4 * r₂ ^ 2) * ellipseQuadForm a₁ b₁ c₁ (u.1 - v.1, u.2 - v.2) -
        (4 * r₁ ^ 2) * ellipseQuadForm a₂ b₂ c₂ (u.1 - v.1, u.2 - v.2) := by ring
    rw [← hP1, ← hP2] at hid; linarith
  obtain ⟨hsp_max_pos, hKmax_in, hK'max_in, hKmax_ne, hray_max⟩ :=
    quadEllipse_axis_points (S := S) (uv_plus_ne_zero_of_det huv) hr₁ hr₂ hQ₁p hQ₂p
  obtain ⟨hsp_min_pos, hKmin_in, hK'min_in, hKmin_ne, hray_min⟩ :=
    quadEllipse_axis_points (S := S) (uv_minus_ne_zero_of_det huv) hr₁ hr₂ hQ₁m hQ₂m
  obtain ⟨hdist_max, hK'max_inter, hK'max_ct, hopp_max_inter, hopp_max_ct⟩ :=
    scaleFactor_circumscribed_contact hu hv huv hdistinct
      hsp_max_pos hKmax_ne (Or.inl ⟨_, rfl⟩) hray_max hKmax_in hK'max_in
  obtain ⟨hdist_min, hK'min_inter, hK'min_ct, hopp_min_inter, hopp_min_ct⟩ :=
    scaleFactor_circumscribed_contact hu hv huv hdistinct
      hsp_min_pos hKmin_ne (Or.inr ⟨_, rfl⟩) hray_min hKmin_in hK'min_in
  obtain ⟨hmax_bd, hmin_bd⟩ :=
    quadEllipse_axis_bounds hr₁ hr₂ hB1 hB2 huv hQ₁p hQ₁m hQ₂p hQ₂m hgt
  exact ⟨_, _, _, _, _, _, hsp_max_gt_1, hsp_min_pos, hsp_min_lt_1,
    Or.inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hKmax_in, hK'max_in, hKmax_ne, hray_max, hdist_max,
    hK'max_inter, hK'max_ct, hopp_max_inter, hopp_max_ct, hmax_bd, hKmin_in, hK'min_in,
    hKmin_ne, hray_min, hdist_min, hK'min_inter, hK'min_ct, hopp_min_inter, hopp_min_ct, hmin_bd⟩

private theorem ellipseIPNS_distinct_quad {a₁ b₁ θ₁ a₂ b₂ θ₂ u₀ v₀ : ℝ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hne : ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ≠ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂)) :
    (1 ^ 2 * (Real.cos θ₁ ^ 2 / a₁ ^ 2 + Real.sin θ₁ ^ 2 / b₁ ^ 2),
      1 ^ 2 * (Real.cos θ₁ * Real.sin θ₁ * (1 / a₁ ^ 2 - 1 / b₁ ^ 2)),
      1 ^ 2 * (Real.sin θ₁ ^ 2 / a₁ ^ 2 + Real.cos θ₁ ^ 2 / b₁ ^ 2)) ≠
    (1 ^ 2 * (Real.cos θ₂ ^ 2 / a₂ ^ 2 + Real.sin θ₂ ^ 2 / b₂ ^ 2),
      1 ^ 2 * (Real.cos θ₂ * Real.sin θ₂ * (1 / a₂ ^ 2 - 1 / b₂ ^ 2)),
      1 ^ 2 * (Real.sin θ₂ ^ 2 / a₂ ^ 2 + Real.cos θ₂ ^ 2 / b₂ ^ 2)) := by
  intro heq; apply hne
  rw [ipnsSet_ellipseIPNS_eq_quadEllipse ha₁ hb₁ u₀ v₀ θ₁,
    ipnsSet_ellipseIPNS_eq_quadEllipse ha₂ hb₂ u₀ v₀ θ₂]
  have h1 := congrArg (fun t => t.1) heq
  have h2 := congrArg (fun t => t.2.1) heq
  have h3 := congrArg (fun t => t.2.2) heq
  simp only [one_pow, one_mul] at h1 h2 h3; rw [h1, h2, h3]

/-- **Remark 2 (GAC Scalor Corollary)** (`sws_plain.tex`, lines 809–811): For two distinct
origin-centered rotated ellipses `ellipseIPNS a₁ b₁ 0 0 θ₁` and `ellipseIPNS a₂ b₂ 0 0 θ₂`
($a_1, b_1, a_2, b_2 \neq 0$) intersecting at $\pm u, \pm v$ ($u_1 v_2 - u_2 v_1 \neq 0$),
conjugating `ellipseIPNS a₂ b₂ 0 0 θ₂` in `GAC` by `scalor SP` (`scaleConicVec SP`, $SP > 0$
along either midline ray $K' = SP \cdot K$) produces the contact ellipse
`ellipseIPNS (SP * a₂) (SP * b₂) 0 0 θ₂` touching `ellipseIPNS a₁ b₁ 0 0 θ₁` with first-order
contact at $\pm K'$ and scaling ratio $SP = |OK'| / |OK|$. -/
theorem scaleFactor_gacScalor_origin_ellipse {a₁ b₁ θ₁ a₂ b₂ θ₂ SP : ℝ}
    {u v K K' : ℝ × ℝ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hu : u ∈ ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁) ∩ ipnsSet (ellipseIPNS a₂ b₂ 0 0 θ₂))
    (hv : v ∈ ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁) ∩ ipnsSet (ellipseIPNS a₂ b₂ 0 0 θ₂))
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hne : ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁) ≠ ipnsSet (ellipseIPNS a₂ b₂ 0 0 θ₂))
    (hSP : 0 < SP) (hK_ne : K ≠ (0, 0))
    (hK_axis : (∃ t : ℝ, K = (t * (u.1 + v.1), t * (u.2 + v.2))) ∨
      (∃ t : ℝ, K = (t * (u.1 - v.1), t * (u.2 - v.2))))
    (hray : K' = (SP * K.1, SP * K.2))
    (hK : K ∈ ipnsSet (ellipseIPNS a₂ b₂ 0 0 θ₂))
    (hK' : K' ∈ ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁)) :
    let a₁' := Real.cos θ₁ ^ 2 / a₁ ^ 2 + Real.sin θ₁ ^ 2 / b₁ ^ 2
    let b₁' := Real.cos θ₁ * Real.sin θ₁ * (1 / a₁ ^ 2 - 1 / b₁ ^ 2)
    let c₁' := Real.sin θ₁ ^ 2 / a₁ ^ 2 + Real.cos θ₁ ^ 2 / b₁ ^ 2
    let a₂' := Real.cos θ₂ ^ 2 / a₂ ^ 2 + Real.sin θ₂ ^ 2 / b₂ ^ 2
    let b₂' := Real.cos θ₂ * Real.sin θ₂ * (1 / a₂ ^ 2 - 1 / b₂ ^ 2)
    let c₂' := Real.sin θ₂ ^ 2 / a₂ ^ 2 + Real.cos θ₂ ^ 2 / b₂ ^ 2
    versorConj (scalor SP) (ιGAC (ellipseIPNS a₂ b₂ 0 0 θ₂)) =
      ιGAC (scaleConicVec SP (ellipseIPNS a₂ b₂ 0 0 θ₂)) ∧
    ipnsSet (scaleConicVec SP (ellipseIPNS a₂ b₂ 0 0 θ₂)) =
      ipnsSet (ellipseIPNS (SP * a₂) (SP * b₂) 0 0 θ₂) ∧
    euclidDist (0, 0) K' / euclidDist (0, 0) K = SP ∧
    K' ∈ ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁) ∩
      ipnsSet (ellipseIPNS (SP * a₂) (SP * b₂) 0 0 θ₂) ∧
    (-K'.1, -K'.2) ∈ ipnsSet (ellipseIPNS a₁ b₁ 0 0 θ₁) ∩
      ipnsSet (ellipseIPNS (SP * a₂) (SP * b₂) 0 0 θ₂) ∧
    IsFirstOrderContactPoint (0, 0) a₁' b₁' c₁' a₂' b₂' c₂' K' ∧
    IsFirstOrderContactPoint (0, 0) a₁' b₁' c₁' a₂' b₂' c₂' (-K'.1, -K'.2) := by
  dsimp only
  have hE1 := ipnsSet_ellipseIPNS_eq_quadEllipse ha₁ hb₁ 0 0 θ₁
  have hE2 := ipnsSet_ellipseIPNS_eq_quadEllipse ha₂ hb₂ 0 0 θ₂
  have hE2' := ipnsSet_ellipseIPNS_scaled_eq_quadEllipse ha₂ hb₂ (ne_of_gt hSP) 0 0 θ₂
  rw [hE1, hE2] at hu hv; rw [hE1] at hK'; rw [hE2] at hK
  obtain ⟨hdist, hK'_int, hK'_ct, hopp_int, hopp_ct⟩ :=
    scaleFactor_circumscribed_contact
      (by simpa only [zero_add] using hu) (by simpa only [zero_add] using hv) huv
      (ellipseIPNS_distinct_quad ha₁ hb₁ ha₂ hb₂ hne)
      hSP hK_ne (by simpa only [zero_add] using hK_axis) (by simp [hray]) hK hK'
  have hopp_eq : (2 * (0 : ℝ) - K'.1, 2 * (0 : ℝ) - K'.2) = (-K'.1, -K'.2) := by
    ext <;> dsimp <;> ring
  exact ⟨versorConj_scalor_ιGAC hSP _, ipnsSet_scaleConicVec_ellipseIPNS_origin hSP ha₂ hb₂ θ₂,
    hdist, by simpa [hE1, hE2', mul_one] using hK'_int,
    by simpa [hE1, hE2', mul_one, hopp_eq] using hopp_int,
    hK'_ct, by simpa [hopp_eq] using hopp_ct⟩

/-- **Circumscribed and Inscribed Contact Ellipses for `ellipseIPNS`** (`sws_plain.tex`,
lines 783, 801–811): For any two distinct co-centric rotated ellipses `ellipseIPNS a₁ b₁ u₀ v₀ θ₁`
and `ellipseIPNS a₂ b₂ u₀ v₀ θ₂` ($a_1, b_1, a_2, b_2 \neq 0$) intersecting at
$(u_0, v_0) \pm u, (u_0, v_0) \pm v$ ($u_1 v_2 - u_2 v_1 \neq 0$), positivity of the quadratic
forms holds automatically, yielding `sp_max > 1` (`ellipseIPNS (sp_max * a₂) (sp_max * b₂)`
circumscribing $E_1$) and `0 < sp_min < 1` (`ellipseIPNS (sp_min * a₂) (sp_min * b₂)` inscribed in
$E_1$), with `K_max, K_min ∈ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂)` on the two parallelogram
midlines and `K'_max, K'_min` on the corresponding rays from `(u₀, v₀)`. -/
theorem coCentric_ellipseIPNS_circumscribed_and_inscribed
    {a₁ b₁ θ₁ a₂ b₂ θ₂ u₀ v₀ : ℝ} {u v : ℝ × ℝ}
    (ha₁ : a₁ ≠ 0) (hb₁ : b₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hb₂ : b₂ ≠ 0)
    (hu : (u₀ + u.1, v₀ + u.2) ∈
      ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂))
    (hv : (u₀ + v.1, v₀ + v.2) ∈
      ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂))
    (huv : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (hne : ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ≠ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂)) :
    let a₁' := Real.cos θ₁ ^ 2 / a₁ ^ 2 + Real.sin θ₁ ^ 2 / b₁ ^ 2
    let b₁' := Real.cos θ₁ * Real.sin θ₁ * (1 / a₁ ^ 2 - 1 / b₁ ^ 2)
    let c₁' := Real.sin θ₁ ^ 2 / a₁ ^ 2 + Real.cos θ₁ ^ 2 / b₁ ^ 2
    let a₂' := Real.cos θ₂ ^ 2 / a₂ ^ 2 + Real.sin θ₂ ^ 2 / b₂ ^ 2
    let b₂' := Real.cos θ₂ * Real.sin θ₂ * (1 / a₂ ^ 2 - 1 / b₂ ^ 2)
    let c₂' := Real.sin θ₂ ^ 2 / a₂ ^ 2 + Real.cos θ₂ ^ 2 / b₂ ^ 2
    ∃ K_max K'_max K_min K'_min : ℝ × ℝ, ∃ sp_max sp_min : ℝ,
      1 < sp_max ∧ 0 < sp_min ∧ sp_min < 1 ∧
      (((∃ t : ℝ, K_max = (u₀ + t * (u.1 + v.1), v₀ + t * (u.2 + v.2))) ∧
          (∃ t : ℝ, K_min = (u₀ + t * (u.1 - v.1), v₀ + t * (u.2 - v.2)))) ∨
        ((∃ t : ℝ, K_max = (u₀ + t * (u.1 - v.1), v₀ + t * (u.2 - v.2))) ∧
          (∃ t : ℝ, K_min = (u₀ + t * (u.1 + v.1), v₀ + t * (u.2 + v.2))))) ∧
      K_max ∈ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂) ∧
      K'_max ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∧
      K_max ≠ (u₀, v₀) ∧
      (K'_max.1 - u₀, K'_max.2 - v₀) =
        (sp_max * (K_max.1 - u₀), sp_max * (K_max.2 - v₀)) ∧
      euclidDist (u₀, v₀) K'_max / euclidDist (u₀, v₀) K_max = sp_max ∧
      K'_max ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩
        ipnsSet (ellipseIPNS (sp_max * a₂) (sp_max * b₂) u₀ v₀ θ₂) ∧
      IsFirstOrderContactPoint (u₀, v₀) a₁' b₁' c₁' a₂' b₂' c₂' K'_max ∧
      (2 * u₀ - K'_max.1, 2 * v₀ - K'_max.2) ∈
        ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩
          ipnsSet (ellipseIPNS (sp_max * a₂) (sp_max * b₂) u₀ v₀ θ₂) ∧
      IsFirstOrderContactPoint (u₀, v₀) a₁' b₁' c₁' a₂' b₂' c₂'
        (2 * u₀ - K'_max.1, 2 * v₀ - K'_max.2) ∧
      (∀ p ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁),
        ellipseQuadForm a₂' b₂' c₂' (p.1 - u₀, p.2 - v₀) ≤ sp_max ^ 2 ∧
        (ellipseQuadForm a₂' b₂' c₂' (p.1 - u₀, p.2 - v₀) = sp_max ^ 2 ↔
          p = K'_max ∨ p = (2 * u₀ - K'_max.1, 2 * v₀ - K'_max.2))) ∧
      K_min ∈ ipnsSet (ellipseIPNS a₂ b₂ u₀ v₀ θ₂) ∧
      K'_min ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∧
      K_min ≠ (u₀, v₀) ∧
      (K'_min.1 - u₀, K'_min.2 - v₀) =
        (sp_min * (K_min.1 - u₀), sp_min * (K_min.2 - v₀)) ∧
      euclidDist (u₀, v₀) K'_min / euclidDist (u₀, v₀) K_min = sp_min ∧
      K'_min ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩
        ipnsSet (ellipseIPNS (sp_min * a₂) (sp_min * b₂) u₀ v₀ θ₂) ∧
      IsFirstOrderContactPoint (u₀, v₀) a₁' b₁' c₁' a₂' b₂' c₂' K'_min ∧
      (2 * u₀ - K'_min.1, 2 * v₀ - K'_min.2) ∈
        ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁) ∩
          ipnsSet (ellipseIPNS (sp_min * a₂) (sp_min * b₂) u₀ v₀ θ₂) ∧
      IsFirstOrderContactPoint (u₀, v₀) a₁' b₁' c₁' a₂' b₂' c₂'
        (2 * u₀ - K'_min.1, 2 * v₀ - K'_min.2) ∧
      (∀ p ∈ ipnsSet (ellipseIPNS a₁ b₁ u₀ v₀ θ₁),
        sp_min ^ 2 ≤ ellipseQuadForm a₂' b₂' c₂' (p.1 - u₀, p.2 - v₀) ∧
        (ellipseQuadForm a₂' b₂' c₂' (p.1 - u₀, p.2 - v₀) = sp_min ^ 2 ↔
          p = K'_min ∨ p = (2 * u₀ - K'_min.1, 2 * v₀ - K'_min.2))) := by
  dsimp only
  have hE1 := ipnsSet_ellipseIPNS_eq_quadEllipse ha₁ hb₁ u₀ v₀ θ₁
  have hE2 := ipnsSet_ellipseIPNS_eq_quadEllipse ha₂ hb₂ u₀ v₀ θ₂
  have hp_ne : (u.1 + v.1, u.2 + v.2) ≠ (0, 0) := fun h => by
    rcases uv_plus_ne_zero_of_det huv with h1 | h2
    · exact h1 (congrArg Prod.fst h)
    · exact h2 (congrArg Prod.snd h)
  have hm_ne : (u.1 - v.1, u.2 - v.2) ≠ (0, 0) := fun h => by
    rcases uv_minus_ne_zero_of_det huv with h1 | h2
    · exact h1 (congrArg Prod.fst h)
    · exact h2 (congrArg Prod.snd h)
  rw [hE1, hE2] at hu hv
  obtain ⟨K_max, K'_max, K_min, K'_min, sp_max, sp_min, hsp_max, hsp_min_pos, hsp_min_lt, haxes,
      hKmax_in, hK'max_in, hKmax_ne, hray_max, hdist_max, hK'max_int, hK'max_ct,
      hopp_max_int, hopp_max_ct, hbd_max,
      hKmin_in, hK'min_in, hKmin_ne, hray_min, hdist_min, hK'min_int, hK'min_ct,
      hopp_min_int, hopp_min_ct, hbd_min⟩ :=
    coCentric_circumscribed_and_inscribed (r₁ := 1) (r₂ := 1) (by norm_num) (by norm_num) hu hv huv
      (ellipseIPNS_distinct_quad ha₁ hb₁ ha₂ hb₂ hne)
      (ellipseQuadForm_ellipseIPNS_pos ha₁ hb₁ θ₁ hp_ne)
      (ellipseQuadForm_ellipseIPNS_pos ha₁ hb₁ θ₁ hm_ne)
      (ellipseQuadForm_ellipseIPNS_pos ha₂ hb₂ θ₂ hp_ne)
      (ellipseQuadForm_ellipseIPNS_pos ha₂ hb₂ θ₂ hm_ne)
  have hE2max := ipnsSet_ellipseIPNS_scaled_eq_quadEllipse ha₂ hb₂
    (ne_of_gt (by linarith : 0 < sp_max)) u₀ v₀ θ₂
  have hE2min := ipnsSet_ellipseIPNS_scaled_eq_quadEllipse ha₂ hb₂ (ne_of_gt hsp_min_pos) u₀ v₀ θ₂
  refine ⟨K_max, K'_max, K_min, K'_min, sp_max, sp_min, hsp_max, hsp_min_pos, hsp_min_lt,
    haxes, hE2 ▸ hKmax_in, hE1 ▸ hK'max_in, hKmax_ne, hray_max, hdist_max,
    by simpa [hE1, hE2max, mul_one] using hK'max_int, hK'max_ct,
    by simpa [hE1, hE2max, mul_one] using hopp_max_int, hopp_max_ct,
    fun p hp => by simpa [mul_one] using hbd_max p (hE1 ▸ hp),
    hE2 ▸ hKmin_in, hE1 ▸ hK'min_in, hKmin_ne, hray_min, hdist_min,
    by simpa [hE1, hE2min, mul_one] using hK'min_int, hK'min_ct,
    by simpa [hE1, hE2min, mul_one] using hopp_min_int, hopp_min_ct,
    fun p hp => by simpa [mul_one] using hbd_min p (hE1 ▸ hp)⟩

end Papers.arxiv_2103_13803

end
