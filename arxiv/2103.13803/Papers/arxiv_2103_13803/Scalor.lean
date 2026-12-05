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

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Papers.arxiv_2103_13803.Defs

/-!
# GAC Wedge Product, Versor Conjugation, and Proposition 1 (Isotropic Scalor)

This module formalizes Section 2's outer (wedge) product of 1-vectors in Geometric Algebra for
Conics (`GAC`), versor conjugation (`\eqref{ts}`, line 277), Proposition 1 (``,
lines 438–448), and the action of the GAC scalor on embedded planar points and origin-centered
conics/ellipses (Section 3 Remark 2, lines 809–811, and Section 5 Step 3, line 905) from Anna
Derevianko and Petr Vašík, *"Solver-free optimal control for Linear Dynamical Switched System by
means of Geometric Algebra"* (`arXiv:2103.13803v1`):

* The wedge product `gacWedge u v` of 1-vectors $u, v \in \mathbb{R}^{5,3}$ inside
  `GAC := CliffordAlgebra gacQuadraticForm`, its alternation/skew-symmetry, and the fundamental
  geometric product decomposition $u v = u \cdot v + u \wedge v$ (`ιGAC_mul_ιGAC`).
* The three Witt-pair scaling bivectors $B_+ = \bar{n}_+ \wedge n_+$,
  $B_- = \bar{n}_- \wedge n_-$, and $B_\times = \bar{n}_\times \wedge n_\times$, satisfying
  $B_i^2 = 1$, $\tilde{B}_i = -B_i$, $B_i \bar{n}_i = -\bar{n}_i = -\bar{n}_i B_i$,
  $B_i n_i = n_i = -n_i B_i$, and pairwise commutativity.
* Versor conjugation $x \mapsto R x \tilde{R}$ (`versorConj`, `\eqref{ts}`, line 277) and the
  three factor scalors $S_+, S_-, S_\times$ whose product is the full GAC scalor
  $S(\alpha) = S_+(\alpha) S_-(\alpha) S_\times(\alpha)$ (`scalor`, Proposition 1,
  ``, lines 438–446).
* Unit-versor normalization $S(\alpha)\tilde{S}(\alpha) = \tilde{S}(\alpha)S(\alpha) = 1$ for
  $\alpha > 0$, action on all eight GAC basis 1-vectors ($\bar{n}_i \mapsto \alpha^{-1}\bar{n}_i$,
  $n_i \mapsto \alpha n_i$, $e_1 \mapsto e_1$, $e_2 \mapsto e_2$), and the conformal cone scaling
  identity $S(\alpha)\mathcal{C}(x, y)\tilde{S}(\alpha) = \alpha^{-1}\mathcal{C}(\alpha x,
  \alpha y)$ (`versorConj_scalor_gacEmbed`).
* Action of `scalor α` on 1-vector IPNS conics (`scaleConicVec`, `scaleConicVec_one_left`,
  `scaleConicVec_comp`, `versorConj_scalor_ιGAC`), group law (`scalor_one`, `scalor_mul`), and
  general/origin-centered ellipses (`ipnsSet_scaleConicVec_ellipseIPNS`,
  `ipnsSet_scaleConicVec_ellipseIPNS_origin`, `scaleConicVec_conicIPNS_origin_eq`, Remark 2,
  lines 809–811).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_13803

/-! ## 1. Wedge Product of 1-Vectors in `GAC` -/

/-- The outer (wedge) product $u \wedge v = \frac{1}{2}(u v - v u)$ of two 1-vectors
$u, v \in \mathbb{R}^{5,3}$ in the Clifford algebra `GAC` ($\mathbb{G}_{5,3}$, `sws_plain.tex`,
lines 280–286). -/
def gacWedge (u v : ConicSpace) : GAC :=
  (1 / 2 : ℝ) • (ιGAC u * ιGAC v - ιGAC v * ιGAC u)

theorem gacWedge_def (u v : ConicSpace) :
    gacWedge u v = (1 / 2 : ℝ) • (ιGAC u * ιGAC v - ιGAC v * ιGAC u) := by rfl

/-- The wedge product of a 1-vector with itself vanishes: $u \wedge u = 0$. -/
@[simp]
theorem gacWedge_self (u : ConicSpace) : gacWedge u u = 0 := by
  simp [gacWedge]

/-- The wedge product of 1-vectors is antisymmetric: $u \wedge v = -(v \wedge u)$. -/
theorem gacWedge_anticomm (u v : ConicSpace) : gacWedge u v = -gacWedge v u := by
  rw [gacWedge_def, gacWedge_def, ← smul_neg, neg_sub]

/-- Symmetrized Clifford product of two 1-vectors in `GAC`:
$u v + v u = 2(u \cdot v)$. -/
theorem ιGAC_mul_add_swap (u v : ConicSpace) :
    ιGAC u * ιGAC v + ιGAC v * ιGAC u = algebraMap ℝ GAC (2 * gacInner u v) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, gacQuadraticForm_polar]

/-- Fundamental geometric product decomposition for 1-vectors in `GAC`:
$u v = u \cdot v + u \wedge v$. -/
theorem ιGAC_mul_ιGAC (u v : ConicSpace) :
    ιGAC u * ιGAC v = algebraMap ℝ GAC (gacInner u v) + gacWedge u v := by
  have hhalf :
      algebraMap ℝ GAC (gacInner u v) =
        (1 / 2 : ℝ) • (ιGAC u * ιGAC v + ιGAC v * ιGAC u) := by
    rw [ιGAC_mul_add_swap, Algebra.smul_def, ← map_mul]
    congr 1
    ring
  rw [hhalf, gacWedge_def, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (ιGAC u * ιGAC v),
    smul_smul]
  norm_num

/-- The wedge product of two 1-vectors equals their Clifford product minus their scalar inner
product: $u \wedge v = u v - (u \cdot v)$. -/
theorem gacWedge_eq_mul_sub_inner (u v : ConicSpace) :
    gacWedge u v = ιGAC u * ιGAC v - algebraMap ℝ GAC (gacInner u v) := by
  rw [ιGAC_mul_ιGAC, add_sub_cancel_left]

/-- For orthogonal 1-vectors ($u \cdot v = 0$), the wedge product coincides with the geometric
product: $u \wedge v = u v$. -/
theorem gacWedge_of_isOrtho {u v : ConicSpace} (h : gacInner u v = 0) :
    gacWedge u v = ιGAC u * ιGAC v := by
  rw [gacWedge_eq_mul_sub_inner, h, map_zero, sub_zero]

/-- Reversion of a 2-blade $u \wedge v$ negates it:
$\widetilde{u \wedge v} = -(u \wedge v) = v \wedge u$. -/
@[simp]
theorem reverse_gacWedge (u v : ConicSpace) :
    CliffordAlgebra.reverse (gacWedge u v) = -gacWedge u v := by
  rw [gacWedge_def, map_smul, map_sub, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, CliffordAlgebra.reverse_ι,
    ← smul_neg, neg_sub]

/-! ## 2. Witt-Pair Scaling Bivectors $B_+, B_-, B_\times$ -/

/-- General Witt-pair identity: if $u \cdot v = -1$, then $u \wedge v = u v + 1$. -/
theorem wittBivector_eq_mul_add_one {u v : ConicSpace} (huv : gacInner u v = -1) :
    gacWedge u v = ιGAC u * ιGAC v + 1 := by
  rw [gacWedge_eq_mul_sub_inner, huv, map_neg, map_one, sub_neg_eq_add]

/-- General Witt-pair identity: if $u \cdot v = -1$, then $v u = -2 - u v$. -/
theorem wittPair_mul_swap {u v : ConicSpace} (huv : gacInner u v = -1) :
    ιGAC v * ιGAC u = -2 - ιGAC u * ιGAC v := by
  have h := ιGAC_mul_add_swap u v
  rw [huv] at h
  have h2 : algebraMap ℝ GAC (2 * (-1 : ℝ)) = (-2 : GAC) := by
    rw [show (2 * (-1 : ℝ)) = -2 by norm_num, map_neg, map_ofNat]
  rw [h2] at h
  calc
    ιGAC v * ιGAC u = (ιGAC u * ιGAC v + ιGAC v * ιGAC u) - ιGAC u * ιGAC v := by abel
    _ = -2 - ιGAC u * ιGAC v := by rw [h]

/-- General Witt-pair identity: if $u \cdot v = -1$, then $u \wedge v = -1 - v u$. -/
private theorem wittBivector_eq_neg_one_sub_swap {u v : ConicSpace} (huv : gacInner u v = -1) :
    gacWedge u v = -1 - ιGAC v * ιGAC u := by
  rw [wittBivector_eq_mul_add_one huv, wittPair_mul_swap huv,
    show (-2 : GAC) = -1 - 1 by norm_num]
  abel

/-- For a null Witt pair ($u^2 = 0$, $u \cdot v = -1$), left multiplication of $u$ by $u \wedge v$
satisfies $(u \wedge v) u = -u$. -/
theorem wittBivector_mul_left {u v : ConicSpace} (hu : gacInner u u = 0)
    (huv : gacInner u v = -1) :
    gacWedge u v * ιGAC u = -ιGAC u := by
  have hu_sq : ιGAC u * ιGAC u = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, hu, map_zero]
  rw [wittBivector_eq_neg_one_sub_swap huv, sub_mul, neg_one_mul, mul_assoc, hu_sq, mul_zero,
    sub_zero]

/-- For a null Witt pair ($u^2 = 0$, $u \cdot v = -1$), right multiplication of $u$ by $u \wedge v$
satisfies $u (u \wedge v) = u$. -/
theorem mul_wittBivector_left {u v : ConicSpace} (hu : gacInner u u = 0)
    (huv : gacInner u v = -1) :
    ιGAC u * gacWedge u v = ιGAC u := by
  have hu_sq : ιGAC u * ιGAC u = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, hu, map_zero]
  rw [wittBivector_eq_mul_add_one huv, mul_add, ← mul_assoc, hu_sq, zero_mul, zero_add, mul_one]

/-- For a null Witt pair ($v^2 = 0$, $u \cdot v = -1$), left multiplication of $v$ by $u \wedge v$
satisfies $(u \wedge v) v = v$. -/
theorem wittBivector_mul_right {u v : ConicSpace} (hv : gacInner v v = 0)
    (huv : gacInner u v = -1) :
    gacWedge u v * ιGAC v = ιGAC v := by
  have hv_sq : ιGAC v * ιGAC v = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, hv, map_zero]
  rw [wittBivector_eq_mul_add_one huv, add_mul, mul_assoc, hv_sq, mul_zero, zero_add, one_mul]

/-- For a null Witt pair ($v^2 = 0$, $u \cdot v = -1$), right multiplication of $v$ by $u \wedge v$
satisfies $v (u \wedge v) = -v$. -/
theorem mul_wittBivector_right {u v : ConicSpace} (hv : gacInner v v = 0)
    (huv : gacInner u v = -1) :
    ιGAC v * gacWedge u v = -ιGAC v := by
  have hv_sq : ιGAC v * ιGAC v = 0 := by
    rw [CliffordAlgebra.ι_sq_scalar, gacQuadraticForm_apply, hv, map_zero]
  rw [wittBivector_eq_neg_one_sub_swap huv, mul_sub, mul_neg_one, ← mul_assoc, hv_sq, zero_mul,
    sub_zero]

/-- For any null Witt pair ($u^2 = 0$, $u \cdot v = -1$), the bivector $B = u \wedge v$ squares to
unity: $B^2 = 1$. -/
theorem wittBivector_sq {u v : ConicSpace} (hu : gacInner u u = 0) (huv : gacInner u v = -1) :
    gacWedge u v * gacWedge u v = 1 := by
  calc
    gacWedge u v * gacWedge u v
      = gacWedge u v * (ιGAC u * ιGAC v + 1) := by rw [← wittBivector_eq_mul_add_one huv]
    _ = (gacWedge u v * ιGAC u) * ιGAC v + gacWedge u v := by
      rw [mul_add, mul_assoc, mul_one]
    _ = -(ιGAC u * ιGAC v) + (ιGAC u * ιGAC v + 1) := by
      rw [wittBivector_mul_left hu huv, neg_mul, wittBivector_eq_mul_add_one huv]
    _ = 1 := by abel

/-- Orthogonal 1-vectors anticommute in `GAC`: if $u \cdot w = 0$, then $u w = -w u$. -/
theorem ιGAC_mul_eq_neg_mul_of_isOrtho {u w : ConicSpace} (h : gacInner u w = 0) :
    ιGAC u * ιGAC w = -(ιGAC w * ιGAC u) := by
  have hsum := ιGAC_mul_add_swap u w
  rw [h, mul_zero, map_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Any 1-vector $w$ orthogonal to both $u$ and $v$ commutes with the 2-blade $u \wedge v$. -/
theorem commute_gacWedge_ιGAC_of_isOrtho {u v w : ConicSpace}
    (huw : gacInner u w = 0) (hvw : gacInner v w = 0) :
    Commute (gacWedge u v) (ιGAC w) := by
  have h1 : (ιGAC u * ιGAC v) * ιGAC w = ιGAC w * (ιGAC u * ιGAC v) := by
    calc
      (ιGAC u * ιGAC v) * ιGAC w = ιGAC u * (ιGAC v * ιGAC w) := mul_assoc _ _ _
      _ = ιGAC u * -(ιGAC w * ιGAC v) := by rw [ιGAC_mul_eq_neg_mul_of_isOrtho hvw]
      _ = -((ιGAC u * ιGAC w) * ιGAC v) := by rw [mul_neg, ← mul_assoc]
      _ = -(-(ιGAC w * ιGAC u) * ιGAC v) := by rw [ιGAC_mul_eq_neg_mul_of_isOrtho huw]
      _ = ιGAC w * (ιGAC u * ιGAC v) := by rw [neg_mul, neg_neg, mul_assoc]
  have h2 : (ιGAC v * ιGAC u) * ιGAC w = ιGAC w * (ιGAC v * ιGAC u) := by
    calc
      (ιGAC v * ιGAC u) * ιGAC w = ιGAC v * (ιGAC u * ιGAC w) := mul_assoc _ _ _
      _ = ιGAC v * -(ιGAC w * ιGAC u) := by rw [ιGAC_mul_eq_neg_mul_of_isOrtho huw]
      _ = -((ιGAC v * ιGAC w) * ιGAC u) := by rw [mul_neg, ← mul_assoc]
      _ = -(-(ιGAC w * ιGAC v) * ιGAC u) := by rw [ιGAC_mul_eq_neg_mul_of_isOrtho hvw]
      _ = ιGAC w * (ιGAC v * ιGAC u) := by rw [neg_mul, neg_neg, mul_assoc]
  rw [gacWedge_def]
  exact (Commute.sub_left h1 h2).smul_left (1 / 2 : ℝ)

/-- Two 2-blades $u_1 \wedge v_1$ and $u_2 \wedge v_2$ supported on mutually orthogonal pairs of
1-vectors commute. -/
theorem commute_gacWedge_gacWedge_of_isOrtho {u₁ v₁ u₂ v₂ : ConicSpace}
    (h11 : gacInner u₁ u₂ = 0) (h12 : gacInner u₁ v₂ = 0)
    (h21 : gacInner v₁ u₂ = 0) (h22 : gacInner v₁ v₂ = 0) :
    Commute (gacWedge u₁ v₁) (gacWedge u₂ v₂) := by
  have hu₂ : Commute (gacWedge u₁ v₁) (ιGAC u₂) := commute_gacWedge_ιGAC_of_isOrtho h11 h21
  have hv₂ : Commute (gacWedge u₁ v₁) (ιGAC v₂) := commute_gacWedge_ιGAC_of_isOrtho h12 h22
  rw [gacWedge_def u₂ v₂]
  exact ((hu₂.mul_right hv₂).sub_right (hv₂.mul_right hu₂)).smul_right (1 / 2 : ℝ)

/-- The first Witt-pair scaling bivector $B_+ = \bar{n}_+ \wedge n_+$ (`Proposition 1`,
line 442). -/
def bivectorPlus : GAC := gacWedge nBarPlus nPlus

/-- The second Witt-pair scaling bivector $B_- = \bar{n}_- \wedge n_-$ (`Proposition 1`,
line 443). -/
def bivectorMinus : GAC := gacWedge nBarMinus nMinus

/-- The third Witt-pair scaling bivector $B_\times = \bar{n}_\times \wedge n_\times$
(`Proposition 1`, line 444). -/
def bivectorCross : GAC := gacWedge nBarCross nCross

theorem bivectorPlus_def : bivectorPlus = gacWedge nBarPlus nPlus := by rfl
theorem bivectorMinus_def : bivectorMinus = gacWedge nBarMinus nMinus := by rfl
theorem bivectorCross_def : bivectorCross = gacWedge nBarCross nCross := by rfl

@[simp]
theorem bivectorPlus_sq : bivectorPlus * bivectorPlus = 1 :=
  wittBivector_sq gacInner_nBarPlus_self gacInner_nBarPlus_nPlus

@[simp]
theorem bivectorMinus_sq : bivectorMinus * bivectorMinus = 1 :=
  wittBivector_sq gacInner_nBarMinus_self gacInner_nBarMinus_nMinus

@[simp]
theorem bivectorCross_sq : bivectorCross * bivectorCross = 1 :=
  wittBivector_sq gacInner_nBarCross_self gacInner_nBarCross_nCross

@[simp]
theorem reverse_bivectorPlus : CliffordAlgebra.reverse bivectorPlus = -bivectorPlus :=
  reverse_gacWedge nBarPlus nPlus

@[simp]
theorem reverse_bivectorMinus : CliffordAlgebra.reverse bivectorMinus = -bivectorMinus :=
  reverse_gacWedge nBarMinus nMinus

@[simp]
theorem reverse_bivectorCross : CliffordAlgebra.reverse bivectorCross = -bivectorCross :=
  reverse_gacWedge nBarCross nCross

theorem commute_bivectorPlus_bivectorMinus : Commute bivectorPlus bivectorMinus :=
  commute_gacWedge_gacWedge_of_isOrtho
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)

theorem commute_bivectorPlus_bivectorCross : Commute bivectorPlus bivectorCross :=
  commute_gacWedge_gacWedge_of_isOrtho
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)

theorem commute_bivectorMinus_bivectorCross : Commute bivectorMinus bivectorCross :=
  commute_gacWedge_gacWedge_of_isOrtho
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)
    (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)

/-! ## 3. Versor Conjugation (`\eqref{ts}`, line 277) and Proposition 1 (``) -/

/-- **Equation (4)** (`\eqref{ts}`, `sws_plain.tex`, line 277): Versor conjugation
$x \mapsto R x \tilde{R}$ in `GAC`. -/
def versorConj (R x : GAC) : GAC :=
  R * x * CliffordAlgebra.reverse R

theorem versorConj_def (R x : GAC) :
    versorConj R x = R * x * CliffordAlgebra.reverse R := by rfl

@[simp]
theorem versorConj_zero (R : GAC) : versorConj R 0 = 0 := by
  simp [versorConj]

theorem versorConj_add (R x y : GAC) :
    versorConj R (x + y) = versorConj R x + versorConj R y := by
  simp [versorConj, mul_add, add_mul]

theorem versorConj_sub (R x y : GAC) :
    versorConj R (x - y) = versorConj R x - versorConj R y := by
  simp [versorConj, mul_sub, sub_mul]

theorem versorConj_smul (R : GAC) (c : ℝ) (x : GAC) :
    versorConj R (c • x) = c • versorConj R x := by
  simp [versorConj]

/-- Versor conjugation is a multiplicative action:
$(R_1 R_2) x \widetilde{R_1 R_2} = R_1 (R_2 x \tilde{R}_2) \tilde{R}_1$. -/
theorem versorConj_mul (R₁ R₂ x : GAC) :
    versorConj (R₁ * R₂) x = versorConj R₁ (versorConj R₂ x) := by
  simp only [versorConj, CliffordAlgebra.reverse.map_mul, mul_assoc]

/-- First factor scalor $S_+(\alpha) = \frac{\alpha + 1}{2\sqrt{\alpha}}
  + \frac{\alpha - 1}{2\sqrt{\alpha}} \bar{n}_+ \wedge n_+$ (`Proposition 1`, ``,
`sws_plain.tex`, line 442). -/
def scalorPlus (α : ℝ) : GAC :=
  algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
    ((α - 1) / (2 * Real.sqrt α)) • bivectorPlus

/-- Second factor scalor $S_-(\alpha) = \frac{\alpha + 1}{2\sqrt{\alpha}}
  + \frac{\alpha - 1}{2\sqrt{\alpha}} \bar{n}_- \wedge n_-$ (`Proposition 1`, ``,
`sws_plain.tex`, line 443). -/
def scalorMinus (α : ℝ) : GAC :=
  algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
    ((α - 1) / (2 * Real.sqrt α)) • bivectorMinus

/-- Third factor scalor $S_\times(\alpha) = \frac{\alpha + 1}{2\sqrt{\alpha}}
  + \frac{\alpha - 1}{2\sqrt{\alpha}} \bar{n}_\times \wedge n_\times$ (`Proposition 1`,
``, `sws_plain.tex`, line 444). -/
def scalorCross (α : ℝ) : GAC :=
  algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
    ((α - 1) / (2 * Real.sqrt α)) • bivectorCross

/-- **Proposition 1** (``, `sws_plain.tex`, lines 438–446): The full GAC scalor for
isotropic scaling by $\alpha \in \mathbb{R}^+$ is $S(\alpha) = S_+(\alpha) S_-(\alpha)
S_\times(\alpha)$. -/
def scalor (α : ℝ) : GAC :=
  scalorPlus α * scalorMinus α * scalorCross α

theorem scalorPlus_def (α : ℝ) :
    scalorPlus α =
      algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
        ((α - 1) / (2 * Real.sqrt α)) • bivectorPlus := by rfl

theorem scalorMinus_def (α : ℝ) :
    scalorMinus α =
      algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
        ((α - 1) / (2 * Real.sqrt α)) • bivectorMinus := by rfl

theorem scalorCross_def (α : ℝ) :
    scalorCross α =
      algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) +
        ((α - 1) / (2 * Real.sqrt α)) • bivectorCross := by rfl

theorem scalor_def (α : ℝ) :
    scalor α = scalorPlus α * scalorMinus α * scalorCross α := by rfl

/-- Reversion of the full scalor reverses the factor order (`sws_plain.tex`, line 905):
$\tilde{S} = \tilde{S}_\times \tilde{S}_- \tilde{S}_+$. -/
theorem reverse_scalor (α : ℝ) :
    CliffordAlgebra.reverse (scalor α) =
      CliffordAlgebra.reverse (scalorCross α) *
        CliffordAlgebra.reverse (scalorMinus α) *
        CliffordAlgebra.reverse (scalorPlus α) := by
  simp only [scalor, CliffordAlgebra.reverse.map_mul, mul_assoc]

/-! ### General Witt-Bivector Factor Scalor Lemmas -/

private theorem scalor_coeff_sq_sub_sq {α : ℝ} (hα : 0 < α) :
    ((α + 1) / (2 * Real.sqrt α)) ^ 2 - ((α - 1) / (2 * Real.sqrt α)) ^ 2 = 1 := by
  have hsqrt : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  calc
    ((α + 1) / (2 * Real.sqrt α)) ^ 2 - ((α - 1) / (2 * Real.sqrt α)) ^ 2
      = ((α + 1) ^ 2 - (α - 1) ^ 2) / (4 * Real.sqrt α ^ 2) := by ring
    _ = (4 * α) / (4 * α) := by rw [hsq]; ring
    _ = 1 := div_self (by linarith)

private theorem scalor_coeff_sub_sq {α : ℝ} (hα : 0 < α) :
    ((α + 1) / (2 * Real.sqrt α) - (α - 1) / (2 * Real.sqrt α)) ^ 2 = α⁻¹ := by
  have hsqrt : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hsub : (α + 1) / (2 * Real.sqrt α) - (α - 1) / (2 * Real.sqrt α) = 1 / Real.sqrt α := by
    field_simp [hsqrt]
    ring
  rw [hsub, div_pow, one_pow, hsq, one_div]

private theorem scalor_coeff_add_sq {α : ℝ} (hα : 0 < α) :
    ((α + 1) / (2 * Real.sqrt α) + (α - 1) / (2 * Real.sqrt α)) ^ 2 = α := by
  have hsqrt : Real.sqrt α ≠ 0 := Real.sqrt_ne_zero'.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt (le_of_lt hα)
  have hadd :
      (α + 1) / (2 * Real.sqrt α) + (α - 1) / (2 * Real.sqrt α) = α / Real.sqrt α := by
    field_simp [hsqrt]
    ring
  rw [hadd, div_pow, hsq, sq, mul_div_cancel_right₀ α (ne_of_gt hα)]

private theorem reverse_factorScalor {B : GAC} (hB : CliffordAlgebra.reverse B = -B) (c s : ℝ) :
    CliffordAlgebra.reverse (algebraMap ℝ GAC c + s • B) = algebraMap ℝ GAC c - s • B := by
  rw [map_add, CliffordAlgebra.reverse.commutes, map_smul, hB, smul_neg, sub_eq_add_neg]

private theorem factorScalor_mul_reverse {B : GAC} (hB_sq : B * B = 1)
    (hB_rev : CliffordAlgebra.reverse B = -B) {α : ℝ} (hα : 0 < α) :
    let c := (α + 1) / (2 * Real.sqrt α)
    let s := (α - 1) / (2 * Real.sqrt α)
    (algebraMap ℝ GAC c + s • B) *
      CliffordAlgebra.reverse (algebraMap ℝ GAC c + s • B) = 1 := by
  intro c s
  rw [reverse_factorScalor hB_rev c s, Algebra.algebraMap_eq_smul_one c]
  calc
    (c • (1 : GAC) + s • B) * (c • (1 : GAC) - s • B)
      = (c ^ 2) • (1 : GAC) - (s ^ 2) • (B * B) := by
      simp only [add_mul, mul_sub, smul_mul_smul_comm, mul_one, one_mul, sq]
      rw [mul_comm c s]
      abel
    _ = (c ^ 2 - s ^ 2) • (1 : GAC) := by rw [hB_sq, sub_smul]
    _ = 1 := by rw [scalor_coeff_sq_sub_sq hα, one_smul]

private theorem reverse_mul_factorScalor {B : GAC} (hB_sq : B * B = 1)
    (hB_rev : CliffordAlgebra.reverse B = -B) {α : ℝ} (hα : 0 < α) :
    let c := (α + 1) / (2 * Real.sqrt α)
    let s := (α - 1) / (2 * Real.sqrt α)
    CliffordAlgebra.reverse (algebraMap ℝ GAC c + s • B) *
      (algebraMap ℝ GAC c + s • B) = 1 := by
  intro c s
  rw [reverse_factorScalor hB_rev c s, Algebra.algebraMap_eq_smul_one c]
  calc
    (c • (1 : GAC) - s • B) * (c • (1 : GAC) + s • B)
      = (c ^ 2) • (1 : GAC) - (s ^ 2) • (B * B) := by
      simp only [sub_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, sq]
      rw [mul_comm c s]
      abel
    _ = (c ^ 2 - s ^ 2) • (1 : GAC) := by rw [hB_sq, sub_smul]
    _ = 1 := by rw [scalor_coeff_sq_sub_sq hα, one_smul]

private theorem versorConj_factorScalor_of_commute {B x : GAC} (hB_sq : B * B = 1)
    (hB_rev : CliffordAlgebra.reverse B = -B) (hcomm : Commute B x) {α : ℝ} (hα : 0 < α) :
    let c := (α + 1) / (2 * Real.sqrt α)
    let s := (α - 1) / (2 * Real.sqrt α)
    versorConj (algebraMap ℝ GAC c + s • B) x = x := by
  intro c s
  have hS : Commute (algebraMap ℝ GAC c + s • B) x :=
    (Algebra.commute_algebraMap_left c x).add_left (hcomm.smul_left s)
  rw [versorConj_def, hS.eq, mul_assoc, factorScalor_mul_reverse hB_sq hB_rev hα, mul_one]

private theorem versorConj_factorScalor_of_wittLeft {B x : GAC}
    (hB_rev : CliffordAlgebra.reverse B = -B) (hBx : B * x = -x) (hxB : x * B = x)
    {α : ℝ} (hα : 0 < α) :
    let c := (α + 1) / (2 * Real.sqrt α)
    let s := (α - 1) / (2 * Real.sqrt α)
    versorConj (algebraMap ℝ GAC c + s • B) x = α⁻¹ • x := by
  intro c s
  rw [versorConj_def, reverse_factorScalor hB_rev c s, Algebra.algebraMap_eq_smul_one c]
  have hL : (c • (1 : GAC) + s • B) * x = (c - s) • x := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hBx, smul_neg, sub_smul,
      sub_eq_add_neg]
  have hR : x * (c • (1 : GAC) - s • B) = (c - s) • x := by
    rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hxB, sub_smul]
  rw [hL, smul_mul_assoc, hR, smul_smul, ← sq, scalor_coeff_sub_sq hα]

private theorem versorConj_factorScalor_of_wittRight {B x : GAC}
    (hB_rev : CliffordAlgebra.reverse B = -B) (hBx : B * x = x) (hxB : x * B = -x)
    {α : ℝ} (hα : 0 < α) :
    let c := (α + 1) / (2 * Real.sqrt α)
    let s := (α - 1) / (2 * Real.sqrt α)
    versorConj (algebraMap ℝ GAC c + s • B) x = α • x := by
  intro c s
  rw [versorConj_def, reverse_factorScalor hB_rev c s, Algebra.algebraMap_eq_smul_one c]
  have hL : (c • (1 : GAC) + s • B) * x = (c + s) • x := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hBx, add_smul]
  have hR : x * (c • (1 : GAC) - s • B) = (c + s) • x := by
    rw [mul_sub, mul_smul_comm, mul_one, mul_smul_comm, hxB, smul_neg, sub_neg_eq_add, add_smul]
  rw [hL, smul_mul_assoc, hR, smul_smul, ← sq, scalor_coeff_add_sq hα]

/-! ### Normalization of $S_+, S_-, S_\times$ and $S(\alpha)$ -/

theorem scalorPlus_mul_reverse {α : ℝ} (hα : 0 < α) :
    scalorPlus α * CliffordAlgebra.reverse (scalorPlus α) = 1 :=
  factorScalor_mul_reverse bivectorPlus_sq reverse_bivectorPlus hα

theorem reverse_mul_scalorPlus {α : ℝ} (hα : 0 < α) :
    CliffordAlgebra.reverse (scalorPlus α) * scalorPlus α = 1 :=
  reverse_mul_factorScalor bivectorPlus_sq reverse_bivectorPlus hα

theorem scalorMinus_mul_reverse {α : ℝ} (hα : 0 < α) :
    scalorMinus α * CliffordAlgebra.reverse (scalorMinus α) = 1 :=
  factorScalor_mul_reverse bivectorMinus_sq reverse_bivectorMinus hα

theorem reverse_mul_scalorMinus {α : ℝ} (hα : 0 < α) :
    CliffordAlgebra.reverse (scalorMinus α) * scalorMinus α = 1 :=
  reverse_mul_factorScalor bivectorMinus_sq reverse_bivectorMinus hα

theorem scalorCross_mul_reverse {α : ℝ} (hα : 0 < α) :
    scalorCross α * CliffordAlgebra.reverse (scalorCross α) = 1 :=
  factorScalor_mul_reverse bivectorCross_sq reverse_bivectorCross hα

theorem reverse_mul_scalorCross {α : ℝ} (hα : 0 < α) :
    CliffordAlgebra.reverse (scalorCross α) * scalorCross α = 1 :=
  reverse_mul_factorScalor bivectorCross_sq reverse_bivectorCross hα

/-- For $\alpha > 0$, the GAC scalor $S(\alpha)$ satisfies $S(\alpha)\tilde{S}(\alpha) = 1$. -/
theorem scalor_mul_reverse {α : ℝ} (hα : 0 < α) :
    scalor α * CliffordAlgebra.reverse (scalor α) = 1 := by
  rw [reverse_scalor, scalor_def]
  calc
    scalorPlus α * scalorMinus α * scalorCross α *
        (CliffordAlgebra.reverse (scalorCross α) *
          CliffordAlgebra.reverse (scalorMinus α) *
          CliffordAlgebra.reverse (scalorPlus α))
      = scalorPlus α * scalorMinus α *
          (scalorCross α * CliffordAlgebra.reverse (scalorCross α)) *
          CliffordAlgebra.reverse (scalorMinus α) *
          CliffordAlgebra.reverse (scalorPlus α) := by simp only [mul_assoc]
    _ = scalorPlus α *
          (scalorMinus α * CliffordAlgebra.reverse (scalorMinus α)) *
          CliffordAlgebra.reverse (scalorPlus α) := by
      rw [scalorCross_mul_reverse hα, mul_one]
      simp only [mul_assoc]
    _ = scalorPlus α * CliffordAlgebra.reverse (scalorPlus α) := by
      rw [scalorMinus_mul_reverse hα, mul_one]
    _ = 1 := scalorPlus_mul_reverse hα

/-- For $\alpha > 0$, the GAC scalor $S(\alpha)$ satisfies $\tilde{S}(\alpha)S(\alpha) = 1$. -/
theorem reverse_mul_scalor {α : ℝ} (hα : 0 < α) :
    CliffordAlgebra.reverse (scalor α) * scalor α = 1 := by
  rw [reverse_scalor, scalor_def]
  calc
    CliffordAlgebra.reverse (scalorCross α) *
        CliffordAlgebra.reverse (scalorMinus α) *
        CliffordAlgebra.reverse (scalorPlus α) *
        (scalorPlus α * scalorMinus α * scalorCross α)
      = CliffordAlgebra.reverse (scalorCross α) *
          CliffordAlgebra.reverse (scalorMinus α) *
          (CliffordAlgebra.reverse (scalorPlus α) * scalorPlus α) *
          scalorMinus α * scalorCross α := by simp only [mul_assoc]
    _ = CliffordAlgebra.reverse (scalorCross α) *
          (CliffordAlgebra.reverse (scalorMinus α) * scalorMinus α) *
          scalorCross α := by
      rw [reverse_mul_scalorPlus hα, mul_one]
      simp only [mul_assoc]
    _ = CliffordAlgebra.reverse (scalorCross α) * scalorCross α := by
      rw [reverse_mul_scalorMinus hα, mul_one]
    _ = 1 := reverse_mul_scalorCross hα

/-! ### Identity and Composition of $S_+, S_-, S_\times$ and $S(\alpha)$ -/

private theorem factorScalor_mul_factorScalor {B : GAC} (hB_sq : B * B = 1)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    (algebraMap ℝ GAC ((α + 1) / (2 * Real.sqrt α)) + ((α - 1) / (2 * Real.sqrt α)) • B) *
      (algebraMap ℝ GAC ((β + 1) / (2 * Real.sqrt β)) +
        ((β - 1) / (2 * Real.sqrt β)) • B) =
      algebraMap ℝ GAC ((α * β + 1) / (2 * Real.sqrt (α * β))) +
        ((α * β - 1) / (2 * Real.sqrt (α * β))) • B := by
  set c₁ := (α + 1) / (2 * Real.sqrt α); set s₁ := (α - 1) / (2 * Real.sqrt α)
  set c₂ := (β + 1) / (2 * Real.sqrt β); set s₂ := (β - 1) / (2 * Real.sqrt β)
  have hsa := Real.sqrt_ne_zero'.mpr hα; have hsb := Real.sqrt_ne_zero'.mpr hβ
  have hmul := Real.sqrt_mul (le_of_lt hα) β
  have hc : c₁ * c₂ + s₁ * s₂ = (α * β + 1) / (2 * Real.sqrt (α * β)) := by
    dsimp [c₁, s₁, c₂, s₂]; rw [hmul]; field_simp [hsa, hsb]; ring
  have hs : c₁ * s₂ + s₁ * c₂ = (α * β - 1) / (2 * Real.sqrt (α * β)) := by
    dsimp [c₁, s₁, c₂, s₂]; rw [hmul]; field_simp [hsa, hsb]; ring
  rw [Algebra.algebraMap_eq_smul_one c₁, Algebra.algebraMap_eq_smul_one c₂,
    Algebra.algebraMap_eq_smul_one ((α * β + 1) / (2 * Real.sqrt (α * β))), ← hc, ← hs]
  simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, hB_sq, add_smul]; abel

/-- At $\alpha = 1$, the GAC scalor reduces to the identity: $S(1) = 1$. -/
@[simp] theorem scalor_one : scalor 1 = 1 := by
  have h1 : ∀ B : GAC, algebraMap ℝ GAC ((1 + 1 : ℝ) / (2 * Real.sqrt 1)) +
      ((1 - 1 : ℝ) / (2 * Real.sqrt 1)) • B = 1 := fun _ => by norm_num
  rw [scalor_def, scalorPlus_def, scalorMinus_def, scalorCross_def, h1, h1, h1, mul_one, mul_one]

/-- For $\alpha, \beta > 0$, GAC scalors compose multiplicatively:
$S(\alpha) S(\beta) = S(\alpha \beta)$. -/
theorem scalor_mul {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    scalor α * scalor β = scalor (α * β) := by
  have hcomm : ∀ {B₁ B₂ : GAC}, Commute B₁ B₂ → ∀ c₁ s₁ c₂ s₂ : ℝ,
      Commute (algebraMap ℝ GAC c₁ + s₁ • B₁) (algebraMap ℝ GAC c₂ + s₂ • B₂) :=
    fun h c₁ s₁ c₂ s₂ => (Algebra.commute_algebraMap_left c₁ _).add_left
      ((Algebra.commute_algebraMap_right c₂ (s₁ • _)).add_right ((h.smul_left s₁).smul_right s₂))
  have hPX : Commute (scalorCross α) (scalorPlus β) :=
    hcomm commute_bivectorPlus_bivectorCross.symm _ _ _ _
  have hPM : Commute (scalorMinus α) (scalorPlus β) :=
    hcomm commute_bivectorPlus_bivectorMinus.symm _ _ _ _
  have hMX : Commute (scalorCross α) (scalorMinus β) :=
    hcomm commute_bivectorMinus_bivectorCross.symm _ _ _ _
  have hP : scalorPlus α * scalorPlus β = scalorPlus (α * β) :=
    factorScalor_mul_factorScalor bivectorPlus_sq hα hβ
  have hM : scalorMinus α * scalorMinus β = scalorMinus (α * β) :=
    factorScalor_mul_factorScalor bivectorMinus_sq hα hβ
  have hX : scalorCross α * scalorCross β = scalorCross (α * β) :=
    factorScalor_mul_factorScalor bivectorCross_sq hα hβ
  rw [scalor_def, scalor_def, scalor_def]
  calc scalorPlus α * scalorMinus α * scalorCross α *
        (scalorPlus β * scalorMinus β * scalorCross β)
    _ = (scalorPlus α * scalorPlus β) * (scalorMinus α * scalorMinus β) *
          (scalorCross α * scalorCross β) := by
        simp only [mul_assoc]; rw [hPX.left_comm, hPM.left_comm, hMX.left_comm]
    _ = scalorPlus (α * β) * scalorMinus (α * β) * scalorCross (α * β) := by rw [hP, hM, hX]

/-! ### Action of `versorConj (scalor α)` on the 8 GAC Basis Vectors -/

/-- Action of $S(\alpha)$ on $\bar{n}_+$:
$S(\alpha)\bar{n}_+\tilde{S}(\alpha) = \alpha^{-1}\bar{n}_+$. -/
theorem versorConj_scalor_nBarPlus {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nBarPlus) = α⁻¹ • ιGAC nBarPlus := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nBarPlus) = ιGAC nBarPlus :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC nBarPlus) = ιGAC nBarPlus :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC nBarPlus) = α⁻¹ • ιGAC nBarPlus :=
    versorConj_factorScalor_of_wittLeft reverse_bivectorPlus
      (wittBivector_mul_left gacInner_nBarPlus_self gacInner_nBarPlus_nPlus)
      (mul_wittBivector_left gacInner_nBarPlus_self gacInner_nBarPlus_nPlus) hα
  rw [hX, hM, hP]

/-- Action of $S(\alpha)$ on $\bar{n}_-$:
$S(\alpha)\bar{n}_-\tilde{S}(\alpha) = \alpha^{-1}\bar{n}_-$. -/
theorem versorConj_scalor_nBarMinus {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nBarMinus) = α⁻¹ • ιGAC nBarMinus := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nBarMinus) = ιGAC nBarMinus :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC nBarMinus) = α⁻¹ • ιGAC nBarMinus :=
    versorConj_factorScalor_of_wittLeft reverse_bivectorMinus
      (wittBivector_mul_left gacInner_nBarMinus_self gacInner_nBarMinus_nMinus)
      (mul_wittBivector_left gacInner_nBarMinus_self gacInner_nBarMinus_nMinus) hα
  have hP : versorConj (scalorPlus α) (ιGAC nBarMinus) = ιGAC nBarMinus :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, hM, versorConj_smul, hP]

/-- Action of $S(\alpha)$ on $\bar{n}_\times$:
$S(\alpha)\bar{n}_\times\tilde{S}(\alpha) = \alpha^{-1}\bar{n}_\times$. -/
theorem versorConj_scalor_nBarCross {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nBarCross) = α⁻¹ • ιGAC nBarCross := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nBarCross) = α⁻¹ • ιGAC nBarCross :=
    versorConj_factorScalor_of_wittLeft reverse_bivectorCross
      (wittBivector_mul_left gacInner_nBarCross_self gacInner_nBarCross_nCross)
      (mul_wittBivector_left gacInner_nBarCross_self gacInner_nBarCross_nCross) hα
  have hM : versorConj (scalorMinus α) (ιGAC nBarCross) = ιGAC nBarCross :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC nBarCross) = ιGAC nBarCross :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, versorConj_smul, hM, versorConj_smul, hP]

/-- Action of $S(\alpha)$ on $n_+$:
$S(\alpha)n_+\tilde{S}(\alpha) = \alpha n_+$. -/
theorem versorConj_scalor_nPlus {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nPlus) = α • ιGAC nPlus := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nPlus) = ιGAC nPlus :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC nPlus) = ιGAC nPlus :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC nPlus) = α • ιGAC nPlus :=
    versorConj_factorScalor_of_wittRight reverse_bivectorPlus
      (wittBivector_mul_right gacInner_nPlus_self gacInner_nBarPlus_nPlus)
      (mul_wittBivector_right gacInner_nPlus_self gacInner_nBarPlus_nPlus) hα
  rw [hX, hM, hP]

/-- Action of $S(\alpha)$ on $n_-$:
$S(\alpha)n_-\tilde{S}(\alpha) = \alpha n_-$. -/
theorem versorConj_scalor_nMinus {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nMinus) = α • ιGAC nMinus := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nMinus) = ιGAC nMinus :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC nMinus) = α • ιGAC nMinus :=
    versorConj_factorScalor_of_wittRight reverse_bivectorMinus
      (wittBivector_mul_right gacInner_nMinus_self gacInner_nBarMinus_nMinus)
      (mul_wittBivector_right gacInner_nMinus_self gacInner_nBarMinus_nMinus) hα
  have hP : versorConj (scalorPlus α) (ιGAC nMinus) = ιGAC nMinus :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, hM, versorConj_smul, hP]

/-- Action of $S(\alpha)$ on $n_\times$:
$S(\alpha)n_\times\tilde{S}(\alpha) = \alpha n_\times$. -/
theorem versorConj_scalor_nCross {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC nCross) = α • ιGAC nCross := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC nCross) = α • ιGAC nCross :=
    versorConj_factorScalor_of_wittRight reverse_bivectorCross
      (wittBivector_mul_right gacInner_nCross_self gacInner_nBarCross_nCross)
      (mul_wittBivector_right gacInner_nCross_self gacInner_nBarCross_nCross) hα
  have hM : versorConj (scalorMinus α) (ιGAC nCross) = ιGAC nCross :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC nCross) = ιGAC nCross :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, versorConj_smul, hM, versorConj_smul, hP]

/-- Action of $S(\alpha)$ on $e_1$:
$S(\alpha)e_1\tilde{S}(\alpha) = e_1$. -/
theorem versorConj_scalor_e1 {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC e1) = ιGAC e1 := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC e1) = ιGAC e1 :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC e1) = ιGAC e1 :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC e1) = ιGAC e1 :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, hM, hP]

/-- Action of $S(\alpha)$ on $e_2$:
$S(\alpha)e_2\tilde{S}(\alpha) = e_2$. -/
theorem versorConj_scalor_e2 {α : ℝ} (hα : 0 < α) :
    versorConj (scalor α) (ιGAC e2) = ιGAC e2 := by
  rw [scalor_def, versorConj_mul, versorConj_mul]
  have hX : versorConj (scalorCross α) (ιGAC e2) = ιGAC e2 :=
    versorConj_factorScalor_of_commute bivectorCross_sq reverse_bivectorCross
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hM : versorConj (scalorMinus α) (ιGAC e2) = ιGAC e2 :=
    versorConj_factorScalor_of_commute bivectorMinus_sq reverse_bivectorMinus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  have hP : versorConj (scalorPlus α) (ιGAC e2) = ιGAC e2 :=
    versorConj_factorScalor_of_commute bivectorPlus_sq reverse_bivectorPlus
      (commute_gacWedge_ιGAC_of_isOrtho
        (by rw [gacInner_def]; simp) (by rw [gacInner_def]; simp)) hα
  rw [hX, hM, hP]

/-! ### Action of `scalor α` on 1-Vectors, Embedded Points, and Conics -/

/-- The 1-vector linear transformation on `ConicSpace` ($\mathbb{R}^{5,3}$) induced by versor
conjugation with `scalor α`: origin null components $\bar{n}_i$ are scaled by $\alpha^{-1}$,
Euclidean components $e_1, e_2$ are fixed, and infinity null components $n_i$ are scaled by
$\alpha$. -/
def scaleConicVec (α : ℝ) (v : ConicSpace) : ConicSpace :=
  (α⁻¹ * v 0) • nBarPlus + (α⁻¹ * v 1) • nBarMinus + (α⁻¹ * v 2) • nBarCross +
    v 3 • e1 + v 4 • e2 +
    (α * v 5) • nPlus + (α * v 6) • nMinus + (α * v 7) • nCross

theorem scaleConicVec_def (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v =
      (α⁻¹ * v 0) • nBarPlus + (α⁻¹ * v 1) • nBarMinus + (α⁻¹ * v 2) • nBarCross +
        v 3 • e1 + v 4 • e2 +
        (α * v 5) • nPlus + (α * v 6) • nMinus + (α * v 7) • nCross := by rfl

@[simp] theorem scaleConicVec_zero (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 0 = α⁻¹ * v 0 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_one (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 1 = α⁻¹ * v 1 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_two (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 2 = α⁻¹ * v 2 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_three (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 3 = v 3 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_four (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 4 = v 4 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_five (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 5 = α * v 5 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_six (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 6 = α * v 6 := by simp [scaleConicVec]
@[simp] theorem scaleConicVec_seven (α : ℝ) (v : ConicSpace) :
    scaleConicVec α v 7 = α * v 7 := by simp [scaleConicVec]

/-- `scaleConicVec α` is homogeneous with respect to scalar multiplication. -/
theorem scaleConicVec_smul (α c : ℝ) (v : ConicSpace) :
    scaleConicVec α (c • v) = c • scaleConicVec α v := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      scaleConicVec_zero, scaleConicVec_one, scaleConicVec_two, scaleConicVec_three,
      scaleConicVec_four, scaleConicVec_five, scaleConicVec_six, scaleConicVec_seven] <;>
    ring

/-- Scaling a 1-vector by $\alpha = 1$ acts as the identity on `ConicSpace`
(`scaleConicVec_one` is the index-1 coordinate lemma). -/
@[simp]
theorem scaleConicVec_one_left (v : ConicSpace) : scaleConicVec 1 v = v := by
  ext i; fin_cases i <;> simp

/-- Composing two `scaleConicVec` actions multiplies their scaling factors. -/
theorem scaleConicVec_comp {α β : ℝ} (v : ConicSpace) :
    scaleConicVec α (scaleConicVec β v) = scaleConicVec (α * β) v := by
  ext i; fin_cases i <;> simp [scaleConicVec, mul_inv_rev] <;> ring

/-- Versor conjugation by `scalor α` ($\alpha > 0$) on any 1-vector $\iota(v) \in \mathrm{GAC}$
agrees with $\iota(\mathrm{scaleConicVec}\,\alpha\,v)$ (`sws_plain.tex`, lines 277, 448, 905). -/
theorem versorConj_scalor_ιGAC {α : ℝ} (hα : 0 < α) (v : ConicSpace) :
    versorConj (scalor α) (ιGAC v) = ιGAC (scaleConicVec α v) := by
  conv_lhs => rw [conicSpace_eq_basis_sum v]
  rw [scaleConicVec_def]
  simp only [map_add, map_smul, versorConj_add, versorConj_smul,
    versorConj_scalor_nBarPlus hα, versorConj_scalor_nBarMinus hα,
    versorConj_scalor_nBarCross hα, versorConj_scalor_e1 hα, versorConj_scalor_e2 hα,
    versorConj_scalor_nPlus hα, versorConj_scalor_nMinus hα, versorConj_scalor_nCross hα,
    smul_smul, mul_comm]

/-- On an embedded planar point $\mathcal{C}(x, y)$, `scaleConicVec α` acts by homogeneous
isotropic scaling $(x, y) \mapsto (\alpha x, \alpha y)$ up to the projective factor
$\alpha^{-1}$. -/
theorem scaleConicVec_conicEmbed {α : ℝ} (hα : α ≠ 0) (p : ℝ × ℝ) :
    scaleConicVec α (conicEmbed p) = α⁻¹ • conicEmbed (α * p.1, α * p.2) := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
      scaleConicVec_zero, scaleConicVec_one, scaleConicVec_two, scaleConicVec_three,
      scaleConicVec_four, scaleConicVec_five, scaleConicVec_six, scaleConicVec_seven,
      conicEmbed_apply_zero, conicEmbed_apply_one, conicEmbed_apply_two, conicEmbed_apply_three,
      conicEmbed_apply_four, conicEmbed_apply_five, conicEmbed_apply_six,
      conicEmbed_apply_seven] <;>
    field_simp [hα]

/-- **Proposition 1 & Equation (4)** (`\eqref{ts}`, line 277 & ``, lines 438–448):
For $\alpha > 0$ and $(x, y) \in \mathbb{R}^2$, versor conjugation of the embedded point
$\mathcal{C}(x, y)$ by the GAC scalor $S(\alpha) = S_+ S_- S_\times$ yields
$\alpha^{-1}\mathcal{C}(\alpha x, \alpha y)$, inducing the isotropic planar scaling
$(x, y) \mapsto (\alpha x, \alpha y)$ on the projectivized conformal cone $\mathcal{C}one$. -/
theorem versorConj_scalor_gacEmbed {α : ℝ} (hα : 0 < α) (p : ℝ × ℝ) :
    versorConj (scalor α) (gacEmbed p) = α⁻¹ • gacEmbed (α * p.1, α * p.2) := by
  rw [gacEmbed_apply, versorConj_scalor_ιGAC hα, scaleConicVec_conicEmbed (ne_of_gt hα),
    map_smul, gacEmbed_apply]

/-- `scaleConicVec α` ($\alpha \neq 0$) is an isometry of the GAC inner product `gacInner`. -/
theorem gacInner_scaleConicVec {α : ℝ} (hα : α ≠ 0) (u v : ConicSpace) :
    gacInner (scaleConicVec α u) (scaleConicVec α v) = gacInner u v := by
  rw [gacInner_def, gacInner_def]
  simp only [scaleConicVec_zero, scaleConicVec_one, scaleConicVec_two, scaleConicVec_three,
    scaleConicVec_four, scaleConicVec_five, scaleConicVec_six, scaleConicVec_seven]
  field_simp [hα]

/-- Evaluating the GAC inner product of a scaled point $\mathcal{C}(\alpha x, \alpha y)$ against a
scaled IPNS conic vector `scaleConicVec α v` scales the polynomial value by $\alpha$. -/
theorem gacInner_conicEmbed_scaleConicVec {α : ℝ} (hα : α ≠ 0) (v : ConicSpace) (p : ℝ × ℝ) :
    gacInner (conicEmbed (α * p.1, α * p.2)) (scaleConicVec α v) =
      α * gacInner (conicEmbed p) v := by
  have hp : conicEmbed (α * p.1, α * p.2) = α • scaleConicVec α (conicEmbed p) := by
    rw [scaleConicVec_conicEmbed hα, smul_smul, mul_inv_cancel₀ hα, one_smul]
  rw [hp, gacInner_smul_left, gacInner_scaleConicVec hα]

/-- A scaled planar point $(\alpha x, \alpha y)$ lies on the IPNS conic of `scaleConicVec α v`
($\alpha > 0$) if and only if $(x, y)$ lies on the IPNS conic of $v$. -/
theorem mem_ipnsSet_scaleConicVec_iff {α : ℝ} (hα : 0 < α) (v : ConicSpace) (p : ℝ × ℝ) :
    (α * p.1, α * p.2) ∈ ipnsSet (scaleConicVec α v) ↔ p ∈ ipnsSet v := by
  rw [mem_ipnsSet_iff, mem_ipnsSet_iff, gacInner_conicEmbed_scaleConicVec (ne_of_gt hα),
    mul_eq_zero, or_iff_right (ne_of_gt hα)]

/-- Scaling an IPNS conic vector by a nonzero scalar preserves its planar IPNS zero set. -/
theorem ipnsSet_smul {c : ℝ} (hc : c ≠ 0) (v : ConicSpace) :
    ipnsSet (c • v) = ipnsSet v := by
  ext p
  rw [mem_ipnsSet_iff, mem_ipnsSet_iff, gacInner_smul_right, mul_eq_zero, or_iff_right hc]

/-- **Remark 2** (`sws_plain.tex`, lines 809–811): Transforming an origin-centered axis-aligned
ellipse `axisAlignedEllipseIPNS a b` ($a, b \neq 0$) in GAC by the scalor for $\alpha > 0$
produces the exact same IPNS planar ellipse as multiplying the semi-axis lengths $a, b$ by the
scaling factor $\alpha$. -/
theorem ipnsSet_scaleConicVec_axisAlignedEllipseIPNS {α a b : ℝ} (hα : 0 < α)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ipnsSet (scaleConicVec α (axisAlignedEllipseIPNS a b)) =
      ipnsSet (axisAlignedEllipseIPNS (α * a) (α * b)) := by
  have hα_ne := ne_of_gt hα; ext ⟨x, y⟩
  have h0 := mem_ipnsSet_scaleConicVec_iff hα (axisAlignedEllipseIPNS a b) (α⁻¹ * x, α⁻¹ * y)
  simp only [mul_inv_cancel_left₀ hα_ne] at h0
  rw [h0, mem_ipnsSet_axisAlignedEllipseIPNS_iff ha hb,
    mem_ipnsSet_axisAlignedEllipseIPNS_iff (mul_ne_zero hα_ne ha) (mul_ne_zero hα_ne hb),
    show (α⁻¹ * x) ^ 2 / a ^ 2 = x ^ 2 / (α * a) ^ 2 by field_simp [hα_ne, ha],
    show (α⁻¹ * y) ^ 2 / b ^ 2 = y ^ 2 / (α * b) ^ 2 by field_simp [hα_ne, hb]]

/-- **Remark 2** (`sws_plain.tex`, lines 809–811, normalized form): On the normalized
origin-centered ellipse `ellipseIPNS a b 0 0 0` ($a, b \neq 0$), applying `scaleConicVec α`
($\alpha > 0$) likewise has the same IPNS zero set as multiplying the semi-axes $a, b$ by
$\alpha$. -/
theorem ipnsSet_scaleConicVec_ellipseIPNS_origin_zero {α a b : ℝ} (hα : 0 < α)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    ipnsSet (scaleConicVec α (ellipseIPNS a b 0 0 0)) =
      ipnsSet (ellipseIPNS (α * a) (α * b) 0 0 0) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα
  have hab : a ^ 2 + b ^ 2 ≠ 0 :=
    ne_of_gt (add_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb))
  have hαab : (α * a) ^ 2 + (α * b) ^ 2 ≠ 0 :=
    ne_of_gt (add_pos (sq_pos_of_ne_zero (mul_ne_zero hα_ne ha))
      (sq_pos_of_ne_zero (mul_ne_zero hα_ne hb)))
  rw [← ipnsSet_smul hab (scaleConicVec α (ellipseIPNS a b 0 0 0)),
    ← scaleConicVec_smul, smul_ellipseIPNS_origin_zero hab,
    ipnsSet_scaleConicVec_axisAlignedEllipseIPNS hα ha hb,
    ← smul_ellipseIPNS_origin_zero hαab, ipnsSet_smul hαab]

/-- Explicit action of `scaleConicVec α` on `conicIPNS vBarP vBarM vBarX v1 v2 vP`. -/
theorem scaleConicVec_conicIPNS (α vBarP vBarM vBarX v1 v2 vP : ℝ) :
    scaleConicVec α (conicIPNS vBarP vBarM vBarX v1 v2 vP) =
      conicIPNS (α⁻¹ * vBarP) (α⁻¹ * vBarM) (α⁻¹ * vBarX) v1 v2 (α * vP) := by
  ext i; fin_cases i <;> simp

/-- **Remark 2** (`sws_plain.tex`, lines 809–811, coordinate form): On the `conicIPNS` coordinates
of a rotated origin-centered ellipse, `scaleConicVec α` ($\alpha \neq 0$) equals $\alpha^{-1}$
times the `conicIPNS` coordinates with scaled semi-axes $\alpha a, \alpha b$. -/
theorem scaleConicVec_conicIPNS_origin_eq {α : ℝ} (hα : α ≠ 0) (a b θ : ℝ) :
    let k := (a ^ 2 - b ^ 2) / (a ^ 2 + b ^ 2)
    let β := 2 * a ^ 2 * b ^ 2 / (a ^ 2 + b ^ 2)
    let k' := ((α * a) ^ 2 - (α * b) ^ 2) / ((α * a) ^ 2 + (α * b) ^ 2)
    let β' := 2 * (α * a) ^ 2 * (α * b) ^ 2 / ((α * a) ^ 2 + (α * b) ^ 2)
    scaleConicVec α (conicIPNS 1 (-(k * Real.cos (2 * θ)))
      (-(k * Real.sin (2 * θ))) 0 0 (-(1 / 2 : ℝ) * β)) =
      α⁻¹ • conicIPNS 1 (-(k' * Real.cos (2 * θ)))
        (-(k' * Real.sin (2 * θ))) 0 0 (-(1 / 2 : ℝ) * β') := by
  intro k β k' β'; have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα
  have hk : k' = k := by
    dsimp [k, k']; rw [show (α * a) ^ 2 - (α * b) ^ 2 = α ^ 2 * (a ^ 2 - b ^ 2) by ring,
      show (α * a) ^ 2 + (α * b) ^ 2 = α ^ 2 * (a ^ 2 + b ^ 2) by ring, mul_div_mul_left _ _ hα2]
  have hβ : β' = α ^ 2 * β := by
    dsimp [β, β']; rw [show 2 * (α * a) ^ 2 * (α * b) ^ 2 = α ^ 2 * (α ^ 2 * (2 * a ^ 2 * b ^ 2))
      by ring, show (α * a) ^ 2 + (α * b) ^ 2 = α ^ 2 * (a ^ 2 + b ^ 2) by ring,
      mul_div_mul_left _ _ hα2, mul_div_assoc']
  rw [hk, hβ, scaleConicVec_conicIPNS]; ext i; fin_cases i <;> simp; field_simp [hα]

/-- **Remark 2** (`sws_plain.tex`, lines 809–811, general rotated and translated form):
Scaling `ellipseIPNS a b u v θ` ($a, b \neq 0$) by $\alpha > 0$ scales `(a, b)` and `(u, v)` by
$\alpha$ and preserves $\theta$. -/
theorem ipnsSet_scaleConicVec_ellipseIPNS {α a b : ℝ} (hα : 0 < α)
    (ha : a ≠ 0) (hb : b ≠ 0) (u v θ : ℝ) :
    ipnsSet (scaleConicVec α (ellipseIPNS a b u v θ)) =
      ipnsSet (ellipseIPNS (α * a) (α * b) (α * u) (α * v) θ) := by
  have hα_ne := ne_of_gt hα; ext ⟨x, y⟩
  have h0 := mem_ipnsSet_scaleConicVec_iff hα (ellipseIPNS a b u v θ) (α⁻¹ * x, α⁻¹ * y)
  simp only [mul_inv_cancel_left₀ hα_ne] at h0
  rw [h0, mem_ipnsSet_ellipseIPNS_iff ha hb,
    mem_ipnsSet_ellipseIPNS_iff (mul_ne_zero hα_ne ha) (mul_ne_zero hα_ne hb),
    show ((α⁻¹ * x - u) * Real.cos θ + (α⁻¹ * y - v) * Real.sin θ) ^ 2 / a ^ 2 =
      ((x - α * u) * Real.cos θ + (y - α * v) * Real.sin θ) ^ 2 / (α * a) ^ 2 by
        field_simp [hα_ne, ha],
    show (-(α⁻¹ * x - u) * Real.sin θ + (α⁻¹ * y - v) * Real.cos θ) ^ 2 / b ^ 2 =
      (-(x - α * u) * Real.sin θ + (y - α * v) * Real.cos θ) ^ 2 / (α * b) ^ 2 by
        field_simp [hα_ne, hb]]

/-- **Remark 2** (`sws_plain.tex`, lines 809–811, origin-centered rotated form): Scaling
`ellipseIPNS a b 0 0 θ` ($a, b \neq 0$) by $\alpha > 0$ scales $a, b$ by $\alpha$ and keeps
center $(0, 0)$ and angle $\theta$. -/
theorem ipnsSet_scaleConicVec_ellipseIPNS_origin {α a b : ℝ} (hα : 0 < α)
    (ha : a ≠ 0) (hb : b ≠ 0) (θ : ℝ) :
    ipnsSet (scaleConicVec α (ellipseIPNS a b 0 0 θ)) =
      ipnsSet (ellipseIPNS (α * a) (α * b) 0 0 θ) := by
  simpa only [mul_zero] using ipnsSet_scaleConicVec_ellipseIPNS hα ha hb 0 0 θ

end Papers.arxiv_2103_13803

end
