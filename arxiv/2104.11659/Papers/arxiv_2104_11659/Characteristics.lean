module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maikel W. M. C. Bertens, Ellen M. T. Vugts,
   Martijn J. H. Anthonissen, Jan H. M. ten Thije Boonkkamp, Wilbert L. IJzerman, "Numerical
   Methods for the Hyperbolic Monge-Ampère Equation Based on the Method of Characteristics",
   arXiv:2104.11659 (v1), https://arxiv.org/abs/2104.11659, DOI:
   https://doi.org/10.1007/s42985-022-00181-4. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2104_11659.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Characteristic Conditions, Compatibility Relations, and Coupled Characteristic ODEs

Formalizes the three equivalent derivations of the characteristic condition for a second-order
nonlinear PDE $F(x, y, u, p, q, r, s, t) = 0$ (via the implicit function theorem, coordinate
transformation, and second-order strip systems), the rank-two compatibility determinants, the
coupled $\alpha$- and $\beta$-characteristic ODE systems (including a counterexample and sharp
repair for the local extra-$1/a$ typo in the general $t_\beta$ equation), and the full reduction of
the standard hyperbolic Monge–Ampère equation $r t - s^2 + f^2 = 0$ to its mutually coupled
six-component characteristic ODE systems.

## Main declarations

- `Papers.arxiv_2104_11659.charJacobianMatrix`, `Papers.arxiv_2104_11659.charDet`,
  `Papers.arxiv_2104_11659.det_charJacobianMatrix`,
  `Papers.arxiv_2104_11659.exists_local_implicit_secondOrder_branch`: $3 \times 3$ Jacobian
  matrix $\mathbf{A}$, characteristic determinant $D = F_r y_\lambda^2 - F_s x_\lambda y_\lambda +
  F_t x_\lambda^2$, and nonlinear local $C^1$ unique solvability when $D \neq 0$ via the implicit
  function theorem.
- `Papers.arxiv_2104_11659.coordTransform_partialXX`,
  `Papers.arxiv_2104_11659.coordTransform_partialXY`,
  `Papers.arxiv_2104_11659.coordTransform_partialYY`,
  `Papers.arxiv_2104_11659.coordTransform_charCond_iff_charDet`: coordinate-transformation chain
  rule for second partial derivatives and equivalence of $G_{u_{\phi\phi}} = 0$ along $\phi =
  \mathrm{const}$ with $D = 0$.
- `Papers.arxiv_2104_11659.rank_charJacobianMatrix_eq_two`,
  `Papers.arxiv_2104_11659.detAugX134_eq`, `Papers.arxiv_2104_11659.detAugY134_eq`,
  `Papers.arxiv_2104_11659.detAug_minor_ratios`,
  `Papers.arxiv_2104_11659.compatibility_rst_iff_rankNullity`: determinantal rank $2$ on regular
  characteristic curves, compatibility determinants $D^x_{134}, D^y_{134}$ and minor ratios, and
  rank-nullity parameterization of $(r_\alpha, s_\alpha, t_\alpha)$ and $(r_\beta, s_\beta,
  t_\beta)$.
- `Papers.arxiv_2104_11659.counterexample_general_t_beta_literal`,
  `Papers.arxiv_2104_11659.general_t_beta_repaired`: machine-checked counterexample to the literal
  $t_\beta = \frac{1}{a}(\theta^\beta - \frac{1}{a \kappa^\beta} F^y)$ formula on a genuine smooth
  hyperbolic Monge–Ampère solution, paired with its sharp repair
  $t_\beta = \frac{1}{a}(\theta^\beta - \frac{1}{\kappa^\beta} F^y)$.

## Source correspondence

`ms.tex` (`arXiv:2104.11659v1`):
- Section 2.2.1 (`ms.tex:426–460`), `\label{eqn:Q}`: `charJacobianMatrix`,
  `charDet`, `det_charJacobianMatrix`, `exists_local_implicit_secondOrder_branch`.
- Section 2.2.2 (`ms.tex:461–580`),
  `\label{eqn:charConditionPhi}`: `coordTransform_partialX`, `coordTransform_partialY`,
  `coordTransform_partialXX`, `coordTransform_partialXY`, `coordTransform_partialYY`,
  `coordTransform_charCond_iff_charDet`.
- Section 2.2.3 & Section 2.3 (`ms.tex:582–705`), `\label{eqn:Axy}`:
  `thirdOrder_stripSystem_matrices`,
  `minorM11_eq`, `minorM13_eq`, `rank_charJacobianMatrix_eq_two`, `augMatrix`, `detAugCols`,
  `detAugX134_eq`, `detAugY134_eq`, `compatibility_detAug_eq_zero`, `detAug_minor_ratios`.
- Section 2.4 (`ms.tex:706–882`), `\label{eqn:fullGeneralODE}`:
  `charPolyMu`, `pdeDiscriminant`, `charRootA`, `charRootB`, `IsHyperbolicDiscriminant`,
  `IsParabolicDiscriminant`, `IsEllipticDiscriminant`, `Fr_Fs_Ft_of_roots`, `vieta_charRoots`,
  `kappa_relations_alpha`, `compatibility_rst_iff_rankNullity`,
  `counterexample_general_t_beta_literal`, `general_t_beta_nonvacuous`, `general_t_beta_repaired`.

## Formalization notes

- Section 2.4, `\label{eqn:fullGeneralODE}` (`ms.tex:843`): the printed $\beta$-characteristic
  equation $t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{a \kappa^\beta} F^y\right)$ repeats
  the factor $\frac{1}{a}$ inside the parentheses (compare `ms.tex:830` for $t_\alpha$ and
  `ms.tex:968` for the Monge–Ampère specialization). Refuted on a genuine smooth hyperbolic
  Monge–Ampère solution by `counterexample_general_t_beta_literal` and repaired to
  $t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{\kappa^\beta} F^y\right)$ in
  `general_t_beta_repaired` (documented in `Papers/arxiv_2104_11659/README.md`).
-/

public section

open scoped ContDiff Matrix

namespace Papers.arxiv_2104_11659

/-! ### 1. PDE Jet Derivatives and the Implicit-Function Characteristic Condition -/

/-- Partial derivative $F_x$ of a second-order PDE operator $F : \mathrm{Jet2State} \to
\mathbb{R}$. -/
noncomputable def pdeFx (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with x := v }) j.x

@[simp, grind =]
lemma pdeFx_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFx F j = deriv (fun v ↦ F { j with x := v }) j.x := by rfl

/-- Partial derivative $F_y$ of $F$. -/
noncomputable def pdeFy (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with y := v }) j.y

@[simp, grind =]
lemma pdeFy_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFy F j = deriv (fun v ↦ F { j with y := v }) j.y := by rfl

/-- Partial derivative $F_u$ of $F$. -/
noncomputable def pdeFu (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with u := v }) j.u

@[simp, grind =]
lemma pdeFu_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFu F j = deriv (fun v ↦ F { j with u := v }) j.u := by rfl

/-- Partial derivative $F_p$ of $F$. -/
noncomputable def pdeFp (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with p := v }) j.p

@[simp, grind =]
lemma pdeFp_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFp F j = deriv (fun v ↦ F { j with p := v }) j.p := by rfl

/-- Partial derivative $F_q$ of $F$. -/
noncomputable def pdeFq (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with q := v }) j.q

@[simp, grind =]
lemma pdeFq_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFq F j = deriv (fun v ↦ F { j with q := v }) j.q := by rfl

/-- Principal partial derivative $F_r = \partial F / \partial u_{xx}$ of $F$. -/
noncomputable def pdeFr (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with r := v }) j.r

@[simp, grind =]
lemma pdeFr_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFr F j = deriv (fun v ↦ F { j with r := v }) j.r := by rfl

/-- Principal partial derivative $F_s = \partial F / \partial u_{xy}$ of $F$. -/
noncomputable def pdeFs (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with s := v }) j.s

@[simp, grind =]
lemma pdeFs_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFs F j = deriv (fun v ↦ F { j with s := v }) j.s := by rfl

/-- Principal partial derivative $F_t = \partial F / \partial u_{yy}$ of $F$. -/
noncomputable def pdeFt (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  deriv (fun v ↦ F { j with t := v }) j.t

@[simp, grind =]
lemma pdeFt_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeFt F j = deriv (fun v ↦ F { j with t := v }) j.t := by rfl

/-- Auxiliary lower-order $x$-derivative combination $F^x = F_x + F_u p + F_p r + F_q s$. -/
noncomputable def pdeAuxX (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  pdeFx F j + pdeFu F j * j.p + pdeFp F j * j.r + pdeFq F j * j.s

@[simp, grind =]
lemma pdeAuxX_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeAuxX F j = pdeFx F j + pdeFu F j * j.p + pdeFp F j * j.r + pdeFq F j * j.s := by rfl

/-- Auxiliary lower-order $y$-derivative combination $F^y = F_y + F_u q + F_p s + F_q t$. -/
noncomputable def pdeAuxY (F : Jet2State → ℝ) (j : Jet2State) : ℝ :=
  pdeFy F j + pdeFu F j * j.q + pdeFp F j * j.s + pdeFq F j * j.t

@[simp, grind =]
lemma pdeAuxY_apply (F : Jet2State → ℝ) (j : Jet2State) :
    pdeAuxY F j = pdeFy F j + pdeFu F j * j.q + pdeFp F j * j.s + pdeFq F j * j.t := by rfl

/-- Vector-valued PDE-and-strip residual $\mathbf{f}(\dots \mid r, s, t) \in \mathbb{R}^3$ for
extending a $C_1$-strip $\sigma$ at $\lambda$. -/
noncomputable def stripSystemVec (F : Jet2State → ℝ) (σ : Strip1) (l : ℝ)
    (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![F ⟨σ.X l, σ.Y l, σ.U l, σ.P l, σ.Q l, v 0, v 1, v 2⟩,
    deriv σ.X l * v 0 + deriv σ.Y l * v 1 - deriv σ.P l,
    deriv σ.X l * v 1 + deriv σ.Y l * v 2 - deriv σ.Q l]

/-- Vanishing of `stripSystemVec` is equivalent to `IsSecondOrderExtension`. -/
theorem stripSystemVec_eq_zero_iff (F : Jet2State → ℝ) (σ : Strip1) (l : ℝ) (r s t : ℝ) :
    stripSystemVec F σ l ![r, s, t] = 0 ↔ IsSecondOrderExtension F σ l (r, s, t) := by
  rw [isSecondOrderExtension_iff]
  constructor
  · intro h
    have h0 := congr_fun h 0
    have h1 := congr_fun h 1
    have h2 := congr_fun h 2
    simp only [stripSystemVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Pi.zero_apply] at h0 h1 h2
    exact ⟨h0, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i <;>
      simp only [stripSystemVec, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    · exact h0
    · linarith
    · linarith

/-- The $3 \times 3$ Jacobian matrix $\mathbf{A} = \partial \mathbf{f} / \partial(r, s, t)$ with
rows $(F_r, F_s, F_t)$, $(x_\lambda, y_\lambda, 0)$, and $(0, x_\lambda, y_\lambda)$. -/
def charJacobianMatrix (Fr Fs Ft dx dy : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => Fr
    | ⟨0, _⟩, ⟨1, _⟩ => Fs
    | ⟨0, _⟩, ⟨2, _⟩ => Ft
    | ⟨1, _⟩, ⟨0, _⟩ => dx
    | ⟨1, _⟩, ⟨1, _⟩ => dy
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => dx
    | ⟨2, _⟩, ⟨2, _⟩ => dy

lemma charJacobianMatrix_def (Fr Fs Ft dx dy : ℝ) :
    charJacobianMatrix Fr Fs Ft dx dy = Matrix.of fun i j ↦
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => Fr
      | ⟨0, _⟩, ⟨1, _⟩ => Fs
      | ⟨0, _⟩, ⟨2, _⟩ => Ft
      | ⟨1, _⟩, ⟨0, _⟩ => dx
      | ⟨1, _⟩, ⟨1, _⟩ => dy
      | ⟨1, _⟩, ⟨2, _⟩ => 0
      | ⟨2, _⟩, ⟨0, _⟩ => 0
      | ⟨2, _⟩, ⟨1, _⟩ => dx
      | ⟨2, _⟩, ⟨2, _⟩ => dy := by rfl

/-- Characteristic determinant $D = F_r y_\lambda^2 - F_s x_\lambda y_\lambda + F_t x_\lambda^2$. -/
def charDet (Fr Fs Ft dx dy : ℝ) : ℝ :=
  Fr * dy ^ 2 - Fs * dx * dy + Ft * dx ^ 2

lemma charDet_def (Fr Fs Ft dx dy : ℝ) :
    charDet Fr Fs Ft dx dy = Fr * dy ^ 2 - Fs * dx * dy + Ft * dx ^ 2 := by rfl

@[simp, grind =]
lemma charDet_apply (Fr Fs Ft dx dy : ℝ) :
    charDet Fr Fs Ft dx dy = Fr * dy ^ 2 - Fs * dx * dy + Ft * dx ^ 2 := by rfl

/-- Exact determinant expansion $\det(\mathbf{A}) = F_r y_\lambda^2 - F_s x_\lambda y_\lambda +
F_t x_\lambda^2$. -/
theorem det_charJacobianMatrix (Fr Fs Ft dx dy : ℝ) :
    (charJacobianMatrix Fr Fs Ft dx dy).det = charDet Fr Fs Ft dx dy := by
  rw [Matrix.det_fin_three, charJacobianMatrix_def, charDet_apply]
  simp only [Matrix.of_apply]
  ring

/-- `charJacobianMatrix Fr Fs Ft dx dy` is nonsingular (`IsUnit`) if and only if
`charDet Fr Fs Ft dx dy ≠ 0`. -/
theorem isUnit_charJacobianMatrix_iff (Fr Fs Ft dx dy : ℝ) :
    IsUnit (charJacobianMatrix Fr Fs Ft dx dy) ↔ charDet Fr Fs Ft dx dy ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_charJacobianMatrix]

/-- **Implicit-function local $C^1$ unique solvability along a non-characteristic strip**: when the
parameterized PDE-and-strip map $\Phi : \mathbb{R} \times (\mathrm{Fin}\,3 \to \mathbb{R}) \to
(\mathrm{Fin}\,3 \to \mathbb{R})$ vanishes at $(\lambda_0, v_0)$, is $C^1$ at $(\lambda_0, v_0)$,
and has partial derivative $\mathbf{A}$ with respect to $(r, s, t)$ satisfying
$D = \det(\mathbf{A}) \neq 0$, there exist an open neighborhood $\Lambda \subseteq \mathbb{R}$ of
$\lambda_0$ and a locally unique map $\mathbf{g} : \mathbb{R} \to (\mathrm{Fin}\,3 \to \mathbb{R})$
that is $C^1$ on $\Lambda$, satisfies $\mathbf{g}(\lambda_0) = v_0$, and solves
$\Phi(\lambda, \mathbf{g}(\lambda)) = 0$ for all $\lambda \in \Lambda$. -/
theorem exists_local_implicit_secondOrder_branch
    {Φ : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {l₀ : ℝ} {v₀ : Fin 3 → ℝ} {Fr Fs Ft dx dy : ℝ}
    (h0 : Φ (l₀, v₀) = 0)
    (hcd : ContDiffAt ℝ 1 Φ (l₀, v₀))
    (hpart : (fderiv ℝ Φ (l₀, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' (charJacobianMatrix Fr Fs Ft dx dy)))
    (hdet : charDet Fr Fs Ft dx dy ≠ 0) :
    ∃ (Λ : Set ℝ) (g : ℝ → (Fin 3 → ℝ)),
      IsOpen Λ ∧
      l₀ ∈ Λ ∧
      g l₀ = v₀ ∧
      ContDiffOn ℝ 1 g Λ ∧
      (∀ l ∈ Λ, Φ (l, g l) = 0) ∧
      (∀ᶠ p in nhds (l₀, v₀), Φ p = 0 ↔ g p.1 = p.2) := by
  let A := charJacobianMatrix Fr Fs Ft dx dy
  have hA_det : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (det_charJacobianMatrix Fr Fs Ft dx dy ▸ hdet)
  let B := A⁻¹
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hA_det
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hA_det
  let L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  let Linv : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' B)
  have hleft : ∀ w, Linv (L w) = w := fun w ↦ by
    change (B *ᵥ (A *ᵥ w)) = w
    rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
  have hright : ∀ w, L (Linv w) = w := fun w ↦ by
    change (A *ᵥ (B *ᵥ w)) = w
    rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse L Linv hleft hright
  have hinv : ((fderiv ℝ Φ (l₀, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ))).IsInvertible :=
    by rw [hpart]; exact ⟨e, rfl⟩
  let g := hcd.implicitFunction one_ne_zero hinv
  have hg_l₀ : g l₀ = v₀ := hcd.implicitFunction_apply_self one_ne_zero hinv
  have hg_cd : ContDiffAt ℝ 1 g l₀ := hcd.contDiffAt_implicitFunction one_ne_zero hinv
  obtain ⟨U₁, hU₁, hU₁_cd⟩ := hg_cd.contDiffOn (m := 1) le_rfl (by simp)
  have hU₂ : {l | Φ (l, g l) = 0} ∈ nhds l₀ := by
    filter_upwards [hcd.eventually_apply_implicitFunction one_ne_zero hinv] with l hl
    simpa [g, h0] using hl
  rcases mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂) with ⟨Λ, hΛsub, hΛopen, hl₀Λ⟩
  have hev_iff := hcd.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  refine ⟨Λ, g, hΛopen, hl₀Λ, hg_l₀, hU₁_cd.mono (hΛsub.trans Set.inter_subset_left),
    fun l hl ↦ (hΛsub hl).2, ?_⟩
  filter_upwards [hev_iff] with p hp
  simpa [g, h0] using hp

/-- **Non-vacuity witness for the $C^1$ implicit-function theorem on a free strip**: for the
hyperbolic Monge–Ampère PDE $r t - s^2 + 1 = 0$ and the free first-order strip
$(X, Y, U, P, Q)(\lambda) = (\lambda, 0, \frac{1}{2}\lambda^2 + \frac{1}{6}\lambda^3,
\lambda + \frac{1}{2}\lambda^2, 0)$ at $\lambda_0 = 0$, $v_0 = (1, 0, -1)$, the strip-system map
$\Phi(\lambda, v) = \mathrm{stripSystemVec}\,F\,\sigma\,\lambda\,v$ satisfies every hypothesis of
`exists_local_implicit_secondOrder_branch`. -/
theorem exists_local_implicit_secondOrder_branch_nonvacuous :
    ∃ (Φ : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ)) (l₀ : ℝ) (v₀ : Fin 3 → ℝ)
      (Fr Fs Ft dx dy : ℝ),
      Φ (l₀, v₀) = 0 ∧
      ContDiffAt ℝ 1 Φ (l₀, v₀) ∧
      (fderiv ℝ Φ (l₀, v₀)).comp (ContinuousLinearMap.inr ℝ ℝ (Fin 3 → ℝ)) =
        LinearMap.toContinuousLinearMap (Matrix.toLin' (charJacobianMatrix Fr Fs Ft dx dy)) ∧
      charDet Fr Fs Ft dx dy ≠ 0 := by
  let F : Jet2State → ℝ := hyperbolicMAOp (fun _ ↦ 1)
  let σ : Strip1 :=
    { X := fun l ↦ l
      Y := fun _ ↦ 0
      U := fun l ↦ l ^ 2 / 2 + l ^ 3 / 6
      P := fun l ↦ l + l ^ 2 / 2
      Q := fun _ ↦ 0 }
  let Φ : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p ↦ stripSystemVec F σ p.1 p.2
  have hX' : ∀ l : ℝ, deriv σ.X l = 1 := fun l ↦ (hasDerivAt_id' l).deriv
  have hP' : ∀ l : ℝ, deriv σ.P l = 1 + l := fun l ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + (2 : ℕ) * l ^ (2 - 1) / 2) l :=
      (hasDerivAt_id' l).add ((hasDerivAt_pow 2 l).div_const (2 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ s + s ^ 2 / 2) (1 + l) l := by
      convert h1 using 1; norm_num
    exact h2.deriv
  have hΦ_eq : Φ = fun p : ℝ × (Fin 3 → ℝ) ↦
      ![p.2 0 * p.2 2 - p.2 1 ^ 2 + 1, p.2 0 - (1 + p.1), p.2 1] := by
    ext ⟨l, v⟩ i
    fin_cases i <;>
      simp only [Φ, stripSystemVec, F, hyperbolicMAOp_apply, σ, hX', hP',
        deriv_const', Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · ring
    · ring
    · ring
  let v₀ : Fin 3 → ℝ := ![1, 0, -1]
  let e0 : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  let e1 : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  let e2 : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ))
  let efst : (ℝ × (Fin 3 → ℝ)) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)
  refine ⟨Φ, 0, v₀, -1, 0, 1, 1, 0, ?_, ?_, ?_, ?_⟩
  · rw [hΦ_eq]
    ext i
    fin_cases i <;>
      simp only [v₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] <;> norm_num
  · rw [hΦ_eq]
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffAt
    fin_cases i
    · exact ((e0.contDiff.mul e2.contDiff).sub (e1.contDiff.pow 2)).add contDiff_const
    · exact e0.contDiff.sub (contDiff_const.add efst.contDiff)
    · exact e1.contDiff
  · let p₀ : ℝ × (Fin 3 → ℝ) := (0, v₀)
    let D : (ℝ × (Fin 3 → ℝ)) →L[ℝ] (Fin 3 → ℝ) :=
      ContinuousLinearMap.pi ![(-1 : ℝ) • e0 + e2, e0 - efst, e1]
    have hD : HasFDerivAt Φ D p₀ := by
      rw [hΦ_eq, hasFDerivAt_pi]
      intro i
      fin_cases i
      · change HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) ↦ e0 p * e2 p - e1 p ^ 2 + 1)
          ((-1 : ℝ) • e0 + e2) p₀
        have hcomb := ((e0.hasFDerivAt (x := p₀)).mul (e2.hasFDerivAt (x := p₀))).sub
          ((e1.hasFDerivAt (x := p₀)).pow 2) |>.add (hasFDerivAt_const (1 : ℝ) p₀)
        convert hcomb using 1
        refine ContinuousLinearMap.ext fun p ↦ ?_
        simp only [add_apply, sub_apply, smul_apply, zero_apply, e0, e1, e2, p₀, v₀,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
          ContinuousLinearMap.coe_snd', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, smul_eq_mul]
        norm_num
        ring
      · change HasFDerivAt (fun p : ℝ × (Fin 3 → ℝ) ↦ e0 p - (1 + efst p)) (e0 - efst) p₀
        have hcomb := (e0.hasFDerivAt (x := p₀)).sub
          ((hasFDerivAt_const (1 : ℝ) p₀).add (efst.hasFDerivAt (x := p₀)))
        convert hcomb using 1
        rw [zero_add]
      · exact e1.hasFDerivAt
    rw [hD.fderiv]
    ext w i
    fin_cases i <;>
      simp only [D, e0, e1, e2, efst, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.pi_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
        ContinuousLinearMap.coe_fst', LinearMap.coe_toContinuousLinearMap',
        Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, charJacobianMatrix_def,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        add_apply, sub_apply, smul_apply, smul_eq_mul] <;> ring
  · rw [charDet_apply]; norm_num

/-- Explicit non-zero null vector $(y_\lambda^2, -x_\lambda y_\lambda, x_\lambda^2)$ of
`charJacobianMatrix` when $D = 0$ on a regular base curve ($x_\lambda^2 + y_\lambda^2 \neq 0$). -/
theorem charJacobianMatrix_kernel_witness {Fr Fs Ft dx dy : ℝ}
    (hreg : dx ^ 2 + dy ^ 2 ≠ 0) (hD : charDet Fr Fs Ft dx dy = 0) :
    let w : Fin 3 → ℝ := ![dy ^ 2, -dx * dy, dx ^ 2]
    w ≠ 0 ∧ charJacobianMatrix Fr Fs Ft dx dy *ᵥ w = 0 := by
  intro w
  refine ⟨?_, ?_⟩
  · intro hw
    have hw0 := congr_fun hw 0
    have hw2 := congr_fun hw 2
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val, Pi.zero_apply] at hw0 hw2
    exact hreg (by linarith)
  · ext i
    fin_cases i <;>
      simp only [w, charJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply]
    · rw [charDet_apply] at hD; linarith
    · ring
    · ring

/-! ### 2. Characteristic Condition via Coordinate Transformation -/

/-- First $x$-derivative under a differentiable coordinate transformation
$(x, y) \mapsto (\phi(x, y), \Lambda(x, y))$. -/
theorem coordTransform_partialX {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (φ z, Λ z))
    (hφ : DifferentiableAt ℝ φ z) (hΛ : DifferentiableAt ℝ Λ z) :
    partialX (fun q ↦ w (φ q, Λ q)) z =
      partialX w (φ z, Λ z) * partialX φ z + partialY w (φ z, Λ z) * partialX Λ z := by
  rcases z with ⟨x, y⟩
  have hφx : DifferentiableAt ℝ (fun s ↦ φ (s, y)) x :=
    (hasDerivAt_sectionX hφ.hasFDerivAt).differentiableAt
  have hΛx : DifferentiableAt ℝ (fun s ↦ Λ (s, y)) x :=
    (hasDerivAt_sectionX hΛ.hasFDerivAt).differentiableAt
  simpa [partialX_apply] using deriv_comp_curve hw hφx hΛx

/-- First $y$-derivative under a differentiable coordinate transformation
$(x, y) \mapsto (\phi(x, y), \Lambda(x, y))$. -/
theorem coordTransform_partialY {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (φ z, Λ z))
    (hφ : DifferentiableAt ℝ φ z) (hΛ : DifferentiableAt ℝ Λ z) :
    partialY (fun q ↦ w (φ q, Λ q)) z =
      partialX w (φ z, Λ z) * partialY φ z + partialY w (φ z, Λ z) * partialY Λ z := by
  rcases z with ⟨x, y⟩
  have hφy : DifferentiableAt ℝ (fun s ↦ φ (x, s)) y :=
    (hasDerivAt_sectionY hφ.hasFDerivAt).differentiableAt
  have hΛy : DifferentiableAt ℝ (fun s ↦ Λ (x, s)) y :=
    (hasDerivAt_sectionY hΛ.hasFDerivAt).differentiableAt
  simpa [partialY_apply] using deriv_comp_curve hw hφy hΛy

private lemma coordTransform_partials_eventually {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 w (φ z, Λ z))
    (hφ : ContDiffAt ℝ 2 φ z) (hΛ : ContDiffAt ℝ 2 Λ z) :
    (partialX (fun q ↦ w (φ q, Λ q)) =ᶠ[nhds z]
      fun q ↦ partialX w (φ q, Λ q) * partialX φ q + partialY w (φ q, Λ q) * partialX Λ q) ∧
    (partialY (fun q ↦ w (φ q, Λ q)) =ᶠ[nhds z]
      fun q ↦ partialX w (φ q, Λ q) * partialY φ q + partialY w (φ q, Λ q) * partialY Λ q) := by
  obtain ⟨Uw, hUw, hUw_cd⟩ := hw.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hUw with ⟨Vw, hVwU, hVw_open, hzw⟩
  obtain ⟨Uφ, hUφ, hUφ_cd⟩ := hφ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hUφ with ⟨Vφ, hVφU, hVφ_open, hzφ⟩
  obtain ⟨UΛ, hUΛ, hUΛ_cd⟩ := hΛ.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.mp hUΛ with ⟨VΛ, hVΛU, hVΛ_open, hzΛ⟩
  have hcont_pair : ContinuousAt (fun q ↦ (φ q, Λ q)) z :=
    (hφ.continuousAt).prodMk (hΛ.continuousAt)
  have hdiff : ∀ᶠ q in nhds z,
      DifferentiableAt ℝ w (φ q, Λ q) ∧ DifferentiableAt ℝ φ q ∧ DifferentiableAt ℝ Λ q := by
    filter_upwards [hcont_pair.eventually (hVw_open.mem_nhds hzw),
      hVφ_open.mem_nhds hzφ, hVΛ_open.mem_nhds hzΛ] with q hqw hqφ hqΛ
    exact ⟨((hUw_cd.mono hVwU _ hqw).contDiffAt (hVw_open.mem_nhds hqw)).differentiableAt
        two_ne_zero,
      ((hUφ_cd.mono hVφU _ hqφ).contDiffAt (hVφ_open.mem_nhds hqφ)).differentiableAt two_ne_zero,
      ((hUΛ_cd.mono hVΛU _ hqΛ).contDiffAt (hVΛ_open.mem_nhds hqΛ)).differentiableAt two_ne_zero⟩
  exact ⟨hdiff.mono fun _ ⟨hw1, hφ1, hΛ1⟩ ↦ coordTransform_partialX hw1 hφ1 hΛ1,
    hdiff.mono fun _ ⟨hw1, hφ1, hΛ1⟩ ↦ coordTransform_partialY hw1 hφ1 hΛ1⟩

/-- Second $x$-derivative $u_{xx}$ under a $C^2$ coordinate transformation
$(x, y) \mapsto (\phi(x, y), \Lambda(x, y))$. -/
theorem coordTransform_partialXX {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 w (φ z, Λ z))
    (hφ : ContDiffAt ℝ 2 φ z) (hΛ : ContDiffAt ℝ 2 Λ z) :
    partialXX (fun q ↦ w (φ q, Λ q)) z =
      partialXX w (φ z, Λ z) * partialX φ z ^ 2 +
        2 * partialXY w (φ z, Λ z) * partialX φ z * partialX Λ z +
        partialYY w (φ z, Λ z) * partialX Λ z ^ 2 +
        partialX w (φ z, Λ z) * partialXX φ z +
        partialY w (φ z, Λ z) * partialXX Λ z := by
  have hev := (coordTransform_partials_eventually hw hφ hΛ).1
  rcases z with ⟨x, y⟩
  have hslice : (fun s ↦ partialX (fun q ↦ w (φ q, Λ q)) (s, y)) =ᶠ[nhds x]
      fun s ↦ partialX w (φ (s, y), Λ (s, y)) * partialX φ (s, y) +
        partialY w (φ (s, y), Λ (s, y)) * partialX Λ (s, y) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hev
  have hφx : HasDerivAt (fun s ↦ φ (s, y)) (partialX φ (x, y)) x := by
    rw [partialX_eq_fderiv (hφ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionX (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hΛx : HasDerivAt (fun s ↦ Λ (s, y)) (partialX Λ (x, y)) x := by
    rw [partialX_eq_fderiv (hΛ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionX (hΛ.differentiableAt two_ne_zero).hasFDerivAt
  have hφxx : HasDerivAt (fun s ↦ partialX φ (s, y)) (partialXX φ (x, y)) x := by
    have hp := (contDiffAt_partialX (n := 1) hφ).differentiableAt one_ne_zero
    rw [partialXX_apply, partialX_eq_fderiv hp]
    exact hasDerivAt_sectionX hp.hasFDerivAt
  have hΛxx : HasDerivAt (fun s ↦ partialX Λ (s, y)) (partialXX Λ (x, y)) x := by
    have hp := (contDiffAt_partialX (n := 1) hΛ).differentiableAt one_ne_zero
    rw [partialXX_apply, partialX_eq_fderiv hp]
    exact hasDerivAt_sectionX hp.hasFDerivAt
  have hwx := hasDerivAt_comp_curve
    ((contDiffAt_partialX (n := 1) hw).differentiableAt one_ne_zero) hφx hΛx
  have hwy := hasDerivAt_comp_curve
    ((contDiffAt_partialY (n := 1) hw).differentiableAt one_ne_zero) hφx hΛx
  have htot : HasDerivAt
      (fun s ↦ partialX w (φ (s, y), Λ (s, y)) * partialX φ (s, y) +
        partialY w (φ (s, y), Λ (s, y)) * partialX Λ (s, y)) _ x :=
    (hwx.mul hφxx).add (hwy.mul hΛxx)
  rw [partialXX_apply, partialX_apply, hslice.deriv_eq, htot.deriv,
    ← partialXX_apply w, ← partialXY_apply w, ← partialYX_apply w, ← partialYY_apply w,
    ← partialXY_eq_partialYX hw]
  ring

/-- Mixed second derivative $u_{xy}$ under a $C^2$ coordinate transformation
$(x, y) \mapsto (\phi(x, y), \Lambda(x, y))$. -/
theorem coordTransform_partialXY {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 w (φ z, Λ z))
    (hφ : ContDiffAt ℝ 2 φ z) (hΛ : ContDiffAt ℝ 2 Λ z) :
    partialXY (fun q ↦ w (φ q, Λ q)) z =
      partialXX w (φ z, Λ z) * partialX φ z * partialY φ z +
        partialXY w (φ z, Λ z) * (partialX φ z * partialY Λ z + partialY φ z * partialX Λ z) +
        partialYY w (φ z, Λ z) * partialX Λ z * partialY Λ z +
        partialX w (φ z, Λ z) * partialXY φ z +
        partialY w (φ z, Λ z) * partialXY Λ z := by
  have hev := (coordTransform_partials_eventually hw hφ hΛ).1
  rcases z with ⟨x, y⟩
  have hslice : (fun s ↦ partialX (fun q ↦ w (φ q, Λ q)) (x, s)) =ᶠ[nhds y]
      fun s ↦ partialX w (φ (x, s), Λ (x, s)) * partialX φ (x, s) +
        partialY w (φ (x, s), Λ (x, s)) * partialX Λ (x, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev
  have hφy : HasDerivAt (fun s ↦ φ (x, s)) (partialY φ (x, y)) y := by
    rw [partialY_eq_fderiv (hφ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionY (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hΛy : HasDerivAt (fun s ↦ Λ (x, s)) (partialY Λ (x, y)) y := by
    rw [partialY_eq_fderiv (hΛ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionY (hΛ.differentiableAt two_ne_zero).hasFDerivAt
  have hφxy : HasDerivAt (fun s ↦ partialX φ (x, s)) (partialXY φ (x, y)) y := by
    have hp := (contDiffAt_partialX (n := 1) hφ).differentiableAt one_ne_zero
    rw [partialXY_apply, partialY_eq_fderiv hp]
    exact hasDerivAt_sectionY hp.hasFDerivAt
  have hΛxy : HasDerivAt (fun s ↦ partialX Λ (x, s)) (partialXY Λ (x, y)) y := by
    have hp := (contDiffAt_partialX (n := 1) hΛ).differentiableAt one_ne_zero
    rw [partialXY_apply, partialY_eq_fderiv hp]
    exact hasDerivAt_sectionY hp.hasFDerivAt
  have hwx := hasDerivAt_comp_curve
    ((contDiffAt_partialX (n := 1) hw).differentiableAt one_ne_zero) hφy hΛy
  have hwy := hasDerivAt_comp_curve
    ((contDiffAt_partialY (n := 1) hw).differentiableAt one_ne_zero) hφy hΛy
  have htot : HasDerivAt
      (fun s ↦ partialX w (φ (x, s), Λ (x, s)) * partialX φ (x, s) +
        partialY w (φ (x, s), Λ (x, s)) * partialX Λ (x, s)) _ y :=
    (hwx.mul hφxy).add (hwy.mul hΛxy)
  rw [partialXY_apply, partialY_apply, hslice.deriv_eq, htot.deriv,
    ← partialXX_apply w, ← partialXY_apply w, ← partialYX_apply w, ← partialYY_apply w,
    ← partialXY_eq_partialYX hw]
  ring

/-- Second $y$-derivative $u_{yy}$ under a $C^2$ coordinate transformation
$(x, y) \mapsto (\phi(x, y), \Lambda(x, y))$. -/
theorem coordTransform_partialYY {w φ Λ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hw : ContDiffAt ℝ 2 w (φ z, Λ z))
    (hφ : ContDiffAt ℝ 2 φ z) (hΛ : ContDiffAt ℝ 2 Λ z) :
    partialYY (fun q ↦ w (φ q, Λ q)) z =
      partialXX w (φ z, Λ z) * partialY φ z ^ 2 +
        2 * partialXY w (φ z, Λ z) * partialY φ z * partialY Λ z +
        partialYY w (φ z, Λ z) * partialY Λ z ^ 2 +
        partialX w (φ z, Λ z) * partialYY φ z +
        partialY w (φ z, Λ z) * partialYY Λ z := by
  have hev := (coordTransform_partials_eventually hw hφ hΛ).2
  rcases z with ⟨x, y⟩
  have hslice : (fun s ↦ partialY (fun q ↦ w (φ q, Λ q)) (x, s)) =ᶠ[nhds y]
      fun s ↦ partialX w (φ (x, s), Λ (x, s)) * partialY φ (x, s) +
        partialY w (φ (x, s), Λ (x, s)) * partialY Λ (x, s) :=
    (continuousAt_const.prodMk continuousAt_id).eventually hev
  have hφy : HasDerivAt (fun s ↦ φ (x, s)) (partialY φ (x, y)) y := by
    rw [partialY_eq_fderiv (hφ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionY (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have hΛy : HasDerivAt (fun s ↦ Λ (x, s)) (partialY Λ (x, y)) y := by
    rw [partialY_eq_fderiv (hΛ.differentiableAt two_ne_zero)]
    exact hasDerivAt_sectionY (hΛ.differentiableAt two_ne_zero).hasFDerivAt
  have hφyy : HasDerivAt (fun s ↦ partialY φ (x, s)) (partialYY φ (x, y)) y := by
    have hp := (contDiffAt_partialY (n := 1) hφ).differentiableAt one_ne_zero
    rw [partialYY_apply, partialY_eq_fderiv hp]
    exact hasDerivAt_sectionY hp.hasFDerivAt
  have hΛyy : HasDerivAt (fun s ↦ partialY Λ (x, s)) (partialYY Λ (x, y)) y := by
    have hp := (contDiffAt_partialY (n := 1) hΛ).differentiableAt one_ne_zero
    rw [partialYY_apply, partialY_eq_fderiv hp]
    exact hasDerivAt_sectionY hp.hasFDerivAt
  have hwx := hasDerivAt_comp_curve
    ((contDiffAt_partialX (n := 1) hw).differentiableAt one_ne_zero) hφy hΛy
  have hwy := hasDerivAt_comp_curve
    ((contDiffAt_partialY (n := 1) hw).differentiableAt one_ne_zero) hφy hΛy
  have htot : HasDerivAt
      (fun s ↦ partialX w (φ (x, s), Λ (x, s)) * partialY φ (x, s) +
        partialY w (φ (x, s), Λ (x, s)) * partialY Λ (x, s)) _ y :=
    (hwx.mul hφyy).add (hwy.mul hΛyy)
  rw [partialYY_apply, partialY_apply, hslice.deriv_eq, htot.deriv,
    ← partialXX_apply w, ← partialXY_apply w, ← partialYX_apply w, ← partialYY_apply w,
    ← partialXY_eq_partialYX hw]
  ring

/-- Equivalence of the coordinate-transformation characteristic equation
$F_r (\phi_x / \phi_y)^2 + F_s (\phi_x / \phi_y) + F_t = 0$ along a level curve
$\phi_x x_\lambda + \phi_y y_\lambda = 0$ with $D = F_r y_\lambda^2 - F_s x_\lambda y_\lambda +
F_t x_\lambda^2 = 0$. -/
theorem coordTransform_charCond_iff_charDet {Fr Fs Ft φx φy dx dy : ℝ}
    (hφy : φy ≠ 0) (hdx : dx ≠ 0) (hlevel : φx * dx + φy * dy = 0) :
    (Fr * φx ^ 2 + Fs * φx * φy + Ft * φy ^ 2 = 0 ↔
        Fr * (φx / φy) ^ 2 + Fs * (φx / φy) + Ft = 0) ∧
      φx / φy = -(dy / dx) ∧
      (Fr * (φx / φy) ^ 2 + Fs * (φx / φy) + Ft = 0 ↔ charDet Fr Fs Ft dx dy = 0) := by
  have hratio : φx / φy = -(dy / dx) := by
    rw [div_eq_iff hφy]
    field_simp [hdx]
    linarith
  refine ⟨?_, hratio, ?_⟩
  · constructor <;> intro h
    · field_simp [hφy]; linarith
    · field_simp [hφy] at h; linarith
  · rw [hratio, charDet_apply]
    constructor <;> intro h
    · field_simp [hdx] at h; linarith
    · field_simp [hdx]; linarith

/-! ### 3. Second-Order Strip Systems and Determinantal Compatibility Conditions -/

/-- Matrix formulation of the third-order strip systems: when the total derivatives of $F$ vanish
($F^x + F_r r_x + F_s s_x + F_t t_x = 0$ and $F^y + F_r r_y + F_s s_y + F_t t_y = 0$) along a
$C^3$ solution $u$, $(r_x, s_x, t_x)$ and $(r_y, s_y, t_y)$ satisfy $\mathbf{A} v_x = (-F^x,
r_\lambda, s_\lambda)$ and $\mathbf{A} v_y = (-F^y, s_\lambda, t_\lambda)$. -/
theorem thirdOrder_stripSystem_matrices {u : ℝ × ℝ → ℝ} {γ : BaseCurve} {l : ℝ}
    {Fr Fs Ft Fx Fy : ℝ}
    (hu : ContDiffAt ℝ 3 u (γ.X l, γ.Y l))
    (hX : DifferentiableAt ℝ γ.X l) (hY : DifferentiableAt ℝ γ.Y l)
    (htotX : Fx + Fr * partialX (partialXX u) (γ.X l, γ.Y l) +
      Fs * partialX (partialXY u) (γ.X l, γ.Y l) +
      Ft * partialX (partialYY u) (γ.X l, γ.Y l) = 0)
    (htotY : Fy + Fr * partialY (partialXX u) (γ.X l, γ.Y l) +
      Fs * partialY (partialXY u) (γ.X l, γ.Y l) +
      Ft * partialY (partialYY u) (γ.X l, γ.Y l) = 0) :
    let z := (γ.X l, γ.Y l)
    let A := charJacobianMatrix Fr Fs Ft (deriv γ.X l) (deriv γ.Y l)
    A *ᵥ ![partialX (partialXX u) z, partialX (partialXY u) z, partialX (partialYY u) z] =
        ![-Fx, deriv (fun s ↦ partialXX u (γ.X s, γ.Y s)) l,
          deriv (fun s ↦ partialXY u (γ.X s, γ.Y s)) l] ∧
      A *ᵥ ![partialY (partialXX u) z, partialY (partialXY u) z, partialY (partialYY u) z] =
        ![-Fy, deriv (fun s ↦ partialXY u (γ.X s, γ.Y s)) l,
          deriv (fun s ↦ partialYY u (γ.X s, γ.Y s)) l] := by
  intro z A
  obtain ⟨hr1, hr2⟩ := third_order_strip_r hu hX hY
  obtain ⟨hs1, hs2, hs3⟩ := third_order_strip_s hu hX hY
  obtain ⟨ht1, ht2⟩ := third_order_strip_t hu hX hY
  constructor
  · ext i
    fin_cases i <;>
      simp only [A, z, charJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · linarith
    · rw [hr1, hr2]; ring
    · rw [hs1, hs2]; ring
  · ext i
    fin_cases i <;>
      simp only [A, z, charJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
    · linarith
    · rw [hs1, hs3]; ring
    · rw [ht1, ht2]; ring

/-- Lower-right $2 \times 2$ minor $M_{1,1} = y_\lambda^2$ of `charJacobianMatrix`. -/
theorem minorM11_eq (Fr Fs Ft dx dy : ℝ) :
    ((charJacobianMatrix Fr Fs Ft dx dy).submatrix Fin.succ Fin.succ).det = dy ^ 2 := by
  simp [Matrix.det_fin_two, charJacobianMatrix_def]
  ring

/-- Lower-left $2 \times 2$ minor $M_{1,3} = x_\lambda^2$ of `charJacobianMatrix`. -/
theorem minorM13_eq (Fr Fs Ft dx dy : ℝ) :
    ((charJacobianMatrix Fr Fs Ft dx dy).submatrix Fin.succ Fin.castSucc).det = dx ^ 2 := by
  simp [Matrix.det_fin_two, charJacobianMatrix_def]
  ring

/-- **Determinantal rank $2$ of $\mathbf{A}$ on regular characteristic curves**: whenever
$x_\lambda^2 + y_\lambda^2 \neq 0$ and $D = \det(\mathbf{A}) = 0$, the matrix
`charJacobianMatrix Fr Fs Ft dx dy` has rank $2$. -/
theorem rank_charJacobianMatrix_eq_two {Fr Fs Ft dx dy : ℝ}
    (hreg : dx ^ 2 + dy ^ 2 ≠ 0) (hD : charDet Fr Fs Ft dx dy = 0) :
    (charJacobianMatrix Fr Fs Ft dx dy).rank = 2 := by
  let A := charJacobianMatrix Fr Fs Ft dx dy
  -- Upper bound `A.rank ≤ 2` via nontrivial kernel + rank-nullity:
  obtain ⟨w_ne, hw_ker⟩ := charJacobianMatrix_kernel_witness hreg hD
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin A)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨![dy ^ 2, -dx * dy, dx ^ 2], hw_ker⟩, Subtype.coe_ne_coe.mp w_ne⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
  rw [Module.finrank_fin_fun] at hrn
  have hle : A.rank ≤ 2 := by
    rw [Matrix.rank]
    omega
  -- Lower bound `2 ≤ A.rank` via linearly independent second and third rows:
  have htrans : Aᵀ.rank = A.rank := Matrix.rank_transpose A
  have hge : 2 ≤ Aᵀ.rank := by
    let v1 : Fin 3 → ℝ := fun i ↦ A 1 i
    let v2 : Fin 3 → ℝ := fun i ↦ A 2 i
    have hv1_mem : v1 ∈ LinearMap.range (Matrix.mulVecLin Aᵀ) :=
      ⟨![0, 1, 0], by ext i; simp [v1, Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
    have hv2_mem : v2 ∈ LinearMap.range (Matrix.mulVecLin Aᵀ) :=
      ⟨![0, 0, 1], by ext i; simp [v2, Matrix.vecMul, dotProduct, Fin.sum_univ_three]⟩
    have hlin : LinearIndependent ℝ ![v1, v2] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have h0 := congr_fun hc 0
      have h1 := congr_fun hc 1
      have h2 := congr_fun hc 2
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v1, v2, A, charJacobianMatrix_def,
        Matrix.of_apply, mul_zero, zero_add, add_zero] at h0 h1 h2
      have hc0 : c 0 = 0 := by
        by_cases hdx : dx = 0
        · have hdy : dy ≠ 0 := by intro hdy0; exact hreg (by simp [hdx, hdy0])
          have h1' : c 0 * dy = 0 := by rw [hdx, mul_zero, add_zero] at h1; exact h1
          exact (mul_eq_zero.mp h1').resolve_right hdy
        · exact (mul_eq_zero.mp h0).resolve_right hdx
      have hc1 : c 1 = 0 := by
        by_cases hdx : dx = 0
        · have hdy : dy ≠ 0 := by intro hdy0; exact hreg (by simp [hdx, hdy0])
          exact (mul_eq_zero.mp h2).resolve_right hdy
        · have h1' : c 1 * dx = 0 := by rw [hc0, zero_mul, zero_add] at h1; exact h1
          exact (mul_eq_zero.mp h1').resolve_right hdx
      fin_cases j
      · exact hc0
      · exact hc1
    let g : Fin 2 → LinearMap.range (Matrix.mulVecLin Aᵀ) :=
      ![⟨v1, hv1_mem⟩, ⟨v2, hv2_mem⟩]
    have hg_lin : LinearIndependent ℝ g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      refine (Fintype.linearIndependent_iff.mp hlin) c ?_
      have hval := congrArg Subtype.val hc
      simpa [g, Fin.sum_univ_two] using hval
    have hfin := hg_lin.fintype_card_le_finrank
    simpa [Matrix.rank] using hfin
  dsimp only [A] at hle htrans hge
  omega

/-- The $3 \times 4$ augmented matrix $\mathbf{A}^x$ formed by adjoining $(-F^x, r_\lambda,
s_\lambda)^T$ to $\mathbf{A}$ (and symmetrically $\mathbf{A}^y$ with $(-F^y, s_\lambda,
t_\lambda)^T$). -/
def augMatrix (Fr Fs Ft dx dy b0 b1 b2 : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i k ↦
    match i, k with
    | ⟨0, _⟩, ⟨0, _⟩ => Fr
    | ⟨0, _⟩, ⟨1, _⟩ => Fs
    | ⟨0, _⟩, ⟨2, _⟩ => Ft
    | ⟨0, _⟩, ⟨3, _⟩ => b0
    | ⟨1, _⟩, ⟨0, _⟩ => dx
    | ⟨1, _⟩, ⟨1, _⟩ => dy
    | ⟨1, _⟩, ⟨2, _⟩ => 0
    | ⟨1, _⟩, ⟨3, _⟩ => b1
    | ⟨2, _⟩, ⟨0, _⟩ => 0
    | ⟨2, _⟩, ⟨1, _⟩ => dx
    | ⟨2, _⟩, ⟨2, _⟩ => dy
    | ⟨2, _⟩, ⟨3, _⟩ => b2

/-- Determinant $D_{klm}$ obtained by selecting $0$-based columns $(c_0, c_1, c_2)$ of `augMatrix`
(so paper indices $(1, 3, 4)$ correspond to `!(0, 2, 3)`). -/
def detAugCols (Fr Fs Ft dx dy b0 b1 b2 : ℝ) (cols : Fin 3 → Fin 4) : ℝ :=
  ((augMatrix Fr Fs Ft dx dy b0 b1 b2).submatrix id cols).det

/-- Exact formula for $D^x_{134} = -(F^x x_\lambda y_\lambda + F_r y_\lambda r_\lambda +
F_t x_\lambda s_\lambda)$. -/
theorem detAugX134_eq (Fr Fs Ft dx dy Fx rl sl : ℝ) :
    detAugCols Fr Fs Ft dx dy (-Fx) rl sl ![0, 2, 3] =
      -(Fx * dx * dy + Fr * dy * rl + Ft * dx * sl) := by
  rw [detAugCols, Matrix.det_fin_three, augMatrix]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Exact formula for $D^y_{134} = -(F^y x_\lambda y_\lambda + F_r y_\lambda s_\lambda +
F_t x_\lambda t_\lambda)$. -/
theorem detAugY134_eq (Fr Fs Ft dx dy Fy sl tl : ℝ) :
    detAugCols Fr Fs Ft dx dy (-Fy) sl tl ![0, 2, 3] =
      -(Fy * dx * dy + Fr * dy * sl + Ft * dx * tl) := by
  rw [detAugCols, Matrix.det_fin_three, augMatrix]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Compatibility necessity**: whenever $D = 0$ and $\mathbf{A} v = (b_0, b_1, b_2)^T$ is
solvable, the augmented determinant $D_{134}$ vanishes. -/
theorem compatibility_detAug_eq_zero {Fr Fs Ft dx dy b0 b1 b2 : ℝ} {v : Fin 3 → ℝ}
    (hD : charDet Fr Fs Ft dx dy = 0)
    (hsol : charJacobianMatrix Fr Fs Ft dx dy *ᵥ v = ![b0, b1, b2]) :
    detAugCols Fr Fs Ft dx dy b0 b1 b2 ![0, 2, 3] = 0 := by
  have h0 := congr_fun hsol 0
  have h1 := congr_fun hsol 1
  have h2 := congr_fun hsol 2
  simp only [charJacobianMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [detAugCols, Matrix.det_fin_three, augMatrix]
  simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [charDet_apply] at hD
  rw [← h0, ← h1, ← h2]
  linear_combination -(v 1) * hD

/-- Minor ratio relations $D_{124} = D_{134} (x_\lambda / y_\lambda)$ and
$D_{234} = D_{134} (y_\lambda / x_\lambda)$ whenever $D = 0$ and $x_\lambda, y_\lambda \neq 0$. -/
theorem detAug_minor_ratios {Fr Fs Ft dx dy b0 b1 b2 : ℝ}
    (hD : charDet Fr Fs Ft dx dy = 0) (hdx : dx ≠ 0) (hdy : dy ≠ 0) :
    detAugCols Fr Fs Ft dx dy b0 b1 b2 ![0, 1, 3] =
        detAugCols Fr Fs Ft dx dy b0 b1 b2 ![0, 2, 3] * (dx / dy) ∧
      detAugCols Fr Fs Ft dx dy b0 b1 b2 ![1, 2, 3] =
        detAugCols Fr Fs Ft dx dy b0 b1 b2 ![0, 2, 3] * (dy / dx) := by
  rw [charDet_apply] at hD
  simp only [detAugCols, Matrix.det_fin_three, augMatrix, Matrix.submatrix_apply, id_eq,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · field_simp [hdy]
    linear_combination b2 * hD
  · field_simp [hdx]
    linear_combination b1 * hD

/-! ### 4. Characteristic Roots, Classification, Evolution, and General $t_\beta$ Repair -/

/-- Characteristic quadratic polynomial $D(\mu) = F_r \mu^2 - F_s \mu + F_t$. -/
def charPolyMu (Fr Fs Ft μ : ℝ) : ℝ :=
  Fr * μ ^ 2 - Fs * μ + Ft

@[simp, grind =]
lemma charPolyMu_apply (Fr Fs Ft μ : ℝ) :
    charPolyMu Fr Fs Ft μ = Fr * μ ^ 2 - Fs * μ + Ft := by rfl

/-- Discriminant $\Delta = F_s^2 - 4 F_r F_t$ of `charPolyMu`. -/
def pdeDiscriminant (Fr Fs Ft : ℝ) : ℝ :=
  Fs ^ 2 - 4 * Fr * Ft

@[simp, grind =]
lemma pdeDiscriminant_apply (Fr Fs Ft : ℝ) :
    pdeDiscriminant Fr Fs Ft = Fs ^ 2 - 4 * Fr * Ft := by rfl

/-- Pointwise hyperbolicity $\Delta > 0$. -/
def IsHyperbolicDiscriminant (Fr Fs Ft : ℝ) : Prop := 0 < pdeDiscriminant Fr Fs Ft

@[simp, grind =]
lemma isHyperbolicDiscriminant_iff (Fr Fs Ft : ℝ) :
    IsHyperbolicDiscriminant Fr Fs Ft ↔ 0 < pdeDiscriminant Fr Fs Ft := by rfl

/-- Pointwise parabolicity $\Delta = 0$. -/
def IsParabolicDiscriminant (Fr Fs Ft : ℝ) : Prop := pdeDiscriminant Fr Fs Ft = 0

@[simp, grind =]
lemma isParabolicDiscriminant_iff (Fr Fs Ft : ℝ) :
    IsParabolicDiscriminant Fr Fs Ft ↔ pdeDiscriminant Fr Fs Ft = 0 := by rfl

/-- Pointwise ellipticity $\Delta < 0$. -/
def IsEllipticDiscriminant (Fr Fs Ft : ℝ) : Prop := pdeDiscriminant Fr Fs Ft < 0

@[simp, grind =]
lemma isEllipticDiscriminant_iff (Fr Fs Ft : ℝ) :
    IsEllipticDiscriminant Fr Fs Ft ↔ pdeDiscriminant Fr Fs Ft < 0 := by rfl

/-- First characteristic root $a = (F_s + \sqrt{\Delta}) / (2 F_r)$. -/
noncomputable def charRootA (Fr Fs Ft : ℝ) : ℝ :=
  (Fs + Real.sqrt (pdeDiscriminant Fr Fs Ft)) / (2 * Fr)

@[simp, grind =]
lemma charRootA_apply (Fr Fs Ft : ℝ) :
    charRootA Fr Fs Ft = (Fs + Real.sqrt (pdeDiscriminant Fr Fs Ft)) / (2 * Fr) := by rfl

/-- Second characteristic root $b = (F_s - \sqrt{\Delta}) / (2 F_r)$. -/
noncomputable def charRootB (Fr Fs Ft : ℝ) : ℝ :=
  (Fs - Real.sqrt (pdeDiscriminant Fr Fs Ft)) / (2 * Fr)

@[simp, grind =]
lemma charRootB_apply (Fr Fs Ft : ℝ) :
    charRootB Fr Fs Ft = (Fs - Real.sqrt (pdeDiscriminant Fr Fs Ft)) / (2 * Fr) := by rfl

/-- When $\Delta > 0$ and $F_r \neq 0$, `charRootA` and `charRootB` are distinct real roots of
$D(\mu) = 0$. -/
theorem charRoots_solve_and_ne {Fr Fs Ft : ℝ} (hFr : Fr ≠ 0)
    (hΔ : IsHyperbolicDiscriminant Fr Fs Ft) :
    charPolyMu Fr Fs Ft (charRootA Fr Fs Ft) = 0 ∧
      charPolyMu Fr Fs Ft (charRootB Fr Fs Ft) = 0 ∧
      charRootA Fr Fs Ft ≠ charRootB Fr Fs Ft := by
  have hsq : Real.sqrt (pdeDiscriminant Fr Fs Ft) ^ 2 = Fs ^ 2 - 4 * Fr * Ft :=
    Real.sq_sqrt hΔ.le
  have hpos : 0 < Real.sqrt (pdeDiscriminant Fr Fs Ft) := Real.sqrt_pos.mpr hΔ
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [charPolyMu, charRootA]
    field_simp [hFr]
    linear_combination hsq
  · dsimp only [charPolyMu, charRootB]
    field_simp [hFr]
    linear_combination hsq
  · intro heq
    dsimp only [charRootA, charRootB] at heq
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero hFr) (mul_ne_zero two_ne_zero hFr)] at heq
    have hmul : (Fs + Real.sqrt (pdeDiscriminant Fr Fs Ft)) * (2 * Fr) =
        (Fs - Real.sqrt (pdeDiscriminant Fr Fs Ft)) * (2 * Fr) := heq
    have hsub := mul_right_cancel₀ (mul_ne_zero two_ne_zero hFr) hmul
    linarith

/-- Vieta relations $a + b = F_s / F_r$ and $a b = F_t / F_r$ for $\Delta \ge 0$, $F_r \neq 0$. -/
theorem vieta_charRoots {Fr Fs Ft : ℝ} (hFr : Fr ≠ 0) (hΔ : 0 ≤ pdeDiscriminant Fr Fs Ft) :
    charRootA Fr Fs Ft + charRootB Fr Fs Ft = Fs / Fr ∧
      charRootA Fr Fs Ft * charRootB Fr Fs Ft = Ft / Fr := by
  have hsq : Real.sqrt (pdeDiscriminant Fr Fs Ft) ^ 2 = Fs ^ 2 - 4 * Fr * Ft := Real.sq_sqrt hΔ
  dsimp only [charRootA, charRootB]
  constructor
  · field_simp [hFr]; ring
  · field_simp [hFr]; linear_combination -hsq

/-- Reconstruction of $(F_t, F_s, F_r)$ from $(a, b, \Delta)$ for $\Delta > 0$, $F_r \neq 0$. -/
theorem Fr_Fs_Ft_of_roots {Fr Fs Ft : ℝ} (hFr : Fr ≠ 0)
    (hΔ : IsHyperbolicDiscriminant Fr Fs Ft) :
    let a := charRootA Fr Fs Ft
    let b := charRootB Fr Fs Ft
    let sΔ := Real.sqrt (pdeDiscriminant Fr Fs Ft)
    Ft = a * b / (a - b) * sΔ ∧
      Fs = (a + b) / (a - b) * sΔ ∧
      Fr = 1 / (a - b) * sΔ := by
  intro a b sΔ
  have hpos : 0 < sΔ := Real.sqrt_pos.mpr hΔ
  have hsΔ_ne : sΔ ≠ 0 := hpos.ne'
  have hab_diff : a - b = sΔ / Fr := by
    dsimp only [a, b, charRootA, charRootB, sΔ]
    field_simp [hFr]
    ring
  have hab_ne : a - b ≠ 0 := by
    rw [hab_diff]
    exact div_ne_zero hsΔ_ne hFr
  obtain ⟨hsum, hprod⟩ := vieta_charRoots hFr hΔ.le
  dsimp only [a, b] at hsum hprod ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hab_diff, hprod]; field_simp [hFr, hsΔ_ne]
  · rw [hab_diff, hsum]; field_simp [hFr, hsΔ_ne]
  · rw [hab_diff]; field_simp [hFr, hsΔ_ne]

/-- Scaling relations $F_r = \kappa^\alpha x_\alpha$,
$F_s = \kappa^\alpha y_\alpha + b \kappa^\alpha x_\alpha$, and
$F_t = b \kappa^\alpha y_\alpha$ along an $\alpha$-characteristic. -/
theorem kappa_relations_alpha {Fr Fs Ft κ : ℝ} (hFr : Fr ≠ 0) (hκ : κ ≠ 0)
    (hΔ : 0 ≤ pdeDiscriminant Fr Fs Ft) :
    let a := charRootA Fr Fs Ft
    let b := charRootB Fr Fs Ft
    let xα := Fr / κ
    let yα := a * (Fr / κ)
    Fr = κ * xα ∧ Fs = κ * yα + b * κ * xα ∧ Ft = b * κ * yα := by
  intro a b xα yα
  obtain ⟨hsum, hprod⟩ := vieta_charRoots hFr hΔ
  refine ⟨by dsimp [xα]; field_simp [hκ], ?_, ?_⟩
  · dsimp only [xα, yα, a, b]
    have hFs : Fs = (charRootA Fr Fs Ft + charRootB Fr Fs Ft) * Fr := by
      rw [hsum]; field_simp [hFr]
    conv_lhs => rw [hFs]
    field_simp [hκ]
  · dsimp only [yα, a, b]
    have hFt : Ft = charRootA Fr Fs Ft * charRootB Fr Fs Ft * Fr := by
      rw [hprod]; field_simp [hFr]
    conv_lhs => rw [hFt]
    field_simp [hκ]

/-- **Rank-nullity parameterization of the $2 \times 3$ compatibility system**: for $F_r, F_t,
x_\alpha, y_\alpha \neq 0$, a triple $(r_\alpha, s_\alpha, t_\alpha)$ satisfies
$F_r y_\alpha r_\alpha + F_t x_\alpha s_\alpha = -x_\alpha y_\alpha F^x$ and
$F_r y_\alpha s_\alpha + F_t x_\alpha t_\alpha = -x_\alpha y_\alpha F^y$ if and only if there exists
$\theta^\alpha \in \mathbb{R}$ (namely $\theta^\alpha = -s_\alpha$) such that
$r_\alpha = -F^x x_\alpha / F_r + \theta^\alpha (F_t x_\alpha / (F_r y_\alpha))$,
$s_\alpha = -\theta^\alpha$, and
$t_\alpha = -F^y y_\alpha / F_t + \theta^\alpha (F_r y_\alpha / (F_t x_\alpha))$. -/
theorem compatibility_rst_iff_rankNullity {Fr Ft xα yα Fx Fy rα sα tα : ℝ}
    (hFr : Fr ≠ 0) (hFt : Ft ≠ 0) (hxα : xα ≠ 0) (hyα : yα ≠ 0) :
    (Fr * yα * rα + Ft * xα * sα = -xα * yα * Fx ∧
      Fr * yα * sα + Ft * xα * tα = -xα * yα * Fy) ↔
      ∃ θ : ℝ,
        rα = -(Fx * xα / Fr) + θ * (Ft * xα / (Fr * yα)) ∧
        sα = -θ ∧
        tα = -(Fy * yα / Ft) + θ * (Fr * yα / (Ft * xα)) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨-sα, ?_, by ring, ?_⟩
    · field_simp [hFr, hyα]; linarith
    · field_simp [hFt, hxα]; linarith
  · rintro ⟨θ, rfl, rfl, rfl⟩
    constructor
    · field_simp [hFr, hyα]; ring
    · field_simp [hFt, hxα]; ring

/-- **Sharp repaired $\beta$-characteristic $t_\beta$ evolution**: along a $\beta$-characteristic
where $x_\beta = F_r / \kappa^\beta$, $y_\beta = b F_r / \kappa^\beta$, $F_t = a b F_r$, and
$s_\beta = -\theta^\beta$ (with non-zero $F_r, a, b, \kappa^\beta$), the second compatibility
equation holds if and only if $t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{\kappa^\beta}
F^y\right)$. -/
theorem general_t_beta_repaired {Fr Ft a b κ Fy θ tβ : ℝ}
    (hFr : Fr ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hκ : κ ≠ 0) (hFt : Ft = a * b * Fr) :
    let xβ := Fr / κ
    let yβ := b * (Fr / κ)
    let sβ := -θ
    Fr * yβ * sβ + Ft * xβ * tβ = -xβ * yβ * Fy ↔
      tβ = (1 / a) * (θ - (1 / κ) * Fy) := by
  intro xβ yβ sβ
  dsimp only [xβ, yβ, sβ]
  rw [hFt]
  constructor <;> intro h
  · have hbFr : b * Fr ^ 2 ≠ 0 := mul_ne_zero hb (pow_ne_zero 2 hFr)
    have hzero : b * Fr ^ 2 * (a * κ * tβ - (κ * θ - Fy)) = 0 := by
      calc
        b * Fr ^ 2 * (a * κ * tβ - (κ * θ - Fy))
          = κ ^ 2 * ((Fr * (b * (Fr / κ)) * -θ + a * b * Fr * (Fr / κ) * tβ) -
              -(Fr / κ) * (b * (Fr / κ)) * Fy) := by
            field_simp [hκ]
            ring
        _ = 0 := by rw [sub_eq_zero.mpr h, mul_zero]
    have hlin : a * κ * tβ - (κ * θ - Fy) = 0 := (mul_eq_zero.mp hzero).resolve_left hbFr
    field_simp [ha, hκ]
    linarith
  · rw [h]
    field_simp [ha, hκ]
    ring

/-- **Non-vacuity witness for the general $\beta$-characteristic setting**: the smooth hyperbolic
Monge–Ampère solution $u(x, y) = x^3 y^2 + 1$, $f(x, y) = 2\sqrt{6}\, x^2 y$ at $(1, 1)$ satisfies
all standing non-degeneracy hypotheses ($\Delta > 0$, $F_r \neq 0$, $F_t \neq 0$, $a \neq 0$,
$b \neq 0$, $a \neq b$, $\kappa^\beta = F_r \neq 0$). -/
theorem general_t_beta_nonvacuous :
    ∃ (u f : ℝ × ℝ → ℝ) (z : ℝ × ℝ),
      IsIntegralSurface (hyperbolicMAOp f) (Set.Icc 1 2 ×ˢ Set.Icc 1 2) u ∧
      z ∈ Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2 ∧
      0 < f z ∧
      IsHyperbolicDiscriminant (partialYY u z) (-2 * partialXY u z) (partialXX u z) ∧
      partialYY u z ≠ 0 ∧ partialXX u z ≠ 0 ∧
      charRootA (partialYY u z) (-2 * partialXY u z) (partialXX u z) ≠ 0 ∧
      charRootB (partialYY u z) (-2 * partialXY u z) (partialXX u z) ≠ 0 ∧
      pdeFy (hyperbolicMAOp f) (jet2Of u z) ≠ 0 := by
  let u : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ 3 * q.2 ^ 2 + 1
  let f : ℝ × ℝ → ℝ := fun q ↦ 2 * Real.sqrt 6 * q.1 ^ 2 * q.2
  have hpx : ∀ q : ℝ × ℝ, partialX u q = 3 * q.1 ^ 2 * q.2 ^ 2 := fun ⟨x, y⟩ ↦ by
    rw [partialX_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ s ^ 3 * y ^ 2 + 1) (3 * x ^ 2 * y ^ 2) x := by
      simpa using (((hasDerivAt_pow 3 x).mul_const (y ^ 2)).add_const 1)
    exact hd.deriv
  have hpy : ∀ q : ℝ × ℝ, partialY u q = 2 * q.1 ^ 3 * q.2 := fun ⟨x, y⟩ ↦ by
    rw [partialY_apply]
    have hd : HasDerivAt (fun s : ℝ ↦ x ^ 3 * s ^ 2 + 1) (2 * x ^ 3 * y) y := by
      have h1 := ((hasDerivAt_pow 2 y).const_mul (x ^ 3)).add_const 1
      convert h1 using 1; ring
    exact hd.deriv
  have hr : ∀ q : ℝ × ℝ, partialXX u q = 6 * q.1 * q.2 ^ 2 := fun ⟨x, y⟩ ↦ by
    rw [partialXX_apply, partialX_apply]
    have heq : (fun s ↦ partialX u (s, y)) = fun s ↦ 3 * s ^ 2 * y ^ 2 := by
      ext s; exact hpx (s, y)
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 * y ^ 2) (6 * x * y ^ 2) x := by
      have h1 := ((hasDerivAt_pow 2 x).const_mul (3 : ℝ)).mul_const (y ^ 2)
      convert h1 using 1; ring
    exact hd.deriv
  have hs : ∀ q : ℝ × ℝ, partialXY u q = 6 * q.1 ^ 2 * q.2 := fun ⟨x, y⟩ ↦ by
    rw [partialXY_apply, partialY_apply]
    have heq : (fun s ↦ partialX u (x, s)) = fun s ↦ 3 * x ^ 2 * s ^ 2 := by
      ext s; exact hpx (x, s)
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ 3 * x ^ 2 * s ^ 2) (6 * x ^ 2 * y) y := by
      have h1 := (hasDerivAt_pow 2 y).const_mul (3 * x ^ 2)
      convert h1 using 1; ring
    exact hd.deriv
  have ht : ∀ q : ℝ × ℝ, partialYY u q = 2 * q.1 ^ 3 := fun ⟨x, y⟩ ↦ by
    rw [partialYY_apply, partialY_apply]
    have heq : (fun s ↦ partialY u (x, s)) = fun s ↦ 2 * x ^ 3 * s := by
      ext s; exact hpy (x, s)
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * x ^ 3 * s) (2 * x ^ 3) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * x ^ 3)
    exact hd.deriv
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨u, f, (1, 1), ?_, ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [isIntegralSurface_hyperbolicMAOp_iff, isHyperbolicMASol_iff]
    intro q _
    rw [mongeAmpereDet_apply, hr q, hs q, ht q]
    dsimp only [f]
    calc
      6 * q.1 * q.2 ^ 2 * (2 * q.1 ^ 3) - (6 * q.1 ^ 2 * q.2) ^ 2 +
          (2 * Real.sqrt 6 * q.1 ^ 2 * q.2) ^ 2
        = (-24 + 4 * Real.sqrt 6 ^ 2) * q.1 ^ 4 * q.2 ^ 2 := by ring
      _ = 0 := by rw [hsq6]; ring
  · dsimp only [f]; positivity
  · rw [IsHyperbolicDiscriminant, pdeDiscriminant_apply, hr (1, 1), hs (1, 1), ht (1, 1)]
    norm_num
  · rw [ht (1, 1)]; norm_num
  · rw [hr (1, 1)]; norm_num
  · obtain ⟨_, _, hne⟩ := charRoots_solve_and_ne (Fr := partialYY u (1, 1))
      (Fs := -2 * partialXY u (1, 1)) (Ft := partialXX u (1, 1))
      (by rw [ht (1, 1)]; norm_num)
      (by rw [IsHyperbolicDiscriminant, pdeDiscriminant_apply, hr (1, 1), hs (1, 1), ht (1, 1)]
          norm_num)
    obtain ⟨_, hprod⟩ := vieta_charRoots (Fr := partialYY u (1, 1))
      (Fs := -2 * partialXY u (1, 1)) (Ft := partialXX u (1, 1))
      (by rw [ht (1, 1)]; norm_num)
      (by rw [pdeDiscriminant_apply, hr (1, 1), hs (1, 1), ht (1, 1)]; norm_num)
    intro ha0
    rw [ha0, zero_mul, hr (1, 1), ht (1, 1)] at hprod
    norm_num at hprod
  · obtain ⟨_, hprod⟩ := vieta_charRoots (Fr := partialYY u (1, 1))
      (Fs := -2 * partialXY u (1, 1)) (Ft := partialXX u (1, 1))
      (by rw [ht (1, 1)]; norm_num)
      (by rw [pdeDiscriminant_apply, hr (1, 1), hs (1, 1), ht (1, 1)]; norm_num)
    intro hb0
    rw [hb0, mul_zero, hr (1, 1), ht (1, 1)] at hprod
    norm_num at hprod
  · simp only [pdeFy_apply, hyperbolicMAOp_apply, jet2Of_x, jet2Of_y, jet2Of_r, jet2Of_s,
      jet2Of_t, f]
    have hd : HasDerivAt
        (fun v : ℝ ↦ partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2 +
          (2 * Real.sqrt 6 * (1 : ℝ) ^ 2 * v) ^ 2) 48 1 := by
      have hfun : (fun v : ℝ ↦ partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2 +
          (2 * Real.sqrt 6 * (1 : ℝ) ^ 2 * v) ^ 2) =
          fun v ↦ (partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2) +
            24 * v ^ 2 := by
        ext v
        calc
          partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2 +
              (2 * Real.sqrt 6 * (1 : ℝ) ^ 2 * v) ^ 2
            = (partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2) +
                4 * Real.sqrt 6 ^ 2 * v ^ 2 := by ring
          _ = _ := by rw [hsq6]; ring
      rw [hfun]
      have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul 24).const_add
        (partialXX u (1, 1) * partialYY u (1, 1) - partialXY u (1, 1) ^ 2)
      convert h1 using 1; norm_num
    rw [hd.deriv]
    norm_num

/-- **Counterexample to the literal $t_\beta$ formula with repeated $1/a$ factor**: for
non-degenerate characteristic parameters satisfying all standing hyperbolicity and compatibility
hypotheses, the literal expression $\frac{1}{a}\left(\theta^\beta - \frac{1}{a \kappa^\beta}
F^y\right)$ strictly disagrees with the actual compatibility solution
$t_\beta = \frac{1}{a}\left(\theta^\beta - \frac{1}{\kappa^\beta} F^y\right)$. -/
theorem counterexample_general_t_beta_literal :
    ∃ (Fr Ft a b κ Fy θ tβ : ℝ),
      Fr ≠ 0 ∧ Ft = a * b * Fr ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ κ = Fr ∧
      Fr * (b * (Fr / κ)) * (-θ) + Ft * (Fr / κ) * tβ = -(Fr / κ) * (b * (Fr / κ)) * Fy ∧
      tβ ≠ (1 / a) * (θ - (1 / (a * κ)) * Fy) := by
  refine ⟨2, -6, -1, 3, 2, 48, 0, 24, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, rfl, by norm_num, by norm_num⟩

end Papers.arxiv_2104_11659

end
