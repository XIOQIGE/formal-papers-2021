module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bijan Bagchi, Rahul Ghosh, "Dirac
   Hamiltonian in a supersymmetric framework", arXiv:2101.03922,
   https://arxiv.org/abs/2101.03922, DOI: https://doi.org/10.1063/5.0043854. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Massless Dirac Electrons in Magnetic Fields: Operator & Quasi-Hamiltonian

Formalization of Section 4 (Eqs. 4.1--4.10) of Bijan Bagchi and Rahul Ghosh, *Dirac Hamiltonian
in a supersymmetric framework* (`main.tex`, lines 218--258):
1. Coordinate partial derivatives `partialX`, `partialY`, `partialX2`, `partialY2` and Schwarz
   symmetry `partialX_partialY_eq_partialY_partialX` on $C^2(\mathbb{R}^2)$.
2. Planar massless Dirac Hamiltonian $H_P$ (`planarDiracMinimalCouplingOp`, `planarDiracOp`),
   graphene Fermi velocity $v_F = c / 300$ (`grapheneFermiVelocity`), and Landau-gauge matrix
   equivalence (`planarDiracMinimalCouplingOp_landauGauge_eq_planarDiracOp`).
3. Planar quadratic quasi-Hamiltonian $\mathcal{K} = H_P^2 + 2\gamma H_P + \delta$
   (`planarQuasiOp`), matrix component expansions $\mathcal{K}_{11}, \mathcal{K}_{12},
   \mathcal{K}_{21}, \mathcal{K}_{22}$ (`planarQuasiOp_apply_zero`, `planarQuasiOp_apply_one`,
   `planarQuasiOp_eval`), constant-scalar diagonal reduction (`planarQuasiOp_const_scalar_diag`),
   and zero-scalar shift $S = 0, \gamma = 0, \delta = -C^2/4$ (`planarQuasiOp_zero_scalar_shift`).

The separated plane-wave ansatz, coupled radial system, and disentangled partner Schrödinger
equations (Eqs. 4.11--4.15) are formalized in `Papers.arxiv_2101_03922.PlanarDiracSeparated`.

## Main declarations

- `Papers.arxiv_2101_03922.partialX`, `Papers.arxiv_2101_03922.partialY`,
  `Papers.arxiv_2101_03922.partialX2`, `Papers.arxiv_2101_03922.partialY2`,
  `Papers.arxiv_2101_03922.partialX_partialY_eq_partialY_partialX`: coordinate partial
  derivatives and Schwarz symmetry on $C^2(\mathbb{R}^2)$.
- `Papers.arxiv_2101_03922.grapheneFermiVelocity`,
  `Papers.arxiv_2101_03922.planarHolomorphicDeriv`,
  `Papers.arxiv_2101_03922.planarAntiholomorphicDeriv`,
  `Papers.arxiv_2101_03922.planarMagneticSuperpot`,
  `Papers.arxiv_2101_03922.planarDiracMinimalCouplingOp`,
  `Papers.arxiv_2101_03922.planarDiracOp`,
  `Papers.arxiv_2101_03922.planarDiracMinimalCouplingOp_landauGauge_eq_planarDiracOp`,
  `Papers.arxiv_2101_03922.planarDiracOp_graphene`: minimally coupled and Landau-gauge planar
  Dirac Hamiltonians.
- `Papers.arxiv_2101_03922.planarQuasiOp`, `Papers.arxiv_2101_03922.planarCovariantYOp`,
  `Papers.arxiv_2101_03922.planarQuasiK11`, `Papers.arxiv_2101_03922.planarQuasiK12`,
  `Papers.arxiv_2101_03922.planarQuasiK21`, `Papers.arxiv_2101_03922.planarQuasiK22`,
  `Papers.arxiv_2101_03922.planarQuasiOp_apply_zero`,
  `Papers.arxiv_2101_03922.planarQuasiOp_apply_one`,
  `Papers.arxiv_2101_03922.planarQuasiOp_eval`,
  `Papers.arxiv_2101_03922.planarQuasiOp_const_scalar_diag`,
  `Papers.arxiv_2101_03922.planarQuasiOp_zero_scalar_shift`: planar quasi-Hamiltonian and its
  explicit matrix expansion and diagonal reductions.

## Source correspondence

- Eqs. (4.1)--(4.2) (`main.tex` lines 225--233): `grapheneFermiVelocity`,
  `planarDiracMinimalCouplingOp`, `planarHolomorphicDeriv`, `planarAntiholomorphicDeriv`,
  `planarMagneticSuperpot`, `planarDiracOp`,
  `planarDiracMinimalCouplingOp_landauGauge_eq_planarDiracOp`, `planarDiracOp_graphene`.
- Eqs. (4.3)--(4.7) (`main.tex` lines 236--244): `planarQuasiOp`, `planarQuasiK11`,
  `planarQuasiK12`, `planarQuasiK21`, `planarQuasiK22`, `planarQuasiOp_apply_zero`,
  `planarQuasiOp_apply_one`, `planarQuasiOp_eval`.
- Eqs. (4.8)--(4.10) (`main.tex` lines 248--257): `planarQuasiK12_eq_zero_of_const_zero`,
  `planarQuasiK21_eq_zero_of_const_zero`, `planarQuasiOp_const_scalar_diag`,
  `planarQuasiOp_zero_scalar_shift`.

## Formalization Notes

None in Eqs. (4.1)--(4.10). See `Papers.arxiv_2101_03922.PlanarDiracSeparated` for errata in
Eqs. (4.12) and (4.15).
-/

@[expose] public section

namespace Papers.arxiv_2101_03922

section PartialOperators

/-- First partial derivative $\partial_x f(x, y) = \frac{\partial f}{\partial x}(x, y)$. -/
noncomputable def partialX (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := deriv (fun u ↦ f u y) x
lemma partialX_def (f : ℝ → ℝ → ℂ) : partialX f = fun x y ↦ deriv (fun u ↦ f u y) x := rfl
@[simp, grind =] lemma partialX_apply (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialX f x y = deriv (fun u ↦ f u y) x := rfl

/-- First partial derivative $\partial_y f(x, y) = \frac{\partial f}{\partial y}(x, y)$. -/
noncomputable def partialY (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := deriv (fun v ↦ f x v) y
lemma partialY_def (f : ℝ → ℝ → ℂ) : partialY f = fun x y ↦ deriv (fun v ↦ f x v) y := rfl
@[simp, grind =] lemma partialY_apply (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialY f x y = deriv (fun v ↦ f x v) y := rfl

/-- Second partial derivative $\partial_x^2 f(x, y) = \partial_x(\partial_x f)(x, y)$. -/
noncomputable def partialX2 (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := partialX (partialX f) x y
lemma partialX2_def (f : ℝ → ℝ → ℂ) : partialX2 f = fun x y ↦ partialX (partialX f) x y := rfl
@[simp, grind =] lemma partialX2_apply (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialX2 f x y = partialX (partialX f) x y := rfl

/-- Second partial derivative $\partial_y^2 f(x, y) = \partial_y(\partial_y f)(x, y)$. -/
noncomputable def partialY2 (f : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ := partialY (partialY f) x y
lemma partialY2_def (f : ℝ → ℝ → ℂ) : partialY2 f = fun x y ↦ partialY (partialY f) x y := rfl
@[simp, grind =] lemma partialY2_apply (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialY2 f x y = partialY (partialY f) x y := rfl

private lemma deriv_const_mul_uncond (c : ℂ) (ψ : ℝ → ℂ) (x : ℝ) :
    deriv (fun u ↦ c * ψ u) x = c * deriv ψ x := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · by_cases hψ : DifferentiableAt ℝ ψ x
    · exact deriv_const_mul c hψ
    · have hcψ : ¬ DifferentiableAt ℝ (fun u ↦ c * ψ u) x := by
        intro h; apply hψ
        exact (h.const_mul c⁻¹).congr_of_eventuallyEq (.of_forall fun u ↦ by simp [hc])
      rw [deriv_zero_of_not_differentiableAt hcψ, deriv_zero_of_not_differentiableAt hψ, mul_zero]

private lemma partialX_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialX (fun u v ↦ c * f u v) x y = c * partialX f x y :=
  deriv_const_mul_uncond c (fun u ↦ f u y) x

private lemma partialY_const_mul (c : ℂ) (f : ℝ → ℝ → ℂ) (x y : ℝ) :
    partialY (fun u v ↦ c * f u v) x y = c * partialY f x y :=
  deriv_const_mul_uncond c (fun v ↦ f x v) y

private lemma hasDerivAt_ofReal_comp {a : ℝ → ℝ} {a' x : ℝ} (ha : HasDerivAt a a' x) :
    HasDerivAt (fun u : ℝ ↦ (a u : ℂ)) (a' : ℂ) x :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x ha

private lemma partialX_mul_left_real {a : ℝ → ℝ} {f : ℝ → ℝ → ℂ} {x y : ℝ}
    (ha : DifferentiableAt ℝ a x) (hf : DifferentiableAt ℝ (fun u ↦ f u y) x) :
    partialX (fun u v ↦ (a u : ℂ) * f u v) x y =
      ((deriv a x : ℝ) : ℂ) * f x y + (a x : ℂ) * partialX f x y :=
  ((hasDerivAt_ofReal_comp ha.hasDerivAt).mul hf.hasDerivAt).deriv

private lemma hasDerivAt_prod_left (x y : ℝ) : HasDerivAt (fun u : ℝ ↦ (u, y)) (1, 0) x :=
  (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)

private lemma hasDerivAt_prod_right (x y : ℝ) : HasDerivAt (fun v : ℝ ↦ (x, v)) (0, 1) y :=
  (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)

private lemma partialX_eq_fderiv_fst {f : ℝ → ℝ → ℂ}
    (hf : Differentiable ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x y : ℝ) :
    partialX f x y = fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) (1, 0) := by
  have hd := (hf (x, y)).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_prod_left x y)
  simpa [partialX_apply, Function.comp_def] using hd.deriv

private lemma partialY_eq_fderiv_snd {f : ℝ → ℝ → ℂ}
    (hf : Differentiable ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x y : ℝ) :
    partialY f x y = fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x, y) (0, 1) := by
  have hd := (hf (x, y)).hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prod_right x y)
  simpa [partialY_apply, Function.comp_def] using hd.deriv

private lemma contDiff2_diff {f : ℝ → ℝ → ℂ} (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2)) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) := hf.differentiable two_ne_zero

private lemma contDiff2_diff_fderiv_apply {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (v : ℝ × ℝ) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ f q.1 q.2) p v) :=
  ((hf.fderiv_right le_rfl).differentiable one_ne_zero).clm_apply (differentiable_const v)

private lemma diff_fst_at {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (x y : ℝ) :
    DifferentiableAt ℝ (fun u ↦ g (u, y)) x :=
  (hg (x, y)).comp x ((differentiable_id.prodMk (differentiable_const y)) x)

private lemma diff_snd_at {g : ℝ × ℝ → ℂ} (hg : Differentiable ℝ g) (x y : ℝ) :
    DifferentiableAt ℝ (fun v ↦ g (x, v)) y :=
  (hg (x, y)).comp y (((differentiable_const x).prodMk differentiable_id) y)

/-- Schwarz symmetry of mixed second partial derivatives: for any $C^2(\mathbb{R}^2, \mathbb{C})$
function $f$, $\partial_x \partial_y f(x, y) = \partial_y \partial_x f(x, y)$. -/
theorem partialX_partialY_eq_partialY_partialX {f : ℝ → ℝ → ℂ}
    (hf : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ f p.1 p.2)) (x y : ℝ) :
    partialX (partialY f) x y = partialY (partialX f) x y := by
  set g : ℝ × ℝ → ℂ := fun p ↦ f p.1 p.2
  have hg1 := contDiff2_diff hf
  have hfd := (hf.fderiv_right le_rfl).differentiable one_ne_zero
  have hpy : (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) = fun p ↦ fderiv ℝ g p (0, 1) := by
    ext p; exact partialY_eq_fderiv_snd hg1 p.1 p.2
  have hpx : (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) = fun p ↦ fderiv ℝ g p (1, 0) := by
    ext p; exact partialX_eq_fderiv_fst hg1 p.1 p.2
  have h1 : partialX (partialY f) x y = fderiv ℝ (fderiv ℝ g) (x, y) (1, 0) (0, 1) := by
    rw [partialX_eq_fderiv_fst (by rw [hpy]; exact contDiff2_diff_fderiv_apply hf (0, 1)) x y]
    have hclm : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (0, 1))
        ((fderiv ℝ (fderiv ℝ g) (x, y)).flip (0, 1)) (x, y) := by
      simpa using (hfd (x, y)).hasFDerivAt.clm_apply (hasFDerivAt_const (0, 1) (x, y))
    rw [show fderiv ℝ (fun p : ℝ × ℝ ↦ partialY f p.1 p.2) (x, y) =
      (fderiv ℝ (fderiv ℝ g) (x, y)).flip (0, 1) by rw [hpy]; exact hclm.fderiv]; rfl
  have h2 : partialY (partialX f) x y = fderiv ℝ (fderiv ℝ g) (x, y) (0, 1) (1, 0) := by
    rw [partialY_eq_fderiv_snd (by rw [hpx]; exact contDiff2_diff_fderiv_apply hf (1, 0)) x y]
    have hclm : HasFDerivAt (fun p : ℝ × ℝ ↦ fderiv ℝ g p (1, 0))
        ((fderiv ℝ (fderiv ℝ g) (x, y)).flip (1, 0)) (x, y) := by
      simpa using (hfd (x, y)).hasFDerivAt.clm_apply (hasFDerivAt_const (1, 0) (x, y))
    rw [show fderiv ℝ (fun p : ℝ × ℝ ↦ partialX f p.1 p.2) (x, y) =
      (fderiv ℝ (fderiv ℝ g) (x, y)).flip (1, 0) by rw [hpx]; exact hclm.fderiv]; rfl
  rw [h1, h2]
  exact (hf.contDiffAt).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2) (1, 0) (0, 1)

end PartialOperators

section PlanarDiracHamiltonian

/-- Effective Fermi velocity $v_F = c / 300$ of low-energy charge carriers in graphene. -/
noncomputable def grapheneFermiVelocity (c : ℝ) : ℝ := c / 300
lemma grapheneFermiVelocity_def (c : ℝ) : grapheneFermiVelocity c = c / 300 := rfl
@[simp, grind =] lemma grapheneFermiVelocity_apply (c : ℝ) :
    grapheneFermiVelocity c = c / 300 := rfl

/-- Holomorphic first-order operator $D = -i\hbar v_F (\partial_x - i\partial_y)$. -/
noncomputable def planarHolomorphicDeriv (vF ℏ : ℝ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y - Complex.I * partialY φ x y)
lemma planarHolomorphicDeriv_def (vF ℏ : ℝ) :
    planarHolomorphicDeriv vF ℏ = fun φ x y ↦
      -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y - Complex.I * partialY φ x y) := rfl
@[simp, grind =] lemma planarHolomorphicDeriv_apply (vF ℏ : ℝ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarHolomorphicDeriv vF ℏ φ x y =
      -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y - Complex.I * partialY φ x y) := rfl

/-- Antiholomorphic first-order operator $D^* = -i\hbar v_F (\partial_x + i\partial_y)$. -/
noncomputable def planarAntiholomorphicDeriv (vF ℏ : ℝ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y + Complex.I * partialY φ x y)
lemma planarAntiholomorphicDeriv_def (vF ℏ : ℝ) :
    planarAntiholomorphicDeriv vF ℏ = fun φ x y ↦
      -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y + Complex.I * partialY φ x y) := rfl
@[simp, grind =] lemma planarAntiholomorphicDeriv_apply (vF ℏ : ℝ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarAntiholomorphicDeriv vF ℏ φ x y =
      -Complex.I * (ℏ : ℂ) * (vF : ℂ) * (partialX φ x y + Complex.I * partialY φ x y) := rfl

/-- Magnetic superpotential $\mathcal{W}(x) = v_F \frac{e A_y(x)}{c}$ in Landau gauge. -/
noncomputable def planarMagneticSuperpot (vF e c : ℝ) (Ay : ℝ → ℝ) (x : ℝ) : ℝ :=
  vF * (e * Ay x / c)
lemma planarMagneticSuperpot_def (vF e c : ℝ) (Ay : ℝ → ℝ) :
    planarMagneticSuperpot vF e c Ay = fun x ↦ vF * (e * Ay x / c) := rfl
@[simp, grind =] lemma planarMagneticSuperpot_apply (vF e c : ℝ) (Ay : ℝ → ℝ) (x : ℝ) :
    planarMagneticSuperpot vF e c Ay x = vF * (e * Ay x / c) := rfl

/-- Minimally coupled planar massless Dirac Hamiltonian
$H_P = v_F \vec{\sigma} \cdot (\vec{p} + \frac{e\vec{A}}{c}) + S(x)\sigma_z$. -/
noncomputable def planarDiracMinimalCouplingOp (vF e c ℏ : ℝ) (S : ℝ → ℝ)
    (Ax Ay2D : ℝ → ℝ → ℝ) (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) : ℂ :=
  let pxΨ : Fin 2 → ℂ := fun j ↦
    -Complex.I * (ℏ : ℂ) * partialX (fun u v ↦ Ψ u v j) x y +
      ((e * Ax x y / c : ℝ) : ℂ) * Ψ x y j
  let pyΨ : Fin 2 → ℂ := fun j ↦
    -Complex.I * (ℏ : ℂ) * partialY (fun u v ↦ Ψ u v j) x y +
      ((e * Ay2D x y / c : ℝ) : ℂ) * Ψ x y j
  (vF : ℂ) * (∑ j : Fin 2, (QuantumInformation.pauliXMat i j : ℂ) * pxΨ j +
      ∑ j : Fin 2, QuantumInformation.pauliYMat i j * pyΨ j) +
    (S x : ℂ) * ∑ j : Fin 2, (QuantumInformation.pauliZMat i j : ℂ) * Ψ x y j

lemma planarDiracMinimalCouplingOp_def (vF e c ℏ : ℝ) (S : ℝ → ℝ) (Ax Ay2D : ℝ → ℝ → ℝ) :
    planarDiracMinimalCouplingOp vF e c ℏ S Ax Ay2D = fun Ψ x y i ↦
      let pxΨ : Fin 2 → ℂ := fun j ↦
        -Complex.I * (ℏ : ℂ) * partialX (fun u v ↦ Ψ u v j) x y +
          ((e * Ax x y / c : ℝ) : ℂ) * Ψ x y j
      let pyΨ : Fin 2 → ℂ := fun j ↦
        -Complex.I * (ℏ : ℂ) * partialY (fun u v ↦ Ψ u v j) x y +
          ((e * Ay2D x y / c : ℝ) : ℂ) * Ψ x y j
      (vF : ℂ) * (∑ j : Fin 2, (QuantumInformation.pauliXMat i j : ℂ) * pxΨ j +
          ∑ j : Fin 2, QuantumInformation.pauliYMat i j * pyΨ j) +
        (S x : ℂ) * ∑ j : Fin 2, (QuantumInformation.pauliZMat i j : ℂ) * Ψ x y j := rfl

/-- Planar massless Dirac Hamiltonian $H_P$ in Landau gauge $\vec{A} = (0, A_y(x), 0)$,
$\begin{pmatrix} S & D - i\mathcal{W} \\ D^* + i\mathcal{W} & -S \end{pmatrix}$. -/
noncomputable def planarDiracOp (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) : ℂ :=
  match i with
  | 0 => (S x : ℂ) * Ψ x y 0 +
      (planarHolomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 1) x y -
        Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 1)
  | 1 => (planarAntiholomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 0) x y +
        Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 0) -
      (S x : ℂ) * Ψ x y 1

lemma planarDiracOp_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) :
    planarDiracOp vF e c ℏ S Ay = fun Ψ x y i ↦ match i with
      | 0 => (S x : ℂ) * Ψ x y 0 +
          (planarHolomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 1) x y -
            Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 1)
      | 1 => (planarAntiholomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 0) x y +
            Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 0) -
          (S x : ℂ) * Ψ x y 1 := rfl

@[simp, grind =] lemma planarDiracOp_apply_zero (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) :
    planarDiracOp vF e c ℏ S Ay Ψ x y 0 =
      (S x : ℂ) * Ψ x y 0 +
        (planarHolomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 1) x y -
          Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 1) := rfl

@[simp, grind =] lemma planarDiracOp_apply_one (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) :
    planarDiracOp vF e c ℏ S Ay Ψ x y 1 =
      (planarAntiholomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 0) x y +
          Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 0) -
        (S x : ℂ) * Ψ x y 1 := rfl

/-- Explicit $2 \times 2$ spinor evaluation of `planarDiracOp`. -/
theorem planarDiracOp_eval (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) :
    planarDiracOp vF e c ℏ S Ay Ψ x y = fun
      | 0 => (S x : ℂ) * Ψ x y 0 +
          (planarHolomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 1) x y -
            Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 1)
      | 1 => (planarAntiholomorphicDeriv vF ℏ (fun u v ↦ Ψ u v 0) x y +
            Complex.I * (planarMagneticSuperpot vF e c Ay x : ℂ) * Ψ x y 0) -
          (S x : ℂ) * Ψ x y 1 := by
  ext i; fin_cases i <;> rfl

/-- Equivalence of `planarDiracMinimalCouplingOp` in Landau gauge $\vec{A} = (0, A_y(x), 0)$
with the $2 \times 2$ matrix operator `planarDiracOp`. -/
theorem planarDiracMinimalCouplingOp_landauGauge_eq_planarDiracOp (vF e c ℏ : ℝ)
    (S Ay : ℝ → ℝ) (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) :
    planarDiracMinimalCouplingOp vF e c ℏ S (fun _ _ ↦ 0) (fun u _ ↦ Ay u) Ψ x y i =
      planarDiracOp vF e c ℏ S Ay Ψ x y i := by
  rcases i with ⟨_ | _ | i, hi⟩
  · change planarDiracMinimalCouplingOp vF e c ℏ S (fun _ _ ↦ 0) (fun u _ ↦ Ay u) Ψ x y 0 =
      planarDiracOp vF e c ℏ S Ay Ψ x y 0
    simp only [planarDiracMinimalCouplingOp, Fin.sum_univ_two,
      QuantumInformation.pauliXMat_apply_zero_zero, QuantumInformation.pauliXMat_apply_zero_one,
      QuantumInformation.pauliYMat_apply_zero_zero, QuantumInformation.pauliYMat_apply_zero_one,
      QuantumInformation.pauliZMat_apply_zero_zero, QuantumInformation.pauliZMat_apply_zero_one,
      planarDiracOp_apply_zero, planarHolomorphicDeriv_apply, planarMagneticSuperpot_apply,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
      zero_mul, one_mul, add_zero, zero_add]
    ring
  · change planarDiracMinimalCouplingOp vF e c ℏ S (fun _ _ ↦ 0) (fun u _ ↦ Ay u) Ψ x y 1 =
      planarDiracOp vF e c ℏ S Ay Ψ x y 1
    simp only [planarDiracMinimalCouplingOp, Fin.sum_univ_two,
      QuantumInformation.pauliXMat_apply_one_zero, QuantumInformation.pauliXMat_apply_one_one,
      QuantumInformation.pauliYMat_apply_one_zero, QuantumInformation.pauliYMat_apply_one_one,
      QuantumInformation.pauliZMat_apply_one_zero, QuantumInformation.pauliZMat_apply_one_one,
      planarDiracOp_apply_one, planarAntiholomorphicDeriv_apply, planarMagneticSuperpot_apply,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_div, zero_mul, one_mul, add_zero, zero_add]
    ring
  · omega

/-- Graphene specialization of `planarDiracOp` obtained by setting $v_F = c / 300$. -/
theorem planarDiracOp_graphene (e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) :
    planarDiracOp (grapheneFermiVelocity c) e c ℏ S Ay Ψ x y i =
      planarDiracOp (c / 300) e c ℏ S Ay Ψ x y i := rfl

end PlanarDiracHamiltonian

section PlanarQuasiHamiltonian

/-- Planar quadratic quasi-Hamiltonian $\mathcal{K} = H_P^2 + 2\gamma H_P + \delta$. -/
noncomputable def planarQuasiOp (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) : ℂ :=
  planarDiracOp vF e c ℏ S Ay (planarDiracOp vF e c ℏ S Ay Ψ) x y i +
    (2 * (γ : ℂ)) * planarDiracOp vF e c ℏ S Ay Ψ x y i +
    (δ : ℂ) * Ψ x y i
lemma planarQuasiOp_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ) :
    planarQuasiOp vF e c ℏ S Ay γ δ = fun Ψ x y i ↦
      planarDiracOp vF e c ℏ S Ay (planarDiracOp vF e c ℏ S Ay Ψ) x y i +
        (2 * (γ : ℂ)) * planarDiracOp vF e c ℏ S Ay Ψ x y i +
        (δ : ℂ) * Ψ x y i := rfl
@[simp, grind =] lemma planarQuasiOp_apply (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) :
    planarQuasiOp vF e c ℏ S Ay γ δ Ψ x y i =
      planarDiracOp vF e c ℏ S Ay (planarDiracOp vF e c ℏ S Ay Ψ) x y i +
        (2 * (γ : ℂ)) * planarDiracOp vF e c ℏ S Ay Ψ x y i +
        (δ : ℂ) * Ψ x y i := rfl

/-- First-order covariant $y$-momentum operator
$\left(\frac{e A_y(x)}{c} - i\hbar\partial_y\right)\varphi(x, y)$. -/
noncomputable def planarCovariantYOp (e c ℏ : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((e * Ay x / c : ℝ) : ℂ) * φ x y - Complex.I * (ℏ : ℂ) * partialY φ x y
lemma planarCovariantYOp_def (e c ℏ : ℝ) (Ay : ℝ → ℝ) :
    planarCovariantYOp e c ℏ Ay = fun φ x y ↦
      ((e * Ay x / c : ℝ) : ℂ) * φ x y - Complex.I * (ℏ : ℂ) * partialY φ x y := rfl
@[simp, grind =] lemma planarCovariantYOp_apply (e c ℏ : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarCovariantYOp e c ℏ Ay φ x y =
      ((e * Ay x / c : ℝ) : ℂ) * φ x y - Complex.I * (ℏ : ℂ) * partialY φ x y := rfl

/-- Upper-left matrix component operator $\mathcal{K}_{11}$ of the planar quasi-Hamiltonian. -/
noncomputable def planarQuasiK11 (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
      planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y +
      ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
    ((S x ^ 2 + 2 * γ * S x + δ : ℝ) : ℂ) * φ x y
lemma planarQuasiK11_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ) :
    planarQuasiK11 vF e c ℏ S Ay γ δ = fun φ x y ↦
      ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
          planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y +
          ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
        ((S x ^ 2 + 2 * γ * S x + δ : ℝ) : ℂ) * φ x y := rfl
@[simp, grind =] lemma planarQuasiK11_apply (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK11 vF e c ℏ S Ay γ δ φ x y =
      ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
          planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y +
          ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
        ((S x ^ 2 + 2 * γ * S x + δ : ℝ) : ℂ) * φ x y := rfl

/-- Upper-right matrix component operator $\mathcal{K}_{12}$ of the planar quasi-Hamiltonian. -/
noncomputable def planarQuasiK12 (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (vF : ℂ) * (Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
    2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
      (partialX φ x y - Complex.I * partialY φ x y +
        ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y)
lemma planarQuasiK12_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ) :
    planarQuasiK12 vF e c ℏ S Ay γ = fun φ x y ↦
      (vF : ℂ) * (Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
        2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
          (partialX φ x y - Complex.I * partialY φ x y +
            ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y) := rfl
@[simp, grind =] lemma planarQuasiK12_apply (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK12 vF e c ℏ S Ay γ φ x y =
      (vF : ℂ) * (Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
        2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
          (partialX φ x y - Complex.I * partialY φ x y +
            ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y) := rfl

/-- Lower-left matrix component operator $\mathcal{K}_{21}$ of the planar quasi-Hamiltonian. -/
noncomputable def planarQuasiK21 (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (vF : ℂ) * (-Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
    2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
      (partialX φ x y + Complex.I * partialY φ x y -
        ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y)
lemma planarQuasiK21_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ) :
    planarQuasiK21 vF e c ℏ S Ay γ = fun φ x y ↦
      (vF : ℂ) * (-Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
        2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
          (partialX φ x y + Complex.I * partialY φ x y -
            ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y) := rfl
@[simp, grind =] lemma planarQuasiK21_apply (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK21 vF e c ℏ S Ay γ φ x y =
      (vF : ℂ) * (-Complex.I * (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y) -
        2 * Complex.I * (ℏ : ℂ) * (vF : ℂ) * (γ : ℂ) *
          (partialX φ x y + Complex.I * partialY φ x y -
            ((e * Ay x / (c * ℏ) : ℝ) : ℂ) * φ x y) := rfl

/-- Lower-right matrix component operator $\mathcal{K}_{22}$ of the planar quasi-Hamiltonian. -/
noncomputable def planarQuasiK22 (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
      planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
      ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
    ((S x ^ 2 - 2 * γ * S x + δ : ℝ) : ℂ) * φ x y
lemma planarQuasiK22_def (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ) :
    planarQuasiK22 vF e c ℏ S Ay γ δ = fun φ x y ↦
      ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
          planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
          ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
        ((S x ^ 2 - 2 * γ * S x + δ : ℝ) : ℂ) * φ x y := rfl
@[simp, grind =] lemma planarQuasiK22_apply (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ) (γ δ : ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK22 vF e c ℏ S Ay γ δ φ x y =
      ((vF ^ 2 : ℝ) : ℂ) * (-(ℏ : ℂ) ^ 2 * partialX2 φ x y +
          planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
          ((ℏ * e / c * deriv Ay x : ℝ) : ℂ) * φ x y) +
        ((S x ^ 2 - 2 * γ * S x + δ : ℝ) : ℂ) * φ x y := rfl

private noncomputable def planarSignedFirstOp (s e c ℏ : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  (ℏ : ℂ) * partialX φ x y + (s : ℂ) * planarCovariantYOp e c ℏ Ay φ x y

private lemma planarSignedFirstOp_neg (s e c ℏ : ℝ) (Ay : ℝ → ℝ) (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarSignedFirstOp s e c ℏ Ay (fun u v ↦ -φ u v) x y =
      -planarSignedFirstOp s e c ℏ Ay φ x y := by
  have hx : partialX (fun u v ↦ -φ u v) x y = -partialX φ x y := by
    simp only [partialX_apply, deriv.fun_neg]
  have hy : partialY (fun u v ↦ -φ u v) x y = -partialY φ x y := by
    simp only [partialY_apply, deriv.fun_neg]
  simp only [planarSignedFirstOp, planarCovariantYOp_apply, hx, hy]; ring

private lemma planarDiracOp_apply_zero_factor (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) :
    planarDiracOp vF e c ℏ S Ay Ψ x y 0 =
      (S x : ℂ) * Ψ x y 0 -
        Complex.I * (vF : ℂ) * planarSignedFirstOp 1 e c ℏ Ay (fun u v ↦ Ψ u v 1) x y := by
  simp only [planarDiracOp_apply_zero, planarHolomorphicDeriv_apply, planarMagneticSuperpot_apply,
    planarSignedFirstOp, planarCovariantYOp_apply, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.ofReal_div]; ring

private lemma planarDiracOp_apply_one_factor (vF e c ℏ : ℝ) (S Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) :
    planarDiracOp vF e c ℏ S Ay Ψ x y 1 =
      -Complex.I * (vF : ℂ) * planarSignedFirstOp (-1) e c ℏ Ay (fun u v ↦ Ψ u v 0) x y -
        (S x : ℂ) * Ψ x y 1 := by
  simp only [planarDiracOp_apply_one, planarAntiholomorphicDeriv_apply,
    planarMagneticSuperpot_apply, planarSignedFirstOp, planarCovariantYOp_apply,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div]; ring

private lemma diff_partialY {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ partialY φ p.1 p.2) := by
  have hpy_eq : (fun p : ℝ × ℝ ↦ partialY φ p.1 p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ φ q.1 q.2) p (0, 1) := by
    ext p; exact partialY_eq_fderiv_snd (contDiff2_diff hφ) p.1 p.2
  rw [hpy_eq]; exact contDiff2_diff_fderiv_apply hφ (0, 1)

private lemma diff_partialX {φ : ℝ → ℝ → ℂ} (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) :
    Differentiable ℝ (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) := by
  have hpx_eq : (fun p : ℝ × ℝ ↦ partialX φ p.1 p.2) =
      fun p ↦ fderiv ℝ (fun q : ℝ × ℝ ↦ φ q.1 q.2) p (1, 0) := by
    ext p; exact partialX_eq_fderiv_fst (contDiff2_diff hφ) p.1 p.2
  rw [hpx_eq]; exact contDiff2_diff_fderiv_apply hφ (1, 0)

private lemma planarCovariantYOp_comm_partialX (e c ℏ : ℝ) {Ay : ℝ → ℝ} {φ : ℝ → ℝ → ℂ}
    (hAy : Differentiable ℝ Ay) (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    partialX (planarCovariantYOp e c ℏ Ay φ) x y -
        planarCovariantYOp e c ℏ Ay (partialX φ) x y =
      ((e / c * deriv Ay x : ℝ) : ℂ) * φ x y := by
  have hφ_diff := contDiff2_diff hφ
  have hpy_diff := diff_partialY hφ
  have hmul_diff : Differentiable ℝ (fun u : ℝ ↦ e * Ay u / c) :=
    (hAy.const_mul e).div_const c
  have h1 := partialX_mul_left_real (hmul_diff x) (diff_fst_at hφ_diff x y)
  have h2 := partialX_const_mul (Complex.I * (ℏ : ℂ)) (partialY φ) x y
  have h3 : deriv (fun u ↦ e * Ay u / c) x = e / c * deriv Ay x := by
    have hd : HasDerivAt (fun u ↦ e * Ay u / c) (e / c * deriv Ay x) x := by
      convert ((hAy x).hasDerivAt.const_mul e).div_const c using 1; ring
    exact hd.deriv
  have hsub : partialX (planarCovariantYOp e c ℏ Ay φ) x y =
      partialX (fun u v ↦ ((e * Ay u / c : ℝ) : ℂ) * φ u v) x y -
        partialX (fun u v ↦ Complex.I * (ℏ : ℂ) * partialY φ u v) x y :=
    deriv_fun_sub (((Complex.ofRealCLM.differentiable.comp hmul_diff) x).mul
      (diff_fst_at hφ_diff x y))
      ((diff_fst_at hpy_diff x y).const_mul _)
  rw [hsub, h1, h2, h3, partialX_partialY_eq_partialY_partialX hφ x y]
  simp only [planarCovariantYOp_apply]; ring

private lemma planarCovariantYOp_diff_fst (e c ℏ : ℝ) {Ay : ℝ → ℝ} {φ : ℝ → ℝ → ℂ}
    (hAy : Differentiable ℝ Ay) (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    DifferentiableAt ℝ (fun u ↦ planarCovariantYOp e c ℏ Ay φ u y) x :=
  (((Complex.ofRealCLM.differentiable.comp ((hAy.const_mul e).div_const c)) x).mul
    (diff_fst_at (contDiff2_diff hφ) x y)).sub
    ((diff_fst_at (diff_partialY hφ) x y).const_mul _)

private lemma planarCovariantYOp_diff_snd (e c ℏ : ℝ) (Ay : ℝ → ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    DifferentiableAt ℝ (fun v ↦ planarCovariantYOp e c ℏ Ay φ x v) y :=
  ((diff_snd_at (contDiff2_diff hφ) x y).const_mul _).sub
    ((diff_snd_at (diff_partialY hφ) x y).const_mul _)

private lemma planarSignedFirstOp_diff_fst (s e c ℏ : ℝ) {Ay : ℝ → ℝ} {φ : ℝ → ℝ → ℂ}
    (hAy : Differentiable ℝ Ay) (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    DifferentiableAt ℝ (fun u ↦ planarSignedFirstOp s e c ℏ Ay φ u y) x :=
  ((diff_fst_at (diff_partialX hφ) x y).const_mul _).add
    ((planarCovariantYOp_diff_fst e c ℏ hAy hφ x y).const_mul _)

private lemma planarSignedFirstOp_diff_snd (s e c ℏ : ℝ) (Ay : ℝ → ℝ) {φ : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    DifferentiableAt ℝ (fun v ↦ planarSignedFirstOp s e c ℏ Ay φ x v) y :=
  ((diff_snd_at (diff_partialX hφ) x y).const_mul _).add
    ((planarCovariantYOp_diff_snd e c ℏ Ay hφ x y).const_mul _)

private lemma planarSignedFirstOp_comp {s : ℝ} (hs : s ^ 2 = 1) (e c ℏ : ℝ) {Ay : ℝ → ℝ}
    {φ : ℝ → ℝ → ℂ} (hAy : Differentiable ℝ Ay)
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    planarSignedFirstOp s e c ℏ Ay (planarSignedFirstOp (-s) e c ℏ Ay φ) x y =
      (ℏ : ℂ) ^ 2 * partialX2 φ x y -
        planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
        ((s * (ℏ * e / c * deriv Ay x) : ℝ) : ℂ) * φ x y := by
  have hpx_diff := diff_partialX hφ
  have hx : partialX (planarSignedFirstOp (-s) e c ℏ Ay φ) x y =
      (ℏ : ℂ) * partialX2 φ x y + (-s : ℂ) * partialX (planarCovariantYOp e c ℏ Ay φ) x y := by
    have ha := deriv_fun_add ((diff_fst_at hpx_diff x y).const_mul (ℏ : ℂ))
      ((planarCovariantYOp_diff_fst e c ℏ hAy hφ x y).const_mul ((-s : ℝ) : ℂ))
    rw [deriv_const_mul_uncond (ℏ : ℂ) (fun u ↦ partialX φ u y) x,
      deriv_const_mul_uncond ((-s : ℝ) : ℂ) (fun u ↦ planarCovariantYOp e c ℏ Ay φ u y) x] at ha
    simpa only [planarSignedFirstOp, partialX_apply, partialX2_apply, Complex.ofReal_neg] using ha
  have hy : planarCovariantYOp e c ℏ Ay (planarSignedFirstOp (-s) e c ℏ Ay φ) x y =
      (ℏ : ℂ) * planarCovariantYOp e c ℏ Ay (partialX φ) x y +
        (-s : ℂ) * planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y := by
    have ha := deriv_fun_add ((diff_snd_at hpx_diff x y).const_mul (ℏ : ℂ))
      ((planarCovariantYOp_diff_snd e c ℏ Ay hφ x y).const_mul ((-s : ℝ) : ℂ))
    rw [deriv_const_mul_uncond (ℏ : ℂ) (fun v ↦ partialX φ x v) y,
      deriv_const_mul_uncond ((-s : ℝ) : ℂ) (fun v ↦ planarCovariantYOp e c ℏ Ay φ x v) y] at ha
    simp only [planarSignedFirstOp, planarCovariantYOp_apply, partialY_apply,
      Complex.ofReal_neg] at ha ⊢
    rw [ha]; ring
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hcomm := planarCovariantYOp_comm_partialX e c ℏ hAy hφ x y
  simp only [planarSignedFirstOp]; rw [hx, hy]
  calc
    (ℏ : ℂ) * ((ℏ : ℂ) * partialX2 φ x y +
          (-s : ℂ) * partialX (planarCovariantYOp e c ℏ Ay φ) x y) +
        (s : ℂ) * ((ℏ : ℂ) * planarCovariantYOp e c ℏ Ay (partialX φ) x y +
          (-s : ℂ) * planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y)
    _ = (ℏ : ℂ) ^ 2 * partialX2 φ x y -
          (s : ℂ) ^ 2 * planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
          (s : ℂ) * (ℏ : ℂ) * (partialX (planarCovariantYOp e c ℏ Ay φ) x y -
            planarCovariantYOp e c ℏ Ay (partialX φ) x y) := by ring
    _ = (ℏ : ℂ) ^ 2 * partialX2 φ x y -
          planarCovariantYOp e c ℏ Ay (planarCovariantYOp e c ℏ Ay φ) x y -
          ((s * (ℏ * e / c * deriv Ay x) : ℝ) : ℂ) * φ x y := by
        rw [hsC, hcomm]; simp only [Complex.ofReal_mul, Complex.ofReal_div]; ring

private lemma planarSignedFirstOp_mul_scalar (s e c ℏ : ℝ) {S Ay : ℝ → ℝ} {φ : ℝ → ℝ → ℂ}
    (hS : Differentiable ℝ S) (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2)) (x y : ℝ) :
    planarSignedFirstOp s e c ℏ Ay (fun u v ↦ (S u : ℂ) * φ u v) x y =
      (ℏ : ℂ) * ((deriv S x : ℝ) : ℂ) * φ x y +
        (S x : ℂ) * planarSignedFirstOp s e c ℏ Ay φ x y := by
  simp only [planarSignedFirstOp, planarCovariantYOp_apply]
  rw [partialX_mul_left_real (hS x) (diff_fst_at (contDiff2_diff hφ) x y)]
  change (ℏ : ℂ) * _ + (s : ℂ) * (_ - Complex.I * (ℏ : ℂ) *
    partialY (fun u v ↦ (S x : ℂ) * φ u v) x y) = _
  rw [partialY_const_mul (S x : ℂ) φ x y]; ring

private lemma planarSignedFirstOp_linear_sub (s₁ s₂ e c ℏ : ℝ) {S Ay : ℝ → ℝ}
    {φ ψ : ℝ → ℝ → ℂ} (α : ℂ) (hS : Differentiable ℝ S) (hAy : Differentiable ℝ Ay)
    (hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ φ p.1 p.2))
    (hψ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ ψ p.1 p.2)) (x y : ℝ) :
    planarSignedFirstOp s₁ e c ℏ Ay
        (fun u v ↦ α * planarSignedFirstOp s₂ e c ℏ Ay φ u v - (S u : ℂ) * ψ u v) x y =
      α * planarSignedFirstOp s₁ e c ℏ Ay (planarSignedFirstOp s₂ e c ℏ Ay φ) x y -
        planarSignedFirstOp s₁ e c ℏ Ay (fun u v ↦ (S u : ℂ) * ψ u v) x y := by
  have hSx : DifferentiableAt ℝ (fun u ↦ (S u : ℂ) * ψ u y) x :=
    ((Complex.ofRealCLM.differentiable.comp hS) x).mul (diff_fst_at (contDiff2_diff hψ) x y)
  have hSy : DifferentiableAt ℝ (fun v ↦ (S x : ℂ) * ψ x v) y :=
    (diff_snd_at (contDiff2_diff hψ) x y).const_mul _
  have hpx : partialX (fun u v ↦ α * planarSignedFirstOp s₂ e c ℏ Ay φ u v -
      (S u : ℂ) * ψ u v) x y =
      α * partialX (planarSignedFirstOp s₂ e c ℏ Ay φ) x y -
        partialX (fun u v ↦ (S u : ℂ) * ψ u v) x y := by
    rw [partialX_apply, partialX_apply, partialX_apply,
      ← deriv_const_mul_uncond α (fun u ↦ planarSignedFirstOp s₂ e c ℏ Ay φ u y) x]
    exact deriv_fun_sub ((planarSignedFirstOp_diff_fst s₂ e c ℏ hAy hφ x y).const_mul α) hSx
  have hpy : partialY (fun u v ↦ α * planarSignedFirstOp s₂ e c ℏ Ay φ u v -
      (S u : ℂ) * ψ u v) x y =
      α * partialY (planarSignedFirstOp s₂ e c ℏ Ay φ) x y -
        partialY (fun u v ↦ (S u : ℂ) * ψ u v) x y := by
    rw [partialY_apply, partialY_apply, partialY_apply,
      ← deriv_const_mul_uncond α (fun v ↦ planarSignedFirstOp s₂ e c ℏ Ay φ x v) y]
    exact deriv_fun_sub ((planarSignedFirstOp_diff_snd s₂ e c ℏ Ay hφ x y).const_mul α) hSy
  change (ℏ : ℂ) * partialX _ x y + (s₁ : ℂ) * (((e * Ay x / c : ℝ) : ℂ) * _ -
    Complex.I * (ℏ : ℂ) * partialY _ x y) = _
  rw [hpx, hpy]
  simp only [planarSignedFirstOp, planarCovariantYOp_apply]; ring

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

/-- Upper spinor component of the planar quasi-Hamiltonian:
$(\mathcal{K}\Psi)_0 = \mathcal{K}_{11}\Psi_0 + \mathcal{K}_{12}\Psi_1$. -/
theorem planarQuasiOp_apply_zero {vF e c ℏ : ℝ} {S Ay : ℝ → ℝ} (γ δ : ℝ)
    {Ψ : ℝ → ℝ → Fin 2 → ℂ} (hℏ : ℏ ≠ 0)
    (hS : Differentiable ℝ S) (hAy : Differentiable ℝ Ay)
    (hΨ0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 0))
    (hΨ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 1)) (x y : ℝ) :
    planarQuasiOp vF e c ℏ S Ay γ δ Ψ x y 0 =
      planarQuasiK11 vF e c ℏ S Ay γ δ (fun u v ↦ Ψ u v 0) x y +
        planarQuasiK12 vF e c ℏ S Ay γ (fun u v ↦ Ψ u v 1) x y := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  simp only [planarQuasiOp_apply, planarDiracOp_apply_zero_factor]
  have hH1 : (fun u v ↦ planarDiracOp vF e c ℏ S Ay Ψ u v 1) =
      fun u v ↦ -Complex.I * (vF : ℂ) *
        planarSignedFirstOp (-1) e c ℏ Ay (fun a b ↦ Ψ a b 0) u v - (S u : ℂ) * Ψ u v 1 := by
    ext u v; exact planarDiracOp_apply_one_factor vF e c ℏ S Ay Ψ u v
  rw [hH1, planarSignedFirstOp_linear_sub 1 (-1) e c ℏ (-Complex.I * (vF : ℂ)) hS hAy hΨ0 hΨ1 x y,
    planarSignedFirstOp_comp (by norm_num) e c ℏ hAy hΨ0 x y,
    planarSignedFirstOp_mul_scalar 1 e c ℏ hS hΨ1 x y]
  simp only [planarQuasiK11_apply, planarQuasiK12_apply, planarSignedFirstOp,
    planarCovariantYOp_apply, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_pow,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp [hℏC]; ring_nf; simp only [I_pow_three, Complex.I_sq]; ring

/-- Lower spinor component of the planar quasi-Hamiltonian:
$(\mathcal{K}\Psi)_1 = \mathcal{K}_{21}\Psi_0 + \mathcal{K}_{22}\Psi_1$. -/
theorem planarQuasiOp_apply_one {vF e c ℏ : ℝ} {S Ay : ℝ → ℝ} (γ δ : ℝ)
    {Ψ : ℝ → ℝ → Fin 2 → ℂ} (hℏ : ℏ ≠ 0)
    (hS : Differentiable ℝ S) (hAy : Differentiable ℝ Ay)
    (hΨ0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 0))
    (hΨ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 1)) (x y : ℝ) :
    planarQuasiOp vF e c ℏ S Ay γ δ Ψ x y 1 =
      planarQuasiK21 vF e c ℏ S Ay γ (fun u v ↦ Ψ u v 0) x y +
        planarQuasiK22 vF e c ℏ S Ay γ δ (fun u v ↦ Ψ u v 1) x y := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  simp only [planarQuasiOp_apply, planarDiracOp_apply_one_factor]
  have hH0 : (fun u v ↦ planarDiracOp vF e c ℏ S Ay Ψ u v 0) =
      fun u v ↦ -(Complex.I * (vF : ℂ) *
        planarSignedFirstOp 1 e c ℏ Ay (fun a b ↦ Ψ a b 1) u v - (S u : ℂ) * Ψ u v 0) := by
    ext u v; rw [planarDiracOp_apply_zero_factor]; ring
  have hcomp := planarSignedFirstOp_comp (s := -1) (by norm_num) e c ℏ
    (φ := fun u v ↦ Ψ u v 1) hAy hΨ1 x y
  rw [neg_neg] at hcomp
  rw [hH0, planarSignedFirstOp_neg,
    planarSignedFirstOp_linear_sub (-1) 1 e c ℏ (Complex.I * (vF : ℂ)) hS hAy hΨ1 hΨ0 x y,
    hcomp, planarSignedFirstOp_mul_scalar (-1) e c ℏ hS hΨ0 x y]
  simp only [planarQuasiK21_apply, planarQuasiK22_apply, planarSignedFirstOp,
    planarCovariantYOp_apply, Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_div]
  field_simp [hℏC]; ring_nf; simp only [I_pow_three, Complex.I_sq]; ring

/-- Complete $2 \times 2$ matrix-component expansion of the planar quasi-Hamiltonian. -/
theorem planarQuasiOp_eval {vF e c ℏ : ℝ} {S Ay : ℝ → ℝ} (γ δ : ℝ)
    {Ψ : ℝ → ℝ → Fin 2 → ℂ} (hℏ : ℏ ≠ 0)
    (hS : Differentiable ℝ S) (hAy : Differentiable ℝ Ay)
    (hΨ0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 0))
    (hΨ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 1)) (x y : ℝ) :
    planarQuasiOp vF e c ℏ S Ay γ δ Ψ x y = fun
      | 0 => planarQuasiK11 vF e c ℏ S Ay γ δ (fun u v ↦ Ψ u v 0) x y +
          planarQuasiK12 vF e c ℏ S Ay γ (fun u v ↦ Ψ u v 1) x y
      | 1 => planarQuasiK21 vF e c ℏ S Ay γ (fun u v ↦ Ψ u v 0) x y +
          planarQuasiK22 vF e c ℏ S Ay γ δ (fun u v ↦ Ψ u v 1) x y := by
  ext i; fin_cases i
  · exact planarQuasiOp_apply_zero γ δ hℏ hS hAy hΨ0 hΨ1 x y
  · exact planarQuasiOp_apply_one γ δ hℏ hS hAy hΨ0 hΨ1 x y

/-- Vanishing of the off-diagonal component $\mathcal{K}_{12}$ for constant $S = S_0$ and
$\gamma = 0$. -/
lemma planarQuasiK12_eq_zero_of_const_zero (vF e c ℏ S₀ : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK12 vF e c ℏ (fun _ ↦ S₀) Ay 0 φ x y = 0 := by simp

/-- Vanishing of the off-diagonal component $\mathcal{K}_{21}$ for constant $S = S_0$ and
$\gamma = 0$. -/
lemma planarQuasiK21_eq_zero_of_const_zero (vF e c ℏ S₀ : ℝ) (Ay : ℝ → ℝ)
    (φ : ℝ → ℝ → ℂ) (x y : ℝ) :
    planarQuasiK21 vF e c ℏ (fun _ ↦ S₀) Ay 0 φ x y = 0 := by simp

/-- Diagonal reduction of the planar quasi-Hamiltonian for a constant scalar field
$S(x) = S_0$ and $\gamma = 0$, with spectral offset $\varepsilon_0 = S_0^2 + \delta$. -/
theorem planarQuasiOp_const_scalar_diag {vF e c ℏ : ℝ} (S₀ : ℝ) {Ay : ℝ → ℝ} (δ : ℝ)
    {Ψ : ℝ → ℝ → Fin 2 → ℂ} (hℏ : ℏ ≠ 0) (hAy : Differentiable ℝ Ay)
    (hΨ0 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 0))
    (hΨ1 : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 1)) (x y : ℝ) :
    planarQuasiOp vF e c ℏ (fun _ ↦ S₀) Ay 0 δ Ψ x y = fun
      | 0 => planarQuasiK11 vF e c ℏ (fun _ ↦ S₀) Ay 0 δ (fun u v ↦ Ψ u v 0) x y
      | 1 => planarQuasiK22 vF e c ℏ (fun _ ↦ S₀) Ay 0 δ (fun u v ↦ Ψ u v 1) x y := by
  rw [planarQuasiOp_eval 0 δ hℏ (differentiable_const S₀) hAy hΨ0 hΨ1 x y]
  ext i; fin_cases i <;> simp

/-- Reduction of the planar quasi-Hamiltonian to $\mathcal{K} = H_P^2 - \frac{C^2}{4} I_2$
when $S = 0$, $\gamma = 0$, and $\delta = -C^2 / 4$. -/
theorem planarQuasiOp_zero_scalar_shift (vF e c ℏ C : ℝ) (Ay : ℝ → ℝ)
    (Ψ : ℝ → ℝ → Fin 2 → ℂ) (x y : ℝ) (i : Fin 2) :
    planarQuasiOp vF e c ℏ (fun _ ↦ 0) Ay 0 (-(C ^ 2 / 4)) Ψ x y i =
      planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay
        (planarDiracOp vF e c ℏ (fun _ ↦ 0) Ay Ψ) x y i -
        ((C ^ 2 / 4 : ℝ) : ℂ) * Ψ x y i := by
  simp [planarQuasiOp_apply]; ring

end PlanarQuasiHamiltonian

end Papers.arxiv_2101_03922
