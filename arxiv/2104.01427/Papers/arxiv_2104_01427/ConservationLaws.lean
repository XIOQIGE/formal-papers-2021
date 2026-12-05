module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sradharam Swain, Bikash Sahoo, and Manjit
   Singh, "Group invariant solutions and Conservation laws of the nonlinear Gardner-Kawahara
   equation", arXiv:2104.01427 (2021-04-03), https://arxiv.org/abs/2104.01427. Original paper
   copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01427.JetCalculus
public import Papers.arxiv_2104_01427.TanhSolutions
public import Papers.arxiv_2104_01427.VariationalCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# Multiplier Conservation Laws and Determining System

Formalization of the multiplier conservation law derivation in Section 5 of Swain, Sahoo, and
Singh (`arXiv:2104.01427`, Eqs. `(41)`–`(46)`), building on `JetCalculus.lean` and
`VariationalCalculus.lean` under standard Lean axioms: the zero-order multiplier determining
system (`Eq. (42)`) and its completeness classification $\Lambda(x,t,u) = c_1 + c_2 u$
(`Eq. (43)`), off-shell characteristic identities (`Eq. (45)`), on-shell local conservation laws
(`Eq. (44)`) for $\Lambda_1 = 1$ and $\Lambda_2 = u$, non-triviality on `fig1Wave`, linear
independence of the conserved densities, and a compiling counterexample to literal Eq. `(46)`.

## Main declarations

- Multiplier determining system (`Eqs. (41)–(43)`):
  `Papers.arxiv_2104_01427.nlgkMultLagrangian`, `Papers.arxiv_2104_01427.eulerNlgkMult`,
  `Papers.arxiv_2104_01427.eulerNlgkMult_eq`,
  `Papers.arxiv_2104_01427.IsNlgkMultiplierDetSystem`,
  `Papers.arxiv_2104_01427.nlgkMult1`, `Papers.arxiv_2104_01427.nlgkMult2`,
  `Papers.arxiv_2104_01427.isNlgkMultiplierDetSystem_nlgkMult1`,
  `Papers.arxiv_2104_01427.isNlgkMultiplierDetSystem_nlgkMult2`,
  `Papers.arxiv_2104_01427.eulerNlgkMult_eq_zero_of_isNlgkMultiplierDetSystem`,
  `Papers.arxiv_2104_01427.isNlgkMultiplierDetSystem_of_eulerNlgkMult_eq_zero`,
  `Papers.arxiv_2104_01427.nlgkMultiplier_classify`.
- Conservation laws (`Eqs. (44)–(45)`): `Papers.arxiv_2104_01427.IsLocalConservationLaw`,
  `Papers.arxiv_2104_01427.nlgkFlux1`, `Papers.arxiv_2104_01427.nlgkDensity1`,
  `Papers.arxiv_2104_01427.nlgkFlux1_divergence_eq`,
  `Papers.arxiv_2104_01427.isLocalConservationLaw_nlgk1`,
  `Papers.arxiv_2104_01427.nlgkFlux2`, `Papers.arxiv_2104_01427.nlgkDensity2`,
  `Papers.arxiv_2104_01427.nlgkFlux2_divergence_eq`,
  `Papers.arxiv_2104_01427.isLocalConservationLaw_nlgk2`,
  `Papers.arxiv_2104_01427.fig1Wave_nontrivial_conservation_laws`,
  `Papers.arxiv_2104_01427.nlgkConservedDensities_linearIndependent`.
- Source discrepancy witness (`Eq. (46)`): `Papers.arxiv_2104_01427.paperLiteralEq46Flux2`,
  `Papers.arxiv_2104_01427.paperLiteralEq46_divergence_eq`,
  `Papers.arxiv_2104_01427.paperLiteralEq46_fig1_ne_zero`.

## Source correspondence

Cites `mat-template.tex`:
- Section 5 (`\label{NLGK:sec4}`, `\label{Eq 41}`–`\label{Eq 43}`):
  `Papers.arxiv_2104_01427.nlgkMultLagrangian`, `Papers.arxiv_2104_01427.eulerNlgkMult`,
  `Papers.arxiv_2104_01427.eulerNlgkMult_eq`,
  `Papers.arxiv_2104_01427.IsNlgkMultiplierDetSystem`,
  `Papers.arxiv_2104_01427.nlgkMult1`, `Papers.arxiv_2104_01427.nlgkMult2`,
  `Papers.arxiv_2104_01427.nlgkMultiplier_classify`.
- Section 5 (`\label{44}`–`\label{Eq 45}`, and lines 371–381):
  `Papers.arxiv_2104_01427.IsLocalConservationLaw`,
  `Papers.arxiv_2104_01427.nlgkFlux1`, `Papers.arxiv_2104_01427.nlgkDensity1`,
  `Papers.arxiv_2104_01427.nlgkFlux1_divergence_eq`,
  `Papers.arxiv_2104_01427.isLocalConservationLaw_nlgk1`,
  `Papers.arxiv_2104_01427.nlgkFlux2`, `Papers.arxiv_2104_01427.nlgkDensity2`,
  `Papers.arxiv_2104_01427.nlgkFlux2_divergence_eq`,
  `Papers.arxiv_2104_01427.isLocalConservationLaw_nlgk2`,
  `Papers.arxiv_2104_01427.fig1Wave_nontrivial_conservation_laws`,
  `Papers.arxiv_2104_01427.nlgkConservedDensities_linearIndependent`.

## Source notes

- Section 5, Eq. `(46)` (`mat-template.tex` lines 376–379): for $\Lambda_2 = u$, literal Eq. `(46)`
  prints $+\mu u u_x$ instead of $+\mu u u_{xx}$, leaving off-shell divergence residual
  $\mu(u_x^2 + u u_{xx} - u_x u_{xx} - u u_{xxx})$ (`paperLiteralEq46_divergence_eq`), which
  evaluates to $7/120 \neq 0$ on `fig1Wave` at $(\mathrm{artanh}(1/2), 0)$
  (`paperLiteralEq46_fig1_ne_zero`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01427

open EvolutionSymmetry Finset Set
open scoped Topology

private lemma contDiff_dxIter_nat (n k : ℕ) {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) :
    ContDiff ℝ n (dxIter k u) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_dxIter (hu.contDiffAt.of_le le_top)

/-! ### Zero-order multiplier variational identity and determining system (`Eqs. (41)–(43)`) -/

/-- Characteristic product Lagrangian $\Lambda(x, t, u) \Delta_1(u)$ on fifth-order jet
coordinates for a zero-order multiplier `Λ : ℝ × ℝ × ℝ → ℝ` (`Eq. (41)`). -/
def nlgkMultLagrangian (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ) (z : Fin 11 → ℝ) : ℝ :=
  Λ (z 0, z 1, z 2) *
    (z 4 + a * z 3 + lam * z 2 * z 3 - al * z 2 ^ 2 * z 3 + mu * z 8 + be * z 10)
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkMultLagrangian`. -/
lemma nlgkMultLagrangian_def (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ) :
    nlgkMultLagrangian Λ a lam al mu be = fun z ↦
      Λ (z 0, z 1, z 2) *
        (z 4 + a * z 3 + lam * z 2 * z 3 - al * z 2 ^ 2 * z 3 + mu * z 8 + be * z 10) :=
  rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkMultLagrangian`. -/
@[simp, grind =] lemma nlgkMultLagrangian_apply (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ)
    (z : Fin 11 → ℝ) :
    nlgkMultLagrangian Λ a lam al mu be z =
      Λ (z 0, z 1, z 2) *
        (z 4 + a * z 3 + lam * z 2 * z 3 - al * z 2 ^ 2 * z 3 + mu * z 8 + be * z 10) := rfl

/-- Action of the fifth-order Euler–Lagrange operator $E_u[\Lambda \Delta_1](u)$ (`Eq. (41)`). -/
def eulerNlgkMult (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  eulerOp5 (nlgkMultLagrangian Λ a lam al mu be) u p
/-- Definitional formula for `Papers.arxiv_2104_01427.eulerNlgkMult`. -/
lemma eulerNlgkMult_def (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    eulerNlgkMult Λ a lam al mu be u =
      fun p ↦ eulerOp5 (nlgkMultLagrangian Λ a lam al mu be) u p := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.eulerNlgkMult`. -/
@[simp, grind =] lemma eulerNlgkMult_apply (Λ : ℝ × ℝ × ℝ → ℝ) (a lam al mu be : ℝ)
    (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    eulerNlgkMult Λ a lam al mu be u p = eulerOp5 (nlgkMultLagrangian Λ a lam al mu be) u p := rfl

private lemma hasDerivAt_comp_slice {g : ℝ × ℝ × ℝ → ℝ} {u : ℝ → ℝ} {x t : ℝ}
    (hg : DifferentiableAt ℝ g (x, t, u x)) (hu : DifferentiableAt ℝ u x) :
    HasDerivAt (fun y ↦ g (y, t, u y))
      (partialX g (x, t, u x) + deriv u x * partialU g (x, t, u x)) x := by
  have hc : HasDerivAt (fun y ↦ (y, t, u y)) (1, 0, deriv u x) x :=
    (hasDerivAt_id x).prodMk ((hasDerivAt_const x t).prodMk hu.hasDerivAt)
  refine (hg.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  rw [fderiv_base_eq_coord_sum hg]
  ring

private lemma totalDx_comp_slice {Λ : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) (hu : ContDiff ℝ ⊤ u) (p : ℝ × ℝ) :
    totalDx (fun q ↦ Λ (q.1, q.2, u q)) p =
      partialX Λ (p.1, p.2, u p) + dxIter 1 u p * partialU Λ (p.1, p.2, u p) := by
  have hud : DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1
  simp only [totalDx_apply, dxIter_apply, iteratedDeriv_one]
  exact (hasDerivAt_comp_slice (hΛ.differentiable (by simp) _) hud).deriv

private lemma totalDt_comp_slice {Λ : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) (hu : ContDiff ℝ ⊤ u) (p : ℝ × ℝ) :
    totalDt (fun q ↦ Λ (q.1, q.2, u q)) p =
      partialT Λ (p.1, p.2, u p) + dt u p * partialU Λ (p.1, p.2, u p) := by
  have hud : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 :=
    (hu.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) p.2
  have hc : HasDerivAt (fun s : ℝ ↦ (p.1, s, u (p.1, s))) (0, 1, dt u p) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk ((hasDerivAt_id p.2).prodMk hud.hasDerivAt)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Λ (p.1, s, u (p.1, s)))
      ((fderiv ℝ Λ (p.1, p.2, u p)) (0, 1, dt u p)) p.2 :=
    (hΛ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt p.2 hc
  rw [totalDt_apply]
  dsimp only
  rw [hcomp.deriv, fderiv_base_eq_coord_sum (hΛ.differentiable (by simp) _)]
  ring

private lemma jetPartial_nlgkMultLagrangian (i : Fin 11) {Λ : ℝ × ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) (a lam al mu be : ℝ) (z : Fin 11 → ℝ) :
    jetPartial i (nlgkMultLagrangian Λ a lam al mu be) z =
      ((if (0 : Fin 11) = i then 1 else 0) * partialX Λ (z 0, z 1, z 2) +
        (if (1 : Fin 11) = i then 1 else 0) * partialT Λ (z 0, z 1, z 2) +
        (if (2 : Fin 11) = i then 1 else 0) * partialU Λ (z 0, z 1, z 2)) *
          (z 4 + a * z 3 + lam * z 2 * z 3 - al * z 2 ^ 2 * z 3 + mu * z 8 + be * z 10) +
      Λ (z 0, z 1, z 2) *
        ((if (4 : Fin 11) = i then 1 else 0) +
          (a + lam * z 2 - al * z 2 ^ 2) * (if (3 : Fin 11) = i then 1 else 0) +
          (lam * z 3 - 2 * al * z 2 * z 3) * (if (2 : Fin 11) = i then 1 else 0) +
          mu * (if (8 : Fin 11) = i then 1 else 0) +
          be * (if (10 : Fin 11) = i then 1 else 0)) := by
  let g : (Fin 11 → ℝ) → ℝ × ℝ × ℝ := fun w ↦ (w 0, w 1, w 2)
  have hg := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 0).hasFDerivAt
    (x := z)).prodMk
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 1).hasFDerivAt
      (x := z)).prodMk
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) 2).hasFDerivAt (x := z)))
  have hΛg := (hΛ.differentiable (by simp) (g z)).hasFDerivAt.comp z hg
  let R : (Fin 11 → ℝ) → ℝ := fun w ↦
    w 4 + a * w 3 + lam * w 2 * w 3 - al * w 2 ^ 2 * w 3 + mu * w 8 + be * w 10
  have hp : ∀ k : Fin 11, DifferentiableAt ℝ (fun w : Fin 11 → ℝ ↦ w k) z :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 11 ↦ ℝ) k).differentiableAt
  have hR_diff : DifferentiableAt ℝ R z :=
    (((((hp 4).add ((hp 3).const_mul a)).add (((hp 2).const_mul lam).mul (hp 3))).sub
      ((((hp 2).pow 2).const_mul al).mul (hp 3))).add ((hp 8).const_mul mu)).add
      ((hp 10).const_mul be)
  rw [show nlgkMultLagrangian Λ a lam al mu be = fun w ↦ (Λ ∘ g) w * R w from rfl,
    jetPartial_mul i hΛg.differentiableAt hR_diff]
  have h1 : jetPartial i (Λ ∘ g) z =
      (if (0 : Fin 11) = i then 1 else 0) * partialX Λ (z 0, z 1, z 2) +
        (if (1 : Fin 11) = i then 1 else 0) * partialT Λ (z 0, z 1, z 2) +
        (if (2 : Fin 11) = i then 1 else 0) * partialU Λ (z 0, z 1, z 2) := by
    rw [jetPartial_apply, hΛg.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_base_eq_coord_sum (hΛ.differentiable (by simp) (g z))]
    fin_cases i <;> simp [g]
  have h2 : jetPartial i R z =
      (if (4 : Fin 11) = i then 1 else 0) +
        (a + lam * z 2 - al * z 2 ^ 2) * (if (3 : Fin 11) = i then 1 else 0) +
        (lam * z 3 - 2 * al * z 2 * z 3) * (if (2 : Fin 11) = i then 1 else 0) +
        mu * (if (8 : Fin 11) = i then 1 else 0) + be * (if (10 : Fin 11) = i then 1 else 0) := by
    have hpow : jetPartial i (fun w : Fin 11 → ℝ ↦ w 2 ^ 2) z =
        2 * z 2 * (if (2 : Fin 11) = i then 1 else 0) := by
      rw [show (fun w : Fin 11 → ℝ ↦ w 2 ^ 2) = fun w ↦ w 2 * w 2 by ext w; ring,
        jetPartial_mul i (hp 2) (hp 2), jetPartial_coord]; ring
    dsimp only [R]
    rw [jetPartial_add i _ ((hp 10).const_mul be), jetPartial_add i _ ((hp 8).const_mul mu),
      jetPartial_sub i (F := fun w : Fin 11 → ℝ ↦ w 4 + a * w 3 + lam * w 2 * w 3)
        (G := fun w : Fin 11 → ℝ ↦ al * w 2 ^ 2 * w 3)
        (((hp 4).add ((hp 3).const_mul a)).add (((hp 2).const_mul lam).mul (hp 3)))
        ((((hp 2).pow 2).const_mul al).mul (hp 3)),
      jetPartial_add i (F := fun w : Fin 11 → ℝ ↦ w 4 + a * w 3)
        (G := fun w : Fin 11 → ℝ ↦ lam * w 2 * w 3)
        ((hp 4).add ((hp 3).const_mul a)) (((hp 2).const_mul lam).mul (hp 3)),
      jetPartial_add i (hp 4) ((hp 3).const_mul a),
      jetPartial_mul i ((hp 2).const_mul lam) (hp 3),
      jetPartial_mul i (F := fun w : Fin 11 → ℝ ↦ al * w 2 ^ 2)
        (G := fun w : Fin 11 → ℝ ↦ w 3) (((hp 2).pow 2).const_mul al) (hp 3),
      jetPartial_smul i a (hp 3), jetPartial_smul i lam (hp 2),
      jetPartial_smul i al (F := fun w : Fin 11 → ℝ ↦ w 2 ^ 2) ((hp 2).pow 2),
      jetPartial_smul i mu (hp 8), jetPartial_smul i be (hp 10), jetPartial_coord, hpow]
    · simp only [jetPartial_coord]; ring
    · exact (((hp 4).add ((hp 3).const_mul a)).add (((hp 2).const_mul lam).mul (hp 3))).sub
        ((((hp 2).pow 2).const_mul al).mul (hp 3))
    · exact (((((hp 4).add ((hp 3).const_mul a)).add (((hp 2).const_mul lam).mul (hp 3))).sub
        ((((hp 2).pow 2).const_mul al).mul (hp 3))).add ((hp 8).const_mul mu))
  rw [h1, h2]; rfl

/-- **Variational identity for zero-order multipliers (`Eq. (41)`)**: expanding
$E_u[\Lambda(x,t,u)\,\Delta_1(u)]$ yields
$\Lambda_u(\mu u_{xxx} + \beta u_{xxxxx}) - \Lambda_t - \Lambda_x(a + \lambda u - \alpha u^2) -
\mu D_x^3(\Lambda(x,t,u)) - \beta D_x^5(\Lambda(x,t,u))$. -/
theorem eulerNlgkMult_eq {Λ : ℝ × ℝ × ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) (hu : ContDiff ℝ ⊤ u) (a lam al mu be : ℝ) (p : ℝ × ℝ) :
    eulerNlgkMult Λ a lam al mu be u p =
      partialU Λ (p.1, p.2, u p) * (mu * dxIter 3 u p + be * dxIter 5 u p) -
        partialT Λ (p.1, p.2, u p) -
        partialX Λ (p.1, p.2, u p) * (a + lam * u p - al * u p ^ 2) -
        mu * (totalDx^[3] (fun q ↦ Λ (q.1, q.2, u q))) p -
        be * (totalDx^[5] (fun q ↦ Λ (q.1, q.2, u q))) p := by
  have hp_eval : ∀ (k : Fin 11) (_ : 2 ≤ k.val),
      (fun q ↦ Variational.jetCoordPartial k (nlgkMultLagrangian Λ a lam al mu be)
          (Variational.bivariateJet5Eval u q)) =
        fun q ↦ (if (2 : Fin 11) = k then 1 else 0) *
            (partialU Λ (q.1, q.2, u q) * nlgkResidual a lam al mu be u q +
              Λ (q.1, q.2, u q) * (lam * dxIter 1 u q - 2 * al * u q * dxIter 1 u q)) +
          Λ (q.1, q.2, u q) * ((if (4 : Fin 11) = k then 1 else 0) +
            (a + lam * u q - al * u q ^ 2) * (if (3 : Fin 11) = k then 1 else 0) +
            mu * (if (8 : Fin 11) = k then 1 else 0) +
            be * (if (10 : Fin 11) = k then 1 else 0)) := by
    intro k hk; ext q
    change jetPartial k (nlgkMultLagrangian Λ a lam al mu be) (jet5Eval u q) = _
    rw [jetPartial_nlgkMultLagrangian k hΛ]
    simp only [jet5Eval_eq, Matrix.cons_val, Fin.isValue, nlgkResidual_apply]
    fin_cases k
    all_goals first
      | (exfalso; revert hk; decide)
      | (dsimp; ring)
  have hdt0 : Variational.bivariateTotalSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext (totalDt_const 0)
  have hdx0 : Variational.bivariateTotalFst (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 :=
    funext (totalDx_const 0)
  rw [eulerNlgkMult_apply, eulerOp5_apply, Variational.bivariateEulerOp5_apply,
    congrFun (hp_eval 2 (by decide)) p, hp_eval 3 (by decide), hp_eval 4 (by decide),
    hp_eval 5 (by decide), hp_eval 6 (by decide), hp_eval 7 (by decide),
    hp_eval 8 (by decide), hp_eval 9 (by decide), hp_eval 10 (by decide)]
  simp only [Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, zero_add, mul_zero, add_zero, mul_one]
  rw [totalDx_iterate_zero 2, totalDx_iterate_zero 4, totalDt_iterate_zero 2, hdt0, hdx0]
  dsimp only
  have hΛ_dx : DifferentiableAt ℝ (fun y ↦ Λ (y, p.2, u (y, p.2))) p.1 :=
    ((hΛ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk hu))).comp
      (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1
  have hu_dx : DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 :=
    (hu.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) p.1
  have hpoly : HasDerivAt (fun y ↦ a + lam * u (y, p.2) - al * u (y, p.2) ^ 2)
      (lam * deriv (fun y ↦ u (y, p.2)) p.1 - 2 * al * u p * deriv (fun y ↦ u (y, p.2)) p.1) p.1 :=
    (((hasDerivAt_const p.1 a).add (hu_dx.hasDerivAt.const_mul lam)).sub
      ((hu_dx.hasDerivAt.pow 2).const_mul al)).congr_deriv (by ring)
  have hd_prod : Variational.bivariateTotalFst
        (fun q ↦ Λ (q.1, q.2, u q) * (a + lam * u q - al * u q ^ 2)) p =
      Variational.bivariateTotalFst (fun q ↦ Λ (q.1, q.2, u q)) p *
          (a + lam * u p - al * u p ^ 2) +
        Λ (p.1, p.2, u p) * (lam * dxIter 1 u p - 2 * al * u p * dxIter 1 u p) := by
    change totalDx (fun q ↦ Λ (q.1, q.2, u q) * (a + lam * u q - al * u q ^ 2)) p =
      totalDx (fun q ↦ Λ (q.1, q.2, u q)) p * (a + lam * u p - al * u p ^ 2) +
        Λ (p.1, p.2, u p) * (lam * dxIter 1 u p - 2 * al * u p * dxIter 1 u p)
    rw [totalDx_mul hΛ_dx
      (((differentiableAt_const a).add (hu_dx.const_mul lam)).sub ((hu_dx.pow 2).const_mul al))]
    simp only [totalDx_apply, dxIter_apply, iteratedDeriv_one]
    rw [hpoly.deriv]
  simp only [mul_comm _ mu, mul_comm _ be]
  have h1 : Variational.bivariateTotalFst (fun q ↦ Λ (q.1, q.2, u q)) p =
      partialX Λ (p.1, p.2, u p) + dxIter 1 u p * partialU Λ (p.1, p.2, u p) :=
    totalDx_comp_slice hΛ hu p
  have h2 : Variational.bivariateTotalSnd (fun q ↦ Λ (q.1, q.2, u q)) p =
      partialT Λ (p.1, p.2, u p) + dt u p * partialU Λ (p.1, p.2, u p) :=
    totalDt_comp_slice hΛ hu p
  have h3 : (Variational.bivariateTotalFst^[3] (fun q ↦ mu * Λ (q.1, q.2, u q))) p =
      mu * (Variational.bivariateTotalFst^[3] (fun q ↦ Λ (q.1, q.2, u q))) p :=
    congrFun (totalDx_iterate_const_mul (k := 3) mu (fun q ↦ Λ (q.1, q.2, u q))) p
  have h5 : (Variational.bivariateTotalFst^[5] (fun q ↦ be * Λ (q.1, q.2, u q))) p =
      be * (Variational.bivariateTotalFst^[5] (fun q ↦ Λ (q.1, q.2, u q))) p :=
    congrFun (totalDx_iterate_const_mul (k := 5) be (fun q ↦ Λ (q.1, q.2, u q))) p
  rw [hd_prod, h1, h2, h3, h5, nlgkResidual_apply]; ring

/-- Overdetermined determining system (`Eq. (42)`) for a zero-order multiplier $\Lambda(x, t, u)$:
$\Lambda_{uu} = 0$, $\Lambda_{xu} = 0$, and
$-\Lambda_t - \beta \Lambda_{xxxxx} - \mu \Lambda_{xxx} -
\Lambda_x(-\alpha u^2 + \lambda u + a) = 0$. -/
def IsNlgkMultiplierDetSystem (a lam al mu be : ℝ) (Λ : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ p : ℝ × ℝ × ℝ, partialU (partialU Λ) p = 0 ∧ partialU (partialX Λ) p = 0 ∧
    -partialT Λ p - be * (partialX^[5] Λ) p - mu * (partialX^[3] Λ) p -
      partialX Λ p * (-al * p.2.2 ^ 2 + lam * p.2.2 + a) = 0
/-- Definitional formula for `Papers.arxiv_2104_01427.IsNlgkMultiplierDetSystem`. -/
lemma isNlgkMultiplierDetSystem_def (a lam al mu be : ℝ) (Λ : ℝ × ℝ × ℝ → ℝ) :
    IsNlgkMultiplierDetSystem a lam al mu be Λ =
      (∀ p : ℝ × ℝ × ℝ, partialU (partialU Λ) p = 0 ∧ partialU (partialX Λ) p = 0 ∧
        -partialT Λ p - be * (partialX^[5] Λ) p - mu * (partialX^[3] Λ) p -
          partialX Λ p * (-al * p.2.2 ^ 2 + lam * p.2.2 + a) = 0) := rfl
/-- Pointwise characterization of `Papers.arxiv_2104_01427.IsNlgkMultiplierDetSystem`. -/
lemma isNlgkMultiplierDetSystem_iff {a lam al mu be : ℝ} {Λ : ℝ × ℝ × ℝ → ℝ} :
    IsNlgkMultiplierDetSystem a lam al mu be Λ ↔
      ∀ p : ℝ × ℝ × ℝ, partialU (partialU Λ) p = 0 ∧ partialU (partialX Λ) p = 0 ∧
        -partialT Λ p - be * (partialX^[5] Λ) p - mu * (partialX^[3] Λ) p -
          partialX Λ p * (-al * p.2.2 ^ 2 + lam * p.2.2 + a) = 0 := Iff.rfl

/-- First elementary zero-order multiplier $\Lambda_1(x, t, u) = 1$ (`Eq. (43)`). -/
def nlgkMult1 (_ : ℝ × ℝ × ℝ) : ℝ := 1
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkMult1`. -/
lemma nlgkMult1_def : nlgkMult1 = fun _ : ℝ × ℝ × ℝ ↦ (1 : ℝ) := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkMult1`. -/
@[simp, grind =] lemma nlgkMult1_apply (p : ℝ × ℝ × ℝ) : nlgkMult1 p = 1 := rfl

/-- Second elementary zero-order multiplier $\Lambda_2(x, t, u) = u$ (`Eq. (43)`). -/
def nlgkMult2 (p : ℝ × ℝ × ℝ) : ℝ := p.2.2
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkMult2`. -/
lemma nlgkMult2_def : nlgkMult2 = fun p : ℝ × ℝ × ℝ ↦ p.2.2 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkMult2`. -/
@[simp, grind =] lemma nlgkMult2_apply (p : ℝ × ℝ × ℝ) : nlgkMult2 p = p.2.2 := rfl

/-- $\Lambda_1(x, t, u) = 1$ satisfies the determining system `Eq. (42)` for all parameters. -/
theorem isNlgkMultiplierDetSystem_nlgkMult1 (a lam al mu be : ℝ) :
    IsNlgkMultiplierDetSystem a lam al mu be nlgkMult1 := by
  have hpx : partialX nlgkMult1 = fun _ ↦ 0 := by ext q; simp [nlgkMult1_def]
  have hpt : partialT nlgkMult1 = fun _ ↦ 0 := by ext q; simp [nlgkMult1_def]
  have hpu : partialU nlgkMult1 = fun _ ↦ 0 := by ext q; simp [nlgkMult1_def]
  have hxk : ∀ k : ℕ, partialX^[k + 1] nlgkMult1 = fun _ ↦ 0 := fun k ↦ by
    induction k with
    | zero => exact hpx
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext r; simp
  intro p; rw [hxk 2, hxk 4, hpu, hpx, hpt]; simp

/-- $\Lambda_2(x, t, u) = u$ satisfies the determining system `Eq. (42)` for all parameters. -/
theorem isNlgkMultiplierDetSystem_nlgkMult2 (a lam al mu be : ℝ) :
    IsNlgkMultiplierDetSystem a lam al mu be nlgkMult2 := by
  have hpx : partialX nlgkMult2 = fun _ ↦ 0 := by ext q; simp [nlgkMult2_def]
  have hpt : partialT nlgkMult2 = fun _ ↦ 0 := by ext q; simp [nlgkMult2_def]
  have hpu : partialU nlgkMult2 = fun _ ↦ 1 := by ext q; simp [nlgkMult2_def]
  have hxk : ∀ k : ℕ, partialX^[k + 1] nlgkMult2 = fun _ ↦ 0 := fun k ↦ by
    induction k with
    | zero => exact hpx
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ext r; simp
  intro p; rw [hxk 2, hxk 4, hpu, hpx, hpt]; simp

private lemma contDiff_partialX {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialX f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialX (hf.contDiffAt.of_le le_top)

private lemma contDiff_partialT {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialT f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialT (hf.contDiffAt.of_le le_top)

private lemma contDiff_partialU {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialU f) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_partialU (hf.contDiffAt.of_le le_top)

private lemma contDiff_partialX_iterate (k : ℕ) {f : ℝ × ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (partialX^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact contDiff_partialX ih

private lemma partialX_iterate_slice_u {Λ : ℝ × ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ⊤ Λ)
    (hxu : ∀ p, partialU (partialX Λ) p = 0) :
    ∀ (k : ℕ) (x t u : ℝ), (partialX^[k + 1] Λ) (x, t, u) = (partialX^[k + 1] Λ) (x, t, 0) := by
  intro k; induction k with
  | zero =>
    intro x t u
    exact eq_of_partialU_eq_zero ((contDiff_partialX hΛ).differentiable (by simp)) hxu x t u
  | succ k ih =>
    intro x t u
    have hfk := contDiff_partialX_iterate (k + 1) hΛ
    have hstep_u : (partialX^[k + 2] Λ) (x, t, u) = partialX (partialX^[k + 1] Λ) (x, t, u) :=
      congrFun (Function.iterate_succ_apply' partialX (k + 1) Λ) (x, t, u)
    have hstep_0 : (partialX^[k + 2] Λ) (x, t, 0) = partialX (partialX^[k + 1] Λ) (x, t, 0) :=
      congrFun (Function.iterate_succ_apply' partialX (k + 1) Λ) (x, t, 0)
    rw [hstep_u, hstep_0,
      ← (hasDerivAt_sliceX (hfk.differentiable (by simp) (x, t, u))).deriv,
      ← (hasDerivAt_sliceX (hfk.differentiable (by simp) (x, t, 0))).deriv]
    congr 1; ext y; exact ih y t u

private lemma detSystem_affine_decomp {Λ : ℝ × ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ⊤ Λ)
    (huu : ∀ p, partialU (partialU Λ) p = 0) (hxu : ∀ p, partialU (partialX Λ) p = 0)
    (x t u : ℝ) :
    Λ (x, t, u) = Λ (x, t, 0) + partialU Λ (0, t, 0) * u := by
  have hx_du : ∀ p, partialX (partialU Λ) p = 0 := fun p ↦
    (partialX_partialU_eq (hΛ.contDiffAt.of_le le_top)).trans (hxu p)
  have hB : ∀ p, partialU Λ p = partialU Λ (0, p.2.1, 0) := fun p ↦
    eq_of_partialX_partialU_eq_zero ((contDiff_partialU hΛ).differentiable (by simp))
      hx_du huu p.1 p.2.1 p.2.2
  have hg_diff :
      Differentiable ℝ (fun q : ℝ × ℝ × ℝ ↦ Λ q - partialU Λ (0, q.2.1, 0) * q.2.2) :=
    (hΛ.differentiable (by simp)).sub
      ((((contDiff_partialU hΛ).comp (contDiff_const.prodMk
        (contDiff_snd.fst.prodMk contDiff_const))).differentiable (by simp)).mul
        differentiable_snd.snd)
  have hg_u :
      ∀ q, partialU (fun r : ℝ × ℝ × ℝ ↦ Λ r - partialU Λ (0, r.2.1, 0) * r.2.2) q = 0 := by
    intro q; rw [← (hasDerivAt_sliceU (hg_diff q)).deriv]; dsimp only
    have hs := (hasDerivAt_sliceU (hΛ.differentiable (by simp) q)).sub
      ((hasDerivAt_id q.2.2).const_mul (partialU Λ (0, q.2.1, 0)))
    have hs' : HasDerivAt (fun w ↦ Λ (q.1, q.2.1, w) - partialU Λ (0, q.2.1, 0) * w)
        (partialU Λ q - partialU Λ (0, q.2.1, 0) * 1) q.2.2 := hs
    rw [hs'.deriv, hB q]; ring
  have hg_eq := eq_of_partialU_eq_zero hg_diff hg_u x t u
  dsimp only at hg_eq; linarith

private lemma totalDx_iterate_affine_slice (A : ℝ × ℝ → ℝ) (B : ℝ → ℝ) (u : ℝ × ℝ → ℝ)
    (hA : ContDiff ℝ ⊤ A) (hu : ContDiff ℝ ⊤ u) :
    ∀ k : ℕ, totalDx^[k] (fun q ↦ A q + B q.2 * u q) =
      fun q ↦ totalDx^[k] A q + B q.2 * dxIter k u q := by
  intro k; induction k with
  | zero => ext q; simp
  | succ k ih =>
    ext q
    have hAk := contDiff_totalDx_iterate_nat (n := 1) (k := k) (hA.of_le le_top)
    have hxk_d : DifferentiableAt ℝ (fun y ↦ dxIter k u (y, q.2)) q.1 :=
      ((contDiff_dxIter_nat 1 k hu).comp (contDiff_id.prodMk contDiff_const)).differentiable
        one_ne_zero q.1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      totalDx_add ((hAk.comp (contDiff_id.prodMk contDiff_const)).differentiable one_ne_zero q.1)
        (hxk_d.const_mul (B q.2))]
    simp only [totalDx_apply, dxIter_apply] at hxk_d ⊢
    have hsucc : deriv (fun y ↦ iteratedDeriv k (fun y ↦ u (y, q.2)) y) q.1 =
        iteratedDeriv (k + 1) (fun y ↦ u (y, q.2)) q.1 :=
      congrFun (iteratedDeriv_succ (f := fun y ↦ u (y, q.2)) (n := k)).symm q.1
    rw [deriv_const_mul (B q.2) hxk_d, hsucc]

private lemma totalDx_iterate_slice_const {Λ : ℝ × ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ⊤ Λ) (u₀ : ℝ) :
    ∀ k : ℕ, totalDx^[k] (fun q : ℝ × ℝ ↦ Λ (q.1, q.2, u₀)) =
      fun q : ℝ × ℝ ↦ (partialX^[k] Λ) (q.1, q.2, u₀) := by
  intro k; induction k with
  | zero => ext q; simp
  | succ k ih =>
    ext q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, totalDx_apply]
    dsimp only
    rw [(hasDerivAt_sliceX ((contDiff_partialX_iterate k hΛ).differentiable (by simp)
      (q.1, q.2, u₀))).deriv]

/-- **Sufficiency of the determining system (`Eq. (42)`)**: every smooth multiplier $\Lambda$
solving `IsNlgkMultiplierDetSystem` makes $E_u[\Lambda \Delta_1](u) = 0$ identically. -/
theorem eulerNlgkMult_eq_zero_of_isNlgkMultiplierDetSystem {Λ : ℝ × ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) {a lam al mu be : ℝ}
    (hdet : IsNlgkMultiplierDetSystem a lam al mu be Λ)
    {u : ℝ × ℝ → ℝ} (hu : ContDiff ℝ ⊤ u) (p : ℝ × ℝ) :
    eulerNlgkMult Λ a lam al mu be u p = 0 := by
  have huu : ∀ q, partialU (partialU Λ) q = 0 := fun q ↦ (hdet q).1
  have hxu : ∀ q, partialU (partialX Λ) q = 0 := fun q ↦ (hdet q).2.1
  have hA : ContDiff ℝ ⊤ (fun q : ℝ × ℝ ↦ Λ (q.1, q.2, 0)) :=
    hΛ.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))
  have hdecomp : (fun q : ℝ × ℝ ↦ Λ (q.1, q.2, u q)) =
      fun q : ℝ × ℝ ↦ Λ (q.1, q.2, 0) + partialU Λ (0, q.2, 0) * u q := by
    ext q; exact detSystem_affine_decomp hΛ huu hxu q.1 q.2 (u q)
  have hB_eq : partialU Λ (0, p.2, 0) = partialU Λ (p.1, p.2, u p) :=
    (eq_of_partialX_partialU_eq_zero ((contDiff_partialU hΛ).differentiable (by simp))
      (fun q ↦ (partialX_partialU_eq (hΛ.contDiffAt.of_le le_top)).trans (hxu q))
      huu p.1 p.2 (u p)).symm
  have hdk : ∀ k : ℕ, (totalDx^[k] (fun q ↦ Λ (q.1, q.2, u q))) p =
      (partialX^[k] Λ) (p.1, p.2, 0) + partialU Λ (p.1, p.2, u p) * dxIter k u p := fun k ↦ by
    rw [hdecomp]
    rw [congrFun (totalDx_iterate_affine_slice
        (fun q : ℝ × ℝ ↦ Λ (q.1, q.2, 0)) (fun t : ℝ ↦ partialU Λ (0, t, 0)) u hA hu k) p,
      congrFun (totalDx_iterate_slice_const hΛ 0 k) p, hB_eq]
  have hx0 : partialX Λ (p.1, p.2, u p) = partialX Λ (p.1, p.2, 0) := by
    simpa using partialX_iterate_slice_u hΛ hxu 0 p.1 p.2 (u p)
  have hdet_p := (hdet (p.1, p.2, u p)).2.2
  rw [hx0, partialX_iterate_slice_u hΛ hxu 2 p.1 p.2 (u p),
    partialX_iterate_slice_u hΛ hxu 4 p.1 p.2 (u p)] at hdet_p
  rw [eulerNlgkMult_eq hΛ hu, hdk 3, hdk 5, hx0]
  dsimp only [Function.iterate_zero_apply] at hdet_p ⊢
  ring_nf at hdet_p ⊢; linarith

private def quarticProbe (x₀ u₀ v₁ v₄ : ℝ) (p : ℝ × ℝ) : ℝ :=
  u₀ + v₁ * (p.1 - x₀) + (v₄ / 24) * (p.1 - x₀) ^ 4

private lemma contDiff_quarticProbe (x₀ u₀ v₁ v₄ : ℝ) :
    ContDiff ℝ ⊤ (quarticProbe x₀ u₀ v₁ v₄) :=
  (contDiff_const.add (contDiff_const.mul (contDiff_fst.sub contDiff_const))).add
    (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 4))

private lemma totalDx_iterate_eq_iteratedDeriv (k : ℕ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (totalDx^[k] f) p = iteratedDeriv k (fun y ↦ f (y, p.2)) p.1 := by
  rw [totalDx_iterate_eq_dxIter, dxIter_apply]

private lemma iteratedDeriv_sub_const_pow_at (x₀ : ℝ) :
    ∀ (n k : ℕ), iteratedDeriv k (fun y : ℝ ↦ (y - x₀) ^ n) x₀ =
      if k = n then (Nat.factorial n : ℝ) else 0
  | 0, 0 => by simp
  | 0, k + 1 => by simp [iteratedDeriv_succ']
  | n + 1, 0 => by simp
  | n + 1, k + 1 => by
    have hd : deriv (fun z : ℝ ↦ (z - x₀) ^ (n + 1)) =
        fun y : ℝ ↦ ((n + 1 : ℝ)) * (y - x₀) ^ n := by
      ext y
      have hz : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 y := by
        simpa using (hasDerivAt_id y).sub_const x₀
      exact (((hz.pow (n + 1)).congr_deriv (by push_cast; ring)).deriv)
    have hpow_c : ContDiffAt ℝ k (fun y : ℝ ↦ (y - x₀) ^ n) x₀ :=
      ((contDiff_id.sub contDiff_const).pow n).contDiffAt.of_le le_top
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul (hf := hpow_c),
      iteratedDeriv_sub_const_pow_at x₀ n k]
    by_cases hkn : k = n
    · subst hkn; simp [Nat.factorial_succ]
    · simp [hkn]

private lemma quarticProbe_slice_diff {Λ : ℝ × ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ⊤ Λ)
    (x₀ t₀ u₀ v₁ : ℝ) :
    (totalDx^[3] (fun q ↦ Λ (q.1, q.2, quarticProbe x₀ u₀ v₁ 1 q))) (x₀, t₀) -
      (totalDx^[3] (fun q ↦ Λ (q.1, q.2, quarticProbe x₀ u₀ v₁ 0 q))) (x₀, t₀) = 0 ∧
    (totalDx^[5] (fun q ↦ Λ (q.1, q.2, quarticProbe x₀ u₀ v₁ 1 q))) (x₀, t₀) -
      (totalDx^[5] (fun q ↦ Λ (q.1, q.2, quarticProbe x₀ u₀ v₁ 0 q))) (x₀, t₀) =
      5 * (partialX (partialU Λ) (x₀, t₀, u₀) + v₁ * partialU (partialU Λ) (x₀, t₀, u₀)) := by
  let q1 : ℝ → ℝ := fun y ↦ quarticProbe x₀ u₀ v₁ 1 (y, t₀)
  let q0 : ℝ → ℝ := fun y ↦ quarticProbe x₀ u₀ v₁ 0 (y, t₀)
  let D1 : (ℝ × ℝ × ℝ → ℝ) → (ℝ × ℝ × ℝ → ℝ) := fun F p ↦ partialX F p + v₁ * partialU F p
  have hD1 : ∀ F, ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ (D1 F) := fun F hF ↦
    (contDiff_partialX hF).add (contDiff_const.mul (contDiff_partialU hF))
  let Δ : (ℝ × ℝ × ℝ → ℝ) → ℝ → ℝ := fun F y ↦ F (y, t₀, q1 y) - F (y, t₀, q0 y)
  have hq1_c : ContDiff ℝ ⊤ q1 := (contDiff_quarticProbe x₀ u₀ v₁ 1).comp
    (contDiff_id.prodMk contDiff_const)
  have hq0_c : ContDiff ℝ ⊤ q0 := (contDiff_quarticProbe x₀ u₀ v₁ 0).comp
    (contDiff_id.prodMk contDiff_const)
  have hq1_0 : q1 x₀ = u₀ := by dsimp only [q1, quarticProbe]; ring
  have hq0_0 : q0 x₀ = u₀ := by dsimp only [q0, quarticProbe]; ring
  have hΔ_c : ∀ F, ContDiff ℝ ⊤ F → ContDiff ℝ ⊤ (Δ F) := fun F hF ↦
    (hF.comp (contDiff_id.prodMk (contDiff_const.prodMk hq1_c))).sub
      (hF.comp (contDiff_id.prodMk (contDiff_const.prodMk hq0_c)))
  have hΔ_deriv : ∀ F, ContDiff ℝ ⊤ F →
      deriv (Δ F) =
        fun y ↦ Δ (D1 F) y + (1 / 6) * ((y - x₀) ^ 3 * partialU F (y, t₀, q1 y)) := by
    intro F hF; ext y
    have hz : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 y := by
      simpa using (hasDerivAt_id y).sub_const x₀
    have hq1d : HasDerivAt q1 (v₁ + (1 / 6) * (y - x₀) ^ 3) y :=
      (((hasDerivAt_const y u₀).add (hz.const_mul v₁)).add
        ((hz.pow 4).const_mul (1 / 24))).congr_deriv (by ring)
    have hq0d : HasDerivAt q0 v₁ y :=
      (((hasDerivAt_const y u₀).add (hz.const_mul v₁)).add
        ((hz.pow 4).const_mul (0 / 24))).congr_deriv (by ring)
    have hd1 := hasDerivAt_comp_slice
      (hF.differentiable (by simp) (y, t₀, q1 y)) hq1d.differentiableAt
    have hd0 := hasDerivAt_comp_slice
      (hF.differentiable (by simp) (y, t₀, q0 y)) hq0d.differentiableAt
    rw [hq1d.deriv] at hd1; rw [hq0d.deriv] at hd0
    change deriv ((fun y ↦ F (y, t₀, q1 y)) - fun y ↦ F (y, t₀, q0 y)) y = _
    rw [(hd1.sub hd0).deriv]; dsimp only [D1]; ring
  have h0 : ∀ F, Δ F x₀ = 0 := fun F ↦ by dsimp only [Δ]; rw [hq1_0, hq0_0, sub_self]
  have h1 : ∀ F, ContDiff ℝ ⊤ F → iteratedDeriv 1 (Δ F) x₀ = 0 := fun F hF ↦ by
    rw [iteratedDeriv_one, hΔ_deriv F hF]; dsimp only; rw [h0 (D1 F)]; ring
  have hp3_le : ∀ {G : ℝ → ℝ} (hG : ContDiff ℝ ⊤ G) {k : ℕ} (hk : k ≤ 3),
      iteratedDeriv k (fun y : ℝ ↦ (y - x₀) ^ 3 * G y) x₀ = if k = 3 then 6 * G x₀ else 0 := by
    intro G hG k hk
    have hp3c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 3) := (contDiff_id.sub contDiff_const).pow 3
    change iteratedDeriv k ((fun y : ℝ ↦ (y - x₀) ^ 3) * G) x₀ = _
    rw [iteratedDeriv_mul (f := fun y : ℝ ↦ (y - x₀) ^ 3) (g := G)
      (hp3c.contDiffAt.of_le le_top) (hG.contDiffAt.of_le le_top)]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i (fun y : ℝ ↦ (y - x₀) ^ 3) x₀ *
          iteratedDeriv (k - i) G x₀ =
          if i = 3 then (k.choose 3 : ℝ) * 6 * iteratedDeriv (k - 3) G x₀ else 0 := by
      intro i _; rw [iteratedDeriv_sub_const_pow_at x₀ 3 i]
      split_ifs with hi
      · subst hi; simp [Nat.factorial]
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    rcases Nat.eq_or_lt_of_le hk with rfl | hlt
    · simp
    · simp only [Finset.mem_range]; split_ifs <;> first | rfl | omega
  have hp3_four : ∀ {G : ℝ → ℝ} (hG : ContDiff ℝ ⊤ G),
      iteratedDeriv 4 (fun y : ℝ ↦ (y - x₀) ^ 3 * G y) x₀ = 24 * deriv G x₀ := by
    intro G hG
    have hp3c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 3) := (contDiff_id.sub contDiff_const).pow 3
    change iteratedDeriv 4 ((fun y : ℝ ↦ (y - x₀) ^ 3) * G) x₀ = _
    rw [iteratedDeriv_mul (f := fun y : ℝ ↦ (y - x₀) ^ 3) (g := G)
      (hp3c.contDiffAt.of_le le_top) (hG.contDiffAt.of_le le_top),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [iteratedDeriv_sub_const_pow_at, Nat.reduceEqDiff, ↓reduceIte,
      zero_mul, mul_zero, zero_add, add_zero, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceSub, iteratedDeriv_zero,
      iteratedDeriv_one]
    norm_num
  have hstep : ∀ {F : ℝ × ℝ × ℝ → ℝ} (hF : ContDiff ℝ ⊤ F) {k : ℕ} (hk : k ≤ 3),
      iteratedDeriv (k + 1) (Δ F) x₀ =
        iteratedDeriv k (Δ (D1 F)) x₀ +
          (1 / 6) * (if k = 3 then 6 * partialU F (x₀, t₀, u₀) else 0) := by
    intro F hF k hk
    have hG : ContDiff ℝ ⊤ (fun y : ℝ ↦ partialU F (y, t₀, q1 y)) :=
      (contDiff_partialU hF).comp (contDiff_id.prodMk (contDiff_const.prodMk hq1_c))
    have hprod_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 3 * partialU F (y, t₀, q1 y)) :=
      ((contDiff_id.sub contDiff_const).pow 3).mul hG
    have hterm :
        ContDiff ℝ ⊤ (fun y : ℝ ↦ (1 / 6) * ((y - x₀) ^ 3 * partialU F (y, t₀, q1 y))) :=
      contDiff_const.mul hprod_c
    rw [iteratedDeriv_succ', hΔ_deriv F hF, ← Pi.add_def,
      iteratedDeriv_add (n := k) ((hΔ_c (D1 F) (hD1 F hF)).contDiffAt.of_le le_top)
        (hterm.contDiffAt.of_le le_top),
      iteratedDeriv_const_mul (hf := hprod_c.contDiffAt.of_le le_top),
      hp3_le hG hk, hq1_0]
  have h2 : ∀ F, ContDiff ℝ ⊤ F → iteratedDeriv 2 (Δ F) x₀ = 0 := fun F hF ↦ by
    rw [hstep hF (by norm_num), h1 (D1 F) (hD1 F hF)]; simp
  have h3 : ∀ F, ContDiff ℝ ⊤ F → iteratedDeriv 3 (Δ F) x₀ = 0 := fun F hF ↦ by
    rw [hstep hF (by norm_num), h2 (D1 F) (hD1 F hF)]; simp
  have h4 : ∀ F, ContDiff ℝ ⊤ F → iteratedDeriv 4 (Δ F) x₀ = partialU F (x₀, t₀, u₀) :=
    fun F hF ↦ by rw [hstep hF (by norm_num), h3 (D1 F) (hD1 F hF)]; simp
  have hD1_eq : partialU (D1 Λ) (x₀, t₀, u₀) =
      partialX (partialU Λ) (x₀, t₀, u₀) + v₁ * partialU (partialU Λ) (x₀, t₀, u₀) := by
    have hdx : DifferentiableAt ℝ (partialX Λ) (x₀, t₀, u₀) :=
      (contDiff_partialX hΛ).differentiable (by simp) _
    have hdu : DifferentiableAt ℝ (partialU Λ) (x₀, t₀, u₀) :=
      (contDiff_partialU hΛ).differentiable (by simp) _
    have h1' : partialU (fun q ↦ partialX Λ q + v₁ * partialU Λ q) (x₀, t₀, u₀) =
        partialU (partialX Λ) (x₀, t₀, u₀) + v₁ * partialU (partialU Λ) (x₀, t₀, u₀) := by
      rw [partialU_add hdx (hdu.const_mul v₁), partialU_smul]
    rw [show D1 Λ = fun q ↦ partialX Λ q + v₁ * partialU Λ q from rfl, h1',
      ← partialX_partialU_eq (hΛ.contDiffAt.of_le le_top)]
  have h5 : iteratedDeriv 5 (Δ Λ) x₀ = 5 * partialU (D1 Λ) (x₀, t₀, u₀) := by
    have hG : ContDiff ℝ ⊤ (fun y : ℝ ↦ partialU Λ (y, t₀, q1 y)) :=
      (contDiff_partialU hΛ).comp (contDiff_id.prodMk (contDiff_const.prodMk hq1_c))
    have hprod_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 3 * partialU Λ (y, t₀, q1 y)) :=
      ((contDiff_id.sub contDiff_const).pow 3).mul hG
    have hterm :
        ContDiff ℝ ⊤ (fun y : ℝ ↦ (1 / 6) * ((y - x₀) ^ 3 * partialU Λ (y, t₀, q1 y))) :=
      contDiff_const.mul hprod_c
    have hG_deriv :
        deriv (fun y : ℝ ↦ partialU Λ (y, t₀, q1 y)) x₀ = partialU (D1 Λ) (x₀, t₀, u₀) := by
      have hz : HasDerivAt (fun z : ℝ ↦ z - x₀) 1 x₀ := by
        simpa using (hasDerivAt_id x₀).sub_const x₀
      have hq1d : HasDerivAt q1 (v₁ + (1 / 6) * (x₀ - x₀) ^ 3) x₀ :=
        (((hasDerivAt_const x₀ u₀).add (hz.const_mul v₁)).add
          ((hz.pow 4).const_mul (1 / 24))).congr_deriv (by ring)
      have hd := hasDerivAt_comp_slice
        ((contDiff_partialU hΛ).differentiable (by simp) (x₀, t₀, q1 x₀)) hq1d.differentiableAt
      rw [hq1d.deriv] at hd
      rw [hd.deriv, hq1_0, hD1_eq]; ring
    rw [iteratedDeriv_succ', hΔ_deriv Λ hΛ, ← Pi.add_def,
      iteratedDeriv_add (n := 4) ((hΔ_c (D1 Λ) (hD1 Λ hΛ)).contDiffAt.of_le le_top)
        (hterm.contDiffAt.of_le le_top),
      iteratedDeriv_const_mul (hf := hprod_c.contDiffAt.of_le le_top),
      h4 (D1 Λ) (hD1 Λ hΛ), hp3_four hG, hG_deriv]; ring
  have hsub_id : ∀ (n : ℕ) (hn : (n : WithTop ℕ∞) ≤ ⊤),
      iteratedDeriv n (fun y ↦ Λ (y, t₀, q1 y)) x₀ -
        iteratedDeriv n (fun y ↦ Λ (y, t₀, q0 y)) x₀ = iteratedDeriv n (Δ Λ) x₀ := by
    intro n hn
    have hc1' : ContDiffAt ℝ n (fun y ↦ Λ (y, t₀, q1 y)) x₀ :=
      (hΛ.comp (contDiff_id.prodMk (contDiff_const.prodMk hq1_c))).contDiffAt.of_le hn
    have hc0' : ContDiffAt ℝ n (fun y ↦ Λ (y, t₀, q0 y)) x₀ :=
      (hΛ.comp (contDiff_id.prodMk (contDiff_const.prodMk hq0_c))).contDiffAt.of_le hn
    exact (iteratedDeriv_sub hc1' hc0').symm
  rw [totalDx_iterate_eq_iteratedDeriv 3, totalDx_iterate_eq_iteratedDeriv 3,
    totalDx_iterate_eq_iteratedDeriv 5, totalDx_iterate_eq_iteratedDeriv 5,
    hsub_id 3 le_top, hsub_id 5 le_top]
  exact ⟨h3 Λ hΛ, by rw [h5, hD1_eq]⟩

/-- **Necessity of the determining system (`Eq. (42)`)**: when $\beta \neq 0$, any smooth
zero-order multiplier $\Lambda(x,t,u)$ satisfying $E_u[\Lambda \Delta_1](u) = 0$ identically for
all smooth functions `u` satisfies `IsNlgkMultiplierDetSystem`. -/
theorem isNlgkMultiplierDetSystem_of_eulerNlgkMult_eq_zero {Λ : ℝ × ℝ × ℝ → ℝ}
    (hΛ : ContDiff ℝ ⊤ Λ) {a lam al mu be : ℝ} (hbe : be ≠ 0)
    (heuler : ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ u →
      ∀ p : ℝ × ℝ, eulerNlgkMult Λ a lam al mu be u p = 0) :
    IsNlgkMultiplierDetSystem a lam al mu be Λ := by
  intro ⟨x₀, t₀, u₀⟩
  have hprobe :
      ∀ v₁ : ℝ, partialX (partialU Λ) (x₀, t₀, u₀) + v₁ * partialU (partialU Λ) (x₀, t₀, u₀) =
        0 := by
    intro v₁
    have he1 := heuler (quarticProbe x₀ u₀ v₁ 1) (contDiff_quarticProbe x₀ u₀ v₁ 1) (x₀, t₀)
    have he0 := heuler (quarticProbe x₀ u₀ v₁ 0) (contDiff_quarticProbe x₀ u₀ v₁ 0) (x₀, t₀)
    rw [eulerNlgkMult_eq hΛ (contDiff_quarticProbe x₀ u₀ v₁ 1)] at he1
    rw [eulerNlgkMult_eq hΛ (contDiff_quarticProbe x₀ u₀ v₁ 0)] at he0
    have hdx_val : ∀ (v₄ : ℝ) {k : ℕ}, k = 3 ∨ k = 5 →
        dxIter k (quarticProbe x₀ u₀ v₁ v₄) (x₀, t₀) = 0 := by
      intro v₄ k hk
      have hp1_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 1) :=
        (contDiff_id.sub contDiff_const).pow 1
      have hp4_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (y - x₀) ^ 4) :=
        (contDiff_id.sub contDiff_const).pow 4
      have hlin1_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ v₁ * (y - x₀) ^ 1) := contDiff_const.mul hp1_c
      have hlin_c : ContDiff ℝ ⊤ ((fun _ : ℝ ↦ u₀) + fun y : ℝ ↦ v₁ * (y - x₀) ^ 1) :=
        contDiff_const.add hlin1_c
      have hq4_c : ContDiff ℝ ⊤ (fun y : ℝ ↦ (v₄ / 24) * (y - x₀) ^ 4) := contDiff_const.mul hp4_c
      have heq_s : (fun y : ℝ ↦ quarticProbe x₀ u₀ v₁ v₄ (y, t₀)) =
          ((fun _ ↦ u₀) + fun y ↦ v₁ * (y - x₀) ^ 1) + fun y ↦ (v₄ / 24) * (y - x₀) ^ 4 := by
        ext y; simp [quarticProbe]
      rw [dxIter_apply, heq_s,
        iteratedDeriv_add (n := k) (hlin_c.contDiffAt.of_le le_top)
          (hq4_c.contDiffAt.of_le le_top),
        iteratedDeriv_add (n := k) (contDiff_const.contDiffAt.of_le le_top)
          (hlin1_c.contDiffAt.of_le le_top),
        iteratedDeriv_const_mul (hf := hp1_c.contDiffAt.of_le le_top),
        iteratedDeriv_const_mul (hf := hp4_c.contDiffAt.of_le le_top),
        iteratedDeriv_sub_const_pow_at x₀ 1 k, iteratedDeriv_sub_const_pow_at x₀ 4 k]
      rcases hk with rfl | rfl <;> simp [iteratedDeriv_succ']
    rcases quarticProbe_slice_diff hΛ x₀ t₀ u₀ v₁ with ⟨hd3_d, hd5_d⟩
    rw [show quarticProbe x₀ u₀ v₁ 1 (x₀, t₀) = u₀ by simp [quarticProbe],
      hdx_val 1 (Or.inl rfl), hdx_val 1 (Or.inr rfl)] at he1
    rw [show quarticProbe x₀ u₀ v₁ 0 (x₀, t₀) = u₀ by simp [quarticProbe],
      hdx_val 0 (Or.inl rfl), hdx_val 0 (Or.inr rfl)] at he0
    have hdiff := congrArg₂ (· - ·) he1 he0
    have hprod : 5 * be *
        (partialX (partialU Λ) (x₀, t₀, u₀) + v₁ * partialU (partialU Λ) (x₀, t₀, u₀)) = 0 := by
      linear_combination -hdiff - mu * hd3_d - be * hd5_d
    rcases mul_eq_zero.mp hprod with h5be | h5
    · rcases mul_eq_zero.mp h5be with h50 | hbe0
      · norm_num at h50
      · exact absurd hbe0 hbe
    · exact h5
  have hxu0 : partialX (partialU Λ) (x₀, t₀, u₀) = 0 := by simpa using hprobe 0
  have huu0 : partialU (partialU Λ) (x₀, t₀, u₀) = 0 := by have h1 := hprobe 1; linarith
  have hec := heuler (fun _ ↦ u₀) contDiff_const (x₀, t₀)
  rw [eulerNlgkMult_eq hΛ contDiff_const,
    congrFun (totalDx_iterate_slice_const hΛ u₀ 3) (x₀, t₀),
    congrFun (totalDx_iterate_slice_const hΛ u₀ 5) (x₀, t₀)] at hec
  have hdx0 : ∀ k : ℕ, dxIter (k + 1) (fun _ : ℝ × ℝ ↦ u₀) (x₀, t₀) = 0 := fun k ↦ by
    simp [dxIter_apply, iteratedDeriv_succ']
  rw [hdx0 2, hdx0 4] at hec
  refine ⟨huu0, (partialX_partialU_eq (hΛ.contDiffAt.of_le le_top)).symm.trans hxu0, ?_⟩
  linarith

/-- **Completeness classification of zero-order multipliers (`Eq. (43)`)**: when $\alpha \neq 0$,
a smooth function $\Lambda(x, t, u)$ satisfies `IsNlgkMultiplierDetSystem` if and only if
$\Lambda(x, t, u) = c_1 \Lambda_1(x, t, u) + c_2 \Lambda_2(x, t, u) = c_1 + c_2 u$ for constants
$c_1, c_2 \in \mathbb{R}$. -/
theorem nlgkMultiplier_classify {Λ : ℝ × ℝ × ℝ → ℝ} (hΛ : ContDiff ℝ ⊤ Λ)
    {a lam al mu be : ℝ} (hal : al ≠ 0) :
    IsNlgkMultiplierDetSystem a lam al mu be Λ ↔
      ∃ c₁ c₂ : ℝ, ∀ p : ℝ × ℝ × ℝ, Λ p = c₁ * nlgkMult1 p + c₂ * nlgkMult2 p := by
  constructor
  · intro hdet
    have huu : ∀ q, partialU (partialU Λ) q = 0 := fun q ↦ (hdet q).1
    have hxu : ∀ q, partialU (partialX Λ) q = 0 := fun q ↦ (hdet q).2.1
    have hdecomp := detSystem_affine_decomp hΛ huu hxu
    have ht_lin : ∀ x t u, partialT Λ (x, t, u) =
        partialT Λ (x, t, 0) + deriv (fun s ↦ partialU Λ (0, s, 0)) t * u := by
      intro x t u
      have hB_diff : Differentiable ℝ (fun s ↦ partialU Λ (0, s, 0)) :=
        ((contDiff_partialU hΛ).comp (contDiff_const.prodMk
          (contDiff_id.prodMk contDiff_const))).differentiable (by simp)
      have h2 := (hasDerivAt_sliceT (hΛ.differentiable (by simp) (x, t, 0))).add
        ((hB_diff t).hasDerivAt.mul_const u)
      have h2' : HasDerivAt (fun s ↦ Λ (x, s, 0) + partialU Λ (0, s, 0) * u)
          (partialT Λ (x, t, 0) + deriv (fun s ↦ partialU Λ (0, s, 0)) t * u) t := h2
      rw [← (hasDerivAt_sliceT (hΛ.differentiable (by simp) (x, t, u))).deriv, ← h2'.deriv,
        show (fun s ↦ Λ (x, s, u)) = fun s ↦ Λ (x, s, 0) + partialU Λ (0, s, 0) * u from
          funext fun s ↦ hdecomp x s u]
    have hx0 : ∀ x t, partialX Λ (x, t, 0) = 0 := by
      intro x t
      have hx_u : ∀ u₀ : ℝ, partialX Λ (x, t, u₀) = partialX Λ (x, t, 0) := fun u₀ ↦ by
        simpa using partialX_iterate_slice_u hΛ hxu 0 x t u₀
      have he_u : ∀ u₀ : ℝ,
          -partialT Λ (x, t, 0) - deriv (fun s ↦ partialU Λ (0, s, 0)) t * u₀ -
            be * (partialX^[5] Λ) (x, t, 0) - mu * (partialX^[3] Λ) (x, t, 0) -
            partialX Λ (x, t, 0) * (-al * u₀ ^ 2 + lam * u₀ + a) = 0 := by
        intro u₀; have he := (hdet (x, t, u₀)).2.2
        rw [hx_u u₀, partialX_iterate_slice_u hΛ hxu 2 x t u₀,
          partialX_iterate_slice_u hΛ hxu 4 x t u₀, ht_lin x t u₀] at he
        dsimp only [Function.iterate_zero_apply] at he
        ring_nf at he ⊢; exact he
      have he0 := he_u 0; have he1 := he_u 1; have hem1 := he_u (-1)
      rcases mul_eq_zero.mp (by linarith : 2 * al * partialX Λ (x, t, 0) = 0) with h2a | hzero
      · exact absurd (by linarith : al = 0) hal
      · exact hzero
    have hx_all : ∀ p, partialX Λ p = 0 := fun p ↦
      (partialX_iterate_slice_u hΛ hxu 0 p.1 p.2.1 p.2.2).trans (hx0 p.1 p.2.1)
    have hx_iter_all : ∀ (k : ℕ) (p : ℝ × ℝ × ℝ), (partialX^[k + 1] Λ) p = 0 := fun k ↦ by
      induction k with
      | zero => exact hx_all
      | succ k ih => intro p; rw [Function.iterate_succ_apply', funext ih]; simp
    have ht_all : ∀ p, partialT Λ p = 0 := fun p ↦ by
      have he := (hdet p).2.2; rw [hx_all p, hx_iter_all 2 p, hx_iter_all 4 p] at he; linarith
    have hu_all : ∀ p, partialU Λ p = partialU Λ (0, 0, 0) := by
      have ht_du : ∀ p, partialT (partialU Λ) p = 0 := fun p ↦ by
        have hdu_dt : partialU (partialT Λ) p = 0 := by
          rw [← (hasDerivAt_sliceU ((contDiff_partialT hΛ).differentiable (by simp) p)).deriv,
            show (fun w ↦ partialT Λ (p.1, p.2.1, w)) = fun _ ↦ 0 from funext fun w ↦ ht_all _]
          simp
        exact (partialT_partialU_eq (hΛ.contDiffAt.of_le le_top)).trans hdu_dt
      rcases eq_const_of_partial_eq_zero ((contDiff_partialU hΛ).differentiable (by simp))
        (fun p ↦ (partialX_partialU_eq (hΛ.contDiffAt.of_le le_top)).trans (hxu p)) ht_du huu with
        ⟨c₂, hc₂⟩
      intro p; rw [hc₂]
    refine ⟨Λ (0, 0, 0), partialU Λ (0, 0, 0), fun p ↦ ?_⟩
    have hdiff_diff :
        Differentiable ℝ (fun q : ℝ × ℝ × ℝ ↦ Λ q - partialU Λ (0, 0, 0) * q.2.2) :=
      (hΛ.differentiable (by simp)).sub (differentiable_snd.snd.const_mul _)
    have hx_d :
        ∀ q, partialX (fun r : ℝ × ℝ × ℝ ↦ Λ r - partialU Λ (0, 0, 0) * r.2.2) q = 0 :=
      fun q ↦ by
        rw [← (hasDerivAt_sliceX (hdiff_diff q)).deriv]; dsimp only
        rw [((hasDerivAt_sliceX (hΛ.differentiable (by simp) _)).sub_const _).deriv, hx_all]
    have ht_d :
        ∀ q, partialT (fun r : ℝ × ℝ × ℝ ↦ Λ r - partialU Λ (0, 0, 0) * r.2.2) q = 0 :=
      fun q ↦ by
        rw [← (hasDerivAt_sliceT (hdiff_diff q)).deriv]; dsimp only
        rw [((hasDerivAt_sliceT (hΛ.differentiable (by simp) _)).sub_const _).deriv, ht_all]
    have hu_d :
        ∀ q, partialU (fun r : ℝ × ℝ × ℝ ↦ Λ r - partialU Λ (0, 0, 0) * r.2.2) q = 0 :=
      fun q ↦ by
        rw [← (hasDerivAt_sliceU (hdiff_diff q)).deriv]; dsimp only
        have hs := (hasDerivAt_sliceU (hΛ.differentiable (by simp) q)).sub
          ((hasDerivAt_id q.2.2).const_mul (partialU Λ (0, 0, 0)))
        have hs' : HasDerivAt (fun w ↦ Λ (q.1, q.2.1, w) - partialU Λ (0, 0, 0) * w)
            (partialU Λ q - partialU Λ (0, 0, 0) * 1) q.2.2 := hs
        rw [hs'.deriv, hu_all q]; ring
    rcases eq_const_of_partial_eq_zero hdiff_diff hx_d ht_d hu_d with ⟨c₁, hc₁⟩
    have hp_val := congrFun hc₁ p; have h0_val := congrFun hc₁ (0, 0, 0)
    simp only [mul_zero, sub_zero] at h0_val
    simp only [nlgkMult1_apply, nlgkMult2_apply]; linarith
  · rintro ⟨c₁, c₂, hlin⟩
    have hΛ_eq : Λ = fun p ↦ c₁ * nlgkMult1 p + c₂ * nlgkMult2 p := funext hlin
    have hm1 : ContDiff ℝ ⊤ nlgkMult1 := contDiff_const
    have hm2 : ContDiff ℝ ⊤ nlgkMult2 := contDiff_snd.snd
    have hpartialX_iter : ∀ k : ℕ, partialX^[k] Λ =
        fun p ↦ c₁ * (partialX^[k] nlgkMult1) p + c₂ * (partialX^[k] nlgkMult2) p := fun k ↦ by
      induction k with
      | zero => exact hΛ_eq
      | succ k ih =>
        ext p
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ih,
          partialX_add (((contDiff_partialX_iterate k hm1).differentiable (by simp) p).const_mul c₁)
            (((contDiff_partialX_iterate k hm2).differentiable (by simp) p).const_mul c₂),
          partialX_smul, partialX_smul]
    intro p
    rcases isNlgkMultiplierDetSystem_nlgkMult1 a lam al mu be p with ⟨h1_uu, h1_ux, h1_eq⟩
    rcases isNlgkMultiplierDetSystem_nlgkMult2 a lam al mu be p with ⟨h2_uu, h2_ux, h2_eq⟩
    have hdu : partialU Λ = fun q ↦ c₁ * partialU nlgkMult1 q + c₂ * partialU nlgkMult2 q :=
      funext fun q ↦ by
        rw [hΛ_eq, partialU_add ((hm1.differentiable (by simp) q).const_mul c₁)
          ((hm2.differentiable (by simp) q).const_mul c₂), partialU_smul, partialU_smul]
    have hdx : partialX Λ = fun q ↦ c₁ * partialX nlgkMult1 q + c₂ * partialX nlgkMult2 q :=
      funext fun q ↦ by
        rw [hΛ_eq, partialX_add ((hm1.differentiable (by simp) q).const_mul c₁)
          ((hm2.differentiable (by simp) q).const_mul c₂), partialX_smul, partialX_smul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hdu, partialU_add (((contDiff_partialU hm1).differentiable (by simp) p).const_mul c₁)
        (((contDiff_partialU hm2).differentiable (by simp) p).const_mul c₂),
        partialU_smul, partialU_smul, h1_uu, h2_uu]; ring
    · rw [hdx, partialU_add (((contDiff_partialX hm1).differentiable (by simp) p).const_mul c₁)
        (((contDiff_partialX hm2).differentiable (by simp) p).const_mul c₂),
        partialU_smul, partialU_smul, h1_ux, h2_ux]; ring
    · rw [hΛ_eq, partialT_add ((hm1.differentiable (by simp) p).const_mul c₁)
        ((hm2.differentiable (by simp) p).const_mul c₂),
        partialT_smul, partialT_smul, ← hΛ_eq,
        hdx, congrFun (hpartialX_iter 3) p, congrFun (hpartialX_iter 5) p]
      dsimp only [Function.iterate_one] at h1_eq h2_eq ⊢
      have h1_c := congrArg (c₁ * ·) h1_eq
      have h2_c := congrArg (c₂ * ·) h2_eq
      linear_combination h1_c + h2_c

/-! ### Conserved currents, characteristic identities (`Eqs. (44)–(45)`), and non-triviality -/

/-- Local conservation law predicate $D_x \Psi_1(u) + D_t \Psi_2(u) = 0$ on classical solutions of
the NLGK equation (`Eq. (44)`). -/
def IsLocalConservationLaw (a lam al mu be : ℝ) (Ψ₁ Ψ₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) : Prop :=
  ∀ u : ℝ × ℝ → ℝ, IsNlgkSolution a lam al mu be u →
    ∀ p : ℝ × ℝ, totalDx (Ψ₁ u) p + totalDt (Ψ₂ u) p = 0
/-- Definitional formula for `Papers.arxiv_2104_01427.IsLocalConservationLaw`. -/
lemma isLocalConservationLaw_def (a lam al mu be : ℝ) (Ψ₁ Ψ₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ) :
    IsLocalConservationLaw a lam al mu be Ψ₁ Ψ₂ =
      (∀ u : ℝ × ℝ → ℝ, IsNlgkSolution a lam al mu be u →
        ∀ p : ℝ × ℝ, totalDx (Ψ₁ u) p + totalDt (Ψ₂ u) p = 0) := rfl
/-- Logical characterization of `Papers.arxiv_2104_01427.IsLocalConservationLaw`. -/
@[simp, grind =] lemma isLocalConservationLaw_iff {a lam al mu be : ℝ}
    {Ψ₁ Ψ₂ : (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ} :
    IsLocalConservationLaw a lam al mu be Ψ₁ Ψ₂ ↔
      ∀ u : ℝ × ℝ → ℝ, IsNlgkSolution a lam al mu be u →
        ∀ p : ℝ × ℝ, totalDx (Ψ₁ u) p + totalDt (Ψ₂ u) p = 0 := Iff.rfl

/-- First conserved spatial flux $\psi_1(x,t,u) = -\frac{1}{3}\alpha u^3 + \frac{1}{2}\lambda u^2 +
a u + \beta u_{xxxx} + \mu u_{xx}$ associated to $\Lambda_1 = 1$. -/
def nlgkFlux1 (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 3) * al * u p ^ 3 + (1 / 2) * lam * u p ^ 2 + a * u p +
    be * dxIter 4 u p + mu * dxIter 2 u p
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkFlux1`. -/
lemma nlgkFlux1_def (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    nlgkFlux1 a lam al mu be u = fun p ↦ -(1 / 3) * al * u p ^ 3 +
      (1 / 2) * lam * u p ^ 2 + a * u p + be * dxIter 4 u p + mu * dxIter 2 u p := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkFlux1`. -/
@[simp, grind =] lemma nlgkFlux1_apply (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkFlux1 a lam al mu be u p = -(1 / 3) * al * u p ^ 3 +
      (1 / 2) * lam * u p ^ 2 + a * u p + be * dxIter 4 u p + mu * dxIter 2 u p := rfl

/-- First conserved density $\psi_2(x,t,u) = u$ associated to $\Lambda_1 = 1$. -/
def nlgkDensity1 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := u p
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkDensity1`. -/
lemma nlgkDensity1_def (u : ℝ × ℝ → ℝ) : nlgkDensity1 u = fun p ↦ u p := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkDensity1`. -/
@[simp, grind =] lemma nlgkDensity1_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkDensity1 u p = u p := rfl

/-- Second conserved spatial flux $\psi_1(x,t,u) = -\frac{1}{4}\alpha u^4 + \frac{1}{3}\lambda u^3 +
\frac{1}{2}a u^2 + \beta u u_{xxxx} - \beta u_x u_{xxx} + \frac{1}{2}\beta u_{xx}^2 +
\mu u u_{xx} - \frac{1}{2}\mu u_x^2$ associated to $\Lambda_2 = u$ (with $+\mu u u_{xx}$). -/
def nlgkFlux2 (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 4) * al * u p ^ 4 + (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 +
    be * u p * dxIter 4 u p - be * dxIter 1 u p * dxIter 3 u p +
    (1 / 2) * be * dxIter 2 u p ^ 2 + mu * u p * dxIter 2 u p - (1 / 2) * mu * dxIter 1 u p ^ 2
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkFlux2`. -/
lemma nlgkFlux2_def (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    nlgkFlux2 a lam al mu be u = fun p ↦ -(1 / 4) * al * u p ^ 4 +
      (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 + be * u p * dxIter 4 u p -
      be * dxIter 1 u p * dxIter 3 u p + (1 / 2) * be * dxIter 2 u p ^ 2 +
      mu * u p * dxIter 2 u p - (1 / 2) * mu * dxIter 1 u p ^ 2 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkFlux2`. -/
@[simp, grind =] lemma nlgkFlux2_apply (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkFlux2 a lam al mu be u p = -(1 / 4) * al * u p ^ 4 +
      (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 + be * u p * dxIter 4 u p -
      be * dxIter 1 u p * dxIter 3 u p + (1 / 2) * be * dxIter 2 u p ^ 2 +
      mu * u p * dxIter 2 u p - (1 / 2) * mu * dxIter 1 u p ^ 2 := rfl

/-- Second conserved density $\psi_2(x,t,u) = \frac{1}{2} u^2$ associated to $\Lambda_2 = u$. -/
def nlgkDensity2 (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := u p ^ 2 / 2
/-- Definitional formula for `Papers.arxiv_2104_01427.nlgkDensity2`. -/
lemma nlgkDensity2_def (u : ℝ × ℝ → ℝ) : nlgkDensity2 u = fun p ↦ u p ^ 2 / 2 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.nlgkDensity2`. -/
@[simp, grind =] lemma nlgkDensity2_apply (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    nlgkDensity2 u p = u p ^ 2 / 2 := rfl

private lemma differentiableAt_dxIter_slice {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx5 : ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) {k : ℕ} (hk : k ≤ 4) :
    DifferentiableAt ℝ (fun y ↦ dxIter k u (y, p.2)) p.1 := by
  have hu : UniqueDiffOn ℝ (insert p.1 Set.univ) := by
    rw [Set.insert_eq_of_mem (Set.mem_univ p.1)]; exact uniqueDiffOn_univ
  simpa only [dxIter_apply, iteratedDerivWithin_univ, differentiableWithinAt_univ] using
    hx5.contDiffWithinAt.differentiableWithinAt_iteratedDerivWithin
      (by exact_mod_cast (by omega : k < 5) : (k : WithTop ℕ∞) < 5) hu

/-- **Off-shell characteristic divergence identity (`Eq. (45)`) for $\Lambda_1 = 1$**:
$D_x \Psi_1^{(1)}(u) + D_t \Psi_2^{(1)}(u) = \Lambda_1(x,t,u)\,\Delta_1(u)$ identically for any
spatially $C^5$ function `u`. -/
theorem nlgkFlux1_divergence_eq (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx5 : ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) :
    totalDx (nlgkFlux1 a lam al mu be u) p + totalDt (nlgkDensity1 u) p =
      nlgkMult1 (p.1, p.2, u p) * nlgkResidual a lam al mu be u p := by
  have hd0 := hx5.differentiableAt (by norm_num)
  have hd2 := differentiableAt_dxIter_slice hx5 (by norm_num : 2 ≤ 4)
  have hd4 := differentiableAt_dxIter_slice hx5 (by norm_num : 4 ≤ 4)
  have hdt1 : totalDt (nlgkDensity1 u) p = dt u p := by
    rw [totalDt_eq_dt, dt_apply, dt_apply]
    simp only [nlgkDensity1_apply]
  rw [nlgkFlux1_def, totalDx_add _ _, totalDx_add _ _, totalDx_add _ _, totalDx_add _ _,
    totalDx_const_mul_u_pow hd0 _ 3, totalDx_const_mul_u_pow hd0 _ 2,
    totalDx_const_mul, totalDx_const_mul, totalDx_const_mul,
    totalDx_eq_dxIter, totalDx_dxIter, totalDx_dxIter,
    hdt1, nlgkMult1_apply, nlgkResidual_apply]
  · norm_num; ring
  all_goals repeat first
    | apply DifferentiableAt.add | exact (hd0.pow _).const_mul _ | exact hd0.const_mul _
    | exact hd4.const_mul _ | exact hd2.const_mul _

/-- **First local conservation law (`Eq. (44)`)**: $(nlgkFlux1, nlgkDensity1)$ is a local
conservation law on every classical solution of the NLGK equation. -/
theorem isLocalConservationLaw_nlgk1 (a lam al mu be : ℝ) :
    IsLocalConservationLaw a lam al mu be (nlgkFlux1 a lam al mu be) nlgkDensity1 := by
  intro u hu p; rcases isNlgkSolution_iff.mp hu with ⟨_, hx5, hres⟩
  rw [nlgkFlux1_divergence_eq a lam al mu be (hx5 p), hres p, mul_zero]

/-- **Off-shell characteristic divergence identity (`Eq. (45)`) for $\Lambda_2 = u$**:
$D_x \Psi_1^{(2)}(u) + D_t \Psi_2^{(2)}(u) = \Lambda_2(x,t,u)\,\Delta_1(u)$ identically for any
temporally differentiable and spatially $C^5$ function `u`. -/
theorem nlgkFlux2_divergence_eq (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ht1 : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2)
    (hx5 : ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) :
    totalDx (nlgkFlux2 a lam al mu be u) p + totalDt (nlgkDensity2 u) p =
      nlgkMult2 (p.1, p.2, u p) * nlgkResidual a lam al mu be u p := by
  have hd0 := hx5.differentiableAt (by norm_num)
  have hd1 := differentiableAt_dxIter_slice hx5 (by norm_num : 1 ≤ 4)
  have hd2 := differentiableAt_dxIter_slice hx5 (by norm_num : 2 ≤ 4)
  have hd3 := differentiableAt_dxIter_slice hx5 (by norm_num : 3 ≤ 4)
  have hd4 := differentiableAt_dxIter_slice hx5 (by norm_num : 4 ≤ 4)
  have hb4 : DifferentiableAt ℝ (fun y ↦ be * u (y, p.2) * dxIter 4 u (y, p.2)) p.1 :=
    (hd0.const_mul be).mul hd4
  have hb13 : DifferentiableAt ℝ (fun y ↦ be * dxIter 1 u (y, p.2) * dxIter 3 u (y, p.2)) p.1 :=
    (hd1.const_mul be).mul hd3
  have hm2 : DifferentiableAt ℝ (fun y ↦ mu * u (y, p.2) * dxIter 2 u (y, p.2)) p.1 :=
    (hd0.const_mul mu).mul hd2
  have hdt : totalDt (nlgkDensity2 u) p = u p * dt u p := by
    simp only [totalDt_apply, dt_apply, nlgkDensity2_def]
    rw [deriv_div_const, deriv_fun_pow ht1 2]; norm_num; ring
  rw [nlgkFlux2_def, totalDx_sub _ _, totalDx_add _ _, totalDx_add _ _, totalDx_sub _ _,
    totalDx_add _ _, totalDx_add _ _, totalDx_add _ _,
    totalDx_const_mul_u_pow hd0 _ 4, totalDx_const_mul_u_pow hd0 _ 3,
    totalDx_const_mul_u_pow hd0 _ 2, totalDx_const_mul_u_mul_dxIter hd0 hd4 be,
    totalDx_const_mul_dxIter_mul hd1 hd3 be, totalDx_const_mul_dxIter_sq hd2 _,
    totalDx_const_mul_u_mul_dxIter hd0 hd2 mu, totalDx_const_mul_dxIter_sq hd1 _,
    hdt, nlgkMult2_apply, nlgkResidual_apply]
  · norm_num; ring
  all_goals repeat first
    | apply DifferentiableAt.add
    | exact (hd0.pow _).const_mul _ | exact (hd1.pow _).const_mul _
    | exact (hd2.pow _).const_mul _ | exact hb4 | exact hb13 | exact hb13.neg | exact hm2

/-- **Second local conservation law (`Eq. (44)`)**: $(nlgkFlux2, nlgkDensity2)$ is a local
conservation law on every classical solution of the NLGK equation. -/
theorem isLocalConservationLaw_nlgk2 (a lam al mu be : ℝ) :
    IsLocalConservationLaw a lam al mu be (nlgkFlux2 a lam al mu be) nlgkDensity2 := by
  intro u hu p; rcases isNlgkSolution_iff.mp hu with ⟨ht1, hx5, hres⟩
  rw [nlgkFlux2_divergence_eq a lam al mu be (ht1 p) (hx5 p), hres p, mul_zero]

/-- **Non-triviality witness on the Figure 1 solitary wave**: on `fig1Wave` ($a = 1,
\lambda = 32/15, \alpha = 2, \mu = 2/45, \beta = 1/180$), both conserved densities
`nlgkDensity1` and `nlgkDensity2` are non-vanishing at $(x, t) = (\mathrm{artanh}(1/2), 0)$
($1/4 \neq 0$ and $1/32 \neq 0$). -/
theorem fig1Wave_nontrivial_conservation_laws :
    nlgkDensity1 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) = 1 / 4 ∧
      nlgkDensity1 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) ≠ 0 ∧
      nlgkDensity2 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) = 1 / 32 ∧
      nlgkDensity2 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) ≠ 0 := by
  have htanh : Real.tanh (Real.artanh (1 / 2)) = 1 / 2 :=
    Real.tanh_artanh ⟨by norm_num, by norm_num⟩
  have hu : fig1Wave (Real.artanh (1 / 2)) 0 = 1 / 4 := by
    simp only [fig1Wave_def, tanhSet1Wave_apply, mul_zero, sub_zero, htanh]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [nlgkDensity1_apply, hu]
  · rw [nlgkDensity1_apply, hu]; norm_num
  · simp only [nlgkDensity2_apply, hu]; norm_num
  · simp only [nlgkDensity2_apply, hu]; norm_num

/-- **Linear independence of the conserved densities on the NLGK solution space** (line 381 of
`mat-template.tex`): no nontrivial linear combination $c_1 \Psi_2^{(1)}(u) + c_2 \Psi_2^{(2)}(u)$
vanishes identically on all classical solutions $u$ of the NLGK equation. -/
theorem nlgkConservedDensities_linearIndependent (a lam al mu be c₁ c₂ : ℝ)
    (hvan : ∀ u : ℝ × ℝ → ℝ, IsNlgkSolution a lam al mu be u →
      ∀ p : ℝ × ℝ, c₁ * nlgkDensity1 u p + c₂ * nlgkDensity2 u p = 0) :
    c₁ = 0 ∧ c₂ = 0 := by
  have h1 := hvan (fun _ ↦ 1) (isNlgkSolution_const a lam al mu be 1) (0, 0)
  have h2 := hvan (fun _ ↦ 2) (isNlgkSolution_const a lam al mu be 2) (0, 0)
  simp only [nlgkDensity1_apply, nlgkDensity2_apply] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### Source discrepancy witness for literal Eq. `(46)` (`mat-template.tex` lines 376–379) -/

/-- Literal printed second conserved flux in Eq. `(46)` (`mat-template.tex` lines 376–379),
which prints $+\mu u u_x$ in place of $+\mu u u_{xx}$. -/
def paperLiteralEq46Flux2 (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 4) * al * u p ^ 4 + (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 +
    be * u p * dxIter 4 u p - be * dxIter 1 u p * dxIter 3 u p +
    (1 / 2) * be * dxIter 2 u p ^ 2 + mu * u p * dxIter 1 u p - (1 / 2) * mu * dxIter 1 u p ^ 2
/-- Definitional formula for `Papers.arxiv_2104_01427.paperLiteralEq46Flux2`. -/
lemma paperLiteralEq46Flux2_def (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ) :
    paperLiteralEq46Flux2 a lam al mu be u = fun p ↦ -(1 / 4) * al * u p ^ 4 +
      (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 + be * u p * dxIter 4 u p -
      be * dxIter 1 u p * dxIter 3 u p + (1 / 2) * be * dxIter 2 u p ^ 2 +
      mu * u p * dxIter 1 u p - (1 / 2) * mu * dxIter 1 u p ^ 2 := rfl
/-- Pointwise evaluation of `Papers.arxiv_2104_01427.paperLiteralEq46Flux2`. -/
@[simp, grind =] lemma paperLiteralEq46Flux2_apply (a lam al mu be : ℝ) (u : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) :
    paperLiteralEq46Flux2 a lam al mu be u p = -(1 / 4) * al * u p ^ 4 +
      (1 / 3) * lam * u p ^ 3 + (1 / 2) * a * u p ^ 2 + be * u p * dxIter 4 u p -
      be * dxIter 1 u p * dxIter 3 u p + (1 / 2) * be * dxIter 2 u p ^ 2 +
      mu * u p * dxIter 1 u p - (1 / 2) * mu * dxIter 1 u p ^ 2 := rfl

private lemma differentiableAt_nlgkFlux2_slice (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx5 : ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) :
    DifferentiableAt ℝ (fun y ↦ nlgkFlux2 a lam al mu be u (y, p.2)) p.1 := by
  have hd0 := hx5.differentiableAt (by norm_num)
  have hd1 := differentiableAt_dxIter_slice hx5 (by norm_num : 1 ≤ 4)
  have hd2 := differentiableAt_dxIter_slice hx5 (by norm_num : 2 ≤ 4)
  have hd3 := differentiableAt_dxIter_slice hx5 (by norm_num : 3 ≤ 4)
  have hd4 := differentiableAt_dxIter_slice hx5 (by norm_num : 4 ≤ 4)
  rw [nlgkFlux2_def]
  exact (((((((hd0.pow 4).const_mul _).add ((hd0.pow 3).const_mul _)).add
    ((hd0.pow 2).const_mul _)).add ((hd0.const_mul be).mul hd4)).sub
    ((hd1.const_mul be).mul hd3)).add ((hd2.pow 2).const_mul _)).add
    ((hd0.const_mul mu).mul hd2) |>.sub ((hd1.pow 2).const_mul _)

/-- Exact off-shell divergence discrepancy of literal Eq. `(46)`: replacing $+\mu u u_{xx}$ by
$+\mu u u_x$ introduces $\mu (u_x^2 + u u_{xx} - u_x u_{xx} - u u_{xxx})$. -/
theorem paperLiteralEq46_divergence_eq (a lam al mu be : ℝ) {u : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (ht1 : DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2)
    (hx5 : ContDiffAt ℝ 5 (fun y ↦ u (y, p.2)) p.1) :
    totalDx (paperLiteralEq46Flux2 a lam al mu be u) p + totalDt (nlgkDensity2 u) p =
      u p * nlgkResidual a lam al mu be u p +
        mu * (dxIter 1 u p ^ 2 + u p * dxIter 2 u p -
          dxIter 1 u p * dxIter 2 u p - u p * dxIter 3 u p) := by
  have hd0 := hx5.differentiableAt (by norm_num)
  have hd1 := differentiableAt_dxIter_slice hx5 (by norm_num : 1 ≤ 4)
  have hd2 := differentiableAt_dxIter_slice hx5 (by norm_num : 2 ≤ 4)
  rw [show paperLiteralEq46Flux2 a lam al mu be u = fun q ↦ nlgkFlux2 a lam al mu be u q +
        (mu * u q * dxIter 1 u q - mu * u q * dxIter 2 u q) by
      ext q; simp only [paperLiteralEq46Flux2_apply, nlgkFlux2_apply]; ring,
    totalDx_add (differentiableAt_nlgkFlux2_slice a lam al mu be hx5)
      (((hd0.const_mul mu).mul hd1).sub ((hd0.const_mul mu).mul hd2)),
    totalDx_sub ((hd0.const_mul mu).mul hd1) ((hd0.const_mul mu).mul hd2),
    totalDx_const_mul_u_mul_dxIter hd0 hd1 mu, totalDx_const_mul_u_mul_dxIter hd0 hd2 mu]
  have hdiv2 := nlgkFlux2_divergence_eq a lam al mu be ht1 hx5
  rw [nlgkMult2_apply] at hdiv2; linarith

/-- **Counterexample refuting literal Eq. `(46)`**: on the Figure 1 solitary wave `fig1Wave`
($a = 1, \lambda = 32/15, \alpha = 2, \mu = 2/45, \beta = 1/180$), the literal printed flux
`paperLiteralEq46Flux2` violates the conservation law $D_x \psi_1 + D_t \psi_2 = 0$, evaluating to
$7/120 \neq 0$ at $(x, t) = (\mathrm{artanh}(1/2), 0)$. -/
theorem paperLiteralEq46_fig1_ne_zero :
    totalDx (paperLiteralEq46Flux2 1 (32 / 15) 2 (2 / 45) (1 / 180)
        (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) +
      totalDt (nlgkDensity2 (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) = 7 / 120 ∧
    totalDx (paperLiteralEq46Flux2 1 (32 / 15) 2 (2 / 45) (1 / 180)
        (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) +
      totalDt (nlgkDensity2 (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) ≠ 0 := by
  rcases isNlgkSolution_iff.mp isNlgkSolution_fig1 with ⟨ht1, hx5, hres⟩
  have htanh : Real.tanh (Real.artanh (1 / 2)) = 1 / 2 :=
    Real.tanh_artanh ⟨by norm_num, by norm_num⟩
  have hslice : (fun y : ℝ ↦ fig1Wave y 0) = tanhPolyFun (Polynomial.X ^ 2) := by
    ext y; simp [fig1Wave_def, tanhSet1Wave_apply]
  have htd1 : tanhDeriv (1 : Polynomial ℝ) = 0 := by simp [tanhDeriv_def]
  have htd_sub : ∀ P Q : Polynomial ℝ, tanhDeriv (P - Q) = tanhDeriv P - tanhDeriv Q :=
    fun P Q ↦ by simp [tanhDeriv_def, mul_sub]
  have hu0 : fig1Wave (Real.artanh (1 / 2)) 0 = 1 / 4 := by
    simp only [fig1Wave_def, tanhSet1Wave_apply, mul_zero, sub_zero, htanh]; norm_num
  have hu1 : dxIter 1 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) = 3 / 4 := by
    rw [dxIter_apply, hslice, iteratedDeriv_tanhPolyFun]
    simp only [Function.iterate_one, sq, tanhDeriv_mul, tanhDeriv_X, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, htanh]
    norm_num
  have hu23 : dxIter 2 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) = 3 / 8 ∧
      dxIter 3 (fun p ↦ fig1Wave p.1 p.2) (Real.artanh (1 / 2), 0) = -15 / 4 := by
    refine ⟨?_, ?_⟩ <;>
    · rw [dxIter_apply, hslice, iteratedDeriv_tanhPolyFun]
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, sq, tanhDeriv_mul,
        tanhDeriv_X, tanhDeriv_add, htd_sub, htd1, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_X, htanh]
      norm_num
  have hval : totalDx (paperLiteralEq46Flux2 1 (32 / 15) 2 (2 / 45) (1 / 180)
      (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) +
    totalDt (nlgkDensity2 (fun p ↦ fig1Wave p.1 p.2)) (Real.artanh (1 / 2), 0) = 7 / 120 := by
    rw [paperLiteralEq46_divergence_eq 1 (32 / 15) 2 (2 / 45) (1 / 180)
      (ht1 (Real.artanh (1 / 2), 0)) (hx5 (Real.artanh (1 / 2), 0)),
      hres (Real.artanh (1 / 2), 0), hu0, hu1, hu23.1, hu23.2]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Papers.arxiv_2104_01427

end
