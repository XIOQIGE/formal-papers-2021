module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Eilertsen, Marc R. Roussel, Santiago
   Schnell, Sebastian Walcher, "On the quasi-steady-state approximation in an open
   Michaelis--Menten reaction mechanism", arXiv:2101.05532, https://arxiv.org/abs/2101.05532,
   DOI: https://doi.org/10.3934/math.2021398. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2101_05532.PoincareCharts
public import Papers.arxiv_2101_05532.Qualitative

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2101_05532.ChartInstability
import Papers.arxiv_2101_05532.ChartStability
import Papers.arxiv_2101_05532.ChartU1Equilibria
import Papers.arxiv_2101_05532.ChartU1NormalForm

/-!
# Chart $U_2$ Equilibrium $P_2$, Summary on `poincareSphere`, and Critical Boundary $k_2 e_T = k_0$

Stability, center-manifold, and tangency classification of $P_2$ in chart $U_2$
(``), complete summary classification `ptlem0_poincareSphere` (``),
and quartic normal-form / saddle-node analysis of $P_1$ at the critical boundary $k_2 e_T = k_0$
(`arXiv:2101.05532v1`, §6 and Appendix B Remark, lines 1032--1039).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.poincareU2Field_equator_eq_zero_iff`,
  `hasFDerivAt_poincareU2Field_zero`, `poincareU2Field_diag_coords`,
  `isSphereAsymptoticallyStableOn_neg_upper_equatorP2`, `not_isSphereStableOn_upper_equatorP2`,
  `tendsto_poincareU2_tangent_atBot`, `not_isSphereStableOn_neg_equatorP2`.
* `Papers.arxiv_2101_05532.ReactionRates.ptlem0_poincareSphere`.
* `Papers.arxiv_2101_05532.ReactionRates.stationarySet_eq_empty_of_critical`,
  `poincareU1_critical_nfim_quartic`, `isSphereAsymptoticallyStableOn_upper_equatorP1_of_critical`,
  `not_isLyapunovStable_poincareU1Field_zero_of_critical`,
  `not_isSphereStableOn_equatorP1_of_critical`, `Papers.arxiv_2101_05532.exCritical`,
  `Papers.arxiv_2101_05532.exCritical_saddleNode_witness`.

## Source correspondence

* `openMM1.tex` Appendix B, Lemma `` (lines 1009--1020).
* `openMM1.tex` §6, Lemma `` (lines 710--716): `ptlem0_poincareSphere`.
* `openMM1.tex` Appendix B, Remark (lines 1032--1039): quartic normal form and saddle-node
  witness at $k_2 e_T = k_0$.

## Formalization Notes

* `openMM1.tex` (`arXiv:2101.05532v1`), Appendix B, Remark (lines 1036--1038): from the even-order
  normal form $\dot{y}_3 = -\frac{(k_{-1} + k_2) k_2 e_T}{k_1} y_3^4 + \cdots$ at $k_2 e_T = k_0$,
  the text calls $P_1$ a degenerate attracting node. Because $y_3^4 \ge 0$ is even, $P_1$ is
  asymptotically stable on $\{X_3 \ge 0\}$
  (`isSphereAsymptoticallyStableOn_upper_equatorP1_of_critical`) but repelling on $\{X_3 < 0\}$,
  hence a saddle-node rather than an attracting node on `poincareSphere`
  (`not_isSphereStableOn_equatorP1_of_critical`, `exCritical_saddleNode_witness`).
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

namespace ReactionRates

/-! ### 3. Chart $U_2$ Equilibrium $P_2$, Normal Form, and Saddle-Node Analysis -/

/-- For $k_1 \neq 0$, the stationary points of `poincareU2Field` on the equator line $x_3 = 0$
are $(0, 0)$ and $(-1, 0)$, lifting to `equatorP2` and `-equatorP3` on `poincareSphere`. -/
theorem poincareU2Field_equator_eq_zero_iff (r : ReactionRates) (hk1 : r.k1 ≠ 0) (x₁ : ℝ) :
    (r.poincareU2Field (x₁, 0) = 0 ↔ x₁ = 0 ∨ x₁ = -1) ∧
      liftChartU2 (0, 0) = equatorP2 ∧ liftChartU2 (-1, 0) = -equatorP3 := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, liftChartU2_zero_eq_equatorP2, liftChartU2_neg_one_eq_neg_equatorP3⟩
  · have h1 := congrArg Prod.fst h
    simp only [poincareU2Field_fst, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      Prod.fst_zero] at h1
    rcases mul_eq_zero.mp (by linear_combination h1 : (r.k1 * x₁) * (1 + x₁) = 0) with hx | hx
    · exact Or.inl ((mul_eq_zero.mp hx).resolve_left hk1)
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ext <;> simp

/-- The Fréchet derivative of `poincareU2Field` at $(0, 0)$ has matrix
$\begin{bmatrix} k_1 & k_{-1} \\ 0 & 0 \end{bmatrix}$. -/
theorem hasFDerivAt_poincareU2Field_zero (r : ReactionRates) :
    HasFDerivAt r.poincareU2Field
      (ODE.prodMatrixCLM (Matrix.of ![![r.k1, r.km1], ![0, 0]])) (0, 0) := by
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := (0, 0))
  have hd1 := ((((hf1.fun_add (hf1.pow 2)).const_mul r.k1).fun_add
    (hf2.const_mul r.km1)).fun_add
    ((hf1.fun_mul hf2).const_mul (r.km1 + r.k2 - r.k1 * r.eT))).fun_add
    ((hf2.pow 2).const_mul r.k0) |>.fun_sub (((hf1.pow 2).fun_mul hf2).const_mul (r.k1 * r.eT))
  have hd2 := (hf2.neg).fun_mul (((((hf1.fun_mul hf2).const_mul (r.k1 * r.eT)).fun_sub
    (hf1.const_mul r.k1))).fun_sub (hf2.const_mul (r.km1 + r.k2)))
  refine ((hd1.prodMk hd2).congr_of_eventuallyEq (.of_forall fun y ↦ Prod.ext
    (by simp only [poincareU2Field_fst, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']; ring)
    (by simp only [poincareU2Field_snd, Pi.neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']; ring))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simp only [ODE.prodMatrixCLM_apply, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        mul_zero, zero_mul, add_zero, sub_zero, zero_sub, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]; ring)
      (by simp only [ODE.prodMatrixCLM_apply, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
        smul_apply, neg_apply, Pi.neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, zero_mul, add_zero, sub_zero,
        zero_sub, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Fin.isValue]; ring))

/-- In diagonalized coordinates $y_1 = x_1 + (k_{-1}/k_1) x_3$, $y_3 = x_3$
(`x₁ = y₁ - (k_{-1}/k_1) y₃`), `poincareU2Field` transforms to diagonalized linear part
$\mathrm{diag}(k_1, 0)$ and quadratic center-manifold reduction $k_2 y_3^2 + O(y_3^3)$ when
$k_1 \neq 0$. -/
theorem poincareU2Field_diag_coords (r : ReactionRates) (hk1 : r.k1 ≠ 0) :
    (∀ y₁ y₃ : ℝ,
      let u := r.poincareU2Field (y₁ - (r.km1 / r.k1) * y₃, y₃)
      u.1 + (r.km1 / r.k1) * u.2 =
        r.k1 * y₁ + (r.km1 * r.eT + r.k0) * y₃ ^ 2 +
          y₁ * (r.k1 * y₁ + (r.k2 - r.k1 * r.eT) * y₃ - r.k1 * r.eT * y₁ * y₃ +
            r.km1 * r.eT * y₃ ^ 2) ∧
      u.2 = r.k2 * y₃ ^ 2 + r.k1 * y₁ * y₃ - y₃ ^ 2 * (r.k1 * r.eT * y₁ - r.km1 * r.eT * y₃)) ∧
    (fun y₃ : ℝ ↦
      (r.poincareU2Field (-((r.km1 / r.k1) * y₃ +
        ((r.km1 * r.eT + r.k0) / r.k1) * y₃ ^ 2), y₃)).2 - r.k2 * y₃ ^ 2)
      =O[𝓝 (0 : ℝ)] (fun y₃ ↦ y₃ ^ 3) := by
  refine ⟨fun y₁ y₃ ↦
    ⟨by simp only [poincareU2Field_fst, poincareU2Field_snd]; field_simp [hk1]; ring,
      by simp only [poincareU2Field_snd]; field_simp [hk1]; ring⟩, ?_⟩
  have h : (fun y₃ : ℝ ↦
      (r.poincareU2Field (-((r.km1 / r.k1) * y₃ +
        ((r.km1 * r.eT + r.k0) / r.k1) * y₃ ^ 2), y₃)).2 - r.k2 * y₃ ^ 2) =
      fun y₃ ↦ (-r.k0 + r.eT * (r.km1 * r.eT + r.k0) * y₃) * y₃ ^ 3 := by
    funext y₃; simp only [poincareU2Field_snd]; field_simp [hk1]; ring
  rw [h]; exact isBigO_mul_pow_nhds_zero (by fun_prop) 3

private noncomputable def u2C2 (r : ReactionRates) : ℝ := (r.km1 * r.eT + r.k0) / r.k1
private noncomputable def u2W1 (r : ReactionRates) (u : ℝ × ℝ) : ℝ :=
  u.1 + (r.km1 / r.k1) * u.2 + r.u2C2 * u.2 ^ 2
private noncomputable def u2W1FDeriv (r : ReactionRates) (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + (r.km1 / r.k1 + 2 * r.u2C2 * u.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma continuous_u2W1 (r : ReactionRates) : Continuous r.u2W1 := by unfold u2W1; fun_prop

private lemma hasFDerivAt_u2W1 (r : ReactionRates) (u : ℝ × ℝ) :
    HasFDerivAt r.u2W1 (r.u2W1FDeriv u) u := by
  unfold u2W1 u2W1FDeriv
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  exact ((hf1.fun_add (hf2.const_mul (r.km1 / r.k1))).fun_add
    ((hf2.pow 2).const_mul r.u2C2)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring)

private lemma hasFDerivAt_u2Lyap (r : ReactionRates) (a b : ℝ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v ↦ a * r.u2W1 v ^ 2 + b * v.2)
      ((2 * a * r.u2W1 u) • r.u2W1FDeriv u + b • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  exact ((((r.hasFDerivAt_u2W1 u).pow 2).const_mul a).fun_add (hf2.const_mul b)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring)

private lemma u2W1_zero_and_snd_zero_iff (r : ReactionRates) {u : ℝ × ℝ} :
    r.u2W1 u = 0 ∧ u.2 = 0 ↔ u = 0 := by
  refine ⟨fun ⟨hw, hz⟩ ↦ Prod.ext ?_ hz, fun h ↦ by subst h; simp [u2W1]⟩
  unfold u2W1 at hw; rw [hz] at hw; ring_nf at hw; exact hw

private lemma abs_u2W1_le (r : ReactionRates) {u : ℝ × ℝ} (hu : ‖u‖ ≤ 1) :
    |r.u2W1 u| ≤ (1 + |r.km1 / r.k1| + |r.u2C2|) * ‖u‖ := by
  have hu1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hu2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have h2 := pow_le_of_nonneg_le_one (abs_nonneg u.2) hu2 hu 2 (by omega)
  unfold u2W1
  have htri : |u.1 + (r.km1 / r.k1) * u.2 + r.u2C2 * u.2 ^ 2| ≤
      |u.1| + |r.km1 / r.k1| * |u.2| + |r.u2C2| * |u.2| ^ 2 := by
    calc _ ≤ |u.1 + (r.km1 / r.k1) * u.2| + |r.u2C2 * u.2 ^ 2| := abs_add_le _ _
      _ ≤ |u.1| + |(r.km1 / r.k1) * u.2| + |r.u2C2 * u.2 ^ 2| := by
          linarith [abs_add_le u.1 ((r.km1 / r.k1) * u.2)]
      _ = _ := by simp [abs_mul, abs_pow]
  nlinarith [abs_nonneg (r.km1 / r.k1), abs_nonneg r.u2C2]

private noncomputable def u2R1 (r : ReactionRates) (z : ℝ) : ℝ := r.eT * r.k1 * z - r.k1
private noncomputable def u2R2 (r : ReactionRates) (z : ℝ) : ℝ :=
  r.eT * r.k1 - r.eT * r.km1 * z - r.k2
private noncomputable def u2R3 (r : ReactionRates) (z : ℝ) : ℝ :=
  -r.eT ^ 3 * r.km1 ^ 2 * z ^ 2 / r.k1 - 2 * r.eT ^ 2 * r.k0 * r.km1 * z ^ 2 / r.k1 -
    r.eT ^ 2 * r.km1 - r.eT * r.k0 ^ 2 * z ^ 2 / r.k1 - r.eT * r.k0 +
    r.eT * r.k0 * r.km1 * z / r.k1 - r.eT * r.k2 * r.km1 / r.k1 +
    r.k0 ^ 2 * z / r.k1 - r.k0 * r.k2 / r.k1

private lemma u2_normal_identities (r : ReactionRates) (hk1 : r.k1 ≠ 0) (u : ℝ × ℝ) :
    (-r.poincareU2Field u).2 =
      -r.k2 * u.2 ^ 2 + (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * u.2) * u.2 ^ 3 +
        (r.eT * r.k1 * u.2 - r.k1) * (r.u2W1 u * u.2) ∧
    r.u2W1FDeriv u (-r.poincareU2Field u) =
      -r.k1 * r.u2W1 u + r.u2W1 u ^ 2 * r.u2R1 u.2 + r.u2W1 u * u.2 * r.u2R2 u.2 +
        u.2 ^ 3 * r.u2R3 u.2 := by
  unfold u2W1FDeriv u2W1 u2R1 u2R2 u2R3 u2C2
  constructor
  · simp only [Prod.snd_neg, poincareU2Field_snd]; field_simp [hk1]; ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Prod.fst_neg, Prod.snd_neg, poincareU2Field_fst, poincareU2Field_snd]
    field_simp [hk1]; ring

private lemma u2_lyap_quad_bound (r : ReactionRates) (hk1 : 0 < r.k1) (hk2 : 0 < r.k2) :
    ∃ (κ r₀ : ℝ), 0 < κ ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ u : ℝ × ℝ, ‖u‖ ≤ r₀ →
      |r.u2W1 u * (r.u2W1FDeriv u (-r.poincareU2Field u)) + κ * (-r.poincareU2Field u).2 +
          (r.k1 * r.u2W1 u ^ 2 + κ * r.k2 * u.2 ^ 2)| ≤
        (3 * r.k1 / 4) * r.u2W1 u ^ 2 + (κ * r.k2 / 2) * u.2 ^ 2 := by
  obtain ⟨M, hM1, hM⟩ := exists_abs_le_on_unit (P := fun z ↦
    |r.u2R1 z| + |r.u2R2 z| + |r.u2R3 z| + |r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * z| +
      |r.eT * r.k1 * z - r.k1|) (by unfold u2R1 u2R2 u2R3; fun_prop)
  have hMb : ∀ z, |z| ≤ 1 → |r.u2R1 z| ≤ M ∧ |r.u2R2 z| ≤ M ∧ |r.u2R3 z| ≤ M ∧
      |r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * z| ≤ M ∧ |r.eT * r.k1 * z - r.k1| ≤ M :=
    fun z hz ↦ by
    have ht := (le_abs_self _).trans (hM z hz)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (r.u2R1 z), abs_nonneg (r.u2R2 z),
      abs_nonneg (r.u2R3 z), abs_nonneg (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * z),
      abs_nonneg (r.eT * r.k1 * z - r.k1)]
  simpa using normalForm_lyap_bound (m := 0) hk1 hk2 (w := r.u2W1)
    (dw := fun u ↦ r.u2W1FDeriv u (-r.poincareU2Field u))
    (f2 := fun u ↦ (-r.poincareU2Field u).2) (Cw := 1 + |r.km1 / r.k1| + |r.u2C2|)
    (M := M) (L := M) (by positivity) hM1 (by positivity) (fun _ ↦ r.abs_u2W1_le)
    (fun u hz1 ↦ by
      obtain ⟨hR1, hR2, hR3, _⟩ := hMb u.2 hz1
      rw [(r.u2_normal_identities hk1.ne' u).2]
      have heq : -r.k1 * r.u2W1 u + r.u2W1 u ^ 2 * r.u2R1 u.2 + r.u2W1 u * u.2 * r.u2R2 u.2 +
          u.2 ^ 3 * r.u2R3 u.2 + r.k1 * r.u2W1 u =
          r.u2R1 u.2 * r.u2W1 u ^ 2 + r.u2R2 u.2 * (r.u2W1 u * u.2) + r.u2R3 u.2 * u.2 ^ 3 := by
        ring
      rw [heq, zero_add]
      have h32 : |u.2| ^ 3 ≤ |u.2| ^ 2 := pow_le_pow_of_le_one (abs_nonneg _) hz1 (by omega)
      have htri := abs_triple_le hR1 hR2 hR3
        (x := r.u2W1 u ^ 2) (y := r.u2W1 u * u.2) (z := u.2 ^ 3)
      simp only [abs_mul, abs_pow, sq_abs] at htri
      nlinarith [sq_abs (r.u2W1 u),
        mul_le_mul_of_nonneg_left h32 ((abs_nonneg (r.u2R3 u.2)).trans hR3)])
    (fun u hz1 ↦ by
      obtain ⟨_, _, _, hS3, hLin⟩ := hMb u.2 hz1
      rw [(r.u2_normal_identities hk1.ne' u).1]
      have heq : -r.k2 * u.2 ^ 2 + (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * u.2) * u.2 ^ 3 +
          (r.eT * r.k1 * u.2 - r.k1) * (r.u2W1 u * u.2) + r.k2 * u.2 ^ 2 =
          (r.eT * r.k1 * u.2 - r.k1) * (r.u2W1 u * u.2) +
            (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * u.2) * u.2 ^ 3 := by ring
      rw [heq]
      have htri := abs_pair_le hLin hS3 (x := r.u2W1 u * u.2) (y := u.2 ^ 3)
      simp only [abs_mul, abs_pow] at htri
      exact htri.trans_eq (by ring))

/-- Under nonnegative generic rates, `equatorP2` is locally asymptotically stable on the closed
upper hemisphere $S^2 \cap \{X_3 \ge 0\}$ for $-$ `sphereField` (repelling node part on the upper
hemisphere for `sphereField`). -/
theorem isSphereAsymptoticallyStableOn_neg_upper_equatorP2 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X)
      (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP2 := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  have hk2 := k2_pos_of_nonneg_generic hr hgen
  obtain ⟨κ, r₀, hκ, hr₀, _, hb⟩ := r.u2_lyap_quad_bound hk1 hk2
  have hFP2 : -r.sphereField equatorP2 = 0 := neg_eq_zero.mpr <|
    (r.sphereField_equator_equilibria_iff (isGeneric_iff.mp hgen).1 equatorP2_mem_poincareSphere
      equatorP2_two).mpr (Or.inr (Or.inr (Or.inl rfl)))
  refine isSphereAsymptoticallyStableOn_of_chart_lyapunov (proj := projChartU2)
    (lift := liftChartU2) (coord := 1) (u₀ := (0 : ℝ × ℝ)) (S := {u | 0 ≤ u.2})
    (f := fun u ↦ -r.poincareU2Field u)
    ⟨equatorP2_mem_poincareSphere, by simp⟩ hFP2 liftChartU2_zero_eq_equatorP2 (by simp)
    contDiff_liftChartU2.continuous (fun _ ↦ continuousAt_projChartU2) (by ext <;> simp)
    (fun _ ↦ liftChartU2_projChartU2) (isClosed_le continuous_const continuous_snd)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_neg_deriv r hγ hγ0.1 t)
    (fun γ hγ hγ0 t _ hpos1 ↦ by
      let δ : ℝ → EuclideanSpace ℝ (Fin 3) := fun τ ↦ γ (-τ)
      have hδ : ∀ τ ∈ (univ : Set ℝ), HasDerivWithinAt δ (r.sphereField (δ τ)) univ τ :=
        fun τ _ ↦
          (((hγ (-τ)).scomp τ (hasDerivAt_neg τ)).congr_deriv (by simp [δ])).hasDerivWithinAt
      have hc := r.sphereField_sol_equator_sign convex_univ.ordConnected hδ
        (mem_univ 0) (mem_univ (-t))
      have hsign : 0 ≤ γ t 2 := by
        rcases lt_or_eq_of_le (show 0 ≤ γ 0 2 from hγ0.2) with hpos | heq
        · simpa [δ] using (hc.2.1 (by simpa [δ] using hpos)).le
        · simpa [δ] using (hc.1 (by simpa [δ] using heq.symm)).ge
      simpa [projChartU2_snd] using div_nonneg hsign hpos1.le)
    (fun hS hpos hγ t ht ↦
      ((hasDerivWithinAt_projChartU2_of_neg_sphereField r hS hpos hγ ht).sub_const
        (0, 0)).congr_deriv (by rw [sub_zero]))
    (V := fun u ↦ (1 / 2) * r.u2W1 u ^ 2 + κ * u.2)
    (D := fun u ↦ (r.k1 / 4) * r.u2W1 u ^ 2 + (κ * r.k2 / 2) * u.2 ^ 2)
    (by simp [u2W1]) (by have := r.continuous_u2W1; fun_prop)
    (r.hasFDerivAt_u2Lyap (1 / 2) κ) (by have := r.continuous_u2W1; fun_prop)
    (fun _ ↦ by positivity) hr₀
    (fun u huS hu _ ↦ by
      by_cases hz : u.2 = 0
      · have hw : r.u2W1 u ≠ 0 := fun hw ↦ hu (r.u2W1_zero_and_snd_zero_iff.mp ⟨hw, hz⟩)
        exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero hw))
          (by simp [hz])
      · exact add_pos_of_nonneg_of_pos (by positivity)
          (mul_pos hκ (lt_of_le_of_ne huS (Ne.symm hz))))
    (fun u _ hu _ ↦ by
      by_cases hz : u.2 = 0
      · have hw : r.u2W1 u ≠ 0 := fun hw ↦ hu (r.u2W1_zero_and_snd_zero_iff.mp ⟨hw, hz⟩)
        exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero hw))
          (by simp [hz])
      · exact add_pos_of_nonneg_of_pos (by positivity)
          (mul_pos (by positivity) (sq_pos_of_ne_zero hz)))
    (fun u _ hu ↦ by
      have hbu := (abs_le.mp (hb u hu)).2
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at hbu ⊢
      linarith)

/-- Under nonnegative generic rates, `equatorP2` is not stable on the closed upper hemisphere
$S^2 \cap \{X_3 \ge 0\}$ for `sphereField`. -/
theorem not_isSphereStableOn_upper_equatorP2 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ¬ IsSphereStableOn r.sphereField (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP2 := by
  refine not_isSphereStableOn_of_neg_asymptoticallyStableOn r
    (isSphereAsymptoticallyStableOn_neg_upper_equatorP2 hr hgen)
    (fun γ hγ hγ0 t ↦ ⟨sphere_mem_of_deriv r hγ hγ0.1 t, by
      have hc := r.sphereField_sol_equator_sign convex_univ.ordConnected
        (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
      rcases lt_or_eq_of_le (show 0 ≤ γ 0 2 from hγ0.2) with hpos | heq
      · exact (hc.2.1 hpos).le
      · exact (hc.1 heq.symm).ge⟩)
    (fun δ hδ ↦ ?_)
  obtain ⟨η, hη, hl⟩ := Metric.continuous_iff.mp contDiff_liftChartU2.continuous (0, 0) δ hδ
  let u : ℝ × ℝ := (0, η / 2)
  refine ⟨liftChartU2 u, ⟨liftChartU2_mem_poincareSphere u, ?_⟩, fun heq ↦ ?_, ?_⟩
  · simp only [mem_ofPred_eq, liftChartU2_two, u]
    exact div_nonneg (half_pos hη).le (Real.sqrt_nonneg _)
  · have h := congrArg projChartU2 heq
    rw [projChartU2_liftChartU2, ← liftChartU2_zero_eq_equatorP2, projChartU2_liftChartU2] at h
    have h2 := congrArg Prod.snd h; dsimp only [u] at h2; linarith
  · rw [← liftChartU2_zero_eq_equatorP2, ← dist_eq_norm]
    refine hl u ?_
    rw [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [u]
    rw [Prod.fst_sub, Prod.snd_sub, sub_self, abs_zero, sub_zero, abs_div, abs_two,
      abs_of_pos hη]
    exact max_lt hη (half_lt_self hη)

/-- For $k_1 > 0$, every backward trajectory $u$ of `poincareU2Field` on $(-\infty, 0]$ off the
equator ($u_2(0) \neq 0$) converging to $(0, 0)$ as $t \to -\infty$ approaches $(0, 0)$ tangent to
$k_1 x_1 + k_{-1} x_3 = 0$, i.e., $(k_1 u_1(t) + k_{-1} u_2(t)) / u_2(t) \to 0$ as $t \to -\infty$.
-/
theorem tendsto_poincareU2_tangent_atBot (r : ReactionRates) (hk1 : 0 < r.k1)
    {u : ℝ → ℝ × ℝ}
    (hu : ∀ t ∈ Iic (0 : ℝ), HasDerivWithinAt u (r.poincareU2Field (u t)) (Iic 0) t)
    (h2_0 : (u 0).2 ≠ 0) (htend : Tendsto u atBot (𝓝 (0, 0))) :
    Tendsto (fun t ↦ (r.k1 * (u t).1 + r.km1 * (u t).2) / (u t).2) atBot (𝓝 0) := by
  have hz_ne : ∀ t ≤ (0 : ℝ), (u t).2 ≠ 0 := fun t ht hz0 ↦ h2_0 <|
    (snd_sign_preserve_of_factored (convex_Iic 0).ordConnected (f := r.poincareU2Field)
      (g := fun x ↦ -(r.k1 * r.eT * x.1 * x.2 - r.k1 * x.1 - (r.km1 + r.k2) * x.2))
      (by fun_prop) (fun x ↦ by simp; ring) hu ht (show (0 : ℝ) ∈ Iic 0 from le_rfl)).1 hz0
  let v : ℝ → ℝ × ℝ := fun s ↦ u (-s)
  have hv_tend : Tendsto v atTop (𝓝 (0, 0)) := htend.comp tendsto_neg_atTop_atBot
  have hv_d : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt v (-r.poincareU2Field (v s)) (Ici 0) s :=
    fun s (hs : 0 ≤ s) ↦ (((hu (-s) (neg_nonpos.mpr hs)).scomp s
      (hasDerivAt_neg s).hasDerivWithinAt
      (fun τ (hτ : τ ∈ Ici 0) ↦ show -τ ∈ Iic 0 from neg_nonpos.mpr hτ)).congr_deriv
      (by simp [v]))
  let S₂ : ℝ → ℝ := fun z ↦
    r.u2R2 z + r.k2 - (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * z) * z
  obtain ⟨M, hM1, hM⟩ := exists_abs_le_on_unit (P := fun z ↦ |S₂ z| + |r.u2R3 z|)
    (by dsimp only [S₂]; unfold u2R2 u2R3; fun_prop)
  have hz0 : Tendsto (fun s ↦ (v s).2) atTop (𝓝 0) :=
    ((continuous_snd.tendsto (0, 0)).comp hv_tend).trans_eq (by simp)
  have hq0 : Tendsto (fun s ↦ r.u2W1 (v s) / (v s).2) atTop (𝓝 0) :=
    tendsto_quotient_of_damped_deriv (M := M) (k := 2) hk1 hM1
      (fun s hs ↦ hz_ne (-s) (neg_nonpos.mpr hs)) hz0
      (fun s hs ↦ (r.hasFDerivAt_u2W1 (v s)).comp_hasDerivWithinAt s (hv_d s hs))
      (fun s hs ↦ (hv_d s hs).snd) (by omega) (fun s _ hz1 ↦ by
        have hMz : |S₂ (v s).2| + |r.u2R3 (v s).2| ≤ M := (le_abs_self _).trans (hM (v s).2 hz1)
        have hS2 : |S₂ (v s).2| ≤ M := by linarith [abs_nonneg (r.u2R3 (v s).2)]
        have hR3 : |r.u2R3 (v s).2| ≤ M := by linarith [abs_nonneg (S₂ (v s).2)]
        obtain ⟨hz_id, hw_id⟩ := r.u2_normal_identities hk1.ne' (v s)
        rw [hw_id, hz_id]
        have heq : (v s).2 * (-r.k1 * r.u2W1 (v s) + r.u2W1 (v s) ^ 2 * r.u2R1 (v s).2 +
            r.u2W1 (v s) * (v s).2 * r.u2R2 (v s).2 + (v s).2 ^ 3 * r.u2R3 (v s).2) -
            r.u2W1 (v s) * (-r.k2 * (v s).2 ^ 2 +
              (r.k0 - (r.eT ^ 2 * r.km1 + r.eT * r.k0) * (v s).2) * (v s).2 ^ 3 +
              (r.eT * r.k1 * (v s).2 - r.k1) * (r.u2W1 (v s) * (v s).2)) +
            r.k1 * r.u2W1 (v s) * (v s).2 =
            S₂ (v s).2 * ((v s).2 ^ 2 * r.u2W1 (v s)) + r.u2R3 (v s).2 * (v s).2 ^ 4 := by
          dsimp only [S₂]; unfold u2R1; ring
        rw [heq]
        have htri := abs_pair_le hS2 hR3
          (x := (v s).2 ^ 2 * r.u2W1 (v s)) (y := (v s).2 ^ 4)
        simp only [abs_mul, abs_pow] at htri; exact htri.trans_eq (by ring))
  have hqb : Tendsto (fun t ↦ r.u2W1 (u t) / (u t).2) atBot (𝓝 0) :=
    (hq0.comp tendsto_neg_atBot_atTop).congr fun t ↦ by simp [v]
  have hu2 : Tendsto (fun t ↦ (u t).2) atBot (𝓝 0) :=
    ((continuous_snd.tendsto (0, 0)).comp htend).trans_eq (by simp)
  have hdiff : Tendsto (fun t ↦ r.k1 * (r.u2W1 (u t) / (u t).2 - r.u2C2 * (u t).2)) atBot (𝓝 0) :=
    ((hqb.sub (hu2.const_mul r.u2C2)).const_mul r.k1).trans_eq (by simp)
  refine hdiff.congr' (Filter.eventually_of_mem (Iic_mem_atBot 0) fun t ht ↦ ?_)
  have hne := hz_ne t ht
  dsimp only; unfold u2W1; field_simp [hne, hk1.ne']; ring

/-- Under nonnegative generic rates, `equatorP2` is not stable on `poincareSphere` for
$-$ `sphereField` (lower-hemisphere saddle part of the saddle-node $P_2$). -/
theorem not_isSphereStableOn_neg_equatorP2 {r : ReactionRates}
    (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ¬ IsSphereStableOn (fun X ↦ -r.sphereField X) poincareSphere equatorP2 := by
  have hk1 := k1_pos_of_nonneg_generic hr hgen
  have hk2 := k2_pos_of_nonneg_generic hr hgen
  obtain ⟨κ, r₀, hκ, hr₀, _, hb⟩ := r.u2_lyap_quad_bound hk1 hk2
  refine not_isSphereStableOn_of_chart_chetaev (proj := projChartU2) (lift := liftChartU2)
    (coord := 1) (f := fun u ↦ -r.poincareU2Field u) (by simp) liftChartU2_zero_eq_equatorP2
    contDiff_liftChartU2.continuous (fun _ ↦ continuousAt_projChartU2) (by ext <;> simp)
    projChartU2_liftChartU2 (existsUnique_globalSolution_neg_sphereField r)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_neg_deriv r hγ hγ0 t)
    (fun hS hpos hγ _ ht ↦ hasDerivWithinAt_projChartU2_of_neg_sphereField r hS hpos hγ ht)
    (W := fun u ↦ (-1 / 2) * r.u2W1 u ^ 2 + (-κ) * u.2)
    (D := fun u ↦ (r.k1 / 4) * r.u2W1 u ^ 2 + (κ * r.k2 / 2) * u.2 ^ 2)
    (by simp [u2W1]) (by have := r.continuous_u2W1; fun_prop)
    (r.hasFDerivAt_u2Lyap (-1 / 2) (-κ)) (by have := r.continuous_u2W1; fun_prop)
    (fun _ ↦ by positivity) hr₀
    (fun u hu _ ↦ by
      by_cases hz : u.2 = 0
      · have hw : r.u2W1 u ≠ 0 := fun hw ↦ hu (r.u2W1_zero_and_snd_zero_iff.mp ⟨hw, hz⟩)
        exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sq_pos_of_ne_zero hw))
          (by simp [hz])
      · exact add_pos_of_nonneg_of_pos (by positivity)
          (mul_pos (by positivity) (sq_pos_of_ne_zero hz)))
    (fun u hu ↦ by
      have hbu := (abs_le.mp (hb u hu)).2
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul] at hbu ⊢
      linarith)
    (fun δ hδ ↦ ?_)
  let C := |r.km1 / r.k1| + |r.u2C2| + 1
  let ε₀ := min (min (δ / 2) 1) (δ / (2 * C))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (half_pos hδ) one_pos) (div_pos hδ (by positivity))
  let u₀ : ℝ × ℝ := ((r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2, -ε₀)
  have hw0 : r.u2W1 u₀ = 0 := by unfold u2W1; dsimp only [u₀]; ring
  have hz1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have h1 : |(r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2| < δ := by
    have htri : |(r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2| ≤ C * ε₀ := by
      have habs : |(r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2| ≤
          |r.km1 / r.k1| * ε₀ + |r.u2C2| * ε₀ ^ 2 :=
        calc |(r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2|
            ≤ |(r.km1 / r.k1) * ε₀| + |r.u2C2 * ε₀ ^ 2| := abs_sub _ _
          _ = _ := by simp [abs_mul, abs_pow, abs_of_pos hε₀]
      have hsq : ε₀ ^ 2 ≤ ε₀ := by nlinarith
      dsimp only [C]; nlinarith [abs_nonneg (r.km1 / r.k1), abs_nonneg r.u2C2]
    have hpos : 0 < C := by positivity
    calc |(r.km1 / r.k1) * ε₀ - r.u2C2 * ε₀ ^ 2| ≤ C * ε₀ := htri
      _ ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = δ / 2 := by field_simp [hpos.ne']
      _ < δ := half_lt_self hδ
  refine ⟨u₀, ?_, liftChartU2_mem_poincareSphere u₀, ?_⟩
  · rw [Prod.norm_def]; simp only [Real.norm_eq_abs, u₀, abs_neg, abs_of_pos hε₀]
    exact max_lt h1 (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  · rw [hw0]; dsimp only [u₀]; nlinarith

/-! ### 4. Summary Classification on `poincareSphere` -/

/-- Complete local stability classification of the equatorial equilibria $P_1, P_2, P_3$ of
`sphereField` on `poincareSphere` under nonnegative generic rates:
(a) $P_1$ is unstable even on $S^2 \cap \{X_3 \ge 0\}$ when $k_0 < k_2 e_T$ with equatorial arc
attracted to $P_1$, and locally asymptotically stable on $S^2$ when $k_2 e_T < k_0$;
(b) $P_2$ has a repelling node part on $S^2 \cap \{X_3 \ge 0\}$ and a saddle part on the lower
hemisphere;
(c) $P_3$ is a repelling node on $S^2$ (with $-P_3$ attracting). -/
theorem ptlem0_poincareSphere {r : ReactionRates} (hr : r.IsNonneg) (hgen : r.IsGeneric) :
    ((r.k0 < r.k2 * r.eT →
        ¬ IsSphereStableOn r.sphereField (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP1 ∧
        ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
          (∀ t : ℝ, HasDerivAt γ (r.sphereField (γ t)) t) →
          γ 0 ∈ poincareSphere → γ 0 2 = 0 → 0 < γ 0 0 → -γ 0 0 < γ 0 1 →
          (∀ t : ℝ, γ t 2 = 0) ∧ Tendsto γ atTop (𝓝 equatorP1)) ∧
      (r.k2 * r.eT < r.k0 →
        IsSphereAsymptoticallyStableOn r.sphereField poincareSphere equatorP1)) ∧
    (IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X)
        (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP2 ∧
      ¬ IsSphereStableOn r.sphereField (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP2 ∧
      ¬ IsSphereStableOn (fun X ↦ -r.sphereField X) poincareSphere equatorP2) ∧
    (IsSphereAsymptoticallyStableOn (fun X ↦ -r.sphereField X) poincareSphere equatorP3 ∧
      ¬ IsSphereStableOn r.sphereField poincareSphere equatorP3 ∧
      IsSphereAsymptoticallyStableOn r.sphereField poincareSphere (-equatorP3)) :=
  ⟨⟨fun hsub ↦ ⟨not_isSphereStableOn_upper_equatorP1_of_subcritical hr hgen hsub,
      fun _ hγ hS0 h20 h0p harc ↦ r.sphereField_equator_arc_tendsto_equatorP1
        (k1_pos_of_nonneg_generic hr hgen) hγ hS0 h20 h0p harc⟩,
    isSphereAsymptoticallyStableOn_equatorP1_of_supercritical hr hgen⟩,
   ⟨isSphereAsymptoticallyStableOn_neg_upper_equatorP2 hr hgen,
    not_isSphereStableOn_upper_equatorP2 hr hgen,
    not_isSphereStableOn_neg_equatorP2 hr hgen⟩,
   ⟨isSphereAsymptoticallyStableOn_neg_equatorP3 hr hgen,
    not_isSphereStableOn_equatorP3 hr hgen,
    isSphereAsymptoticallyStableOn_antipode_P3 hr hgen⟩⟩

/-! ### 5. Critical Boundary Case $k_2 e_T = k_0$: Quartic Normal Form and Saddle-Node Structure -/

/-- Under nonnegative rates with $k_2 \neq 0$, $e_T > 0$, and $k_2 e_T = k_0$, the planar system
admits no finite stationary point (`r.stationarySet = ∅`). -/
theorem stationarySet_eq_empty_of_critical {r : ReactionRates} (hr : r.IsNonneg)
    (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT) (hcrit : r.k2 * r.eT = r.k0) :
    r.stationarySet = ∅ := by
  rw [isNonneg_iff] at hr
  rcases hr with ⟨_, _, _, hk2_nn, hkm1_nn⟩
  have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2.symm
  ext ⟨s, c⟩; simp only [mem_stationarySet_iff_k2_mul, mem_empty_iff_false, iff_false]
  rintro ⟨hc, hs⟩
  have hceT : c = r.eT := mul_left_cancel₀ hk2 (hc.trans hcrit.symm)
  rw [hceT, sub_self, mul_zero, zero_mul] at hs
  nlinarith

/-- At the critical parameter equality $k_2 e_T = k_0$ with $k_1 \neq 0$, substituting the cubic
center-manifold approximation $x_2 = e_T y_3 - \frac{(k_{-1} + k_2) e_T}{k_1} y_3^2 +
\frac{(k_{-1} + k_2)^2 e_T}{k_1^2} y_3^3$ into `poincareU1Field` yields the degree-$4$ normal form
$-\frac{(k_{-1} + k_2) k_2 e_T}{k_1} y_3^4 + O(y_3^5)$. -/
theorem poincareU1_critical_nfim_quartic {r : ReactionRates} (hk1 : r.k1 ≠ 0)
    (hcrit : r.k2 * r.eT = r.k0) :
    let A := (r.km1 + r.k2) * r.eT / r.k1
    let B := -(r.km1 + r.k2) * A / r.k1
    (fun y₃ : ℝ ↦
      (r.poincareU1Field (r.eT * y₃ - A * y₃ ^ 2 - B * y₃ ^ 3, y₃)).2 -
        (-((r.km1 + r.k2) * r.k2 * r.eT / r.k1) * y₃ ^ 4)) =O[𝓝 (0 : ℝ)] (fun y₃ ↦ y₃ ^ 5) := by
  intro A B
  have h : (fun y₃ : ℝ ↦
      (r.poincareU1Field (r.eT * y₃ - A * y₃ ^ 2 - B * y₃ ^ 3, y₃)).2 -
        (-((r.km1 + r.k2) * r.k2 * r.eT / r.k1) * y₃ ^ 4)) =
      fun y₃ ↦ (r.km1 * B) * y₃ ^ 5 := by
    funext y₃; dsimp only [A, B]; simp only [poincareU1Field_snd]
    rw [← hcrit]; field_simp [hk1]; ring
  rw [h]; exact isBigO_mul_pow_nhds_zero continuous_const 5

/-- At $k_2 e_T = k_0$ under nonnegative rates with $k_1 \neq 0$, $k_2 \neq 0$, and $e_T > 0$,
`equatorP1` is locally asymptotically stable on the closed upper hemisphere
$S^2 \cap \{X_3 \ge 0\}$ for `sphereField`. -/
theorem isSphereAsymptoticallyStableOn_upper_equatorP1_of_critical {r : ReactionRates}
    (hr : r.IsNonneg) (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT)
    (hcrit : r.k2 * r.eT = r.k0) :
    IsSphereAsymptoticallyStableOn r.sphereField
      (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP1 := by
  obtain ⟨_, _, hk1_nn, hk2_nn, _⟩ := isNonneg_iff.mp hr
  have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hk1_nn hk1.symm
  have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2.symm
  have hν : 0 < r.k2 * r.u1A := by rw [u1A_def]; positivity
  exact r.u1_sphere_asymptoticallyStableOn hk1_pos hν (m := 2) (Or.inr rfl)
    (Or.inr ⟨rfl, hcrit, rfl⟩) ⟨equatorP1_mem_poincareSphere, by simp⟩
    (isClosed_le continuous_const continuous_snd)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0.1 t)
    (fun γ hγ hγ0 t _ hpos0 ↦ by
      have hc := r.sphereField_sol_equator_sign convex_univ.ordConnected
        (fun s _ ↦ (hγ s).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
      have hsign : 0 ≤ γ t 2 := by
        rcases lt_or_eq_of_le (show 0 ≤ γ 0 2 from hγ0.2) with hpos | heq
        · exact (hc.2.1 hpos).le
        · exact (hc.1 heq.symm).ge
      simpa [projChartU1_snd] using div_nonneg hsign hpos0.le)
    (fun _ huS ↦ Or.inr huS)

private lemma critical_u1_chetaev_pair {r : ReactionRates} (hr : r.IsNonneg) (hk1 : r.k1 ≠ 0)
    (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT) (hcrit : r.k2 * r.eT = r.k0) :
    ¬ ODE.IsLyapunovStable r.poincareU1Field (0, 0) ∧
      ¬ IsSphereStableOn r.sphereField poincareSphere equatorP1 := by
  obtain ⟨_, _, hk1_nn, hk2_nn, _⟩ := isNonneg_iff.mp hr
  have hk1_pos : 0 < r.k1 := lt_of_le_of_ne hk1_nn hk1.symm
  have hk2_pos : 0 < r.k2 := lt_of_le_of_ne hk2_nn hk2.symm
  have hν : 0 < r.k2 * r.u1A := by rw [u1A_def]; positivity
  exact r.u1_chetaev_unstable hk1_pos hν (m := 2) (Or.inr rfl) (s := 1) (Or.inl rfl)
    (Or.inr ⟨rfl, hcrit, by ring⟩) (sgn := -1) (Or.inr rfl) (by norm_num)
    poincareSphere
    (fun _ _ ↦ liftChartU1_mem_poincareSphere _)
    (fun γ hγ hγ0 t ↦ sphere_mem_of_deriv r hγ hγ0 t)

/-- At $k_2 e_T = k_0$ under nonnegative rates with $k_1 \neq 0$, $k_2 \neq 0$, and $e_T > 0$,
$(0, 0)$ is not Lyapunov stable for `poincareU1Field` (repelled in the lower half-plane
$x_3 < 0$). -/
theorem not_isLyapunovStable_poincareU1Field_zero_of_critical {r : ReactionRates}
    (hr : r.IsNonneg) (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT)
    (hcrit : r.k2 * r.eT = r.k0) :
    ¬ ODE.IsLyapunovStable r.poincareU1Field (0, 0) :=
  (r.critical_u1_chetaev_pair hr hk1 hk2 heT hcrit).1

/-- At $k_2 e_T = k_0$ under nonnegative rates with $k_1 \neq 0$, $k_2 \neq 0$, and $e_T > 0$,
`equatorP1` is not stable on `poincareSphere` for `sphereField` (saddle-node on the full sphere).
-/
theorem not_isSphereStableOn_equatorP1_of_critical {r : ReactionRates}
    (hr : r.IsNonneg) (hk1 : r.k1 ≠ 0) (hk2 : r.k2 ≠ 0) (heT : 0 < r.eT)
    (hcrit : r.k2 * r.eT = r.k0) :
    ¬ IsSphereStableOn r.sphereField poincareSphere equatorP1 :=
  (r.critical_u1_chetaev_pair hr hk1 hk2 heT hcrit).2

end ReactionRates

/-- Concrete positive-parameter benchmark $(k_0, e_T, k_1, k_2, k_{-1}) = (3, 1, 1, 3, 1)$ at the
critical boundary $k_2 e_T = k_0$. -/
def exCritical : ReactionRates := ⟨3, 1, 1, 3, 1⟩

theorem exCritical_def : exCritical = ⟨3, 1, 1, 3, 1⟩ := by rfl

/-- At `exCritical`, all five rate parameters are strictly positive and $k_2 e_T = k_0$:
`equatorP1` is locally asymptotically stable on the closed upper hemisphere
$S^2 \cap \{X_3 \ge 0\}$ while unstable on `poincareSphere` and in chart $U_1$. -/
theorem exCritical_saddleNode_witness :
    exCritical.IsPos ∧ exCritical.k2 * exCritical.eT = exCritical.k0 ∧
      exCritical.stationarySet = ∅ ∧
      IsSphereAsymptoticallyStableOn exCritical.sphereField
        (poincareSphere ∩ {X | 0 ≤ X 2}) equatorP1 ∧
      ¬ IsSphereStableOn exCritical.sphereField poincareSphere equatorP1 ∧
      ¬ ODE.IsLyapunovStable exCritical.poincareU1Field (0, 0) := by
  have hpos : exCritical.IsPos := by rw [ReactionRates.isPos_iff]; norm_num [exCritical_def]
  have hcr : exCritical.k2 * exCritical.eT = exCritical.k0 := by norm_num [exCritical_def]
  have hk1 : exCritical.k1 ≠ 0 := by norm_num [exCritical_def]
  have hk2 : exCritical.k2 ≠ 0 := by norm_num [exCritical_def]
  have heT : 0 < exCritical.eT := by norm_num [exCritical_def]
  exact ⟨hpos, hcr, exCritical.stationarySet_eq_empty_of_critical hpos.isNonneg hk2 heT hcr,
    exCritical.isSphereAsymptoticallyStableOn_upper_equatorP1_of_critical
      hpos.isNonneg hk1 hk2 heT hcr,
    exCritical.not_isSphereStableOn_equatorP1_of_critical hpos.isNonneg hk1 hk2 heT hcr,
    exCritical.not_isLyapunovStable_poincareU1Field_zero_of_critical
      hpos.isNonneg hk1 hk2 heT hcr⟩

end Papers.arxiv_2101_05532

