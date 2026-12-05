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

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.VecNotation
import Papers.arxiv_2101_05532.ChartInstability
import Papers.arxiv_2101_05532.ChartStability

/-!
# Chart $U_1$ Normal Form, Equator Stable Manifold, and Lyapunov / Chetaev Engines

Equatorial zeros of `poincareU1Field`, Jacobian and cubic normal-form reduction at $(0, 0)$ ($P_1$),
explicit equatorial stable manifold solution, and reusable chart-$U_1$ Lyapunov/Chetaev stability
engines (`arXiv:2101.05532v1`, `openMM1.tex`, Appendix B, Lemma ``).

## Main declarations

* `Papers.arxiv_2101_05532.ReactionRates.poincareU1Field_equator_eq_zero_iff`,
  `hasFDerivAt_poincareU1Field_zero`, `poincareU1Field_diag_coords`,
  `poincareU1Field_equator_stable_manifold`.

## Source correspondence

* `openMM1.tex` Appendix B, Lemma `` (lines 947--993).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_05532

open Asymptotics Filter Function Matrix Metric ODE Set Topology
open scoped NNReal RealInnerProductSpace

/-! ### 2. Chart $U_1$ Equilibria $P_1$ and $P_3$, Normal Forms, and Local Stability -/

namespace ReactionRates

lemma k1_pos_of_nonneg_generic {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) : 0 < r.k1 :=
  lt_of_le_of_ne (isNonneg_iff.mp hr).2.2.1 (isGeneric_iff.mp hgen).1.symm

lemma k2_pos_of_nonneg_generic {r : ReactionRates} (hr : r.IsNonneg)
    (hgen : r.IsGeneric) : 0 < r.k2 :=
  lt_of_le_of_ne (isNonneg_iff.mp hr).2.2.2.1 (isGeneric_iff.mp hgen).2.1.symm

/-- For $k_1 \neq 0$, the stationary points of `poincareU1Field` on the equator line $x_3 = 0$
are $(0, 0)$ and $(-1, 0)$, lifting to `equatorP1` and `equatorP3` on `poincareSphere`. -/
theorem poincareU1Field_equator_eq_zero_iff (r : ReactionRates) (hk1 : r.k1 ≠ 0) (x₂ : ℝ) :
    (r.poincareU1Field (x₂, 0) = 0 ↔ x₂ = 0 ∨ x₂ = -1) ∧
      liftChartU1 (0, 0) = equatorP1 ∧ liftChartU1 (-1, 0) = equatorP3 := by
  refine ⟨⟨fun h ↦ ?_, ?_⟩, liftChartU1_zero_eq_equatorP1, liftChartU1_neg_one_eq_equatorP3⟩
  · have h1 := congrArg Prod.fst h
    simp only [poincareU1Field_fst, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      Prod.fst_zero] at h1
    rcases mul_eq_zero.mp (by linear_combination h1 : (-r.k1 * x₂) * (1 + x₂) = 0) with hx | hx
    · exact Or.inl ((mul_eq_zero.mp hx).resolve_left (neg_ne_zero.mpr hk1))
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl) <;> ext <;> simp

lemma hasFDerivAt_poincareU1Field_at (r : ReactionRates) (x : ℝ × ℝ) :
    HasFDerivAt r.poincareU1Field (ODE.prodMatrixCLM (Matrix.of
      ![![-r.k1 - 2 * r.k1 * x.1 + (r.k1 * r.eT - r.km1 - r.k2) * x.2 -
            2 * r.km1 * x.1 * x.2 - r.k0 * x.2 ^ 2,
          r.k1 * r.eT + (r.k1 * r.eT - r.km1 - r.k2) * x.1 -
            r.km1 * x.1 ^ 2 - 2 * r.k0 * x.1 * x.2],
        ![-r.k1 * x.2 - r.km1 * x.2 ^ 2,
          -r.k1 * x.1 + 2 * r.k1 * r.eT * x.2 - 2 * r.km1 * x.1 * x.2 - 3 * r.k0 * x.2 ^ 2]]))
      x := by
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := x)
  have hd1 := (((((hf1.const_mul (-r.k1)).fun_add (hf2.const_mul (r.k1 * r.eT))).fun_sub
    ((hf1.pow 2).const_mul r.k1)).fun_add
    ((hf1.fun_mul hf2).const_mul (r.k1 * r.eT - r.km1 - r.k2))).fun_sub
    (((hf1.pow 2).fun_mul hf2).const_mul r.km1)).fun_sub
    ((hf1.fun_mul (hf2.pow 2)).const_mul r.k0)
  have hd2 := (hf2.neg).fun_mul ((((hf1.const_mul r.k1).fun_sub
    (hf2.const_mul (r.k1 * r.eT))).fun_add ((hf1.fun_mul hf2).const_mul r.km1)).fun_add
    ((hf2.pow 2).const_mul r.k0))
  refine ((hd1.prodMk hd2).congr_of_eventuallyEq (.of_forall fun y ↦ Prod.ext
    (by simp only [poincareU1Field_fst, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']; ring)
    (by simp only [poincareU1Field_snd, Pi.neg_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd']; ring))).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simp only [ODE.prodMatrixCLM_apply, ContinuousLinearMap.prod_apply, sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue]; ring)
      (by simp only [ODE.prodMatrixCLM_apply, ContinuousLinearMap.prod_apply, add_apply, sub_apply,
        smul_apply, neg_apply, Pi.neg_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]; ring))

/-- The Fréchet derivative of `poincareU1Field` at $(0, 0)$ has matrix
$\begin{bmatrix} -k_1 & k_1 e_T \\ 0 & 0 \end{bmatrix}$. -/
theorem hasFDerivAt_poincareU1Field_zero (r : ReactionRates) :
    HasFDerivAt r.poincareU1Field
      (ODE.prodMatrixCLM (Matrix.of ![![-r.k1, r.k1 * r.eT], ![0, 0]])) (0, 0) :=
  (r.hasFDerivAt_poincareU1Field_at (0, 0)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ Prod.ext
      (by simp [ODE.prodMatrixCLM_apply]) (by simp [ODE.prodMatrixCLM_apply]))

/-- In diagonalized coordinates $y_2 = x_2 - e_T x_3$, $y_3 = x_3$ (`x₂ = y₂ + e_T y₃`),
`poincareU1Field` transforms to diagonalized linear part $\mathrm{diag}(-k_1, 0)$ and cubic
center-manifold reduction $(k_2 e_T - k_0) y_3^3 + O(y_3^4)$ when $k_1 \neq 0$. -/
theorem poincareU1Field_diag_coords (r : ReactionRates) :
    (∀ y₂ y₃ : ℝ,
      let u := r.poincareU1Field (y₂ + r.eT * y₃, y₃)
      u.1 - r.eT * u.2 =
        -r.k1 * y₂ - (r.km1 + r.k2) * r.eT * y₃ ^ 2 -
          y₂ * (r.k1 * y₂ + (r.km1 + r.k2) * y₃ + r.km1 * y₂ * y₃ +
            (r.km1 * r.eT + r.k0) * y₃ ^ 2) ∧
      u.2 = -y₃ * (r.k1 * y₂ + r.km1 * y₂ * y₃ + (r.km1 * r.eT + r.k0) * y₃ ^ 2)) ∧
    (r.k1 ≠ 0 →
      (fun y₃ : ℝ ↦
        (r.poincareU1Field (-((r.km1 + r.k2) * r.eT / r.k1) * y₃ ^ 2 + r.eT * y₃, y₃)).2 -
          (r.k2 * r.eT - r.k0) * y₃ ^ 3) =O[𝓝 (0 : ℝ)] (fun y₃ ↦ y₃ ^ 4)) := by
  refine ⟨fun y₂ y₃ ↦ ⟨by simp only [poincareU1Field_fst, poincareU1Field_snd]; ring,
    by simp only [poincareU1Field_snd]; ring⟩, fun hk1 ↦ ?_⟩
  have h : (fun y₃ : ℝ ↦
      (r.poincareU1Field (-((r.km1 + r.k2) * r.eT / r.k1) * y₃ ^ 2 + r.eT * y₃, y₃)).2 -
        (r.k2 * r.eT - r.k0) * y₃ ^ 3) =
      fun y₃ ↦ (r.km1 * ((r.km1 + r.k2) * r.eT / r.k1)) * y₃ ^ 4 := by
    funext y₃; simp only [poincareU1Field_snd]; field_simp [hk1]; ring
  rw [h]; exact isBigO_mul_pow_nhds_zero continuous_const 4

/-- Quadratic center-manifold coefficient in chart $U_1$. -/
noncomputable def u1A (r : ReactionRates) : ℝ := (r.km1 + r.k2) * r.eT / r.k1
lemma u1A_def (r : ReactionRates) : r.u1A = (r.km1 + r.k2) * r.eT / r.k1 := by rfl
/-- Cubic center-manifold coefficient in chart $U_1$. -/
noncomputable def u1B (r : ReactionRates) : ℝ := -(r.km1 + r.k2) * r.u1A / r.k1
lemma u1B_def (r : ReactionRates) : r.u1B = -(r.km1 + r.k2) * r.u1A / r.k1 := by rfl
/-- Rectified fast coordinate $w_3$ along the cubic center-manifold graph in chart $U_1$. -/
noncomputable def u1W3 (r : ReactionRates) (u : ℝ × ℝ) : ℝ :=
  (u.1 - r.eT * u.2) + r.u1A * u.2 ^ 2 + r.u1B * u.2 ^ 3
lemma u1W3_def (r : ReactionRates) (u : ℝ × ℝ) :
    r.u1W3 u = (u.1 - r.eT * u.2) + r.u1A * u.2 ^ 2 + r.u1B * u.2 ^ 3 := by rfl
/-- Fréchet derivative of `u1W3`. -/
noncomputable def u1W3FDeriv (r : ReactionRates) (u : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ +
    (-r.eT + 2 * r.u1A * u.2 + 3 * r.u1B * u.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ
lemma u1W3FDeriv_def (r : ReactionRates) (u : ℝ × ℝ) :
    r.u1W3FDeriv u = ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-r.eT + 2 * r.u1A * u.2 + 3 * r.u1B * u.2 ^ 2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by rfl

lemma continuous_u1W3 (r : ReactionRates) : Continuous r.u1W3 := by unfold u1W3; fun_prop

lemma hasFDerivAt_u1W3 (r : ReactionRates) (u : ℝ × ℝ) :
    HasFDerivAt r.u1W3 (r.u1W3FDeriv u) u := by
  unfold u1W3 u1W3FDeriv
  have hf1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := u)
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  exact (((hf1.fun_sub (hf2.const_mul r.eT)).fun_add
    ((hf2.pow 2).const_mul r.u1A)).fun_add ((hf2.pow 3).const_mul r.u1B)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring)

lemma hasFDerivAt_u1Lyap (r : ReactionRates) (a b : ℝ) (k : ℕ) (u : ℝ × ℝ) :
    HasFDerivAt (fun v ↦ a * r.u1W3 v ^ 2 + b * v.2 ^ k)
      ((2 * a * r.u1W3 u) • r.u1W3FDeriv u +
        (b * (k : ℝ) * u.2 ^ (k - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ) u := by
  have hf2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := u)
  exact ((((r.hasFDerivAt_u1W3 u).pow 2).const_mul a).fun_add
    ((hf2.pow k).const_mul b)).congr_fderiv
    (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by simp; ring)

private lemma u1W3_zero_and_snd_zero_iff (r : ReactionRates) {u : ℝ × ℝ} :
    r.u1W3 u = 0 ∧ u.2 = 0 ↔ u = 0 := by
  refine ⟨fun ⟨hw, hz⟩ ↦ Prod.ext ?_ hz, fun h ↦ by subst h; simp [u1W3]⟩
  unfold u1W3 at hw; rw [hz] at hw; ring_nf at hw; exact hw

lemma u1Lyap_pos (r : ReactionRates) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    (hk : 0 < k) {u : ℝ × ℝ} (hu : u ≠ 0) (hz_nn : Even k ∨ 0 ≤ u.2) :
    0 < a * r.u1W3 u ^ 2 + b * u.2 ^ k := by
  by_cases hz : u.2 = 0
  · have hw : r.u1W3 u ≠ 0 := fun hw ↦ hu (r.u1W3_zero_and_snd_zero_iff.mp ⟨hw, hz⟩)
    rw [hz, zero_pow hk.ne', mul_zero, add_zero]; exact mul_pos ha (sq_pos_of_ne_zero hw)
  · refine add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _)) (mul_pos hb ?_)
    rcases hz_nn with hev | hle
    · exact (pow_pos (abs_pos.mpr hz) k).trans_eq (hev.pow_abs u.2)
    · exact pow_pos (lt_of_le_of_ne hle (Ne.symm hz)) k

private lemma abs_u1W3_le (r : ReactionRates) :
    ∀ u : ℝ × ℝ, ‖u‖ ≤ 1 → |r.u1W3 u| ≤ (1 + |r.eT| + |r.u1A| + |r.u1B|) * ‖u‖ := fun u hu ↦ by
  have hu1 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hu2 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have h2 := pow_le_of_nonneg_le_one (abs_nonneg u.2) hu2 hu 2 (by omega)
  have h3 := pow_le_of_nonneg_le_one (abs_nonneg u.2) hu2 hu 3 (by omega)
  unfold u1W3
  have htri : |(u.1 - r.eT * u.2) + r.u1A * u.2 ^ 2 + r.u1B * u.2 ^ 3| ≤
      |u.1| + |r.eT| * |u.2| + |r.u1A| * |u.2| ^ 2 + |r.u1B| * |u.2| ^ 3 := by
    calc _ ≤ |u.1 - r.eT * u.2 + r.u1A * u.2 ^ 2| + |r.u1B * u.2 ^ 3| := abs_add_le _ _
      _ ≤ |u.1 - r.eT * u.2| + |r.u1A * u.2 ^ 2| + |r.u1B * u.2 ^ 3| := by
          linarith [abs_add_le (u.1 - r.eT * u.2) (r.u1A * u.2 ^ 2)]
      _ ≤ |u.1| + |r.eT * u.2| + |r.u1A * u.2 ^ 2| + |r.u1B * u.2 ^ 3| := by
          linarith [abs_sub u.1 (r.eT * u.2)]
      _ = _ := by simp [abs_mul, abs_pow]
  nlinarith [abs_nonneg r.eT, abs_nonneg r.u1A, abs_nonneg r.u1B]

/-- Linear-remainder polynomial $R_1$ in the chart-$U_1$ normal form. -/
noncomputable def u1R1 (r : ReactionRates) (z : ℝ) : ℝ := -(r.k1 + r.km1 * z)
lemma u1R1_def (r : ReactionRates) (z : ℝ) : r.u1R1 z = -(r.k1 + r.km1 * z) := by rfl
/-- Cross-remainder polynomial $R_2$ in the chart-$U_1$ normal form. -/
noncomputable def u1R2 (r : ReactionRates) (z : ℝ) : ℝ :=
  -(r.km1 + r.k2) + 2 * (r.k1 + r.km1 * z) * (r.u1A + r.u1B * z) * z -
    (r.km1 * r.eT + r.k0) * z - (2 * r.u1A + 3 * r.u1B * z) * z * (r.k1 + r.km1 * z)
lemma u1R2_def (r : ReactionRates) (z : ℝ) :
    r.u1R2 z = -(r.km1 + r.k2) + 2 * (r.k1 + r.km1 * z) * (r.u1A + r.u1B * z) * z -
      (r.km1 * r.eT + r.k0) * z - (2 * r.u1A + 3 * r.u1B * z) * z * (r.k1 + r.km1 * z) := by rfl
/-- Center-remainder polynomial $R_3$ in the chart-$U_1$ normal form. -/
noncomputable def u1R3 (r : ReactionRates) (z : ℝ) : ℝ :=
  r.u1B * (r.km1 + r.k2) + (r.u1A + r.u1B * z) * (-r.k1 * (r.u1A + r.u1B * z) -
    r.km1 * (r.u1A + r.u1B * z) * z + r.km1 * r.eT + r.k0) +
    (2 * r.u1A + 3 * r.u1B * z) *
      ((r.k2 * r.eT - r.k0) - r.k2 * r.u1A * z + r.km1 * r.u1B * z ^ 2)
lemma u1R3_def (r : ReactionRates) (z : ℝ) :
    r.u1R3 z = r.u1B * (r.km1 + r.k2) + (r.u1A + r.u1B * z) * (-r.k1 * (r.u1A + r.u1B * z) -
      r.km1 * (r.u1A + r.u1B * z) * z + r.km1 * r.eT + r.k0) +
      (2 * r.u1A + 3 * r.u1B * z) *
        ((r.k2 * r.eT - r.k0) - r.k2 * r.u1A * z + r.km1 * r.u1B * z ^ 2) := by rfl

lemma u1_normal_identities (r : ReactionRates) (hk1 : r.k1 ≠ 0) (u : ℝ × ℝ) :
    (r.poincareU1Field u).2 =
      (r.k2 * r.eT - r.k0) * u.2 ^ 3 - r.k2 * r.u1A * u.2 ^ 4 + r.km1 * r.u1B * u.2 ^ 5 -
        r.u1W3 u * u.2 * (r.k1 + r.km1 * u.2) ∧
    r.u1W3FDeriv u (r.poincareU1Field u) =
      -r.k1 * r.u1W3 u + r.u1W3 u ^ 2 * r.u1R1 u.2 + r.u1W3 u * u.2 * r.u1R2 u.2 +
        u.2 ^ 4 * r.u1R3 u.2 := by
  unfold u1W3FDeriv u1W3 u1R1 u1R2 u1R3 u1B u1A
  constructor
  · simp only [poincareU1Field_snd]; field_simp [hk1]; ring
  · simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, poincareU1Field_fst, poincareU1Field_snd]
    field_simp [hk1]; ring

lemma u1_hw_bound (r : ReactionRates) (hk1 : 0 < r.k1) {M : ℝ} (u : ℝ × ℝ)
    (hz1 : |u.2| ≤ 1) (hR1 : |r.u1R1 u.2| ≤ M) (hR2 : |r.u1R2 u.2| ≤ M)
    (hR3 : |r.u1R3 u.2| ≤ M) {m : ℕ} (hm : m ≤ 2) :
    |r.u1W3FDeriv u (r.poincareU1Field u) + r.k1 * r.u1W3 u| ≤
      M * (|r.u1W3 u| + |u.2|) * |r.u1W3 u| + M * |u.2| ^ (m + 2) := by
  rw [(r.u1_normal_identities hk1.ne' u).2]
  have heq : -r.k1 * r.u1W3 u + r.u1W3 u ^ 2 * r.u1R1 u.2 + r.u1W3 u * u.2 * r.u1R2 u.2 +
      u.2 ^ 4 * r.u1R3 u.2 + r.k1 * r.u1W3 u =
      r.u1R1 u.2 * r.u1W3 u ^ 2 + r.u1R2 u.2 * (r.u1W3 u * u.2) + r.u1R3 u.2 * u.2 ^ 4 := by ring
  rw [heq]
  have h4 : |u.2| ^ 4 ≤ |u.2| ^ (m + 2) := pow_le_pow_of_le_one (abs_nonneg _) hz1 (by omega)
  have htri := abs_triple_le hR1 hR2 hR3
    (x := r.u1W3 u ^ 2) (y := r.u1W3 u * u.2) (z := u.2 ^ 4)
  simp only [abs_mul, abs_pow] at htri
  have hm4 : M * |u.2| ^ 4 ≤ M * |u.2| ^ (m + 2) :=
    mul_le_mul_of_nonneg_left h4 ((abs_nonneg (r.u1R3 u.2)).trans hR3)
  calc |r.u1R1 u.2 * r.u1W3 u ^ 2 + r.u1R2 u.2 * (r.u1W3 u * u.2) + r.u1R3 u.2 * u.2 ^ 4|
      ≤ M * |r.u1W3 u| ^ 2 + M * (|r.u1W3 u| * |u.2|) + M * |u.2| ^ 4 := htri
    _ ≤ M * (|r.u1W3 u| + |u.2|) * |r.u1W3 u| + M * |u.2| ^ (m + 2) := by nlinarith

lemma u1_lyap_bound (r : ReactionRates) (hk1 : 0 < r.k1) {μ : ℝ} (hμ : 0 < μ) {m : ℕ}
    (hm : m = 1 ∨ m = 2) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmatch : m = 1 ∧ s * (r.k2 * r.eT - r.k0) = -μ ∨
      m = 2 ∧ r.k2 * r.eT = r.k0 ∧ s * (r.k2 * r.u1A) = μ) :
    ∃ (κ r₀ : ℝ), 0 < κ ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ u : ℝ × ℝ, ‖u‖ ≤ r₀ →
      |r.u1W3 u * (r.u1W3FDeriv u (r.poincareU1Field u)) +
          κ * u.2 ^ m * (s * (r.poincareU1Field u).2) +
          (r.k1 * r.u1W3 u ^ 2 + κ * μ * u.2 ^ (2 * m + 2))| ≤
        (3 * r.k1 / 4) * r.u1W3 u ^ 2 + (κ * μ / 2) * u.2 ^ (2 * m + 2) := by
  obtain ⟨M, hM1, hM⟩ := exists_abs_le_on_unit (P := fun z ↦
    |r.u1R1 z| + |r.u1R2 z| + |r.u1R3 z| + |-r.k2 * r.u1A + r.km1 * r.u1B * z| +
      |r.km1 * r.u1B| + |r.k1 + r.km1 * z|) (by unfold u1R1 u1R2 u1R3; fun_prop)
  have hMb : ∀ z, |z| ≤ 1 → |r.u1R1 z| ≤ M ∧ |r.u1R2 z| ≤ M ∧ |r.u1R3 z| ≤ M ∧
      |-r.k2 * r.u1A + r.km1 * r.u1B * z| ≤ M ∧ |r.km1 * r.u1B| ≤ M ∧ |r.k1 + r.km1 * z| ≤ M :=
    fun z hz ↦ by
    have ht := (le_abs_self _).trans (hM z hz)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [abs_nonneg (r.u1R1 z), abs_nonneg (r.u1R2 z),
      abs_nonneg (r.u1R3 z), abs_nonneg (-r.k2 * r.u1A + r.km1 * r.u1B * z),
      abs_nonneg (r.km1 * r.u1B), abs_nonneg (r.k1 + r.km1 * z)]
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine normalForm_lyap_bound (m := m) hk1 hμ (w := r.u1W3)
    (dw := fun u ↦ r.u1W3FDeriv u (r.poincareU1Field u))
    (f2 := fun u ↦ s * (r.poincareU1Field u).2) (Cw := 1 + |r.eT| + |r.u1A| + |r.u1B|)
    (M := M) (L := M) (by positivity) hM1 (by positivity) r.abs_u1W3_le
    (fun u hz1 ↦ let ⟨h1, h2, h3, _⟩ := hMb u.2 hz1
      r.u1_hw_bound hk1 u hz1 h1 h2 h3 (by rcases hm with rfl | rfl <;> omega))
    fun u hz1 ↦ ?_
  obtain ⟨_, _, _, hS4, hS5, hLin⟩ := hMb u.2 hz1
  rw [(r.u1_normal_identities hk1.ne' u).1]
  rcases hmatch with ⟨rfl, hμs⟩ | ⟨rfl, hcr, hμs⟩
  · have heq : s * ((r.k2 * r.eT - r.k0) * u.2 ^ 3 - r.k2 * r.u1A * u.2 ^ 4 +
        r.km1 * r.u1B * u.2 ^ 5 - r.u1W3 u * u.2 * (r.k1 + r.km1 * u.2)) + μ * u.2 ^ 3 =
        (-s * (r.k1 + r.km1 * u.2)) * (r.u1W3 u * u.2) +
          (s * (-r.k2 * r.u1A + r.km1 * r.u1B * u.2)) * u.2 ^ 4 := by
      linear_combination u.2 ^ 3 * (by linarith : s * (r.k2 * r.eT - r.k0) + μ = 0)
    rw [heq]
    have htri := abs_pair_le (M := M) (a := -s * (r.k1 + r.km1 * u.2))
      (b := s * (-r.k2 * r.u1A + r.km1 * r.u1B * u.2))
      (x := r.u1W3 u * u.2) (y := u.2 ^ 4)
      (by rw [abs_mul, abs_neg, habs_s, one_mul]; exact hLin)
      (by rw [abs_mul, habs_s, one_mul]; exact hS4)
    simp only [abs_mul, abs_pow] at htri; refine htri.trans_eq (by ring)
  · have heq : s * ((r.k2 * r.eT - r.k0) * u.2 ^ 3 - r.k2 * r.u1A * u.2 ^ 4 +
        r.km1 * r.u1B * u.2 ^ 5 - r.u1W3 u * u.2 * (r.k1 + r.km1 * u.2)) + μ * u.2 ^ 4 =
        (-s * (r.k1 + r.km1 * u.2)) * (r.u1W3 u * u.2) + (s * (r.km1 * r.u1B)) * u.2 ^ 5 := by
      rw [hcr, sub_self, zero_mul, zero_sub]
      linear_combination u.2 ^ 4 * (by linarith : -(s * (r.k2 * r.u1A)) + μ = 0)
    rw [heq]
    have htri := abs_pair_le (M := M) (a := -s * (r.k1 + r.km1 * u.2))
      (b := s * (r.km1 * r.u1B)) (x := r.u1W3 u * u.2) (y := u.2 ^ 5)
      (by rw [abs_mul, abs_neg, habs_s, one_mul]; exact hLin)
      (by rw [abs_mul, habs_s, one_mul]; exact hS5)
    simp only [abs_mul, abs_pow] at htri; refine htri.trans_eq (by ring)

private lemma exists_u1_seed_on_w3 (r : ReactionRates) {δ : ℝ} (hδ : 0 < δ) (sgn : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∃ ε₀ > 0, let z := sgn * ε₀
      let u₀ : ℝ × ℝ := (r.eT * z - r.u1A * z ^ 2 - r.u1B * z ^ 3, z)
      ‖u₀‖ < δ ∧ r.u1W3 u₀ = 0 := by
  let C := |r.eT| + |r.u1A| + |r.u1B| + 1
  let ε₀ := min (min (δ / 2) 1) (δ / (2 * C))
  have hε₀ : 0 < ε₀ := lt_min (lt_min (half_pos hδ) one_pos) (div_pos hδ (by positivity))
  refine ⟨ε₀, hε₀, ?_, by unfold u1W3; dsimp only; ring⟩
  have habs_z : |sgn * ε₀| = ε₀ := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hε₀]
  have hz1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hz2 : ε₀ ^ 2 ≤ ε₀ := by nlinarith
  have hz3 : ε₀ ^ 3 ≤ ε₀ := by nlinarith
  have h1 : |r.eT * (sgn * ε₀) - r.u1A * (sgn * ε₀) ^ 2 - r.u1B * (sgn * ε₀) ^ 3| ≤ C * ε₀ := by
    have htri : |r.eT * (sgn * ε₀) - r.u1A * (sgn * ε₀) ^ 2 - r.u1B * (sgn * ε₀) ^ 3| ≤
        |r.eT| * ε₀ + |r.u1A| * ε₀ ^ 2 + |r.u1B| * ε₀ ^ 3 := by
      calc _ ≤ |r.eT * (sgn * ε₀) - r.u1A * (sgn * ε₀) ^ 2| + |r.u1B * (sgn * ε₀) ^ 3| :=
            abs_sub _ _
        _ ≤ |r.eT * (sgn * ε₀)| + |r.u1A * (sgn * ε₀) ^ 2| + |r.u1B * (sgn * ε₀) ^ 3| := by
            linarith [abs_sub (r.eT * (sgn * ε₀)) (r.u1A * (sgn * ε₀) ^ 2)]
        _ = _ := by simp [abs_mul, abs_pow, habs_z]
    have ha : |r.eT| * ε₀ + |r.u1A| * ε₀ ^ 2 + |r.u1B| * ε₀ ^ 3 ≤ C * ε₀ := by
      dsimp only [C]; nlinarith [abs_nonneg r.eT, abs_nonneg r.u1A, abs_nonneg r.u1B]
    exact htri.trans ha
  have hCε : C * ε₀ < δ := by
    have hpos : 0 < C := by positivity
    calc C * ε₀ ≤ C * (δ / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
      _ = δ / 2 := by field_simp [hpos.ne']
      _ < δ := half_lt_self hδ
  rw [Prod.norm_def]; simp only [Real.norm_eq_abs, habs_z]
  exact max_lt (h1.trans_lt hCε)
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ))

lemma u1_sphere_asymptoticallyStableOn {r : ReactionRates} (hk1 : 0 < r.k1)
    {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : m = 1 ∨ m = 2)
    (hmatch : m = 1 ∧ (r.k2 * r.eT - r.k0) = -μ ∨
      m = 2 ∧ r.k2 * r.eT = r.k0 ∧ (r.k2 * r.u1A) = μ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {S : Set (ℝ × ℝ)}
    (hX₀ : equatorP1 ∈ Ω) (hS : IsClosed S)
    (hsphere : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) → γ 0 ∈ Ω → ∀ t, γ t ∈ poincareSphere)
    (hS_inv : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) → γ 0 ∈ Ω →
      ∀ t ≥ 0, 0 < γ t 0 → projChartU1 (γ t) - (0, 0) ∈ S)
    (hz_nn : ∀ u ∈ S, Even (m + 1) ∨ 0 ≤ u.2) :
    IsSphereAsymptoticallyStableOn r.sphereField Ω equatorP1 := by
  obtain ⟨κ, r₀, hκ, hr₀, _, hb⟩ := r.u1_lyap_bound hk1 hμ hm (s := 1) (Or.inl rfl)
    (by rcases hmatch with ⟨rfl, h⟩ | ⟨rfl, hc, h⟩ <;> [exact Or.inl ⟨rfl, by linarith⟩;
      exact Or.inr ⟨rfl, hc, by linarith⟩])
  refine isSphereAsymptoticallyStableOn_of_chart_lyapunov (proj := projChartU1)
    (lift := liftChartU1) (coord := 0) (u₀ := (0, 0)) (S := S) (f := r.poincareU1Field)
    hX₀ ((r.sphereField_equator_equilibria_iff hk1.ne'
      equatorP1_mem_poincareSphere equatorP1_two).mpr (Or.inl rfl))
    liftChartU1_zero_eq_equatorP1 (by simp) contDiff_liftChartU1.continuous
    (fun _ ↦ continuousAt_projChartU1) (by ext <;> simp) (fun _ ↦ liftChartU1_projChartU1)
    hS hsphere hS_inv
    (fun hS hpos hγ t ht ↦
      ((r.hasDerivWithinAt_projChartU1_of_sphereField hS hpos hγ ht).sub_const
        (0, 0)).congr_deriv (by
          rw [show (0, 0) = (0 : ℝ × ℝ) from rfl, sub_zero]))
    (V := fun u ↦ (1 / 2) * r.u1W3 u ^ 2 + (κ / (m + 1 : ℝ)) * u.2 ^ (m + 1))
    (D := fun u ↦ (r.k1 / 4) * r.u1W3 u ^ 2 + (κ * μ / 2) * u.2 ^ (2 * m + 2))
    (by simp [u1W3]) (by have := r.continuous_u1W3; fun_prop)
    (fun u ↦ by simpa [Nat.cast_add] using r.hasFDerivAt_u1Lyap (1 / 2) (κ / (m + 1 : ℝ)) (m + 1) u)
    (by have := r.continuous_u1W3; fun_prop)
    (fun u ↦ add_nonneg (by positivity) (mul_nonneg (by positivity)
      (by rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; positivity)))
    hr₀
    (fun u huS hu _ ↦ r.u1Lyap_pos (by positivity) (by positivity) (Nat.succ_pos m) hu
      (hz_nn u huS))
    (fun u _ hu _ ↦ r.u1Lyap_pos (by positivity) (by positivity) (by omega) hu
      (Or.inl ⟨m + 1, by omega⟩))
    (fun u _ hu ↦ by
      have hbu := (abs_le.mp (hb u hu)).2
      have hdiv : κ / ((m : ℝ) + 1) * ((m : ℝ) + 1) = κ := div_mul_cancel₀ κ (by positivity)
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, one_mul] at hbu ⊢
      rw [hdiv]
      linarith [hbu])

lemma u1_chetaev_unstable {r : ReactionRates} (hk1 : 0 < r.k1)
    {μ : ℝ} (hμ : 0 < μ) {m : ℕ} (hm : m = 1 ∨ m = 2) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hmatch : m = 1 ∧ s * (r.k2 * r.eT - r.k0) = -μ ∨
      m = 2 ∧ r.k2 * r.eT = r.k0 ∧ s * (r.k2 * r.u1A) = μ)
    {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hseed_pos : 0 < -s * (sgn ^ (m + 1)))
    (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (hΩ_seed : ∀ z : ℝ, 0 < z →
      liftChartU1 (r.eT * (sgn * z) - r.u1A * (sgn * z) ^ 2 - r.u1B * (sgn * z) ^ 3,
        sgn * z) ∈ Ω)
    (hsphere : ∀ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, HasDerivAt γ (r.sphereField (γ t)) t) → γ 0 ∈ Ω → ∀ t, γ t ∈ poincareSphere) :
    ¬ ODE.IsLyapunovStable r.poincareU1Field (0, 0) ∧
      ¬ IsSphereStableOn r.sphereField Ω equatorP1 := by
  obtain ⟨κ, r₀, hκ, hr₀, _, hb⟩ := r.u1_lyap_bound hk1 hμ hm hs hmatch
  let W : ℝ × ℝ → ℝ := fun u ↦ (-1 / 2) * r.u1W3 u ^ 2 + (-s * κ / (m + 1 : ℝ)) * u.2 ^ (m + 1)
  let W' : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun u ↦
    (-r.u1W3 u) • r.u1W3FDeriv u + (-s * κ * u.2 ^ m) • ContinuousLinearMap.snd ℝ ℝ ℝ
  let D : ℝ × ℝ → ℝ := fun u ↦ (r.k1 / 4) * r.u1W3 u ^ 2 + (κ * μ / 2) * u.2 ^ (2 * m + 2)
  have hW0 : W 0 = 0 := by simp [W, u1W3]
  have hWcont : Continuous W := by dsimp only [W]; have := r.continuous_u1W3; fun_prop
  have hWd : ∀ u, HasFDerivAt W (W' u) u := fun u ↦
    (r.hasFDerivAt_u1Lyap (-1 / 2) (-s * κ / (m + 1 : ℝ)) (m + 1) u).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨v₁, v₂⟩ ↦ by
        have hcancel : (-s * κ / ((m : ℝ) + 1)) * ((m : ℝ) + 1) = -s * κ :=
          div_mul_cancel₀ _ (by positivity)
        simp only [W', add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [hcancel]; ring)
  have hDcont : Continuous D := by dsimp only [D]; have := r.continuous_u1W3; fun_prop
  have hDnn : ∀ u, 0 ≤ D u := fun u ↦ add_nonneg (by positivity) (mul_nonneg (by positivity)
    (by rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul]; positivity))
  have hDpos : ∀ u, u ≠ 0 → ‖u‖ ≤ r₀ → 0 < D u := fun u hu _ ↦
    r.u1Lyap_pos (by positivity) (by positivity) (by omega) hu (Or.inl ⟨m + 1, by omega⟩)
  have hinc : ∀ u, ‖u‖ ≤ r₀ → D u ≤ W' u (r.poincareU1Field u) := fun u hu ↦ by
    have hbu := (abs_le.mp (hb u hu)).2
    have hW' : W' u (r.poincareU1Field u) =
        -(r.u1W3 u * r.u1W3FDeriv u (r.poincareU1Field u) +
          κ * u.2 ^ m * (s * (r.poincareU1Field u).2)) := by
      simp only [W', add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]; ring
    rw [hW']; dsimp only [D]; linarith [hbu]
  refine ⟨not_isLyapunovStable_zero_of_chetaev r.locallyLipschitzOn_poincareU1Field
    hW0 hWcont hWd hDcont hDnn hr₀ hDpos hinc
    (fun δ hδ ↦ ?_),
    not_isSphereStableOn_of_chart_chetaev (proj := projChartU1) (lift := liftChartU1)
      (coord := 0) (by simp) liftChartU1_zero_eq_equatorP1 contDiff_liftChartU1.continuous
      (fun _ ↦ continuousAt_projChartU1) (by ext <;> simp) projChartU1_liftChartU1
      (fun Y₀ ↦ let ⟨γ, h0, hd, _, _⟩ := r.existsUnique_globalSolution_sphereField Y₀; ⟨γ, h0, hd⟩)
      hsphere (fun hS hpos hγ _ ht ↦ r.hasDerivWithinAt_projChartU1_of_sphereField hS hpos hγ ht)
      hW0 hWcont hWd hDcont hDnn hr₀ hDpos hinc
      (fun δ hδ ↦ ?_)⟩
  · obtain ⟨ε₀, hε₀, hlt, hw0⟩ := r.exists_u1_seed_on_w3 hδ sgn hsgn
    refine ⟨_, hlt, ?_⟩
    dsimp only [W]; rw [hw0, sq, mul_zero, mul_zero, zero_add, mul_pow]
    have hpos : 0 < (-s * sgn ^ (m + 1)) * κ / ((m : ℝ) + 1) * ε₀ ^ (m + 1) :=
      mul_pos (div_pos (mul_pos hseed_pos hκ) (by positivity)) (pow_pos hε₀ _)
    exact hpos.trans_eq (by ring)
  · obtain ⟨ε₀, hε₀, hlt, hw0⟩ := r.exists_u1_seed_on_w3 hδ sgn hsgn
    refine ⟨_, hlt, hΩ_seed ε₀ hε₀, ?_⟩
    dsimp only [W]; rw [hw0, sq, mul_zero, mul_zero, zero_add, mul_pow]
    have hpos : 0 < (-s * sgn ^ (m + 1)) * κ / ((m : ℝ) + 1) * ε₀ ^ (m + 1) :=
      mul_pos (div_pos (mul_pos hseed_pos hκ) (by positivity)) (pow_pos hε₀ _)
    exact hpos.trans_eq (by ring)

/-- For $k_1 > 0$, every forward trajectory of `poincareU1Field` starting at $(x_{20}, 0)$ with
$x_{20} > -1$ has the explicit global form
$x_2(t) = x_{20} e^{-k_1 t} / (1 + x_{20}(1 - e^{-k_1 t}))$, $x_3(t) = 0$, remaining on
$\{x_3 = 0,\; x_2 > -1\}$ and converging to $(0, 0)$ as $t \to +\infty$. -/
theorem poincareU1Field_equator_stable_manifold (r : ReactionRates) (hk1 : 0 < r.k1)
    {x₂₀ : ℝ} (hx₂₀ : -1 < x₂₀) :
    let α : ℝ → ℝ := fun t ↦
      x₂₀ * Real.exp (-r.k1 * t) / (1 + x₂₀ * (1 - Real.exp (-r.k1 * t)))
    ODE.IsGlobalForwardODESol r.poincareU1Field univ (x₂₀, 0) (fun t ↦ (α t, 0)) ∧
      (∀ t ≥ 0, -1 < α t) ∧ Tendsto (fun t ↦ (α t, (0 : ℝ))) atTop (𝓝 (0, 0)) ∧
      ∀ u : ℝ → ℝ × ℝ, ODE.IsGlobalForwardODESol r.poincareU1Field univ (x₂₀, 0) u →
        (∀ t ≥ 0, u t = (α t, 0)) ∧ Tendsto u atTop (𝓝 (0, 0)) := by
  intro α
  have hden_pos : ∀ t ≥ (0 : ℝ), 0 < 1 + x₂₀ * (1 - Real.exp (-r.k1 * t)) := fun t ht ↦ by
    have hexp_le : Real.exp (-r.k1 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk1.le) ht)
    rw [show 1 + x₂₀ * (1 - Real.exp (-r.k1 * t)) =
      (1 + x₂₀) * (1 - Real.exp (-r.k1 * t)) + Real.exp (-r.k1 * t) by ring]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (Real.exp_pos _)
  have hgt : ∀ t ≥ (0 : ℝ), -1 < α t := fun t ht ↦ by
    dsimp only [α]; rw [lt_div_iff₀ (hden_pos t ht)]; linarith
  have hd_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (α s, (0 : ℝ)))
      (r.poincareU1Field (α t, 0)) (Ici 0) t := fun t ht ↦ by
    have hd := hden_pos t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-r.k1 * s)) (-r.k1 * Real.exp (-r.k1 * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-r.k1)).exp
    have hden : HasDerivAt (fun s ↦ 1 + x₂₀ * (1 - Real.exp (-r.k1 * s)))
        (r.k1 * x₂₀ * Real.exp (-r.k1 * t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).add
        (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul x₂₀) using 1; ring
    have hα : HasDerivAt α ((r.poincareU1Field (α t, 0)).1) t := by
      refine ((hexp.const_mul x₂₀).div hden hd.ne').congr_deriv ?_
      dsimp only [α]
      simp only [poincareU1Field_fst, mul_zero, add_zero, sub_zero, zero_pow (by decide : 2 ≠ 0)]
      field_simp [hd.ne']
    exact (hα.prodMk (hasDerivAt_const t (0 : ℝ))).hasDerivWithinAt.congr_deriv
      (Prod.ext rfl (by simp))
  have hsol : ODE.IsGlobalForwardODESol r.poincareU1Field univ (x₂₀, 0) (fun t ↦ (α t, 0)) :=
    ODE.isGlobalForwardODESol_iff.mpr ⟨by simp [α], fun _ _ ↦ mem_univ _, hd_sol⟩
  have htend : Tendsto (fun t ↦ (α t, (0 : ℝ))) atTop (𝓝 (0, 0)) := by
    have hexp0 : Tendsto (fun t ↦ Real.exp (-r.k1 * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.const_mul_atTop hk1 tendsto_id)).congr fun t ↦ by simp
    have hα0 : Tendsto α atTop (𝓝 0) := by
      have hsub : Tendsto (fun t ↦ 1 + x₂₀ * (1 - Real.exp (-r.k1 * t)))
          atTop (𝓝 (1 + x₂₀)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := x₂₀)).mul
            ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0))
      have hnum : Tendsto (fun t ↦ x₂₀ * Real.exp (-r.k1 * t)) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := x₂₀)).mul hexp0
      have hq := hnum.div hsub (by linarith)
      rw [zero_div] at hq
      exact hq.congr (f₂ := α) fun _ ↦ rfl
    rw [nhds_prod_eq]; exact hα0.prodMk tendsto_const_nhds
  refine ⟨hsol, hgt, htend, fun u hu ↦ ?_⟩
  have heq := ODE.eqOn_Ici_of_locallyLipschitzOn r.locallyLipschitzOn_poincareU1Field hu hsol
  exact ⟨fun t ht ↦ heq ht, htend.congr'
    (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht ↦ (heq ht).symm)⟩

end ReactionRates

end Papers.arxiv_2101_05532
