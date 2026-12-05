module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Léonard Dekens, Florian Lavigne, "Front
   propagation of a sexual population with evolution of dispersion: a formal analysis",
   arXiv:2105.02523, https://arxiv.org/abs/2105.02523. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02523.AsymptoticODE
public import Papers.arxiv_2105_02523.SelfSimilar

/-!
# Resolution of the Self-Similar Asymptotic Limit Equation (`arXiv:2105.02523`)

Formalization of Section 4.3 (lines 559–726) and the Hopf–Cole ansatz reconstruction (lines 446,
723–726) of Léonard Dekens and Florian Lavigne, *Front propagation of a sexual population with
evolution of dispersion: a formal analysis* (`main.tex`):
logarithmic target $T_y = \log g(y, \cdot)$, 2D affine kernel of $L_y$, tangency–ODE equivalence,
cubic factorizations behind and ahead of $y_c$, singularity at $y = 0$, explicit dyadic corrector
series $u_1(y, \eta)$ with Taylor remainder, quadratic-in-$|J|$ bounds, local uniqueness, and
Hopf–Cole ansatz densities.

## Main declarations

* **Target & kernel** (`namespace Papers.arxiv_2105_02523`): `asymptoticLogTarget`,
  `differentiableAtSubmodule`, `dyadicMidpointDiffLinearMap`, `kerDyadicMidpointDiffLinearEquiv`,
  `finrank_ker_dyadicMidpointDiffLinearMap`.
* **Tangency–ODE**: `hasDerivAt_asymptoticPoly`, `deriv_asymptoticPoly_self`,
  `satisfiesFrontODESystemAt_iff_asymptoticPoly_tangency`,
  `satisfiesFrontODESystemAt_iff_asymptoticLogTarget_tangency`,
  `satisfiesFrontODESystemAt_of_eventually_satisfiesAsymptoticLimitEqAt`.
* **Cubics & positivity**: `asymptoticPoly_mul_eq_cubic`, `asymptoticPoly_asymptotic_mul_of_lt`,
  `aheadCubicCoeff`, `asymptoticPoly_asymptotic_mul_of_gt`,
  `one_lt_asymptoticPoly_asymptotic_mul_of_gt_iff`, `asymptoticPoly_asymptotic_pos`.
* **Singularity & corrector**: `not_satisfiesAsymptoticLimitEqAt_asymptotic_zero`,
  `tendsto_asymptoticPoly_asymptotic_nhdsNE_zero`, `asymptoticCorrector`, `aheadSeriesConst`,
  `two_pow_mul_asymptoticLogTarget_eq_integral`, `satisfiesAsymptoticLimitEqAt_asymptoticCorrector`,
  `exists_closedInterval_pos_and_dyadicMidpointSeries_bounds`,
  `eq_asymptoticCorrector_iff_on_scaledInterval`.
* **Hopf–Cole ansatz**: `hopfColeDensity_quadraticProfile_asymptotic_eq_leadingFrontApprox`,
  `hopfColeAnsatzDensity`, `exists_hopfColeAnsatzDensity_eq_behind`,
  `exists_hopfColeAnsatzDensity_eq_ahead`.

## Source correspondence

* `main.tex`: `` & $\dim \ker(L_y) = 2$ (563–580);
  `` ↔ `` (583–609, 638–639); $g(y, a(y) X) =
  1 - P_y(X)$ (638–679); ``, ``, Proposition 2 & limit solution
  (641–647, 681–722); `` to `` (446, 723–726).

## Formalization Notes

* **Erratum 1 extension (`main.tex:641–647, 720–722`)**: At $y = 0 \in \mathbb{R} \setminus
  \{y_c\}$, $a(0) = 0$ makes $\eta / a(0)$ singular, `asymptoticMeanTrait` is not differentiable
  (`not_satisfiesAsymptoticLimitEqAt_asymptotic_zero`), and $\lim_{y \to 0,\,y \neq 0} g(y, \eta)
  = -\infty$ for $\eta > 0$ (`tendsto_asymptoticPoly_asymptotic_nhdsNE_zero`). Repaired statements
  hold on $\mathbb{R} \setminus \{0, y_c\}$.
* **Algebraic typo (`main.tex:668–676`)**: line 668 includes $y^{4/3}$ in $\gamma$, lines 672–674
  duplicate $y^{4/3}$, and line 676 uses the $y$-independent constant $K_{a^+}^5 / (9\lambda^4)$
  (`aheadCubicCoeff`).
-/

public section

open Filter
open scoped Topology

namespace Papers.arxiv_2105_02523

/-! ### Private Helpers -/

private lemma rpow_pow_eq_pow {x p : ℝ} (m : ℕ) {n : ℕ} (hx : 0 ≤ x) (h : p * n = m) :
    (x ^ p) ^ n = x ^ m := by rw [← Real.rpow_natCast _ n, ← Real.rpow_mul hx, h, Real.rpow_natCast]
private lemma rpow_pow_eq_self {x p : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : p * n = 1) :
    (x ^ p) ^ n = x := by simpa using rpow_pow_eq_pow 1 hx (by simpa using h)
private lemma rpow_sq_eq {x p : ℝ} (hx : 0 ≤ x) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hx]; congr 1; ring
private lemma behind_cubic_decomp (X : ℝ) :
    1 - (6 / 25 : ℝ) * X * (X - 1) ^ 2 = 13 / 25 + (6 / 25 : ℝ) * (2 - X) * (X ^ 2 + 1) := by ring
private lemma abs_log_le_of_le_one {c z : ℝ} (hc : 0 < c) (hcz : c ≤ z) (hz1 : z ≤ 1) :
    |Real.log z| ≤ (1 - z) / c := by
  have hz : 0 < z := hc.trans_le hcz
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hinv; rw [abs_of_nonpos (Real.log_nonpos hz.le hz1)]
  exact (hinv.trans_eq (by field_simp [hz.ne'])).trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr hz1) hc hcz)
private lemma abs_log_le_of_one_le {z : ℝ} (hz1 : 1 ≤ z) : |Real.log z| ≤ z - 1 := by
  rw [abs_of_nonneg (Real.log_nonneg hz1)]; exact Real.log_le_sub_one_of_pos (by linarith)
private lemma scaledInterval_subset_of_le {s δ₁ δ₂ : ℝ} (hs : 0 < s) (hδ : δ₁ ≤ δ₂) :
    scaledInterval s δ₁ ⊆ scaledInterval s δ₂ := fun _ hη ↦ by
  rw [mem_scaledInterval_iff] at hη ⊢; exact ⟨by nlinarith, by nlinarith⟩
private lemma convex_scaledInterval (s δ : ℝ) : Convex ℝ (scaledInterval s δ) := by
  rw [scaledInterval_def]; exact convex_Ioo _ _
private lemma scaledInterval_mem_nhds {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    scaledInterval s δ ∈ 𝓝 s := by
  have h := self_mem_scaledInterval hs hδ
  rw [scaledInterval_def] at h ⊢; exact isOpen_Ioo.mem_nhds h
private lemma sub_sq_le_of_mem_scaledInterval {s δ η : ℝ} (hη : η ∈ scaledInterval s δ) :
    (η - s) ^ 2 ≤ s ^ 2 * δ ^ 2 := by
  rw [mem_scaledInterval_iff] at hη
  have habs : |η - s| ≤ s * δ := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ((sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) habs 2)).trans_eq (by ring)
private lemma div_mem_Ioo_two_of_mem_scaledInterval_one {s η : ℝ} (hs : 0 < s)
    (hη : η ∈ scaledInterval s 1) : 0 < η / s ∧ η / s < 2 := by
  rw [mem_scaledInterval_iff] at hη
  exact ⟨div_pos (by linarith) hs, (div_lt_iff₀ hs).mpr (by linarith)⟩
private lemma ne_of_mem_compl_pair {lam y : ℝ} (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    y ≠ 0 ∧ y ≠ frontConst lam := by
  simpa only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hy
private lemma tsum_abs_scaledInterval_le {a C δ η : ℝ} {T : ℝ → ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hδ : δ ≤ 1) (hT : ∀ t ∈ scaledInterval a 1, |T t| ≤ (C / a ^ 2) * (t - a) ^ 2)
    (hη : η ∈ scaledInterval a δ) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * T (a + (η - a) / (2 : ℝ) ^ k)|) ≤ (C / 2) * (2 * δ) ^ 2 :=
  (Real.tsum_abs_dyadicMidpointSeries_le_of_convex_of_abs_le_sq (convex_scaledInterval a 1)
    (self_mem_scaledInterval ha zero_lt_one) hT (scaledInterval_subset_of_le ha hδ hη)).trans
    ((mul_le_mul_of_nonneg_left (sub_sq_le_of_mem_scaledInterval hη)
      (by positivity)).trans_eq (by field_simp [ha.ne']))
private lemma rpow_mul_neg_cancel {t : ℝ} (ht : 0 < t) (p : ℝ) : t ^ p * t ^ (-p) = 1 := by
  rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
private lemma rpow_neg_mul_lt_iff {t p u v : ℝ} (ht : 0 < t) :
    t ^ (-p) * u < v ↔ u < t ^ p * v := by
  rw [← mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos ht p), ← mul_assoc, rpow_mul_neg_cancel ht,
    one_mul]
private lemma lt_rpow_neg_mul_iff {t p u v : ℝ} (ht : 0 < t) :
    u < t ^ (-p) * v ↔ t ^ p * u < v := by
  rw [← mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos ht p), ← mul_assoc, rpow_mul_neg_cancel ht,
    one_mul]

/-! ### 1. Logarithmic Target and 2D Kernel of the Dyadic Midpoint Operator -/

/-- Logarithmic target $T_y(\eta) = \log g(y, \eta)$ of the asymptotic limit equation. -/
noncomputable def asymptoticLogTarget (lam y_c : ℝ) (a b : ℝ → ℝ) (y η : ℝ) : ℝ :=
  Real.log (asymptoticPoly lam y_c a b y η)
theorem asymptoticLogTarget_def (lam y_c : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    asymptoticLogTarget lam y_c a b y η = Real.log (asymptoticPoly lam y_c a b y η) := by rfl

local notation "asymPoly(" lam ")" =>
  asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam)
local notation "asymTarget(" lam ")" =>
  asymptoticLogTarget lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam)

/-- Pointwise satisfaction of `SatisfiesAsymptoticLimitEqAt` forces `0 < asymptoticPoly`. -/
theorem asymptoticPoly_pos_of_satisfiesAsymptoticLimitEqAt {lam y_c : ℝ} {a b : ℝ → ℝ}
    {u₁ : ℝ → ℝ → ℝ} {y η : ℝ} (h : SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η) :
    0 < asymptoticPoly lam y_c a b y η :=
  ((satisfiesAsymptoticLimitEqAt_iff_asymptoticPoly lam y_c a b u₁ y η).mp h).2.2.symm ▸
    Real.exp_pos _

/-- Guarded logarithmic reformulation of `SatisfiesAsymptoticLimitEqAt` when `0 < g(y, η)`. -/
theorem satisfiesAsymptoticLimitEqAt_iff_dyadicMidpointOp_eq_asymptoticLogTarget {lam y_c : ℝ}
    {a b : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ} {y η : ℝ} (hg : 0 < asymptoticPoly lam y_c a b y η) :
    SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η ↔ DifferentiableAt ℝ a y ∧
      DifferentiableAt ℝ b y ∧
        Real.dyadicMidpointOp (a y) (u₁ y) η = asymptoticLogTarget lam y_c a b y η := by
  rw [satisfiesAsymptoticLimitEqAt_iff_asymptoticPoly, asymptoticLogTarget_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ by rw [h, Real.log_exp], fun h ↦ by rw [h, Real.exp_log hg]⟩

/-- The `ℝ`-submodule of functions `u : ℝ → ℝ` that are differentiable at `a₀ : ℝ`. -/
def differentiableAtSubmodule (a₀ : ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {u : ℝ → ℝ | DifferentiableAt ℝ u a₀}
  zero_mem' := differentiableAt_const 0
  add_mem' hu hv := hu.add hv
  smul_mem' c _ hu := hu.const_smul c
/-- Underlying carrier set of `differentiableAtSubmodule a₀`. -/
theorem coe_differentiableAtSubmodule (a₀ : ℝ) :
    (differentiableAtSubmodule a₀ : Set (ℝ → ℝ)) = {u : ℝ → ℝ | DifferentiableAt ℝ u a₀} := by rfl
@[simp, grind =] theorem mem_differentiableAtSubmodule_iff {a₀ : ℝ} {u : ℝ → ℝ} :
    u ∈ differentiableAtSubmodule a₀ ↔ DifferentiableAt ℝ u a₀ := by rfl

/-- Restriction of `Real.dyadicMidpointLinearMap a₀` to `differentiableAtSubmodule a₀`. -/
noncomputable def dyadicMidpointDiffLinearMap (a₀ : ℝ) :
    differentiableAtSubmodule a₀ →ₗ[ℝ] (ℝ → ℝ) :=
  (Real.dyadicMidpointLinearMap a₀).comp (differentiableAtSubmodule a₀).subtype
theorem dyadicMidpointDiffLinearMap_def (a₀ : ℝ) : dyadicMidpointDiffLinearMap a₀ =
    (Real.dyadicMidpointLinearMap a₀).comp (differentiableAtSubmodule a₀).subtype := by rfl
@[simp, grind =] theorem dyadicMidpointDiffLinearMap_apply (a₀ : ℝ)
    (u : differentiableAtSubmodule a₀) :
    dyadicMidpointDiffLinearMap a₀ u = Real.dyadicMidpointOp a₀ u.1 := by rfl
theorem mem_ker_dyadicMidpointDiffLinearMap_iff {a₀ : ℝ}
    {u : differentiableAtSubmodule a₀} : u ∈ LinearMap.ker (dyadicMidpointDiffLinearMap a₀) ↔
      ∀ η : ℝ, Real.dyadicMidpointOp a₀ u.1 η = 0 := by
  rw [LinearMap.mem_ker, dyadicMidpointDiffLinearMap_apply, funext_iff]; rfl

private lemma hasDerivAt_affine_centered (a₀ c₀ c₁ : ℝ) :
    HasDerivAt (fun η : ℝ ↦ c₀ + c₁ * (η - a₀)) c₁ a₀ :=
  ((hasDerivAt_const a₀ c₀).fun_add
    (((hasDerivAt_id' a₀).sub_const a₀).const_mul c₁)).congr_deriv (by ring)
private lemma dyadicMidpointOp_affine_centered (a₀ c₀ c₁ : ℝ) :
    Real.dyadicMidpointOp a₀ (fun t ↦ c₀ + c₁ * (t - a₀)) = 0 := by
  rw [show (fun t : ℝ ↦ c₀ + c₁ * (t - a₀)) = fun t ↦ (c₀ - c₁ * a₀) + c₁ * t by ext; ring]
  exact Real.dyadicMidpointOp_affine_fun a₀ (c₀ - c₁ * a₀) c₁

/-- Explicit `ℝ`-linear equivalence `ker(dyadicMidpointDiffLinearMap a₀) ≃ₗ[ℝ] ℝ × ℝ`. -/
noncomputable def kerDyadicMidpointDiffLinearEquiv (a₀ : ℝ) :
    LinearMap.ker (dyadicMidpointDiffLinearMap a₀) ≃ₗ[ℝ] ℝ × ℝ where
  toFun u := (u.1.1 a₀, deriv u.1.1 a₀)
  map_add' u v := Prod.ext rfl (deriv_add u.1.2 v.1.2)
  map_smul' c u := Prod.ext rfl (by simpa using deriv_const_smul c u.1.2)
  invFun p := ⟨⟨fun η ↦ p.1 + p.2 * (η - a₀),
      (hasDerivAt_affine_centered a₀ p.1 p.2).differentiableAt⟩, by
    rw [mem_ker_dyadicMidpointDiffLinearMap_iff]
    exact congrFun (dyadicMidpointOp_affine_centered a₀ p.1 p.2)⟩
  left_inv u := by
    ext η; exact (Real.eq_add_mul_sub_of_dyadicMidpointOp_eq_zero u.1.2.hasDerivAt
      (mem_ker_dyadicMidpointDiffLinearMap_iff.mp u.2) η).symm
  right_inv p := Prod.ext (by simp) (hasDerivAt_affine_centered a₀ p.1 p.2).deriv
@[simp, grind =] theorem kerDyadicMidpointDiffLinearEquiv_apply (a₀ : ℝ)
    (u : LinearMap.ker (dyadicMidpointDiffLinearMap a₀)) :
    kerDyadicMidpointDiffLinearEquiv a₀ u = (u.1.1 a₀, deriv u.1.1 a₀) := by rfl
@[simp, grind =] theorem kerDyadicMidpointDiffLinearEquiv_symm_apply (a₀ : ℝ) (p : ℝ × ℝ)
    (η : ℝ) : ((kerDyadicMidpointDiffLinearEquiv a₀).symm p).1.1 η = p.1 + p.2 * (η - a₀) := by rfl

/-- The differentiable kernel of the dyadic midpoint operator at `a₀` is finite-dimensional. -/
instance instModuleFiniteKerDyadicMidpointDiffLinearMap (a₀ : ℝ) :
    Module.Finite ℝ (LinearMap.ker (dyadicMidpointDiffLinearMap a₀)) :=
  Module.Finite.equiv (kerDyadicMidpointDiffLinearEquiv a₀).symm

/-- The differentiable kernel of the dyadic midpoint operator at `a₀` has `ℝ`-dimension `2`. -/
theorem finrank_ker_dyadicMidpointDiffLinearMap (a₀ : ℝ) :
    Module.finrank ℝ (LinearMap.ker (dyadicMidpointDiffLinearMap a₀)) = 2 := by
  rw [(kerDyadicMidpointDiffLinearEquiv a₀).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-! ### 2. Basepoint Tangency and Equivalence with the Front ODE System -/

/-- Evaluation of `asymptoticPoly` at the mean trait `η = a y`. -/
@[simp, grind =] theorem asymptoticPoly_self (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    asymptoticPoly lam y_c a b y (a y) = -b y + (5 / 4 : ℝ) * y * deriv b y -
      a y * (deriv b y) ^ 2 + if y < y_c then 1 else 0 := by
  rw [asymptoticPoly_def, asymptoticLHS_self]

private lemma asymptoticPoly_eq_fun (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    asymptoticPoly lam y_c a b y = fun t ↦
      (-b y - (t - a y) ^ 2 / (4 * lam ^ 2) +
        (5 / 4 : ℝ) * y * (deriv b y - deriv a y * ((t - a y) / (2 * lam ^ 2))) +
        (1 / 2 : ℝ) * t * ((t - a y) / (2 * lam ^ 2)) -
        t * (deriv b y - deriv a y * ((t - a y) / (2 * lam ^ 2))) ^ 2) +
        if y < y_c then 1 else 0 := by ext t; rw [asymptoticPoly_def, asymptoticLHS_def]

/-- For every fixed `y`, `asymptoticPoly lam y_c a b y` is smooth of arbitrary order `n` in `η`. -/
theorem contDiff_asymptoticPoly (n : WithTop ℕ∞) (lam y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    ContDiff ℝ n (asymptoticPoly lam y_c a b y) := by rw [asymptoticPoly_eq_fun]; fun_prop

/-- Explicit `η`-derivative of `asymptoticPoly lam y_c a b y` at every `η : ℝ`. -/
theorem hasDerivAt_asymptoticPoly (lam y_c : ℝ) (a b : ℝ → ℝ) (y η : ℝ) :
    HasDerivAt (asymptoticPoly lam y_c a b y)
      (-(η - a y) / (2 * lam ^ 2) - (5 / 4 : ℝ) * y * (deriv a y / (2 * lam ^ 2)) +
        (2 * η - a y) / (4 * lam ^ 2) -
        (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) ^ 2 +
        2 * η * (deriv b y - deriv a y * ((η - a y) / (2 * lam ^ 2))) *
          (deriv a y / (2 * lam ^ 2))) η := by
  rw [asymptoticPoly_eq_fun]
  have hsub := (hasDerivAt_id' η).sub_const (a y)
  have hdiv := hsub.div_const (2 * lam ^ 2)
  have hlin := (hdiv.const_mul (deriv a y)).const_sub (deriv b y)
  have ht1 := (hasDerivAt_const η (-b y)).fun_sub ((hsub.fun_pow 2).div_const (4 * lam ^ 2))
  refine ((((ht1.fun_add (hlin.const_mul ((5 / 4 : ℝ) * y))).fun_add
    (((hasDerivAt_id' η).const_mul (1 / 2 : ℝ)).fun_mul hdiv)).fun_sub
    ((hasDerivAt_id' η).fun_mul (hlin.fun_pow 2))).add_const _).congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, mul_one]; ring

/-- Explicit `η`-derivative of `asymptoticPoly` at `η = a y` for `lam ≠ 0`. -/
theorem deriv_asymptoticPoly_self {lam : ℝ} (hlam : lam ≠ 0) (y_c : ℝ) (a b : ℝ → ℝ) (y : ℝ) :
    deriv (asymptoticPoly lam y_c a b y) (a y) =
      (-(5 / 4 : ℝ) * y * deriv a y + (1 / 2 : ℝ) * a y - 2 * lam ^ 2 * (deriv b y) ^ 2 +
        2 * a y * deriv b y * deriv a y) / (2 * lam ^ 2) :=
  ((hasDerivAt_asymptoticPoly lam y_c a b y (a y)).congr_deriv (by field_simp [hlam]; ring)).deriv

/-- Equivalence between `SatisfiesFrontODESystemAt` and `g(y, a(y)) = 1 ∧ ∂_η g(y, a(y)) = 0`. -/
theorem satisfiesFrontODESystemAt_iff_asymptoticPoly_tangency {lam y_c : ℝ} (hlam : lam ≠ 0)
    {a b : ℝ → ℝ} {y : ℝ} : SatisfiesFrontODESystemAt lam y_c a b y ↔ DifferentiableAt ℝ a y ∧
      DifferentiableAt ℝ b y ∧ asymptoticPoly lam y_c a b y (a y) = 1 ∧
        deriv (asymptoticPoly lam y_c a b y) (a y) = 0 := by
  rw [satisfiesFrontODESystemAt_iff, asymptoticPoly_self, deriv_asymptoticPoly_self hlam,
    div_eq_zero_iff]; simp [mul_ne_zero two_ne_zero (pow_ne_zero 2 hlam)]

/-- Equivalence between `SatisfiesFrontODESystemAt` and `T_y(a(y)) = T_y'(a(y)) = 0` (`lam ≠ 0`). -/
theorem satisfiesFrontODESystemAt_iff_asymptoticLogTarget_tangency {lam y_c : ℝ} (hlam : lam ≠ 0)
    {a b : ℝ → ℝ} {y : ℝ} : SatisfiesFrontODESystemAt lam y_c a b y ↔ DifferentiableAt ℝ a y ∧
      DifferentiableAt ℝ b y ∧ 0 < asymptoticPoly lam y_c a b y (a y) ∧
        asymptoticLogTarget lam y_c a b y (a y) = 0 ∧
        deriv (asymptoticLogTarget lam y_c a b y) (a y) = 0 := by
  rw [satisfiesFrontODESystemAt_iff_asymptoticPoly_tangency hlam]
  have hdlog : ∀ (hgpos : 0 < asymptoticPoly lam y_c a b y (a y)),
      deriv (asymptoticLogTarget lam y_c a b y) (a y) =
        deriv (asymptoticPoly lam y_c a b y) (a y) / asymptoticPoly lam y_c a b y (a y) :=
    fun hgpos ↦ ((hasDerivAt_asymptoticPoly lam y_c a b y (a y)).deriv ▸
      ((hasDerivAt_asymptoticPoly lam y_c a b y (a y)).log hgpos.ne')).deriv
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨hg1, hdg0⟩ ↦ ?_, fun ⟨hgpos, hT0, hdT0⟩ ↦ ?_⟩
  · have hgpos : 0 < asymptoticPoly lam y_c a b y (a y) := hg1 ▸ zero_lt_one
    exact ⟨hgpos, by rw [asymptoticLogTarget_def, hg1, Real.log_one],
      by rw [hdlog hgpos, hdg0, zero_div]⟩
  · have hg1 : asymptoticPoly lam y_c a b y (a y) = 1 := by
      rw [asymptoticLogTarget_def] at hT0; rw [← Real.exp_log hgpos, hT0, Real.exp_zero]
    rw [hdlog hgpos, hg1, div_one] at hdT0; exact ⟨hg1, hdT0⟩

/-- Necessity of `SatisfiesFrontODESystemAt` from local differentiable solvability near `a y`. -/
theorem satisfiesFrontODESystemAt_of_eventually_satisfiesAsymptoticLimitEqAt {lam y_c : ℝ}
    {a b : ℝ → ℝ} {u₁ : ℝ → ℝ → ℝ} {y : ℝ} (hlam : lam ≠ 0) (hu₁ : DifferentiableAt ℝ (u₁ y) (a y))
    (hev : ∀ᶠ η in 𝓝 (a y), SatisfiesAsymptoticLimitEqAt lam y_c a b u₁ y η) :
    SatisfiesFrontODESystemAt lam y_c a b y := by
  have hat := hev.self_of_nhds
  obtain ⟨ha, hb, _⟩ := (satisfiesAsymptoticLimitEqAt_iff lam y_c a b u₁ y (a y)).mp hat
  have heq : asymptoticPoly lam y_c a b y =ᶠ[𝓝 (a y)]
      fun η ↦ Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η) := hev.mono fun η hη ↦
    ((satisfiesAsymptoticLimitEqAt_iff_asymptoticPoly lam y_c a b u₁ y η).mp hη).2.2
  have hd_rhs : HasDerivAt (fun η ↦ Real.exp (Real.dyadicMidpointOp (a y) (u₁ y) η)) 0 (a y) := by
    simpa only [mul_zero] using (Real.hasDerivAt_dyadicMidpointOp_self hu₁.hasDerivAt).exp
  rw [satisfiesFrontODESystemAt_iff_asymptoticPoly_tangency hlam]
  exact ⟨ha, hb, asymptoticPoly_self_eq_one_of_satisfiesAsymptoticLimitEqAt hat,
    heq.deriv_eq.trans hd_rhs.deriv⟩

/-! ### 3. Cubic Polynomial Factorization and Local Positivity -/

/-- Cubic factorization $g(y, a(y) X) = 1 - (X - 1)^2 (\gamma(y) X + (1 - g(y, 0)))$ (`lam ≠ 0`). -/
theorem asymptoticPoly_mul_eq_cubic {lam y_c : ℝ} (hlam : lam ≠ 0) {a b : ℝ → ℝ} {y : ℝ}
    (hode : SatisfiesFrontODESystemAt lam y_c a b y) (X : ℝ) :
    asymptoticPoly lam y_c a b y (a y * X) = 1 - (X - 1) ^ 2 *
      (((deriv a y) ^ 2 * (a y) ^ 3 / (4 * lam ^ 4)) * X +
        (1 - asymptoticPoly lam y_c a b y 0)) := by
  obtain ⟨_, _, heq1, heq2⟩ := (satisfiesFrontODESystemAt_iff lam y_c a b y).mp hode
  rw [asymptoticPoly_def, asymptoticPoly_def, asymptoticLHS_def, asymptoticLHS_def]
  set I : ℝ := if y < y_c then 1 else 0
  set v : ℝ := (lam ^ 2)⁻¹
  have hv : lam ^ 2 * v - 1 = 0 := sub_eq_zero.mpr (mul_inv_cancel₀ (pow_ne_zero 2 hlam))
  have h1 : -b y + (5 / 4 : ℝ) * y * deriv b y - a y * deriv b y ^ 2 + I - 1 = 0 := by linarith
  have hd2 : ∀ z : ℝ, z / (2 * lam ^ 2) = z * v / 2 := fun z ↦ by rw [div_eq_mul_inv, mul_inv]; ring
  have hd4 : ∀ z : ℝ, z / (4 * lam ^ 2) = z * v / 4 := fun z ↦ by rw [div_eq_mul_inv, mul_inv]; ring
  have hd44 : ∀ z : ℝ, z / (4 * lam ^ 4) = z * v ^ 2 / 4 := fun z ↦ by
    rw [div_eq_mul_inv, mul_inv, show lam ^ 4 = (lam ^ 2) ^ 2 by ring, inv_pow]; ring
  simp only [hd2, hd4, hd44]
  linear_combination (1 - (X - 1) ^ 2) * h1 + (a y * X * (X - 1) * v / 2) * heq2 +
    a y * X * (X - 1) * deriv b y ^ 2 * hv

/-- Exact cubic factorization $g(y, a(y) X) = 1 - \frac{6}{25} X (X - 1)^2$ behind $y_c$. -/
theorem asymptoticPoly_asymptotic_mul_of_lt {lam y : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (X : ℝ) :
    asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
        (asymptoticMeanTrait lam y * X) = 1 - (6 / 25 : ℝ) * X * (X - 1) ^ 2 := by
  have hy_mem : y ∈ ({0, frontConst lam}ᶜ : Set ℝ) := by simp [hy0, hy_lt.ne]
  rw [asymptoticPoly_mul_eq_cubic hlam.ne' (satisfiesFrontODESystemAt_asymptotic hlam hy_mem) X]
  have hda := (hasDerivAt_asymptoticMeanTrait_of_lt hy_lt hy0).deriv
  have hdb := (hasDerivAt_asymptoticPrefactor_of_lt hy_lt).deriv
  have ha5 : asymptoticMeanTrait lam y ^ 5 = 6 * lam ^ 4 * y ^ 2 := by
    rw [asymptoticMeanTrait_of_le hy_lt.le, mul_pow, mul_pow,
      rpow_pow_eq_pow 4 hlam.le (by norm_num), rpow_pow_eq_self (by norm_num) (by norm_num),
      rpow_pow_eq_self (sq_nonneg y) (by norm_num)]; ring
  have hgamma : deriv (asymptoticMeanTrait lam) y ^ 2 * asymptoticMeanTrait lam y ^ 3 /
      (4 * lam ^ 4) = 6 / 25 := by
    have hstep : (2 / (5 * y) * asymptoticMeanTrait lam y) ^ 2 * asymptoticMeanTrait lam y ^ 3 /
        (4 * lam ^ 4) = asymptoticMeanTrait lam y ^ 5 / (25 * lam ^ 4 * y ^ 2) := by
      field_simp [hy0, hlam.ne']; ring
    rw [hda, hstep, ha5]; field_simp [hy0, hlam.ne']
  have hg0 : asymPoly(lam) y 0 = 1 := by
    rw [asymptoticPoly_of_lt _ _ _ _ hy_lt, asymptoticLHS_def, asymptoticPrefactor_of_le hy_lt.le,
      hda, hdb]; field_simp [hy0, hlam.ne']; ring
  rw [hgamma, hg0]; ring

/-- Uniform lower bound $\frac{13}{25} \le g(y, a(y) X)$ behind the front for `X ≤ 2`. -/
theorem le_asymptoticPoly_asymptotic_mul_of_lt {lam y X : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (hX : X ≤ 2) :
    13 / 25 ≤ asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y (asymptoticMeanTrait lam y * X) := by
  rw [asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 X, behind_cubic_decomp]
  linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6 / 25) (sub_nonneg.mpr hX))
    (by positivity : 0 ≤ X ^ 2 + 1)]

/-- Strict lower bound $\frac{13}{25} < g(y, a(y) X)$ behind the front for `X < 2`. -/
theorem lt_asymptoticPoly_asymptotic_mul_of_lt {lam y X : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (hX : X < 2) :
    13 / 25 < asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y (asymptoticMeanTrait lam y * X) := by
  rw [asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 X, behind_cubic_decomp]
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 6 / 25) (sub_pos.mpr hX))
    (by positivity : 0 < X ^ 2 + 1)]

/-- Upper bound $g(y, a(y) X) \le 1$ behind the front for `0 ≤ X`. -/
theorem asymptoticPoly_asymptotic_mul_le_one_of_lt {lam y X : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (hX : 0 ≤ X) :
    asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y * X) ≤ 1 := by
  rw [asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 X]
  linarith [show 0 ≤ (6 / 25 : ℝ) * X * (X - 1) ^ 2 by positivity]

/-- Strict positivity of `asymptoticPoly` on `scaledInterval (a y) 1` behind the front. -/
theorem asymptoticPoly_asymptotic_pos_of_lt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    0 < asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η := by
  have ha := asymptoticMeanTrait_pos hlam hy0
  have hlt := lt_asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0
    (div_mem_Ioo_two_of_mem_scaledInterval_one ha hη).2
  rw [mul_div_cancel₀ η ha.ne'] at hlt; linarith

/-- Evaluation $g(y, 3 a(y)) = -\frac{47}{25} < 0$ behind the front. -/
theorem asymptoticPoly_asymptotic_three_mul_of_lt {lam y : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) :
    asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (3 * asymptoticMeanTrait lam y) = -47 / 25 := by
  rw [mul_comm 3, asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 3]; norm_num

/-- Ahead-of-front cubic coefficient $\gamma_Q(\lambda) = (3\lambda^2 / 2)^{2/3} / (6\lambda^2)$. -/
noncomputable def aheadCubicCoeff (lam : ℝ) : ℝ :=
  (3 * lam ^ 2 / 2) ^ ((2 : ℝ) / 3) / (6 * lam ^ 2)
theorem aheadCubicCoeff_def (lam : ℝ) :
    aheadCubicCoeff lam = (3 * lam ^ 2 / 2) ^ ((2 : ℝ) / 3) / (6 * lam ^ 2) := by rfl
@[simp, grind =] theorem aheadCubicCoeff_zero : aheadCubicCoeff 0 = 0 := by
  simp [aheadCubicCoeff_def]

/-- Strict positivity of `aheadCubicCoeff lam` for `0 < lam`. -/
theorem aheadCubicCoeff_pos {lam : ℝ} (hlam : 0 < lam) : 0 < aheadCubicCoeff lam := by
  rw [aheadCubicCoeff_def]; positivity

/-- Identity $\gamma_Q(\lambda) = ((3\lambda^2 / 2)^{1/3})^5 / (9\lambda^4)$. -/
theorem aheadCubicCoeff_eq (lam : ℝ) :
    aheadCubicCoeff lam = ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3)) ^ 5 / (9 * lam ^ 4) := by
  by_cases hlam : lam = 0
  · simp [hlam]
  · rw [aheadCubicCoeff_def, show ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3)) ^ 5 =
      ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3)) ^ 2 * ((3 * lam ^ 2 / 2) ^ ((1 : ℝ) / 3)) ^ 3 by ring,
      rpow_sq_eq (by positivity), rpow_pow_eq_self (by positivity) (by norm_num)]
    norm_num; field_simp [hlam]; ring

private lemma two_thirds_mul_prefactor_coeff_eq_aheadCubicCoeff {lam : ℝ} (hlam : 0 < lam) :
    (2 / 3 : ℝ) * (3 / (16 * lam)) ^ ((2 : ℝ) / 3) = aheadCubicCoeff lam := by
  refine (pow_left_inj₀ (by positivity) (aheadCubicCoeff_pos hlam).le (by decide : 3 ≠ 0)).mp ?_
  have hlhs : ((2 / 3 : ℝ) * (3 / (16 * lam)) ^ ((2 : ℝ) / 3)) ^ 3 =
      (2 / 3 : ℝ) ^ 3 * (3 / (16 * lam)) ^ 2 := by
    rw [mul_pow, rpow_pow_eq_pow 2 (by positivity) (by norm_num)]
  have hrhs : (aheadCubicCoeff lam) ^ 3 = (3 * lam ^ 2 / 2) ^ 2 / (6 * lam ^ 2) ^ 3 := by
    rw [aheadCubicCoeff_def, div_pow, rpow_pow_eq_pow 2 (by positivity) (by norm_num)]
  rw [hlhs, hrhs]; field_simp [hlam.ne']; ring

/-- Factorization $g(y, a(y) X) = 1 - \gamma_Q(\lambda)\,y^{4/3} (X - 1)^2 (X - 2)$ (`y > y_c`). -/
theorem asymptoticPoly_asymptotic_mul_of_gt {lam y : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (X : ℝ) :
    asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y * X) =
      1 - aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * (X - 1) ^ 2 * (X - 2) := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  have hy_mem : y ∈ ({0, frontConst lam}ᶜ : Set ℝ) := by simp [hy_pos.ne', hy_gt.ne']
  rw [asymptoticPoly_mul_eq_cubic hlam.ne' (satisfiesFrontODESystemAt_asymptotic hlam hy_mem) X]
  have hda := (hasDerivAt_asymptoticMeanTrait_of_gt hy_gt).deriv
  have hdb := (hasDerivAt_asymptoticPrefactor_of_gt hy_gt).deriv
  have hy_pow5 : (y ^ ((2 : ℝ) / 3)) ^ 5 = y ^ ((4 : ℝ) / 3) * y ^ 2 := by
    rw [← Real.rpow_natCast _ 5, ← Real.rpow_mul hy_pos.le, ← Real.rpow_natCast y 2,
      ← Real.rpow_add hy_pos]; norm_num
  have ha_sq : asymptoticMeanTrait lam y ^ 2 =
      (3 * lam ^ 2 / 2) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) := by
    rw [asymptoticMeanTrait_eq_rpow_of_gt hy_gt, mul_pow, rpow_sq_eq (by positivity),
      rpow_sq_eq hy_pos.le]; norm_num
  have hgamma : deriv (asymptoticMeanTrait lam) y ^ 2 * asymptoticMeanTrait lam y ^ 3 /
      (4 * lam ^ 4) = aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) := by
    have hstep : (2 / (3 * y) * asymptoticMeanTrait lam y) ^ 2 * asymptoticMeanTrait lam y ^ 3 /
        (4 * lam ^ 4) = asymptoticMeanTrait lam y ^ 5 / (9 * lam ^ 4 * y ^ 2) := by
      field_simp [hy_pos.ne', hlam.ne']; ring
    rw [hda, aheadCubicCoeff_eq, hstep, asymptoticMeanTrait_eq_rpow_of_gt hy_gt, mul_pow, hy_pow5]
    field_simp [hy_pos.ne', hlam.ne']
  have h0 : 1 - asymPoly(lam) y 0 = -((2 / 3 : ℝ) * (asymptoticPrefactor lam y + 1)) -
      asymptoticMeanTrait lam y ^ 2 / (6 * lam ^ 2) := by
    rw [asymptoticPoly_of_gt _ _ _ _ hy_gt, asymptoticLHS_def, hda, hdb]
    field_simp [hy_pos.ne', hlam.ne']; ring
  have h1mg0 : 1 - asymPoly(lam) y 0 = -2 * aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) := by
    rw [h0, asymptoticPrefactor_of_gt hy_gt, sub_add_cancel, ← mul_assoc,
      two_thirds_mul_prefactor_coeff_eq_aheadCubicCoeff hlam, ha_sq, aheadCubicCoeff_def]; ring
  rw [hgamma, h1mg0]; ring

/-- Ahead of the front (`frontConst lam < y`), `1 ≤ g(y, a(y) X)` for `X ≤ 2`. -/
theorem one_le_asymptoticPoly_asymptotic_mul_of_gt {lam y X : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (hX : X ≤ 2) :
    1 ≤ asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y (asymptoticMeanTrait lam y * X) := by
  have hc_pos : 0 < aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) :=
    mul_pos (aheadCubicCoeff_pos hlam) (Real.rpow_pos_of_pos ((frontConst_pos hlam).trans hy_gt) _)
  rw [asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt X]
  linarith [mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * (X - 1) ^ 2)
    (sub_nonpos.mpr hX)]

/-- Ahead of the front (`frontConst lam < y`), `1 < g(y, a(y) X)` iff `X < 2 ∧ X ≠ 1`. -/
theorem one_lt_asymptoticPoly_asymptotic_mul_of_gt_iff {lam y X : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) :
    1 < asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y (asymptoticMeanTrait lam y * X) ↔
      X < 2 ∧ X ≠ 1 := by
  have hc_pos : 0 < aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) :=
    mul_pos (aheadCubicCoeff_pos hlam) (Real.rpow_pos_of_pos ((frontConst_pos hlam).trans hy_gt) _)
  rw [asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt X,
    show (1 < 1 - aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * (X - 1) ^ 2 * (X - 2)) ↔
      0 < aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * ((X - 1) ^ 2 * (2 - X))
      from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩, mul_pos_iff_of_pos_left hc_pos]
  refine ⟨fun hprod ↦ ?_, fun ⟨hX2, hne1⟩ ↦
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)) (sub_pos.mpr hX2)⟩
  have hne1 : X ≠ 1 := by rintro rfl; simp at hprod
  exact ⟨sub_pos.mp ((mul_pos_iff_of_pos_left
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne1))).mp hprod), hne1⟩

/-- Strict positivity of `asymptoticPoly` on `scaledInterval (a y) 1` ahead of the front. -/
theorem asymptoticPoly_asymptotic_pos_of_gt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    0 < asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η := by
  have ha := asymptoticMeanTrait_pos hlam ((frontConst_pos hlam).trans hy_gt).ne'
  have hle := one_le_asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt
    (div_mem_Ioo_two_of_mem_scaledInterval_one ha hη).2.le
  rw [mul_div_cancel₀ η ha.ne'] at hle; linarith

/-- Large-`η` negativity witness ahead of the front (`frontConst lam < y`, `0 < lam`). -/
theorem exists_asymptoticPoly_asymptotic_neg_of_gt {lam y : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) : ∃ η > 0, asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η < 0 := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  have ha := asymptoticMeanTrait_pos hlam hy_pos.ne'
  set C : ℝ := aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3)
  have hC : 0 < C := mul_pos (aheadCubicCoeff_pos hlam) (Real.rpow_pos_of_pos hy_pos _)
  set X : ℝ := 2 + 2 / C
  have hX_gt2 : 2 < X := by dsimp [X]; linarith [div_pos zero_lt_two hC]
  refine ⟨asymptoticMeanTrait lam y * X, mul_pos ha (by linarith), ?_⟩
  rw [asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt X]
  have hprod : C * (X - 2) = 2 := by dsimp [X]; field_simp [hC.ne']; ring
  have hge : 2 ≤ C * (X - 1) ^ 2 * (X - 2) := (by nlinarith : (2 : ℝ) ≤ 2 * (X - 1) ^ 2).trans_eq
    (by linear_combination -(X - 1) ^ 2 * hprod)
  change 1 - C * (X - 1) ^ 2 * (X - 2) < 0; linarith

/-- Unified strict positivity of `asymptoticPoly` on `scaledInterval (a y) 1` (`y ∉ {0, y_c}`). -/
theorem asymptoticPoly_asymptotic_pos {lam y η : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ))
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    0 < asymptoticPoly lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η := by
  rcases ne_of_mem_compl_pair hy with ⟨hy0, hyc⟩
  exact (lt_or_gt_of_ne hyc).elim (fun hlt ↦ asymptoticPoly_asymptotic_pos_of_lt hlam hlt hy0 hη)
    (fun hgt ↦ asymptoticPoly_asymptotic_pos_of_gt hlam hgt hη)

/-- Negativity witness and non-solvability at large `η > 0` for every `y ∈ ℝ \ {0, y_c}`. -/
theorem exists_neg_asymptoticPoly_and_not_satisfiesAsymptoticLimitEqAt {lam y : ℝ}
    (hlam : 0 < lam) (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    ∃ η > 0, asymptoticPoly lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η < 0 ∧
      ∀ u₁ : ℝ → ℝ → ℝ, ¬ SatisfiesAsymptoticLimitEqAt lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) u₁ y η := by
  rcases ne_of_mem_compl_pair hy with ⟨hy0, hyc⟩
  obtain ⟨η, hη_pos, hneg⟩ : ∃ η > 0, asymPoly(lam) y η < 0 := (lt_or_gt_of_ne hyc).elim
    (fun hlt ↦ ⟨3 * asymptoticMeanTrait lam y,
      mul_pos (by norm_num) (asymptoticMeanTrait_pos hlam hy0), by
        rw [asymptoticPoly_asymptotic_three_mul_of_lt hlam hlt hy0]; norm_num⟩)
    (exists_asymptoticPoly_asymptotic_neg_of_gt hlam)
  exact ⟨η, hη_pos, hneg, fun _ hsol ↦ by
    linarith [asymptoticPoly_pos_of_satisfiesAsymptoticLimitEqAt hsol]⟩

/-! ### 4. Singularity at $y = 0$, Explicit Corrector Series, and Quantitative Bounds -/

/-- Singularity obstruction at `y = 0 ∈ ℝ \ {y_c}` from non-differentiability of `a` at `0`. -/
theorem not_satisfiesAsymptoticLimitEqAt_asymptotic_zero {lam : ℝ} (hlam : 0 < lam)
    (u₁ : ℝ → ℝ → ℝ) (η : ℝ) : ¬ SatisfiesAsymptoticLimitEqAt lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) u₁ 0 η := fun hsol ↦
  not_differentiableAt_asymptoticMeanTrait_zero hlam
    ((satisfiesAsymptoticLimitEqAt_iff _ _ _ _ _ _ _).mp hsol).1

/-- Geometric divergence `g(y, η) → -∞` along `𝓝[≠] 0` for `0 < lam` and fixed `η > 0`. -/
theorem tendsto_asymptoticPoly_asymptotic_nhdsNE_zero {lam η : ℝ} (hlam : 0 < lam) (hη : 0 < η) :
    Tendsto (fun y ↦ asymptoticPoly lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η) (𝓝[≠] 0) atBot := by
  have ha_cont : Tendsto (asymptoticMeanTrait lam) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [asymptoticMeanTrait_zero_right] using
      ((continuous_asymptoticMeanTrait hlam.le).continuousAt (x := 0)).tendsto.mono_left
        nhdsWithin_le_nhds
  have ha_pos : Tendsto (asymptoticMeanTrait lam) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_cont
      (eventually_mem_nhdsWithin.mono fun _ hy0 ↦ asymptoticMeanTrait_pos hlam hy0)
  have hX_top : Tendsto (fun y ↦ η / asymptoticMeanTrait lam y) (𝓝[≠] 0) atTop :=
    (Tendsto.const_mul_atTop hη (tendsto_inv_nhdsGT_zero.comp ha_pos)).congr fun _ ↦ by
      simp [div_eq_mul_inv]
  have hle : (fun X : ℝ ↦ 1 - (6 / 25 : ℝ) * X * (X - 1) ^ 2) ≤ᶠ[atTop]
      (fun X : ℝ ↦ 1 - (6 / 25 : ℝ) * X) :=
    (eventually_ge_atTop (2 : ℝ)).mono fun X hX ↦ by nlinarith [show 1 ≤ (X - 1) ^ 2 by nlinarith]
  have hlin : Tendsto (fun X : ℝ ↦ 1 - (6 / 25 : ℝ) * X) atTop atBot :=
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 6 / 25) tendsto_id))).congr
      fun X ↦ by dsimp; ring
  refine ((tendsto_atBot_mono' atTop hle hlin).comp hX_top).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (frontConst_pos hlam)),
    eventually_mem_nhdsWithin] with y hy_lt hy0
  dsimp only [Function.comp_def]
  rw [← asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 (η / asymptoticMeanTrait lam y),
    mul_div_cancel₀ η (asymptoticMeanTrait_pos hlam hy0).ne']

/-- First-order corrector $u_1(y, \eta) = \sum_{k=0}^\infty 2^k T_y(a(y) + (\eta - a(y)) / 2^k)$. -/
noncomputable def asymptoticCorrector (lam y η : ℝ) : ℝ :=
  Real.dyadicMidpointSeries (asymptoticMeanTrait lam y)
    (asymptoticLogTarget lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y) η
theorem asymptoticCorrector_def (lam y η : ℝ) : asymptoticCorrector lam y η =
    Real.dyadicMidpointSeries (asymptoticMeanTrait lam y)
      (asymptoticLogTarget lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y) η := by rfl

/-- Smoothness of `asymptoticLogTarget` on `scaledInterval (a y) 1` for `y ∈ ℝ \ {0, y_c}`. -/
theorem contDiffOn_asymptoticLogTarget_asymptotic (n : WithTop ℕ∞) {lam y : ℝ}
    (hlam : 0 < lam) (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    ContDiffOn ℝ n (asymptoticLogTarget lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y)
      (scaledInterval (asymptoticMeanTrait lam y) 1) := by
  rw [funext (asymptoticLogTarget_def _ _ _ _ y)]
  exact ((contDiff_asymptoticPoly n lam _ _ _ y).contDiffOn).log fun _ hη ↦
    (asymptoticPoly_asymptotic_pos hlam hy hη).ne'

/-- Rescaled second-derivative integral identity for the `k`-th dyadic summand of `u₁`. -/
theorem two_pow_mul_asymptoticLogTarget_eq_integral {lam y η : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ))
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) (k : ℕ) :
    (2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
        (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k) =
      ∫ s in (0 : ℝ)..(η - asymptoticMeanTrait lam y),
        iteratedDeriv 2 (asymptoticLogTarget lam (frontConst lam)
          (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y)
          (asymptoticMeanTrait lam y + s / (2 : ℝ) ^ k) *
          ((η - asymptoticMeanTrait lam y - s) / (2 : ℝ) ^ k) := by
  have ha_mem := self_mem_scaledInterval
    (asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1) zero_lt_one
  have htang := (satisfiesFrontODESystemAt_iff_asymptoticLogTarget_tangency hlam.ne').mp
    (satisfiesFrontODESystemAt_asymptotic hlam hy)
  have hcd := contDiffOn_asymptoticLogTarget_asymptotic 2 hlam hy
  rw [scaledInterval_def] at ha_mem hη hcd
  exact Real.two_pow_mul_eq_integral_iteratedDeriv_two ha_mem hcd htang.2.2.2.1 htang.2.2.2.2 hη k

private lemma div_sub_one_sq {a η : ℝ} (ha : a ≠ 0) : (η / a - 1) ^ 2 = (η - a) ^ 2 / a ^ 2 := by
  field_simp [ha]

/-- Quadratic bound $|T_y(\eta)| \le \frac{12}{13\,a(y)^2} (\eta - a(y))^2$ behind the front. -/
theorem abs_asymptoticLogTarget_asymptotic_le_of_lt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    |asymptoticLogTarget lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam)
        y η| ≤ (12 / 13 / asymptoticMeanTrait lam y ^ 2) * (η - asymptoticMeanTrait lam y) ^ 2 := by
  have ha := asymptoticMeanTrait_pos hlam hy0
  set X : ℝ := η / asymptoticMeanTrait lam y
  obtain ⟨hX0, hX2⟩ := div_mem_Ioo_two_of_mem_scaledInterval_one ha hη
  have hmul : asymptoticMeanTrait lam y * X = η := mul_div_cancel₀ η ha.ne'
  have hlo := le_asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 hX2.le
  have hhi := asymptoticPoly_asymptotic_mul_le_one_of_lt hlam hy_lt hy0 hX0.le
  rw [hmul] at hlo hhi; rw [asymptoticLogTarget_def]
  have hlog : |Real.log (asymPoly(lam) y η)| ≤ (6 / 13 : ℝ) * X * (X - 1) ^ 2 :=
    (abs_log_le_of_le_one (by norm_num : (0 : ℝ) < 13 / 25) hlo hhi).trans_eq (by
      rw [← hmul, asymptoticPoly_asymptotic_mul_of_lt hlam hy_lt hy0 X]; ring)
  exact hlog.trans ((by nlinarith [sq_nonneg (X - 1)] : (6 / 13 : ℝ) * X * (X - 1) ^ 2 ≤
    (6 / 13 : ℝ) * 2 * (X - 1) ^ 2).trans_eq (by rw [div_sub_one_sq ha.ne']; ring))

/-- Bound $|T_y(\eta)| \le (2 \gamma_Q(\lambda) y^{4/3} / a(y)^2) (\eta - a(y))^2$ (`y > y_c`). -/
theorem abs_asymptoticLogTarget_asymptotic_le_of_gt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    |asymptoticLogTarget lam (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam)
        y η| ≤ (2 * aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) / asymptoticMeanTrait lam y ^ 2) *
        (η - asymptoticMeanTrait lam y) ^ 2 := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  have ha := asymptoticMeanTrait_pos hlam hy_pos.ne'
  have hc_pos : 0 < aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) :=
    mul_pos (aheadCubicCoeff_pos hlam) (Real.rpow_pos_of_pos hy_pos _)
  set X : ℝ := η / asymptoticMeanTrait lam y
  obtain ⟨hX0, hX2⟩ := div_mem_Ioo_two_of_mem_scaledInterval_one ha hη
  have hmul : asymptoticMeanTrait lam y * X = η := mul_div_cancel₀ η ha.ne'
  have h1le := one_le_asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt hX2.le
  rw [hmul] at h1le; rw [asymptoticLogTarget_def]
  have hlog : |Real.log (asymPoly(lam) y η)| ≤
      aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * (X - 1) ^ 2 * (2 - X) :=
    (abs_log_le_of_one_le h1le).trans_eq (by
      rw [← hmul, asymptoticPoly_asymptotic_mul_of_gt hlam hy_gt X]; ring)
  exact hlog.trans ((mul_le_mul_of_nonneg_left (by linarith : 2 - X ≤ 2)
    (by positivity : 0 ≤ aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) * (X - 1) ^ 2)).trans_eq
    (by rw [div_sub_one_sq ha.ne']; ring))

private lemma exists_quad_bound_asymptoticLogTarget {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    ∃ M : ℝ, ∀ η ∈ scaledInterval (asymptoticMeanTrait lam y) 1,
      |asymTarget(lam) y η| ≤ M * (η - asymptoticMeanTrait lam y) ^ 2 := by
  rcases ne_of_mem_compl_pair hy with ⟨hy0, hyc⟩
  exact (lt_or_gt_of_ne hyc).elim
    (fun hlt ↦ ⟨12 / 13 / asymptoticMeanTrait lam y ^ 2,
      fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_lt hlam hlt hy0 h⟩)
    (fun hgt ↦ ⟨2 * aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3) / asymptoticMeanTrait lam y ^ 2,
      fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_gt hlam hgt h⟩)

private lemma abs_asymptoticCorrector_le_tsum {lam y η : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ))
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    |asymptoticCorrector lam y η| ≤ ∑' k : ℕ, |(2 : ℝ) ^ k * asymTarget(lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)| := by
  obtain ⟨M, hM⟩ := exists_quad_bound_asymptoticLogTarget hlam hy
  rw [asymptoticCorrector_def]
  exact Real.abs_dyadicMidpointSeries_le_tsum_abs_of_convex_of_abs_le_sq (convex_scaledInterval _ 1)
    (self_mem_scaledInterval (asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1)
      zero_lt_one) hM hη

/-- Absolute summability of the dyadic corrector series behind `frontConst lam` (`y ≠ 0`). -/
theorem summable_abs_dyadicMidpointSeries_asymptotic_of_lt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) :=
  Real.summable_abs_dyadicMidpointSeries_of_convex_of_abs_le_sq (convex_scaledInterval _ 1)
    (self_mem_scaledInterval (asymptoticMeanTrait_pos hlam hy0) zero_lt_one)
    (fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_lt hlam hy_lt hy0 h) hη

/-- Uniform series bound $\sum_k |2^k T_y(\eta_k)| \le \frac{6}{13} (2\delta)^2$ behind $y_c$. -/
theorem tsum_abs_dyadicMidpointSeries_asymptotic_le_of_lt {lam y δ η : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (hδ : δ ≤ 1)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) δ) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ≤
      (6 / 13 : ℝ) * (2 * δ) ^ 2 := by
  simpa only [show (12 / 13 : ℝ) / 2 = 6 / 13 by norm_num] using
    tsum_abs_scaledInterval_le (C := 12 / 13) (asymptoticMeanTrait_pos hlam hy0) (by norm_num) hδ
      (fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_lt hlam hy_lt hy0 h) hη

/-- Uniform pointwise bound $|u_1(y, \eta)| \le \frac{6}{13} (2\delta)^2$ behind the front. -/
theorem abs_asymptoticCorrector_le_of_lt {lam y δ η : ℝ} (hlam : 0 < lam)
    (hy_lt : y < frontConst lam) (hy0 : y ≠ 0) (hδ : δ ≤ 1)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) δ) :
    |asymptoticCorrector lam y η| ≤ (6 / 13 : ℝ) * (2 * δ) ^ 2 :=
  (abs_asymptoticCorrector_le_tsum hlam (by simp [hy0, hy_lt.ne])
    (scaledInterval_subset_of_le (asymptoticMeanTrait_pos hlam hy0) hδ hη)).trans
    (tsum_abs_dyadicMidpointSeries_asymptotic_le_of_lt hlam hy_lt hy0 hδ hη)

/-- Ahead-of-front series constant $B(\lambda) = \gamma_Q(\lambda) (3 / (16\lambda))^{2/3}$. -/
noncomputable def aheadSeriesConst (lam : ℝ) : ℝ :=
  aheadCubicCoeff lam * (3 / (16 * lam)) ^ ((2 : ℝ) / 3)
theorem aheadSeriesConst_def (lam : ℝ) :
    aheadSeriesConst lam = aheadCubicCoeff lam * (3 / (16 * lam)) ^ ((2 : ℝ) / 3) := by rfl
@[simp, grind =] theorem aheadSeriesConst_zero : aheadSeriesConst 0 = 0 := by
  simp [aheadSeriesConst_def]

/-- Strict positivity of `aheadSeriesConst lam` for `0 < lam`. -/
theorem aheadSeriesConst_pos {lam : ℝ} (hlam : 0 < lam) : 0 < aheadSeriesConst lam := by
  rw [aheadSeriesConst_def]
  exact mul_pos (aheadCubicCoeff_pos hlam) (Real.rpow_pos_of_pos (by positivity) _)

/-- Absolute summability of the dyadic corrector series ahead of `frontConst lam`. -/
theorem summable_abs_dyadicMidpointSeries_asymptotic_of_gt {lam y η : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) :=
  Real.summable_abs_dyadicMidpointSeries_of_convex_of_abs_le_sq (convex_scaledInterval _ 1)
    (self_mem_scaledInterval (asymptoticMeanTrait_pos hlam ((frontConst_pos hlam).trans hy_gt).ne')
      zero_lt_one) (fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_gt hlam hy_gt h) hη

/-- Sharp $y^{4/3}$ series bound ahead of `frontConst lam`. -/
theorem tsum_abs_dyadicMidpointSeries_asymptotic_le_rpow_four_thirds_of_gt {lam y δ η : ℝ}
    (hlam : 0 < lam) (hy_gt : frontConst lam < y) (hδ : δ ≤ 1)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) δ) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam) (asymptoticMeanTrait lam)
      (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ≤
      aheadCubicCoeff lam * (2 * δ) ^ 2 * y ^ ((4 : ℝ) / 3) := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  have hc : 0 < aheadCubicCoeff lam := aheadCubicCoeff_pos hlam
  exact (tsum_abs_scaledInterval_le (C := 2 * aheadCubicCoeff lam * y ^ ((4 : ℝ) / 3))
    (asymptoticMeanTrait_pos hlam hy_pos.ne') (by positivity) hδ
    (fun _ h ↦ abs_asymptoticLogTarget_asymptotic_le_of_gt hlam hy_gt h) hη).trans_eq (by ring)

/-- Bound $\sum_k |2^k T_y(\eta_k)| \le B(\lambda) (2\delta)^2 y^{8/3}$ ahead of $y_c$. -/
theorem tsum_abs_dyadicMidpointSeries_asymptotic_le_of_gt {lam y δ η : ℝ}
    (hlam : 0 < lam) (hy_gt : frontConst lam < y) (hδ : δ ≤ 1)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) δ) :
    (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam) (asymptoticMeanTrait lam)
      (asymptoticPrefactor lam) y
      (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ≤
      aheadSeriesConst lam * (2 * δ) ^ 2 * y ^ ((8 : ℝ) / 3) := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  have hc : 0 < aheadCubicCoeff lam := aheadCubicCoeff_pos hlam
  have h1le : 1 ≤ (3 / (16 * lam)) ^ ((2 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) :=
    (asymptoticPrefactor_right_frontConst hlam).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (frontConst_nonneg lam) hy_gt.le (by norm_num)) (by positivity))
  have hy83 : y ^ ((4 : ℝ) / 3) * y ^ ((4 : ℝ) / 3) = y ^ ((8 : ℝ) / 3) := by
    rw [← Real.rpow_add hy_pos]; norm_num
  exact (tsum_abs_dyadicMidpointSeries_asymptotic_le_rpow_four_thirds_of_gt hlam hy_gt hδ hη).trans
    (((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left h1le
      (by positivity : 0 ≤ aheadCubicCoeff lam * (2 * δ) ^ 2 * y ^ ((4 : ℝ) / 3)))).trans_eq
      (by rw [aheadSeriesConst_def, ← hy83]; ring))

/-- Pointwise bound $|u_1(y, \eta)| \le B(\lambda) (2\delta)^2 y^{8/3}$ ahead of the front. -/
theorem abs_asymptoticCorrector_le_of_gt {lam y δ η : ℝ} (hlam : 0 < lam)
    (hy_gt : frontConst lam < y) (hδ : δ ≤ 1)
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) δ) :
    |asymptoticCorrector lam y η| ≤ aheadSeriesConst lam * (2 * δ) ^ 2 * y ^ ((8 : ℝ) / 3) := by
  have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
  exact (abs_asymptoticCorrector_le_tsum hlam (by simp [hy_pos.ne', hy_gt.ne'])
    (scaledInterval_subset_of_le (asymptoticMeanTrait_pos hlam hy_pos.ne') hδ hη)).trans
    (tsum_abs_dyadicMidpointSeries_asymptotic_le_of_gt hlam hy_gt hδ hη)

/-- Packaged local positivity on `J₀ = [1 - δ₀, 1 + δ₀]` and dyadic corrector series bounds. -/
theorem exists_closedInterval_pos_and_dyadicMidpointSeries_bounds {lam : ℝ} (hlam : 0 < lam) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ A > 0, ∃ B > 0,
      (∀ y ∈ ({0, frontConst lam}ᶜ : Set ℝ), ∀ η : ℝ,
        η / asymptoticMeanTrait lam y ∈ Set.Icc (1 - δ₀) (1 + δ₀) → 0 < η ∧
          0 < asymptoticPoly lam (frontConst lam) (asymptoticMeanTrait lam)
            (asymptoticPrefactor lam) y η) ∧
      (∀ δ, 0 < δ → δ ≤ δ₀ →
        (∀ y < frontConst lam, y ≠ 0 → ∀ η ∈ scaledInterval (asymptoticMeanTrait lam y) δ,
          Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
            (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ∧
          |asymptoticCorrector lam y η| ≤ (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam
            (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ∧
          (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
            (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ≤
            A * (2 * δ) ^ 2) ∧
        (∀ y > frontConst lam, ∀ η ∈ scaledInterval (asymptoticMeanTrait lam y) δ,
          Summable (fun k : ℕ ↦ |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
            (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ∧
          |asymptoticCorrector lam y η| ≤ (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam
            (frontConst lam) (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ∧
          (∑' k : ℕ, |(2 : ℝ) ^ k * asymptoticLogTarget lam (frontConst lam)
            (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y
            (asymptoticMeanTrait lam y + (η - asymptoticMeanTrait lam y) / (2 : ℝ) ^ k)|) ≤
            B * (2 * δ) ^ 2 * y ^ ((8 : ℝ) / 3))) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 6 / 13, by norm_num, aheadSeriesConst lam,
    aheadSeriesConst_pos hlam, ?_, fun δ _ hδ ↦ ⟨fun y hy_lt hy0 η hη ↦ ?_, fun y hy_gt η hη ↦ ?_⟩⟩
  · rintro y hy η ⟨hlo, hhi⟩
    have ha := asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1
    exact ⟨by linarith [(le_div_iff₀ ha).mp hlo], asymptoticPoly_asymptotic_pos hlam hy
      (mem_scaledInterval_iff.mpr ⟨by linarith [(le_div_iff₀ ha).mp hlo],
        by linarith [(div_le_iff₀ ha).mp hhi]⟩)⟩
  · have hη1 := scaledInterval_subset_of_le (asymptoticMeanTrait_pos hlam hy0)
      (by linarith : δ ≤ 1) hη
    exact ⟨summable_abs_dyadicMidpointSeries_asymptotic_of_lt hlam hy_lt hy0 hη1,
      abs_asymptoticCorrector_le_tsum hlam (by simp [hy0, hy_lt.ne]) hη1,
      tsum_abs_dyadicMidpointSeries_asymptotic_le_of_lt hlam hy_lt hy0 (by linarith : δ ≤ 1) hη⟩
  · have hy_pos : 0 < y := (frontConst_pos hlam).trans hy_gt
    have hη1 := scaledInterval_subset_of_le (asymptoticMeanTrait_pos hlam hy_pos.ne')
      (by linarith : δ ≤ 1) hη
    exact ⟨summable_abs_dyadicMidpointSeries_asymptotic_of_gt hlam hy_gt hη1,
      abs_asymptoticCorrector_le_tsum hlam (by simp [hy_pos.ne', hy_gt.ne']) hη1,
      tsum_abs_dyadicMidpointSeries_asymptotic_le_of_gt hlam hy_gt (by linarith : δ ≤ 1) hη⟩

/-- Basepoint normalization `u₁(y, a(y)) = 0` for `0 < lam` and `y ∈ ℝ \ {0, frontConst lam}`. -/
@[simp] theorem asymptoticCorrector_self {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    asymptoticCorrector lam y (asymptoticMeanTrait lam y) = 0 := by
  have htang := (satisfiesFrontODESystemAt_iff_asymptoticLogTarget_tangency hlam.ne').mp
    (satisfiesFrontODESystemAt_asymptotic hlam hy)
  rw [asymptoticCorrector_def]; exact Real.dyadicMidpointSeries_self_of_apply_eq_zero htang.2.2.2.1

/-- Basepoint tangency `HasDerivAt (asymptoticCorrector lam y) 0 (a y)` for `y ∉ {0, y_c}`. -/
theorem hasDerivAt_asymptoticCorrector_self {lam y : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) :
    HasDerivAt (asymptoticCorrector lam y) 0 (asymptoticMeanTrait lam y) := by
  obtain ⟨M, hM⟩ := exists_quad_bound_asymptoticLogTarget hlam hy
  rw [funext (asymptoticCorrector_def lam y)]
  exact Real.hasDerivAt_dyadicMidpointSeries_of_convex_of_abs_le_sq (convex_scaledInterval _ 1)
    (scaledInterval_mem_nhds (asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1)
      zero_lt_one) hM

/-- Exact dyadic inversion `L_y(u₁)(η) = T_y(η)` on `scaledInterval (a y) 1` (`y ∉ {0, y_c}`). -/
theorem dyadicMidpointOp_asymptoticCorrector {lam y η : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ))
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    Real.dyadicMidpointOp (asymptoticMeanTrait lam y) (asymptoticCorrector lam y) η =
      asymptoticLogTarget lam (frontConst lam)
        (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η := by
  obtain ⟨M, hM⟩ := exists_quad_bound_asymptoticLogTarget hlam hy
  rw [funext (asymptoticCorrector_def lam y)]
  exact Real.dyadicMidpointOp_dyadicMidpointSeries_of_convex_of_abs_le_sq
    (convex_scaledInterval _ 1)
    (self_mem_scaledInterval (asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1)
      zero_lt_one) hM hη

/-- Exact pointwise solution verification on `scaledInterval (a y) 1` for `y ∈ ℝ \ {0, y_c}`. -/
theorem satisfiesAsymptoticLimitEqAt_asymptoticCorrector {lam y η : ℝ} (hlam : 0 < lam)
    (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ))
    (hη : η ∈ scaledInterval (asymptoticMeanTrait lam y) 1) :
    SatisfiesAsymptoticLimitEqAt lam (frontConst lam)
      (asymptoticMeanTrait lam) (asymptoticPrefactor lam) (asymptoticCorrector lam) y η := by
  have hode := (satisfiesFrontODESystemAt_iff _ _ _ _ _).mp
    (satisfiesFrontODESystemAt_asymptotic hlam hy)
  rw [satisfiesAsymptoticLimitEqAt_iff_dyadicMidpointOp_eq_asymptoticLogTarget
    (asymptoticPoly_asymptotic_pos hlam hy hη)]
  exact ⟨hode.1, hode.2.1, dyadicMidpointOp_asymptoticCorrector hlam hy hη⟩

/-- Local existence and uniqueness of normalized tangent solutions on `scaledInterval (a y) δ`. -/
theorem eq_asymptoticCorrector_iff_on_scaledInterval {lam y δ : ℝ} {u : ℝ → ℝ}
    (hlam : 0 < lam) (hy : y ∈ ({0, frontConst lam}ᶜ : Set ℝ)) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    (u (asymptoticMeanTrait lam y) = 0 ∧ HasDerivAt u 0 (asymptoticMeanTrait lam y) ∧
      ∀ η ∈ scaledInterval (asymptoticMeanTrait lam y) δ,
        SatisfiesAsymptoticLimitEqAt lam (frontConst lam)
          (asymptoticMeanTrait lam) (asymptoticPrefactor lam) (fun _ ↦ u) y η) ↔
      ∀ η ∈ scaledInterval (asymptoticMeanTrait lam y) δ, u η = asymptoticCorrector lam y η := by
  have ha := asymptoticMeanTrait_pos hlam (ne_of_mem_compl_pair hy).1
  have hode := (satisfiesFrontODESystemAt_iff _ _ _ _ _).mp
    (satisfiesFrontODESystemAt_asymptotic hlam hy)
  obtain ⟨M, hM⟩ := exists_quad_bound_asymptoticLogTarget hlam hy
  refine (and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun η hη ↦ ?_).trans
    ((Real.eq_dyadicMidpointSeries_iff_of_convex_of_abs_le_sq (u := u)
      (convex_scaledInterval _ δ) (scaledInterval_mem_nhds ha hδ_pos)
      (fun η hη ↦ hM η (scaledInterval_subset_of_le ha hδ_le hη))).trans
      (forall₂_congr fun _ _ ↦ by rw [asymptoticCorrector_def]))
  rw [satisfiesAsymptoticLimitEqAt_iff_dyadicMidpointOp_eq_asymptoticLogTarget
    (asymptoticPoly_asymptotic_pos hlam hy (scaledInterval_subset_of_le ha hδ_le hη))]
  simp [hode.1, hode.2.1]

/-! ### 5. Hopf–Cole Ansatz Reconstruction -/

/-- Zeroth-order Hopf–Cole reconstruction of `leadingFrontApprox` (`0 < lam`, `0 < t`). -/
theorem hopfColeDensity_quadraticProfile_asymptotic_eq_leadingFrontApprox {lam t : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (x θ : ℝ) :
    hopfColeDensity
        (fun _ y η ↦ quadraticProfile lam (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η)
        t x θ = leadingFrontApprox lam t x θ := by
  rw [hopfColeDensity_def, quadraticProfile_def, leadingFrontApprox_eq_asymptotic hlam ht x θ,
    ← Real.exp_add]; congr 1
  have ht_sq : (t ^ ((1 : ℝ) / 2)) ^ 2 = t := rpow_pow_eq_self ht.le (by norm_num)
  have ht_inv := rpow_mul_neg_cancel ht ((1 : ℝ) / 2)
  have hnum : t * (t ^ (-(1 : ℝ) / 2) * θ -
      asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2 =
      (θ - t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2 := by
    calc t * (t ^ (-(1 : ℝ) / 2) * θ - asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2
        = ((t ^ ((1 : ℝ) / 2) * t ^ (-(1 : ℝ) / 2)) * θ -
            t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2 := by
          nth_rw 1 [← ht_sq]; ring
      _ = (θ - t ^ ((1 : ℝ) / 2) * asymptoticMeanTrait lam (t ^ (-(5 : ℝ) / 4) * x)) ^ 2 := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, ht_inv, one_mul]
  linear_combination -(1 / (4 * lam ^ 2)) * hnum

/-- First-order Hopf–Cole ansatz density reconstructed from `u₀(y, η) + e^{-s} u₁(y, η)`. -/
noncomputable def hopfColeAnsatzDensity (lam t x θ : ℝ) : ℝ :=
  hopfColeDensity (fun s y η ↦
    quadraticProfile lam (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η +
      Real.exp (-s) * asymptoticCorrector lam y η) t x θ
theorem hopfColeAnsatzDensity_def (lam t x θ : ℝ) : hopfColeAnsatzDensity lam t x θ =
    hopfColeDensity (fun s y η ↦
      quadraticProfile lam (asymptoticMeanTrait lam) (asymptoticPrefactor lam) y η +
        Real.exp (-s) * asymptoticCorrector lam y η) t x θ := by rfl

/-- `hopfColeAnsatzDensity` is strictly positive everywhere. -/
theorem hopfColeAnsatzDensity_pos (lam t x θ : ℝ) : 0 < hopfColeAnsatzDensity lam t x θ :=
  hopfColeDensity_pos _ _ _ _

/-- Factorization of `hopfColeAnsatzDensity` as `leadingFrontApprox * exp(-u₁(y, η))`. -/
theorem hopfColeAnsatzDensity_eq_leadingFrontApprox_mul_exp {lam t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (x θ : ℝ) : hopfColeAnsatzDensity lam t x θ = leadingFrontApprox lam t x θ *
      Real.exp (-asymptoticCorrector lam (t ^ (-(5 : ℝ) / 4) * x) (t ^ (-(1 : ℝ) / 2) * θ)) := by
  rw [hopfColeAnsatzDensity_def,
    ← hopfColeDensity_quadraticProfile_asymptotic_eq_leadingFrontApprox hlam ht x θ,
    hopfColeDensity_def, hopfColeDensity_def, ← Real.exp_add]
  congr 1; rw [Real.exp_neg, Real.exp_log ht]; field_simp [ht.ne']; ring

private lemma rescaled_trait_mem_scaledInterval {t a θ δ : ℝ} (ht : 0 < t)
    (hθ : θ ∈ scaledInterval (t ^ ((1 : ℝ) / 2) * a) δ) :
    t ^ (-(1 : ℝ) / 2) * θ ∈ scaledInterval a δ := by
  rw [mem_scaledInterval_iff, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
    lt_rpow_neg_mul_iff ht, rpow_neg_mul_lt_iff ht]
  rw [mem_scaledInterval_iff] at hθ; exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- Behind-the-front remainder representation for `hopfColeAnsatzDensity` (`x < X(t)`, `x ≠ 0`). -/
theorem exists_hopfColeAnsatzDensity_eq_behind {lam δ t x θ : ℝ} (hlam : 0 < lam) (hδ : δ ≤ 1)
    (ht : 0 < t) (hx : x < frontPos lam t) (hx0 : x ≠ 0)
    (hθ : θ ∈ scaledInterval (meanTraitBehind lam x) δ) :
    ∃ R : ℝ, |R| ≤ (6 / 13 : ℝ) * (2 * δ) ^ 2 ∧ hopfColeAnsatzDensity lam t x θ =
      Real.exp (-(θ - meanTraitBehind lam x) ^ 2 / (4 * lam ^ 2) + R) := by
  have hy_lt : t ^ (-(5 : ℝ) / 4) * x < frontConst lam := by
    rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, rpow_neg_mul_lt_iff ht, mul_comm,
      ← frontPos_def]; exact hx
  rw [← rpow_mul_asymptoticMeanTrait_of_le_frontPos ht hx.le] at hθ
  refine ⟨-asymptoticCorrector lam (t ^ (-(5 : ℝ) / 4) * x) (t ^ (-(1 : ℝ) / 2) * θ),
    (abs_neg _).trans_le (abs_asymptoticCorrector_le_of_lt hlam hy_lt
      (mul_ne_zero (Real.rpow_pos_of_pos ht _).ne' hx0) hδ
      (rescaled_trait_mem_scaledInterval ht hθ)), ?_⟩
  rw [hopfColeAnsatzDensity_eq_leadingFrontApprox_mul_exp hlam ht x θ,
    leadingFrontApprox_of_le_frontPos hx.le θ, ← Real.exp_add]

/-- Ahead-of-the-front remainder representation for `hopfColeAnsatzDensity` (`X(t) < x`). -/
theorem exists_hopfColeAnsatzDensity_eq_ahead {lam δ t x θ : ℝ} (hlam : 0 < lam) (hδ : δ ≤ 1)
    (ht : 0 < t) (hx : frontPos lam t < x) (hθ : θ ∈ scaledInterval (meanTraitAhead lam t x) δ) :
    ∃ R : ℝ,
      |R| ≤ aheadSeriesConst lam * (2 * δ) ^ 2 * (x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3)) ∧
      hopfColeAnsatzDensity lam t x θ = frontPrefactor lam t x *
        Real.exp (-(θ - meanTraitAhead lam t x) ^ 2 / (4 * lam ^ 2) + R) := by
  have hx_pos : 0 < x := (frontPos_pos hlam ht).trans hx
  have hy_gt : frontConst lam < t ^ (-(5 : ℝ) / 4) * x := by
    rw [show -(5 : ℝ) / 4 = -((5 : ℝ) / 4) by ring, lt_rpow_neg_mul_iff ht, mul_comm,
      ← frontPos_def]; exact hx
  rw [← rpow_mul_asymptoticMeanTrait_of_frontPos_le hlam ht hx.le] at hθ
  have hy83 : (t ^ (-(5 : ℝ) / 4) * x) ^ ((8 : ℝ) / 3) =
      x ^ ((8 : ℝ) / 3) / t ^ ((10 : ℝ) / 3) := by
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hx_pos.le, ← Real.rpow_mul ht.le,
      show -(5 : ℝ) / 4 * ((8 : ℝ) / 3) = -((10 : ℝ) / 3) by norm_num,
      Real.rpow_neg ht.le, inv_mul_eq_div]
  refine ⟨-asymptoticCorrector lam (t ^ (-(5 : ℝ) / 4) * x) (t ^ (-(1 : ℝ) / 2) * θ),
    (abs_neg _).trans_le (hy83 ▸ abs_asymptoticCorrector_le_of_gt hlam hy_gt hδ
      (rescaled_trait_mem_scaledInterval ht hθ)), ?_⟩
  rw [hopfColeAnsatzDensity_eq_leadingFrontApprox_mul_exp hlam ht x θ,
    leadingFrontApprox_of_frontPos_le hlam ht hx.le θ, mul_assoc, ← Real.exp_add]

end Papers.arxiv_2105_02523

end
