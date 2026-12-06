module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Tuan Nguyen, Nguyen Anh Tuan, Chao
   Yang, "Global well-posedness for fractional Sobolev-Galpern type equations",
   arXiv:2108.07681, https://arxiv.org/abs/2108.07681, DOI:
   https://doi.org/10.3934/dcds.2021206. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_07681.MildOperators
public import Papers.arxiv_2108_07681.DirichletEmbeddings
public import Papers.arxiv_2108_07681.CaputoEnergy

import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Section 3.2: Fractional Generalized BBM Equation with Burgers Nonlinearity

Formalizes Section 3.2 of Nguyen–Tuan–Yang (`arXiv:2108.07681v1`) for the time-fractional
generalized Burgers–Benjamin–Bona–Mahony (GBBM) equation with source
$H(u) = (\eta \cdot \nabla)u + \nabla \cdot F(u)$, $F(u) = (u^2, \dots, u^2)$, in spatial
dimensions $d \in \{2, 3, 4\}$ on a bounded open domain $\Omega \subset \mathbb{R}^d$.

Following the repair of `main.tex:607` (where $L^1 \hookrightarrow D^{-1}$ fails for $d = 2$,
proved in `DirichletEmbeddings.lean`), the Burgers divergence
$\nabla \cdot (u^2, \dots, u^2) \in D^{-1}(\Omega)$ is defined canonically via the weak
divergence pairing $\langle \nabla \cdot F(u), v \rangle_* = -\int_\Omega u^2 \sum_j \partial_j
v\,dx$, bounded via $D^1(\Omega) \hookrightarrow L^4(\Omega)$ and $(4, 4, 2)$ Hölder, and shown
to agree both with the classical divergence $2 u \sum_j \partial_j u$ on test functions (via
integration by parts) and with the repaired dual embedding
$L^{4/3}(\Omega) \hookrightarrow D^{-1}(\Omega)$ across all $u \in D^1(\Omega)$. Using the
skew-symmetry $\langle H(u), u \rangle_{D^{-1}, D^1} = 0$ and the Caputo–Volterra energy
inequality from `CaputoEnergy.lean`, mild solutions satisfy a uniform $H_0^1(\Omega)$ bound,
upgrading the Cauchy blowup alternative (Theorem 3.7) to global well-posedness.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public noncomputable section

namespace Papers.arxiv_2108_07681

open Bornology Filter MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Real RealInnerProductSpace
open scoped Topology

/-! ### Section 1: Weak Burgers Divergence and Local Lipschitz Source $H(u)$ -/

section BurgersSource

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private abbrev resVol (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))
private abbrev wGrad (S : DirichletSpectrum Ω) (u : DScale S 1) :=
  W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2)

local instance instFact4 : Fact (1 ≤ ENNReal.ofReal 4) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
local instance instFact43 : Fact (1 ≤ ENNReal.ofReal (4 / 3)) :=
  ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩

private lemma holderTriple_ofReal (p q r : ℝ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : p⁻¹ + q⁻¹ = r⁻¹) :
    ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) (ENNReal.ofReal r) :=
  ⟨by rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_add (by positivity) (by positivity), h]⟩

private def onesVec (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin d, EuclideanSpace.single j (1 : ℝ)

private lemma norm_onesVec_le (d : ℕ) : ‖onesVec d‖ ≤ Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, onesVec, sum_inner]
  simp [inner_sum, orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d))]

private def innerGradL2L (S : DirichletSpectrum Ω) (ξ : EuclideanSpace ℝ (Fin d)) :
    DScale S 1 →L[ℝ] Lp ℝ 2 (resVol Ω) :=
  ((innerSL ℝ ξ).compLpL 2 (resVol Ω)).comp
    (W1p0.gradientL.comp (dOneEquivW1p0 S).toContinuousLinearMap)

private lemma innerGradL2L_onesVec_ae (S : DirichletSpectrum Ω) (v : DScale S 1) :
    (innerGradL2L S (onesVec d) v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[resVol Ω]
      fun x ↦ ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), wGrad S v x⟫_ℝ := by
  dsimp only [innerGradL2L, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, W1p0.gradientL_apply]
  exact ((innerSL ℝ (onesVec d)).coeFn_compLpL (wGrad S v)).mono fun _ hx ↦
    hx.trans ((innerSL_apply_apply ℝ (onesVec d) _).trans (sum_inner _ _ _))

private lemma norm_innerGradL2L_le (S : DirichletSpectrum Ω) (ξ : EuclideanSpace ℝ (Fin d))
    (u : DScale S 1) : ‖innerGradL2L S ξ u‖ ≤ ‖ξ‖ * ‖u‖ := by
  dsimp only [innerGradL2L, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, W1p0.gradientL_apply, ← norm_gradient_dOneEquivW1p0 S u]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    ((ContinuousLinearMap.norm_compLpL_le _).trans (ContinuousLinearMap.opNorm_le_bound _
      (norm_nonneg ξ) fun x ↦ by simpa [Real.norm_eq_abs] using abs_real_inner_le_norm ξ x))
    (norm_nonneg _))

private lemma dScaleOne_crit_four (hd4 : d ≤ 4) :
    2 * (1 : ℝ) < (d : ℝ) → (4 : ℝ) ≤ 2 * (d : ℝ) / ((d : ℝ) - 2 * 1) := fun _ ↦ by
  rw [mul_one, le_div_iff₀ (by linarith)]; linarith [show (d : ℝ) ≤ 4 by exact_mod_cast hd4]

private abbrev dScaleToL4 (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd4 : d ≤ 4) :=
  dScaleToLpQCLM S hΩ_bdd (by norm_num) (by norm_num) (dScaleOne_crit_four hd4)

private lemma burgers_pairing_integrable_and_bound (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd4 : d ≤ 4) (u w v : DScale S 1) :
    Integrable (fun x ↦ u.val x * w.val x * (innerGradL2L S (onesVec d) v) x) (resVol Ω) ∧
      |∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          u.val x * w.val x * (innerGradL2L S (onesVec d) v) x| ≤
        Real.sqrt d * ‖dScaleToL4 S hΩ_bdd hd4‖ ^ 2 * ‖u‖ * ‖w‖ * ‖v‖ := by
  let e4 := dScaleToL4 S hΩ_bdd hd4; let dv := innerGradL2L S (onesVec d) v
  let B := ContinuousLinearMap.mul ℝ ℝ
  have _ : ENNReal.HolderTriple (ENNReal.ofReal 4) (ENNReal.ofReal 4) 2 := by
    simpa using holderTriple_ofReal 4 4 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have _ : ENNReal.HolderTriple 2 2 1 := by
    simpa using holderTriple_ofReal 2 2 1 (by norm_num) (by norm_num) one_pos (by norm_num)
  let fg : Lp ℝ 2 (resVol Ω) := B.holder 2 (e4 u) (e4 w)
  have eae := dScaleToLpQCLM_ae S hΩ_bdd (by norm_num) (by norm_num) (dScaleOne_crit_four hd4)
  have hae : (fun x ↦ (fg : _ → ℝ) x * (dv : _ → ℝ) x) =ᵐ[resVol Ω]
      fun x ↦ u.val x * w.val x * (dv : _ → ℝ) x := by
    filter_upwards [B.coeFn_holder (r := 2) (e4 u) (e4 w), eae u, eae w] with x h1 h2 h3
    dsimp only [e4, B] at h1; rw [h1, h2, h3]; rfl
  refine ⟨(memLp_one_iff_integrable.mp (B.memLp_of_bilin 1 (Lp.memLp fg) (Lp.memLp dv))).congr
    hae, ?_⟩
  rw [← integral_congr_ae hae, ← (L2.inner_def fg dv).trans (integral_congr_ae <|
    Eventually.of_forall fun _ ↦ by dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])]
  have hnf : ‖fg‖ ≤ ‖e4 u‖ * ‖e4 w‖ := by
    simpa [B, ContinuousLinearMap.opNorm_mul] using B.norm_holder_apply_apply_le (r := 2) (e4 u)
      (e4 w)
  exact ((abs_real_inner_le_norm fg dv).trans (mul_le_mul (hnf.trans (mul_le_mul (e4.le_opNorm u)
    (e4.le_opNorm w) (norm_nonneg _) (by positivity))) ((norm_innerGradL2L_le S (onesVec d)
    v).trans (mul_le_mul_of_nonneg_right (norm_onesVec_le d) (norm_nonneg v))) (norm_nonneg _)
    (by positivity))).trans_eq (by ring)

/-- Weak Burgers divergence $\nabla \cdot (u^2, \dots, u^2) \in D^{-1}(\Omega)$ defined for
$2 \le d \le 4$ by the distributional divergence pairing
$\langle \nabla \cdot (u^2, \dots, u^2), v \rangle_* = -\int_\Omega u(x)^2 \sum_{j=1}^d
\partial_j v(x)\,dx$. -/
def burgersDivDNeg (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (_hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (u : DScale S 1) : DNegScale S 1 :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        u.val x * u.val x * (innerGradL2L S (onesVec d) v) x
      map_add' := fun v₁ v₂ ↦ by
        let dv := innerGradL2L S (onesVec d)
        rw [integral_congr_ae (g := fun x ↦
              u.val x * u.val x * dv v₁ x + u.val x * u.val x * dv v₂ x)
            ((dv.map_add v₁ v₂ ▸ Lp.coeFn_add (dv v₁) (dv v₂)).mono fun _ hx ↦ by
              dsimp only [dv] at hx ⊢; rw [hx, Pi.add_apply]; ring),
          integral_add (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 u u v₁).1
            (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 u u v₂).1]; ring
      map_smul' := fun c v ↦ by
        let dv := innerGradL2L S (onesVec d)
        rw [integral_congr_ae (g := fun x ↦ c * (u.val x * u.val x * dv v x))
            ((dv.map_smul c v ▸ Lp.coeFn_smul c (dv v)).mono fun _ hx ↦ by
              dsimp only [dv] at hx ⊢; rw [hx, Pi.smul_apply, smul_eq_mul]; ring),
          integral_const_mul, RingHom.id_apply, smul_eq_mul]; ring }
    (Real.sqrt d * ‖dScaleToL4 S hΩ_bdd hd4‖ ^ 2 * ‖u‖ ^ 2) fun v ↦ by
      change |-∫ x in (Ω : Set _), u.val x * u.val x * (innerGradL2L S (onesVec d) v) x| ≤ _
      rw [abs_neg]; exact (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 u u v).2.trans_eq
        (by ring)

/-- Evaluation formula for `burgersDivDNeg`. -/
@[simp, grind =]
theorem burgersDivDNeg_apply (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (u v : DScale S 1) :
    burgersDivDNeg S hΩ_bdd hd2 hd4 u v =
      -∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u.val x) ^ 2 *
        ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
          W1p.gradient ((dOneEquivW1p0 S v : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ :=
  congrArg Neg.neg <| integral_congr_ae <| (innerGradL2L_onesVec_ae S v).mono fun _ h ↦ by
    dsimp only at h ⊢; rw [h, sq]

/-- At `u = 0`, the weak Burgers divergence vanishes. -/
@[simp]
theorem burgersDivDNeg_zero (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    burgersDivDNeg S hΩ_bdd hd2 hd4 0 = 0 :=
  norm_eq_zero.mp (le_antisymm ((LinearMap.mkContinuous_norm_le _ (by positivity) _).trans_eq
    (by simp)) (norm_nonneg _))

/-- Quadratic local Lipschitz bound for `burgersDivDNeg`:
$\|\nabla \cdot F(u) - \nabla \cdot F(w)\|_{D^{-1}} \le C_{\mathrm{div}}(\|u\|_{D^1} +
\|w\|_{D^1}) \|u - w\|_{D^1}$. -/
theorem norm_burgersDivDNeg_sub_le (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ C > 0, ∀ u w : DScale S 1,
      ‖burgersDivDNeg S hΩ_bdd hd2 hd4 u - burgersDivDNeg S hΩ_bdd hd2 hd4 w‖ ≤
        C * (‖u‖ + ‖w‖) * ‖u - w‖ := by
  let C : ℝ := Real.sqrt d * ‖dScaleToL4 S hΩ_bdd hd4‖ ^ 2 + 1
  refine ⟨C, by positivity, fun u w ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    fun v ↦ ?_⟩
  let dv := innerGradL2L S (onesVec d) v
  change |(-∫ x in (Ω : Set _), u.val x * u.val x * dv x) -
      (-∫ x in (Ω : Set _), w.val x * w.val x * dv x)| ≤ _
  rw [neg_sub_neg, ← integral_sub (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 w w v).1
    (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 u u v).1,
    integral_congr_ae (g := fun x ↦ (w - u).val x * (w + u).val x * dv x) (by
      filter_upwards [Lp.coeFn_sub w.val u.val, Lp.coeFn_add w.val u.val] with x hs ha
      rw [HilbertBasis.HilbertScale.val_sub, HilbertBasis.HilbertScale.val_add, hs, ha,
        Pi.sub_apply, Pi.add_apply]; ring)]
  refine (burgers_pairing_integrable_and_bound S hΩ_bdd hd4 (w - u) (w + u) v).2.trans ?_
  rw [norm_sub_rev w u, add_comm w u, mul_right_comm _ ‖u - w‖ ‖u + w‖]
  have := norm_add_le u w; have : Real.sqrt d * ‖dScaleToL4 S hΩ_bdd hd4‖ ^ 2 ≤ C := by
    dsimp [C]; linarith
  gcongr

private def embedTestFun (S : DirichletSpectrum Ω) (φ : 𝓓(Ω, ℝ)) : DScale S 1 :=
  (dOneEquivW1p0 S).symm
    ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

private def testFunPow (φ : 𝓓(Ω, ℝ)) (k : ℕ) (hk : 1 ≤ k) : 𝓓(Ω, ℝ) where
  toFun x := (φ x) ^ k; contDiff' := φ.contDiff.pow k
  hasCompactSupport' := φ.hasCompactSupport.comp_left (zero_pow (Nat.ne_of_gt hk))
  tsupport_subset' := (tsupport_comp_subset (g := fun y : ℝ ↦ y ^ k)
    (zero_pow (Nat.ne_of_gt hk)) (φ : _ → ℝ)).trans φ.tsupport_subset

private lemma testFun_embedded_val_ae (S : DirichletSpectrum Ω) (φ : 𝓓(Ω, ℝ)) :
    ((embedTestFun S φ).val : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[resVol Ω] φ := by
  rw [← value_dOneEquivW1p0 S, embedTestFun, (dOneEquivW1p0 S).apply_symm_apply]
  exact W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ

private lemma testFun_embedded_grad_ae (S : DirichletSpectrum Ω) (φ : 𝓓(Ω, ℝ)) :
    (wGrad S (embedTestFun S φ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[resVol Ω] ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
  dsimp only [wGrad, embedTestFun]
  rw [(dOneEquivW1p0 S).apply_symm_apply, W1p.gradient_ofTestFunctionₗ]
  exact gradientTestFunctionLp_apply_ae 2 φ

private lemma lineDeriv_testFunPow {k : ℕ} (hk : 1 ≤ k) (φ : 𝓓(Ω, ℝ))
    (w x : EuclideanSpace ℝ (Fin d)) :
    lineDeriv ℝ (testFunPow φ k hk : EuclideanSpace ℝ (Fin d) → ℝ) x w =
      (k : ℝ) * (φ x) ^ (k - 1) * ⟪w, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
  have hp := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := x)).hasFDerivAt.pow k
  change lineDeriv ℝ (fun y ↦ (φ y) ^ k) x w = _
  rw [hp.differentiableAt.lineDeriv_eq_fderiv, hp.fderiv, smul_apply, nsmul_eq_mul, smul_eq_mul,
    real_inner_comm, inner_gradient_left]

private lemma setIntegral_lineDeriv_testFun_mul (ψ : 𝓓(Ω, ℝ)) (w : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), lineDeriv ℝ (ψ : _ → ℝ) x w * g x =
      ∫ x, lineDeriv ℝ (ψ : _ → ℝ) x w * g x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    have hev : (ψ : _ → ℝ) =ᶠ[𝓝 x] 0 := Filter.eventually_of_mem ((isClosed_tsupport
      _).isOpen_compl.mem_nhds (Set.compl_subset_compl.mpr ψ.tsupport_subset hx))
      fun _ ↦ image_eq_zero_of_notMem_tsupport
    simp [(ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv,
      hev.fderiv_eq]

private lemma integral_lineDeriv_testFun_eq_zero (ψ : 𝓓(Ω, ℝ)) (w : EuclideanSpace ℝ (Fin d)) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), lineDeriv ℝ (ψ : _ → ℝ) x w = 0 := by
  have h1 := setIntegral_lineDeriv_testFun_mul ψ w (fun _ ↦ 1); simp only [mul_one] at h1
  rw [h1, integral_congr_ae (Eventually.of_forall fun x ↦
    (ψ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv)]
  exact integral_fderiv_apply_eq_zero_of_hasCompactSupport (ψ.contDiff.of_le (by simp))
    ψ.hasCompactSupport w

private lemma exists_testFun_seq_tendsto_dScaleOne (S : DirichletSpectrum Ω) (u : DScale S 1) :
    ∃ φ : ℕ → 𝓓(Ω, ℝ), Tendsto (fun n ↦ embedTestFun S (φ n)) atTop (𝓝 u) := by
  have hmem : ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) ∈
      (w1p0Submodule volume Ω 2 : Set (W1p volume Ω 2)) := (dOneEquivW1p0 S u).2
  rw [coe_w1p0Submodule] at hmem; obtain ⟨y, hy_mem, hy_lim⟩ := mem_closure_iff_seq_limit.mp hmem
  choose φ hφ using hy_mem
  have hlim_sub : Tendsto (fun n ↦ (⟨W1p.ofTestFunctionₗ volume Ω 2 (φ n),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (φ n)⟩ : W1p0 volume Ω 2))
      atTop (𝓝 (dOneEquivW1p0 S u)) :=
    tendsto_subtype_rng.mpr (hy_lim.congr fun n ↦ (hφ n).symm)
  exact ⟨φ, by
    simpa only [Function.comp_def, embedTestFun, (dOneEquivW1p0 S).symm_apply_apply]
      using ((dOneEquivW1p0 S).symm.continuous.tendsto (dOneEquivW1p0 S u)).comp hlim_sub⟩

/-- Integration-by-parts equivalence for `burgersDivDNeg`: when $u \in D^1(\Omega)$ is induced by
a smooth compactly supported test function $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$,
`burgersDivDNeg ... u v` equals the classical divergence pairing
$\int_\Omega \big(2\varphi(x) \sum_{j=1}^d \partial_j \varphi(x)\big) v(x)\,dx$. -/
theorem burgersDivDNeg_eq_classical_of_testFunction (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (φ : 𝓓(Ω, ℝ)) (v : DScale S 1) :
    let uφ : DScale S 1 := (dOneEquivW1p0 S).symm
      ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    burgersDivDNeg S hΩ_bdd hd2 hd4 uφ v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (2 * φ x * ∑ j : Fin d,
          ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) *
          v.val x := by
  let φ2 := testFunPow φ 2 (by norm_num)
  refine (burgersDivDNeg_apply S hΩ_bdd hd2 hd4 (embedTestFun S φ) v).trans ?_
  have hibp := ((W1p.hasWeakFDerivOn ((dOneEquivW1p0 S v : W1p0 volume Ω 2) : W1p volume Ω 2)
    ).hasWeakLineDerivOn (onesVec d)).integral_lineDeriv_smul_eq_neg_integral_smul φ2
  simp only [smul_eq_mul, value_dOneEquivW1p0 S v] at hibp
  have hL : (∫ x in (Ω : Set _), (2 * φ x * ∑ j : Fin d,
        ⟪EuclideanSpace.single j (1 : ℝ), ∇ (φ : _ → ℝ) x⟫_ℝ) * v.val x) =
      ∫ x, lineDeriv ℝ (φ2 : _ → ℝ) x (onesVec d) * v.val x := by
    rw [← setIntegral_lineDeriv_testFun_mul φ2]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ by
      rw [lineDeriv_testFunPow (by norm_num) φ, onesVec, sum_inner]; norm_num
  have hR : (∫ x in (Ω : Set _), ((embedTestFun S φ).val x) ^ 2 *
        ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), wGrad S v x⟫_ℝ) =
      ∫ x, φ2 x * innerSL ℝ (wGrad S v x) (onesVec d) := by
    rw [integral_congr_ae ((testFun_embedded_val_ae S φ).mono fun _ hx ↦
        congrArg (· ^ 2 * _) hx), setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
          have h0 := φ2.zero_on_compl hx; rw [Pi.zero_apply] at h0; change φ2 x * _ = 0
          rw [h0, zero_mul]]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ congrArg (φ2 x * ·) ((sum_inner _ _
      _).symm.trans ((real_inner_comm _ _).trans (innerSL_apply_apply ℝ _ _).symm)))
  exact (congrArg Neg.neg hR).trans (hibp.symm.trans hL.symm)

private lemma continuous_of_quadratic_lipschitz (S : DirichletSpectrum Ω)
    {F : Type*} [NormedAddCommGroup F] {f : DScale S 1 → F} {C : ℝ} (hC_nn : 0 ≤ C)
    (hf : ∀ u w : DScale S 1, ‖f u - f w‖ ≤ C * (‖u‖ + ‖w‖ + 1) * ‖u - w‖) :
    Continuous f := continuous_iff_continuousAt.mpr fun u ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
  let K : ℝ := (C + 1) * (2 * ‖u‖ + 2)
  ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε (by positivity)), fun {w} hw ↦ by
    have h1 : ‖w‖ ≤ ‖u‖ + 1 := by
      linarith [norm_le_norm_sub_add w u, dist_eq_norm w u, hw.trans_le (min_le_left _ _)]
    rw [dist_eq_norm]; exact (hf w u).trans_lt (((mul_le_mul_of_nonneg_right (by
      dsimp [K]; nlinarith [h1, hC_nn, norm_nonneg u] : C * (‖w‖ + ‖u‖ + 1) ≤ K)
      (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left ((dist_eq_norm w u).symm.trans_lt
      (hw.trans_le (min_le_right _ _))) (by positivity))).trans_eq (mul_div_cancel₀ _
      (by positivity)))⟩

/-- Repaired $L^{4/3}(\Omega) \hookrightarrow D^{-1}(\Omega)$ embedding for `main.tex:607`
($2 \le d \le 4$): while `main.tex:607` fails in $d = 2$ with exponent $2d/(d+2) = 1$,
$L^{4/3}(\Omega) \hookrightarrow D^{-1}(\Omega)$ holds for every $d \in \{2, 3, 4\}$, every
$u \in D^1(\Omega)$ satisfies $2 u \sum_{j=1}^d \partial_j u \in L^{4/3}(\Omega)$ with
$\|\cdot\|_{L^{4/3}} \le C \|u\|_{D^1}^2$, and `burgersDivDNeg` agrees with the embedded
classical divergence across all $u \in D^1(\Omega)$. -/
theorem burgersFluxDNeg_from_LpFourThirds (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    ∃ (emb : Lp ℝ (ENNReal.ofReal (4 / 3))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ] DNegScale S 1)
      (C : ℝ), 0 < C ∧
      (∀ (w : Lp ℝ (ENNReal.ofReal (4 / 3))
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (v : DScale S 1),
        emb w v = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * v.val x) ∧
      (∀ u : DScale S 1, ∃ f : Lp ℝ (ENNReal.ofReal (4 / 3))
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ((f : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ 2 * u.val x * ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
            W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ) ∧
        ‖f‖ ≤ C * ‖u‖ ^ 2 ∧
        burgersDivDNeg S hΩ_bdd hd2 hd4 u = emb f) := by
  have hd43 : 2 * (1 : ℝ) < (d : ℝ) → 2 * (d : ℝ) / ((d : ℝ) + 2 * 1) ≤ (4 / 3 : ℝ) := fun _ ↦ by
    rw [mul_one, div_le_iff₀ (by positivity)]; linarith [show (d : ℝ) ≤ 4 by exact_mod_cast hd4]
  let emb := lpToDNegScale S hΩ_bdd (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 4 / 3)
    hd43
  let e4 := dScaleToL4 S hΩ_bdd hd4; let dv := innerGradL2L S (onesVec d)
  let B := ContinuousLinearMap.mul ℝ ℝ
  have _ : ENNReal.HolderTriple (ENNReal.ofReal 4) 2 (ENNReal.ofReal (4 / 3)) := by
    simpa using holderTriple_ofReal 4 2 (4 / 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  let flux (u : DScale S 1) : Lp ℝ (ENNReal.ofReal (4 / 3)) (resVol Ω) :=
    (2 : ℝ) • B.holder (ENNReal.ofReal (4 / 3)) (e4 u) (dv u)
  have hflux_ae (u) : (flux u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[resVol Ω]
      fun x ↦ 2 * u.val x * ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ), wGrad S u x⟫_ℝ := by
    filter_upwards [Lp.coeFn_smul (2 : ℝ) (B.holder (ENNReal.ofReal (4 / 3)) (e4 u) (dv u)),
      B.coeFn_holder (r := ENNReal.ofReal (4 / 3)) (e4 u) (dv u),
      dScaleToLpQCLM_ae S hΩ_bdd (by norm_num) (by norm_num) (dScaleOne_crit_four hd4) u,
      innerGradL2L_onesVec_ae S u] with x h1 h2 h3 h4
    simpa [e4, B, mul_assoc] using h1.trans (congrArg (2 * ·) (h2.trans (congrArg₂ (· * ·) h3 h4)))
  let C : ℝ := 2 * Real.sqrt d * ‖e4‖ + 1
  refine ⟨emb, C, by positivity,
    fun w v ↦ lpToDNegScale_apply_eq_setIntegral S hΩ_bdd (by norm_num) (by norm_num) hd43 w v,
    fun u ↦ ⟨flux u, hflux_ae u, ?_, ?_⟩⟩
  · have hnorm : ‖B.holder (ENNReal.ofReal (4 / 3)) (e4 u) (dv u)‖ ≤ ‖e4 u‖ * ‖dv u‖ := by
      simpa [B, ContinuousLinearMap.opNorm_mul] using
        B.norm_holder_apply_apply_le (r := ENNReal.ofReal (4 / 3)) (e4 u) (dv u)
    have hdv := (norm_innerGradL2L_le S (onesVec d) u).trans
      (mul_le_mul_of_nonneg_right (norm_onesVec_le d) (norm_nonneg u))
    have hC_ge : 2 * Real.sqrt d * ‖e4‖ ≤ C := by dsimp [C]; linarith
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact ((mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul (e4.le_opNorm u) hdv (norm_nonneg _)
      (by positivity))) (by norm_num)).trans_eq (by ring)).trans (mul_le_mul_of_nonneg_right
        hC_ge (sq_nonneg _))
  · obtain ⟨φ, hφ_lim⟩ := exists_testFun_seq_tendsto_dScaleOne S u
    have heq_n (n : ℕ) : burgersDivDNeg S hΩ_bdd hd2 hd4 (embedTestFun S (φ n)) =
        emb (flux (embedTestFun S (φ n))) := by
      ext v; refine (burgersDivDNeg_eq_classical_of_testFunction S hΩ_bdd hd2 hd4 (φ n) v).trans
        ((integral_congr_ae ?_).trans (lpToDNegScale_apply_eq_setIntegral S hΩ_bdd
          (by norm_num) (by norm_num) hd43 _ v).symm)
      filter_upwards [hflux_ae (embedTestFun S (φ n)), testFun_embedded_val_ae S (φ n),
        testFun_embedded_grad_ae S (φ n)] with x h1 h2 h3; simp only [h1, h2, h3]
    obtain ⟨C_div, hC_div, hdiv⟩ := norm_burgersDivDNeg_sub_le S hΩ_bdd hd2 hd4
    have hcont_div := continuous_of_quadratic_lipschitz S hC_div.le fun a b ↦
      (hdiv a b).trans (by have := norm_nonneg (a - b); nlinarith)
    have hcont_flux : Continuous flux := (continuous_const : Continuous fun _ : DScale S 1 ↦
      (2 : ℝ)).smul <| by
      simpa only [Function.comp_def, ContinuousLinearMap.holderL_apply_apply] using
        (B.holderL (resVol Ω) (ENNReal.ofReal 4) 2
          (ENNReal.ofReal (4 / 3))).isBoundedBilinearMap.continuous.comp
          (e4.continuous.prodMk dv.continuous)
    exact tendsto_nhds_unique ((hcont_div.tendsto u).comp hφ_lim)
      ((((emb.continuous.comp hcont_flux).tendsto u).comp hφ_lim).congr'
        (Eventually.of_forall fun n ↦ (heq_n n).symm))

private def advectionTermL (S : DirichletSpectrum Ω) (η : EuclideanSpace ℝ (Fin d)) :
    DScale S 1 →L[ℝ] DNegScale S 1 := (lpTwoToDNegScale S zero_le_one).comp (innerGradL2L S η)

/-- Nonlinear Burgers source operator $H(u) = (\eta \cdot \nabla)u + \nabla \cdot (u^2, \dots,
u^2)$ mapping $D^1(\Omega)$ into $D^{-1}(\Omega)$ for $2 \le d \le 4$. -/
def burgersSource (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (u : DScale S 1) : DNegScale S 1 :=
  advectionTermL S η u + burgersDivDNeg S hΩ_bdd hd2 hd4 u

/-- Definitional unfolding of `burgersSource`. -/
theorem burgersSource_def (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (u : DScale S 1) :
    burgersSource S hΩ_bdd hd2 hd4 η u =
      lpTwoToDNegScale S zero_le_one
          (((innerSL ℝ η).compLpL 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
            (W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2))) +
        burgersDivDNeg S hΩ_bdd hd2 hd4 u := by
  dsimp only [burgersSource, advectionTermL, innerGradL2L, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearEquiv.coe_coe, W1p0.gradientL_apply]

/-- Evaluation formula for `burgersSource`:
$\langle H(u), v \rangle_* = \int_\Omega (\eta \cdot \nabla u) v\,dx - \int_\Omega u^2 \sum_{j=1}^d
\partial_j v\,dx$. -/
@[simp, grind =]
theorem burgersSource_apply (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (u v : DScale S 1) :
    burgersSource S hΩ_bdd hd2 hd4 η u v =
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪η, W1p.gradient ((dOneEquivW1p0 S u : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ *
          v.val x) -
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (u.val x) ^ 2 *
        ∑ j : Fin d, ⟪EuclideanSpace.single j (1 : ℝ),
          W1p.gradient ((dOneEquivW1p0 S v : W1p0 volume Ω 2) : W1p volume Ω 2) x⟫_ℝ := by
  have h0 := congrArg (fun T : DNegScale S 1 ↦ T v) (burgersSource_def S hΩ_bdd hd2 hd4 η u)
  rw [add_apply] at h0
  refine h0.trans ((congrArg₂ (· + ·) (lpTwoToDNegScale_apply_eq_setIntegral S zero_le_one _ v)
    (burgersDivDNeg_apply S hΩ_bdd hd2 hd4 u v)).trans ?_)
  rw [← sub_eq_add_neg]; congr 1; refine integral_congr_ae ?_
  filter_upwards [(innerSL ℝ η).coeFn_compLpL (wGrad S u)] with x hx
  exact congrArg (· * v.val x) (hx.trans (innerSL_apply_apply ℝ η _))

/-- At $u = 0$, $H(0) = 0$. -/
@[simp]
theorem burgersSource_zero (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) :
    burgersSource S hΩ_bdd hd2 hd4 η 0 = 0 := by
  dsimp only [burgersSource]; rw [map_zero, burgersDivDNeg_zero, add_zero]

/-- **Equation (14)** (`Nonlinear estimate for Burgers source`, `main.tex:632`):
there exists $C_H > 0$ depending on $\Omega, S, d, \eta$ such that
$\|H(u) - H(w)\|_{D^{-1}(\Omega)} \le C_H (\|u\|_{D^1(\Omega)} + \|w\|_{D^1(\Omega)} + 1)
\|u - w\|_{D^1(\Omega)}$ for all $u, w \in D^1(\Omega)$. -/
theorem eq18_burgers_local_lipschitz (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) :
    ∃ C_H > 0, ∀ u w : DScale S 1,
      ‖burgersSource S hΩ_bdd hd2 hd4 η u - burgersSource S hΩ_bdd hd2 hd4 η w‖ ≤
        C_H * (‖u‖ + ‖w‖ + 1) * ‖u - w‖ := by
  obtain ⟨C_div, _, hdiv⟩ := norm_burgersDivDNeg_sub_le S hΩ_bdd hd2 hd4
  let C_adv : ℝ := (S.kappa 0) ^ (-(1 / 2 : ℝ)) * ‖η‖; let C_H : ℝ := max C_adv C_div + 1
  refine ⟨C_H, by positivity, fun u w ↦ ?_⟩
  have hadv : ‖advectionTermL S η (u - w)‖ ≤ C_adv * ‖u - w‖ := by
    have h0 := norm_lpTwoToDNegScale_le S zero_le_one (innerGradL2L S η (u - w))
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num] at h0
    exact h0.trans ((mul_le_mul_of_nonneg_left (norm_innerGradL2L_le S η (u - w))
      (Real.rpow_nonneg S.kappa_pos.le _)).trans_eq (by dsimp [C_adv]; ring))
  have h1 : C_adv ≤ C_H := (le_max_left _ _).trans (by dsimp [C_H]; linarith)
  have h2 : C_div ≤ C_H := (le_max_right _ _).trans (by dsimp [C_H]; linarith)
  rw [show burgersSource S hΩ_bdd hd2 hd4 η u - burgersSource S hΩ_bdd hd2 hd4 η w =
    advectionTermL S η (u - w) + (burgersDivDNeg S hΩ_bdd hd2 hd4 u -
      burgersDivDNeg S hΩ_bdd hd2 hd4 w) by dsimp only [burgersSource]; rw [map_sub]; abel]
  exact ((norm_add_le _ _).trans (add_le_add hadv (hdiv u w))).trans
    ((add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (by positivity)) (norm_nonneg _))).trans_eq (by ring))

/-- Continuity of `burgersSource S hΩ_bdd hd2 hd4 η` on $D^1(\Omega)$. -/
theorem continuous_burgersSource (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) :
    Continuous (burgersSource S hΩ_bdd hd2 hd4 η) :=
  let ⟨_, hpos, hCH⟩ := eq18_burgers_local_lipschitz S hΩ_bdd hd2 hd4 η
  continuous_of_quadratic_lipschitz S hpos.le hCH

/-- Skew-symmetry of the Burgers source in the $D^{-1}$–$D^1$ duality pairing:
$\langle H(u), u \rangle_{D^{-1}, D^1} = 0$ for all $u \in D^1(\Omega)$. -/
theorem burgersSource_self_eq_zero (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (u : DScale S 1) :
    burgersSource S hΩ_bdd hd2 hd4 η u u = 0 := by
  have htest (φ : 𝓓(Ω, ℝ)) :
      burgersSource S hΩ_bdd hd2 hd4 η (embedTestFun S φ) (embedTestFun S φ) = 0 := by
    refine (burgersSource_apply S hΩ_bdd hd2 hd4 η (embedTestFun S φ) (embedTestFun S φ)).trans ?_
    have h1 : (fun x ↦ ⟪η, wGrad S (embedTestFun S φ) x⟫_ℝ * (embedTestFun S φ).val x)
        =ᵐ[resVol Ω] fun x ↦ (1 / 2 : ℝ) *
          lineDeriv ℝ (testFunPow φ 2 (by norm_num) : _ → ℝ) x η := by
      filter_upwards [testFun_embedded_val_ae S φ, testFun_embedded_grad_ae S φ] with x ha hb
      rw [ha, hb, lineDeriv_testFunPow (by norm_num) φ]; norm_num; ring
    have h2 : (fun x ↦ ((embedTestFun S φ).val x) ^ 2 * ∑ j : Fin d,
          ⟪EuclideanSpace.single j (1 : ℝ), wGrad S (embedTestFun S φ) x⟫_ℝ) =ᵐ[resVol Ω]
        fun x ↦ (1 / 3 : ℝ) *
          lineDeriv ℝ (testFunPow φ 3 (by norm_num) : _ → ℝ) x (onesVec d) := by
      filter_upwards [testFun_embedded_val_ae S φ, testFun_embedded_grad_ae S φ] with x ha hb
      rw [ha, hb, lineDeriv_testFunPow (by norm_num) φ, onesVec, sum_inner]; norm_num; ring
    rw [integral_congr_ae h1, integral_congr_ae h2, integral_const_mul, integral_const_mul,
      integral_lineDeriv_testFun_eq_zero (testFunPow φ 2 (by norm_num)) η,
      integral_lineDeriv_testFun_eq_zero (testFunPow φ 3 (by norm_num)) (onesVec d)]
    ring
  obtain ⟨φ, hφ_lim⟩ := exists_testFun_seq_tendsto_dScaleOne S u
  exact tendsto_nhds_unique (((isBoundedBilinearMap_apply.continuous.comp
    ((continuous_burgersSource S hΩ_bdd hd2 hd4 η).prodMk continuous_id)).tendsto u).comp
      hφ_lim) (tendsto_const_nhds.congr fun n ↦ (htest (φ n)).symm)

end BurgersSource

/-! ### Section 2: Mild Solutions, Uniqueness, and Theorem 3.5 (Local Existence) -/

section LocalWellPosedness

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private abbrev opS1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) :=
  opS hα0 hα1 S zero_le_one
private abbrev opRNeg1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) :=
  opRNeg hα0 hα1 S zero_le_one zero_le_one (by norm_num : (1 : ℝ) + 1 ≤ 2)
private abbrev duhR {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω) :=
  duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num : (1 : ℝ) + 1 ≤ 2)

private lemma duhR_def {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (g : ℝ → DNegScale S 1) (t : ℝ) :
    duhR hα0 hα1 S g t = ∫ τ in (0 : ℝ)..t, opRNeg1 hα0 hα1 S (t - τ) (g τ) :=
  duhamelOpR_def hα0 hα1 S zero_le_one zero_le_one (by norm_num) g t

private lemma opRNeg1_int {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    {T B t : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) {g : ℝ → DNegScale S 1}
    (hm : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hb : ∀ τ ∈ Icc (0 : ℝ) T, ‖g τ‖ ≤ B) :
    IntervalIntegrable (fun τ ↦ opRNeg1 hα0 hα1 S (t - τ) (g τ)) volume 0 t :=
  intervalIntegrable_opRNeg_apply hα0 hα1 S zero_le_one zero_le_one (by norm_num) ht htT hm hb

private lemma int_sub_rpow {α : ℝ} (hα0 : 0 < α) (t a b : ℝ) :
    IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (α - 1)) volume a b := by
  simpa only [sub_sub_cancel] using (intervalIntegral.intervalIntegrable_rpow' (a := t - a)
    (b := t - b) (by linarith : -1 < α - 1)).comp_sub_left t

private lemma integral_sub_rpow_local {α : ℝ} (hα0 : 0 < α) (t a b : ℝ) :
    ∫ τ in a..b, (t - τ) ^ (α - 1) = ((t - a) ^ α - (t - b) ^ α) / α := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (α - 1)) t,
    integral_rpow (Or.inl (by linarith : -1 < α - 1)), show α - 1 + 1 = α by ring]

private lemma intervalIntegrable_rpow_mul_of_le {α T t C : ℝ} (hα0 : 0 < α) (ht0 : 0 ≤ t)
    (htT : t ≤ T) {w : ℝ → ℝ} (hw : AEStronglyMeasurable w (volume.restrict (Icc 0 T)))
    (hw_bd : ∀ τ ∈ Icc (0 : ℝ) T, ‖w τ‖ ≤ C) :
    IntervalIntegrable (fun τ ↦ (t - τ) ^ (α - 1) * w τ) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr <|
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp
      (int_sub_rpow hα0 t 0 t)).mul_const C).mono'
      ((Measurable.pow_const (measurable_const.sub measurable_id) _).aestronglyMeasurable.mul
        (hw.mono_measure (Measure.restrict_mono (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc le_rfl htT)) le_rfl)))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
          have hp := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) (α - 1)
          rw [norm_mul, Real.norm_of_nonneg hp]
          exact mul_le_mul_of_nonneg_left (hw_bd τ ⟨hτ.1.le, hτ.2.trans htT⟩) hp)

/-- Predicate expressing that $u : \mathbb{R} \to D^1(\Omega)$ is a mild solution to the
time-fractional generalized BBM equation with Burgers nonlinearity on $[0, T]$ starting at
$u_0 \in D^1(\Omega)$. -/
def IsBurgersMildSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (T : ℝ) (u₀ : DScale S 1) (u : ℝ → DScale S 1) : Prop :=
  ContinuousOn u (Icc 0 T) ∧
    ∀ t ∈ Icc (0 : ℝ) T,
      u t = opS hα0 hα1 S zero_le_one t u₀ +
        duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num : (1 : ℝ) + 1 ≤ 2)
          (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) t

/-- Definitional characterization of `IsBurgersMildSolution`. -/
theorem isBurgersMildSolution_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) (T : ℝ) (u₀ : DScale S 1) (u : ℝ → DScale S 1) :
    IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u ↔
      ContinuousOn u (Icc 0 T) ∧
        ∀ t ∈ Icc (0 : ℝ) T,
          u t = opS hα0 hα1 S zero_le_one t u₀ +
            duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num : (1 : ℝ) + 1 ≤ 2)
              (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) t :=
  Iff.rfl

theorem IsBurgersMildSolution.continuousOn {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd2 : 2 ≤ d} {hd4 : d ≤ 4} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → DScale S 1} (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u) :
    ContinuousOn u (Icc 0 T) := hu.1

theorem IsBurgersMildSolution.eq_mild {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd2 : 2 ≤ d} {hd4 : d ≤ 4} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} {u₀ : DScale S 1}
    {u : ℝ → DScale S 1} (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u t = opS hα0 hα1 S zero_le_one t u₀ +
      duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) t := hu.2 t ht

theorem IsBurgersMildSolution.zero_eq {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd2 : 2 ≤ d} {hd4 : d ≤ 4} {η : EuclideanSpace ℝ (Fin d)} {T : ℝ} (hT : 0 ≤ T)
    {u₀ : DScale S 1} {u : ℝ → DScale S 1}
    (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u) :
    u 0 = u₀ := by
  have h := hu.eq_mild ⟨le_rfl, hT⟩
  rwa [opS_zero, ContinuousLinearMap.id_apply, duhamelOpR_zero, add_zero] at h

theorem IsBurgersMildSolution.mono {α : ℝ} {hα0 : 0 < α} {hα1 : α < 1}
    {S : DirichletSpectrum Ω} {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))}
    {hd2 : 2 ≤ d} {hd4 : d ≤ 4} {η : EuclideanSpace ℝ (Fin d)} {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂)
    {u₀ : DScale S 1} {u : ℝ → DScale S 1}
    (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T₂ u₀ u) :
    IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T₁ u₀ u :=
  ⟨hu.continuousOn.mono (Icc_subset_Icc_right hT),
    fun _ ht ↦ hu.eq_mild (Icc_subset_Icc_right hT ht)⟩

private lemma duhR_source_congr {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 ≤ r) {u v : ℝ → DScale S 1}
    (h : ∀ τ ∈ Icc (0 : ℝ) r, u τ = v τ) :
    duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) r =
      duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (v τ)) r := by
  rw [duhR_def, duhR_def]
  exact intervalIntegral.integral_congr fun τ hτ ↦ by rw [uIcc_of_le hr] at hτ; rw [h τ hτ]

private lemma zero_isBurgersMildSolution {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) :
    IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η 0 u₀ (fun _ ↦ u₀) :=
  ⟨continuousOn_const, fun t ht ↦ by
    rw [le_antisymm ht.2 ht.1, opS_zero, ContinuousLinearMap.id_apply, duhamelOpR_zero, add_zero]⟩

private lemma norm_burgersSource_le_of_le {S : DirichletSpectrum Ω}
    {hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))} {hd2 : 2 ≤ d} {hd4 : d ≤ 4}
    {η : EuclideanSpace ℝ (Fin d)} {C_H M : ℝ}
    (hCH : ∀ u w : DScale S 1, ‖burgersSource S hΩ_bdd hd2 hd4 η u -
        burgersSource S hΩ_bdd hd2 hd4 η w‖ ≤ C_H * (‖u‖ + ‖w‖ + 1) * ‖u - w‖)
    (hCH_pos : 0 < C_H) {u : DScale S 1} (hu : ‖u‖ ≤ M) :
    ‖burgersSource S hΩ_bdd hd2 hd4 η u‖ ≤ C_H * (M + 1) * M := by
  have h := hCH u 0; rw [burgersSource_zero, sub_zero, sub_zero, norm_zero, add_zero] at h
  exact h.trans (by have := (norm_nonneg u).trans hu; gcongr)

private lemma source_aestronglyMeasurable_and_bound (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) {T M : ℝ} {u : ℝ → DScale S 1}
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu_bdd : ∀ τ ∈ Icc (0 : ℝ) T, ‖u τ‖ ≤ M) :
    AEStronglyMeasurable (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ))
        (volume.restrict (Icc 0 T)) ∧
      ∃ B ≥ 0, ∀ τ ∈ Icc (0 : ℝ) T, ‖burgersSource S hΩ_bdd hd2 hd4 η (u τ)‖ ≤ B := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := eq18_burgers_local_lipschitz S hΩ_bdd hd2 hd4 η
  exact ⟨((continuous_burgersSource S hΩ_bdd hd2 hd4 η).comp_continuousOn
      hu_cont).aestronglyMeasurable measurableSet_Icc, C_H * (max M 0 + 1) * max M 0,
    by positivity, fun τ hτ ↦
      norm_burgersSource_le_of_le hCH hCH_pos ((hu_bdd τ hτ).trans (le_max_left M 0))⟩

private lemma norm_integral_opRNeg_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {a t T B₁ B₂ L : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) (htT : t ≤ T)
    {g₁ g₂ : ℝ → DNegScale S 1} (hm₁ : AEStronglyMeasurable g₁ (volume.restrict (Icc 0 T)))
    (hb₁ : ∀ τ ∈ Icc (0 : ℝ) T, ‖g₁ τ‖ ≤ B₁)
    (hm₂ : AEStronglyMeasurable g₂ (volume.restrict (Icc 0 T)))
    (hb₂ : ∀ τ ∈ Icc (0 : ℝ) T, ‖g₂ τ‖ ≤ B₂) (hdiff : ∀ τ ∈ Icc a t, ‖g₁ τ - g₂ τ‖ ≤ L) :
    ‖∫ τ in a..t, (opRNeg1 hα0 hα1 S (t - τ) (g₁ τ) - opRNeg1 hα0 hα1 S (t - τ) (g₂ τ))‖ ≤
      (opRBound α * L / α) * (t - a) ^ α := by
  have hsub := ((opRNeg1_int hα0 hα1 S (ha.trans hat) htT hm₁ hb₁).sub
    (opRNeg1_int hα0 hα1 S (ha.trans hat) htT hm₂ hb₂)).mono_set (by
      rw [uIcc_of_le hat, uIcc_of_le (ha.trans hat)]; exact Icc_subset_Icc_left ha)
  have hmono := intervalIntegral.integral_mono_on hat hsub.norm
    ((int_sub_rpow hα0 t a t).const_mul (opRBound α * L)) fun τ hτ ↦ by
      rw [← map_sub]; rcases eq_or_lt_of_le hτ.2 with rfl | hlt
      · simp [opRNeg_zero, Real.zero_rpow (by linarith : α - 1 ≠ 0)]
      · exact (norm_opRNeg_le hα0 hα1 S zero_le_one zero_le_one (by norm_num) (sub_pos.mpr hlt)
          _).trans ((mul_le_mul_of_nonneg_left (hdiff τ hτ) (mul_nonneg (opRBound_pos α).le
            (Real.rpow_nonneg (sub_pos.mpr hlt).le _))).trans_eq (by ring))
  rw [intervalIntegral.integral_const_mul, integral_sub_rpow_local hα0 t a t, sub_self,
    Real.zero_rpow hα0.ne', sub_zero] at hmono
  exact (intervalIntegral.norm_integral_le_integral_norm hat).trans (hmono.trans_eq (by ring))

/-- Global uniqueness of Burgers mild solutions on `[0, T]` for any `T ≥ 0` via the fractional
Grönwall inequality `fractional_gronwall_linfty`. -/
theorem burgers_uniqueness_on {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (u₀ : DScale S 1)
    {u v : ℝ → DScale S 1}
    (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u)
    (hv : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ v) :
    ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · exact fun t ht ↦ by rw [le_antisymm ht.2 ht.1, hu.zero_eq le_rfl, hv.zero_eq le_rfl]
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  let M := max (max M₁ M₂) 0
  have hMb {τ} (hτ : τ ∈ Icc (0 : ℝ) T) : ‖u τ‖ ≤ M ∧ ‖v τ‖ ≤ M :=
    ⟨(hM₁ τ hτ).trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM₂ τ hτ).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨hmu, _, _, hB₁⟩ := source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η
    hu.continuousOn fun _ hτ ↦ (hMb hτ).1
  obtain ⟨hmv, _, _, hB₂⟩ := source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η
    hv.continuousOn fun _ hτ ↦ (hMb hτ).2
  obtain ⟨C_H, hCH_pos, hCH⟩ := eq18_burgers_local_lipschitz S hΩ_bdd hd2 hd4 η
  let n := opRBound α * (C_H * (2 * M + 1)) + 1; have hn : 0 < n := by positivity [opRBound_pos α]
  let w t := ‖u t - v t‖
  have hw_cont : ContinuousOn w (Icc 0 T) := (hu.continuousOn.sub hv.continuousOn).norm
  have hw_bd {τ} (hτ : τ ∈ Icc (0 : ℝ) T) : ‖w τ‖ ≤ 2 * M := (Real.norm_of_nonneg
    (norm_nonneg _)).trans_le ((norm_sub_le _ _).trans (by linarith [(hMb hτ).1, (hMb hτ).2]))
  have hw_mem : MemLp w ∞ (volume.restrict (Ioc 0 T)) := memLp_top_of_bound
    ((hw_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) (2 * M)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hw_bd ⟨ht.1.le, ht.2⟩)
  have hineq t (ht : t ∈ Ioc (0 : ℝ) T) :
      w t ≤ n * ∫ τ in (0 : ℝ)..t, (t - τ) ^ (α - 1) * w τ := by
    have hmono := intervalIntegral.integral_mono_on ht.1.le
      (intervalIntegrable_rpow_mul_of_le hα0 ht.1.le ht.2 (hmu.sub hmv).norm fun τ hτ ↦
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le ((norm_sub_le _ _).trans
          (add_le_add (hB₁ τ hτ) (hB₂ τ hτ))))
      ((intervalIntegrable_rpow_mul_of_le hα0 ht.1.le ht.2 (hw_cont.aestronglyMeasurable
        measurableSet_Icc) fun _ ↦ hw_bd).const_mul (C_H * (2 * M + 1))) fun τ hτ ↦ by
        have hp := Real.rpow_nonneg (sub_nonneg.mpr hτ.2) (α - 1)
        have hsum : ‖u τ‖ + ‖v τ‖ + 1 ≤ 2 * M + 1 := by
          linarith [(hMb ⟨hτ.1, hτ.2.trans ht.2⟩).1, (hMb ⟨hτ.1, hτ.2.trans ht.2⟩).2]
        exact (mul_le_mul_of_nonneg_left ((hCH (u τ) (v τ)).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum hCH_pos.le) (norm_nonneg _))) hp).trans_eq
          (by dsimp [w]; ring)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hweq : w t = ‖duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) t -
        duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (v τ)) t‖ := by
      dsimp only [w]; rw [hu.eq_mild ⟨ht.1.le, ht.2⟩, hv.eq_mild ⟨ht.1.le, ht.2⟩]; congr 1; abel
    exact (hweq ▸ norm_duhamelOpR_sub_le hα0 hα1 S zero_le_one zero_le_one (by norm_num)
      ht.1.le ht.2 hmu hB₁ hmv hB₂).trans (((mul_le_mul_of_nonneg_left hmono
        (opRBound_pos α).le).trans_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right
        (by dsimp [n]; linarith) (intervalIntegral.integral_nonneg (μ := volume) ht.1.le fun τ hτ ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hτ.2) (α - 1)) (norm_nonneg _))))
  intro t ht; rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [hu.zero_eq hT, hv.zero_eq hT]
  refine sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ?_ (norm_nonneg _)))
  by_contra! hpos
  let ml := |Real.mittagLeffler α 1 (n * Real.Gamma α * t ^ α)| + 1; let ε := w t / (2 * ml)
  have hgron := fractional_gronwall_linfty hα0 hα1 (by positivity : 0 < ε) hn hT_pos hw_mem
    (fun r hr ↦ by linarith [hineq r hr, show 0 < ε by positivity]) t ⟨ht_pos, ht.2⟩
  have hbd : ε * Real.mittagLeffler α 1 (n * Real.Gamma α * t ^ α) ≤ w t / 2 :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)).trans_eq (by dsimp only [ε, ml]; field_simp)
  linarith

private abbrev BcfIcc (S : DirichletSpectrum Ω) (T : ℝ) :=
  BoundedContinuousFunction (Icc (0 : ℝ) T) (DScale S 1)

private def extFun (S : DirichletSpectrum Ω) {T : ℝ} (hT : 0 ≤ T) (f : BcfIcc S T) (t : ℝ) :
    DScale S 1 :=
  f ⟨max 0 (min t T), le_max_left 0 _, max_le hT (min_le_right t T)⟩

private lemma extFun_eq (S : DirichletSpectrum Ω) {T : ℝ} (hT : 0 ≤ T) (f : BcfIcc S T)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) : extFun S hT f t = f ⟨t, ht⟩ := by
  dsimp only [extFun]; congr 1; ext; dsimp; rw [min_eq_left ht.2, max_eq_right ht.1]

private lemma continuous_extFun (S : DirichletSpectrum Ω) {T : ℝ} (hT : 0 ≤ T) (f : BcfIcc S T) :
    Continuous (extFun S hT f) :=
  f.continuous.comp
    (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _)

private lemma norm_opS_add_duhR_sub_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) {C_S C' T B t₁ t₂ : ℝ} (hC' : 0 < C')
    (hCS : ∀ {a b}, 0 ≤ a → a ≤ b → ∀ u₀ : DScale S 1,
      ‖opS1 hα0 hα1 S b u₀ - opS1 hα0 hα1 S a u₀‖ ≤ C_S * (b - a) ^ α * ‖u₀‖)
    (hRNeg : ∀ {r₁ r₂}, 0 < r₁ → r₁ ≤ r₂ →
      ‖opRNeg1 hα0 hα1 S r₂ - opRNeg1 hα0 hα1 S r₁‖ ≤ C' * (r₁ ^ (α - 1) - r₂ ^ (α - 1)))
    (u₀ : DScale S 1) {g : ℝ → DNegScale S 1}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Icc 0 T)))
    (hg_b : ∀ τ ∈ Icc (0 : ℝ) T, ‖g τ‖ ≤ B) (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) :
    ‖(opS1 hα0 hα1 S t₂ u₀ + duhR hα0 hα1 S g t₂) -
      (opS1 hα0 hα1 S t₁ u₀ + duhR hα0 hα1 S g t₁)‖ ≤
      (C_S * ‖u₀‖ + ((C' + opRBound α) / α) * B) * (t₂ - t₁) ^ α := by
  have hB : 0 ≤ B := (norm_nonneg (g 0)).trans (hg_b 0 ⟨le_rfl, ht₁.trans (ht₁₂.trans ht₂T)⟩)
  have hI2 := opRNeg1_int hα0 hα1 S (ht₁.trans ht₁₂) ht₂T hg_m hg_b
  have hI02 := hI2.mono_set (by
    rw [uIcc_of_le ht₁, uIcc_of_le (ht₁.trans ht₁₂)]; exact Icc_subset_Icc_right ht₁₂)
  have hI01 := opRNeg1_int hα0 hα1 S ht₁ (ht₁₂.trans ht₂T) hg_m hg_b
  have hbd_tail := norm_integral_opRNeg_sub_le hα0 hα1 S ht₁ ht₁₂ ht₂T hg_m hg_b
    aestronglyMeasurable_zero (B₂ := 0) (fun _ _ ↦ by simp)
    fun τ hτ ↦ by simpa using hg_b τ ⟨ht₁.trans hτ.1, hτ.2.trans ht₂T⟩
  simp only [Pi.zero_apply, map_zero, sub_zero] at hbd_tail
  have hbd_head : ‖∫ τ in (0 : ℝ)..t₁, opRNeg1 hα0 hα1 S (t₂ - τ) (g τ) -
      opRNeg1 hα0 hα1 S (t₁ - τ) (g τ)‖ ≤ (C' / α) * B * (t₂ - t₁) ^ α := by
    have hi : ∫ τ in (0 : ℝ)..t₁, ‖opRNeg1 hα0 hα1 S (t₂ - τ) (g τ) -
        opRNeg1 hα0 hα1 S (t₁ - τ) (g τ)‖ ≤
        ∫ τ in (0 : ℝ)..t₁, (C' * B) * ((t₁ - τ) ^ (α - 1) - (t₂ - τ) ^ (α - 1)) := by
      rw [intervalIntegral.integral_of_le ht₁, intervalIntegral.integral_of_le ht₁,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_mono_on (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp
          (hI02.sub hI01).norm).mono_set Ioo_subset_Ioc_self)
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mp (((int_sub_rpow hα0 t₁ 0 t₁).sub
          (int_sub_rpow hα0 t₂ 0 t₁)).const_mul (C' * B))).mono_set Ioo_subset_Ioc_self)
        measurableSet_Ioo fun τ hτ ↦ ?_
      have hr₁ : 0 < t₁ - τ := sub_pos.mpr hτ.2
      have hclm := (opRNeg1 hα0 hα1 S (t₂ - τ) - opRNeg1 hα0 hα1 S (t₁ - τ)).le_opNorm (g τ)
      rw [sub_apply] at hclm
      exact hclm.trans ((mul_le_mul (hRNeg hr₁ (sub_le_sub_right ht₁₂ τ))
        (hg_b τ ⟨hτ.1.le, hτ.2.le.trans (ht₁₂.trans ht₂T)⟩) (norm_nonneg _)
        (mul_nonneg hC'.le (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hr₁
          (sub_le_sub_right ht₁₂ τ) (by linarith))))).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (int_sub_rpow hα0 t₁ 0 t₁) (int_sub_rpow hα0 t₂ 0 t₁), integral_sub_rpow_local hα0 t₁ 0 t₁,
      integral_sub_rpow_local hα0 t₂ 0 t₁, sub_zero, sub_zero, sub_self,
      Real.zero_rpow hα0.ne', sub_zero] at hi
    have hnum : t₁ ^ α - (t₂ ^ α - (t₂ - t₁) ^ α) ≤ (t₂ - t₁) ^ α := by
      linarith [Real.rpow_le_rpow ht₁ ht₁₂ hα0.le]
    refine (intervalIntegral.norm_integral_le_integral_norm ht₁).trans (hi.trans ?_)
    rw [div_sub_div_same]; exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnum
      hα0.le) (mul_nonneg hC'.le hB)).trans_eq (by ring)
  have hduh : ‖duhR hα0 hα1 S g t₂ - duhR hα0 hα1 S g t₁‖ ≤
      ((C' + opRBound α) / α) * B * (t₂ - t₁) ^ α := by
    rw [duhR_def, duhR_def, ← intervalIntegral.integral_add_adjacent_intervals hI02 (hI2.mono_set
      (by rw [uIcc_of_le ht₁₂, uIcc_of_le (ht₁.trans ht₁₂)]; exact Icc_subset_Icc_left ht₁)),
      add_sub_right_comm, ← intervalIntegral.integral_sub hI02 hI01]
    exact (norm_add_le _ _).trans ((add_le_add hbd_head hbd_tail).trans_eq (by ring))
  rw [add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hCS ht₁ ht₁₂ u₀) hduh).trans_eq (by ring))

private lemma burgers_extension_of_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d))
    {M : ℝ} (hM_nn : 0 ≤ M) (u₀ : DScale S 1) :
    ∃ δ > 0, ∀ {T : ℝ}, 0 ≤ T → ∀ {u : ℝ → DScale S 1},
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u →
      (∀ τ ∈ Icc (0 : ℝ) T, ‖u τ‖ ≤ M) →
      ∃ u_ext : ℝ → DScale S 1,
        IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η (T + δ) u₀ u_ext ∧
          ∀ t ∈ Icc (0 : ℝ) T, u_ext t = u t := by
  have : CompleteSpace (DScale S 1) := completeSpace_dScale S zero_le_one
  obtain ⟨C_S, hCS_pos, hCS⟩ := norm_opS_sub_le hα0 hα1 S zero_le_one
  obtain ⟨C', hC'_pos, hRNeg_sub⟩ :=
    opNorm_opRNeg_sub_le hα0 hα1 S zero_le_one zero_le_one (by norm_num)
  obtain ⟨C_H, hCH_pos, hCH⟩ := eq18_burgers_local_lipschitz S hΩ_bdd hd2 hd4 η
  let M_ext : ℝ := M + 1; let B_src := C_H * (M_ext + 1) * M_ext
  let A_δ := C_S * ‖u₀‖ + ((C' + opRBound α) / α) * B_src +
    opRBound α * C_H * (2 * M_ext + 1) / α + 1
  have hAδ_pos : 0 < A_δ := by positivity [opRBound_pos α]
  let δ := ((1 / 2 : ℝ) / A_δ) ^ (1 / α)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos (by norm_num) hAδ_pos) _
  have hδ_pow : A_δ * δ ^ α = 1 / 2 := by
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one,
      mul_div_cancel₀ _ hAδ_pos.ne']
  refine ⟨δ, hδ_pos, fun {T} hT {u} hu hu_bdd ↦ ?_⟩
  have hTδ : 0 ≤ T + δ := add_nonneg hT hδ_pos.le
  let E : Set (BcfIcc S (T + δ)) := {w | (∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T),
      w ⟨t, Icc_subset_Icc_right (by linarith) ht⟩ = u t) ∧
    (∀ (t : ℝ) (ht : t ∈ Icc T (T + δ)), ‖w ⟨t, ⟨hT.trans ht.1, ht.2⟩⟩ - u T‖ ≤ 1)}
  have hE_closed : IsClosed E := by
    simp only [E, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (BoundedContinuousFunction.evalCLM ℝ _).continuous continuous_const).inter
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_le
        ((BoundedContinuousFunction.evalCLM ℝ _).continuous.sub continuous_const).norm
        continuous_const)
  have : CompleteSpace E := hE_closed.isComplete.completeSpace_coe
  have : Nonempty E := ⟨⟨BoundedContinuousFunction.mkOfCompact ⟨fun t ↦ u (min t.1 T),
      hu.continuousOn.comp_continuous (continuous_subtype_val.min continuous_const) fun t ↦
        ⟨le_min t.2.1 hT, min_le_right _ _⟩⟩,
    ⟨fun _ ht ↦ by simp [min_eq_left ht.2], fun _ ht ↦ by simp [min_eq_right ht.1]⟩⟩⟩
  have hE_bdd (w : BcfIcc S (T + δ)) (hw : w ∈ E) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) (T + δ)) :
      ‖extFun S hTδ w τ‖ ≤ M_ext := by
    rw [extFun_eq S hTδ w hτ]; rcases le_or_gt τ T with hle | hlt
    · rw [hw.1 τ ⟨hτ.1, hle⟩]; exact (hu_bdd τ ⟨hτ.1, hle⟩).trans (by dsimp [M_ext]; linarith)
    · have h1 := norm_add_le (w ⟨τ, hτ⟩ - u T) (u T); rw [sub_add_cancel] at h1
      exact h1.trans ((add_le_add (hw.2 τ ⟨hlt.le, hτ.2⟩) (hu_bdd T ⟨hT, le_rfl⟩)).trans_eq
        (by dsimp [M_ext]; ring))
  let src (w : BcfIcc S (T + δ)) τ := burgersSource S hΩ_bdd hd2 hd4 η (extFun S hTδ w τ)
  have hsrc (w : BcfIcc S (T + δ)) (hw : w ∈ E) := source_aestronglyMeasurable_and_bound
    S hΩ_bdd hd2 hd4 η (continuous_extFun S hTδ w).continuousOn (hE_bdd w hw)
  let RHS (w : BcfIcc S (T + δ)) : BcfIcc S (T + δ) := BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ opS1 hα0 hα1 S t.1 u₀ + duhR hα0 hα1 S (src w) t.1, by
      obtain ⟨hm, _, _, hB⟩ := source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η
        (continuous_extFun S hTδ w).continuousOn fun _ _ ↦ w.norm_coe_le_norm _
      exact ((continuous_opS_apply hα0 hα1 S zero_le_one u₀).comp continuous_subtype_val).add
        (continuousOn_duhamelOpR hα0 hα1 S zero_le_one zero_le_one (by norm_num) hm hB
          ).domRestrict⟩
  have hsub_pow {t : ℝ} (ht1 : T ≤ t) (ht2 : t ≤ T + δ) : (t - T) ^ α ≤ δ ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr ht1) (sub_le_iff_le_add'.mpr ht2) hα0.le
  have hE_maps (w : BcfIcc S (T + δ)) (hw : w ∈ E) : RHS w ∈ E := by
    obtain ⟨hmw, _⟩ := hsrc w hw
    have hduh_eq t (ht : t ∈ Icc (0 : ℝ) T) : duhR hα0 hα1 S (src w) t =
        duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) t :=
      duhR_source_congr hα0 hα1 S hΩ_bdd hd2 hd4 η ht.1 fun τ hτ ↦ by
        rw [extFun_eq S hTδ w (Icc_subset_Icc_right (by linarith) ⟨hτ.1, hτ.2.trans ht.2⟩),
          hw.1 τ ⟨hτ.1, hτ.2.trans ht.2⟩]
    refine ⟨fun t ht ↦ by change opS1 _ _ _ _ _ + duhR _ _ _ _ _ = _; rw [hduh_eq t ht,
        ← hu.eq_mild ht], fun t ht ↦ ?_⟩
    have huT : u T = opS1 hα0 hα1 S T u₀ +
        duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u τ)) T :=
      hu.eq_mild ⟨hT, le_rfl⟩
    change ‖opS1 _ _ _ _ _ + duhR _ _ _ _ _ - u T‖ ≤ 1
    rw [huT, ← hduh_eq T ⟨hT, le_rfl⟩]
    have hAle : C_S * ‖u₀‖ + ((C' + opRBound α) / α) * B_src ≤ A_δ := by
      dsimp [A_δ]; linarith [show 0 ≤ opRBound α * C_H * (2 * M_ext + 1) / α by
        positivity [opRBound_pos α]]
    have hpow := hsub_pow ht.1 ht.2; have hpow_nn := Real.rpow_nonneg (sub_nonneg.mpr ht.1) α
    exact (norm_opS_add_duhR_sub_le hα0 hα1 S hC'_pos hCS hRNeg_sub u₀ hmw
      (fun τ hτ ↦ norm_burgersSource_le_of_le hCH hCH_pos (hE_bdd w hw τ hτ)) hT ht.1 ht.2).trans
      ((by gcongr : _ ≤ A_δ * δ ^ α).trans (by rw [hδ_pow]; norm_num))
  let Φ : E → E := fun w ↦ ⟨RHS w.1, hE_maps w.1 w.2⟩
  have hΦ_contr : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [Subtype.dist_eq, dist_eq_norm, BoundedContinuousFunction.norm_le (by positivity)]
    intro t; rw [FunLike.coe_sub, Pi.sub_apply]
    rcases le_or_gt t.1 T with hle | hlt
    · rw [(hE_maps w₁.1 w₁.2).1 t.1 ⟨t.2.1, hle⟩, (hE_maps w₂.1 w₂.2).1 t.1 ⟨t.2.1, hle⟩,
        sub_self, norm_zero]; positivity
    obtain ⟨hm₁, _, _, hB₁⟩ := hsrc w₁.1 w₁.2; obtain ⟨hm₂, _, _, hB₂⟩ := hsrc w₂.1 w₂.2
    have hI1 := opRNeg1_int hα0 hα1 S t.2.1 t.2.2 hm₁ hB₁
    have hI2 := opRNeg1_int hα0 hα1 S t.2.1 t.2.2 hm₂ hB₂
    have hz0 : ∫ τ in (0 : ℝ)..T, (opRNeg1 hα0 hα1 S (t.1 - τ) (src w₁.1 τ) -
        opRNeg1 hα0 hα1 S (t.1 - τ) (src w₂.1 τ)) = 0 :=
      (intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [uIcc_of_le hT] at hτ; dsimp only [src]
        rw [extFun_eq S hTδ _ (Icc_subset_Icc_right (by linarith) hτ),
          extFun_eq S hTδ _ (Icc_subset_Icc_right (by linarith) hτ),
          w₁.2.1 τ hτ, w₂.2.1 τ hτ, sub_self]).trans intervalIntegral.integral_zero
    change ‖(opS1 hα0 hα1 S t.1 u₀ + duhR hα0 hα1 S _ t.1) -
      (opS1 hα0 hα1 S t.1 u₀ + duhR hα0 hα1 S _ t.1)‖ ≤ _
    rw [add_sub_add_left_eq_sub, duhR_def, duhR_def, ← intervalIntegral.integral_sub hI1 hI2,
      ← intervalIntegral.integral_add_adjacent_intervals ((hI1.sub hI2).mono_set (by
        rw [uIcc_of_le hT, uIcc_of_le t.2.1]; exact Icc_subset_Icc_right hlt.le))
        ((hI1.sub hI2).mono_set (by
          rw [uIcc_of_le hlt.le, uIcc_of_le t.2.1]; exact Icc_subset_Icc_left hT)), hz0, zero_add]
    have hbd := norm_integral_opRNeg_sub_le hα0 hα1 S hT hlt.le t.2.2 hm₁ hB₁ hm₂ hB₂
      (L := C_H * (2 * M_ext + 1) * dist w₁.1 w₂.1) fun τ hτ ↦
        (hCH _ _).trans <| mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add ((add_le_add
          (hE_bdd w₁.1 w₁.2 τ ⟨hT.trans hτ.1, hτ.2.trans t.2.2⟩)
          (hE_bdd w₂.1 w₂.2 τ ⟨hT.trans hτ.1, hτ.2.trans t.2.2⟩)).trans_eq (two_mul M_ext).symm)
          le_rfl) hCH_pos.le)
          (dist_eq_norm w₁.1 w₂.1 ▸ (w₁.1 - w₂.1).norm_coe_le_norm _) (norm_nonneg _)
          (by positivity)
    have hAle : opRBound α * C_H * (2 * M_ext + 1) / α ≤ A_δ := by
      dsimp [A_δ]; linarith [show 0 ≤ C_S * ‖u₀‖ + ((C' + opRBound α) / α) * B_src by
        positivity [hCS_pos, hC'_pos, opRBound_pos α]]
    have hpow := hsub_pow hlt.le t.2.2; have hpow_nn := Real.rpow_nonneg (sub_nonneg.mpr hlt.le) α
    exact (hbd.trans_eq (by ring)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul hAle hpow hpow_nn hAδ_pos.le) dist_nonneg).trans
        (by rw [hδ_pow, Subtype.dist_eq]; norm_num))
  let u_fix := hΦ_contr.fixedPoint Φ
  exact ⟨extFun S hTδ u_fix.1, ⟨(continuous_extFun S hTδ u_fix.1).continuousOn, fun t ht ↦ by
      have hpt := congrArg (fun g : E ↦ g.1 ⟨t, ht⟩) hΦ_contr.fixedPoint_isFixedPt
      rw [extFun_eq S hTδ u_fix.1 ht, ← hpt]; rfl⟩,
    fun t ht ↦ by
      rw [extFun_eq S hTδ u_fix.1 (Icc_subset_Icc_right (by linarith) ht)]; exact u_fix.2.1 t ht⟩

/-- **Theorem 3.5** (`Local existence`, `main.tex:635–675`): for any $\alpha \in (0, 1)$,
$2 \le d \le 4$, bounded open $\Omega \subset \mathbb{R}^d$, $\eta \in \mathbb{R}^d$, and initial
datum $u_0 \in D^1(\Omega)$, there exist $T > 0$ and a unique mild solution $u$ on $[0, T]$. -/
theorem theorem3_5_burgers_local_existence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) :
    ∃ T > 0, ∃ u : ℝ → DScale S 1,
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u ∧
        ∀ v : ℝ → DScale S 1,
          IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ v →
            ∀ t ∈ Icc (0 : ℝ) T, u t = v t := by
  obtain ⟨δ, hδ, hstep⟩ := burgers_extension_of_bound hα0 hα1 S hΩ_bdd hd2 hd4 η
    (norm_nonneg u₀) u₀
  obtain ⟨u, hsol, _⟩ := hstep le_rfl (zero_isBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η u₀)
    fun _ _ ↦ le_rfl
  rw [zero_add] at hsol
  exact ⟨δ, hδ, u, hsol,
    fun v hv ↦ burgers_uniqueness_on hα0 hα1 S hΩ_bdd hd2 hd4 η hδ.le u₀ hsol hv⟩

end LocalWellPosedness

/-! ### Section 3: Lemma 3.6 (Local Extension) -/

section LocalExtension

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Lemma 3.6** (`Extension lemma`, `main.tex:676–741`): any mild solution $u$ on $[0, T]$
($T \ge 0$) extends uniquely to a mild solution $\tilde{u}$ on $[0, T + \delta]$ for some
$\delta > 0$. -/
theorem lemma3_6_burgers_extension {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d))
    {T : ℝ} (hT : 0 ≤ T) (u₀ : DScale S 1) {u : ℝ → DScale S 1}
    (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u) :
    ∃ δ > 0, ∃ u_ext : ℝ → DScale S 1,
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η (T + δ) u₀ u_ext ∧
        (∀ t ∈ Icc (0 : ℝ) T, u_ext t = u t) ∧
        (∀ v : ℝ → DScale S 1,
          IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η (T + δ) u₀ v →
            ∀ t ∈ Icc (0 : ℝ) (T + δ), u_ext t = v t) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨δ, hδ, hstep⟩ := burgers_extension_of_bound hα0 hα1 S hΩ_bdd hd2 hd4 η
    (le_max_right M₀ 0) u₀
  obtain ⟨u_ext, hsol, hagree⟩ := hstep hT hu fun τ hτ ↦ (hM₀ τ hτ).trans (le_max_left _ _)
  exact ⟨δ, hδ, u_ext, hsol, hagree,
    fun v hv ↦ burgers_uniqueness_on hα0 hα1 S hΩ_bdd hd2 hd4 η (add_nonneg hT hδ.le) u₀ hsol hv⟩

end LocalExtension

/-! ### Section 4: Blowup Dichotomy, Volterra Energy Bound, and Global Existence -/

section GlobalAndBlowup

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma lp2_sq (y : lp (fun _ : ℕ ↦ ℝ) 2) :
    Summable (fun k ↦ (y k) ^ 2) ∧ ‖y‖ ^ 2 = ∑' k : ℕ, (y k) ^ 2 :=
  ⟨by simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal),
   by simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) y⟩

private lemma d1_repr_sq_sum (S : DirichletSpectrum Ω) (u : DScale S 1) :
    Summable (fun k ↦ S.kappa k * (S.basis.repr u.val k) ^ 2) ∧
      (∑' k : ℕ, S.kappa k * (S.basis.repr u.val k) ^ 2) = ‖u‖ ^ 2 := by
  have h k : S.kappa k * (S.basis.repr u.val k) ^ 2 =
      ((dScaleHilbertBasis S zero_le_one).repr u k) ^ 2 := by
    rw [dScaleHilbertBasis_repr_apply, mul_pow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (S.kappa_all_pos k).le]
  simp_rw [h]; exact ⟨by simpa [HilbertBasis.repr_apply_apply] using
    (dScaleHilbertBasis S zero_le_one).summable_norm_sq_inner u,
    by rw [← (lp2_sq _).2, LinearIsometryEquiv.norm_map]⟩

private def mkLp2CLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E →ₗ[ℝ] ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ x, Summable (fun k ↦ (f x k) ^ 2) ∧ ∑' k, (f x k) ^ 2 ≤ (C * ‖x‖) ^ 2) :
    E →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun x := ⟨f x, (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr
        (by simpa [Real.norm_eq_abs, sq_abs] using (hf x).1)⟩
      map_add' _ _ := lp.ext <| funext fun _ ↦ congrFun (f.map_add _ _) _
      map_smul' _ _ := lp.ext <| funext fun _ ↦ congrFun (f.map_smul _ _) _ }
    C fun x ↦ (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
      (by rw [(lp2_sq _).2]; exact (hf x).2)

private abbrev d1CoeffCLM (S : DirichletSpectrum Ω) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hw : ∀ k, (w k) ^ 2 ≤ C ^ 2 * S.kappa k) : DScale S 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  mkLp2CLM ⟨⟨fun u k ↦ w k * S.basis.repr u.val k, fun _ _ ↦ funext fun _ ↦ by simp [mul_add]⟩,
    fun _ _ ↦ funext fun _ ↦ by simp [smul_eq_mul]; ring⟩ C hC fun u ↦
    have hp k : (w k * S.basis.repr u.val k) ^ 2 ≤
        C ^ 2 * (S.kappa k * (S.basis.repr u.val k) ^ 2) := (mul_pow _ _ 2).trans_le
      ((mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _)).trans_eq (by ring))
    have hs := ((d1_repr_sq_sum S u).1.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hp
    ⟨hs, (hs.tsum_le_tsum hp ((d1_repr_sq_sum S u).1.mul_left _)).trans_eq
      (by rw [tsum_mul_left, (d1_repr_sq_sum S u).2, mul_pow])⟩

private abbrev dOneToH1 (S : DirichletSpectrum Ω) : DScale S 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  d1CoeffCLM S (fun k ↦ Real.sqrt (1 + S.kappa k)) (Real.sqrt (1 + (S.kappa 0)⁻¹))
    (by positivity) fun k ↦ by
      have := S.kappa_all_pos k; have := S.kappa_pos
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith [(inv_mul_cancel₀ S.kappa_pos.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (S.kappa_mono k.zero_le) (by positivity))]

private lemma norm_le_norm_dOneToH1 (S : DirichletSpectrum Ω) (u : DScale S 1) :
    ‖u‖ ≤ ‖dOneToH1 S u‖ := (sq_le_sq₀ (norm_nonneg u) (norm_nonneg _)).mp <| by
  rw [(lp2_sq _).2, ← (d1_repr_sq_sum S u).2]
  refine (d1_repr_sq_sum S u).1.tsum_le_tsum (fun k ↦ ?_) (lp2_sq _).1
  change _ ≤ (Real.sqrt (1 + S.kappa k) * S.basis.repr u.val k) ^ 2
  rw [mul_pow, Real.sq_sqrt (by positivity [S.kappa_all_pos k])]
  nlinarith [sq_nonneg (S.basis.repr u.val k)]

private abbrev dOneToH1NegLap (S : DirichletSpectrum Ω) : DScale S 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  d1CoeffCLM S (fun k ↦ -(S.kappa k / Real.sqrt (1 + S.kappa k))) 1 zero_le_one fun k ↦ by
    have hk := S.kappa_all_pos k; rw [neg_sq, div_pow, Real.sq_sqrt (by positivity), one_pow,
      one_mul]; exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)

private def dNegToH1 (S : DirichletSpectrum Ω) : DNegScale S 1 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2 :=
  mkLp2CLM ⟨⟨fun w k ↦ (Real.sqrt (1 + S.kappa k))⁻¹ * w (dScaleBasisVec S 1 k),
    fun _ _ ↦ funext fun _ ↦ by simp [mul_add]⟩, fun _ _ ↦ funext fun _ ↦ by simp; ring⟩
    1 zero_le_one fun w ↦
    have hp k : ((Real.sqrt (1 + S.kappa k))⁻¹ * w (dScaleBasisVec S 1 k)) ^ 2 ≤
        (S.kappa k) ^ (-1 : ℝ) * w (dScaleBasisVec S 1 k) ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity [S.kappa_all_pos k]), Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (S.kappa_all_pos k) (by linarith)) (sq_nonneg _)
    have hs := (dNegScale_summable S 1 w).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hp
    ⟨hs, (hs.tsum_le_tsum hp (dNegScale_summable S 1 w)).trans_eq
      (by rw [← norm_sq_dNegScale S zero_le_one w, one_mul])⟩

private lemma inner_h1NegLap_add_dNeg_eq (S : DirichletSpectrum Ω) (u : DScale S 1)
    (w : DNegScale S 1) :
    ⟪dOneToH1NegLap S u + dNegToH1 S w, dOneToH1 S u⟫_ℝ = -‖u‖ ^ 2 + w u := by
  have h1 : HasSum (fun k ↦ -(S.kappa k * (S.basis.repr u.val k) ^ 2)) (-‖u‖ ^ 2) := by
    simpa only [← neg_mul, (d1_repr_sq_sum S u).2] using (d1_repr_sq_sum S u).1.hasSum.neg
  have h2 : HasSum (fun k ↦ S.basis.repr u.val k * w (dScaleBasisVec S 1 k)) (w u) := by
    refine ((dScaleHilbertBasis S zero_le_one).hasSum_repr u).mapL w |>.congr_fun fun k ↦ ?_
    rw [map_smul, dScaleHilbertBasis_apply, dScaleONB_def, map_smul,
      dScaleHilbertBasis_repr_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
      ← Real.rpow_add (S.kappa_all_pos k), show (1 / 2 : ℝ) + -(1 : ℝ) / 2 = 0 by norm_num,
      Real.rpow_zero, one_mul]
  refine (lp.inner_eq_tsum _ _).trans ((tsum_congr fun k ↦ ?_).trans (h1.add h2).tsum_eq)
  change (Real.sqrt (1 + S.kappa k) * S.basis.repr u.val k) * (-(S.kappa k /
    Real.sqrt (1 + S.kappa k)) * S.basis.repr u.val k +
    (Real.sqrt (1 + S.kappa k))⁻¹ * w (dScaleBasisVec S 1 k)) = _
  field_simp [(by positivity [S.kappa_all_pos k] : Real.sqrt (1 + S.kappa k) ≠ 0)]

private lemma scalar_ml_volterra {α ω τ : ℝ} (hα0 : 0 < α) (hτ : 0 ≤ τ) :
    Real.mittagLefflerOne α (ω * τ ^ α) = 1 + ω * riemannLiouvilleIntegral α 0
      (fun r ↦ Real.mittagLefflerOne α (ω * r ^ α)) τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · simp [Real.zero_rpow hα0.ne', Real.mittagLefflerOne_zero]
  have hp := prabhakarIntegral_prabhakarKernel_sub (ω := ω) (γ := 0) (σ := 1) hα0 hα0 zero_lt_one
    hτ_pos
  have hm := Real.mul_mittagLeffler_add_left hα0 1 (ω * τ ^ α)
  simp only [prabhakarIntegral_zero_gamma, sub_zero, zero_add, Real.prabhakarKernel_def,
    Real.prabhakar_one_gamma, sub_self, Real.rpow_zero, one_mul, Real.Gamma_one, inv_one,
    ← Real.mittagLefflerOne_def] at hp hm
  rw [hp, show α + 1 - 1 = α by ring]; linear_combination -hm

private lemma scalar_prab_volterra {α ω τ : ℝ} (hα0 : 0 < α) (hτ : 0 ≤ τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Icc 0 τ)) :
    prabhakarIntegral α α ω 1 0 h τ = riemannLiouvilleIntegral α 0 h τ +
      ω * riemannLiouvilleIntegral α 0 (prabhakarIntegral α α ω 1 0 h) τ := by
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos; · simp
  rw [← prabhakarIntegral_zero_gamma α α ω 0 (prabhakarIntegral α α ω 1 0 h) τ,
    prabhakarIntegral_prabhakarIntegral hα0 hα0 hα0 hh ⟨hτ_pos.le, le_rfl⟩, zero_add]
  suffices ω * prabhakarIntegral α (α + α) ω 1 0 h τ =
      prabhakarIntegral α α ω 1 0 h τ - riemannLiouvilleIntegral α 0 h τ by linarith
  rw [prabhakarIntegral_def, prabhakarIntegral_def, riemannLiouvilleIntegral_def, ← integral_sub
    (integrableOn_prabhakarKernel_smul_of_continuousOn hα0 hα0 hh)
    (hh.riemannLiouvilleIntegrable hα0), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  simp only [smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
    show (τ - r) ^ (α + α - 1) = (τ - r) ^ (α - 1) * (τ - r) ^ α by
      rw [← Real.rpow_add (sub_pos.mpr hr.2)]; congr 1; ring]
  linear_combination (τ - r) ^ (α - 1) * h r *
    Real.mul_mittagLeffler_add_left hα0 α (ω * (τ - r) ^ α)

/-- Uniform $D^1(\Omega)$ energy bound for Burgers mild solutions on $[0, T]$ via
`caputo_volterra_energy_nonpos` and the skew-symmetry `burgersSource_self_eq_zero`:
$\|u(t)\|_{D^1(\Omega)} \le \sqrt{1 + \theta_0^{-1}} \|u_0\|_{D^1(\Omega)}$ for all
$t \in [0, T]$. -/
theorem burgers_mild_norm_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (S : DirichletSpectrum Ω)
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hd2 : 2 ≤ d) (hd4 : d ≤ 4)
    (η : EuclideanSpace ℝ (Fin d)) {T : ℝ} (hT : 0 ≤ T) (u₀ : DScale S 1)
    {u : ℝ → DScale S 1} (hu : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u) :
    ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖u₀‖ := by
  have : CompleteSpace (DScale S 1) := completeSpace_dScale S zero_le_one
  let H := burgersSource S hΩ_bdd hd2 hd4 η; let y τ := dOneToH1 S (u τ)
  let ψ τ := dOneToH1NegLap S (u τ) + dNegToH1 S (H (u τ))
  have hH_cont := continuous_burgersSource S hΩ_bdd hd2 hd4 η
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := ((dOneToH1NegLap S).continuous.comp_continuousOn
    hu.continuousOn).add
    (((dNegToH1 S).continuous.comp hH_cont).comp_continuousOn hu.continuousOn)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.continuousOn
  obtain ⟨hmeas_H, _, _, hB_H⟩ :=
    source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η hu.continuousOn hM₀
  have hy_volterra (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) T) :
      y τ = y 0 + riemannLiouvilleIntegral α 0 ψ τ := by
    apply lp.ext; funext k
    let c := 1 + S.kappa k; let w := Real.sqrt c; let ω := -S.kappa k / c
    let hk_fun s := H (u s) (dScaleBasisVec S 1 k)
    let L_k := (innerSL ℝ (S.basis k)).comp (dScaleToLp S zero_le_one)
    have hLk v : L_k v = S.basis.repr v.val k := by
      simp [L_k, dScaleToLp_apply, S.basis.repr_apply_apply]
    have hmode {r : ℝ} (hr : r ∈ Icc (0 : ℝ) T) : S.basis.repr (u r).val k =
        Real.mittagLefflerOne α (ω * r ^ α) * S.basis.repr u₀.val k +
          c⁻¹ * prabhakarIntegral α α ω 1 0 hk_fun r := by
      have hm := congrArg L_k (hu.eq_mild hr)
      rw [map_add, hLk, hLk, opS_val_repr, max_eq_left hr.1, duhamelOpR_def,
        ← L_k.intervalIntegral_comp_comm (opRNeg1_int hα0 hα1 S hr.1 hr.2 hmeas_H hB_H)] at hm
      rw [hm, prabhakarIntegral_eq_intervalIntegral hr.1, ← intervalIntegral.integral_const_mul,
        show -S.kappa k * r ^ α / c = ω * r ^ α by dsimp [ω]; ring]
      congr 1; simp_rw [intervalIntegral.integral_of_le hr.1, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hLk, opRNeg_val_repr, smul_eq_mul, Real.prabhakarKernel_def, Real.prabhakar_one_gamma,
        ite_eq_right_iff.mpr fun h ↦ absurd (sub_pos.mpr hs.2) (not_lt.mpr h),
        show -S.kappa k * (r - s) ^ α / c = ω * (r - s) ^ α by dsimp [ω]; ring]
      dsimp only [hk_fun, H]; ring
    have hhk : ContinuousOn hk_fun (Icc 0 τ) := ((ContinuousLinearMap.apply ℝ ℝ
      (dScaleBasisVec S 1 k)).continuous.comp hH_cont).comp_continuousOn
      (hu.continuousOn.mono (Icc_subset_Icc_right hτ.2))
    let g₁ r := Real.mittagLefflerOne α (ω * r ^ α); let g₂ := prabhakarIntegral α α ω 1 0 hk_fun
    have hi1 : ContinuousOn g₁ (Icc 0 τ) := ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα0.le))).continuousOn
    have hi2 : ContinuousOn g₂ (Icc 0 τ) := continuousOn_prabhakarIntegral hα0 hα0 hτ.1 hhk
    have hrl : (riemannLiouvilleIntegral α 0 ψ τ) k = riemannLiouvilleIntegral α 0
        ((ω * (S.basis.repr u₀.val k * w)) • g₁ +
          (ω * (w * c⁻¹)) • g₂ + (w * c⁻¹) • hk_fun) τ := by
      let E_k : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] ℝ := innerSL ℝ (lp.single 2 k (1 : ℝ))
      have hEk f : E_k f = f k := by simp [E_k, lp.inner_single_left]
      have hc := E_k.integral_comp_comm
        ((hψ_cont.mono (Icc_subset_Icc_right hτ.2)).riemannLiouvilleIntegrable hα0)
      rw [hEk, ← riemannLiouvilleIntegral_def] at hc; rw [← hc, riemannLiouvilleIntegral_def]
      refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
      have hk_pos : 0 < c := by positivity [S.kappa_all_pos k]
      rw [map_smul, hEk, smul_eq_mul, smul_eq_mul]; congr 1
      change -(S.kappa k / w) * S.basis.repr (u r).val k +
        w⁻¹ * H (u r) (dScaleBasisVec S 1 k) = _
      rw [hmode ⟨hr.1.le, hr.2.le.trans hτ.2⟩]
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ω, hk_fun, g₁, g₂]
      field_simp [(by positivity : w ≠ 0), hk_pos.ne']; rw [Real.sq_sqrt hk_pos.le]; ring
    have hint {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 τ)) (a : ℝ) :=
      (hf.const_smul a).riemannLiouvilleIntegrable hα0
    rw [lp.coeFn_add, Pi.add_apply, hrl, riemannLiouvilleIntegral_add ((hint hi1 _).add
      (hint hi2 _)) (hint hhk _), riemannLiouvilleIntegral_add (hint hi1 _) (hint hi2 _)]
    simp_rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    rw [show y 0 k = w * S.basis.repr u₀.val k by
        change w * S.basis.repr (u 0).val k = _; rw [hu.zero_eq hT],
      show y τ k = w * S.basis.repr (u τ).val k from rfl, hmode hτ,
      scalar_ml_volterra (ω := ω) hα0 hτ.1, scalar_prab_volterra (ω := ω) hα0 hτ.1 hhk]
    dsimp only [g₁, g₂]; ring
  intro t ht
  have he := caputo_volterra_energy_nonpos hα0 hα1 ht.1 (y 0)
    (hψ_cont.mono (Icc_subset_Icc_right ht.2)) fun r hr ↦ by
      rw [← hy_volterra r (Icc_subset_Icc_right ht.2 hr)]
      dsimp only [ψ, y]; rw [inner_h1NegLap_add_dNeg_eq, burgersSource_self_eq_zero, add_zero]
      exact neg_nonpos.mpr (sq_nonneg _)
  rw [← hy_volterra t ht, show y 0 = dOneToH1 S u₀ by dsimp only [y]; rw [hu.zero_eq hT]] at he
  exact (norm_le_norm_dOneToH1 S (u t)).trans <| he.trans <| ((dOneToH1 S).le_opNorm u₀).trans <|
    mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (by positivity) _)
      (norm_nonneg _)

/-- **Theorem 3.7** (`Blowup alternative`, `main.tex:742–810`): for any maximal mild solution
$u$ on $[0, T_{\max})$ ($0 < T_{\max} \le \infty$), either $T_{\max} = \infty$ or
$\|u(t)\|_{D^1(\Omega)} \to \infty$ as $t \to T_{\max}^-$ (and by `burgers_mild_norm_le`,
no finite-time bounded blowup can occur). -/
theorem theorem3_7_burgers_blowup_alternative {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d))
    (u₀ : DScale S 1) (T_max : WithTop ℝ) (hTmax : 0 < T_max) (u : ℝ → DScale S 1)
    (hu_sol : ∀ {T : ℝ}, 0 ≤ T → (T : WithTop ℝ) < T_max →
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u)
    (hu_max : ∀ {T : ℝ}, 0 ≤ T → ∀ {v : ℝ → DScale S 1},
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ v → (T : WithTop ℝ) ≤ T_max) :
    T_max = ⊤ ∨ ∃ T₀ : ℝ, T_max = T₀ ∧ Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T₀) atTop := by
  cases T_max with
  | top => exact Or.inl rfl
  | coe T₀ =>
    exfalso; have : CompleteSpace (DScale S 1) := completeSpace_dScale S zero_le_one
    have hT₀_pos : 0 < T₀ := WithTop.coe_pos.mp hTmax
    have hu_lt {T : ℝ} (hT : 0 ≤ T) (hTT₀ : T < T₀) := hu_sol hT (WithTop.coe_lt_coe.mpr hTT₀)
    let M₀ := Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖u₀‖
    have hM₀ t (ht : t ∈ Ico (0 : ℝ) T₀) : ‖u t‖ ≤ M₀ :=
      burgers_mild_norm_le hα0 hα1 S hΩ_bdd hd2 hd4 η ht.1 u₀ (hu_lt ht.1 ht.2) t ⟨ht.1, le_rfl⟩
    obtain ⟨C_S, _, hCS⟩ := norm_opS_sub_le hα0 hα1 S zero_le_one
    obtain ⟨C', hC'_pos, hRNeg⟩ :=
      opNorm_opRNeg_sub_le hα0 hα1 S zero_le_one zero_le_one (by norm_num)
    obtain ⟨C_H, hCH_pos, hCH⟩ := eq18_burgers_local_lipschitz S hΩ_bdd hd2 hd4 η
    let K := C_S * ‖u₀‖ + ((C' + opRBound α) / α) * (C_H * (M₀ + 1) * M₀)
    have hK_nn : 0 ≤ K := by positivity [opRBound_pos α]
    have hmod {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T₀ : t₂ < T₀) :
        ‖u t₂ - u t₁‖ ≤ K * (t₂ - t₁) ^ α := by
      have hs := hu_lt (ht₁.trans ht₁₂) ht₂T₀
      obtain ⟨hm, _⟩ := source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η
        hs.continuousOn fun τ hτ ↦ hM₀ τ ⟨hτ.1, hτ.2.trans_lt ht₂T₀⟩
      rw [hs.eq_mild ⟨ht₁.trans ht₁₂, le_rfl⟩, hs.eq_mild ⟨ht₁, ht₁₂⟩]
      exact norm_opS_add_duhR_sub_le hα0 hα1 S hC'_pos hCS hRNeg u₀ hm (fun τ hτ ↦
        norm_burgersSource_le_of_le hCH hCH_pos (hM₀ τ ⟨hτ.1, hτ.2.trans_lt ht₂T₀⟩)) ht₁ ht₁₂ le_rfl
    let tseq (n : ℕ) : ℝ := T₀ - T₀ / ((n : ℝ) + 2)
    have htseq_mem n : tseq n ∈ Ico (0 : ℝ) T₀ :=
      ⟨sub_nonneg.mpr (div_le_self hT₀_pos.le (by linarith)), sub_lt_self T₀ (by positivity)⟩
    have htseq_lim : Tendsto tseq atTop (𝓝 T₀) := by
      simpa [tseq, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using tendsto_const_nhds.sub
        ((tendsto_const_div_atTop_nhds_zero_nat T₀).comp (tendsto_add_atTop_nat 2))
    have hcauchy : CauchySeq (fun n ↦ u (tseq n)) := Metric.cauchySeq_iff'.mpr fun ε hε ↦ by
      let δ := (ε / (K + 1)) ^ (1 / α); have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := (htseq_lim.eventually (Ioo_mem_nhds (sub_lt_self T₀ hδ)
        (lt_add_one T₀))).exists_forall_of_atTop
      refine ⟨N, fun n hn ↦ ?_⟩
      have hle : tseq N ≤ tseq n := sub_le_sub_left (div_le_div_of_nonneg_left hT₀_pos.le
        (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 2)) T₀
      have hδp : K * δ ^ α < ε := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one,
          ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith [hK_nn, hε]
      rw [dist_eq_norm]; exact (hmod (htseq_mem N).1 hle (htseq_mem n).2).trans_lt <|
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hle)
          (by linarith [(hN N le_rfl).1, (htseq_mem n).2]) hα0.le) hK_nn).trans_lt hδp
    obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    let u_ext t := if t < T₀ then u t else u_lim
    have hu_ext_eq {t : ℝ} (ht : t ∈ Ico (0 : ℝ) T₀) : u_ext t = u t :=
      ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
    have hu_ext_T₀ : u_ext T₀ = u_lim := ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl T₀)
    have hu_ext_cont : ContinuousOn u_ext (Icc 0 T₀) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
      · rw [ht_eq]
        have h0 : ContinuousAt (fun s : ℝ ↦ K * (T₀ - s) ^ α) T₀ := continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inr hα0.le))
        rw [ContinuousAt, sub_self, Real.zero_rpow hα0.ne', mul_zero] at h0
        refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
          norm_nonneg _) ?_ (h0.mono_left nhdsWithin_le_nhds))
        filter_upwards [self_mem_nhdsWithin] with s hs
        rcases eq_or_lt_of_le hs.2 with hs_eq | hs_lt; · simp [hs_eq, Real.zero_rpow hα0.ne']
        rw [hu_ext_eq ⟨hs.1, hs_lt⟩, hu_ext_T₀, norm_sub_rev]
        refine le_of_tendsto (hu_lim.sub tendsto_const_nhds).norm ?_
        filter_upwards [htseq_lim.eventually (le_mem_nhds hs_lt)] with n hn
        exact (hmod hs.1 hn (htseq_mem n).2).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (sub_nonneg.mpr hn) (by linarith [(htseq_mem n).2]) hα0.le) hK_nn)
      · have hT₁ : t < (t + T₀) / 2 ∧ (t + T₀) / 2 < T₀ := ⟨by linarith, by linarith⟩
        rw [ContinuousWithinAt, hu_ext_eq ⟨ht.1, ht_lt⟩,
          ← nhdsWithin_inter_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hT₁.1))]
        refine (((hu_lt (by linarith [ht.1]) hT₁.2).continuousOn.continuousWithinAt
          ⟨ht.1, hT₁.1.le⟩).mono fun _ (hs : _ ∈ Iio ((t + T₀) / 2) ∩ Icc 0 T₀) ↦
            ⟨hs.2.1, hs.1.le⟩).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hu_ext_eq ⟨hs.2.1, hs.1.trans hT₁.2⟩).symm
    obtain ⟨hmeas_ext, _, _, hB_ext⟩ := source_aestronglyMeasurable_and_bound S hΩ_bdd hd2 hd4 η
      (M := M₀ + ‖u_lim‖) hu_ext_cont fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.2 with hτ_eq | hlt
        · rw [hτ_eq, hu_ext_T₀]; exact le_add_of_nonneg_left (by positivity)
        · exact (hu_ext_eq ⟨hτ.1, hlt⟩).symm ▸ (hM₀ τ ⟨hτ.1, hlt⟩).trans
            (by linarith [norm_nonneg u_lim])
    have hu_ext_lt {r : ℝ} (hr0 : 0 ≤ r) (hrT : r < T₀) : u r = opS1 hα0 hα1 S r u₀ +
        duhR hα0 hα1 S (fun τ ↦ burgersSource S hΩ_bdd hd2 hd4 η (u_ext τ)) r :=
      ((hu_lt hr0 hrT).eq_mild ⟨hr0, le_rfl⟩).trans <| congrArg (opS1 hα0 hα1 S r u₀ + ·)
        (duhR_source_congr hα0 hα1 S hΩ_bdd hd2 hd4 η hr0 fun _ hτ ↦
          (hu_ext_eq ⟨hτ.1, hτ.2.trans_lt hrT⟩).symm)
    have hu_ext_mild : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T₀ u₀ u_ext :=
      ⟨hu_ext_cont, fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
        · have hTseq : Tendsto tseq atTop (𝓝[Icc 0 T₀] T₀) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htseq_lim
              (Eventually.of_forall fun n ↦ ⟨(htseq_mem n).1, (htseq_mem n).2.le⟩)
          rw [ht_eq, hu_ext_T₀]
          exact tendsto_nhds_unique hu_lim ((((continuous_opS_apply hα0 hα1 S zero_le_one
            u₀).continuousWithinAt.tendsto.comp hTseq).add (((continuousOn_duhamelOpR hα0 hα1 S
              zero_le_one zero_le_one (by norm_num) hmeas_ext hB_ext).continuousWithinAt
                ⟨hT₀_pos.le, le_rfl⟩).tendsto.comp hTseq)).congr
              fun n ↦ (hu_ext_lt (htseq_mem n).1 (htseq_mem n).2).symm)
        · rw [hu_ext_eq ⟨ht.1, ht_lt⟩, hu_ext_lt ht.1 ht_lt]⟩
    obtain ⟨δ, hδ_pos, u_ext₂, hu_ext₂, _⟩ := lemma3_6_burgers_extension hα0 hα1 S hΩ_bdd hd2 hd4
      η hT₀_pos.le u₀ hu_ext_mild
    linarith [WithTop.coe_le_coe.mp (hu_max (add_nonneg hT₀_pos.le hδ_pos.le) hu_ext₂)]

/-- **Global well-posedness** of the fractional GBBM equation with Burgers nonlinearity:
for every $u_0 \in D^1(\Omega)$ and $d \in \{2, 3, 4\}$, there exists a unique global mild
solution $u : \mathbb{R} \to D^1(\Omega)$ on $[0, T]$ for all $T \ge 0$, satisfying the uniform
bound $\|u(t)\|_{D^1(\Omega)} \le \sqrt{1 + \theta_0^{-1}} \|u_0\|_{D^1(\Omega)}$. -/
theorem burgers_global_existence {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (S : DirichletSpectrum Ω) (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hd2 : 2 ≤ d) (hd4 : d ≤ 4) (η : EuclideanSpace ℝ (Fin d)) (u₀ : DScale S 1) :
    ∃ u : ℝ → DScale S 1,
      (∀ {T : ℝ}, 0 ≤ T → IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u) ∧
      (∀ {T : ℝ}, 0 ≤ T → ∀ v : ℝ → DScale S 1,
        IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ v →
          ∀ t ∈ Icc (0 : ℝ) T, u t = v t) ∧
      (∀ t ≥ 0, ‖u t‖ ≤ Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖u₀‖) := by
  let M₀ := Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖u₀‖
  obtain ⟨δ₀, hδ₀_pos, hstep_ext⟩ := burgers_extension_of_bound hα0 hα1 S hΩ_bdd hd2 hd4 η
    (by positivity : 0 ≤ M₀) u₀
  have hstep (n : ℕ) : ∃ un : ℝ → DScale S 1,
      IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η ((n : ℝ) * δ₀) u₀ un := by
    induction n with
    | zero => exact ⟨_, by simpa using zero_isBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η u₀⟩
    | succ n ih =>
      obtain ⟨un, hun⟩ := ih; have hn0 : 0 ≤ (n : ℝ) * δ₀ := by positivity
      obtain ⟨u_ext, hu_ext, _⟩ := hstep_ext hn0 hun
        (burgers_mild_norm_le hα0 hα1 S hΩ_bdd hd2 hd4 η hn0 u₀ hun)
      exact ⟨u_ext, by simpa [add_mul] using hu_ext⟩
  choose U hU_sol using hstep; let idx (t : ℝ) := Nat.floor (max t 0 / δ₀) + 1
  have hidx_gt t : t < (idx t : ℝ) * δ₀ := (le_max_left t 0).trans_lt <| by
    simpa only [idx, Nat.cast_add, Nat.cast_one] using
      (div_lt_iff₀ hδ₀_pos).mp (Nat.lt_floor_add_one (max t 0 / δ₀))
  let u t := U (idx t) t
  have hu_sol {T : ℝ} (hT : 0 ≤ T) : IsBurgersMildSolution hα0 hα1 S hΩ_bdd hd2 hd4 η T u₀ u := by
    have hu_eq t (ht : t ∈ Icc (0 : ℝ) T) : u t = U (idx T) t :=
      (burgers_uniqueness_on hα0 hα1 S hΩ_bdd hd2 hd4 η (by positivity) u₀
        ((hU_sol (idx T)).mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right
          (Nat.floor_mono (div_le_div_of_nonneg_right (max_le_max_right 0 ht.2) hδ₀_pos.le)) 1))
          hδ₀_pos.le)) (hU_sol (idx t)) t ⟨ht.1, (hidx_gt t).le⟩).symm
    have hN := (hU_sol (idx T)).mono (hidx_gt T).le
    exact ⟨hN.continuousOn.congr hu_eq, fun t ht ↦ ((hu_eq t ht).trans (hN.eq_mild ht)).trans <|
      congrArg (opS1 hα0 hα1 S t u₀ + ·) (duhR_source_congr hα0 hα1 S hΩ_bdd hd2 hd4 η ht.1
        fun τ hτ ↦ (hu_eq τ ⟨hτ.1, hτ.2.trans ht.2⟩).symm)⟩
  exact ⟨u, hu_sol,
    fun {T} hT v hv ↦ burgers_uniqueness_on hα0 hα1 S hΩ_bdd hd2 hd4 η hT u₀ (hu_sol hT) hv,
    fun t ht ↦ burgers_mild_norm_le hα0 hα1 S hΩ_bdd hd2 hd4 η ht u₀ (hu_sol ht) t ⟨ht, le_rfl⟩⟩

end GlobalAndBlowup

/-! ### Section 5: Non-Vacuity Witness on $B(0, 1) \subset \mathbb{R}^2$ -/

section NonVacuity

/-- Non-vacuity witness on $\Omega = B(0, 1) \subset \mathbb{R}^2$ with $\alpha = 1/2$,
$\eta = e_0$, and nonzero smooth initial datum `bumpDScaleOne S`. -/
theorem unitBall_burgers_witness :
    ∃ (S : DirichletSpectrum (unitBallOpen 2)) (u : ℝ → DScale S 1),
      bumpDScaleOne S ≠ 0 ∧
      (∀ {T : ℝ}, 0 ≤ T →
        IsBurgersMildSolution (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
          S (isBounded_unitBallOpen 2) le_rfl (by norm_num) (EuclideanSpace.single 0 (1 : ℝ))
          T (bumpDScaleOne S) u) ∧
      u 0 = bumpDScaleOne S ∧
      (∀ t ≥ 0, ‖u t‖ ≤ Real.sqrt (1 + (S.kappa 0)⁻¹) * ‖bumpDScaleOne S‖) := by
  obtain ⟨S⟩ := nonempty_dirichletSpectrum (d := 2) (by norm_num) (isBounded_unitBallOpen 2)
    (nonempty_unitBallOpen 2)
  obtain ⟨u, hsol, _, hbd⟩ := burgers_global_existence
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) S
    (isBounded_unitBallOpen 2) le_rfl (by norm_num) (EuclideanSpace.single 0 (1 : ℝ))
    (bumpDScaleOne S)
  exact ⟨S, u, bumpDScaleOne_ne_zero S, hsol, (hsol le_rfl).zero_eq le_rfl, hbd⟩

end NonVacuity

end Papers.arxiv_2108_07681
