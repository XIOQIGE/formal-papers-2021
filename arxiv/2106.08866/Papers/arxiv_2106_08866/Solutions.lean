module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasilii V. Kurta, "A Liouville comparison
   principle for solutions of semilinear elliptic second-order partial differential
   inequalities", arXiv:2106.08866 (v1), https://arxiv.org/abs/2106.08866. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08866.Defs

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Distributional Energy Pairing and Entire Solutions

This module formalizes the distributional energy pairing and entire solutions of second-order
divergence-form semilinear elliptic partial differential inequalities
`Lu + |u|^{q-1}u \le Lv + |v|^{q-1}v` on `\mathbb{R}^n` (`arXiv:2106.08866v1`).

## Main declarations

* `Papers.arxiv_2106_08866.energyPairing`: distributional energy pairing
  `\int_{\mathbb{R}^n} \langle a^{1/2}\nabla u, a^{1/2}\nabla \zeta \rangle \, dx` for
  `u \in W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` and `\zeta \in C_c^\infty(\mathbb{R}^n)`.
* `Papers.arxiv_2106_08866.IsEntireSolution`: entire weak solutions `(u, v)` of
  `Lu + |u|^{q-1}u \le Lv + |v|^{q-1}v` on `\mathbb{R}^n`.
* `Papers.arxiv_2106_08866.isEntireSolution_sub`: difference inequality form for `q > 0`.
* `Papers.arxiv_2106_08866.exists_isEntireSolution_witness`: explicit non-vacuity witness
  of a nontrivial entire solution pair `(u, v)` with `v < u` everywhere.

## Source correspondence

* `main.tex` (`arXiv:2106.08866v1`), Section 1 (Definitions 3--4).
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2106_08866

/-! ### Energy pairing and entire solutions -/

private theorem fderiv_single_norm_le {n : ℕ} (f : E n → ℝ) (x : E n) (i : Fin n) :
    |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f x‖ := by
  have h1 : ‖fderiv ℝ f x (EuclideanSpace.single i 1)‖ ≤
      ‖fderiv ℝ f x‖ * ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ ≤ 1 := by simp [PiLp.norm_single]
  exact le_trans (by simpa using h1) (mul_le_of_le_one_right (norm_nonneg _) h2)

private theorem exists_ball_containing_tsupport {n : ℕ} (ζ : E n → ℝ)
    (hcpt : HasCompactSupport ζ) : ∃ R : ℝ, 0 < R ∧ tsupport ζ ⊆ Metric.ball (0 : E n) R := by
  obtain ⟨R, hR⟩ := hcpt.isCompact.isBounded.subset_ball (0 : E n)
  exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩

private def ballContainingSupport {n : ℕ} (ζ : E n → ℝ) (hcpt : HasCompactSupport ζ) :
    Opens (E n) :=
  ⟨Metric.ball (0 : E n) (exists_ball_containing_tsupport ζ hcpt).choose, Metric.isOpen_ball⟩

private theorem isPreconnected_ballContainingSupport {n : ℕ} (ζ : E n → ℝ)
    (hcpt : HasCompactSupport ζ) :
    IsPreconnected ((ballContainingSupport ζ hcpt : Opens (E n)) : Set (E n)) :=
  (convex_ball (0 : E n) _).isPreconnected

private theorem isBounded_ballContainingSupport {n : ℕ} (ζ : E n → ℝ)
    (hcpt : HasCompactSupport ζ) :
    Bornology.IsBounded ((ballContainingSupport ζ hcpt : Opens (E n)) : Set (E n)) :=
  Metric.isBounded_ball

private theorem nonempty_ballContainingSupport {n : ℕ} (ζ : E n → ℝ)
    (hcpt : HasCompactSupport ζ) :
    ((ballContainingSupport ζ hcpt : Opens (E n)) : Set (E n)).Nonempty :=
  ⟨0, Metric.mem_ball_self (exists_ball_containing_tsupport ζ hcpt).choose_spec.1⟩

private theorem tsupport_subset_ballContainingSupport {n : ℕ} (ζ : E n → ℝ)
    (hcpt : HasCompactSupport ζ) :
    tsupport ζ ⊆ ((ballContainingSupport ζ hcpt : Opens (E n)) : Set (E n)) :=
  (exists_ball_containing_tsupport ζ hcpt).choose_spec.2

private theorem integrable_weightedGrad_inner {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) {q : ℝ} {Q : Opens (E n)}
    (hb : Bornology.IsBounded (Q : Set (E n))) (w : WLq a ha q Q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) :
    Integrable (fun x ↦ ⟪(WLq.weightedGrad w : E n → E n) x,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ)
      (volume.restrict (Q : Set (E n))) := by
  have hK : IsCompact (closure (Q : Set (E n))) := hb.isCompact_closure
  obtain ⟨M, hM⟩ := locallyBounded_sqrtCoeff ha (closure (Q : Set (E n))) hK
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn (hζ.continuous_fderiv (by simp)).continuousOn
  have hfin : Fact (volume (Q : Set (E n)) < ⊤) := ⟨hb.measure_lt_top⟩
  have hψ_lp : MemLp (weightedGradFun a ζ) 2 (volume.restrict (Q : Set (E n))) := by
    refine MemLp.of_bound (aestronglyMeasurable_weightedGradFun ha ζ).restrict
      ((Fintype.card (Fin n) : ℝ) ^ 2 * max M 0 * max D 0) ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    have hxK : x ∈ closure (Q : Set (E n)) := subset_closure hx
    have hsq : ‖weightedGradFun a ζ x‖ ^ 2 ≤
        ((Fintype.card (Fin n) : ℝ) ^ 2 * max M 0 * max D 0) ^ 2 := by
      simp only [weightedGradFun_def, EuclideanSpace.norm_sq_eq, Matrix.toEuclideanCLM_apply_apply,
        Real.norm_eq_abs, sq_abs]
      have hrow : ∀ i : Fin n,
          (∑ j : Fin n, sqrtCoeff a x i j * gradVec ζ x j) ^ 2 ≤
            ((Fintype.card (Fin n) : ℝ) * max M 0 * max D 0) ^ 2 := fun i ↦ by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |∑ j : Fin n, sqrtCoeff a x i j * gradVec ζ x j|
            ≤ ∑ j : Fin n, |sqrtCoeff a x i j * gradVec ζ x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, max M 0 * max D 0 := Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul ((hM x hxK i j).trans (le_max_left _ _))
                ((fderiv_single_norm_le ζ x j).trans ((hD x hxK).trans (le_max_left _ _)))
                (abs_nonneg _) (le_max_right _ _)
          _ = (Fintype.card (Fin n) : ℝ) * max M 0 * max D 0 := by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      calc ∑ i : Fin n, (∑ j : Fin n, sqrtCoeff a x i j * gradVec ζ x j) ^ 2
          ≤ (Fintype.card (Fin n) : ℝ) *
              ((Fintype.card (Fin n) : ℝ) * max M 0 * max D 0) ^ 2 :=
            (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (by
              simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
        _ ≤ ((Fintype.card (Fin n) : ℝ) ^ 2 * max M 0 * max D 0) ^ 2 := by
            have hc : (Fintype.card (Fin n) : ℝ) ≤ (Fintype.card (Fin n) : ℝ) ^ 2 := by
              exact_mod_cast Nat.le_self_pow (by norm_num) (Fintype.card (Fin n))
            nlinarith [sq_nonneg ((Fintype.card (Fin n) : ℝ) * max M 0 * max D 0)]
    exact le_of_sq_le_sq hsq (by positivity)
  refine (L2.integrable_inner (WLq.weightedGrad w) (hψ_lp.toLp (weightedGradFun a ζ))).congr ?_
  filter_upwards [hψ_lp.coeFn_toLp] with x hx; rw [hx]; rfl

/-- The distributional energy pairing `\int_{\mathbb{R}^n} \langle a^{1/2}\nabla u,
a^{1/2}\nabla \zeta \rangle \, dx` for `u \in W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` and a
compactly supported smooth test function `\zeta \in C_c^\infty(\mathbb{R}^n)`. -/
def energyPairing {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q)
    (ζ : E n → ℝ) (_ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) : ℝ :=
  let Q := ballContainingSupport ζ hcpt
  ∫ x in (Q : Set (E n)),
    ⟪(WLq.weightedGrad (u.localRep Q (isPreconnected_ballContainingSupport ζ hcpt)
        (isBounded_ballContainingSupport ζ hcpt)
        (nonempty_ballContainingSupport ζ hcpt)) : E n → E n) x,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ

private theorem setIntegral_pairing_eq_of_subset {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q)
    {ζ : E n → ℝ} {Q₁ Q₂ : Opens (E n)}
    (hQ : Q₁ ≤ Q₂) (hsupp : tsupport ζ ⊆ (Q₁ : Set (E n)))
    (hc₁ : IsPreconnected (Q₁ : Set (E n))) (hb₁ : Bornology.IsBounded (Q₁ : Set (E n)))
    (hn₁ : (Q₁ : Set (E n)).Nonempty)
    (hc₂ : IsPreconnected (Q₂ : Set (E n))) (hb₂ : Bornology.IsBounded (Q₂ : Set (E n)))
    (hn₂ : (Q₂ : Set (E n)).Nonempty) :
    ∫ x in (Q₁ : Set (E n)),
      ⟪(WLq.weightedGrad (u.localRep Q₁ hc₁ hb₁ hn₁) : E n → E n) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ =
    ∫ x in (Q₂ : Set (E n)),
      ⟪(WLq.weightedGrad (u.localRep Q₂ hc₂ hb₂ hn₂) : E n → E n) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ := by
  have h1 : ∫ x in (Q₁ : Set (E n)),
      ⟪(WLq.weightedGrad (u.localRep Q₁ hc₁ hb₁ hn₁) : E n → E n) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ =
      ∫ x in (Q₁ : Set (E n)),
        ⟪(WLq.weightedGrad (u.localRep Q₂ hc₂ hb₂ hn₂) : E n → E n) x,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ := by
    refine integral_congr_ae ?_
    have hres := WLq.weightedGrad_restrict_ae hQ (u.localRep Q₂ hc₂ hb₂ hn₂)
    rw [u.restrict_eq hQ hc₁ hb₁ hn₁ hc₂ hb₂ hn₂] at hres
    filter_upwards [hres] with x hx; rw [hx]
  rw [h1]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Q₂.isOpen.measurableSet hQ
    fun x hx ↦ ?_).symm
  have hev : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun hmem ↦ hx.2 (hsupp hmem))
  have hgrad : gradVec ζ x = 0 := by ext i; simp [hev.fderiv_eq]
  simp [hgrad]

/-- `energyPairing` may be evaluated over any bounded preconnected nonempty open set containing
`tsupport ζ`. -/
theorem energyPairing_eq_integral {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q)
    {ζ : E n → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ)
    (Q : Opens (E n)) (hc : IsPreconnected (Q : Set (E n)))
    (hb : Bornology.IsBounded (Q : Set (E n))) (hn : (Q : Set (E n)).Nonempty)
    (hsupp : tsupport ζ ⊆ (Q : Set (E n))) :
    energyPairing u ζ hζ hcpt =
      ∫ x in (Q : Set (E n)),
        ⟪(WLq.weightedGrad (u.localRep Q hc hb hn) : E n → E n) x,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ := by
  obtain ⟨R, hR⟩ := ((isBounded_ballContainingSupport ζ hcpt).union hb).subset_ball (0 : E n)
  let Q₃ : Opens (E n) := ⟨Metric.ball (0 : E n) (max R 1), Metric.isOpen_ball⟩
  have hc₃ : IsPreconnected (Q₃ : Set (E n)) := (convex_ball (0 : E n) _).isPreconnected
  have hb₃ : Bornology.IsBounded (Q₃ : Set (E n)) := Metric.isBounded_ball
  have hn₃ : (Q₃ : Set (E n)).Nonempty := ⟨0, Metric.mem_ball_self (by positivity)⟩
  exact (setIntegral_pairing_eq_of_subset u
    (Set.subset_union_left.trans (hR.trans (Metric.ball_subset_ball (le_max_left R 1))))
    (tsupport_subset_ballContainingSupport ζ hcpt) (isPreconnected_ballContainingSupport ζ hcpt)
    (isBounded_ballContainingSupport ζ hcpt) (nonempty_ballContainingSupport ζ hcpt)
    hc₃ hb₃ hn₃).trans
    (setIntegral_pairing_eq_of_subset u
      (Set.subset_union_right.trans (hR.trans (Metric.ball_subset_ball (le_max_left R 1))))
      hsupp hc hb hn hc₃ hb₃ hn₃).symm

/-- For a global smooth function `f \in C^\infty(\mathbb{R}^n)`, `energyPairing` equals the
classical divergence-form integral
`\int_{\mathbb{R}^n} \sum_{i,j} a_{ij} \partial_i f \partial_j \zeta \, dx`. -/
theorem energyPairing_ofContDiff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    energyPairing (WLqLoc.ofContDiff ha q f hf) ζ hζ hcpt =
      ∫ x, ∑ i : Fin n, ∑ j : Fin n,
        a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
          (fderiv ℝ ζ x (EuclideanSpace.single j 1)) := by
  let Q := ballContainingSupport ζ hcpt
  have hb := isBounded_ballContainingSupport ζ hcpt
  have hc := isPreconnected_ballContainingSupport ζ hcpt
  have hn := nonempty_ballContainingSupport ζ hcpt
  rw [energyPairing_eq_integral _ hζ hcpt Q hc hb hn (tsupport_subset_ballContainingSupport ζ hcpt)]
  have h1 : ∫ x in (Q : Set (E n)),
      ⟪(WLq.weightedGrad ((WLqLoc.ofContDiff ha q f hf).localRep Q hc hb hn) : E n → E n) x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ =
      ∫ x in (Q : Set (E n)),
        ∑ i : Fin n, ∑ j : Fin n,
          a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
            (fderiv ℝ ζ x (EuclideanSpace.single j 1)) := by
    refine integral_congr_ae ?_
    filter_upwards [WLq.weightedGrad_ofContDiff_ae ha q hb f hf,
      ae_restrict_of_ae (inner_toEuclideanCLM_sqrtCoeff_ae ha)] with x hx1 hx2
    change ⟪(WLq.weightedGrad (WLq.ofContDiff ha q hb f hf) : E n → E n) x,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (sqrtCoeff a x) (gradVec ζ x)⟫_ℝ = _
    rw [hx1, weightedGradFun_def, hx2 (gradVec f x) (gradVec ζ x)]; rfl
  rw [h1]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
  have hev : ζ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1
    (fun hmem ↦ hx (tsupport_subset_ballContainingSupport ζ hcpt hmem))
  simp [hev.fderiv_eq]

@[simp] theorem energyPairing_zero {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ)
    (hcpt : HasCompactSupport ζ) : energyPairing (0 : WLqLoc a ha q) ζ hζ hcpt = 0 := by
  dsimp only [energyPairing]
  have h0 : (0 : WLqLoc a ha q).localRep (ballContainingSupport ζ hcpt)
      (isPreconnected_ballContainingSupport ζ hcpt) (isBounded_ballContainingSupport ζ hcpt)
      (nonempty_ballContainingSupport ζ hcpt) = 0 := rfl
  rw [h0, map_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (E n) 2
    (volume.restrict ((ballContainingSupport ζ hcpt : Opens (E n)) : Set (E n)))] with x hx
  rw [hx]; simp

theorem energyPairing_add {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    energyPairing (u + v) ζ hζ hcpt =
      energyPairing u ζ hζ hcpt + energyPairing v ζ hζ hcpt := by
  dsimp only [energyPairing]
  set Q := ballContainingSupport ζ hcpt
  have hc := isPreconnected_ballContainingSupport ζ hcpt
  have hb := isBounded_ballContainingSupport ζ hcpt
  have hn := nonempty_ballContainingSupport ζ hcpt
  rw [← integral_add (integrable_weightedGrad_inner ha hb (u.localRep Q hc hb hn) ζ hζ)
    (integrable_weightedGrad_inner ha hb (v.localRep Q hc hb hn) ζ hζ)]
  refine integral_congr_ae ?_
  have hrep : (u + v).localRep Q hc hb hn = u.localRep Q hc hb hn + v.localRep Q hc hb hn := rfl
  rw [hrep, map_add]
  filter_upwards [Lp.coeFn_add (WLq.weightedGrad (u.localRep Q hc hb hn))
    (WLq.weightedGrad (v.localRep Q hc hb hn))] with x hx
  rw [hx, Pi.add_apply, inner_add_left]

theorem energyPairing_smul {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (c : ℝ) (u : WLqLoc a ha q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    energyPairing (c • u) ζ hζ hcpt = c * energyPairing u ζ hζ hcpt := by
  dsimp only [energyPairing]
  set Q := ballContainingSupport ζ hcpt
  have hc := isPreconnected_ballContainingSupport ζ hcpt
  have hb := isBounded_ballContainingSupport ζ hcpt
  have hn := nonempty_ballContainingSupport ζ hcpt
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  have hrep : (c • u).localRep Q hc hb hn = c • u.localRep Q hc hb hn := rfl
  rw [hrep, map_smul]
  filter_upwards [Lp.coeFn_smul c (WLq.weightedGrad (u.localRep Q hc hb hn))] with x hx
  rw [hx, Pi.smul_apply, real_inner_smul_left]

theorem energyPairing_neg {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u : WLqLoc a ha q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    energyPairing (-u) ζ hζ hcpt = -energyPairing u ζ hζ hcpt := by
  have h : -u = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
  rw [h, energyPairing_smul, neg_one_mul]

theorem energyPairing_sub {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (u v : WLqLoc a ha q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    energyPairing (u - v) ζ hζ hcpt =
      energyPairing u ζ hζ hcpt - energyPairing v ζ hζ hcpt := by
  have h : u - v = u + -v := sub_eq_add_neg u v
  rw [h, energyPairing_add, energyPairing_neg, ← sub_eq_add_neg]

/-- A pair `(u, v)` of functions in `W^{L,q}_{\mathrm{loc}}(\mathbb{R}^n)` is an **entire
solution** of the differential inequality `Lu + |u|^{q-1}u \le Lv + |v|^{q-1}v` if for every
nonnegative test function `\zeta \in C_c^\infty(\mathbb{R}^n)`,
`\int_{\mathbb{R}^n} (\langle a \nabla v, \nabla \zeta \rangle - |v|^{q-1}v \zeta) \, dx \le
\int_{\mathbb{R}^n} (\langle a \nabla u, \nabla \zeta \rangle - |u|^{q-1}u \zeta) \, dx`. -/
@[expose] def IsEntireSolution {n : ℕ} (a : E n → Matrix (Fin n) (Fin n) ℝ)
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (u v : WLqLoc a ha q) : Prop :=
  ∀ (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ),
    (∀ x, 0 ≤ ζ x) →
      energyPairing v ζ hζ hcpt - ∫ x, (|v x| ^ (q - 1) * v x) * ζ x ≤
        energyPairing u ζ hζ hcpt - ∫ x, (|u x| ^ (q - 1) * u x) * ζ x

/-- Equivalence unfolding `IsEntireSolution`. -/
theorem isEntireSolution_iff {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {u v : WLqLoc a ha q} :
    IsEntireSolution a ha q u v ↔
      ∀ (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ),
        (∀ x, 0 ≤ ζ x) →
          energyPairing v ζ hζ hcpt - ∫ x, (|v x| ^ (q - 1) * v x) * ζ x ≤
            energyPairing u ζ hζ hcpt - ∫ x, (|u x| ^ (q - 1) * u x) * ζ x :=
  Iff.rfl

/-- Definitional equality unfolding `IsEntireSolution`. -/
theorem isEntireSolution_def {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} {u v : WLqLoc a ha q} :
    IsEntireSolution a ha q u v =
      (∀ (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ),
        (∀ x, 0 ≤ ζ x) →
          energyPairing v ζ hζ hcpt - ∫ x, (|v x| ^ (q - 1) * v x) * ζ x ≤
            energyPairing u ζ hζ hcpt - ∫ x, (|u x| ^ (q - 1) * u x) * ζ x) :=
  rfl

/-- Characterization of `IsEntireSolution` for global smooth functions
`f, g \in C^\infty(\mathbb{R}^n)`. -/
theorem isEntireSolution_iff_classical {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    (ha : IsNonnegEllipticCoeff a) (q : ℝ) (f g : E n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    IsEntireSolution a ha q (WLqLoc.ofContDiff ha q f hf) (WLqLoc.ofContDiff ha q g hg) ↔
      ∀ (ζ : E n → ℝ), ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
        (∀ x, 0 ≤ ζ x) →
          (∫ x, ∑ i : Fin n, ∑ j : Fin n,
            a x i j * (fderiv ℝ g x (EuclideanSpace.single i 1)) *
              (fderiv ℝ ζ x (EuclideanSpace.single j 1))) -
            ∫ x, (|g x| ^ (q - 1) * g x) * ζ x ≤
          (∫ x, ∑ i : Fin n, ∑ j : Fin n,
            a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
              (fderiv ℝ ζ x (EuclideanSpace.single j 1))) -
            ∫ x, (|f x| ^ (q - 1) * f x) * ζ x := by
  simp only [isEntireSolution_iff, WLqLoc.coe_ofContDiff, energyPairing_ofContDiff]

private theorem integrable_nonlinear_mul_test {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (hq : 0 < q) (u : WLqLoc a ha q)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ) :
    Integrable (fun x ↦ (|u x| ^ (q - 1) * u x) * ζ x) volume := by
  let Q := ballContainingSupport ζ hcpt
  have hb := isBounded_ballContainingSupport ζ hcpt
  have hc := isPreconnected_ballContainingSupport ζ hcpt
  have hn := nonempty_ballContainingSupport ζ hcpt
  have hu_memLp : MemLp (u : E n → ℝ) (qHatENN q) (volume.restrict (Q : Set (E n))) :=
    (Lp.memLp (WLq.val (u.localRep Q hc hb hn))).ae_eq (u.val_ae Q hc hb hn)
  have hpow_cont : Continuous (fun r : ℝ ↦ |r| ^ q) :=
    continuous_abs.rpow_const (fun _ ↦ Or.inr hq.le)
  have hu_pow_int : Integrable (fun x ↦ |u x| ^ q) (volume.restrict (Q : Set (E n))) := by
    by_cases hq1 : 1 ≤ q
    · have hu_memLp' :
          MemLp (u : E n → ℝ) (ENNReal.ofReal q) (volume.restrict (Q : Set (E n))) := by
        simpa only [qHatENN_of_one_le hq1] using hu_memLp
      simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hq.le] using
        hu_memLp'.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq).ne' ENNReal.ofReal_ne_top
    · push Not at hq1
      have hu_int : Integrable (u : E n → ℝ) (volume.restrict (Q : Set (E n))) := by
        rw [← memLp_one_iff_integrable]
        simpa only [qHatENN_of_le_one hq1.le] using hu_memLp
      have hfin : Fact (volume (Q : Set (E n)) < ⊤) := ⟨hb.measure_lt_top⟩
      refine (Integrable.add (integrable_const (1 : ℝ)) hu_int.abs).mono'
        (hpow_cont.comp_aestronglyMeasurable hu_memLp.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Pi.add_apply]
      by_cases hx1 : |u x| ≤ 1
      · exact (Real.rpow_le_one (abs_nonneg _) hx1 hq.le).trans
          (le_add_of_nonneg_right (abs_nonneg _))
      · push Not at hx1
        calc |u x| ^ q ≤ |u x| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le hq1.le
          _ = |u x| := Real.rpow_one _
          _ ≤ 1 + |u x| := le_add_of_nonneg_left zero_le_one
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hζ.continuous.continuousOn
  have hg_eq : (fun r : ℝ ↦ |r| ^ (q - 1) * r) =
      fun r ↦ if 0 ≤ r then |r| ^ q else -(|r| ^ q) := by
    ext r
    split_ifs with hr
    · rcases eq_or_lt_of_le hr with rfl | hpos
      · simp [Real.zero_rpow hq.ne']
      · rw [abs_of_pos hpos]; nth_rw 2 [← Real.rpow_one r]
        rw [← Real.rpow_add hpos, sub_add_cancel]
    · have hneg : r < 0 := lt_of_not_ge hr
      rw [abs_of_neg hneg]
      calc (-r) ^ (q - 1) * r = -((-r) ^ (q - 1) * (-r)) := by ring
        _ = -((-r) ^ q) := by
          nth_rw 2 [← Real.rpow_one (-r)]; rw [← Real.rpow_add (neg_pos.2 hneg), sub_add_cancel]
  have hg_meas : Measurable (fun r : ℝ ↦ |r| ^ (q - 1) * r) := by
    rw [hg_eq]; exact Measurable.ite measurableSet_Ici hpow_cont.measurable hpow_cont.neg.measurable
  have hmeas_F : AEStronglyMeasurable (fun x ↦ (|u x| ^ (q - 1) * u x) * ζ x)
      (volume.restrict (Q : Set (E n))) :=
    (hg_meas.comp_aemeasurable hu_memLp.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul
      hζ.continuous.aestronglyMeasurable.restrict
  have hint_on :
      IntegrableOn (fun x ↦ (|u x| ^ (q - 1) * u x) * ζ x) (Q : Set (E n)) volume := by
    refine (hu_pow_int.const_mul (max M 0)).mono' hmeas_F ?_
    filter_upwards [ae_restrict_mem Q.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hpow : |(|u x| ^ (q - 1) * u x)| = |u x| ^ q := by
      by_cases hux : u x = 0
      · simp [hux, Real.zero_rpow hq.ne']
      · rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        nth_rw 2 [← Real.rpow_one |u x|]; rw [← Real.rpow_add (abs_pos.2 hux)]; ring_nf
    rw [hpow, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hM x (subset_closure hx)).trans (le_max_left _ _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  refine (integrableOn_iff_integrable_of_support_subset (fun x hx ↦ ?_)).1 hint_on
  by_contra hxQ
  have hzx : ζ x = 0 := image_eq_zero_of_notMem_tsupport
    (fun hmem ↦ hxQ (tsupport_subset_ballContainingSupport ζ hcpt hmem))
  exact hx (by simp [hzx])

/-- Difference form of `IsEntireSolution` for `q > 0`: for every nonnegative test function
`\zeta \in C_c^\infty(\mathbb{R}^n)`, `\int_{\mathbb{R}^n} (|u|^{q-1}u - |v|^{q-1}v)\zeta \, dx \le`
`\mathrm{energyPairing}(u - v, \zeta)`. -/
theorem isEntireSolution_sub {n : ℕ} {a : E n → Matrix (Fin n) (Fin n) ℝ}
    {ha : IsNonnegEllipticCoeff a} {q : ℝ} (hq : 0 < q)
    {u v : WLqLoc a ha q} (hsol : IsEntireSolution a ha q u v)
    (ζ : E n → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hcpt : HasCompactSupport ζ)
    (hζ_nonneg : ∀ x, 0 ≤ ζ x) :
    ∫ x, (|u x| ^ (q - 1) * u x - |v x| ^ (q - 1) * v x) * ζ x ≤
      energyPairing (u - v) ζ hζ hcpt := by
  have h := hsol ζ hζ hcpt hζ_nonneg
  have hu_int := integrable_nonlinear_mul_test hq u ζ hζ hcpt
  have hv_int := integrable_nonlinear_mul_test hq v ζ hζ hcpt
  rw [energyPairing_sub]
  have heq : (fun x ↦ (|u x| ^ (q - 1) * u x - |v x| ^ (q - 1) * v x) * ζ x) =
      (fun x ↦ (|u x| ^ (q - 1) * u x) * ζ x - (|v x| ^ (q - 1) * v x) * ζ x) := by ext x; ring
  rw [heq, integral_sub hu_int hv_int]
  change energyPairing v ζ hζ hcpt - ∫ x, (|v x| ^ (q - 1) * v x) * ζ x ≤
    energyPairing u ζ hζ hcpt - ∫ x, (|u x| ^ (q - 1) * u x) * ζ x at h
  linarith

/-- Non-vacuity witness for `IsEntireSolution`: in dimension `n = 2` with `q = 1` and
`a(x) = (1 + ‖x‖^2)^2 I_2`, the strictly positive function `u(x) = (1 + ‖x‖^2)^{-1}` and
`v(x) = 0` form an entire solution with `u(x) > v(x)` everywhere. -/
theorem exists_isEntireSolution_witness :
    ∃ (a : E 2 → Matrix (Fin 2) (Fin 2) ℝ) (ha : IsNonnegEllipticCoeff a)
      (u v : WLqLoc a ha 1),
      (∀ x : E 2, v x < u x) ∧ IsEntireSolution a ha 1 u v := by
  let a : E 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun x ↦ (1 + ‖x‖ ^ 2) ^ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have ha : IsNonnegEllipticCoeff a :=
    isNonnegEllipticCoeff_smul_id_of_continuous
      (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
        (fun x ↦ Or.inl (by positivity)))
      (fun x ↦ Real.rpow_nonneg (by positivity) _)
  let f : E 2 → ℝ := fun x ↦ (1 + ‖x‖ ^ 2)⁻¹
  have hf : ContDiff ℝ ∞ f := (contDiff_const.add (contDiff_norm_sq ℝ)).inv (fun x ↦ by positivity)
  let u : WLqLoc a ha 1 := WLqLoc.ofContDiff ha 1 f hf
  refine ⟨a, ha, u, 0, fun x ↦ by
    simp only [u, f, WLqLoc.coe_ofContDiff, WLqLoc.coe_zero, Pi.zero_apply]; positivity, ?_⟩
  have h0_eq : (0 : WLqLoc a ha 1) = WLqLoc.ofContDiff ha 1 (fun _ ↦ 0) contDiff_const := by
    refine WLqLoc.ext (fun _ ↦ rfl) fun Q hc hb hn ↦ ?_
    apply WLq.ext <;> apply Lp.ext
    · have h0 : ((0 : WLqLoc a ha 1).localRep Q hc hb hn) = 0 := rfl
      rw [h0, map_zero]
      filter_upwards [Lp.coeFn_zero ℝ (qHatENN 1) (volume.restrict (Q : Set (E 2))),
        WLq.val_ofContDiff_ae ha 1 hb (fun _ ↦ 0) contDiff_const] with x h1 h2
      change ((0 : Lp ℝ (qHatENN 1) (volume.restrict (Q : Set (E 2)))) : E 2 → ℝ) x =
        ((WLq.val (WLq.ofContDiff ha 1 hb (fun _ ↦ 0) contDiff_const) : E 2 → ℝ)) x
      rw [h1, h2]; rfl
    · have h0 : ((0 : WLqLoc a ha 1).localRep Q hc hb hn) = 0 := rfl
      rw [h0, map_zero]
      filter_upwards [Lp.coeFn_zero (E 2) 2 (volume.restrict (Q : Set (E 2))),
        WLq.weightedGrad_ofContDiff_ae ha 1 hb (fun _ ↦ 0) contDiff_const] with x h1 h2
      change ((0 : Lp (E 2) 2 (volume.restrict (Q : Set (E 2)))) : E 2 → E 2) x =
        ((WLq.weightedGrad (WLq.ofContDiff ha 1 hb (fun _ ↦ 0) contDiff_const) : E 2 → E 2)) x
      rw [h1, h2, weightedGradFun_const]; rfl
  rw [h0_eq, isEntireSolution_iff_classical]
  intro ζ hζ hcpt hζ_nonneg
  have hzero_int : (∫ x : E 2, ∑ i : Fin 2, ∑ j : Fin 2,
      a x i j * (fderiv ℝ (fun _ : E 2 ↦ (0 : ℝ)) x (EuclideanSpace.single i 1)) *
        (fderiv ℝ ζ x (EuclideanSpace.single j 1))) -
      ∫ x : E 2, (|(0 : ℝ)| ^ ((1 : ℝ) - 1) * (0 : ℝ)) * ζ x = 0 := by simp
  rw [hzero_int]
  have hdf : ∀ x : E 2, ∀ i : Fin 2,
      fderiv ℝ f x (EuclideanSpace.single i 1) = -(2 * x i) / (1 + ‖x‖ ^ 2) ^ 2 := fun x i ↦ by
    let p0 : E 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : E 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    have h1 : HasFDerivAt (fun y : E 2 ↦ 1 + (p0 y * p0 y + p1 y * p1 y))
        (0 + ((p0 x • p0 + p0 x • p0) + (p1 x • p1 + p1 x • p1))) x :=
      (hasFDerivAt_const (1 : ℝ) x).add
        ((p0.hasFDerivAt.mul p0.hasFDerivAt).add (p1.hasFDerivAt.mul p1.hasFDerivAt))
    have h2 : HasFDerivAt (fun y : E 2 ↦ 1 + ‖y‖ ^ 2)
        (0 + ((p0 x • p0 + p0 x • p0) + (p1 x • p1 + p1 x • p1))) x :=
      h1.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
        dsimp only; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p0, p1, sq])
    have h3 : HasFDerivAt f _ x :=
      (hasFDerivAt_inv (by positivity : (1 + ‖x‖ ^ 2) ≠ 0)).comp x h2
    rw [h3.fderiv]
    fin_cases i <;> simp [p0, p1] <;> ring
  have hpair : (∫ x : E 2, ∑ i : Fin 2, ∑ j : Fin 2,
      a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
        (fderiv ℝ ζ x (EuclideanSpace.single j 1))) = 4 * ∫ x : E 2, ζ x := by
    have hsimp : (fun x : E 2 ↦ ∑ i : Fin 2, ∑ j : Fin 2,
        a x i j * (fderiv ℝ f x (EuclideanSpace.single i 1)) *
          (fderiv ℝ ζ x (EuclideanSpace.single j 1))) =
        fun x : E 2 ↦ ∑ i : Fin 2, (-2 * x i) * fderiv ℝ ζ x (EuclideanSpace.single i 1) := by
      ext x
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpos : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
      simp only [a, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hdf x i]
      norm_num; field_simp [hpos]
    rw [hsimp]
    have hint_term : ∀ i : Fin 2,
        Integrable (fun x : E 2 ↦ (-2 * x i) * fderiv ℝ ζ x (EuclideanSpace.single i 1)) :=
      fun i ↦ ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).mul
        ((hζ.continuous_fderiv (by simp)).clm_apply
          continuous_const)).integrable_of_hasCompactSupport
        ((hcpt.fderiv ℝ).comp_left (g := fun T : E 2 →L[ℝ] ℝ ↦ T (EuclideanSpace.single i 1))
          rfl).mul_left
    have hibp : ∀ i : Fin 2,
        (∫ x : E 2, (-2 * x i) * fderiv ℝ ζ x (EuclideanSpace.single i 1)) =
          2 * ∫ x : E 2, ζ x := by
      intro i
      let g : E 2 → ℝ := fun x ↦ -2 * x i
      have hg_diff : ∀ x : E 2,
          HasFDerivAt g ((-2 : ℝ) • (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ)) x := fun x ↦
        (EuclideanSpace.proj i : E 2 →L[ℝ] ℝ).hasFDerivAt.const_mul (-2)
      have hg' : ∀ x : E 2, fderiv ℝ g x (EuclideanSpace.single i 1) = -2 := fun x ↦ by
        rw [(hg_diff x).fderiv]; simp
      have h1 : Integrable (fun x : E 2 ↦ fderiv ℝ g x (EuclideanSpace.single i 1) * ζ x) := by
        simpa [hg'] using (hζ.continuous.integrable_of_hasCompactSupport hcpt).const_mul (-2)
      have h3 : Integrable (fun x : E 2 ↦ g x * ζ x) :=
        ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i)).mul
          hζ.continuous).integrable_of_hasCompactSupport hcpt.mul_left
      have heq := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 (hint_term i) h3
        (fun x _ ↦ (hg_diff x).differentiableAt)
        (fun x _ ↦ (hζ.differentiable (by simp)).differentiableAt)
      have heq' : ∫ x : E 2, (-2 * x i) * fderiv ℝ ζ x (EuclideanSpace.single i 1) =
          -((-2 : ℝ) * ∫ x : E 2, ζ x) := by
        simpa only [hg', integral_const_mul] using heq
      linarith
    simp only [Fin.sum_univ_two]
    rw [integral_add (hint_term 0) (hint_term 1), hibp 0, hibp 1]; ring
  rw [hpair, le_sub_iff_add_le, zero_add, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun x ↦ mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by dsimp only [u, f]; positivity))
      (hζ_nonneg x))
    ((hζ.continuous.integrable_of_hasCompactSupport hcpt).const_mul 4)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [sub_self, Real.rpow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right
    ((inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))).trans (by norm_num))
    (hζ_nonneg x)

end Papers.arxiv_2106_08866
