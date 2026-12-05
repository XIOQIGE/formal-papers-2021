module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, "SIRSi-Vaccine dynamical model for Covid-19 pandemic",
arXiv:2104.07402 (v1), https://arxiv.org/abs/2104.07402. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07402.Models
public import PaperLib.Analysis.ODE.HyperbolicLinear

import PaperLib.Analysis.ODE.LocalStability
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.RouthHurwitz
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic

/-!
# Three-Dimensional Nonlinear Stability and Instability Bridges (`arXiv:2104.07402v1`, Section 3)

This module establishes the nonlinear Poincaré–Lyapunov Hurwitz stability bridge and
Chetaev/positive-determinant Lyapunov instability bridges on `EuclideanSpace ℝ (Fin 3)` (and
general `EuclideanSpace ℝ (Fin d)`), together with the direct simplex-relative instability bridge
for supercritical disease-free equilibria of
`Papers.arxiv_2104_07402.sirsiVaccineReducedField` on
`Papers.arxiv_2104_07402.sirsiReducedSimplex`, supporting the equilibrium stability analyses in
Section 3 of Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira,
*SIRSi-Vaccine dynamical model for Covid-19 pandemic* (`arXiv:2104.07402v1`).

## Main declarations

In `namespace Papers.arxiv_2104_07402`:

- `isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable`
- `not_isLyapunovStableOn_sirsiVaccineDiseaseFree_of_rate_pos`
- `exists_pos_isRoot_charpoly_of_det_pos`
- `not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_exists_pos_isRoot_charpoly`
- `not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_det_pos`
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Filter Function Matrix Metric Polynomial Set Topology
open scoped NNReal InnerProductSpace

private lemma contDiff_coord {n : ℕ} (j : Fin n) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := by
  change ContDiff ℝ ⊤ (EuclideanSpace.proj (𝕜 := ℝ) j)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private lemma hasDerivWithinAt_coord {n : ℕ} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ x τ i) (v i) s t := by
  change HasDerivWithinAt (EuclideanSpace.proj (𝕜 := ℝ) i ∘ x)
    (EuclideanSpace.proj (𝕜 := ℝ) i v) s t
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivWithinAt t hx

private lemma abs_coord_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i| ≤ ‖x‖ :=
  Real.norm_eq_abs (x i) ▸ PiLp.norm_apply_le x i

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos_aux {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    IsLyapunovStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨hf0, fun ε hε ↦ ?_⟩
  let r : ℝ := min ε (ρ₁ / 2)
  have hr : 0 < r := lt_min hε (half_pos hρ₁)
  let Bbar : ℝ := c₁ * r ^ 2
  have hBbar : 0 < Bbar := by positivity
  refine ⟨Real.sqrt (Bbar / (c₂ + 1)), Real.sqrt_pos.mpr (div_pos hBbar (by positivity)),
    fun T _ x hx hx0 t ht ↦ ?_⟩
  let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
  let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
  have hV_cont : ContinuousOn V (Icc 0 T) :=
    hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
  have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
  have hV0_lt : V 0 < Bbar := by
    have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / (c₂ + 1) := by
      have hlt := sq_lt_sq' (by linarith [norm_nonneg (x 0 - x₀)]) hx0
      rwa [Real.sq_sqrt (div_pos hBbar (by positivity)).le] at hlt
    calc V 0 ≤ (c₂ + 1) * ‖x 0 - x₀‖ ^ 2 := (hup _).trans (by nlinarith [sq_nonneg ‖x 0 - x₀‖])
      _ < (c₂ + 1) * (Bbar / (c₂ + 1)) := mul_lt_mul_of_pos_left hsq (by positivity)
      _ = Bbar := mul_div_cancel₀ Bbar (by positivity)
  have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos_aux hV_cont hV_deriv hV0_lt
    (fun s _ hVs ↦ by
      set u : H := x s - x₀
      have hu_le : ‖u‖ ≤ r :=
        le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hVs) hc₁) hr.le
      have hu_lt : dist (x s) x₀ < ρ₁ := by
        rw [dist_eq_norm]
        exact hu_le.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ₁))
      have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [hf0, sub_zero, u] using hrem hu_lt
      set w : H := f (x s) - B u
      have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        dsimp only [V']
        rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
          hB.two_mul_lyapunovBilinForm_apply]
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ (1 / 4 : ℝ) * ‖u‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hrem_s (by positivity)).trans_eq (by field_simp [hc₂.ne'])
      nlinarith [sq_nonneg ‖u‖]) t ht
  exact (lt_of_pow_lt_pow_left₀ 2 hr.le
    (lt_of_mul_lt_mul_left ((hlow (x t - x₀)).trans_lt hVt) hc₁.le)).trans_le (min_le_left _ _)

/-- **Three-dimensional Poincaré–Lyapunov indirect stability bridge**: if `f x₀ = 0`, `f` has
Fréchet derivative `Matrix.toEuclideanCLM J` at `x₀`, and `J : Matrix (Fin 3) (Fin 3) ℝ` is
Hurwitz stable, then `x₀` is locally asymptotically stable on `EuclideanSpace ℝ (Fin 3)` and both
exponentially and asymptotically stable on every subset `Ω`. -/
theorem isLocallyAsymptoticallyStable_of_hasFDerivAt_toEuclideanCLM_isHurwitzStable
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hJ : J.IsHurwitzStable) :
    IsLocallyAsymptoticallyStable f x₀ ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsExpStableOn f Ω x₀ ∧ IsAsympStableOn f Ω x₀ := by
  have hB : (Matrix.toEuclideanCLM (𝕜 := ℝ) J).IsHurwitzStable :=
    (Matrix.isHurwitzStable_toEuclideanCLM_iff J).mpr hJ
  have hlyap : IsLyapunovStable f x₀ :=
    isLyapunovStable_of_hasFDerivAt_isHurwitzStable_inner hf0 hf' hB
  obtain ⟨δ₀, hδ₀, K, hK, α, hα, hdec⟩ :=
    exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hf' hB
  have hexp : ∀ Ω : Set (EuclideanSpace ℝ (Fin 3)), IsExpStableOn f Ω x₀ := fun Ω ↦
    ⟨δ₀, hδ₀, K, lt_of_lt_of_le zero_lt_one hK, α, hα, fun y₀ _ hdist x hx t ht ↦ by
      rw [dist_eq_norm, dist_eq_norm]
      have hb := hdec x hx.continuousOn hx.2.2 (by rwa [hx.apply_zero, ← dist_eq_norm]) t ht
      rw [hx.apply_zero] at hb
      exact hb.trans_eq (by ring)⟩
  obtain ⟨δ₁, hδ₁, hattr⟩ := (hexp univ).isAsympStableOn.2
  refine ⟨⟨hlyap, δ₁, hδ₁, fun x hx hx0 ↦
    hattr (x 0) (mem_univ _) (by rwa [dist_eq_norm]) x hx⟩,
    fun Ω ↦ ⟨hexp Ω, (hexp Ω).isAsympStableOn⟩⟩

private lemma isLyapunovStableOn_of_isLyapunovStable {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {v : E → E} {xStar : E} (h : IsLyapunovStable v xStar) (Ω : Set E) :
    IsLyapunovStableOn v Ω xStar := fun ε hε ↦ by
  obtain ⟨δ, hδ, hglob⟩ := h.norm_lt_of_global hε
  refine ⟨δ, hδ, fun x₀ _ hdist x hx t ht ↦ ?_⟩
  rw [dist_eq_norm]
  exact hglob x (hx.apply_zero.symm ▸ hx.mono_domain (subset_univ _))
    (by rwa [hx.apply_zero, ← dist_eq_norm]) t ht

/-- **Instability of a supercritical disease-free equilibrium on
`Papers.arxiv_2104_07402.sirsiReducedSimplex`**: when `xStar = (sStar, 0, 0)` with
`0 < sStar ≤ 1` has strictly positive initial infection growth rate
`0 < α * (1 - θ) * sStar - (β₁ + β₂ + μ)` (with `0 < α * (1 - θ)` and nonnegative rates),
`xStar` is neither Lyapunov stable relative to
`Papers.arxiv_2104_07402.sirsiReducedSimplex` nor Lyapunov stable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isLyapunovStableOn_sirsiVaccineDiseaseFree_of_rate_pos
    {μ γ α θ β₁ β₂ β₃ ω sStar : ℝ} {xStar : EuclideanSpace ℝ (Fin 3)}
    (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hαθ : 0 < α * (1 - θ))
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hω : 0 ≤ ω)
    (hxStar : xStar = WithLp.toLp 2 ![sStar, 0, 0])
    (hs_pos : 0 < sStar) (hs_le : sStar ≤ 1)
    (hrate : 0 < α * (1 - θ) * sStar - (β₁ + β₂ + μ)) :
    ¬ IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex xStar ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) xStar := by
  suffices hnot : ¬ IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
      sirsiReducedSimplex xStar from
    ⟨hnot, fun h ↦ hnot (isLyapunovStableOn_of_isLyapunovStable h sirsiReducedSimplex)⟩
  intro hstab
  subst hxStar
  set v := sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω
  set xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![sStar, 0, 0]
  set a : ℝ := α * (1 - θ)
  set r : ℝ := a * sStar - (β₁ + β₂ + μ)
  let ε : ℝ := min (sStar / 2) (r / (2 * a))
  have hε : 0 < ε := lt_min (half_pos hs_pos) (div_pos hrate (by positivity))
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab ε hε
  let η : ℝ := min (sStar / 2) (δ / 4)
  have hη : 0 < η := lt_min (half_pos hs_pos) (by positivity)
  have hη_s : η ≤ sStar / 2 := min_le_left _ _
  have hη_δ : η ≤ δ / 4 := min_le_right _ _
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![sStar - η, η, 0]
  have hx₀_mem : x₀ ∈ sirsiReducedSimplex := by
    rw [mem_sirsiReducedSimplex_iff]
    exact ⟨by change 0 ≤ sStar - η; linarith, hη.le, le_rfl,
      by change (sStar - η) + η + 0 ≤ 1; linarith⟩
  have hx₀_dist : dist x₀ xStar < δ := by
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hδ.le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    have h0 : (x₀ - xStar) 0 = -η := by change (sStar - η) - sStar = -η; ring
    have h1 : (x₀ - xStar) 1 = η := by change η - 0 = η; ring
    have h2 : (x₀ - xStar) 2 = 0 := by change (0 : ℝ) - 0 = 0; ring
    rw [h0, h1, h2]; nlinarith
  obtain ⟨x, hx_sol, _⟩ := exists_unique_globalForwardODESol_sirsiVaccineReduced α θ
    hμ hγ hβ₁ hβ₂ hβ₃ hω hx₀_mem
  have hstay : ∀ t, 0 ≤ t → dist (x t) xStar < ε := hδ_stab x₀ hx₀_mem hx₀_dist x hx_sol
  have hrate_t : ∀ s, 0 ≤ s → r / 2 ≤ a * x s 0 - (β₁ + β₂ + μ) := fun s hs ↦ by
    have hcoord : |x s 0 - sStar| ≤ dist (x s) xStar := by
      rw [dist_eq_norm]; exact abs_coord_le_norm (x s - xStar) 0
    have hlt : sStar - x s 0 ≤ r / (2 * a) := by
      linarith [(abs_le.mp hcoord).1, (hstay s hs).le, min_le_right (sStar / 2) (r / (2 * a))]
    have hmul : a * (sStar - x s 0) ≤ r / 2 :=
      (mul_le_mul_of_nonneg_left hlt hαθ.le).trans_eq (by field_simp [hαθ.ne'])
    dsimp [r] at hmul ⊢; linarith
  have hV_cont : ContinuousOn (fun s ↦ -(x s 1)) (Ici 0) :=
    ((contDiff_coord (1 : Fin 3)).continuous.comp_continuousOn hx_sol.continuousOn).neg
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun τ ↦ -(x τ 1)) (-(v (x s) 1)) (Ici s) s := fun s hs ↦
    (hasDerivWithinAt_coord (hx_sol.hasDerivWithinAt_Ici hs) 1).neg
  have hV_ineq : ∀ s ∈ Ici (0 : ℝ), -(v (x s) 1) ≤ -(-(r / 2)) * (-(x s 1)) := fun s hs ↦ by
    have hx1_nn : 0 ≤ x s 1 := (mem_sirsiReducedSimplex_iff.mp (hx_sol.mem_domain hs)).2.1
    have hv1 : v (x s) 1 = (a * x s 0 - (β₁ + β₂ + μ)) * x s 1 := by
      simp only [v, a, sirsiVaccineReducedField_apply_one]; ring
    rw [hv1]; nlinarith [hrate_t s hs]
  let T : ℝ := (2 / η) / (r / 2)
  have hT : 0 ≤ T := by positivity
  have hgron := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv hV_ineq hT
  have hx0_1 : x 0 1 = η := by rw [hx_sol.apply_zero]; rfl
  rw [hx0_1, sub_zero, neg_neg] at hgron
  have hxT_le : x T 1 ≤ 1 := by
    have hm := mem_sirsiReducedSimplex_iff.mp (hx_sol.mem_domain hT)
    linarith [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have hlow : η + 2 ≤ η * Real.exp ((r / 2) * T) := by
    rw [show η + 2 = η * (1 + (r / 2) * T) by dsimp [T]; field_simp [hη.ne', hrate.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((r / 2) * T)]) hη.le
  linarith

/-- Every `3 × 3` real matrix `J` with strictly positive determinant `0 < J.det` possesses at
least one strictly positive real eigenvalue (`J.charpoly.IsRoot lam` with `0 < lam`), since
`J.charpoly` is monic cubic with `J.charpoly.eval 0 = -J.det < 0`. -/
theorem exists_pos_isRoot_charpoly_of_det_pos {J : Matrix (Fin 3) (Fin 3) ℝ} (hdet : 0 < J.det) :
    ∃ lam : ℝ, 0 < lam ∧ J.charpoly.IsRoot lam := by
  let R : ℝ := max 1 (|J.trace| + |J.principalMinorSum 2| + J.det + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_bound : |J.trace| + |J.principalMinorSum 2| + J.det + 1 ≤ R := le_max_right _ _
  have heval0 : J.charpoly.eval 0 < 0 := by rw [Matrix.eval_charpoly_fin_three]; linarith
  have hevalR : 0 < J.charpoly.eval R := by
    rw [Matrix.eval_charpoly_fin_three]
    have hR2_pos : 0 < R ^ 2 := by positivity
    have hR2_ge : R ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
    have h1 : -J.trace * R ^ 2 ≥ -|J.trace| * R ^ 2 := by nlinarith [le_abs_self J.trace]
    have h2 : J.principalMinorSum 2 * R ≥ -|J.principalMinorSum 2| * R ^ 2 := by
      have hm1 : -|J.principalMinorSum 2| * R ≤ J.principalMinorSum 2 * R :=
        mul_le_mul_of_nonneg_right (neg_abs_le _) (by linarith)
      nlinarith [abs_nonneg (J.principalMinorSum 2)]
    have h3 : -J.det ≥ -J.det * R ^ 2 := by nlinarith
    have h4 : R ^ 3 - |J.trace| * R ^ 2 - |J.principalMinorSum 2| * R ^ 2 - J.det * R ^ 2 =
        (R - |J.trace| - |J.principalMinorSum 2| - J.det) * R ^ 2 := by ring
    nlinarith
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc (by linarith : (0 : ℝ) ≤ R)
    J.charpoly.continuous.continuousOn ⟨heval0.le, hevalR.le⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by rw [h0] at hlam_eq; linarith
  exact ⟨lam, lt_of_le_of_ne hlam_mem.1 hlam_ne.symm, hlam_eq⟩

private lemma exists_eigenvector_toEuclideanCLM_of_isRoot {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    {lam : ℝ} (hroot : J.charpoly.IsRoot lam) :
    ∃ v₀ : EuclideanSpace ℝ (Fin d), v₀ ≠ 0 ∧
      Matrix.toEuclideanCLM (𝕜 := ℝ) J v₀ = lam • v₀ := by
  have hdet0 : (Matrix.scalar (Fin d) lam - J).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hroot
  obtain ⟨w, hw, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨WithLp.toLp 2 w, fun h0 ↦ hw (congrArg WithLp.ofLp h0), ?_⟩
  ext i
  rw [Matrix.toEuclideanCLM_apply_apply, PiLp.smul_apply, smul_eq_mul]
  have hi := congrFun hmul i
  simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.sub_apply,
    Pi.zero_apply, sub_eq_zero] at hi
  simpa only [Matrix.mulVec, dotProduct] using hi.symm

private lemma exists_shift_hasLyapunovForm_of_pos {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ μ ∈ Ioo (0 : ℝ) lam,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) J -
        μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))).HasLyapunovForm := by
  classical
  let P : ℂ[X] := (J.map (algebraMap ℝ ℂ)).charpoly
  have hP_ne : P ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  let S_re : Finset ℝ := (P.roots.map Complex.re).toFinset
  let S_pos : Finset ℝ := S_re.filter fun r ↦ 0 < r
  let μ : ℝ := if h : S_pos.Nonempty then min (lam / 2) (S_pos.min' h / 2) else lam / 2
  have hμ_mem : μ ∈ Ioo (0 : ℝ) lam := by
    by_cases h : S_pos.Nonempty
    · have hm_pos : 0 < S_pos.min' h := (Finset.mem_filter.mp (S_pos.min'_mem h)).2
      simp only [μ, dite_eq_left h, mem_Ioo]
      exact ⟨lt_min (half_pos hlam) (half_pos hm_pos),
        (min_le_left _ _).trans_lt (half_lt_self hlam)⟩
    · simp only [μ, dite_eq_right h, mem_Ioo]
      exact ⟨half_pos hlam, half_lt_self hlam⟩
  have hμ_notMem : μ ∉ S_re := fun hmem ↦ by
    have hpos : μ ∈ S_pos := Finset.mem_filter.mpr ⟨hmem, hμ_mem.1⟩
    have hne : S_pos.Nonempty := ⟨μ, hpos⟩
    have hm_pos : 0 < S_pos.min' hne := (Finset.mem_filter.mp (S_pos.min'_mem hne)).2
    have hle1 : S_pos.min' hne ≤ μ := S_pos.min'_le μ hpos
    have hle2 : μ ≤ S_pos.min' hne / 2 := by
      simp only [μ, dite_eq_left hne]; exact min_le_right _ _
    linarith
  refine ⟨μ, hμ_mem,
    ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul.mpr
      fun ω v w hv hw ↦ ?_⟩
  by_contra hnot
  let u : Fin d → ℂ := fun i ↦ ⟨v i, w i⟩
  have hu : u ≠ 0 := fun hu0 ↦ hnot ⟨by ext i; exact congrArg Complex.re (congrFun hu0 i),
    by ext i; exact congrArg Complex.im (congrFun hu0 i)⟩
  let z : ℂ := ⟨μ, ω⟩
  have hmv : (Matrix.scalar (Fin d) z - J.map (algebraMap ℝ ℂ)) *ᵥ u = 0 := by
    ext i
    have hv_i := congrArg (fun q : EuclideanSpace ℝ (Fin d) ↦ q i) hv
    have hw_i := congrArg (fun q : EuclideanSpace ℝ (Fin d) ↦ q i) hw
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      Matrix.toEuclideanCLM_apply_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hv_i hw_i
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.zero_apply, sub_eq_zero]
    have hsum_re : (((J.map (algebraMap ℝ ℂ)) *ᵥ u) i).re = ∑ j, J i j * v j := by
      simp [Matrix.mulVec, dotProduct, u]
    have hsum_im : (((J.map (algebraMap ℝ ℂ)) *ᵥ u) i).im = ∑ j, J i j * w j := by
      simp [Matrix.mulVec, dotProduct, u]
    apply Complex.ext
    · rw [hsum_re]; simp only [u, z, Complex.mul_re]; linarith
    · rw [hsum_im]; simp only [u, z, Complex.mul_im]; linarith
  have hdet0 : (Matrix.scalar (Fin d) z - J.map (algebraMap ℝ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, hmv⟩
  have hz_root : P.IsRoot z := by rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]; exact hdet0
  have hz_mem : z ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hz_root
  exact hμ_notMem (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨z, hz_mem, rfl⟩))

/-- **Nonlinear Chetaev–Lyapunov instability from a positive real Jacobian eigenvalue**: if
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is `C¹` at an equilibrium `x₀`
(`f x₀ = 0`) with Fréchet derivative `Matrix.toEuclideanCLM J` and `J.charpoly` has a strictly
positive real root `lam > 0`, then `x₀` is not Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_exists_pos_isRoot_charpoly
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} {J : Matrix (Fin d) (Fin d) ℝ}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hroot : ∃ lam : ℝ, 0 < lam ∧ J.charpoly.IsRoot lam) :
    ¬ IsLyapunovStable f x₀ := by
  intro hstab
  obtain ⟨lam, hlam, hlam_root⟩ := hroot
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := exists_eigenvector_toEuclideanCLM_of_isRoot hlam_root
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) J
  obtain ⟨μ, ⟨hμ_pos, hμ_lt⟩, hLyap⟩ := exists_shift_hasLyapunovForm_of_pos J hlam
  let B := A - μ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  obtain ⟨S, hS_sym, c, hc_pos, hcS⟩ := ContinuousLinearMap.hasLyapunovForm_iff.mp hLyap
  have hSv₀_pos : 0 < ⟪S v₀, v₀⟫_ℝ := by
    have hBv₀ : B v₀ = (lam - μ) • v₀ := by
      simp only [B, A, sub_apply, smul_apply, ContinuousLinearMap.id_apply, hv₀_eig, sub_smul]
    have hlow := hcS v₀
    rw [hBv₀, map_smul, real_inner_smul_left] at hlow
    have hc_v₀ : 0 < c * ‖v₀‖ ^ 2 := mul_pos hc_pos (sq_pos_of_pos hv₀_pos)
    exact pos_of_mul_pos_right (hc_v₀.trans_le hlow) (sub_pos.mpr hμ_lt).le
  obtain ⟨ρ, hρ, hρ_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hf'.isLittleO) (by positivity : 0 < c / (‖S‖ + 1)))
  obtain ⟨K, U, hU, hK⟩ := hf_c1.exists_lipschitzOnWith
  obtain ⟨R, hR, hR_sub⟩ := Metric.mem_nhds_iff.mp hU
  let ε : ℝ := min (ρ / 2) (R / 2)
  have hε : 0 < ε := lt_min (half_pos hρ) (half_pos hR)
  have hε_ρ : ε < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 ε hε
  let η : ℝ := min (δ / 2) (ε / 2)
  have hη : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  let s₀ : ℝ := η / ‖v₀‖
  have hs₀ : 0 < s₀ := div_pos hη hv₀_pos
  let y₀ : EuclideanSpace ℝ (Fin d) := x₀ + s₀ • v₀
  have hy₀_norm : ‖y₀ - x₀‖ = η := by
    simp only [y₀, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs₀.le]
    exact div_mul_cancel₀ η hv₀_pos.ne'
  obtain ⟨x, hx_sol, hx_ball⟩ := exists_globalForwardODESol_of_compact_trap
    isOpen_ball (fun z hz ↦ ⟨K, ball x₀ R, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz),
      hK.mono hR_sub⟩) (isCompact_closedBall x₀ ε)
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hR)))
    (by rw [mem_closedBall, dist_eq_norm, hy₀_norm]
        exact (min_le_right _ _).trans (half_le_self hε.le))
    (fun T hT y hy t ht ↦ by
      have hlt := hδ_stab T hT y (hy.apply_zero.symm ▸ hy.mono_domain (subset_univ _))
        (by rw [hy.apply_zero, hy₀_norm]
            exact (min_le_left _ _).trans_lt (half_lt_self hδ)) t ht
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le)
  let W : ℝ → ℝ := fun t ↦ ⟪S (x t - x₀), x t - x₀⟫_ℝ
  have hW_cont : ContinuousOn (fun t ↦ -W t) (Ici 0) := by
    have hu : ContinuousOn (fun t ↦ x t - x₀) (Ici 0) :=
      hx_sol.continuousOn.sub continuousOn_const
    exact ((S.continuous.comp_continuousOn hu).inner hu).neg
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ ↦ -W τ)
      (-(2 * ⟪S (f (x t)), x t - x₀⟫_ℝ)) (Ici t) t := fun t ht ↦ by
    have hu : HasDerivWithinAt (fun τ ↦ x τ - x₀) (f (x t)) (Ici t) t :=
      (hx_sol.hasDerivWithinAt_Ici ht).sub_const x₀
    have hSu : HasDerivWithinAt (fun τ ↦ S (x τ - x₀)) (S (f (x t))) (Ici t) t :=
      S.hasFDerivAt.comp_hasDerivWithinAt t hu
    have hsym : ⟪S (x t - x₀), f (x t)⟫_ℝ = ⟪S (f (x t)), x t - x₀⟫_ℝ := by
      rw [hS_sym.apply_clm, real_inner_comm]
    exact ((hSu.inner ℝ hu).congr_deriv (by rw [hsym, two_mul])).neg
  have hW_ineq : ∀ t ∈ Ici (0 : ℝ),
      -(2 * ⟪S (f (x t)), x t - x₀⟫_ℝ) ≤ -(-(2 * μ)) * (-W t) := fun t ht ↦ by
    set u := x t - x₀
    have hu_lt : dist (x t) x₀ < ρ := (mem_closedBall.mp (hx_ball t ht)).trans_lt hε_ρ
    have hrem : ‖f (x t) - A u‖ ≤ (c / (‖S‖ + 1)) * ‖u‖ := by
      simpa only [hf0, sub_zero, A, u] using hρ_ball hu_lt
    set rem := f (x t) - A u
    have hsplit : f (x t) = B u + μ • u + rem := by
      simp only [B, rem, sub_apply, smul_apply, ContinuousLinearMap.id_apply]; abel
    have hexpand : ⟪S (f (x t)), u⟫_ℝ = ⟪S (B u), u⟫_ℝ + μ * W t + ⟪S rem, u⟫_ℝ := by
      rw [hsplit, map_add, map_add, map_smul, inner_add_left, inner_add_left,
        real_inner_smul_left]
    have habs : |⟪S rem, u⟫_ℝ| ≤ c * ‖u‖ ^ 2 := by
      calc |⟪S rem, u⟫_ℝ| ≤ ‖S rem‖ * ‖u‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖S‖ * ‖rem‖) * ‖u‖ := mul_le_mul_of_nonneg_right (S.le_opNorm rem) (norm_nonneg u)
        _ ≤ (‖S‖ * ((c / (‖S‖ + 1)) * ‖u‖)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem (norm_nonneg S))
              (norm_nonneg u)
        _ ≤ ((‖S‖ + 1) * ((c / (‖S‖ + 1)) * ‖u‖)) * ‖u‖ := by gcongr; linarith
        _ = c * ‖u‖ ^ 2 := by field_simp
    linarith [hcS u, (abs_le.mp habs).1]
  have hW0 : W 0 = s₀ ^ 2 * ⟪S v₀, v₀⟫_ℝ := by
    dsimp only [W]
    rw [hx_sol.apply_zero, show y₀ - x₀ = s₀ • v₀ by simp [y₀], map_smul,
      real_inner_smul_left, real_inner_smul_right]; ring
  have hW0_pos : 0 < W 0 := by rw [hW0]; positivity
  let M : ℝ := (‖S‖ + 1) * ε ^ 2
  let T : ℝ := (M / W 0) / (2 * μ)
  have hT : 0 ≤ T := by positivity
  have hgron := le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_ineq hT
  rw [sub_zero, neg_neg] at hgron
  have hWT_le : W T ≤ M := by
    have hnorm_le : ‖x T - x₀‖ ≤ ε := by
      simpa only [mem_closedBall, dist_eq_norm] using hx_ball T hT
    calc W T ≤ ‖S (x T - x₀)‖ * ‖x T - x₀‖ := real_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x T - x₀‖) * ‖x T - x₀‖ :=
          mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
      _ ≤ (‖S‖ + 1) * ‖x T - x₀‖ ^ 2 := by nlinarith [sq_nonneg ‖x T - x₀‖]
      _ ≤ M := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2) (by positivity)
  have hlow : W 0 + M ≤ W 0 * Real.exp (2 * μ * T) := by
    rw [show W 0 + M = W 0 * (1 + 2 * μ * T) by
      dsimp [T]; field_simp [hW0_pos.ne', hμ_pos.ne']]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * μ * T)]) hW0_pos.le
  linarith

/-- **Three-dimensional positive-determinant instability criterion**: if
`f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)` satisfies `ContDiffAt ℝ 1 f x₀`,
`f x₀ = 0`, and `HasFDerivAt f (Matrix.toEuclideanCLM J) x₀` with `0 < J.det`, then `x₀` is not
Lyapunov stable. -/
theorem not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_det_pos
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x₀ : EuclideanSpace ℝ (Fin 3)} {J : Matrix (Fin 3) (Fin 3) ℝ}
    (hf_c1 : ContDiffAt ℝ 1 f x₀) (hf0 : f x₀ = 0)
    (hf' : HasFDerivAt f (Matrix.toEuclideanCLM (𝕜 := ℝ) J) x₀)
    (hdet : 0 < J.det) :
    ¬ IsLyapunovStable f x₀ :=
  not_isLyapunovStable_of_contDiffAt_toEuclideanCLM_exists_pos_isRoot_charpoly hf_c1 hf0 hf'
    (exists_pos_isRoot_charpoly_of_det_pos hdet)

end Papers.arxiv_2104_07402
