module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey E. Mikhailov, "Periodic Solutions in
   $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems", arXiv:2111.04170,
   https://arxiv.org/abs/2111.04170, DOI: https://doi.org/10.1007/978-3-031-07171-3_16. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_04170.ConvectionSkew
public import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Stationary Anisotropic Navier-Stokes Existence and Regularity (Theorems 2, 4, 5, 6)

This module formalizes Theorems 2, 4, 5, and 6 of Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
(`arXiv:2111.04170`, `stat-torus-paper5.tex`), under standard Lean
axioms:

1. **Leray–Schauder fixed-point theorem (``)**: `leray_schauder_banach` via
   `TauCeti.leraySchauderFixedPoint_closedBall`.
2. **Weak solution existence (``, `\eqref{eq:mik35}`, `\eqref{eq:mik43}`–`52`)**:
   `navierStokes_exists_weak` for `n ∈ {2, 3}` and `f ∈ \dot{\mathbf{H}}^{-1}_#`.
3. **General convection operator and bootstrap regularity (``)**:
   `convectionOp`, `navierStokes_regularity`, and `navierStokes_smooth_regularity` for `n ≥ 2` and
   `-1 + n / 2 < s₁ < s₂`.
4. **Combined existence and regularity (``)**:
   `navierStokes_exists_regularity`, `navierStokes_exists_smooth`, and the concrete non-isotropic
   witness `navierStokes_anisotropic_nonvacuity`.

## Source correspondence

* `stat-torus-paper5.tex` (``, ``,
  ``, ``, lines 503–508, 640–815): all declarations in this module.

## Formalization Notes

None (in `n ∈ {2, 3}`, `-1 + n/2 < 1`, so `convSubcritOp` applies on `\dot{\mathbf{H}}^1_{#\sigma}`
where `div = 0` holds).
-/

public section

noncomputable section

open Filter MeasureTheory Topology PeriodicBox
open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section CastHelpers

/-- Reindexing isomorphism `MeanZeroTorusSobolev n s₁ ≃ₗᵢ[ℝ] MeanZeroTorusSobolev n s₂` when
`s₁ = s₂`. -/
def meanZeroCast {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    MeanZeroTorusSobolev n s₁ ≃ₗᵢ[ℝ] MeanZeroTorusSobolev n s₂ := by
  cases h; exact LinearIsometryEquiv.refl ℝ _

@[simp] theorem meanZeroCast_coeff {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (u : MeanZeroTorusSobolev n s₁) (ξ : Fin n → ℤ) :
    ((meanZeroCast h u : TorusSobolev n s₂)).coeff ξ = (u : TorusSobolev n s₁).coeff ξ := by
  cases h; rfl

/-- Continuous `ℝ`-linear reindexing on `MeanZeroVecTorusSobolev` when `s₁ = s₂`. -/
def meanZeroVecCast {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    MeanZeroVecTorusSobolev n s₁ →L[ℝ] MeanZeroVecTorusSobolev n s₂ :=
  meanZeroVecInclusion h.symm.le

@[simp] theorem meanZeroVecCast_coeff {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (v : MeanZeroVecTorusSobolev n s₁) (k : Fin n) (ξ : Fin n → ℤ) :
    (meanZeroVecCast h v k : TorusSobolev n s₂).coeff ξ = (v k : TorusSobolev n s₁).coeff ξ :=
  meanZeroVecInclusion_coeff h.symm.le v k ξ

/-- Continuous `ℝ`-linear reindexing on `DivFreeTorusSobolev` when `s₁ = s₂`. -/
def divFreeCast {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂) :
    DivFreeTorusSobolev n s₁ →L[ℝ] DivFreeTorusSobolev n s₂ :=
  divFreeInclusion h.symm.le

@[simp] theorem divFreeCast_coeff {n : ℕ} {s₁ s₂ : ℝ} (h : s₁ = s₂)
    (w : DivFreeTorusSobolev n s₁) (j : Fin n) (ξ : Fin n → ℤ) :
    ((divFreeCast h w).1 j : TorusSobolev n s₂).coeff ξ =
      (w.1 j : TorusSobolev n s₁).coeff ξ :=
  divFreeInclusion_coeff h.symm.le w j ξ

end CastHelpers

section LeraySchauderAndWeakExistence

/-- **Theorem 2 (``) — Leray–Schauder fixed-point theorem** on a real normed
space (in particular, any real Banach space): if `T : B → B` is continuous and maps bounded sets
to precompact sets, and if there is a constant `M₀ > 0` such that `‖x‖ ≤ M₀` whenever
`x = θ • T x` with `θ ∈ [0, 1]`, then `T` has a fixed point `x₀` with `‖x₀‖ ≤ M₀`. -/
theorem leray_schauder_banach {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {T : B → B} (hT_cont : Continuous T)
    (hT_cpt : ∀ S : Set B, Bornology.IsBounded S → IsCompact (closure (T '' S)))
    {M₀ : ℝ} (hM₀ : 0 < M₀)
    (hbound : ∀ (x : B) (θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 → x = θ • T x → ‖x‖ ≤ M₀) :
    ∃ x₀ : B, T x₀ = x₀ ∧ ‖x₀‖ ≤ M₀ := by
  obtain ⟨x₀, -, hx₀⟩ := TauCeti.leraySchauderFixedPoint_closedBall (R := M₀ + 1) (by positivity)
    hT_cont.continuousOn (hT_cpt _ Metric.isBounded_closedBall) fun u _ θ hθ hθu ↦ by
      have hle := hbound u θ (Set.Ioo_subset_Icc_self hθ) hθu
      linarith
  refine ⟨x₀, hx₀.eq, hbound x₀ 1 ⟨zero_le_one, le_rfl⟩ ?_⟩
  simpa using hx₀.eq.symm

private lemma divOp_divFree_eq_zero {n : ℕ} (w : DivFreeTorusSobolev n 1) :
    divOp n 0 (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1)) = 0 := by
  apply TorusSobolev.ext_coeff; intro ξ
  simp only [divOp_coeff, sobolevCast_coeff, TorusSobolev.zero_coeff]
  have hsum : (∑ i : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ i : ℂ) *
        (w.1 i : TorusSobolev n 1).coeff ξ) =
      ((2 * Real.pi : ℂ) * Complex.I) *
        ∑ i : Fin n, (ξ i : ℂ) * (w.1 i : TorusSobolev n 1).coeff ξ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, (mem_divFreeSubmodule.1 w.2) ξ, MulZeroClass.mul_zero]

private lemma weak_navierStokes_apriori_bound {n : ℕ} (hn : n = 2 ∨ n = 3)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    (f : MeanZeroVecTorusSobolev n (-1)) (w : DivFreeTorusSobolev n 1)
    (q : MeanZeroTorusSobolev n (1 - 1)) (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (heq : incompressibleStokesOp n 1 A (w, q) =
      θ • meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w)) :
    ‖w‖ ≤ (C_A / Real.pi ^ 2) *
        Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (-1))‖ ^ 2) + 1 := by
  have hCA : 0 < C_A := hEll.pos
  let q0 : TorusSobolev n 0 := sobolevCast (by norm_num : (1 : ℝ) - 1 = 0) q
  let wTest : VecTorusSobolev n (-(-1 : ℝ)) :=
    fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (w.1 k : TorusSobolev n 1)
  have hstokes_eq :
      (-(stokesOp n (-1) A
          (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w.1 j : TorusSobolev n 1),
            sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q0))) =
        θ • (fun k ↦ (f k : TorusSobolev n (-1)) - (convH1Op n hn w k : TorusSobolev n (-1))) := by
    ext1 k; apply TorusSobolev.ext_coeff; intro ξ
    have hk := congrArg
      (fun v : MeanZeroVecTorusSobolev n (1 - 2) ↦ (v k : TorusSobolev n (1 - 2)).coeff ξ) heq
    have hcoeff1 : (incompressibleStokesOp n 1 A (w, q) k : TorusSobolev n (1 - 2)).coeff ξ =
        (-(stokesOp n (-1) A
          (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w.1 j : TorusSobolev n 1),
            sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q0) k)).coeff ξ := by
      rw [incompressibleStokesOp_apply, stokesMeanZeroOp_apply_fst_coeff,
        neg_stokesOp_coeff hA, neg_stokesOp_coeff hA]
      simp only [sobolevCast_coeff, q0]
    have hcoeff2 :
        ((θ • meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2)
          (f - convH1Op n hn w)) k : TorusSobolev n (1 - 2)).coeff ξ =
        ((θ • (fun k ↦ (f k : TorusSobolev n (-1)) -
          (convH1Op n hn w k : TorusSobolev n (-1)))) k).coeff ξ := by
      simp only [Pi.smul_apply, Pi.sub_apply, SetLike.val_smul, TorusSobolev.smul_coeff,
        meanZeroVecCast_coeff, Submodule.coe_sub, TorusSobolev.sub_coeff]
    exact hcoeff1.symm.trans (hk.trans hcoeff2)
  have hpair_lhs :
      vecTorusPairing (-1)
          (-(stokesOp n (-1) A
            (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w.1 j : TorusSobolev n 1),
              sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q0))) wTest =
        ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1)),
              symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm
                (w.1 i : TorusSobolev n 1))⟫_ℝ := by
    have h := vecTorusPairing_neg_stokesOp hA (fun j ↦ (w.1 j : TorusSobolev n 1)) q0
      (fun j ↦ (w.1 j : TorusSobolev n 1))
    rw [divOp_divFree_eq_zero w, map_zero, map_zero, sub_zero] at h
    exact h
  have hpair_rhs :
      vecTorusPairing (-1)
          (θ • (fun k ↦ (f k : TorusSobolev n (-1)) - (convH1Op n hn w k : TorusSobolev n (-1))))
          wTest =
        θ * vecTorusPairing (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest := by
    have hsub : (fun k ↦ (f k : TorusSobolev n (-1)) - (convH1Op n hn w k : TorusSobolev n (-1))) =
        (fun k ↦ (f k : TorusSobolev n (-1))) -
          (fun k ↦ (convH1Op n hn w k : TorusSobolev n (-1))) := rfl
    rw [map_smul, smul_apply, smul_eq_mul, hsub, map_sub,
      sub_apply, convH1Op_pairing_self_eq_zero n hn w, sub_zero]
  have hpair_eq :
      (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1)),
              symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm
                (w.1 i : TorusSobolev n 1))⟫_ℝ) =
        θ * vecTorusPairing (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest := by
    rw [← hpair_lhs, hstokes_eq, hpair_rhs]
  let Sw : ℝ := Real.sqrt (∑ k : Fin n, ‖(w.1 k : TorusSobolev n 1)‖ ^ 2)
  let Sf : ℝ := Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (-1))‖ ^ 2)
  have hSw_nn : 0 ≤ Sw := Real.sqrt_nonneg _
  have hSf_nn : 0 ≤ Sf := Real.sqrt_nonneg _
  have hcoerc : (2 * Real.pi ^ 2) * Sw ^ 2 ≤
      2 * C_A * (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1)),
            symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm
              (w.1 i : TorusSobolev n 1))⟫_ℝ) := by
    have hv := viscous_form_coercive_divFree hEll w
    have hk := first_korn_inequality (fun j ↦ (w.1 j : TorusSobolev n 1))
    have hg := (norm_vecGrad_sq_bounds w.1).1
    have hSw2 : Sw ^ 2 = ∑ k : Fin n, ‖(w.1 k : TorusSobolev n 1)‖ ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hSw2]
    let V : ℝ := ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
      A k j α β *
        ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1)),
          symGrad n 0 k α
            (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1))⟫_ℝ
    have h1 : (1 / C_A) *
        ∑ k : Fin n, ∑ α : Fin n,
          ‖symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1))‖ ^ 2 ≤
        V := hv
    have h2 : ∑ k : Fin n, ∑ α : Fin n,
          ‖symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (w.1 i : TorusSobolev n 1))‖ ^ 2 ≤
        C_A * V := by
      have hm := mul_le_mul_of_nonneg_left h1 hCA.le
      rwa [← _root_.mul_assoc, mul_one_div_cancel hCA.ne', one_mul] at hm
    nlinarith
  have hrhs_le : θ * vecTorusPairing (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest ≤
      Sf * Sw := by
    have hl2 := abs_vecTorusPairing_le_l2 (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest
    have hwTest : Real.sqrt (∑ k : Fin n, ‖wTest k‖ ^ 2) = Sw := by
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [wTest]; rw [LinearIsometryEquiv.norm_map]
    rw [hwTest] at hl2
    have hle1 : vecTorusPairing (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest ≤ Sf * Sw :=
      (le_abs_self _).trans hl2
    calc
      θ * vecTorusPairing (-1) (fun k ↦ (f k : TorusSobolev n (-1))) wTest
        ≤ θ * (Sf * Sw) := mul_le_mul_of_nonneg_left hle1 hθ0
      _ ≤ 1 * (Sf * Sw) := mul_le_mul_of_nonneg_right hθ1 (mul_nonneg hSf_nn hSw_nn)
      _ = Sf * Sw := one_mul _
  have hpi2 : Real.pi ^ 2 * Sw ^ 2 ≤ C_A * Sf * Sw := by
    rw [hpair_eq] at hcoerc
    have h3 : 2 * Real.pi ^ 2 * Sw ^ 2 ≤ 2 * C_A * (Sf * Sw) :=
      hcoerc.trans (mul_le_mul_of_nonneg_left hrhs_le (by positivity))
    linarith
  have hSw_le : Sw ≤ (C_A / Real.pi ^ 2) * Sf := by
    rcases eq_or_lt_of_le hSw_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hdiv : Real.pi ^ 2 * Sw ≤ C_A * Sf := by nlinarith
      rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos Real.pi_pos 2)]
      exact hdiv
  have hw_le : ‖w‖ ≤ Sw := by
    change ‖w.1‖ ≤ Sw
    exact pi_norm_le_sqrt_sum_sq w.1
  exact hw_le.trans (hSw_le.trans (le_add_of_nonneg_right zero_le_one))

/-- **Theorem 4 (``, `\eqref{eq:mik35}`)** — Existence of a weak solution to the
stationary anisotropic incompressible Navier-Stokes system on the `n`-torus for `n ∈ {2, 3}`:
under `IsSymmetric A`, `IsRelaxedElliptic A C_A`, and `f ∈ \dot{\mathbf{H}}^{-1}_#`, there exists
`(u, p) ∈ \dot{\mathbf{H}}^1_{#\sigma} × \dot{H}^0_#` solving
`-ℒ(u, p) = f - B(u)`. -/
theorem navierStokes_exists_weak {n : ℕ} (hn : n = 2 ∨ n = 3)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    (f : MeanZeroVecTorusSobolev n (-1)) :
    ∃ (u : DivFreeTorusSobolev n 1) (p : MeanZeroTorusSobolev n 0),
      incompressibleStokesOp n 1 A (u, meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p) =
        meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn u) := by
  let Sinv := (incompressibleStokesEquiv hA hEll 1).symm
  let U : DivFreeTorusSobolev n 1 → DivFreeTorusSobolev n 1 := fun w ↦
    (Sinv (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w))).1
  let P : DivFreeTorusSobolev n 1 → MeanZeroTorusSobolev n (1 - 1) := fun w ↦
    (Sinv (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w))).2
  have hU_cont : Continuous U :=
    continuous_fst.comp (Sinv.continuous.comp ((meanZeroVecCast _).continuous.comp
      (continuous_const.sub (continuous_convH1Op n hn))))
  let Φ : MeanZeroVecTorusSobolev n (-1) → DivFreeTorusSobolev n 1 := fun y ↦
    (Sinv (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - y))).1
  have hΦ_cont : Continuous Φ :=
    continuous_fst.comp (Sinv.continuous.comp ((meanZeroVecCast _).continuous.comp
      (continuous_const.sub continuous_id)))
  have hU_cpt : ∀ S : Set (DivFreeTorusSobolev n 1),
      Bornology.IsBounded S → IsCompact (closure (U '' S)) := by
    intro S hS
    have hK0 : IsCompact (closure (convH1Op n hn '' S)) := isCompact_convH1Op_image n hn S hS
    have hK1 : IsCompact (Φ '' closure (convH1Op n hn '' S)) := hK0.image hΦ_cont
    refine hK1.closure_of_subset ?_
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨convH1Op n hn w, subset_closure ⟨w, hw, rfl⟩, rfl⟩
  let M₀ : ℝ := (C_A / Real.pi ^ 2) *
    Real.sqrt (∑ k : Fin n, ‖(f k : TorusSobolev n (-1))‖ ^ 2) + 1
  have hM₀ : 0 < M₀ := by have := hEll.pos; positivity
  have hbound : ∀ (w : DivFreeTorusSobolev n 1) (θ : ℝ),
      θ ∈ Set.Icc (0 : ℝ) 1 → w = θ • U w → ‖w‖ ≤ M₀ := by
    intro w θ ⟨hθ0, hθ1⟩ hw_eq
    let q : MeanZeroTorusSobolev n (1 - 1) := θ • P w
    have hinv : incompressibleStokesOp n 1 A (U w, P w) =
        meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w) := by
      have h := (incompressibleStokesEquiv hA hEll 1).apply_symm_apply
        (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w))
      rwa [incompressibleStokesEquiv_apply] at h
    have heq : incompressibleStokesOp n 1 A (w, q) =
        θ • meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn w) := by
      have hpair : (w, q) = θ • (U w, P w) := Prod.ext hw_eq rfl
      rw [hpair, map_smul, hinv]
    exact weak_navierStokes_apriori_bound hn hA hEll f w q θ hθ0 hθ1 heq
  obtain ⟨u, hu_fix, -⟩ := leray_schauder_banach hU_cont hU_cpt hM₀ hbound
  let p : MeanZeroTorusSobolev n 0 := meanZeroCast (by norm_num : (1 : ℝ) - 1 = 0) (P u)
  refine ⟨u, p, ?_⟩
  have hp_cast : meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p = P u := by
    apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    simp only [meanZeroCast_coeff, p]
  have hpair : (u, meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p) = (U u, P u) :=
    Prod.ext hu_fix.symm hp_cast
  have h := (incompressibleStokesEquiv hA hEll 1).apply_symm_apply
    (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn u))
  have huv : (incompressibleStokesEquiv hA hEll 1).symm
      (meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op n hn u)) =
      (u, meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p) :=
    Prod.mk.eta.symm.trans hpair.symm
  rw [incompressibleStokesEquiv_apply, huv] at h
  exact h

end LeraySchauderAndWeakExistence

section BootstrapRegularity

/-- General divergence-free convection operator
`convectionOp : \dot{\mathbf{H}}^s_{#\sigma} → \dot{\mathbf{H}}^{s - 2}_#` for `n ≥ 2` and
`-1 + n / 2 < s`, dispatching cleanly across subcritical (`s < n / 2`), critical (`s = n / 2` via
`s' = n / 2 - 1 / 4`), and supercritical (`s > n / 2`) Sobolev regimes. -/
def convectionOp {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : -1 + (n : ℝ) / 2 < s)
    (w : DivFreeTorusSobolev n s) : MeanZeroVecTorusSobolev n (s - 2) :=
  if hlt : s < (n : ℝ) / 2 then
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    meanZeroVecInclusion (by linarith : s - 2 ≤ 2 * s - 1 - (n : ℝ) / 2)
      (convSubcritOp (by linarith : 0 < s) hlt w)
  else if heq : s = (n : ℝ) / 2 then
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    meanZeroVecInclusion
        (by linarith : s - 2 ≤ 2 * ((n : ℝ) / 2 - 1 / 4) - 1 - (n : ℝ) / 2)
      (convSubcritOp (by linarith : 0 < (n : ℝ) / 2 - 1 / 4)
        (by linarith : (n : ℝ) / 2 - 1 / 4 < (n : ℝ) / 2)
        (divFreeInclusion (by linarith : (n : ℝ) / 2 - 1 / 4 ≤ s) w))
  else
    meanZeroVecInclusion (by linarith : s - 2 ≤ s - 1)
      (convSuperOp hn (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)) w)

@[simp] theorem convectionOp_coeff {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : -1 + (n : ℝ) / 2 < s)
    (w : DivFreeTorusSobolev n s) (k : Fin n) (ξ : Fin n → ℤ) :
    (convectionOp hn hs w k : TorusSobolev n (s - 2)).coeff ξ =
      ∑ j : Fin n, (2 * Real.pi : ℂ) * Complex.I * (ξ j : ℂ) *
        ∑' m : Fin n → ℤ, (w.1 j : TorusSobolev n s).coeff (ξ - m) *
          (w.1 k : TorusSobolev n s).coeff m := by
  unfold convectionOp
  split_ifs with hlt heq
  · simp [meanZeroVecInclusion_coeff, convSubcritOp_coeff]
  · simp [meanZeroVecInclusion_coeff, convSubcritOp_coeff, divFreeInclusion_coeff]
  · rw [meanZeroVecInclusion_coeff, convSuperOp_coeff_eq_divProd hn]

/-- Mode-by-mode compatibility between `convH1Op` (`n ∈ {2, 3}`, `s = 1`) and `convectionOp`. -/
theorem convectionOp_eq_convH1Op_coeff {n : ℕ} (hn : n = 2 ∨ n = 3)
    (w : DivFreeTorusSobolev n 1) (k : Fin n) (ξ : Fin n → ℤ) :
    (convectionOp (by rcases hn with rfl | rfl <;> norm_num : 2 ≤ n)
        (by rcases hn with rfl | rfl <;> norm_num : -1 + (n : ℝ) / 2 < 1) w k :
          TorusSobolev n (1 - 2)).coeff ξ =
      (convH1Op n hn w k : TorusSobolev n (-1)).coeff ξ := by
  rw [convectionOp_coeff, convH1Op_coeff]

/-- Theorem 3 regularity gain step (``, ``): for `n ≥ 2`,
`-1 + n / 2 < s`, and `t ≤ s - 2 + min (s + 1 - n / 2) (1 / 2)`, `convectionOp hn hs w` lifts to
`\dot{\mathbf{H}}^t_#`. -/
private lemma convectionOp_step_regularity {n : ℕ} (hn : 2 ≤ n) {s t : ℝ}
    (hs : -1 + (n : ℝ) / 2 < s) (ht : t ≤ s - 2 + min (s + 1 - (n : ℝ) / 2) (1 / 2))
    (w : DivFreeTorusSobolev n s) :
    ∃ b : MeanZeroVecTorusSobolev n t,
      ∀ k ξ, (b k : TorusSobolev n t).coeff ξ =
        (convectionOp hn hs w k : TorusSobolev n (s - 2)).coeff ξ := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hlt : s < (n : ℝ) / 2
  · have ht_le : t ≤ 2 * s - 1 - (n : ℝ) / 2 :=
      ht.trans (by linarith [min_le_left (s + 1 - (n : ℝ) / 2) (1 / 2)])
    refine ⟨meanZeroVecInclusion ht_le (convSubcritOp (by linarith) hlt w), fun k ξ ↦ ?_⟩
    simp [meanZeroVecInclusion_coeff, convectionOp_coeff]
  · by_cases heq : s = (n : ℝ) / 2
    · have ht_le : t ≤ 2 * ((n : ℝ) / 2 - 1 / 4) - 1 - (n : ℝ) / 2 :=
        ht.trans (by have hm := min_le_right (s + 1 - (n : ℝ) / 2) (1 / 2); linarith)
      refine ⟨meanZeroVecInclusion ht_le
          (convSubcritOp (by linarith : 0 < (n : ℝ) / 2 - 1 / 4)
            (by linarith : (n : ℝ) / 2 - 1 / 4 < (n : ℝ) / 2)
            (divFreeInclusion (by linarith : (n : ℝ) / 2 - 1 / 4 ≤ s) w)), fun k ξ ↦ ?_⟩
      simp [meanZeroVecInclusion_coeff, convSubcritOp_coeff, divFreeInclusion_coeff,
        convectionOp_coeff]
    · have hgt : (n : ℝ) / 2 < s := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm heq)
      have ht_le : t ≤ s - 1 :=
        ht.trans (by linarith [min_le_right (s + 1 - (n : ℝ) / 2) (1 / 2)])
      refine ⟨meanZeroVecInclusion ht_le (convSuperOp hn hgt w), fun k ξ ↦ ?_⟩
      rw [meanZeroVecInclusion_coeff, convSuperOp_coeff_eq_divProd hn hgt, convectionOp_coeff]

private lemma incompressibleStokesOp_inclusion {n : ℕ} {A : ViscosityTensor n}
    (hA : IsSymmetric A) {t s : ℝ} (hts : t ≤ s)
    (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)) :
    incompressibleStokesOp n t A (divFreeInclusion hts u, meanZeroInclusion (by linarith) p) =
      meanZeroVecInclusion (by linarith : t - 2 ≤ s - 2) (incompressibleStokesOp n s A (u, p)) := by
  ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
  rw [incompressibleStokesOp_apply, stokesMeanZeroOp_apply_fst_coeff, neg_stokesOp_coeff hA,
    meanZeroVecInclusion_coeff, incompressibleStokesOp_apply, stokesMeanZeroOp_apply_fst_coeff,
    neg_stokesOp_coeff hA]
  simp only [sobolevCast_coeff, divFreeInclusion_coeff, meanZeroInclusion_coeff]

private lemma navierStokes_bootstrap_step {n : ℕ} (hn : 2 ≤ n)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {s₁ s s₂ : ℝ} (hs1 : -1 + (n : ℝ) / 2 < s₁) (hss1 : s₁ ≤ s) (hss2 : s < s₂)
    (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1))
    (f₂ : MeanZeroVecTorusSobolev n (s₂ - 2))
    (heq : incompressibleStokesOp n s A (u, p) =
      meanZeroVecInclusion (by linarith : s - 2 ≤ s₂ - 2) f₂ -
        convectionOp hn (hs1.trans_le hss1) u) :
    let δ : ℝ := min (s₁ + 1 - (n : ℝ) / 2) (1 / 2)
    let s' : ℝ := min s₂ (s + δ)
    ∃ (u' : DivFreeTorusSobolev n s') (p' : MeanZeroTorusSobolev n (s' - 1)),
      (∀ j ξ, (u'.1 j : TorusSobolev n s').coeff ξ = (u.1 j : TorusSobolev n s).coeff ξ) ∧
      (∀ ξ, (p' : TorusSobolev n (s' - 1)).coeff ξ = (p : TorusSobolev n (s - 1)).coeff ξ) ∧
      incompressibleStokesOp n s' A (u', p') =
        meanZeroVecInclusion
            (by linarith [min_le_left s₂ (s + min (s₁ + 1 - (n : ℝ) / 2) (1 / 2))] :
              s' - 2 ≤ s₂ - 2) f₂ -
          convectionOp hn (lt_of_lt_of_le (hs1.trans_le hss1)
            (le_min hss2.le (by
              have := lt_min (by linarith : 0 < s₁ + 1 - (n : ℝ) / 2)
                (by norm_num : (0 : ℝ) < 1 / 2)
              linarith))) u' := by
  intro δ s'
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hs_le' : s ≤ s' := le_min hss2.le (by linarith)
  have hs'_le2 : s' ≤ s₂ := min_le_left s₂ (s + δ)
  have ht_le : s' - 2 ≤ s - 2 + min (s + 1 - (n : ℝ) / 2) (1 / 2) := by
    have h1 : s' ≤ s + δ := min_le_right s₂ (s + δ)
    have h2 : δ ≤ min (s + 1 - (n : ℝ) / 2) (1 / 2) :=
      min_le_min (by linarith) le_rfl
    linarith
  obtain ⟨b', hb'⟩ := convectionOp_step_regularity hn (hs1.trans_le hss1) ht_le u
  let rhs' : MeanZeroVecTorusSobolev n (s' - 2) :=
    meanZeroVecInclusion (by linarith : s' - 2 ≤ s₂ - 2) f₂ - b'
  let up' := (incompressibleStokesEquiv hA hEll s').symm rhs'
  have hstokes' : incompressibleStokesOp n s' A (up'.1, up'.2) = rhs' := by
    have h := (incompressibleStokesEquiv hA hEll s').apply_symm_apply rhs'
    rwa [incompressibleStokesEquiv_apply] at h
  let u_low : DivFreeTorusSobolev n s := divFreeInclusion hs_le' up'.1
  let p_low : MeanZeroTorusSobolev n (s - 1) := meanZeroInclusion (by linarith) up'.2
  have hstokes_low : incompressibleStokesOp n s A (u_low, p_low) =
      meanZeroVecInclusion (by linarith : s - 2 ≤ s₂ - 2) f₂ -
        convectionOp hn (hs1.trans_le hss1) u := by
    rw [incompressibleStokesOp_inclusion hA hs_le' up'.1 up'.2, hstokes']
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    simp only [rhs', Pi.sub_apply, Submodule.coe_sub, TorusSobolev.sub_coeff,
      meanZeroVecInclusion_coeff, hb' k ξ]
  have huniq := (incompressibleStokesEquiv hA hEll s).injective
    (a₁ := (u_low, p_low)) (a₂ := (u, p)) (by
      simpa only [incompressibleStokesEquiv_apply] using hstokes_low.trans heq.symm)
  have hu_eq : u_low = u := congrArg Prod.fst huniq
  have hp_eq : p_low = p := congrArg Prod.snd huniq
  have huc :
      ∀ j ξ, (up'.1.1 j : TorusSobolev n s').coeff ξ = (u.1 j : TorusSobolev n s).coeff ξ := by
    intro j ξ
    have hj := congrArg
      (fun w : DivFreeTorusSobolev n s ↦ (w.1 j : TorusSobolev n s).coeff ξ) hu_eq
    simpa only [u_low, divFreeInclusion_coeff] using hj
  have hpc :
      ∀ ξ, (up'.2 : TorusSobolev n (s' - 1)).coeff ξ = (p : TorusSobolev n (s - 1)).coeff ξ := by
    intro ξ
    have hj := congrArg
      (fun q : MeanZeroTorusSobolev n (s - 1) ↦ (q : TorusSobolev n (s - 1)).coeff ξ) hp_eq
    simpa only [p_low, meanZeroInclusion_coeff] using hj
  have hb_eq : b' = convectionOp hn (lt_of_lt_of_le (hs1.trans_le hss1) hs_le') up'.1 := by
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    rw [hb' k ξ, convectionOp_coeff, convectionOp_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ (tsum_congr fun m ↦ ?_)
    rw [huc j (ξ - m), huc k m]
  refine ⟨up'.1, up'.2, huc, hpc, ?_⟩
  rw [← hb_eq]
  exact hstokes'

private lemma navierStokes_bootstrap_iter {n : ℕ} (hn : 2 ≤ n)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {s₁ s₂ : ℝ} (hs1 : -1 + (n : ℝ) / 2 < s₁) (f₂ : MeanZeroVecTorusSobolev n (s₂ - 2))
    (N : ℕ) :
    ∀ (s : ℝ) (hss1 : s₁ ≤ s) (hss2 : s ≤ s₂),
      s₂ ≤ s + (N : ℝ) * min (s₁ + 1 - (n : ℝ) / 2) (1 / 2) →
      ∀ (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)),
      incompressibleStokesOp n s A (u, p) =
        meanZeroVecInclusion (by linarith : s - 2 ≤ s₂ - 2) f₂ -
          convectionOp hn (hs1.trans_le hss1) u →
      ∃ (u₂ : DivFreeTorusSobolev n s₂) (p₂ : MeanZeroTorusSobolev n (s₂ - 1)),
        (∀ j ξ, (u₂.1 j : TorusSobolev n s₂).coeff ξ = (u.1 j : TorusSobolev n s).coeff ξ) ∧
        (∀ ξ, (p₂ : TorusSobolev n (s₂ - 1)).coeff ξ = (p : TorusSobolev n (s - 1)).coeff ξ) ∧
        incompressibleStokesOp n s₂ A (u₂, p₂) =
          f₂ - convectionOp hn (hs1.trans_le (hss1.trans hss2)) u₂ := by
  induction N with
  | zero =>
      intro s hss1 hss2 hleN u p heq
      have hs_eq : s = s₂ := le_antisymm hss2 (by simp only [Nat.cast_zero] at hleN; linarith)
      subst hs_eq
      refine ⟨u, p, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
      convert heq using 2
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      simp only [meanZeroVecInclusion_coeff]
  | succ k ih =>
      intro s hss1 hss2 hleN u p heq
      rcases eq_or_lt_of_le hss2 with rfl | hlt
      · refine ⟨u, p, fun _ _ ↦ rfl, fun _ ↦ rfl, ?_⟩
        convert heq using 2
        ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
        simp only [meanZeroVecInclusion_coeff]
      · set δ : ℝ := min (s₁ + 1 - (n : ℝ) / 2) (1 / 2)
        have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
        set s' : ℝ := min s₂ (s + δ)
        have hs1' : s₁ ≤ s' := hss1.trans (le_min hlt.le (by linarith))
        have hs'2 : s' ≤ s₂ := min_le_left _ _
        have hle_k : s₂ ≤ s' + (k : ℝ) * δ := by
          rcases min_cases s₂ (s + δ) with ⟨h, _⟩ | ⟨h, _⟩
          · dsimp only [s']; rw [h]
            exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hδ.le)
          · dsimp only [s']; rw [h]; push_cast at hleN; linarith
        obtain ⟨u', p', huc', hpc', heq'⟩ :=
          navierStokes_bootstrap_step hn hA hEll hs1 hss1 hlt u p f₂ heq
        obtain ⟨u₂, p₂, huc₂, hpc₂, heq₂⟩ := ih s' hs1' hs'2 hle_k u' p' heq'
        exact ⟨u₂, p₂, fun j ξ ↦ (huc₂ j ξ).trans (huc' j ξ),
          fun ξ ↦ (hpc₂ ξ).trans (hpc' ξ), heq₂⟩

/-- **Theorem 5(i) (``) — Bootstrap Sobolev regularity** for stationary anisotropic
incompressible Navier-Stokes on `𝕋ⁿ` (`n ≥ 2`): if `(u, p) ∈ \dot{\mathbf{H}}^{s₁}_{#\sigma} ×
\dot{H}^{s₁ - 1}_#` solves `-ℒ(u, p) = f - B(u)` with `f ∈ \dot{\mathbf{H}}^{s₂ - 2}_#` and
`-1 + n / 2 < s₁ < s₂`, then `(u, p)` belongs to `\dot{\mathbf{H}}^{s₂}_{#\sigma} ×
\dot{H}^{s₂ - 1}_#` and solves `-ℒ(u, p) = f - B(u)` there. -/
theorem navierStokes_regularity {n : ℕ} (hn : 2 ≤ n)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {s₁ s₂ : ℝ} (hs1 : -1 + (n : ℝ) / 2 < s₁) (hs12 : s₁ < s₂)
    (u₁ : DivFreeTorusSobolev n s₁) (p₁ : MeanZeroTorusSobolev n (s₁ - 1))
    (f₂ : MeanZeroVecTorusSobolev n (s₂ - 2))
    (heq : incompressibleStokesOp n s₁ A (u₁, p₁) =
      meanZeroVecInclusion (by linarith : s₁ - 2 ≤ s₂ - 2) f₂ - convectionOp hn hs1 u₁) :
    ∃ (u₂ : DivFreeTorusSobolev n s₂) (p₂ : MeanZeroTorusSobolev n (s₂ - 1)),
      (∀ j ξ, (u₂.1 j : TorusSobolev n s₂).coeff ξ = (u₁.1 j : TorusSobolev n s₁).coeff ξ) ∧
      (∀ ξ, (p₂ : TorusSobolev n (s₂ - 1)).coeff ξ = (p₁ : TorusSobolev n (s₁ - 1)).coeff ξ) ∧
      incompressibleStokesOp n s₂ A (u₂, p₂) = f₂ - convectionOp hn (hs1.trans hs12) u₂ := by
  let δ : ℝ := min (s₁ + 1 - (n : ℝ) / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  let N : ℕ := Nat.ceil ((s₂ - s₁) / δ)
  have hleN : s₂ ≤ s₁ + (N : ℝ) * δ := by
    have hc : (s₂ - s₁) / δ ≤ (N : ℝ) := Nat.le_ceil _
    have hm := mul_le_mul_of_nonneg_right hc hδ.le
    rw [div_mul_cancel₀ _ hδ.ne'] at hm
    linarith
  exact navierStokes_bootstrap_iter hn hA hEll hs1 f₂ N s₁ le_rfl hs12.le hleN u₁ p₁ heq

/-- **Theorem 5(ii) (``) — `C^∞_#` smooth regularity**: if `f` is smooth periodic
and `(u, p)` solves `-ℒ(u, p) = f - B(u)` in `\dot{\mathbf{H}}^{s₁}_{#\sigma} ×
\dot{H}^{s₁ - 1}_#` with `n ≥ 2` and `-1 + n / 2 < s₁`, then `(u, p) ∈ (\dot{C}^∞_#)^n ×
\dot{C}^∞_#`. -/
theorem navierStokes_smooth_regularity {n : ℕ} (hn : 2 ≤ n)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {s₁ : ℝ} (hs1 : -1 + (n : ℝ) / 2 < s₁)
    (u₁ : DivFreeTorusSobolev n s₁) (p₁ : MeanZeroTorusSobolev n (s₁ - 1))
    (f₁ : MeanZeroVecTorusSobolev n (s₁ - 2))
    (heq : incompressibleStokesOp n s₁ A (u₁, p₁) = f₁ - convectionOp hn hs1 u₁)
    (hf : ∀ k : Fin n, IsMeanZeroSmoothPeriodic (f₁ k)) :
    (∀ j : Fin n, IsMeanZeroSmoothPeriodic (u₁.1 j)) ∧ IsMeanZeroSmoothPeriodic p₁ := by
  have hlift (r : ℝ) :
      ∃ (ur : DivFreeTorusSobolev n r) (pr : MeanZeroTorusSobolev n (r - 1)),
        (∀ j ξ, (ur.1 j : TorusSobolev n r).coeff ξ = (u₁.1 j : TorusSobolev n s₁).coeff ξ) ∧
        (∀ ξ, (pr : TorusSobolev n (r - 1)).coeff ξ = (p₁ : TorusSobolev n (s₁ - 1)).coeff ξ) := by
    let s₂ : ℝ := max (s₁ + 1) r
    have hs12 : s₁ < s₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr_le : r ≤ s₂ := le_max_right _ _
    choose f₂_fn hf₂_fn using
      fun k : Fin n ↦ (isMeanZeroSmoothPeriodic_iff (f₁ k)).1 (hf k) (s₂ - 2)
    have hf1_eq : meanZeroVecInclusion (by linarith : s₁ - 2 ≤ s₂ - 2) f₂_fn = f₁ := by
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      rw [meanZeroVecInclusion_coeff, congrFun (hf₂_fn k) ξ]
    have heq' : incompressibleStokesOp n s₁ A (u₁, p₁) =
        meanZeroVecInclusion (by linarith : s₁ - 2 ≤ s₂ - 2) f₂_fn - convectionOp hn hs1 u₁ := by
      rwa [hf1_eq]
    obtain ⟨u₂, p₂, huc, hpc, _⟩ := navierStokes_regularity hn hA hEll hs1 hs12 u₁ p₁ f₂_fn heq'
    refine ⟨divFreeInclusion hr_le u₂, meanZeroInclusion (by linarith) p₂,
      fun j ξ ↦ ?_, fun ξ ↦ ?_⟩
    · rw [divFreeInclusion_coeff, huc j ξ]
    · rw [meanZeroInclusion_coeff, hpc ξ]
  refine ⟨fun j ↦ (isMeanZeroSmoothPeriodic_iff (u₁.1 j)).2 fun r ↦ ?_,
    (isMeanZeroSmoothPeriodic_iff p₁).2 fun r ↦ ?_⟩
  · obtain ⟨ur, _, huc, _⟩ := hlift r
    exact ⟨ur.1 j, funext fun ξ ↦ huc j ξ⟩
  · obtain ⟨_, pr, _, hpc⟩ := hlift (r + 1)
    exact ⟨meanZeroCast (by ring : r + 1 - 1 = r) pr, funext fun ξ ↦ by
      simpa only [meanZeroCast_coeff] using hpc ξ⟩

/-- **Theorem 6(i) (``)** — Existence and regularity of solutions to the
stationary anisotropic Navier-Stokes system on `𝕋ⁿ` for `n ∈ {2, 3}` and `s ≥ 1`:
for every `f ∈ \dot{\mathbf{H}}^{s - 2}_#`, there exists `(u, p) ∈ \dot{\mathbf{H}}^s_{#\sigma} ×
\dot{H}^{s - 1}_#` solving `-ℒ(u, p) = f - B(u)`. -/
theorem navierStokes_exists_regularity {n : ℕ} (hn : n = 2 ∨ n = 3)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {s : ℝ} (hs : 1 ≤ s) (f : MeanZeroVecTorusSobolev n (s - 2)) :
    ∃ (u : DivFreeTorusSobolev n s) (p : MeanZeroTorusSobolev n (s - 1)),
      incompressibleStokesOp n s A (u, p) = f - convectionOp
        (by rcases hn with rfl | rfl <;> norm_num)
        (by rcases hn with rfl | rfl <;> linarith) u := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hs1 : -1 + (n : ℝ) / 2 < 1 := by rcases hn with rfl | rfl <;> norm_num
  let f₁ : MeanZeroVecTorusSobolev n (-1) :=
    meanZeroVecInclusion (by linarith : (-1 : ℝ) ≤ s - 2) f
  obtain ⟨u₁, p₁_0, heq₁⟩ := navierStokes_exists_weak hn hA hEll f₁
  let p₁ : MeanZeroTorusSobolev n (1 - 1) := meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p₁_0
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · refine ⟨u₁, p₁, ?_⟩
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    have hk := congrArg
      (fun v : MeanZeroVecTorusSobolev n (1 - 2) ↦ (v k : TorusSobolev n (1 - 2)).coeff ξ) heq₁
    simp only [p₁] at hk ⊢
    rw [hk]
    simp only [Pi.sub_apply, Submodule.coe_sub, TorusSobolev.sub_coeff, meanZeroVecCast_coeff,
      f₁, meanZeroVecInclusion_coeff, convectionOp_eq_convH1Op_coeff hn]
  · have heq_b : incompressibleStokesOp n 1 A (u₁, p₁) =
        meanZeroVecInclusion (by linarith : (1 : ℝ) - 2 ≤ s - 2) f -
          convectionOp hn2 hs1 u₁ := by
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      have hk := congrArg
        (fun v : MeanZeroVecTorusSobolev n (1 - 2) ↦ (v k : TorusSobolev n (1 - 2)).coeff ξ) heq₁
      simp only [p₁] at hk ⊢
      rw [hk]
      simp only [Pi.sub_apply, Submodule.coe_sub, TorusSobolev.sub_coeff, meanZeroVecCast_coeff,
        f₁, meanZeroVecInclusion_coeff, convectionOp_eq_convH1Op_coeff hn]
    obtain ⟨u, p, _, _, heq⟩ := navierStokes_regularity hn2 hA hEll hs1 hs_gt u₁ p₁ f heq_b
    exact ⟨u, p, heq⟩

/-- **Theorem 6(ii) (``)** — Existence of `C^∞_#` smooth solutions for smooth
forcing `f ∈ (\dot{C}^∞_#)^n` when `n ∈ {2, 3}`: there exists a weak solution `(u, p)` that
belongs to `(\dot{C}^∞_#)^n × \dot{C}^∞_#` and solves `-ℒ(u, p) = f - B(u)` at every Sobolev
order `s ≥ 1`. -/
theorem navierStokes_exists_smooth {n : ℕ} (hn : n = 2 ∨ n = 3)
    {A : ViscosityTensor n} {C_A : ℝ} (hA : IsSymmetric A) (hEll : IsRelaxedElliptic A C_A)
    {r : ℝ} (f : MeanZeroVecTorusSobolev n r)
    (hf : ∀ k : Fin n, IsMeanZeroSmoothPeriodic (f k)) :
    ∃ (u : DivFreeTorusSobolev n 1) (p : MeanZeroTorusSobolev n 0),
      (∀ j : Fin n, IsMeanZeroSmoothPeriodic (u.1 j)) ∧
      IsMeanZeroSmoothPeriodic p ∧
      ∀ (s : ℝ) (hs : 1 ≤ s),
        ∃ (us : DivFreeTorusSobolev n s) (ps : MeanZeroTorusSobolev n (s - 1))
          (fs : MeanZeroVecTorusSobolev n (s - 2)),
          (∀ j ξ, (us.1 j : TorusSobolev n s).coeff ξ = (u.1 j : TorusSobolev n 1).coeff ξ) ∧
          (∀ ξ, (ps : TorusSobolev n (s - 1)).coeff ξ = (p : TorusSobolev n 0).coeff ξ) ∧
          (∀ k ξ, (fs k : TorusSobolev n (s - 2)).coeff ξ = (f k : TorusSobolev n r).coeff ξ) ∧
          incompressibleStokesOp n s A (us, ps) = fs - convectionOp
            (by rcases hn with rfl | rfl <;> norm_num)
            (by rcases hn with rfl | rfl <;> linarith) us := by
  have hn2 : 2 ≤ n := by rcases hn with rfl | rfl <;> norm_num
  have hs1 : -1 + (n : ℝ) / 2 < 1 := by rcases hn with rfl | rfl <;> norm_num
  choose f1_fn hf1_fn using fun k : Fin n ↦ (isMeanZeroSmoothPeriodic_iff (f k)).1 (hf k) (1 - 2)
  obtain ⟨u, p1, heq1⟩ := navierStokes_exists_regularity hn hA hEll le_rfl f1_fn
  have hf1_sm : ∀ k : Fin n, IsMeanZeroSmoothPeriodic (f1_fn k) := by
    intro k
    rw [isMeanZeroSmoothPeriodic_iff]
    intro t
    obtain ⟨ft, hft⟩ := (isMeanZeroSmoothPeriodic_iff (f k)).1 (hf k) t
    exact ⟨ft, funext fun ξ ↦ (congrFun hft ξ).trans (congrFun (hf1_fn k) ξ).symm⟩
  obtain ⟨hu_sm, hp1_sm⟩ := navierStokes_smooth_regularity hn2 hA hEll hs1 u p1 f1_fn heq1 hf1_sm
  let p : MeanZeroTorusSobolev n 0 := meanZeroCast (by norm_num : (1 : ℝ) - 1 = 0) p1
  have hp_sm : IsMeanZeroSmoothPeriodic p := by
    rw [isMeanZeroSmoothPeriodic_iff]
    intro t
    obtain ⟨pt, hpt⟩ := (isMeanZeroSmoothPeriodic_iff p1).1 hp1_sm t
    exact ⟨pt, funext fun ξ ↦ by simpa only [p, meanZeroCast_coeff] using congrFun hpt ξ⟩
  refine ⟨u, p, hu_sm, hp_sm, fun s hs ↦ ?_⟩
  choose fs hfs using fun k : Fin n ↦ (isMeanZeroSmoothPeriodic_iff (f k)).1 (hf k) (s - 2)
  rcases eq_or_lt_of_le hs with rfl | hs_gt
  · have hf_eq : fs = f1_fn := by
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      exact (congrFun (hfs k) ξ).trans (congrFun (hf1_fn k) ξ).symm
    refine ⟨u, p1, fs, fun _ _ ↦ rfl, fun ξ ↦ (meanZeroCast_coeff _ p1 ξ).symm,
      fun k ξ ↦ congrFun (hfs k) ξ, ?_⟩
    rw [hf_eq]
    exact heq1
  · have hf_incl : meanZeroVecInclusion (by linarith : (1 : ℝ) - 2 ≤ s - 2) fs = f1_fn := by
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      rw [meanZeroVecInclusion_coeff]
      exact (congrFun (hfs k) ξ).trans (congrFun (hf1_fn k) ξ).symm
    have heq1' : incompressibleStokesOp n 1 A (u, p1) =
        meanZeroVecInclusion (by linarith : (1 : ℝ) - 2 ≤ s - 2) fs - convectionOp hn2 hs1 u := by
      rwa [hf_incl]
    obtain ⟨us, ps, huc, hpc, heqs⟩ := navierStokes_regularity hn2 hA hEll hs1 hs_gt u p1 fs heq1'
    refine ⟨us, ps, fs, huc, fun ξ ↦ ?_, fun k ξ ↦ congrFun (hfs k) ξ, heqs⟩
    rw [hpc ξ]
    simp only [p, meanZeroCast_coeff]

end BootstrapRegularity

section NonVacuity

private noncomputable def anisoWitnessTensor : ViscosityTensor 3 :=
  fun k j α β ↦ isotropicTensor 3 0 1 k j α β +
    if k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0 then 1 else 0

private lemma isSymmetric_anisoWitnessTensor : IsSymmetric anisoWitnessTensor := by
  rw [isSymmetric_def]
  intro k j α β
  have hiso := isSymmetric_isotropicTensor 3 0 1
  simp only [anisoWitnessTensor]
  have h1 : (k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0) ↔ (α = 0 ∧ j = 0 ∧ k = 0 ∧ β = 0) := by tauto
  have h2 : (k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0) ↔ (k = 0 ∧ β = 0 ∧ α = 0 ∧ j = 0) := by tauto
  constructor
  · rw [hiso.swap_outer k j α β]; congr 1; simp only [h1]
  · rw [hiso.swap_inner k j α β]; congr 1; simp only [h2]

private lemma isRelaxedElliptic_anisoWitnessTensor :
    IsRelaxedElliptic anisoWitnessTensor (1 / 2) := by
  rw [isRelaxedElliptic_def]
  refine ⟨by norm_num, fun ζ hsymm htrace ↦ ?_⟩
  have hiso := (isRelaxedElliptic_isotropicTensor 3 0 zero_lt_one).bound hsymm htrace
  have hconst : (1 / (1 / 2 : ℝ)) = 1 / (1 / (2 * 1 : ℝ)) := by norm_num
  rw [hconst]
  have hsplit :
      (∑ k : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
        anisoWitnessTensor k j α β * ζ k α * ζ j β) =
        (∑ k : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
          isotropicTensor 3 0 1 k j α β * ζ k α * ζ j β) + (ζ 0 0) ^ 2 := by
    simp only [anisoWitnessTensor]
    have hadd :
        (∑ k : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
          (isotropicTensor 3 0 1 k j α β +
            if k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0 then (1 : ℝ) else 0) * ζ k α * ζ j β) =
          (∑ k : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
            isotropicTensor 3 0 1 k j α β * ζ k α * ζ j β) +
          ∑ k : Fin 3, ∑ j : Fin 3, ∑ α : Fin 3, ∑ β : Fin 3,
            (if k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0 then (1 : ℝ) else 0) * ζ k α * ζ j β := by
      simp only [_root_.add_mul, Finset.sum_add_distrib]
    rw [hadd]
    congr 1
    have hβ (k j α : Fin 3) :
        (∑ β : Fin 3, (if k = 0 ∧ j = 0 ∧ α = 0 ∧ β = 0 then (1 : ℝ) else 0) * ζ k α * ζ j β) =
          if k = 0 ∧ j = 0 ∧ α = 0 then ζ 0 0 * ζ 0 0 else 0 := by
      by_cases h : k = 0 ∧ j = 0 ∧ α = 0
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        have hx : ¬(k = 0 ∧ j = 0 ∧ α = 0 ∧ x = 0) := fun ha ↦ h ⟨ha.1, ha.2.1, ha.2.2.1⟩
        rw [ite_eq_right hx, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
    simp_rw [hβ]
    have hα (k j : Fin 3) :
        (∑ α : Fin 3, if k = 0 ∧ j = 0 ∧ α = 0 then ζ 0 0 * ζ 0 0 else 0) =
          if k = 0 ∧ j = 0 then ζ 0 0 * ζ 0 0 else 0 := by
      by_cases h : k = 0 ∧ j = 0
      · rcases h with ⟨rfl, rfl⟩
        simp
      · rw [ite_eq_right h]
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        have hαx : ¬(k = 0 ∧ j = 0 ∧ α = 0) := fun ha ↦ h ⟨ha.1, ha.2.1⟩
        rw [ite_eq_right hαx]
    simp_rw [hα]
    have hj (k : Fin 3) :
        (∑ j : Fin 3, if k = 0 ∧ j = 0 then ζ 0 0 * ζ 0 0 else 0) =
          if k = 0 then ζ 0 0 * ζ 0 0 else 0 := by
      by_cases h : k = 0
      · subst h; simp
      · simp [h]
    simp_rw [hj]
    simp [sq]
  rw [hsplit]
  exact le_add_of_le_of_nonneg hiso (sq_nonneg _)

private lemma anisoWitnessTensor_not_isotropic :
    ∀ lam mu : ℝ, anisoWitnessTensor ≠ isotropicTensor 3 lam mu := by
  intro lam mu h
  have h0 := congrFun (congrFun (congrFun (congrFun h 0) 0) 0) 0
  have h1 := congrFun (congrFun (congrFun (congrFun h 1) 1) 1) 1
  simp only [anisoWitnessTensor, isotropicTensor_def, ↓reduceIte,
    Fin.reduceEq, and_self, add_zero] at h0 h1
  linarith

private def witnessMode : Fin 3 → ℤ := ![1, 0, 0]

private lemma witnessMode_ne_neg : witnessMode ≠ -witnessMode := by
  intro h
  have h0 := congrFun h 0
  simp [witnessMode] at h0

private lemma witnessMode_ne_zero : (0 : Fin 3 → ℤ) ≠ witnessMode := by
  intro h
  have h0 := congrFun h 0
  simp [witnessMode] at h0

private lemma witnessMode_ne_neg_zero : (0 : Fin 3 → ℤ) ≠ -witnessMode := by
  intro h
  have h0 := congrFun h 0
  simp [witnessMode] at h0

private noncomputable def cosineModeBox (s : ℝ) :
    PeriodicBox.PeriodicBoxSobolev (unitBox 3) s where
  coeff ξ :=
    (if ξ = witnessMode then (1 : ℂ) else 0) + (if ξ = -witnessMode then (1 : ℂ) else 0)
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    refine summable_of_ne_finset_zero
      (s := ({witnessMode, -witnessMode} : Finset (Fin 3 → ℤ))) fun ξ hξ ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hξ
    simp [hξ.1, hξ.2]

private noncomputable def cosineModeMeanZero (s : ℝ) : MeanZeroTorusSobolev 3 s :=
  ⟨{ toBox := cosineModeBox s
     conj_coeff := fun ξ ↦ by
       change ((if -ξ = witnessMode then (1 : ℂ) else 0) +
           (if -ξ = -witnessMode then (1 : ℂ) else 0)) =
         star ((if ξ = witnessMode then (1 : ℂ) else 0) +
           (if ξ = -witnessMode then (1 : ℂ) else 0))
       have h1 : (-ξ = witnessMode) ↔ (ξ = -witnessMode) :=
         ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩
       have h2 : (-ξ = -witnessMode) ↔ (ξ = witnessMode) := neg_inj
       simp_rw [h1, h2, star_add]
       split_ifs <;> simp },
   mem_meanZeroSubmodule.2 <| by
     change ((if (0 : Fin 3 → ℤ) = witnessMode then (1 : ℂ) else 0) +
         (if (0 : Fin 3 → ℤ) = -witnessMode then (1 : ℂ) else 0)) = 0
     rw [ite_eq_right witnessMode_ne_zero, ite_eq_right witnessMode_ne_neg_zero, add_zero]⟩

private noncomputable def witnessForce (s : ℝ) : MeanZeroVecTorusSobolev 3 s :=
  ![0, cosineModeMeanZero s, 0]

/-- Joint non-vacuity witness for Theorems 4, 5, and 6: there exist a genuinely non-isotropic
symmetric relaxed-elliptic viscosity tensor `A` on `ℝ³` (`n = 3`) and a nonzero smooth mean-zero
forcing `f ∈ (\dot{C}^∞_#)^3` yielding a nonzero smooth divergence-free Navier-Stokes solution
`(u, p) ∈ (\dot{C}^∞_#)^3 × \dot{C}^∞_#`. -/
theorem navierStokes_anisotropic_nonvacuity :
    ∃ (A : ViscosityTensor 3) (C_A : ℝ) (f : MeanZeroVecTorusSobolev 3 (-1))
      (u : DivFreeTorusSobolev 3 1) (p : MeanZeroTorusSobolev 3 0),
      IsSymmetric A ∧ IsRelaxedElliptic A C_A ∧
      (∀ lam mu : ℝ, A ≠ isotropicTensor 3 lam mu) ∧
      (∀ k : Fin 3, IsMeanZeroSmoothPeriodic (f k)) ∧ f ≠ 0 ∧
      (∀ j : Fin 3, IsMeanZeroSmoothPeriodic (u.1 j)) ∧ IsMeanZeroSmoothPeriodic p ∧ u ≠ 0 ∧
      incompressibleStokesOp 3 1 A (u, meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p) =
        meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op 3 (Or.inr rfl) u) := by
  let f := witnessForce (-1)
  have hf_sm : ∀ k : Fin 3, IsMeanZeroSmoothPeriodic (f k) := fun k ↦ by
    rw [isMeanZeroSmoothPeriodic_iff]; intro s
    fin_cases k
    · exact ⟨0, rfl⟩
    · refine ⟨cosineModeMeanZero s, funext fun ξ ↦ rfl⟩
    · exact ⟨0, rfl⟩
  have hf1_coeff : (f 1 : TorusSobolev 3 (-1)).coeff witnessMode = 1 := by
    change (if witnessMode = witnessMode then (1 : ℂ) else 0) +
        (if witnessMode = -witnessMode then (1 : ℂ) else 0) = 1
    simp [witnessMode_ne_neg]
  have hf_ne : f ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : MeanZeroVecTorusSobolev 3 (-1) ↦
      (v 1 : TorusSobolev 3 (-1)).coeff witnessMode) h
    simp only [Pi.zero_apply, ZeroMemClass.coe_zero, TorusSobolev.zero_coeff, hf1_coeff] at h0
    exact one_ne_zero h0
  obtain ⟨u, p, hu_sm, hp_sm, hall⟩ := navierStokes_exists_smooth (Or.inr rfl)
    isSymmetric_anisoWitnessTensor isRelaxedElliptic_anisoWitnessTensor f hf_sm
  obtain ⟨u1, p1, f1, huc, hpc, hfc, heq1⟩ := hall 1 le_rfl
  have hu_eq : u1 = u := by
    apply Subtype.ext; funext j; apply Subtype.ext; apply TorusSobolev.ext_coeff; exact huc j
  have hp_eq : p1 = meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p := by
    apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    rw [hpc ξ, meanZeroCast_coeff]
  have hf_eq : f1 = meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) f := by
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    rw [hfc k ξ, meanZeroVecCast_coeff]
  have heq_main : incompressibleStokesOp 3 1 anisoWitnessTensor
      (u, meanZeroCast (by norm_num : (0 : ℝ) = 1 - 1) p) =
      meanZeroVecCast (by norm_num : (-1 : ℝ) = 1 - 2) (f - convH1Op 3 (Or.inr rfl) u) := by
    rw [← hu_eq, ← hp_eq, heq1]
    ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
    simp only [Pi.sub_apply, Submodule.coe_sub, TorusSobolev.sub_coeff, hf_eq,
      meanZeroVecCast_coeff, convectionOp_eq_convH1Op_coeff (Or.inr rfl), hu_eq]
  have hu_ne : u ≠ 0 := by
    intro hu0
    subst hu0
    have hconv0 : convH1Op 3 (Or.inr rfl) 0 = 0 := by
      ext1 k; apply Subtype.ext; apply TorusSobolev.ext_coeff; intro ξ
      simp [convH1Op_coeff]
    rw [hconv0, sub_zero] at heq_main
    have hmode := congrArg (fun v : MeanZeroVecTorusSobolev 3 (1 - 2) ↦
      (v 1 : TorusSobolev 3 (1 - 2)).coeff witnessMode) heq_main
    rw [incompressibleStokesOp_apply, stokesMeanZeroOp_apply_fst_coeff,
      neg_stokesOp_coeff isSymmetric_anisoWitnessTensor] at hmode
    have hwm1 : witnessMode 1 = 0 := rfl
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sobolevCast_coeff, TorusSobolev.zero_coeff,
      MulZeroClass.mul_zero, Finset.sum_const_zero, hwm1, Int.cast_zero, MulZeroClass.zero_mul,
      zero_add, meanZeroVecCast_coeff, hf1_coeff] at hmode
    exact one_ne_zero hmode.symm
  exact ⟨anisoWitnessTensor, 1 / 2, f, u, p, isSymmetric_anisoWitnessTensor,
    isRelaxedElliptic_anisoWitnessTensor, anisoWitnessTensor_not_isotropic, hf_sm, hf_ne,
    hu_sm, hp_sm, hu_ne, heq_main⟩

end NonVacuity

end Papers.arxiv_2111_04170
