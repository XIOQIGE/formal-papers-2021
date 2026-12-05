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

public import Papers.arxiv_2111_04170.SobolevInequalities

/-!
# Toroidal Sobolev Duality Pairing and Weak Stokes Identity

This module formalizes the toroidal Sobolev duality pairing `⟨·, ·⟩_{𝕋}` on
`H^s_# × H^{-s}_#` and its vector counterpart, integration by parts, and the weak formulation
`\eqref{eq:mik51}` of the anisotropic Stokes operator from Sergey E. Mikhailov,
*Periodic Solutions in $\mathbb R^n$ for Stationary Anisotropic Stokes and Navier-Stokes Systems*
(`arXiv:2111.04170`, `stat-torus-paper5.tex`), under standard Lean
axioms.

## Main declarations

* `torusPairing`, `hasSum_torusPairing`, `torusPairing_eq_tsum`, `torusPairing_zero_eq_inner`,
  `abs_torusPairing_le`, `torusPairing_comm`, `torusPairing_partDeriv`: scalar duality pairing
  `H^s_# →L[ℝ] H^{-s}_# →L[ℝ] ℝ`, Cauchy–Schwarz inequality, and integration by parts.
* `vecTorusPairing`, `vecTorusPairing_apply`, `abs_vecTorusPairing_le_l2`,
  `abs_vecTorusPairing_le`, `vecTorusPairing_neg_stokesOp`: vector duality pairing and weak Stokes
  formulation `\eqref{eq:mik51}`.

## Source correspondence

* `stat-torus-paper5.tex` (``, ``,
  `\eqref{eq:mik51}`, lines 234–260, 720–735): all declarations in this module.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2111_04170

section DualityPairing

private lemma torusPairing_hasSum {n : ℕ} (s : ℝ) (u : TorusSobolev n s)
    (v : TorusSobolev n (-s)) :
    HasSum (fun ξ : Fin n → ℤ ↦ (star (u.coeff ξ) * v.coeff ξ).re)
      ⟪(toBesselℓ2 u : lp (fun _ : Fin n → ℤ ↦ ℂ) 2),
        (toBesselℓ2 v : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℝ := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : Fin n → ℤ ↦ ℂ) (toBesselℓ2 u) (toBesselℓ2 v)
  refine h.congr_fun fun ξ ↦ ?_
  simp only [toBesselℓ2_apply, Complex.inner, Complex.conj_ofReal, map_mul, Complex.star_def]
  have hmul : besselWeight s ξ * besselWeight (-s) ξ = 1 := by
    rw [← besselWeight_add, add_neg_cancel, besselWeight_zero_left]
  calc
    (starRingEnd ℂ (u.coeff ξ) * v.coeff ξ).re
      = (((besselWeight s ξ * besselWeight (-s) ξ : ℝ) : ℂ) *
          (starRingEnd ℂ (u.coeff ξ) * v.coeff ξ)).re := by
          rw [hmul, Complex.ofReal_one, one_mul]
    _ = (↑(besselWeight (-s) ξ) * v.coeff ξ *
          (↑(besselWeight s ξ) * starRingEnd ℂ (u.coeff ξ))).re := by
          congr 1; push_cast; ring

/-- Continuous `ℝ`-bilinear Sobolev duality pairing `⟨u, v⟩_{𝕋} : H^s_# →L[ℝ] H^{-s}_# →L[ℝ] ℝ`,
defined via Parseval's Bessel-weighted `ℓ²` inner product `⟪toBesselℓ2 u, toBesselℓ2 v⟫_ℝ`. -/
@[expose] def torusPairing {n : ℕ} (s : ℝ) :
    TorusSobolev n s →L[ℝ] TorusSobolev n (-s) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦
            ⟪(toBesselℓ2 u : lp (fun _ : Fin n → ℤ ↦ ℂ) 2),
              (toBesselℓ2 v : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℝ
          map_add' := fun v₁ v₂ ↦ by rw [map_add, inner_add_right]
          map_smul' := fun r v ↦ by
            rw [map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun u₁ u₂ ↦ by ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add,
        inner_add_left, LinearMap.add_apply]
      map_smul' := fun r u ↦ by ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul,
        inner_smul_left, conj_trivial, RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul] }
    1 fun u v ↦ by
      rw [one_mul, ← norm_toBesselℓ2 u, ← norm_toBesselℓ2 v]
      exact abs_real_inner_le_norm (toBesselℓ2 u) (toBesselℓ2 v)

theorem torusPairing_def {n : ℕ} (s : ℝ) (u : TorusSobolev n s) (v : TorusSobolev n (-s)) :
    torusPairing s u v =
      ⟪(toBesselℓ2 u : lp (fun _ : Fin n → ℤ ↦ ℂ) 2),
        (toBesselℓ2 v : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℝ :=
  rfl

/-- Parseval `HasSum` expansion of `torusPairing s u v` over Fourier modes. -/
theorem hasSum_torusPairing {n : ℕ} (s : ℝ) (u : TorusSobolev n s) (v : TorusSobolev n (-s)) :
    HasSum (fun ξ : Fin n → ℤ ↦ (star (u.coeff ξ) * v.coeff ξ).re) (torusPairing s u v) :=
  torusPairing_hasSum s u v

/-- Fourier-series representation of `torusPairing s u v`. -/
theorem torusPairing_eq_tsum {n : ℕ} (s : ℝ) (u : TorusSobolev n s) (v : TorusSobolev n (-s)) :
    torusPairing s u v = ∑' ξ : Fin n → ℤ, (star (u.coeff ξ) * v.coeff ξ).re :=
  (hasSum_torusPairing s u v).tsum_eq.symm

@[simp] theorem torusPairing_zero_eq_inner {n : ℕ} (u v : TorusSobolev n 0) :
    torusPairing 0 u (sobolevCast (neg_zero.symm) v) = ⟪u, v⟫_ℝ := by
  have h1 : (toBesselℓ2 (sobolevCast (neg_zero.symm) v) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      toBesselℓ2 v := by
    ext ξ; simp [toBesselℓ2_apply, sobolevCast_coeff]
  rw [torusPairing_def, h1, inner_toBesselℓ2]

/-- Cauchy–Schwarz inequality `|⟨u, v⟩_{𝕋}| ≤ ‖u‖_{H^s} * ‖v‖_{H^{-s}}`. -/
theorem abs_torusPairing_le {n : ℕ} (s : ℝ) (u : TorusSobolev n s) (v : TorusSobolev n (-s)) :
    |torusPairing s u v| ≤ ‖u‖ * ‖v‖ := by
  rw [torusPairing_def, ← norm_toBesselℓ2 u, ← norm_toBesselℓ2 v]
  exact abs_real_inner_le_norm (toBesselℓ2 u) (toBesselℓ2 v)

/-- Symmetry of the duality pairing under `s ↔ -s`. -/
theorem torusPairing_comm {n : ℕ} (s : ℝ) (u : TorusSobolev n s) (v : TorusSobolev n (-s)) :
    torusPairing s u v = torusPairing (-s) v (sobolevCast (neg_neg s).symm u) := by
  have heq : (toBesselℓ2 (sobolevCast (neg_neg s).symm u) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      toBesselℓ2 u := by
    ext ξ; simp [toBesselℓ2_apply, sobolevCast_coeff]
  rw [torusPairing_def, torusPairing_def, heq, real_inner_comm]

/-- Integration by parts on `𝕋ⁿ`: `⟨∂_α u, v⟩ = -⟨u, ∂_α v⟩`. -/
theorem torusPairing_partDeriv {n : ℕ} (s : ℝ) (α : Fin n) (u : TorusSobolev n (s + 1))
    (v : TorusSobolev n (-s)) :
    torusPairing s (partDeriv n s α u) v =
      -(torusPairing (s + 1) u
        (sobolevCast (by ring : -s - 1 = -(s + 1))
          (partDeriv n (-s - 1) α (sobolevCast (by ring : -s = (-s - 1) + 1) v)))) := by
  have h1 := hasSum_torusPairing s (partDeriv n s α u) v
  have h2 := (hasSum_torusPairing (s + 1) u
    (sobolevCast (by ring : -s - 1 = -(s + 1))
      (partDeriv n (-s - 1) α (sobolevCast (by ring : -s = (-s - 1) + 1) v)))).neg
  refine h1.unique (h2.congr_fun fun ξ ↦ ?_)
  simp only [partDeriv_coeff, sobolevCast_coeff, map_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofNat, Complex.conj_I, map_intCast]
  have heq : (2 * ↑Real.pi * -Complex.I * ↑(ξ α) * starRingEnd ℂ (u.coeff ξ) * v.coeff ξ).re =
      -(starRingEnd ℂ (u.coeff ξ) * (2 * ↑Real.pi * Complex.I * ↑(ξ α) * v.coeff ξ)).re := by
    have hc : 2 * ↑Real.pi * -Complex.I * ↑(ξ α) * starRingEnd ℂ (u.coeff ξ) * v.coeff ξ =
        -(starRingEnd ℂ (u.coeff ξ) * (2 * ↑Real.pi * Complex.I * ↑(ξ α) * v.coeff ξ)) := by
      ring
    rw [hc, Complex.neg_re]
  exact heq

/-- Vector Sobolev duality pairing `⟨u, v⟩_{𝕋} = ∑_k ⟨u_k, v_k⟩_{𝕋}` on
`\mathbf{H}^s_# × \mathbf{H}^{-s}_#`. -/
@[expose] def vecTorusPairing {n : ℕ} (s : ℝ) :
    VecTorusSobolev n s →L[ℝ] VecTorusSobolev n (-s) →L[ℝ] ℝ :=
  ∑ k : Fin n,
    ContinuousLinearMap.bilinearComp (torusPairing (n := n) s)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ TorusSobolev n s) k)
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ TorusSobolev n (-s)) k)

/-- Componentwise evaluation of `vecTorusPairing`. -/
theorem vecTorusPairing_apply {n : ℕ} (s : ℝ) (u : VecTorusSobolev n s)
    (v : VecTorusSobolev n (-s)) :
    vecTorusPairing s u v = ∑ k : Fin n, torusPairing s (u k) (v k) := by
  simp only [vecTorusPairing, sum_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.proj_apply]

/-- Componentwise Cauchy–Schwarz bound for `vecTorusPairing`. -/
theorem abs_vecTorusPairing_le_l2 {n : ℕ} (s : ℝ) (u : VecTorusSobolev n s)
    (v : VecTorusSobolev n (-s)) :
    |vecTorusPairing s u v| ≤
      Real.sqrt (∑ k : Fin n, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖v k‖ ^ 2) := by
  rw [vecTorusPairing_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ ↦ abs_torusPairing_le s (u k) (v k)).trans ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun k ↦ ‖u k‖) (fun k ↦ ‖v k‖)

/-- Norm bound `|⟨u, v⟩_{𝕋}| ≤ n * ‖u‖ * ‖v‖` in Mathlib `Pi` norms. -/
theorem abs_vecTorusPairing_le {n : ℕ} (s : ℝ) (u : VecTorusSobolev n s)
    (v : VecTorusSobolev n (-s)) :
    |vecTorusPairing s u v| ≤ (n : ℝ) * ‖u‖ * ‖v‖ := by
  refine (abs_vecTorusPairing_le_l2 s u v).trans ?_
  have hu : Real.sqrt (∑ k : Fin n, ‖u k‖ ^ 2) ≤ Real.sqrt (n : ℝ) * ‖u‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm u k) 2).trans_eq (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
  have hv : Real.sqrt (∑ k : Fin n, ‖v k‖ ^ 2) ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    exact (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _)
      (norm_le_pi_norm v k) 2).trans_eq (by simp [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)])
  calc
    Real.sqrt (∑ k : Fin n, ‖u k‖ ^ 2) * Real.sqrt (∑ k : Fin n, ‖v k‖ ^ 2)
      ≤ (Real.sqrt (n : ℝ) * ‖u‖) * (Real.sqrt (n : ℝ) * ‖v‖) := by gcongr
    _ = (Real.sqrt (n : ℝ) ^ 2) * ‖u‖ * ‖v‖ := by ring
    _ = (n : ℝ) * ‖u‖ * ‖v‖ := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Weak formulation `\eqref{eq:mik51}` of the anisotropic Stokes operator on
`(\mathbf{H}^1_# × H^0_#) × \mathbf{H}^1_#`:
`⟨-ℒ(w, q), φ⟩_{𝕋} = ∑_{k,j,α,β} a_{kj}^{αβ} ⟨E_{jβ}(w), E_{kα}(φ)⟩_{L²} - ⟨q, div φ⟩_{L²}`. -/
theorem vecTorusPairing_neg_stokesOp {n : ℕ} {A : ViscosityTensor n} (hA : IsSymmetric A)
    (w : VecTorusSobolev n 1) (q : TorusSobolev n 0) (φ : VecTorusSobolev n 1) :
    vecTorusPairing (-1)
        (-(stokesOp n (-1) A
          (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w j),
            sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q)))
        (fun k ↦ sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) =
      (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
            symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (φ i))⟫_ℝ) -
        torusPairing 0 q (sobolevCast (neg_zero.symm)
          (divOp n 0 (fun i ↦ sobolevCast (zero_add 1).symm (φ i)))) := by
  rw [vecTorusPairing_apply]
  have hcomp (k : Fin n) :
      -(stokesOp n (-1) A
        (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w j),
          sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q) k) =
        (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β • (-(partDeriv n (-1) α (symGrad n (-1 + 1) j β
            (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
              (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))))) +
        partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q) := by
    simp only [stokesOp_apply, Pi.sub_apply, viscousOp_apply, viscousOpComp_def, gradOp_apply]
    rw [neg_sub, sub_eq_add_neg, add_comm]
    congr 1
    simp only [Finset.sum_neg_distrib, smul_neg]
  have hL :
      (∑ k : Fin n, torusPairing (-1)
        (-(stokesOp n (-1) A
          (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w j),
            sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q) k))
        (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))) =
      (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          torusPairing (-1)
            (-(partDeriv n (-1) α (symGrad n (-1 + 1) j β
              (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
                (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))))
            (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))) +
        ∑ k : Fin n, torusPairing (-1)
          (partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q))
          (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) := by
    have hpt (k : Fin n) :
        torusPairing (-1)
          (-(stokesOp n (-1) A
            (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w j),
              sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q) k))
          (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) =
          (∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
            A k j α β *
              torusPairing (-1)
                (-(partDeriv n (-1) α (symGrad n (-1 + 1) j β
                  (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
                    (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))))
                (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))) +
            torusPairing (-1)
              (partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q))
              (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) := by
      rw [hcomp k, map_add, add_apply, map_sum, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul]
    simp_rw [hpt, Finset.sum_add_distrib]
  have hvisc_term (k j α β : Fin n) :
      torusPairing (-1)
          (-(partDeriv n (-1) α (symGrad n (-1 + 1) j β
            (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
              (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))))
          (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) =
        ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
          partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k))⟫_ℝ := by
    rw [map_neg, neg_apply, torusPairing_partDeriv (-1) α]
    rw [neg_neg]
    have h_inner := hasSum_torusPairing (-1 + 1)
      (symGrad n (-1 + 1) j β (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
        (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))
      (sobolevCast (by norm_num : -(-1 : ℝ) - 1 = -(-1 + 1))
        (partDeriv n (-(-1 : ℝ) - 1) α
          (sobolevCast (by norm_num : -(-1 : ℝ) = (-(-1 : ℝ) - 1) + 1)
            (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)))))
    have h_inner2 := hasSum_torusPairing 0
      (symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)))
      (sobolevCast (neg_zero.symm)
        (partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k))))
    have heq_sum : torusPairing (-1 + 1)
          (symGrad n (-1 + 1) j β (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
            (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))
          (sobolevCast (by norm_num : -(-1 : ℝ) - 1 = -(-1 + 1))
            (partDeriv n (-(-1 : ℝ) - 1) α
              (sobolevCast (by norm_num : -(-1 : ℝ) = (-(-1 : ℝ) - 1) + 1)
                (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))))) =
        torusPairing 0
          (symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)))
          (sobolevCast (neg_zero.symm)
            (partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k)))) := by
      refine h_inner.unique (h_inner2.congr_fun fun ξ ↦ ?_)
      simp
    rw [heq_sum, torusPairing_zero_eq_inner]
  have hvisc_sym :
      (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
            partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k))⟫_ℝ) =
      ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
        A k j α β *
          ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
            symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (φ i))⟫_ℝ := by
    have hsym_phi (k α : Fin n) :
        symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (φ i)) =
          (1 / 2 : ℝ) • partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ α)) +
            (1 / 2 : ℝ) • partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k)) :=
      symGrad_def n 0 k α _
    simp_rw [hsym_phi, inner_add_right, inner_smul_right, _root_.mul_add, Finset.sum_add_distrib]
    have hswap :
        (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β * ((1 / 2 : ℝ) *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
              partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ α))⟫_ℝ)) =
        ∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β * ((1 / 2 : ℝ) *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
              partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k))⟫_ℝ) := by
      rw [Finset.sum_comm]
      have h2 : ∀ j : Fin n,
          (∑ k : Fin n, ∑ α : Fin n, ∑ β : Fin n, A k j α β * ((1 / 2 : ℝ) *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
              partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ α))⟫_ℝ)) =
            ∑ k : Fin n, ∑ α : Fin n, ∑ β : Fin n, A k j α β * ((1 / 2 : ℝ) *
              ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
                partDeriv n 0 α (sobolevCast (zero_add 1).symm (φ k))⟫_ℝ) := by
        intro j
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦
          Finset.sum_congr rfl fun β _ ↦ ?_
        rw [hA.swap_outer α j k β]
      simp_rw [h2]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun α _ ↦ by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun β _ ↦ by ring
  have hpres :
      (∑ k : Fin n, torusPairing (-1)
        (partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q))
        (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))) =
      -(torusPairing 0 q (sobolevCast (neg_zero.symm)
        (divOp n 0 (fun i ↦ sobolevCast (zero_add 1).symm (φ i))))) := by
    have hp (k : Fin n) :
        torusPairing (-1)
          (partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q))
          (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) =
          -(torusPairing 0 q (sobolevCast (neg_zero.symm)
            (partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ k))))) := by
      rw [torusPairing_partDeriv (-1) k]
      congr 1
      refine (hasSum_torusPairing (-1 + 1) _ _).unique ((hasSum_torusPairing 0 _ _).congr_fun
        fun ξ ↦ ?_)
      simp only [sobolevCast_coeff, partDeriv_coeff]
    simp_rw [hp, Finset.sum_neg_distrib, divOp_def]
    congr 1
    have hsum_cast : sobolevCast (neg_zero.symm)
        (∑ k : Fin n, partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ k))) =
        ∑ k : Fin n, sobolevCast (neg_zero.symm)
          (partDeriv n 0 k (sobolevCast (zero_add 1).symm (φ k))) :=
      map_sum _ _ _
    rw [hsum_cast, map_sum]
  calc
    (∑ k : Fin n, torusPairing (-1)
        (-(stokesOp n (-1) A
          (fun j ↦ sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w j),
            sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q) k))
        (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)))
      = (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β *
            torusPairing (-1)
              (-(partDeriv n (-1) α (symGrad n (-1 + 1) j β
                (fun i ↦ sobolevCast (by norm_num : (-1 : ℝ) + 2 = -1 + 1 + 1)
                  (sobolevCast (by norm_num : (1 : ℝ) = -1 + 2) (w i))))))
              (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k))) +
          ∑ k : Fin n, torusPairing (-1)
            (partDeriv n (-1) k (sobolevCast (by norm_num : (0 : ℝ) = -1 + 1) q))
            (sobolevCast (by norm_num : (1 : ℝ) = -(-1 : ℝ)) (φ k)) := hL
    _ = (∑ k : Fin n, ∑ j : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          A k j α β *
            ⟪symGrad n 0 j β (fun i ↦ sobolevCast (zero_add 1).symm (w i)),
              symGrad n 0 k α (fun i ↦ sobolevCast (zero_add 1).symm (φ i))⟫_ℝ) -
          torusPairing 0 q (sobolevCast (neg_zero.symm)
            (divOp n 0 (fun i ↦ sobolevCast (zero_add 1).symm (φ i)))) := by
        simp_rw [hvisc_term]
        rw [hvisc_sym, hpres, sub_eq_add_neg]

end DualityPairing

end Papers.arxiv_2111_04170
