module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2110_12366.ContinuousFlowProperties
public import Papers.arxiv_2110_12366.MatrixNorms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Local Truncation Error and Finite-Time Grönwall Convergence for Model B

Formalizes the uniform `O(h^2)` local truncation error, Frobenius Lipschitz bound, and
finite-time `O(h)` Grönwall convergence estimate for Discrete Lohe Matrix Model B (`dlmBStep` /
`dlmBFlow`) relative to a continuous Lohe matrix solution `U`, supporting Theorem 6.6(ii)
(`\label{T6.2}`, `(D-15)`), proved under standard Lean axioms.

## Main declarations

- `frobNorm_skewCoupling_sub_le_two_mul`: Frobenius Lipschitz bound on `skewCoupling`.
- `relPosDist_le_two_mul_of_frobNorm_le`: relative-position distance bound from entrywise error.
- `frobNorm_dlmBStep_sub_continuous_le`: uniform `O(h^2)` local truncation error of `dlmBStep`.
- `dlmBStep_lipschitz_frobNorm`: Frobenius Lipschitz bound on `dlmBStep` for unitary ensembles.
- `frobNorm_dlmBFlow_sub_continuous_le`: finite-time `O(h)` Grönwall error bound for `dlmBFlow`.
- `relPosDist_dlmBFlow_sub_continuous_le`: finite-time `O(h)` relative-position error bound.
- `ensembleDiam_le_add_two_mul_of_frobNorm_le`: diameter perturbation bound from entrywise error.

## Source correspondence

Corresponds to Section 6.1.3 of `main.tex` (`arXiv:2110.12366v3`):
- Continuous-to-discrete convergence support for Theorem 6.6(ii) (`\label{T6.2}`, `(D-15)`,
  lines 1396–1417).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

private lemma frobNorm_sub_le_add' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  simpa only [sub_eq_add_neg, frobNorm_neg] using frobNorm_add_le A (-B)

private lemma exp_neg_smul_mul_exp_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    NormedSpace.exp ((-t) • M) * NormedSpace.exp (t • M) = 1 := by
  have hcomm : Commute ((-t) • M) (t • M) := by
    change ((-t) • M) * (t • M) = (t • M) * ((-t) • M)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
      mul_comm]
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

private lemma continuous_frobNorm (d : ℕ) :
    Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm X) := by
  have heq : (fun X : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm X) =
      fun X ↦ Real.sqrt (∑ i : Fin d, ∑ j : Fin d, Complex.normSq (X i j)) := by
    ext X
    rw [← Real.sqrt_sq (frobNorm_nonneg X), frobNorm_eq_norm]
    open scoped Matrix.Norms.Frobenius in
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
  rw [heq]
  have hsq : Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦
      ∑ i : Fin d, ∑ j : Fin d, Complex.normSq (X i j)) := by
    fun_prop
  exact Real.continuous_sqrt.comp hsq

/-! ### Uniform `O(h^2)` Local Truncation Error and Lipschitz Bounds for `dlmBStep` -/

section DiscreteErrorAndLipschitz

variable {N d : ℕ}

/-- Frobenius Lipschitz bound on `skewCoupling` for two unitary ensembles with pointwise Frobenius
bound `\delta`: `‖\Delta_i(X) - \Delta_i(Y)‖_F \le 2 \delta`. -/
theorem frobNorm_skewCoupling_sub_le_two_mul {X Y : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ k, X k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hY : ∀ k, Y k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {δ : ℝ} (hδ : ∀ k, frobNorm (X k - Y k) ≤ δ) (i : Fin N) :
    frobNorm (skewCoupling X i - skewCoupling Y i) ≤ 2 * δ := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hprod : ∀ a b : Fin N, frobNorm (X a * (X b)ᴴ - Y a * (Y b)ᴴ) ≤ 2 * δ := fun a b ↦ by
    have hXb : opNorm (X b)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]; exact opNorm_unitary_le_one (hX b)
    have hYa : opNorm (Y a) ≤ 1 := opNorm_unitary_le_one (hY a)
    have hsub := frobNorm_mul_sub_mul_le (A₁ := X a) (B₂ := (Y b)ᴴ) hXb hYa
    rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose] at hsub
    linarith [hδ a, hδ b]
  rw [skewCoupling_eq_sum, skewCoupling_eq_sum, ← smul_sub, ← Finset.sum_sub_distrib,
    frobNorm_smul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast]
  have hterm : ∀ k : Fin N,
      frobNorm ((X k * (X i)ᴴ - X i * (X k)ᴴ) - (Y k * (Y i)ᴴ - Y i * (Y k)ᴴ)) ≤ 4 * δ := fun k ↦ by
    have hr : (X k * (X i)ᴴ - X i * (X k)ᴴ) - (Y k * (Y i)ᴴ - Y i * (Y k)ᴴ) =
        (X k * (X i)ᴴ - Y k * (Y i)ᴴ) - (X i * (X k)ᴴ - Y i * (Y k)ᴴ) := by abel
    rw [hr]
    linarith [frobNorm_sub_le_add' (X k * (X i)ᴴ - Y k * (Y i)ᴴ) (X i * (X k)ᴴ - Y i * (Y k)ᴴ),
      hprod k i, hprod i k]
  calc (2 * (N : ℝ))⁻¹ *
        frobNorm (∑ k : Fin N, ((X k * (X i)ᴴ - X i * (X k)ᴴ) - (Y k * (Y i)ᴴ - Y i * (Y k)ᴴ)))
      ≤ (2 * (N : ℝ))⁻¹ * ∑ _k : Fin N, 4 * δ :=
        mul_le_mul_of_nonneg_left ((frobNorm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ hterm k)) (by positivity)
    _ = 2 * δ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN.ne']; ring

/-- Relative-position distance bound `relPosDist X Y \le 2 \delta` for unitary ensembles
satisfying `‖X_k - Y_k‖_F \le \delta`. -/
theorem relPosDist_le_two_mul_of_frobNorm_le {X Y : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ k, X k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hY : ∀ k, Y k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ : ∀ k, frobNorm (X k - Y k) ≤ δ) :
    relPosDist X Y ≤ 2 * δ := by
  cases N with
  | zero => simp [relPosDist_def, hδ₀]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    rw [relPosDist_le_iff]
    intro i j
    have hXj : opNorm (X j)ᴴ ≤ 1 := by
      rw [opNorm_conjTranspose]; exact opNorm_unitary_le_one (hX j)
    have hYi : opNorm (Y i) ≤ 1 := opNorm_unitary_le_one (hY i)
    have hsub := frobNorm_mul_sub_mul_le (A₁ := X i) (B₂ := (Y j)ᴴ) hXj hYi
    rw [← Matrix.conjTranspose_sub, frobNorm_conjTranspose] at hsub
    linarith [hδ i, hδ j]

private lemma frobNorm_exp_neg_I_smul_sub_one_le {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (r : ℝ) :
    frobNorm (NormedSpace.exp (-(Complex.I * (r : ℂ)) • H) - 1) ≤ |r| * frobNorm H := by
  simpa using frobNorm_exp_neg_I_smul_sub_le hH Matrix.isHermitian_zero r

private lemma frobNorm_exp_skewHermitian_sub_one_le {X : Matrix (Fin d) (Fin d) ℂ}
    (hX : Xᴴ = -X) (r : ℝ) :
    frobNorm (NormedSpace.exp ((r : ℂ) • X) - 1) ≤ |r| * frobNorm X := by
  simpa using
    frobNorm_exp_skewHermitian_sub_le hX (by simp : (0 : Matrix (Fin d) (Fin d) ℂ)ᴴ = -0) r

/-- Uniform `O(h^2)` local truncation error of `dlmBStep` relative to a continuous Lohe matrix
solution `U` on `[0, \infty) \times [0, 1]` (supporting Theorem 6.6(ii),
`main.tex:1396–1417`). -/
theorem frobNorm_dlmBStep_sub_continuous_le
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ t : ℝ, 0 ≤ t → ∀ h ∈ Icc (0 : ℝ) 1, ∀ i : Fin N,
        frobNorm (dlmBStep H κ h (fun k ↦ U k t) i - U i (t + h)) ≤ K₂ * h ^ 2 := by
  cases N with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ i ↦ i.elim0⟩
  | succ m =>
    open scoped Matrix.Norms.Frobenius in
    obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
    let H_max : ℝ := (Finset.univ : Finset (Fin (m + 1))).sup' ⟨0, Finset.mem_univ _⟩
      (fun k ↦ frobNorm (H k))
    have hH_max_le : ∀ k, frobNorm (H k) ≤ H_max :=
      fun k ↦ Finset.le_sup' (fun k : Fin (m + 1) ↦ frobNorm (H k)) (Finset.mem_univ k)
    have hH_max_nonneg : 0 ≤ H_max := (frobNorm_nonneg (H 0)).trans (hH_max_le 0)
    let B₁ : ℝ := H_max + |κ| * Real.sqrt d
    have hB₁_nonneg : 0 ≤ B₁ := by dsimp only [B₁]; positivity
    have hΔ_frob : ∀ (V : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ),
        (∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ) → ∀ k,
        frobNorm (skewCoupling V k) ≤ Real.sqrt d := fun V hV k ↦ by
      calc frobNorm (skewCoupling V k)
          = frobNorm (skewCoupling V k * 1) := by rw [Matrix.mul_one]
        _ ≤ opNorm (skewCoupling V k) * frobNorm (1 : Matrix (Fin d) (Fin d) ℂ) :=
            frobNorm_mul_le_opNorm_mul_frobNorm _ _
        _ ≤ 1 * Real.sqrt d := mul_le_mul (opNorm_skewCoupling_le_one hV k)
            (frobNorm_one_eq_sqrt d).le (frobNorm_nonneg _) zero_le_one
        _ = Real.sqrt d := one_mul _
    have hU_deriv_bound : ∀ k : Fin (m + 1), ∀ τ : ℝ, 0 < τ →
        frobNorm ((-(Complex.I) • H k + (κ : ℂ) • skewCoupling (fun r ↦ U r τ) k) * U k τ) ≤ B₁ :=
      fun k τ hτ ↦ by
        have hUk := hU.mem_unitaryGroup hH hU₀ k hτ.le
        rw [frobNorm_mul_unitary hUk]
        have h1 : frobNorm (-(Complex.I) • H k) = frobNorm (H k) := by
          rw [neg_smul, frobNorm_neg, frobNorm_smul, Complex.norm_I, one_mul]
        have h2 : frobNorm ((κ : ℂ) • skewCoupling (fun r ↦ U r τ) k) ≤ |κ| * Real.sqrt d := by
          rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (hΔ_frob _ (fun r ↦ hU.mem_unitaryGroup hH hU₀ r hτ.le) k) (abs_nonneg κ)
        exact (frobNorm_add_le _ _).trans (by rw [h1]; exact add_le_add (hH_max_le k) h2)
    have hU_lip : ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s → ∀ k : Fin (m + 1),
        frobNorm (U k (t + s) - U k t) ≤ B₁ * s := fun t ht s hs k ↦ by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · simp
      · have heps : ∀ ε ∈ Ioo 0 s, frobNorm (U k (t + s) - U k (t + ε)) ≤ B₁ * s :=
          fun ε ⟨hε₀, hεs⟩ ↦ by
          have hseg : ∀ τ ∈ Icc (t + ε) (t + s), HasDerivWithinAt (U k)
              ((-(Complex.I) • H k + (κ : ℂ) • skewCoupling (fun r ↦ U r τ) k) * U k τ)
              (Icc (t + ε) (t + s)) τ := fun τ hτ ↦
            (hU_deriv k τ (by linarith [hτ.1])).hasDerivWithinAt
          have hbd : ∀ τ ∈ Icc (t + ε) (t + s),
              ‖(-(Complex.I) • H k + (κ : ℂ) • skewCoupling (fun r ↦ U r τ) k) * U k τ‖ ≤ B₁ :=
            fun τ hτ ↦ by rw [← frobNorm_eq_norm]; exact hU_deriv_bound k τ (by linarith [hτ.1])
          have hmvt := (convex_Icc (t + ε) (t + s)).norm_image_sub_le_of_norm_hasDerivWithin_le
            hseg hbd
            (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
          rw [← frobNorm_eq_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left (by linarith) hB₁_nonneg)
        have hlim : Tendsto (fun ε : ℝ ↦ frobNorm (U k (t + s) - U k (t + ε)))
            (𝓝[Ioo 0 s] 0) (𝓝 (frobNorm (U k (t + s) - U k t))) := by
          have hc_t : ContinuousWithinAt (U k) (Ici 0) t := (hU_cont k).continuousWithinAt ht
          have ht_add : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[Ioo 0 s] 0) (𝓝[Ici 0] t) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have hadd : Continuous (fun ε : ℝ ↦ t + ε) := continuous_const.add continuous_id
              simpa using (hadd.tendsto 0).mono_left nhdsWithin_le_nhds
            · exact eventually_nhdsWithin_of_forall fun ε hε ↦ mem_Ici.2 (by linarith [hε.1])
          have hc_norm :
              Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm (U k (t + s) - X)) :=
            (continuous_frobNorm d).comp (continuous_const.sub continuous_id)
          exact (hc_norm.tendsto (U k t)).comp (hc_t.tendsto.comp ht_add)
        have hne : (𝓝[Ioo 0 s] (0 : ℝ)).NeBot := by
          rw [nhdsWithin_Ioo_eq_nhdsGT hs_pos]; exact nhdsGT_neBot 0
        exact le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ heps ε hε)
    let K₂ : ℝ := 4 * |κ| * B₁
    refine ⟨K₂, by positivity, fun t ht h hh i ↦ ?_⟩
    rcases eq_or_lt_of_le hh.1 with rfl | hh_pos
    · simp [dlmBStep_def]
    · let E_H : ℝ → Matrix (Fin d) (Fin d) ℂ :=
        fun s ↦ NormedSpace.exp ((Complex.I * (s : ℂ)) • H i)
      let E_Δ : ℝ → Matrix (Fin d) (Fin d) ℂ :=
        fun s ↦ NormedSpace.exp (((κ * s : ℝ) : ℂ) • skewCoupling (fun k ↦ U k t) i)
      let V : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ E_H s * U i (t + s)
      let W : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ E_Δ s * U i t
      have hEH_unit : ∀ s : ℝ, E_H s ∈ Matrix.unitaryGroup (Fin d) ℂ := fun s ↦ by
        have hsmul : (Complex.I * (s : ℂ)) • H i = -(Complex.I * ((-s : ℝ) : ℂ)) • H i := by
          push_cast; rw [mul_neg, neg_neg]
        dsimp only [E_H]; rw [hsmul]; exact exp_neg_I_smul_mem_unitaryGroup (hH i) (-s)
      have hEΔ_unit : ∀ s : ℝ, E_Δ s ∈ Matrix.unitaryGroup (Fin d) ℂ := fun s ↦
        exp_mem_unitaryGroup_of_skewHermitian <| by
          rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
            conjTranspose_skewCoupling, smul_neg]
      have hEH_deriv : ∀ s : ℝ, HasDerivAt E_H (E_H s * (Complex.I • H i)) s := fun s ↦ by
        have hsmul : ∀ τ : ℝ, (Complex.I * (τ : ℂ)) • H i = τ • (Complex.I • H i) := fun τ ↦ by
          ext a b; simp [Complex.real_smul]; ring
        dsimp only [E_H]; simp_rw [hsmul]
        exact hasDerivAt_exp_smul_const (Complex.I • H i) s
      have hEΔ_deriv : ∀ s : ℝ,
          HasDerivAt E_Δ (E_Δ s * ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i)) s := fun s ↦ by
        have hsmul : ∀ τ : ℝ, ((κ * τ : ℝ) : ℂ) • skewCoupling (fun k ↦ U k t) i =
            τ • ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i) := fun τ ↦ by
          ext a b; simp [Complex.real_smul]; ring
        dsimp only [E_Δ]; simp_rw [hsmul]
        exact hasDerivAt_exp_smul_const ((κ : ℂ) • skewCoupling (fun k ↦ U k t) i) s
      have hVW_deriv : ∀ s : ℝ, 0 < s → HasDerivAt (fun τ ↦ V τ - W τ)
          ((κ : ℂ) • (E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
            E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t)) s := fun s hs ↦ by
        have hUs : HasDerivAt (fun τ ↦ U i (t + τ))
            ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling (fun k ↦ U k (t + s)) i) *
              U i (t + s)) s := by
          have hadd : HasDerivAt (fun x ↦ t + x) 1 s := (hasDerivAt_id s).const_add t
          refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
          have hent := (hasDerivAt_pi.1 ((hasDerivAt_pi.1
            (hU_deriv i (t + s) (by linarith))) a)) b
          exact (hent.scomp s hadd).congr_deriv (by simp)
        have hVd := hasDerivAt_frobMul (hEH_deriv s) hUs
        have hWd := (hEΔ_deriv s).mul_const (U i t)
        refine (hVd.sub hWd).congr_deriv ?_
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_smul,
          Matrix.neg_mul, Matrix.mul_neg, smul_sub, Matrix.mul_assoc]
        abel
      have hVW_bound : ∀ s ∈ Icc 0 h,
          frobNorm ((κ : ℂ) • (E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
            E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t)) ≤ K₂ * h := fun s hs ↦ by
        have hU_ts_u : ∀ k, U k (t + s) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
          fun k ↦ hU.mem_unitaryGroup hH hU₀ k (by linarith [hs.1])
        have hU_t_u : ∀ k, U k t ∈ Matrix.unitaryGroup (Fin d) ℂ :=
          fun k ↦ hU.mem_unitaryGroup hH hU₀ k ht
        let Aseq : Fin 3 → Matrix (Fin d) (Fin d) ℂ :=
          ![E_H s, skewCoupling (fun k ↦ U k (t + s)) i, U i (t + s)]
        let Bseq : Fin 3 → Matrix (Fin d) (Fin d) ℂ :=
          ![E_Δ s, skewCoupling (fun k ↦ U k t) i, U i t]
        have hA_op : ∀ p : Fin 3, opNorm (Aseq p) ≤ 1 := fun p ↦ by
          fin_cases p
          · exact opNorm_unitary_le_one (hEH_unit s)
          · exact opNorm_skewCoupling_le_one hU_ts_u i
          · exact opNorm_unitary_le_one (hU_ts_u i)
        have hB_op : ∀ p : Fin 3, opNorm (Bseq p) ≤ 1 := fun p ↦ by
          fin_cases p
          · exact opNorm_unitary_le_one (hEΔ_unit s)
          · exact opNorm_skewCoupling_le_one hU_t_u i
          · exact opNorm_unitary_le_one (hU_t_u i)
        have hfin := frobNorm_finProd_sub_le 3 Aseq Bseq hA_op hB_op
        have hprod_eq : (List.ofFn Aseq).prod - (List.ofFn Bseq).prod =
            E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
              E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t := by
          simp [Aseq, Bseq, Matrix.mul_assoc]
        rw [hprod_eq, Fin.sum_univ_three] at hfin
        have hb0 : frobNorm (Aseq 0 - Bseq 0) ≤ B₁ * s := by
          change frobNorm (E_H s - E_Δ s) ≤ B₁ * s
          have hE1 : frobNorm (E_H s - 1) ≤ H_max * s := by
            have hneg : (Complex.I * (s : ℂ)) • H i = -(Complex.I * ((-s : ℝ) : ℂ)) • H i := by
              push_cast; rw [mul_neg, neg_neg]
            dsimp only [E_H]; rw [hneg]
            calc frobNorm (NormedSpace.exp (-(Complex.I * ((-s : ℝ) : ℂ)) • H i) - 1)
                ≤ |-s| * frobNorm (H i) := frobNorm_exp_neg_I_smul_sub_one_le (hH i) (-s)
              _ = s * frobNorm (H i) := by rw [abs_neg, abs_of_nonneg hs.1]
              _ ≤ H_max * s := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hH_max_le i) hs.1
          have hE2 : frobNorm (E_Δ s - 1) ≤ (|κ| * Real.sqrt d) * s := by
            calc frobNorm (E_Δ s - 1)
                ≤ |κ * s| * frobNorm (skewCoupling (fun k ↦ U k t) i) :=
                  frobNorm_exp_skewHermitian_sub_one_le (conjTranspose_skewCoupling _ i) (κ * s)
              _ = (|κ| * s) * frobNorm (skewCoupling (fun k ↦ U k t) i) := by
                  rw [abs_mul, abs_of_nonneg hs.1]
              _ ≤ (|κ| * s) * Real.sqrt d :=
                  mul_le_mul_of_nonneg_left (hΔ_frob _ hU_t_u i) (mul_nonneg (abs_nonneg κ) hs.1)
              _ = (|κ| * Real.sqrt d) * s := by ring
          calc frobNorm (E_H s - E_Δ s)
              ≤ frobNorm (E_H s - 1) + frobNorm (1 - E_Δ s) := frobNorm_sub_le _ 1 _
            _ = frobNorm (E_H s - 1) + frobNorm (E_Δ s - 1) := by rw [frobNorm_sub_rev 1 (E_Δ s)]
            _ ≤ B₁ * s := by dsimp only [B₁]; linarith
        have hb1 : frobNorm (Aseq 1 - Bseq 1) ≤ 2 * (B₁ * s) :=
          frobNorm_skewCoupling_sub_le_two_mul hU_ts_u hU_t_u (fun k ↦ hU_lip t ht s hs.1 k) i
        have hb2 : frobNorm (Aseq 2 - Bseq 2) ≤ B₁ * s := hU_lip t ht s hs.1 i
        rw [frobNorm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hs_h : 4 * |κ| * B₁ * s ≤ K₂ * h := by
          dsimp only [K₂]; exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
        calc |κ| * frobNorm (E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
              E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t)
            ≤ |κ| * (B₁ * s + 2 * (B₁ * s) + B₁ * s) :=
              mul_le_mul_of_nonneg_left (hfin.trans (add_le_add (add_le_add hb0 hb1) hb2))
                (abs_nonneg κ)
          _ = 4 * |κ| * B₁ * s := by ring
          _ ≤ K₂ * h := hs_h
      have hmvt_eps : ∀ ε ∈ Ioo 0 h, frobNorm ((V h - W h) - (V ε - W ε)) ≤ K₂ * h ^ 2 :=
        fun ε ⟨hε₀, hεh⟩ ↦ by
        have hseg : ∀ s ∈ Icc ε h, HasDerivWithinAt (fun τ ↦ V τ - W τ)
            ((κ : ℂ) • (E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
              E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t)) (Icc ε h) s :=
          fun s hs ↦ (hVW_deriv s (by linarith [hs.1])).hasDerivWithinAt
        have hbd : ∀ s ∈ Icc ε h,
            ‖(κ : ℂ) • (E_H s * skewCoupling (fun k ↦ U k (t + s)) i * U i (t + s) -
              E_Δ s * skewCoupling (fun k ↦ U k t) i * U i t)‖ ≤ K₂ * h :=
          fun s hs ↦ by
            rw [← frobNorm_eq_norm]; exact hVW_bound s ⟨by linarith [hs.1], hs.2⟩
        have hmvt := (convex_Icc ε h).norm_image_sub_le_of_norm_hasDerivWithin_le hseg hbd
          (left_mem_Icc.2 hεh.le) (right_mem_Icc.2 hεh.le)
        rw [← frobNorm_eq_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at hmvt
        calc frobNorm ((V h - W h) - (V ε - W ε))
            ≤ (K₂ * h) * (h - ε) := hmvt
          _ ≤ (K₂ * h) * h := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = K₂ * h ^ 2 := by ring
      have hVW_lim : Tendsto (fun ε : ℝ ↦ frobNorm ((V h - W h) - (V ε - W ε)))
          (𝓝[Ioo 0 h] 0) (𝓝 (frobNorm (V h - W h))) := by
        have hEH_c : Continuous E_H :=
          continuous_iff_continuousAt.2 fun s ↦ (hEH_deriv s).continuousAt
        have hEΔ_c : Continuous E_Δ :=
          continuous_iff_continuousAt.2 fun s ↦ (hEΔ_deriv s).continuousAt
        have hc_t : ContinuousWithinAt (U i) (Ici 0) t := (hU_cont i).continuousWithinAt ht
        have ht_add : Tendsto (fun ε : ℝ ↦ t + ε) (𝓝[Ioo 0 h] 0) (𝓝[Ici 0] t) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have hadd : Continuous (fun ε : ℝ ↦ t + ε) := continuous_const.add continuous_id
            simpa using (hadd.tendsto 0).mono_left nhdsWithin_le_nhds
          · exact eventually_nhdsWithin_of_forall fun ε hε ↦ mem_Ici.2 (by linarith [hε.1])
        have hV_lim : Tendsto V (𝓝[Ioo 0 h] 0) (𝓝 (V 0)) := by
          simpa [V] using ((hEH_c.tendsto 0).mono_left nhdsWithin_le_nhds).mul
            (hc_t.tendsto.comp ht_add)
        have hW_lim : Tendsto W (𝓝[Ioo 0 h] 0) (𝓝 (W 0)) :=
          ((hEΔ_c.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_const_nhds
        have hV0_W0 : V 0 - W 0 = 0 := by simp [V, W, E_H, E_Δ]
        have hc_norm :
            Continuous (fun X : Matrix (Fin d) (Fin d) ℂ ↦ frobNorm ((V h - W h) - X)) :=
          (continuous_frobNorm d).comp (continuous_const.sub continuous_id)
        have hcomp : Tendsto (fun ε : ℝ ↦ frobNorm ((V h - W h) - (V ε - W ε)))
            (𝓝[Ioo 0 h] 0) (𝓝 (frobNorm ((V h - W h) - (V 0 - W 0)))) :=
          (hc_norm.tendsto (V 0 - W 0)).comp (hV_lim.sub hW_lim)
        simpa only [hV0_W0, sub_zero] using hcomp
      have hne : (𝓝[Ioo 0 h] (0 : ℝ)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT hh_pos]; exact nhdsGT_neBot 0
      have hVh_Wh : frobNorm (V h - W h) ≤ K₂ * h ^ 2 :=
        le_of_tendsto hVW_lim (eventually_nhdsWithin_of_forall fun ε hε ↦ hmvt_eps ε hε)
      have hid : dlmBStep H κ h (fun k ↦ U k t) i - U i (t + h) =
          NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) * (W h - V h) := by
        have hinv : NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) * E_H h = 1 := by
          have h1 : -(Complex.I * (h : ℂ)) • H i = (-h) • (Complex.I • H i) := by
            ext a b; simp [Complex.real_smul]; ring
          have h2 : (Complex.I * (h : ℂ)) • H i = h • (Complex.I • H i) := by
            ext a b; simp [Complex.real_smul]; ring
          dsimp only [E_H]; rw [h1, h2]; exact exp_neg_smul_mul_exp_smul _ h
        dsimp only [W, V, E_Δ]
        rw [dlmBStep_def, Matrix.mul_sub, Matrix.mul_assoc _ _ (U i t),
          ← Matrix.mul_assoc _ (E_H h), hinv, Matrix.one_mul]
      rw [hid, frobNorm_unitary_mul (exp_neg_I_smul_mem_unitaryGroup (hH i) h), frobNorm_sub_rev]
      exact hVh_Wh


/-- Entrywise Frobenius Lipschitz continuity of `dlmBStep H κ h` on unitary ensembles:
`‖\Phi_i(X) - \Phi_i(Y)‖_F \le (1 + 2 |\kappa h|) \delta` whenever `‖X_k - Y_k‖_F \le \delta`. -/
theorem dlmBStep_lipschitz_frobNorm {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian)
    {X Y : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hX : ∀ k, X k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hY : ∀ k, Y k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (κ h : ℝ) {δ : ℝ} (hδ : ∀ k, frobNorm (X k - Y k) ≤ δ) (i : Fin N) :
    frobNorm (dlmBStep H κ h X i - dlmBStep H κ h Y i) ≤ (1 + 2 * |κ * h|) * δ := by
  have hid : dlmBStep H κ h X i - dlmBStep H κ h Y i =
      NormedSpace.exp (-(Complex.I * (h : ℂ)) • H i) *
        (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling X i) * X i -
          NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Y i) * Y i) := by
    simp only [dlmBStep_def, Matrix.mul_sub, Matrix.mul_assoc]
  rw [hid, frobNorm_unitary_mul (exp_neg_I_smul_mem_unitaryGroup (hH i) h)]
  have hEY_u : NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Y i) ∈
      Matrix.unitaryGroup (Fin d) ℂ := by
    refine exp_mem_unitaryGroup_of_skewHermitian ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_skewCoupling, smul_neg]
  have hprod : frobNorm (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling X i) * X i -
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Y i) * Y i) ≤
      frobNorm (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling X i) -
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Y i)) + frobNorm (X i - Y i) :=
    frobNorm_mul_sub_mul_le (opNorm_unitary_le_one (hX i)) (opNorm_unitary_le_one hEY_u)
  have hexp : frobNorm (NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling X i) -
        NormedSpace.exp (((κ * h : ℝ) : ℂ) • skewCoupling Y i)) ≤
      |κ * h| * (2 * δ) :=
    (frobNorm_exp_skewHermitian_sub_le (conjTranspose_skewCoupling X i)
      (conjTranspose_skewCoupling Y i) (κ * h)).trans
      (mul_le_mul_of_nonneg_left (frobNorm_skewCoupling_sub_le_two_mul hX hY hδ i)
        (abs_nonneg _))
  linarith [hδ i]

/-- Finite-time `O(h)` Grönwall convergence estimate for Discrete Lohe Matrix Model B relative to
a continuous Lohe matrix solution `U` with the same initial data `U^0`. -/
theorem frobNorm_dlmBFlow_sub_continuous_le
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ K₂ L : ℝ, 0 ≤ K₂ ∧ 0 < L ∧
      ∀ h ∈ Icc (0 : ℝ) 1, ∀ n : ℕ, ∀ i : Fin N,
        frobNorm (dlmBFlow H κ h (fun k ↦ U k 0) n i - U i ((n : ℝ) * h)) ≤
          (K₂ / L) * (Real.exp (L * ((n : ℝ) * h)) - 1) * h := by
  obtain ⟨K₂, hK₂, hlte⟩ := frobNorm_dlmBStep_sub_continuous_le hH hU hU₀
  let L : ℝ := max (2 * |κ|) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h2κ_le : 2 * |κ| ≤ L := le_max_left _ _
  refine ⟨K₂, L, hK₂, hL_pos, fun h hh n ↦ ?_⟩
  induction n with
  | zero =>
    intro i
    simp [dlmBFlow_zero]
  | succ m ih =>
    intro i
    have hmh_nonneg : 0 ≤ (m : ℝ) * h := mul_nonneg (Nat.cast_nonneg m) hh.1
    have hUm_u : ∀ k, dlmBFlow H κ h (fun r ↦ U r 0) m k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      dlmBFlow_mem_unitaryGroup hH hU₀ m
    have hUcont_u : ∀ k, U k ((m : ℝ) * h) ∈ Matrix.unitaryGroup (Fin d) ℂ :=
      fun k ↦ hU.mem_unitaryGroup hH hU₀ k hmh_nonneg
    let δm : ℝ := (K₂ / L) * (Real.exp (L * ((m : ℝ) * h)) - 1) * h
    have hδm_nonneg : 0 ≤ δm := by
      have hexp1 : 1 ≤ Real.exp (L * ((m : ℝ) * h)) :=
        Real.one_le_exp (mul_nonneg hL_pos.le hmh_nonneg)
      dsimp only [δm]
      exact mul_nonneg (mul_nonneg (div_nonneg hK₂ hL_pos.le) (sub_nonneg.2 hexp1)) hh.1
    have hlip := dlmBStep_lipschitz_frobNorm hH hUm_u hUcont_u κ h ih i
    have hloc := hlte ((m : ℝ) * h) hmh_nonneg h hh i
    have hcast : ((m + 1 : ℕ) : ℝ) * h = (m : ℝ) * h + h := by push_cast; ring
    have htri : frobNorm (dlmBFlow H κ h (fun r ↦ U r 0) (m + 1) i -
          U i (((m + 1 : ℕ) : ℝ) * h)) ≤
        frobNorm (dlmBStep H κ h (dlmBFlow H κ h (fun r ↦ U r 0) m) i -
          dlmBStep H κ h (fun r ↦ U r ((m : ℝ) * h)) i) +
        frobNorm (dlmBStep H κ h (fun r ↦ U r ((m : ℝ) * h)) i - U i ((m : ℝ) * h + h)) := by
      rw [dlmBFlow_succ, hcast]
      exact frobNorm_sub_le _ _ _
    have hstep_fac : 1 + 2 * |κ * h| ≤ 1 + L * h := by
      rw [abs_mul, abs_of_nonneg hh.1]
      nlinarith [mul_le_mul_of_nonneg_right h2κ_le hh.1]
    have h1 : (1 + 2 * |κ * h|) * δm + K₂ * h ^ 2 ≤ (1 + L * h) * δm + K₂ * h ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_right hstep_fac hδm_nonneg) le_rfl
    have h2 : (1 + L * h) * δm + K₂ * h ^ 2 =
        (K₂ / L) * ((1 + L * h) * Real.exp (L * ((m : ℝ) * h)) - 1) * h := by
      dsimp only [δm]; field_simp [hL_pos.ne']; ring
    have hexp_add : (1 + L * h) * Real.exp (L * ((m : ℝ) * h)) ≤
        Real.exp (L * (((m + 1 : ℕ) : ℝ) * h)) := by
      rw [hcast, mul_add, Real.exp_add, mul_comm (Real.exp (L * ((m : ℝ) * h)))]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (L * h)])
        (Real.exp_pos _).le
    have h3 : (K₂ / L) * ((1 + L * h) * Real.exp (L * ((m : ℝ) * h)) - 1) * h ≤
        (K₂ / L) * (Real.exp (L * (((m + 1 : ℕ) : ℝ) * h)) - 1) * h :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_add 1) (div_nonneg hK₂ hL_pos.le)) hh.1
    exact htri.trans ((add_le_add hlip hloc).trans (h1.trans (h2.le.trans h3)))

/-- Finite-time `O(h)` relative-position distance bound between `dlmBFlow` and a continuous Lohe
matrix solution `U` with identical initial data. -/
theorem relPosDist_dlmBFlow_sub_continuous_le
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian) {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ∃ K₂ L : ℝ, 0 ≤ K₂ ∧ 0 < L ∧
      ∀ h ∈ Icc (0 : ℝ) 1, ∀ n : ℕ,
        relPosDist (dlmBFlow H κ h (fun k ↦ U k 0) n) (fun k ↦ U k ((n : ℝ) * h)) ≤
          2 * ((K₂ / L) * (Real.exp (L * ((n : ℝ) * h)) - 1) * h) := by
  obtain ⟨K₂, L, hK₂, hL, hbd⟩ := frobNorm_dlmBFlow_sub_continuous_le hH hU hU₀
  refine ⟨K₂, L, hK₂, hL, fun h hh n ↦ ?_⟩
  have hnh : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.1
  have hδ₀ : 0 ≤ (K₂ / L) * (Real.exp (L * ((n : ℝ) * h)) - 1) * h :=
    mul_nonneg (mul_nonneg (div_nonneg hK₂ hL.le)
      (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hL.le hnh)))) hh.1
  exact relPosDist_le_two_mul_of_frobNorm_le
    (dlmBFlow_mem_unitaryGroup hH hU₀ n)
    (fun k ↦ hU.mem_unitaryGroup hH hU₀ k hnh) hδ₀ (hbd h hh n)

/-- Diameter perturbation bound from entrywise Frobenius distance:
`D(X) ≤ D(Y) + 2 δ` whenever `‖X_k - Y_k‖_F ≤ δ` for all `k`. -/
theorem ensembleDiam_le_add_two_mul_of_frobNorm_le
    {X Y : Fin N → Matrix (Fin d) (Fin d) ℂ} {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ k, frobNorm (X k - Y k) ≤ δ) :
    ensembleDiam X ≤ ensembleDiam Y + 2 * δ := by
  cases N with
  | zero => simp [ensembleDiam_def, hδ₀]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    rw [ensembleDiam_le_iff]
    intro i j
    have h1 : frobNorm (X i - X j) ≤
        frobNorm (X i - Y i) + frobNorm (Y i - Y j) + frobNorm (Y j - X j) := by
      have htri1 := frobNorm_sub_le (X i) (Y i) (X j)
      have htri2 := frobNorm_sub_le (Y i) (Y j) (X j)
      linarith
    rw [frobNorm_sub_rev (Y j) (X j)] at h1
    linarith [hδ i, hδ j, frobNorm_sub_le_ensembleDiam Y i j]

end DiscreteErrorAndLipschitz

end Papers.arxiv_2110_12366
