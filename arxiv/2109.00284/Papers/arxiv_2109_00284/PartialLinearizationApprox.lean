module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Peran, M. Resman, J.P. Rolin, T. Servi,
   "Linearization of complex hyperbolic Dulac germs", arXiv:2109.00284,
   https://arxiv.org/abs/2109.00284, DOI: https://doi.org/10.1016/j.jmaa.2021.125833. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00284.FormalHomologicalRemainder

/-!
# Partial Linearizations and Approximate Homological Equations (`Lemma 4.3`)

Formalizes **Lemma 4.3** (`lem:partial linearizations`, Section 4.2) of *Linearization of complex
hyperbolic Dulac germs* (`arXiv:2109.00284`), showing that every finite truncation $\varphi_n$ of
the formal Dulac linearization satisfies $\varphi_n(f(\zeta)) - \varphi_n(\zeta) - \beta =
o(\mathrm{e}^{-(\beta_n + \nu_n)\zeta})$ uniformly on $\mathcal{R}_C$ for some $\nu_n > 0$,
proved under standard Lean axioms.

## Source correspondence

* Section 4.2 (`main.tex`, lines 1206–1276).
-/

public section

noncomputable section

open Asymptotics Complex Filter Finset HahnSeries PowerSeries Real
open scoped Pointwise Topology

namespace Papers.arxiv_2109_00284

private lemma norm_exp_neg_real_mul (r : ℝ) (ζ : ℂ) :
    ‖Complex.exp (-(r : ℂ) * ζ)‖ = Real.exp (-r * ζ.re) := by
  rw [Complex.norm_exp]; simp [Complex.mul_re]

private lemma norm_pow_sub_pow_le (w₁ w₂ : ℂ) (d : ℕ) :
    ‖w₁ ^ d - w₂ ^ d‖ ≤ (d : ℝ) * (max ‖w₁‖ ‖w₂‖ + 1) ^ d * ‖w₁ - w₂‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    let M : ℝ := max ‖w₁‖ ‖w₂‖ + 1
    have hM1 : 1 ≤ M := by dsimp [M]; linarith [le_max_left ‖w₁‖ ‖w₂‖, norm_nonneg w₁]
    have hw1 : ‖w₁‖ ≤ M := by dsimp [M]; linarith [le_max_left ‖w₁‖ ‖w₂‖]
    have hw2 : ‖w₂‖ ≤ M := by dsimp [M]; linarith [le_max_right ‖w₁‖ ‖w₂‖]
    rw [pow_succ', pow_succ', show w₁ * w₁ ^ d - w₂ * w₂ ^ d =
      (w₁ - w₂) * w₁ ^ d + w₂ * (w₁ ^ d - w₂ ^ d) by ring]
    refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_pow]
    have h1 : ‖w₁ - w₂‖ * ‖w₁‖ ^ d ≤ M ^ (d + 1) * ‖w₁ - w₂‖ := by
      rw [mul_comm ‖w₁ - w₂‖]
      exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hw1 d).trans
        (pow_le_pow_right₀ hM1 (Nat.le_succ d))) (norm_nonneg _)
    have h2 : ‖w₂‖ * ‖w₁ ^ d - w₂ ^ d‖ ≤ (d : ℝ) * M ^ (d + 1) * ‖w₁ - w₂‖ := by
      calc ‖w₂‖ * ‖w₁ ^ d - w₂ ^ d‖ ≤ M * ((d : ℝ) * M ^ d * ‖w₁ - w₂‖) :=
            mul_le_mul hw2 ih (norm_nonneg _) (by positivity)
        _ = (d : ℝ) * M ^ (d + 1) * ‖w₁ - w₂‖ := by rw [pow_succ']; ring
    push_cast; linarith only [h1, h2]

private lemma norm_poly_eval_sub_le (Q : Polynomial ℂ) (w₁ w₂ : ℂ) :
    ‖Q.eval w₁ - Q.eval w₂‖ ≤
      (∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (d : ℝ)) *
        (max ‖w₁‖ ‖w₂‖ + 1) ^ Q.natDegree * ‖w₁ - w₂‖ := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hM1 : 1 ≤ max ‖w₁‖ ‖w₂‖ + 1 := by linarith [le_max_left ‖w₁‖ ‖w₂‖, norm_nonneg w₁]
  calc ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d * w₁ ^ d - Q.coeff d * w₂ ^ d‖
      = ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * ‖w₁ ^ d - w₂ ^ d‖ :=
        Finset.sum_congr rfl fun d _ ↦ by rw [← mul_sub, norm_mul]
    _ ≤ ∑ d ∈ Finset.range (Q.natDegree + 1), (‖Q.coeff d‖ * (d : ℝ)) *
          (max ‖w₁‖ ‖w₂‖ + 1) ^ Q.natDegree * ‖w₁ - w₂‖ := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hle := norm_pow_sub_pow_le w₁ w₂ d
        have hpow := pow_le_pow_right₀ hM1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))
        calc ‖Q.coeff d‖ * ‖w₁ ^ d - w₂ ^ d‖
            ≤ ‖Q.coeff d‖ * ((d : ℝ) * (max ‖w₁‖ ‖w₂‖ + 1) ^ d * ‖w₁ - w₂‖) :=
              mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ ≤ ‖Q.coeff d‖ * ((d : ℝ) * (max ‖w₁‖ ‖w₂‖ + 1) ^ Q.natDegree * ‖w₁ - w₂‖) := by
              gcongr
          _ = (‖Q.coeff d‖ * (d : ℝ)) * (max ‖w₁‖ ‖w₂‖ + 1) ^ Q.natDegree * ‖w₁ - w₂‖ := by ring
    _ = (∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (d : ℝ)) *
          (max ‖w₁‖ ‖w₂‖ + 1) ^ Q.natDegree * ‖w₁ - w₂‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma norm_poly_eval_le (Q : Polynomial ℂ) (w : ℂ) :
    ‖Q.eval w‖ ≤ (∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖) * (‖w‖ + 1) ^ Q.natDegree := by
  rw [Polynomial.eval_eq_sum_range]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d * w ^ d‖
      ≤ ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (‖w‖ + 1) ^ Q.natDegree := by
        refine Finset.sum_le_sum fun d hd ↦ ?_; rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (by linarith) d).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg w])
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)))) (norm_nonneg _)
    _ = (∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖) *
          (‖w‖ + 1) ^ Q.natDegree := (Finset.sum_mul ..).symm

private lemma partial_linearization_approx_fn {C : ℝ} (hC : 0 < C) {s : ComplexDulacSeries}
    (hs : s.IsHyperbolicPos) (T : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hrem : ∀ idx ∈ (compExp ((formalDulacLinearization s hs).truncSeries T).toLogTransseries
        (s.truncSeries T).toLogTransseries -
        ((formalDulacLinearization s hs).truncSeries T).toLogTransseries -
        HahnSeries.C s.constCoeff).support, T + 2 * μ < (ofLex idx).1) :
    (fun ζ ↦ (formalDulacLinearization s hs).evalTrunc T (s.evalTrunc T ζ) -
        (formalDulacLinearization s hs).evalTrunc T ζ - s.constCoeff) =o[
      domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-((T + μ : ℝ) : ℂ) * ζ) := by
  classical
  let φhat := formalDulacLinearization s hs
  let φn_ser := φhat.truncSeries T; let fn_ser := s.truncSeries T
  let φn := fun ζ ↦ φhat.evalTrunc T ζ; let fn := fun ζ ↦ s.evalTrunc T ζ
  have hs1 : s.linCoeff = 1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  rcases s.exists_finset_gens with ⟨Ss, hSs_pos, hSs_mem⟩
  let m : ℝ := gensMinPos Ss
  have hm_pos : 0 < m := gensMinPos_pos hSs_pos
  have hm_le : ∀ α ∈ AddSubsemigroup.closure (Ss : Set ℝ), m ≤ α :=
    fun _ hα ↦ gensMinPos_le hSs_pos hα
  let K : ℕ := Nat.floor ((T + 2 * μ) / (m / 2)) + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hKm2 : T + 2 * μ < (K : ℝ) * (m / 2) := (div_lt_iff₀ (half_pos hm_pos)).mp
    (by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _)
  have hKm : T + 2 * μ < (K : ℝ) * m := hKm2.trans_le (by nlinarith only [hm_pos])
  have htail_mem : expTail fn_ser.toLogTransseries ∈ finZSubalg := by
    rw [expTail_truncSeries_eq s hs1 T]
    exact Subalgebra.sum_mem _ fun _ _ ↦
      Subalgebra.mul_mem _ (zMonomial_mem_finZ _) (finZ_aeval_mem zetaMonomial_mem_finZ _)
  let tay : ℝ → LogTransseries := fun γ ↦ ∑ k ∈ Finset.range K,
    ((k.factorial : ℂ)⁻¹) • (-((γ.toNNReal : ℝ) : ℂ) • expTail fn_ser.toLogTransseries) ^ k
  have htay_mem : ∀ γ, tay γ ∈ finZSubalg := fun γ ↦ Subalgebra.sum_mem _ fun k _ ↦
    Subalgebra.smul_mem _ (Subalgebra.pow_mem _ (Subalgebra.smul_mem _ htail_mem _) k) _
  let term : ℝ → LogTransseries := fun γ ↦ Complex.exp (-(γ.toNNReal : ℂ) * s.constCoeff) •
    (zMonomial γ.toNNReal * tay γ * Polynomial.aeval fn_ser.toLogTransseries (φhat.polyCoeff γ))
  have hterm_mem : ∀ γ, term γ ∈ finZSubalg := fun γ ↦ Subalgebra.smul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.mul_mem _ (zMonomial_mem_finZ _) (htay_mem γ))
    (finZ_aeval_mem (truncSeries_mem_finZ s T) _)) _
  let U_K : LogTransseries := fn_ser.toLogTransseries + ∑ γ ∈ φhat.supportLE T, term γ
  have hU_mem : U_K ∈ finZSubalg := Subalgebra.add_mem _ (truncSeries_mem_finZ s T)
    (Subalgebra.sum_mem _ fun γ _ ↦ hterm_mem γ)
  let gn : ℂ → ℂ := fun ζ ↦ ∑ α ∈ s.supportLE T,
    (s.polyCoeff α).eval ζ * Complex.exp (-(α : ℂ) * ζ)
  have heval_tail : ∀ ζ : ℂ, evalAlgHom ζ ⟨expTail fn_ser.toLogTransseries, htail_mem⟩ = gn ζ :=
    fun ζ ↦ by
      have h1 : (⟨expTail fn_ser.toLogTransseries, htail_mem⟩ : finZSubalg) =
          ∑ α ∈ s.supportLE T, ⟨zMonomial α.toNNReal, zMonomial_mem_finZ _⟩ *
            Polynomial.aeval ⟨zetaMonomial, zetaMonomial_mem_finZ⟩ (s.polyCoeff α) := by
        apply Subtype.ext
        simp only [← Subalgebra.val_apply, map_sum, map_mul,
          ← Polynomial.aeval_algHom_apply finZSubalg.val]
        simp only [Subalgebra.val_apply]
        dsimp only [fn_ser]; exact expTail_truncSeries_eq s hs1 T
      rw [h1, map_sum]; refine Finset.sum_congr rfl fun α hα ↦ ?_
      rw [map_mul, evalAlgHom_zMonomial, ← Polynomial.aeval_algHom_apply, evalAlgHom_zetaMonomial,
        Real.coe_toNNReal α (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp
          hα).1).le]
      simp [mul_comm]
  have heval_U : ∀ ζ : ℂ, evalFinite U_K ζ = fn ζ + ∑ γ ∈ φhat.supportLE T,
      Complex.exp (-(γ : ℂ) * s.constCoeff) * Complex.exp (-(γ : ℂ) * ζ) *
        (∑ k ∈ Finset.range K, (-(γ : ℂ) * gn ζ) ^ k / (k.factorial : ℂ)) *
        (φhat.polyCoeff γ).eval (fn ζ) := fun ζ ↦ by
    rw [← evalAlgHom_apply ζ ⟨U_K, hU_mem⟩]
    have hU1 : (⟨U_K, hU_mem⟩ : finZSubalg) =
        ⟨fn_ser.toLogTransseries, truncSeries_mem_finZ s T⟩ + ∑ γ ∈ φhat.supportLE T,
          Complex.exp (-(γ.toNNReal : ℂ) * s.constCoeff) •
            (⟨zMonomial γ.toNNReal, zMonomial_mem_finZ _⟩ *
              (∑ k ∈ Finset.range K, ((k.factorial : ℂ)⁻¹) •
                (-((γ.toNNReal : ℝ) : ℂ) • ⟨expTail fn_ser.toLogTransseries, htail_mem⟩) ^ k) *
              Polynomial.aeval ⟨fn_ser.toLogTransseries, truncSeries_mem_finZ s T⟩
                (φhat.polyCoeff γ)) := by
      apply Subtype.ext; dsimp only [U_K, term, tay]
      simp only [← Subalgebra.val_apply, map_add, map_sum, map_smul, map_mul, map_pow,
        ← Polynomial.aeval_algHom_apply finZSubalg.val]
      simp only [Subalgebra.val_apply]
    rw [hU1, map_add, evalAlgHom_truncSeries s T ζ, map_sum]
    congr 1; refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    have hγ0 := (φhat.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1).le
    rw [map_smul, map_mul, map_mul, evalAlgHom_zMonomial, map_sum, ← Polynomial.aeval_algHom_apply,
      evalAlgHom_truncSeries s T ζ, Real.coe_toNNReal γ hγ0, smul_eq_mul]
    simp only [map_smul, map_pow, heval_tail ζ, smul_eq_mul, div_eq_inv_mul, Polynomial.aeval_def,
      Algebra.algebraMap_self, Polynomial.eval₂_eq_eval_map, Polynomial.map_id, ← mul_assoc]
    congr 2
  have hgn_o : gn =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((m / 2 : ℝ) : ℂ) * ζ) :=
    finset_sum_isLittleO (s.supportLE T) _ fun α hα ↦ stdQuad_poly_mul_exp_isLittleO_exp hC
      ((half_lt_self hm_pos).trans_le (hm_le α (hSs_mem α
        (ComplexDulacSeries.mem_supportLE_iff.mp hα).1))) _
  have hgn_tend :=
    hgn_o.tendsto_zero_of_tendsto (stdQuad_exp_neg_mul_tendsto_zero (half_pos hm_pos))
  have hfn_eq : ∀ ζ : ℂ, fn ζ = ζ + s.constCoeff + gn ζ := fun ζ ↦ by
    dsimp [fn, gn]; rw [ComplexDulacSeries.evalTrunc_def, hs1]; simp
  have hfn_bd : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖fn ζ‖ ≤ ‖ζ‖ + (‖s.constCoeff‖ + 1) := by
    filter_upwards [hgn_tend (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with ζ hζ
    rw [Set.mem_preimage, mem_ball_zero_iff] at hζ; rw [hfn_eq ζ]
    calc ‖ζ + s.constCoeff + gn ζ‖ ≤ ‖ζ + s.constCoeff‖ + ‖gn ζ‖ := norm_add_le _ _
      _ ≤ ‖ζ‖ + ‖s.constCoeff‖ + 1 := add_le_add (norm_add_le _ _) hζ.le
      _ = ‖ζ‖ + (‖s.constCoeff‖ + 1) := by ring
  let δ₀ : ℝ := (K * (m / 2) - (T + 2 * μ)) / 2
  have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hKm2)
  have hφn_U : (fun ζ ↦ φn (fn ζ) - evalFinite U_K ζ) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + μ : ℝ) : ℂ) * ζ) := by
    have hdiff : ∀ ζ : ℂ, φn (fn ζ) - evalFinite U_K ζ = ∑ γ ∈ φhat.supportLE T,
        Complex.exp (-(γ : ℂ) * s.constCoeff) * Complex.exp (-(γ : ℂ) * ζ) *
          (φhat.polyCoeff γ).eval (fn ζ) * (Complex.exp (-(γ : ℂ) * gn ζ) -
            ∑ k ∈ Finset.range K, (-(γ : ℂ) * gn ζ) ^ k / (k.factorial : ℂ)) := fun ζ ↦ by
      dsimp [φn]; rw [ComplexDulacSeries.evalTrunc_def, formalDulacLinearization_linCoeff,
        formalDulacLinearization_constCoeff, heval_U ζ]
      simp only [Complex.ofReal_one, one_mul, add_zero]
      rw [hfn_eq ζ, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [show -(γ : ℂ) * (ζ + s.constCoeff + gn ζ) =
        -(γ : ℂ) * s.constCoeff + -(γ : ℂ) * ζ + -(γ : ℂ) * gn ζ by ring,
        Complex.exp_add, Complex.exp_add]; ring
    simp_rw [funext hdiff]; refine finset_sum_isLittleO (φhat.supportLE T) _ fun γ hγ ↦ ?_
    have hγpos := φhat.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1
    let Q := φhat.polyCoeff γ
    let M_Q : ℝ := ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖
    let B : ℝ := ‖s.constCoeff‖ + 2
    let err : ℂ → ℂ := fun ζ ↦ Complex.exp (-(γ : ℂ) * gn ζ) -
      ∑ k ∈ Finset.range K, (-(γ : ℂ) * gn ζ) ^ k / (k.factorial : ℂ)
    have herr_o : err =o[domainFilter (stdQuadDomain C)]
        fun ζ ↦ Complex.exp (-((T + 2 * μ + δ₀ : ℝ) : ℂ) * ζ) :=
      stdQuad_isLittleO_exp_sub_sum (half_pos hm_pos) K (by dsimp [δ₀]; linarith only [hKm2])
        (hgn_o.const_mul_left (-(γ : ℂ)))
    have hpow_o := stdQuad_norm_add_const_pow_mul_isLittleO_exp hC (half_pos hδ₀)
      (T := T + 2 * μ) B Q.natDegree (herr_o.congr' EventuallyEq.rfl
        (Eventually.of_forall fun ζ ↦ by
          dsimp only; rw [show T + 2 * μ + 2 * (δ₀ / 2) = T + 2 * μ + δ₀ by ring]))
    have hre0 : ∀ᶠ ζ in domainFilter (stdQuadDomain C), 0 ≤ ζ.re :=
      eventually_domainFilter_iff.mpr ⟨0, fun _ _ h ↦ h⟩
    have hbigO : (fun ζ ↦ Complex.exp (-(γ : ℂ) * s.constCoeff) * Complex.exp (-(γ : ℂ) * ζ) *
        Q.eval (fn ζ) * err ζ) =O[domainFilter (stdQuadDomain C)]
        fun ζ ↦ (‖ζ‖ + B) ^ Q.natDegree * ‖err ζ‖ := by
      refine Asymptotics.isBigO_iff.mpr ⟨‖Complex.exp (-(γ : ℂ) * s.constCoeff)‖ * M_Q, ?_⟩
      filter_upwards [hfn_bd, hre0] with ζ hfn_b hζre
      have h1 : ‖Complex.exp (-(γ : ℂ) * ζ)‖ ≤ 1 := by
        rw [norm_exp_neg_real_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith only [hγpos, hζre])
      have h2 : ‖Q.eval (fn ζ)‖ ≤ M_Q * (‖ζ‖ + B) ^ Q.natDegree :=
        (norm_poly_eval_le Q (fn ζ)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith only [hfn_b]) _)
          (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      have h0B : 0 ≤ ‖ζ‖ + B := by dsimp [B]; positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h0B _) (norm_nonneg _)),
        norm_mul, norm_mul, norm_mul]
      calc ‖Complex.exp (-(γ : ℂ) * s.constCoeff)‖ * ‖Complex.exp (-(γ : ℂ) * ζ)‖ *
              ‖Q.eval (fn ζ)‖ * ‖err ζ‖
          ≤ ‖Complex.exp (-(γ : ℂ) * s.constCoeff)‖ * 1 *
              (M_Q * (‖ζ‖ + B) ^ Q.natDegree) * ‖err ζ‖ := by gcongr
        _ = ‖Complex.exp (-(γ : ℂ) * s.constCoeff)‖ * M_Q *
              ((‖ζ‖ + B) ^ Q.natDegree * ‖err ζ‖) := by ring
    exact (hbigO.trans_isLittleO hpow_o).trans_isBigO
      (stdQuad_exp_neg_mul_isBigO_of_le (by linarith only [hμ, hδ₀]))
  have hcomp_U_gt : HasZSupportIn {a : ℝ | T + 2 * μ < a}
      (compExp φn_ser.toLogTransseries fn_ser.toLogTransseries - U_K) := by
    have hΦn_eq : φn_ser.toLogTransseries = zetaMonomial + ∑ γ ∈ φhat.supportLE T,
        zMonomial γ.toNNReal * Polynomial.aeval zetaMonomial (φhat.polyCoeff γ) := by
      dsimp [φn_ser]; rw [toLogTransseries_truncSeries_eq, formalDulacLinearization_linCoeff,
        formalDulacLinearization_constCoeff, map_zero, add_zero, Complex.ofReal_one, one_smul]
    have hFn_pos : 0 < (expTail fn_ser.toLogTransseries).orderTop := by
      rw [expTail_def, expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
        ComplexDulacSeries.coeff_toLogTransseries]
      simpa using orderTop_toLogTransseries_sub_pos (s := fn_ser) (by simp [fn_ser, hs1])
    have hsh_Fn : expShift fn_ser.toLogTransseries = s.constCoeff := by
      rw [expShift_def, show (0 : LogExpIdx) = toLex ((0 : NNReal), (0 : ℤ)) from rfl,
        ComplexDulacSeries.coeff_toLogTransseries]; simp [fn_ser]
    rw [hΦn_eq, compExp_add, compExp_zeta hFn_pos, compExp_sum _ _ hFn_pos]
    dsimp only [U_K, term, tay]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine hasZSupportIn_sum _ _ fun γ hγ ↦ ?_
    have hγ0 := (φhat.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1).le
    rw [compExp_zMonomial_mul_aeval _ _ hFn_pos, hsh_Fn, ← smul_sub, ← sub_mul, ← mul_sub]
    refine hasZSupportIn_smul _ (hasZSupportIn_mul_of
      (A := {a : ℝ | T + 2 * μ < a}) (B := {a : ℝ | 0 ≤ a}) (C := {a : ℝ | T + 2 * μ < a})
      (fun a (ha : T + 2 * μ < a) b (hb : 0 ≤ b) ↦ by
        change T + 2 * μ < a + b; linarith only [ha, hb])
      (hasZSupportIn_mul_of
        (A := {a : ℝ | 0 ≤ a}) (B := {a : ℝ | T + 2 * μ < a}) (C := {a : ℝ | T + 2 * μ < a})
        (fun a (ha : 0 ≤ a) b (hb : T + 2 * μ < b) ↦ by
          change T + 2 * μ < a + b; linarith only [ha, hb])
        (hasZSupportIn_nonneg _) ?_)
      (hasZSupportIn_nonneg _))
    have htail_m : HasZSupportIn {a : ℝ | m ≤ a}
        (-((γ.toNNReal : ℝ) : ℂ) • expTail fn_ser.toLogTransseries) := by
      refine hasZSupportIn_smul _ ?_; rw [expTail_truncSeries_eq s hs1 T]
      refine hasZSupportIn_sum _ _ fun α hα ↦ hasZSupportIn_mul_of
        (A := {a : ℝ | m ≤ a}) (B := {a : ℝ | 0 ≤ a}) (C := {a : ℝ | m ≤ a})
        (fun a (ha : m ≤ a) b (hb : 0 ≤ b) ↦ by change m ≤ a + b; linarith only [ha, hb])
        ?_ (hasZSupportIn_nonneg _)
      refine hasZSupportIn_iff.mpr fun idx hidx ↦ ?_
      rw [zMonomial_def] at hidx; rw [HahnSeries.eq_of_mem_support_single hidx]
      have hαmem := hSs_mem α (ComplexDulacSeries.mem_supportLE_iff.mp hα).1
      change m ≤ (α.toNNReal : ℝ)
      rw [Real.coe_toNNReal α (hm_pos.trans_le (hm_le α hαmem)).le]; exact hm_le α hαmem
    exact hasZSupportIn_heval_exp_sub_range hm_pos (orderTop_smul_pos hFn_pos _) htail_m
      (hasZSupportIn_iff.mpr fun idx h ↦ by simp at h) hK1 hKm
  have hU_o : (fun ζ ↦ evalFinite U_K ζ - φn ζ - s.constCoeff) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + μ : ℝ) : ℂ) * ζ) := by
    have hC_mem : HahnSeries.C s.constCoeff ∈ finZSubalg := by
      simpa [HahnSeries.algebraMap_apply] using finZSubalg.algebraMap_mem s.constCoeff
    have hfin := Subalgebra.sub_mem _ (Subalgebra.sub_mem _ hU_mem (truncSeries_mem_finZ φhat T))
      hC_mem
    have hU_rem_gt : HasZSupportIn {a : ℝ | T + 2 * μ < a}
        (U_K - φn_ser.toLogTransseries - HahnSeries.C s.constCoeff) := by
      rw [show U_K - φn_ser.toLogTransseries - HahnSeries.C s.constCoeff =
          (compExp φn_ser.toLogTransseries fn_ser.toLogTransseries - φn_ser.toLogTransseries -
            HahnSeries.C s.constCoeff) -
          (compExp φn_ser.toLogTransseries fn_ser.toLogTransseries - U_K) by abel]
      exact hasZSupportIn_sub (hasZSupportIn_iff.mpr hrem) hcomp_U_gt
    refine (evalFinite_isLittleO_exp hC hfin fun idx hidx ↦ by
      have h1 : T + 2 * μ < ((ofLex idx).1 : ℝ) := hasZSupportIn_iff.mp hU_rem_gt idx hidx
      linarith only [hμ, h1]).congr' (Eventually.of_forall fun ζ ↦ ?_) EventuallyEq.rfl
    rw [← evalAlgHom_apply ζ ⟨U_K - φn_ser.toLogTransseries - HahnSeries.C s.constCoeff, hfin⟩]
    have hsplit : (⟨U_K - φn_ser.toLogTransseries - HahnSeries.C s.constCoeff, hfin⟩ : finZSubalg) =
        ⟨U_K, hU_mem⟩ - ⟨φn_ser.toLogTransseries, truncSeries_mem_finZ φhat T⟩ -
          algebraMap ℂ finZSubalg s.constCoeff := by
      apply Subtype.ext
      simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, HahnSeries.algebraMap_apply]; rfl
    rw [hsplit, map_sub, map_sub, evalAlgHom_truncSeries φhat T ζ, AlgHom.commutes]
    dsimp only [φn]; simp [evalAlgHom_apply]
  exact (hφn_U.add hU_o).congr' (Eventually.of_forall fun ζ ↦ by dsimp only; ring) EventuallyEq.rfl

private lemma partial_linearization_lipschitz_diff {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) (T : ℝ) (hT : 0 ≤ T) :
    ∃ δ > 0, (fun ζ ↦ (formalDulacLinearization s hs).evalTrunc T (f ζ) -
        (formalDulacLinearization s hs).evalTrunc T (s.evalTrunc T ζ)) =o[
      domainFilter (stdQuadDomain C)] fun ζ ↦ Complex.exp (-((T + δ : ℝ) : ℂ) * ζ) := by
  classical
  let φhat := formalDulacLinearization s hs
  let φn := fun ζ ↦ φhat.evalTrunc T ζ; let fn := fun ζ ↦ s.evalTrunc T ζ
  have hs1 : s.linCoeff = 1 := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).1
  have hβpos : 0 < s.constCoeff.re := (ComplexDulacSeries.isHyperbolicPos_iff.mp hs).2
  let A : Finset ℝ := (s.supportLE (T + 1)).filter (fun α ↦ T < α)
  obtain ⟨δ, hδ_pos, hsupp_eq⟩ : ∃ δ > 0, s.supportLE (T + 2 * δ) = s.supportLE T := by
    by_cases hAne : A.Nonempty
    · let α₀ := A.min' hAne; have hα₀ := Finset.mem_filter.mp (A.min'_mem hAne)
      refine ⟨(α₀ - T) / 4, by linarith only [hα₀.2], ?_⟩; ext α
      simp only [ComplexDulacSeries.mem_supportLE_iff]
      refine ⟨fun ⟨hα, hle⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hle⟩ ↦ ⟨hα, by linarith only [hle, hα₀.2]⟩⟩
      by_contra hlt; rw [not_le] at hlt
      have hα₀le := (ComplexDulacSeries.mem_supportLE_iff.mp hα₀.1).2
      linarith only [A.min'_le α (Finset.mem_filter.mpr
        ⟨ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hα, by linarith only [hle, hα₀le, hα₀.2]⟩,
          hlt⟩), hle, hα₀.2]
    · refine ⟨1 / 4, by norm_num, ?_⟩; ext α; simp only [ComplexDulacSeries.mem_supportLE_iff]
      refine ⟨fun ⟨hα, hle⟩ ↦ ⟨hα, ?_⟩, fun ⟨hα, hle⟩ ↦ ⟨hα, by linarith only [hle]⟩⟩
      by_contra hlt; rw [not_le] at hlt
      exact hAne ⟨α, Finset.mem_filter.mpr
        ⟨ComplexDulacSeries.mem_supportLE_iff.mpr ⟨hα, by linarith only [hle]⟩, hlt⟩⟩
  have hfn_eq_exp : ∀ ζ : ℂ, s.evalTrunc (T + 2 * δ) ζ = fn ζ := fun ζ ↦ by
    dsimp [fn]; rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def, hsupp_eq]
  let h : ℂ → ℂ := fun ζ ↦ f ζ - fn ζ
  have hh_o : h =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + 2 * δ : ℝ) : ℂ) * ζ) := by
    simpa [h, hfn_eq_exp] using (hasDulacExpansionOn_iff.mp hfs) (T + 2 * δ)
      (by linarith only [hT, hδ_pos])
  have hh_tend := hh_o.tendsto_zero_of_tendsto (stdQuad_exp_neg_mul_tendsto_zero
    (by linarith only [hT, hδ_pos]))
  let gn : ℂ → ℂ := fun ζ ↦ ∑ α ∈ s.supportLE T,
    (s.polyCoeff α).eval ζ * Complex.exp (-(α : ℂ) * ζ)
  have hgn_o1 : gn =o[domainFilter (stdQuadDomain C)] fun _ : ℂ ↦ (1 : ℂ) :=
    (finset_sum_isLittleO (s.supportLE T) _ fun α hα ↦ stdQuad_poly_mul_exp_isLittleO_exp hC
      (s.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hα).1) _).congr'
      EventuallyEq.rfl (Eventually.of_forall fun _ ↦ by simp)
  have hgn_tend : Tendsto gn (domainFilter (stdQuadDomain C)) (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℂ).mp hgn_o1
  have hev_re : ∀ᶠ ζ in domainFilter (stdQuadDomain C), 0 ≤ (fn ζ).re ∧ 0 ≤ (f ζ).re := by
    have hζ0 : ∀ᶠ ζ in domainFilter (stdQuadDomain C), 0 ≤ ζ.re :=
      eventually_domainFilter_iff.mpr ⟨0, fun _ _ h0 ↦ h0⟩
    filter_upwards [hζ0,
      hgn_tend (Metric.ball_mem_nhds (0 : ℂ) (by linarith only [hβpos] : 0 < s.constCoeff.re / 2)),
      hh_tend (Metric.ball_mem_nhds (0 : ℂ) (by linarith only [hβpos] : 0 < s.constCoeff.re / 2))]
      with ζ hζ0 hgn1 hh1
    rw [Set.mem_preimage, mem_ball_zero_iff] at hgn1 hh1
    have hfn_re : (fn ζ).re = ζ.re + s.constCoeff.re + (gn ζ).re := by
      dsimp [fn, gn]; rw [ComplexDulacSeries.evalTrunc_def, hs1]; simp
    have hf_re : (f ζ).re = (fn ζ).re + (h ζ).re := by dsimp [h]; simp
    have h1 : |(gn ζ).re| ≤ s.constCoeff.re / 2 := (Complex.abs_re_le_norm _).trans hgn1.le
    have h2 : |(h ζ).re| ≤ s.constCoeff.re / 2 := (Complex.abs_re_le_norm _).trans hh1.le
    exact ⟨by linarith only [hβpos, hfn_re, hζ0, (abs_le.mp h1).1],
      by linarith only [hβpos, hf_re, hfn_re, hζ0, (abs_le.mp h1).1, (abs_le.mp h2).1]⟩
  have hev_norm : ∀ᶠ ζ in domainFilter (stdQuadDomain C),
      ‖fn ζ‖ ≤ ‖ζ‖ + (‖s.constCoeff‖ + 1) ∧ ‖f ζ‖ ≤ ‖ζ‖ + (‖s.constCoeff‖ + 2) := by
    filter_upwards [hgn_tend (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one),
      hh_tend (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with ζ hgn1 hh1
    rw [Set.mem_preimage, mem_ball_zero_iff] at hgn1 hh1
    have hfn_b : ‖fn ζ‖ ≤ ‖ζ‖ + (‖s.constCoeff‖ + 1) := by
      rw [show fn ζ = ζ + s.constCoeff + gn ζ by
        dsimp [fn, gn]; rw [ComplexDulacSeries.evalTrunc_def, hs1]; simp]
      calc ‖ζ + s.constCoeff + gn ζ‖ ≤ ‖ζ + s.constCoeff‖ + ‖gn ζ‖ := norm_add_le _ _
        _ ≤ ‖ζ‖ + ‖s.constCoeff‖ + 1 := add_le_add (norm_add_le _ _) hgn1.le
        _ = ‖ζ‖ + (‖s.constCoeff‖ + 1) := by ring
    exact ⟨hfn_b, by
      rw [show f ζ = fn ζ + h ζ by dsimp [h]; ring]
      exact (norm_add_le _ _).trans (by linarith only [hfn_b, hh1.le])⟩
  refine ⟨δ, hδ_pos, ?_⟩
  have hdiff : ∀ ζ : ℂ, φn (f ζ) - φn (fn ζ) = h ζ + ∑ γ ∈ φhat.supportLE T,
      ((φhat.polyCoeff γ).eval (f ζ) * Complex.exp (-(γ : ℂ) * f ζ) -
        (φhat.polyCoeff γ).eval (fn ζ) * Complex.exp (-(γ : ℂ) * fn ζ)) := fun ζ ↦ by
    dsimp [φn, h]; rw [ComplexDulacSeries.evalTrunc_def, ComplexDulacSeries.evalTrunc_def,
      formalDulacLinearization_linCoeff, formalDulacLinearization_constCoeff]
    simp only [Complex.ofReal_one, one_mul, add_zero, add_sub_add_comm, ← Finset.sum_sub_distrib]
  change (fun ζ ↦ φn (f ζ) - φn (fn ζ)) =o[domainFilter (stdQuadDomain C)] _
  simp_rw [hdiff]
  refine (hh_o.trans_isBigO (stdQuad_exp_neg_mul_isBigO_of_le (by linarith only [hδ_pos]))).add
    (finset_sum_isLittleO (φhat.supportLE T) _ fun γ hγ ↦ ?_)
  have hγpos := φhat.pos_of_polyCoeff_ne_zero (ComplexDulacSeries.mem_supportLE_iff.mp hγ).1
  let Q := φhat.polyCoeff γ
  let C₁ : ℝ := ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖ * (d : ℝ)
  let C₂ : ℝ := ∑ d ∈ Finset.range (Q.natDegree + 1), ‖Q.coeff d‖
  let B : ℝ := ‖s.constCoeff‖ + 3
  have hh_γ : ∀ᶠ ζ in domainFilter (stdQuadDomain C), ‖-(γ : ℂ) * h ζ‖ ≤ 1 := by
    filter_upwards [hh_tend (Metric.ball_mem_nhds (0 : ℂ) (inv_pos.mpr hγpos))] with ζ hζ
    rw [Set.mem_preimage, mem_ball_zero_iff] at hζ
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hγpos.le]
    exact (mul_le_mul_of_nonneg_left hζ.le hγpos.le).trans_eq (mul_inv_cancel₀ hγpos.ne')
  refine (Asymptotics.isBigO_iff.mpr ⟨C₁ + 2 * γ * C₂, ?_⟩).trans_isLittleO
    (stdQuad_norm_add_const_pow_mul_isLittleO_exp hC hδ_pos B Q.natDegree hh_o)
  filter_upwards [hev_re, hev_norm, hh_γ] with ζ hre hnorm hγ_b
  have hexp_f : ‖Complex.exp (-(γ : ℂ) * f ζ)‖ ≤ 1 := by
    rw [norm_exp_neg_real_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith only [hγpos, hre.2])
  have hexp_fn : ‖Complex.exp (-(γ : ℂ) * fn ζ)‖ ≤ 1 := by
    rw [norm_exp_neg_real_mul]; exact Real.exp_le_one_iff.mpr (by nlinarith only [hγpos, hre.1])
  have hQ_sub : ‖Q.eval (f ζ) - Q.eval (fn ζ)‖ ≤ C₁ * (‖ζ‖ + B) ^ Q.natDegree * ‖h ζ‖ :=
    (norm_poly_eval_sub_le Q (f ζ) (fn ζ)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by
        have hmax : max ‖f ζ‖ ‖fn ζ‖ ≤ ‖ζ‖ + (‖s.constCoeff‖ + 2) :=
          max_le hnorm.2 (by linarith only [hnorm.1])
        dsimp [B]; linarith only [hmax]) _)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)) (norm_nonneg _))
  have hQ_fn : ‖Q.eval (fn ζ)‖ ≤ C₂ * (‖ζ‖ + B) ^ Q.natDegree :=
    (norm_poly_eval_le Q (fn ζ)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by dsimp [B]; linarith only [hnorm.1]) _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  have hexp_sub : ‖Complex.exp (-(γ : ℂ) * h ζ) - 1‖ ≤ 2 * γ * ‖h ζ‖ := by
    have h1 := Complex.norm_exp_sub_one_le hγ_b
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hγpos.le] at h1
    linarith only [h1]
  rw [show Q.eval (f ζ) * Complex.exp (-(γ : ℂ) * f ζ) -
        Q.eval (fn ζ) * Complex.exp (-(γ : ℂ) * fn ζ) =
      (Q.eval (f ζ) - Q.eval (fn ζ)) * Complex.exp (-(γ : ℂ) * f ζ) +
      Q.eval (fn ζ) * Complex.exp (-(γ : ℂ) * fn ζ) * (Complex.exp (-(γ : ℂ) * h ζ) - 1) by
    rw [show f ζ = fn ζ + h ζ by dsimp [h]; ring, mul_add, Complex.exp_add]; ring]
  have h0B : 0 ≤ ‖ζ‖ + B := by dsimp [B]; positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg h0B _) (norm_nonneg _))]
  refine (norm_add_le _ _).trans ?_; rw [norm_mul, norm_mul, norm_mul]
  calc ‖Q.eval (f ζ) - Q.eval (fn ζ)‖ * ‖Complex.exp (-(γ : ℂ) * f ζ)‖ +
        ‖Q.eval (fn ζ)‖ * ‖Complex.exp (-(γ : ℂ) * fn ζ)‖ * ‖Complex.exp (-(γ : ℂ) * h ζ) - 1‖
      ≤ (C₁ * (‖ζ‖ + B) ^ Q.natDegree * ‖h ζ‖) * 1 +
          (C₂ * (‖ζ‖ + B) ^ Q.natDegree) * 1 * (2 * γ * ‖h ζ‖) := by gcongr
    _ = (C₁ + 2 * γ * C₂) * ((‖ζ‖ + B) ^ Q.natDegree * ‖h ζ‖) := by ring

/-- **Lemma 4.3** (`lem:partial linearizations`, truncation form):
for any $T \ge 0$, the partial linearization $\varphi_T = \widehat{\varphi}|_{\le T}$ satisfies
$\varphi_T(f(\zeta)) - \varphi_T(\zeta) - \beta = o(\mathrm{e}^{-(T + \nu)\zeta})$ uniformly on
$\mathcal{R}_C$ for some $\nu > 0$. -/
theorem lemma_4_3_partial_linearization_trunc {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) (T : ℝ) (hT : 0 ≤ T) :
    let φn := fun ζ ↦ (formalDulacLinearization s hs).evalTrunc T ζ
    ∃ ν > 0, (fun ζ ↦ φn (f ζ) - φn ζ - s.constCoeff) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((T + ν : ℝ) : ℂ) * ζ) := by
  intro φn
  rcases compExp_truncSeries_sub_support_gt s hs T with ⟨μ, hμ, hrem⟩
  have h1 := partial_linearization_approx_fn hC hs T hμ hrem
  rcases partial_linearization_lipschitz_diff hC hs hfs T hT with ⟨δ, hδ, h2⟩
  refine ⟨min μ δ, lt_min hμ hδ, ?_⟩
  have h1' := h1.trans_isBigO (stdQuad_exp_neg_mul_isBigO_of_le (C := C)
    (ν₁ := T + min μ δ) (ν₂ := T + μ) (by linarith only [min_le_left μ δ]))
  have h2' := h2.trans_isBigO (stdQuad_exp_neg_mul_isBigO_of_le (C := C)
    (ν₁ := T + min μ δ) (ν₂ := T + δ) (by linarith only [min_le_right μ δ]))
  exact (h2'.add h1').congr' (Eventually.of_forall fun ζ ↦ by dsimp only [φn]; ring)
    EventuallyEq.rfl

/-- Along any strictly increasing sequence $\beta_0 = 0 < \beta_1 < \dots$ covering the active
exponents of $\widehat{\varphi}$, the truncation `evalTrunc (βseq n) ζ` agrees with the
partial sum $\zeta + \sum_{i=1}^n Q_{\beta_i}(\zeta)\mathrm{e}^{-\beta_i\zeta}$. -/
theorem formalDulacLinearization_evalTrunc_eq_Icc (s : ComplexDulacSeries)
    (hs : s.IsHyperbolicPos) {βseq : ℕ → ℝ} (hβ0 : βseq 0 = 0) (hβmono : StrictMono βseq)
    (hβcov : ∀ α : ℝ, (formalDulacLinearization s hs).polyCoeff α ≠ 0 → α ∈ Set.range βseq)
    (n : ℕ) (ζ : ℂ) :
    (formalDulacLinearization s hs).evalTrunc (βseq n) ζ =
      ζ + ∑ i ∈ Finset.Icc 1 n,
        ((formalDulacLinearization s hs).polyCoeff (βseq i)).eval ζ *
          Complex.exp (-(βseq i : ℂ) * ζ) := by
  classical
  let φhat := formalDulacLinearization s hs
  rw [ComplexDulacSeries.evalTrunc_def, formalDulacLinearization_linCoeff,
    formalDulacLinearization_constCoeff]
  simp only [Complex.ofReal_one, one_mul, add_zero]; congr 1
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n)
    (fun i ↦ φhat.polyCoeff (βseq i) ≠ 0)
    (fun i ↦ (φhat.polyCoeff (βseq i)).eval ζ * Complex.exp (-(βseq i : ℂ) * ζ))
  have hzero : ∑ i ∈ (Finset.Icc 1 n).filter (fun i ↦ ¬ φhat.polyCoeff (βseq i) ≠ 0),
      (φhat.polyCoeff (βseq i)).eval ζ * Complex.exp (-(βseq i : ℂ) * ζ) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [not_not.mp (Finset.mem_filter.mp hi).2]
  rw [← hsplit, hzero, add_zero]; symm
  refine Finset.sum_bij (fun i _ ↦ βseq i) (fun i hi ↦ ComplexDulacSeries.mem_supportLE_iff.mpr
      ⟨(Finset.mem_filter.mp hi).2,
        hβmono.monotone (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2⟩)
    (fun _ _ _ _ he ↦ hβmono.injective he) (fun α hα ↦ ?_) (fun _ _ ↦ rfl)
  rcases ComplexDulacSeries.mem_supportLE_iff.mp hα with ⟨hαne, hαle⟩
  rcases hβcov α hαne with ⟨i, rfl⟩
  have hi0 : 1 ≤ i := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exfalso; rw [hβ0] at hαne; exact absurd (φhat.pos_of_polyCoeff_ne_zero hαne) (lt_irrefl 0)
    · exact hpos
  have hin : i ≤ n := by
    by_contra hgt; rw [not_le] at hgt; exact (hβmono hgt).not_ge hαle
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi0, hin⟩, hαne⟩, rfl⟩

/-- **Lemma 4.3** (`lem:partial linearizations`): for every sequence $(\beta_n)_{n \ge 0}$ with
$\beta_0 = 0$ and strictly increasing, the truncation $\widehat{\varphi}|_{\le \beta_n}$
satisfies $\varphi_n(f(\zeta)) - \varphi_n(\zeta) - \beta = o(\mathrm{e}^{-(\beta_n + \nu_n)\zeta})$
uniformly on $\mathcal{R}_C$ for some $\nu_n > 0$. -/
theorem lemma_4_3_partial_linearizations {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) {βseq : ℕ → ℝ} (hβ0 : βseq 0 = 0)
    (hβmono : StrictMono βseq) (n : ℕ) :
    let φn := fun ζ ↦ (formalDulacLinearization s hs).evalTrunc (βseq n) ζ
    ∃ ν > 0, (fun ζ ↦ φn (f ζ) - φn ζ - s.constCoeff) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((βseq n + ν : ℝ) : ℂ) * ζ) :=
  lemma_4_3_partial_linearization_trunc hC hs hfs (βseq n)
    (hβ0 ▸ hβmono.monotone (Nat.zero_le n))

/-- Explicit `Finset.Icc 1 n` partial-sum form of Lemma 4.3 (`lem:partial linearizations`,
matching `eq:parsums` and `eq:coho`). -/
theorem lemma_4_3_partial_linearizations_Icc {C : ℝ} (hC : 0 < C) {f : ℂ → ℂ}
    {s : ComplexDulacSeries} (hs : s.IsHyperbolicPos)
    (hfs : HasDulacExpansionOn f s (stdQuadDomain C)) {βseq : ℕ → ℝ} (hβ0 : βseq 0 = 0)
    (hβmono : StrictMono βseq)
    (hβcov : ∀ α : ℝ, (formalDulacLinearization s hs).polyCoeff α ≠ 0 → α ∈ Set.range βseq)
    (n : ℕ) :
    let φn := fun ζ ↦ ζ + ∑ i ∈ Finset.Icc 1 n,
      ((formalDulacLinearization s hs).polyCoeff (βseq i)).eval ζ *
        Complex.exp (-(βseq i : ℂ) * ζ)
    ∃ ν > 0, (fun ζ ↦ φn (f ζ) - φn ζ - s.constCoeff) =o[domainFilter (stdQuadDomain C)]
      fun ζ ↦ Complex.exp (-((βseq n + ν : ℝ) : ℂ) * ζ) := by
  have h := lemma_4_3_partial_linearizations hC hs hfs hβ0 hβmono n
  simpa only [← formalDulacLinearization_evalTrunc_eq_Icc s hs hβ0 hβmono hβcov n] using h

end Papers.arxiv_2109_00284
