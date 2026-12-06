module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Akansha, S. Baskar, "Adaptive
   Pad\'e-Chebyshev Type Approximation of Piecewise Smooth Functions", arXiv:2110.07173,
   https://arxiv.org/abs/2110.07173. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07173.PadeChebyshev
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevAliasing.TrefethenDecay
public import PaperLib.Analysis.Complex.BoutrouxCartan
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Boutroux–Cartan Error Estimates for Padé–Chebyshev Type Approximants

Formalization under standard Lean axioms of the error analysis in Section 3.1 of Akansha and
Baskar, *"Adaptive Padé-Chebyshev Type Approximation of Piecewise Smooth Functions"*
(`arXiv:2110.07173`, `arXiv:2110.07173v1`):

1. **Aliased quadrature tail bound**: `sum_abs_pctQuadCoeff_tail_le` combining Fox–Parker aliasing
   and Trefethen–Majidian decay across both regimes `n_p + n_q < n` and `n ≤ n_p + n_q`, plus
   automatic positivity `chebTNorm_pos_of_det_succ_ne_zero` under
   `det A_{n_p + 1}^{(n_q)} ≠ 0`.
2. **Boutroux–Cartan PCT error estimates**: fixed-`ν` and uniform-in-`ν` complex unit-disk bounds
   (`pct_error_estimate_fixed_nu` and `pct_error_estimate`), real-to-complex error reduction
   `abs_chebQuadPartialSum_sub_pctEvalR_le_norm`, and the pointwise real bound
   `abs_chebInterval_sub_pctEvalR_lt` on `[a, b]`.
3. **Large-`n_q` asymptotics**: `tendsto_pctDenRatio_rhs_atTop`,
   `tendsto_pct_error_estimate_atTop`, `tendsto_pctDeltaPow_atTop`, and
   `tendsto_pctDelta_diag_atTop_one` formalizing and sharpening the remark after `PCEstimate.thm`
   (and `Remark.OrderAccuracyHypothesis`).

## Main declarations

* `Papers.arxiv_2110_07173.sum_abs_pctQuadCoeff_tail_le`
* `Papers.arxiv_2110_07173.chebTNorm_pos_of_det_succ_ne_zero`
* `Papers.arxiv_2110_07173.pct_error_estimate_fixed_nu`
* `Papers.arxiv_2110_07173.pct_error_estimate`
* `Papers.arxiv_2110_07173.abs_chebQuadPartialSum_sub_pctEvalR_le_norm`
* `Papers.arxiv_2110_07173.abs_chebInterval_sub_pctEvalR_lt`
* `Papers.arxiv_2110_07173.tendsto_pctDenRatio_rhs_atTop`
* `Papers.arxiv_2110_07173.tendsto_pct_error_estimate_atTop`
* `Papers.arxiv_2110_07173.tendsto_pctDeltaPow_atTop`
* `Papers.arxiv_2110_07173.tendsto_pctDelta_diag_atTop_one`

## Source correspondence

`lpca_paper.tex` (`PCT.approximation.sec`):
* `CC.estimate`: `sum_abs_pctQuadCoeff_tail_le`.
* `PCEstimate.thm` (`ErrEstFinal.eq`, `PIE.def`, `Error.Estimate.V3.Simple.eq`, `Delta.exp`):
  `chebTNorm_pos_of_det_succ_ne_zero`, `pct_error_estimate_fixed_nu`, `pct_error_estimate`,
  `abs_chebQuadPartialSum_sub_pctEvalR_le_norm`, `abs_chebInterval_sub_pctEvalR_lt`.
* Remark after `PCEstimate.thm` (lines 455–457): `tendsto_pctDenRatio_rhs_atTop`,
  `tendsto_pct_error_estimate_atTop`, `tendsto_pctDeltaPow_atTop`,
  `tendsto_pctDelta_diag_atTop_one`.

## Formalization Notes

* `PCEstimate.thm` (`ErrEstFinal.eq`): the strict inequality and denominator ratio
  `q^* = |q_{n_q}|⁻¹ max_{1 ≤ i ≤ n_q} |q_i|` require Padé normality
  `det A_{n_p}^{(n_q)} ≠ 0` and `det A_{n_p+1}^{(n_q)} ≠ 0` (ensuring `q_{n_q} ≠ 0`, exact degree
  `deg Q_{n_q} = n_q`, and `0 < V_k`).
* Remark after `PCEstimate.thm` (`lpca_paper.tex:455–457`): convergence of the right-hand side of
  `ErrEstFinal.eq` (`(3.9)`) to `0` as `n_q → ∞` requires a coupled quadrature/degree schedule
  `(n n_q, n_p n_q)` satisfying the constraints of `PCEstimate.thm` together with uniform
  boundedness of `q^* = pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q _`.
  Moreover, `δ^{n_q} → 0` as `n_q → ∞` does not force `δ → 0` (nor that `Γ_δ` tends to a
  countable set): for `k = 2` and `η(n_q) = n_q`, `δ^{n_q} → 0` for `ν < 1` while `δ → 1`
  (`tendsto_pctDelta_diag_atTop_one`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Matrix Polynomial PowerSeries Real

namespace Papers.arxiv_2110_07173

private lemma ofRealHom_apply_err (r : ℝ) : Complex.ofRealHom r = (r : ℂ) := rfl

private lemma piProd_pair_le {k η : ℕ} (hk : 1 ≤ k) (hη : (k : ℝ) < (η : ℝ)) {β₁ β₂ β₃ β₄ : ℤ}
    (h1 : 0 ≤ β₁) (h2 : 0 ≤ β₂) (h3 : -1 ≤ β₃) (h4 : -1 ≤ β₄) :
    (if k % 2 = 0 then
        Polynomial.Chebyshev.piProd (k / 2) 1 β₁ (η : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 1 β₂ (η : ℝ)
      else
        Polynomial.Chebyshev.piProd (k / 2) 0 β₃ (η : ℝ) +
          Polynomial.Chebyshev.piProd (k / 2) 0 β₄ (η : ℝ)) ≤
      2 / ((η : ℝ) - (k : ℝ)) ^ k := by
  rcases Nat.even_or_odd' k with ⟨s, rfl | rfl⟩
  · rw [ite_eq_left (Nat.mul_mod_right 2 s), Nat.mul_div_right s two_pos]
    have a1 := Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inl ⟨rfl, rfl, h1⟩) hη
    have a2 := Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inl ⟨rfl, rfl, h2⟩) hη
    exact (add_le_add a1 a2).trans_eq (by ring)
  · rw [ite_eq_right (by omega : (2 * s + 1) % 2 ≠ 0), show (2 * s + 1) / 2 = s by omega]
    have a1 := Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inr ⟨rfl, rfl, h3⟩) hη
    have a2 := Polynomial.Chebyshev.piProd_le_inv_pow hk (Or.inr ⟨rfl, rfl, h4⟩) hη
    exact (add_le_add a1 a2).trans_eq (by ring)

/-- Combined Trefethen–Majidian tail bound for the PCT numerator residual sum
`∑_{i=1}^{n_q} |c_{n_p+i, n}|`. -/
theorem sum_abs_pctQuadCoeff_tail_le {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) {k n₀ n n_p n_q : ℕ}
    (hk : 1 ≤ k) (hn : n₀ ≤ n) (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q)
    (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    ∑ i ∈ Finset.Icc 1 n_q, |Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (n_p + i)| ≤
      ((b - a) / 2) ^ (k + 1) *
        (Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) / ((k : ℝ) * Real.pi)) *
        (4 / ((η : ℝ) - (k : ℝ)) ^ k) := by
  intro η
  let c := Polynomial.Chebyshev.chebyshevQuadCoeff
    (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n
  let V := Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)
  have hV : 0 ≤ V := Polynomial.Chebyshev.chebyshevTNorm_nonneg a b _
  have hba : 0 < (b - a) / 2 := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hsum_shift : ∑ i ∈ Finset.Icc 1 n_q, |c (n_p + i)| =
      ∑ j ∈ Finset.Icc (n_p + 1) (n_p + n_q), |c j| :=
    Finset.sum_nbij' (fun i ↦ n_p + i) (fun j ↦ j - n_p)
      (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_Icc] at hj ⊢; omega)
      (fun i _ ↦ by omega) (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)
      (fun _ _ ↦ rfl)
  rw [hsum_shift]
  by_cases hlt : n_p + n_q < n
  · have hη_eq : η = n_p := ite_eq_left hlt
    have hη_gt : (k : ℝ) < (η : ℝ) := by rw [hη_eq]; exact_mod_cast (by omega : k < n_p)
    have hbd := Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_piProd_lt hab hk
      (by omega : k + 1 ≤ n_p + 1) hlt hac hint
    rw [show n_p + 1 - 1 = η by omega] at hbd
    have hpi := (piProd_pair_le hk hη_gt (β₁ := 1) (β₂ := 2) (β₃ := 0) (β₄ := 1)
      (by decide) (by decide) (by decide) (by decide)).trans
      (div_le_div_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) (pow_pos (sub_pos.mpr hη_gt) k).le)
    exact hbd.trans (mul_le_mul_of_nonneg_left hpi (by positivity))
  · have hη_eq : η = min (n_p + 1) (2 * n - (n_p + n_q)) := ite_eq_right hlt
    have hn_le : n ≤ n_p + n_q := Nat.le_of_not_lt hlt
    have hk_le_n0 : k + 1 ≤ n₀ := by omega
    have h2n_ge : k + 1 ≤ 2 * n - (n_p + n_q) := by omega
    have hlt2n : n_p + n_q < 2 * n := by omega
    have hη_ge : k + 1 ≤ η := by rw [hη_eq]; exact le_min (by omega) h2n_ge
    have hη_gt : (k : ℝ) < (η : ℝ) := by exact_mod_cast (by omega : k < η)
    have hbd := Polynomial.Chebyshev.sum_abs_chebyshevQuadCoeff_le_piProd_ge hab hk
      (by rw [← hη_eq]; exact hη_ge) hlt2n hac hint
    rw [← hη_eq] at hbd
    have hpip_shift : ∀ α β γ : ℤ, γ = β - 1 →
        Polynomial.Chebyshev.piProd (k / 2) α β ((η - 1 : ℕ) : ℝ) =
          Polynomial.Chebyshev.piProd (k / 2) α γ (η : ℝ) := fun α β γ hγ ↦ by
      subst hγ
      rw [Polynomial.Chebyshev.piProd_def, Polynomial.Chebyshev.piProd_def,
        Nat.cast_sub (by omega : 1 ≤ η), Nat.cast_one]
      congr 1; exact Finset.prod_congr rfl fun i _ ↦ by push_cast; ring
    rw [hpip_shift 1 1 0 rfl, hpip_shift 1 2 1 rfl, hpip_shift 0 0 (-1) rfl,
      hpip_shift 0 1 0 rfl] at hbd
    have hpi := piProd_pair_le hk hη_gt (β₁ := 0) (β₂ := 1) (β₃ := -1) (β₄ := 0)
      (by decide) (by decide) (by decide) (by decide)
    exact hbd.trans ((mul_le_mul_of_nonneg_left hpi (by positivity)).trans_eq (by ring))

/-- Nondegeneracy `det A_{n_p + 1}^{(n_q)} ≠ 0` guarantees `0 < ‖f^{(k)}‖_T`. -/
theorem chebTNorm_pos_of_det_succ_ne_zero {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n) (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q)
    (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) :
    0 < Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) := by
  refine lt_of_le_of_ne (Polynomial.Chebyshev.chebyshevTNorm_nonneg a b _) (fun hzero ↦ ?_)
  have htail := sum_abs_pctQuadCoeff_tail_le hab hk hn hnp hnq hd hac hint
  dsimp only at htail
  rw [← hzero, zero_div, mul_zero, zero_mul] at htail
  have hc_zero : ∀ i ∈ Finset.Icc 1 n_q,
      Polynomial.Chebyshev.chebyshevQuadCoeff
        (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n (n_p + i) = 0 := fun i hi ↦
    abs_nonpos_iff.mp ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hi).trans htail)
  let r₀ : Fin n_q := ⟨n_q - 1, by omega⟩
  have hrow : ∀ s : Fin n_q, pctAMatrix a b f n (n_p + 1) n_q r₀ s = 0 := fun s ↦ by
    rw [pctAMatrix_apply]
    have hidx : ((n_p + 1 : ℕ) : ℤ) + (r₀.1 : ℤ) - (s.1 : ℤ) =
        ((n_p + (n_q - s.1) : ℕ) : ℤ) := by
      have hs : s.1 < n_q := s.isLt
      change ((n_p + 1 : ℕ) : ℤ) + ((n_q - 1 : ℕ) : ℤ) - (s.1 : ℤ) = _
      omega
    rw [hidx, PowerSeries.seqCoeff_ofNat, pctSeq_of_pos _ _ _ _ (by omega)]
    exact hc_zero (n_q - s.1) (Finset.mem_Icc.mpr ⟨by have := s.isLt; omega, by omega⟩)
  exact hA1 (Matrix.det_eq_zero_of_row_eq_zero r₀ hrow)

private lemma pct_eta_gt {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n) (hnp : k + 1 ≤ n_p)
    (hd : n_p + n_q ≤ n + n₀ - k - 1) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    (k : ℝ) < (η : ℝ) := by
  intro η
  by_cases hlt : n_p + n_q < n
  · dsimp only [η]; rw [ite_eq_left hlt]; exact_mod_cast (by omega : k < n_p)
  · dsimp only [η]; rw [ite_eq_right hlt]
    have hk_n0 : k + 1 ≤ n₀ := by omega
    exact_mod_cast (lt_min (by omega) (by omega : k < 2 * n - (n_p + n_q)))

private noncomputable def pctBoutrouxRHS (a b : ℝ) (f : ℝ → ℝ) (k n n_p n_q : ℕ)
    (hnq : 1 ≤ n_q) (ν : ℝ) : ℝ :=
  (1 / (2 * (n_q : ℝ)) ^ ν) *
    (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
      pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq / ((k : ℝ) * Real.pi)) *
    ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)

private lemma pct_boutroux_cover_of_scale {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n) (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q)
    (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) {H : ℝ} (hH : 0 < H) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    let Q_ℂ : ℂ[X] := (pctDenPoly a b f n n_p n_q).map Complex.ofRealHom
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n_q) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H) ∧
      (∀ z : ℂ, Q_ℂ.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ ν : ℝ,
        ∀ z ∈ (⋃ j, Metric.closedBall (c j) (r j))ᶜ ∩ Metric.closedBall 0 1,
          H⁻¹ ^ n_q ≤ ((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) →
          ‖Polynomial.Chebyshev.chebyshevComplexPartialSum
              (Polynomial.Chebyshev.chebyshevQuadCoeff
                (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q) z -
              pctEvalC a b f n n_p n_q z‖ <
            pctBoutrouxRHS a b f k n n_p n_q hnq ν) := by
  intro η Q_ℂ
  have hQ_deg : Q_ℂ.natDegree = n_q := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact natDegree_pctDenPoly hA hA1
  obtain ⟨z0, -, hz0_eval⟩ := Polynomial.exists_ofFn_eq_roots Q_ℂ
  let e : Fin n_q ≃ Fin Q_ℂ.natDegree := (Fin.castOrderIso hQ_deg.symm).toEquiv
  let z_roots : Fin n_q → ℂ := fun i ↦ z0 (e i)
  have hroots : ∀ w : ℂ, Q_ℂ.eval w = Q_ℂ.coeff n_q * ∏ i : Fin n_q, (w - z_roots i) := fun w ↦ by
    have hprod : ∏ i : Fin Q_ℂ.natDegree, (w - z0 i) = ∏ i : Fin n_q, (w - z_roots i) :=
      (Equiv.prod_comp e (fun i ↦ w - z0 i)).symm
    rw [hz0_eval w, Polynomial.leadingCoeff, congrArg Q_ℂ.coeff hQ_deg, hprod]
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hinv⟩ :=
    Complex.exists_closedBall_inv_prod_dist_lt hnq z_roots hH
  have hQ_coeff_ne : Q_ℂ.coeff n_q ≠ 0 := by
    rw [Polynomial.coeff_map, ofRealHom_apply_err, Complex.ofReal_ne_zero]
    exact coeff_n_q_pctDenPoly_ne_zero hA hA1
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, ?_, ?_⟩
  · intro ζ hζ
    have hev : Q_ℂ.coeff n_q * ∏ i : Fin n_q, (ζ - z_roots i) = 0 := by
      rw [← hroots ζ]; exact hζ
    rcases mul_eq_zero.mp hev with h0 | hprod0
    · exact absurd h0 hQ_coeff_ne
    · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
      rw [sub_eq_zero.mp hi]; exact hcov i
  · intro ν z ⟨hz_not, hz_ball⟩ hH_le
    dsimp only [pctBoutrouxRHS]
    have hz_not' : ∀ j, z ∉ Metric.closedBall (c j) (r j) := by
      simpa [Set.mem_compl_iff, Set.mem_iUnion] using hz_not
    have hQz : Q_ℂ.eval z ≠ 0 := fun hroot ↦ by
      rw [hroots z] at hroot
      rcases mul_eq_zero.mp hroot with h0 | hprod0
      · exact hQ_coeff_ne h0
      · obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
        obtain ⟨j, hj⟩ := hcov i
        rw [← sub_eq_zero.mp hi] at hj; exact hz_not' j hj
    have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz_ball
    let cc := Polynomial.Chebyshev.chebyshevQuadCoeff
      (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n
    let V := Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)
    let qstar := pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq
    have hV_pos : 0 < V := chebTNorm_pos_of_det_succ_ne_zero hab hk hn hnp hnq hd hac hint hA1
    have hqstar_pos : 0 < qstar := pctDenRatio_pos hnq (coeff_n_q_pctDenPoly_ne_zero hA hA1)
    have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba2_pos : 0 < (b - a) / 2 := by linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hrhs_pos : 0 < (1 / (2 * (n_q : ℝ)) ^ ν) * (4 * V * qstar / ((k : ℝ) * Real.pi)) *
        ((b - a) / 2) ^ ((k : ℝ) + 1 - ν) :=
      mul_pos (mul_pos (one_div_pos.mpr (Real.rpow_pos_of_pos (by positivity) ν))
        (div_pos (by positivity) (mul_pos hk_pos Real.pi_pos))) (Real.rpow_pos_of_pos hba2_pos _)
    have h320 := abs_chebComplexPartialSum_sub_pctEvalC_le hnq hA hA1 z_roots hroots hz1 hQz
    have h322 := sum_abs_pctQuadCoeff_tail_le hab hk hn hnp hnq hd hac hint
    change _ ≤ _ at h320; change _ ≤ _ at h322
    have hη_gt := pct_eta_gt hk hn hnp hd
    have hinv_lt : (∏ i : Fin n_q, ‖z - z_roots i‖)⁻¹ <
        ((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) :=
      (hinv z hz_not').trans_le hH_le
    have halg : (n_q : ℝ) * qstar *
          (((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν)) *
          (((b - a) / 2) ^ (k + 1) * (V / ((k : ℝ) * Real.pi)) *
            (4 / ((η : ℝ) - (k : ℝ)) ^ k)) =
        (1 / (2 * (n_q : ℝ)) ^ ν) * (4 * V * qstar / ((k : ℝ) * Real.pi)) *
          ((b - a) / 2) ^ ((k : ℝ) + 1 - ν) := by
      have hba2_nat : ((b - a) / 2) ^ (k + 1) = ((b - a) / 2) ^ ((k : ℝ) + 1) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      have hba2_split : ((b - a) / 2) ^ ((k : ℝ) + 1) =
          ((b - a) / 2) ^ ν * ((b - a) / 2) ^ ((k : ℝ) + 1 - ν) := by
        rw [← Real.rpow_add hba2_pos]; congr 1; ring
      rw [Real.rpow_add_one hnq_pos.ne' ν, Real.mul_rpow two_pos.le hnq_pos.le,
        hba2_nat, hba2_split, Real.div_rpow hba_pos.le two_pos.le ν]
      have h1 : (n_q : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hnq_pos ν).ne'
      have h2 : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos two_pos ν).ne'
      have h3 : (b - a) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hba_pos ν).ne'
      have h4 : ((η : ℝ) - (k : ℝ)) ^ k ≠ 0 := (pow_pos (sub_pos.mpr hη_gt) k).ne'
      field_simp [hnq_pos.ne', h1, h2, h3, h4, hk_pos.ne', Real.pi_ne_zero]
    by_cases hsum0 : ∑ i ∈ Finset.Icc 1 n_q, |cc (n_p + i)| = 0
    · rw [hsum0, mul_zero] at h320; exact h320.trans_lt hrhs_pos
    · have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 n_q, |cc (n_p + i)| :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hsum0)
      have hstep1 : ((n_q : ℝ) * qstar / ∏ i : Fin n_q, ‖z - z_roots i‖) *
            ∑ i ∈ Finset.Icc 1 n_q, |cc (n_p + i)| <
          (n_q : ℝ) * qstar * (((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν)) *
            ∑ i ∈ Finset.Icc 1 n_q, |cc (n_p + i)| := by
        rw [div_eq_mul_inv]
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hinv_lt (mul_pos hnq_pos hqstar_pos)) hsum_pos
      have hstep2 : (n_q : ℝ) * qstar *
            (((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν)) *
            ∑ i ∈ Finset.Icc 1 n_q, |cc (n_p + i)| ≤
          (n_q : ℝ) * qstar * (((η : ℝ) - (k : ℝ)) ^ k / ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν)) *
            (((b - a) / 2) ^ (k + 1) * (V / ((k : ℝ) * Real.pi)) *
              (4 / ((η : ℝ) - (k : ℝ)) ^ k)) :=
        mul_le_mul_of_nonneg_left h322 (by positivity)
      exact (h320.trans_lt hstep1).trans_le (hstep2.trans_eq halg)

/-- Fixed-`ν` Boutroux–Cartan error estimate for the complex PCT approximant on `‖z‖ ≤ 1`. -/
theorem pct_error_estimate_fixed_nu {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n)
    (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q) (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) (ν : ℝ) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    let δ : ℝ := (((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k) ^
      (1 / (n_q : ℝ))
    let Q_ℂ : ℂ[X] := (pctDenPoly a b f n n_p n_q).map Complex.ofRealHom
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n_q) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * δ) ∧
      (∀ z : ℂ, Q_ℂ.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ z ∈ (⋃ j, Metric.closedBall (c j) (r j))ᶜ ∩ Metric.closedBall 0 1,
        ‖Polynomial.Chebyshev.chebyshevComplexPartialSum
            (Polynomial.Chebyshev.chebyshevQuadCoeff
              (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q) z -
            pctEvalC a b f n n_p n_q z‖ <
          (1 / (2 * (n_q : ℝ)) ^ ν) *
            (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
              pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq / ((k : ℝ) * Real.pi)) *
            ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)) := by
  intro η δ Q_ℂ
  have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hbase_pos : 0 < ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hnq_pos _) (Real.rpow_pos_of_pos hba_pos _))
      (pow_pos (sub_pos.mpr (pct_eta_gt hk hn hnp hd)) k)
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hbd⟩ :=
    pct_boutroux_cover_of_scale hab hk hn hnp hnq hd hac hint hA hA1
      (Real.rpow_pos_of_pos hbase_pos _)
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun z hz ↦ hbd ν z hz ?_⟩
  have hδ_pow : δ ^ n_q = ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel hnq_pos.ne', Real.rpow_one]
  rw [inv_pow, hδ_pow, inv_div]

/-- Uniform-in-`ν` Boutroux–Cartan error estimate for the complex PCT approximant on `‖z‖ ≤ 1`. -/
theorem pct_error_estimate {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n)
    (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q) (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    let H_sup : ℝ := (((n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a))) / ((η : ℝ) - (k : ℝ)) ^ k) ^
      (1 / (n_q : ℝ))
    let Q_ℂ : ℂ[X] := (pctDenPoly a b f n n_p n_q).map Complex.ofRealHom
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n_q) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H_sup) ∧
      (∀ z : ℂ, Q_ℂ.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ ν ∈ Set.Ioo (0 : ℝ) 1,
        ∀ z ∈ (⋃ j, Metric.closedBall (c j) (r j))ᶜ ∩ Metric.closedBall 0 1,
          ‖Polynomial.Chebyshev.chebyshevComplexPartialSum
              (Polynomial.Chebyshev.chebyshevQuadCoeff
                (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q) z -
              pctEvalC a b f n n_p n_q z‖ <
            (1 / (2 * (n_q : ℝ)) ^ ν) *
              (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
                pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq / ((k : ℝ) * Real.pi)) *
              ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)) := by
  intro η H_sup Q_ℂ
  have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr hnq
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hη_pow_pos : 0 < ((η : ℝ) - (k : ℝ)) ^ k :=
    pow_pos (sub_pos.mpr (pct_eta_gt hk hn hnp hd)) k
  have hbase_pos : 0 < ((n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a))) / ((η : ℝ) - (k : ℝ)) ^ k :=
    div_pos (mul_pos hnq_pos (lt_max_of_lt_left zero_lt_one)) hη_pow_pos
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hbd⟩ :=
    pct_boutroux_cover_of_scale hab hk hn hnp hnq hd hac hint hA hA1
      (Real.rpow_pos_of_pos hbase_pos _)
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun ν hν z hz ↦ hbd ν z hz ?_⟩
  have hH_pow : H_sup ^ n_q =
      ((n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a))) / ((η : ℝ) - (k : ℝ)) ^ k := by
    dsimp only [H_sup]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_pos.le,
      one_div_mul_cancel hnq_pos.ne', Real.rpow_one]
  have hx_le : ((n_q : ℝ) * (b - a)) ^ ν ≤ max 1 ((n_q : ℝ) * (b - a)) := by
    have hx_pos : 0 < (n_q : ℝ) * (b - a) := mul_pos hnq_pos hba_pos
    rcases le_or_gt ((n_q : ℝ) * (b - a)) 1 with hx1 | hx1
    · exact (Real.rpow_le_one hx_pos.le hx1 hν.1.le).trans (le_max_left _ _)
    · have h1 := Real.rpow_le_rpow_of_exponent_le hx1.le hν.2.le
      rw [Real.rpow_one] at h1; exact h1.trans (le_max_right _ _)
  have hδ_le_H : ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η : ℝ) - (k : ℝ)) ^ k ≤
      H_sup ^ n_q := by
    rw [hH_pow]
    refine div_le_div_of_nonneg_right ?_ hη_pow_pos.le
    calc (n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν
        = (n_q : ℝ) * ((n_q : ℝ) ^ ν * (b - a) ^ ν) := by
          rw [Real.rpow_add_one hnq_pos.ne' ν]; ring
      _ = (n_q : ℝ) * ((n_q : ℝ) * (b - a)) ^ ν := by
          rw [← Real.mul_rpow hnq_pos.le hba_pos.le]
      _ ≤ (n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a)) := mul_le_mul_of_nonneg_left hx_le hnq_pos.le
  rw [inv_pow]
  refine (inv_anti₀ (div_pos (mul_pos (Real.rpow_pos_of_pos hnq_pos _)
    (Real.rpow_pos_of_pos hba_pos _)) hη_pow_pos) hδ_le_H).trans_eq (inv_div _ _)

/-- Real-to-complex error reduction for the PCT approximant on `[a, b]`. -/
theorem abs_chebQuadPartialSum_sub_pctEvalR_le_norm {a b : ℝ} (hab : a < b)
    (f : ℝ → ℝ) (n n_p n_q : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    |Polynomial.Chebyshev.chebyshevQuadPartialSum
          (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) (n_p + n_q) n
          (Polynomial.Chebyshev.affineIntervalInv a b x) -
        pctEvalR a b f n n_p n_q x| ≤
      ‖Polynomial.Chebyshev.chebyshevComplexPartialSum
          (Polynomial.Chebyshev.chebyshevQuadCoeff
            (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) n) (n_p + n_q)
          (Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x))) -
          pctEvalC a b f n n_p n_q
            (Complex.exp (Complex.I *
              Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)))‖ := by
  have hy := Polynomial.Chebyshev.affineIntervalInv_mem_Icc hab hx
  rw [← Polynomial.Chebyshev.re_chebyshevComplexPartialSum_chebyshevQuadCoeff _ (n_p + n_q) n hy,
    pctEvalR_def, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

/-- Pointwise real corollary of `pct_error_estimate` on `[a, b]` outside the pullback of the
Boutroux–Cartan exceptional disks. -/
theorem abs_chebInterval_sub_pctEvalR_lt {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    {k n₀ n n_p n_q : ℕ} (hk : 1 ≤ k) (hn : n₀ ≤ n)
    (hnp : k + 1 ≤ n_p) (hnq : 1 ≤ n_q) (hd : n_p + n_q ≤ n + n₀ - k - 1)
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hA : (pctAMatrix a b f n n_p n_q).det ≠ 0)
    (hA1 : (pctAMatrix a b f n (n_p + 1) n_q).det ≠ 0) :
    let η : ℕ := if n_p + n_q < n then n_p else min (n_p + 1) (2 * n - (n_p + n_q))
    let H_sup : ℝ := (((n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a))) / ((η : ℝ) - (k : ℝ)) ^ k) ^
      (1 / (n_q : ℝ))
    let Q_ℂ : ℂ[X] := (pctDenPoly a b f n n_p n_q).map Complex.ofRealHom
    ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n_q) (c : Fin m → ℂ) (r : Fin m → ℝ),
      (∀ j, 0 < r j) ∧
      (∑ j, r j ≤ 2 * Real.exp 1 * H_sup) ∧
      (∀ z : ℂ, Q_ℂ.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
      (∀ ν ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ Set.Icc a b,
        Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)) ∉
          ⋃ j, Metric.closedBall (c j) (r j) →
        |Polynomial.Chebyshev.chebyshevQuadPartialSum
              (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) (n_p + n_q) n
              (Polynomial.Chebyshev.affineIntervalInv a b x) -
            pctEvalR a b f n n_p n_q x| <
          (1 / (2 * (n_q : ℝ)) ^ ν) *
            (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
              pctDenRatio (pctDenPoly a b f n n_p n_q) n_q hnq / ((k : ℝ) * Real.pi)) *
            ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)) := by
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hbd⟩ :=
    pct_error_estimate hab hk hn hnp hnq hd hac hint hA hA1
  refine ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun ν hν x hx hx_out ↦ ?_⟩
  let z := Complex.exp (Complex.I * Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x))
  have hz_ball : z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right,
      show z = Complex.exp (↑(Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)) *
        Complex.I) from by dsimp only [z]; rw [mul_comm], Complex.norm_exp_ofReal_mul_I]
  exact (abs_chebQuadPartialSum_sub_pctEvalR_le_norm hab f n n_p n_q hx).trans_lt
    (hbd ν hν z ⟨hx_out, hz_ball⟩)

/-- As `n_q → ∞` with `0 < ν` and eventually bounded denominator ratios
`pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq ≤ M`, the right-hand side of
the PCT error estimate `ErrEstFinal.eq` tends to `0` (Remark after `PCEstimate.thm`). -/
theorem tendsto_pctDenRatio_rhs_atTop {a b M ν : ℝ} (hab : a ≤ b) (hν : 0 < ν)
    {k : ℕ} (hk : 1 ≤ k) (n n_p : ℕ → ℕ) (f : ℝ → ℝ)
    (hq_le : ∀ᶠ n_q in atTop, ∀ (hnq : 1 ≤ n_q),
      pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq ≤ M) :
    Tendsto (fun n_q : ℕ ↦
      if hnq : 1 ≤ n_q then
        (1 / (2 * (n_q : ℝ)) ^ ν) *
          (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
            pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq /
            ((k : ℝ) * Real.pi)) *
          ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)
      else 0) atTop (𝓝 0) := by
  let V_k : ℝ := Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f)
  have hV : 0 ≤ V_k := Polynomial.Chebyshev.chebyshevTNorm_nonneg a b _
  let C : ℝ := (4 * V_k * M / ((k : ℝ) * Real.pi)) * ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)
  have hk_pos : (0 : ℝ) < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
  have hba_nonneg : 0 ≤ (b - a) / 2 := by linarith
  have hinv_zero : Tendsto (fun n_q : ℕ ↦ 1 / (2 * (n_q : ℝ)) ^ ν) atTop (𝓝 0) := by
    refine ((tendsto_rpow_neg_atTop hν).comp
      (Filter.Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n_q hnq
    have hpos : 0 < 2 * (n_q : ℝ) := by positivity
    simp only [Function.comp_apply, Real.rpow_neg hpos.le, one_div]
  have hmaj : Tendsto (fun n_q : ℕ ↦ (1 / (2 * (n_q : ℝ)) ^ ν) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hinv_zero.mul_const C
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [Filter.eventually_ge_atTop 1] with n_q hnq
    rw [dite_eq_left hnq]
    have hq0 := pctDenRatio_nonneg (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
      (div_nonneg (by positivity) hk_pos.le)) (Real.rpow_nonneg hba_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1, hq_le] with n_q hnq hqM
    rw [dite_eq_left hnq]
    dsimp only [C, V_k]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) _))
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hba_nonneg _)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hqM hnq) (by positivity)) hk_pos.le

/-- Connecting the large-`n_q` asymptotic bound directly to `pct_error_estimate` and
`abs_chebInterval_sub_pctEvalR_lt`: under coupled quadrature/degree schedules and eventually
bounded denominator ratios, the actual `pctDenRatio` RHS tends to `0`, and for every `ε > 0`,
eventually in `n_q` there exists a Boutroux–Cartan disk cover outside whose pullback the
pointwise PCT error on `[a, b]` is `< ε` (Remark after `PCEstimate.thm`). -/
theorem tendsto_pct_error_estimate_atTop {a b : ℝ} (hab : a < b) {k : ℕ} (hk : 1 ≤ k)
    {n₀ n n_p : ℕ → ℕ} {f : ℝ → ℝ}
    (hac : ∀ m ≤ k, AbsolutelyContinuousOnInterval (iteratedDeriv m f) a b)
    (hint : IntervalIntegrable (fun θ ↦ deriv (iteratedDeriv k f)
      (Polynomial.Chebyshev.affineIntervalMap a b (Real.cos θ))) volume 0 Real.pi)
    (hn : ∀ n_q, n₀ n_q ≤ n n_q) (hnp : ∀ n_q, k + 1 ≤ n_p n_q)
    (hd : ∀ n_q, n_p n_q + n_q ≤ n n_q + n₀ n_q - k - 1)
    (hA : ∀ n_q, (pctAMatrix a b f (n n_q) (n_p n_q) n_q).det ≠ 0)
    (hA1 : ∀ n_q, (pctAMatrix a b f (n n_q) (n_p n_q + 1) n_q).det ≠ 0)
    {M : ℝ} (hM : ∀ᶠ n_q in atTop, ∀ (hnq : 1 ≤ n_q),
      pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq ≤ M)
    {ν : ℝ} (hν : ν ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n_q : ℕ ↦
      if hnq : 1 ≤ n_q then
        (1 / (2 * (n_q : ℝ)) ^ ν) *
          (4 * Polynomial.Chebyshev.chebyshevTNorm a b (iteratedDeriv k f) *
            pctDenRatio (pctDenPoly a b f (n n_q) (n_p n_q) n_q) n_q hnq /
            ((k : ℝ) * Real.pi)) *
          ((b - a) / 2) ^ ((k : ℝ) + 1 - ν)
      else 0) atTop (𝓝 0) ∧
    (∀ ε > 0, ∀ᶠ n_q in atTop,
      let η : ℕ := if n_p n_q + n_q < n n_q then n_p n_q else
        min (n_p n_q + 1) (2 * n n_q - (n_p n_q + n_q))
      let H_sup : ℝ :=
        (((n_q : ℝ) * max 1 ((n_q : ℝ) * (b - a))) / ((η : ℝ) - (k : ℝ)) ^ k) ^
          (1 / (n_q : ℝ))
      let Q_ℂ : ℂ[X] := (pctDenPoly a b f (n n_q) (n_p n_q) n_q).map Complex.ofRealHom
      ∃ (m : ℕ) (_ : 1 ≤ m) (_ : m ≤ n_q) (c : Fin m → ℂ) (r : Fin m → ℝ),
        (∀ j, 0 < r j) ∧
        (∑ j, r j ≤ 2 * Real.exp 1 * H_sup) ∧
        (∀ z : ℂ, Q_ℂ.IsRoot z → ∃ j, z ∈ Metric.closedBall (c j) (r j)) ∧
        (∀ x ∈ Set.Icc a b,
          Complex.exp (Complex.I *
              Real.arccos (Polynomial.Chebyshev.affineIntervalInv a b x)) ∉
            ⋃ j, Metric.closedBall (c j) (r j) →
          |Polynomial.Chebyshev.chebyshevQuadPartialSum
                (f ∘ Polynomial.Chebyshev.affineIntervalMap a b) (n_p n_q + n_q) (n n_q)
                (Polynomial.Chebyshev.affineIntervalInv a b x) -
              pctEvalR a b f (n n_q) (n_p n_q) n_q x| < ε)) := by
  have htend := tendsto_pctDenRatio_rhs_atTop hab.le hν.1 hk n n_p f hM
  refine ⟨htend, fun ε hε ↦ ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 1, htend.eventually (gt_mem_nhds hε)] with
    n_q hnq hlt
  rw [dite_eq_left hnq] at hlt
  obtain ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, hpt⟩ :=
    abs_chebInterval_sub_pctEvalR_lt hab hk (hn n_q) (hnp n_q) hnq (hd n_q) hac hint
      (hA n_q) (hA1 n_q)
  exact ⟨m, hm1, hmn, c, r, hr_pos, hr_sum, hcov, fun x hx hx_out ↦
    (hpt ν hν x hx hx_out).trans hlt⟩

/-- When `2 ≤ k`, `ν < 1`, `a ≤ b`, and `n_q ≤ η n_q` eventually, the Boutroux–Cartan scale
power `δ^{n_q} = n_q^{ν + 1} (b - a)^ν / (η(n_q) - k)^k` (`Delta.exp`) tends to `0` as
`n_q → ∞` (Remark after `PCEstimate.thm` and `Remark.OrderAccuracyHypothesis`). -/
theorem tendsto_pctDeltaPow_atTop {a b ν : ℝ} (hab : a ≤ b) (hν1 : ν < 1)
    {k : ℕ} (hk : 2 ≤ k) {η : ℕ → ℕ} (hη : ∀ᶠ n_q in atTop, n_q ≤ η n_q) :
    Tendsto (fun n_q : ℕ ↦
      ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η n_q : ℝ) - (k : ℝ)) ^ k) atTop (𝓝 0) := by
  have hexp : 0 < (k : ℝ) - 1 - ν := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hba : 0 ≤ (b - a) ^ ν := Real.rpow_nonneg (sub_nonneg.mpr hab) ν
  let K : ℝ := (2 : ℝ) ^ k * (b - a) ^ ν
  have hdecay : Tendsto (fun n_q : ℕ ↦ K * (n_q : ℝ) ^ (-((k : ℝ) - 1 - ν))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul K
  refine squeeze_zero' ?_ ?_ hdecay
  · filter_upwards [hη, Filter.eventually_ge_atTop (2 * k)] with n_q hη_ge hnq
    have hsub : 0 < (η n_q : ℝ) - (k : ℝ) :=
      sub_pos.mpr (by exact_mod_cast (by omega : k < η n_q))
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n_q) _) hba)
      (pow_pos hsub k).le
  · filter_upwards [hη, Filter.eventually_ge_atTop (2 * k)] with n_q hη_ge hnq
    have hnq_pos : (0 : ℝ) < (n_q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hhalf_le : (n_q : ℝ) / 2 ≤ (η n_q : ℝ) - (k : ℝ) := by
      have h1 : (2 : ℝ) * (k : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast hnq
      have h2 : (n_q : ℝ) ≤ (η n_q : ℝ) := by exact_mod_cast hη_ge
      linarith
    have hpow_le : ((n_q : ℝ) / 2) ^ k ≤ ((η n_q : ℝ) - (k : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) hhalf_le k
    have hdiv_le : ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((η n_q : ℝ) - (k : ℝ)) ^ k ≤
        ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((n_q : ℝ) / 2) ^ k :=
      div_le_div_of_nonneg_left
        (mul_nonneg (Real.rpow_nonneg hnq_pos.le _) hba) (by positivity) hpow_le
    refine hdiv_le.trans_eq ?_
    rw [div_pow, ← Real.rpow_natCast (n_q : ℝ) k]
    have hcombine : (n_q : ℝ) ^ (ν + 1) / (n_q : ℝ) ^ (k : ℝ) =
        (n_q : ℝ) ^ (-((k : ℝ) - 1 - ν)) := by rw [← Real.rpow_sub hnq_pos]; congr 1; ring
    dsimp only [K]
    calc ((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((n_q : ℝ) ^ (k : ℝ) / (2 : ℝ) ^ k)
        = (2 : ℝ) ^ k * (b - a) ^ ν * ((n_q : ℝ) ^ (ν + 1) / (n_q : ℝ) ^ (k : ℝ)) := by
          field_simp [(Real.rpow_pos_of_pos hnq_pos _).ne', pow_ne_zero k two_ne_zero]
      _ = (2 : ℝ) ^ k * (b - a) ^ ν * (n_q : ℝ) ^ (-((k : ℝ) - 1 - ν)) := by rw [hcombine]

/-- Along the diagonal schedule `η n_q = n_q` with quadratic decay exponent and `a < b`,
`ν < 1`, the Boutroux–Cartan scale `δ(n_q)` converges to `1` even though `δ(n_q)^{n_q} → 0`
as `n_q → ∞` (counterexample to the Remark after `PCEstimate.thm`). -/
theorem tendsto_pctDelta_diag_atTop_one {a b ν : ℝ} (hab : a < b) (hν1 : ν < 1) :
    let δ : ℕ → ℝ := fun n_q ↦
      (((n_q : ℝ) ^ (ν + 1) * (b - a) ^ ν) / ((n_q : ℝ) - 2) ^ 2) ^ (1 / (n_q : ℝ))
    Tendsto δ atTop (𝓝 1) ∧ Tendsto (fun n_q : ℕ ↦ (δ n_q) ^ n_q) atTop (𝓝 0) := by
  intro δ
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hc_pos : 0 < (b - a) ^ ν := Real.rpow_pos_of_pos hba_pos ν
  have h1 : Tendsto (fun n_q : ℕ ↦ (n_q : ℝ) ^ ((ν + 1) / (n_q : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (tendsto_rpow_div_mul_add (ν + 1) 1 0 zero_ne_one).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 : Tendsto (fun n_q : ℕ ↦ ((b - a) ^ ν) ^ (1 / (n_q : ℝ))) atTop (𝓝 1) := by
    have hexp : Tendsto (fun n_q : ℕ ↦ (1 : ℝ) / (n_q : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (b - a) ^ ν)).rpow hexp (Or.inl hc_pos.ne')
  have h3 : Tendsto (fun n_q : ℕ ↦ ((n_q : ℝ) - 2) ^ (2 / (n_q : ℝ))) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n_q : ℕ ↦ (n_q : ℝ) - 2) atTop atTop :=
      Filter.tendsto_atTop.mpr fun B ↦
        (Filter.tendsto_atTop.mp (tendsto_natCast_atTop_atTop (R := ℝ)) (B + 2)).mono
          fun _ h ↦ by linarith
    refine ((tendsto_rpow_div_mul_add 2 1 2 zero_ne_one).comp hsub).congr' ?_
    filter_upwards with n_q
    simp only [Function.comp_apply, one_mul, sub_add_cancel]
  have hsub_pos : ∀ {n_q : ℕ}, 3 ≤ n_q → 0 < (n_q : ℝ) - 2 := fun {n_q} hnq ↦ by
    have : (3 : ℝ) ≤ (n_q : ℝ) := by exact_mod_cast hnq
    linarith
  refine ⟨?_, ?_⟩
  · refine (((h1.mul h2).div h3 one_ne_zero).congr' ?_).trans (by norm_num)
    filter_upwards [Filter.eventually_ge_atTop 3] with n_q hnq
    have hnq_pos : (0 : ℝ) < (n_q : ℝ) := by positivity
    dsimp only [δ]
    change (n_q : ℝ) ^ ((ν + 1) / (n_q : ℝ)) * ((b - a) ^ ν) ^ (1 / (n_q : ℝ)) /
        ((n_q : ℝ) - 2) ^ (2 / (n_q : ℝ)) = _
    rw [Real.div_rpow (by positivity) (pow_pos (hsub_pos hnq) 2).le,
      Real.mul_rpow (Real.rpow_nonneg hnq_pos.le _) hc_pos.le,
      ← Real.rpow_mul hnq_pos.le, ← Real.rpow_natCast ((n_q : ℝ) - 2) 2,
      ← Real.rpow_mul (hsub_pos hnq).le]
    simp only [Nat.cast_ofNat]
    rw [show (ν + 1) * (1 / (n_q : ℝ)) = (ν + 1) / (n_q : ℝ) by ring,
      show (2 : ℝ) * (1 / (n_q : ℝ)) = 2 / (n_q : ℝ) by ring]
  · refine (tendsto_pctDeltaPow_atTop hab.le hν1 (le_refl 2) (η := id)
        (Filter.Eventually.of_forall fun _ ↦ le_rfl)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n_q hnq
    dsimp only [δ]; symm
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
    simp only [id_eq, Nat.cast_ofNat]

end Papers.arxiv_2110_07173
