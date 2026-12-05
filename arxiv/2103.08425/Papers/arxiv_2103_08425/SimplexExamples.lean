module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel V. Khrapov, "Disorder solutions for
   the free energy of the Ising-like models", arXiv:2103.08425 (v1),
   https://arxiv.org/abs/2103.08425. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08425.SimplexModels

/-!
# Section 3.1 Numerical Example, Gauge Remark, and Wu (1985) Comparison

This module formalizes the remaining claims of Section 3.1 (`main.tex:979-1062`) of
`arXiv:2103.08425v1` under standard Lean axioms (`0` `sorry`):
1. The checkerboard-triangular numerical example (``):
   `chessExampleKFree`, `chessExampleProfile`, `chess_example_values`, and
   `chess_example_tendsto_freeEnergy`.
2. Gauge invariance remark (``): `chess_remark_gauge_invariance` (arbitrary
   $L_1, L_2 \ge 2$, $W_0, W_1, W_1' > 0$, and $K_{\mathrm{free}}$) and
   `chess_remark_W1_eq_3_values` ($W_1 = 3$).
3. Exact general comparison with Wu (1985) (``--``):
   `wuAW`, `wuCW`, `wuBW`, `wuT1W`, `wuT2W`, `wuLPrimeW`, `wuFW`, `wuSinhLW`, the general
   algebraic theorem `wu1985_general_identities`, and the numerical verification
   `wu1985_example_verification`.

## Source correspondence

In `main.tex` (`arXiv:2103.08425v1`):
- `` (`main.tex:979-995`): `chessExampleKFree`, `chessExampleProfile`,
  `chess_example_values`, `chess_example_tendsto_freeEnergy`.
- ``--`` (`main.tex:997-1054`): `wuAW`, `wuCW`, `wuBW`,
  `wuT1W`, `wuT2W`, `wuLPrimeW`, `wuFW`, `wuSinhLW`, `wu1985_general_identities`,
  `wu1985_example_verification`.
- `` (`main.tex:1055-1061`): `chess_remark_gauge_invariance`,
  `chess_remark_W1_eq_3_values`.
-/

public section

namespace Papers.arxiv_2103_08425

open Finset Filter ProbabilityTheory
open scoped Topology

/-! ### 1. Exact General Checkerboard-Triangular Formulas and Section 3.1 Example -/

section ChessExample

/-- Free interaction parameters for the Section 3.1 checkerboard-triangular numerical example
(``): $K_{\omega^2} = 1.2$, $K_{\omega^0,\omega^2} = -2.02$,
$K_{\omega^1,\omega^2} = -1.12$, and $K_{\omega^0,\omega^1,\omega^2} = 3.012$. -/
noncomputable def chessExampleKFree : Finset (Fin 2) → ℝ :=
  chessFreeCoupling (12 / 10) (-202 / 100) (-112 / 100) (3012 / 1000)

lemma chessExampleKFree_def :
    chessExampleKFree =
      chessFreeCoupling (12 / 10) (-202 / 100) (-112 / 100) (3012 / 1000) := by
  rw [chessExampleKFree]

@[simp]
lemma chessExampleKFree_apply (T : Finset (Fin 2)) :
    chessExampleKFree T =
      chessFreeCoupling (12 / 10) (-202 / 100) (-112 / 100) (3012 / 1000) T := by
  rw [chessExampleKFree_def]

/-- Eigenvector profile on `simplex2DSupport` for the Section 3.1 numerical example with $W_0 = 1$
and parameter $W_1$ (``, ``). -/
def chessExampleProfile (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (W₁ : ℝ) :
    ((simplex2DSupport L₁ L₂ hL₁ hL₂).phiSubtype → Bool) → ℝ :=
  simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) 1 W₁

lemma chessExampleProfile_def (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (W₁ : ℝ) :
    chessExampleProfile L₁ L₂ hL₁ hL₂ W₁ =
      simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) 1 W₁ := by
  rw [chessExampleProfile]

@[simp]
lemma chessExampleProfile_apply (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) (W₁ : ℝ)
    (τ : (simplex2DSupport L₁ L₂ hL₁ hL₂).phiSubtype → Bool) :
    chessExampleProfile L₁ L₂ hL₁ hL₂ W₁ τ =
      simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) 1 W₁ τ := by
  rw [chessExampleProfile_def]

lemma chessExampleProfile_pos (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) {W₁ : ℝ}
    (hW₁ : 0 < W₁) (τ : (simplex2DSupport L₁ L₂ hL₁ hL₂).phiSubtype → Bool) :
    0 < chessExampleProfile L₁ L₂ hL₁ hL₂ W₁ τ := by
  rw [chessExampleProfile_apply]
  exact simplexProfile_pos (by omega) ![L₁, L₂] _ one_pos hW₁ τ

private lemma two_mul_cosh_eq (x : ℝ) :
    Real.exp x + Real.exp (-x) = 2 * Real.cosh x := by
  rw [Real.cosh_eq]; ring

private lemma chess_couplings_exact (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    let K_free := chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂
    let K_sub := disorderDerivedCoupling ω W K_free
    let lam := disorderLambdaMax ω W K_free
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    let xpp := K₂ + K₀₂ + K₁₂ + K₀₁₂
    let xmp := K₂ - K₀₂ + K₁₂ - K₀₁₂
    let xpm := K₂ + K₀₂ - K₁₂ - K₀₁₂
    let xmm := K₂ - K₀₂ - K₁₂ + K₀₁₂
    let Lpp := Real.log (Real.exp xpp + Real.exp (-xpp))
    let Lmp := Real.log (Real.exp xmp + Real.exp (-xmp))
    let Lpm := Real.log (Real.exp xpm + Real.exp (-xpm))
    let Lmm := Real.log (Real.exp xmm + Real.exp (-xmm))
    K_sub S₀ = (Lmp - Lpm + Lmm - Lpp + 2 * Real.log W₀ - 2 * Real.log W₁) / 4 ∧
      K_sub S₁ = (-Lmp + Lpm + Lmm - Lpp - 2 * Real.log W₀ + 2 * Real.log W₁) / 4 ∧
      K_sub S₀₁ = (Lmp + Lpm - Lmm - Lpp) / 4 ∧
      Real.log lam = (Lmp + Lpm + Lmm + Lpp) / 4 ∧
      Real.exp (2 * (K_sub S₀ + K_sub S₁)) = Real.cosh xmm / Real.cosh xpp ∧
      Real.exp (4 * K_sub S₀₁) =
        (Real.cosh xmp * Real.cosh xpm) / (Real.cosh xmm * Real.cosh xpp) := by
  intro ω W K_free K_sub lam S₀ S₁ S₀₁ xpp xmp xpm xmm Lpp Lmp Lpm Lmm
  have hAmp : rhsVec ω W K_free ![false, true] = Lmp - Lpp + Real.log W₀ - Real.log W₁ := by
    rw [rhsVec_simplex2D L₁ L₂ hL₁ hL₂ hW₀ hW₁ K_free false true]
    simp only [K_free, chessFreeCoupling_empty, chessFreeCoupling_zero, chessFreeCoupling_one,
      chessFreeCoupling_univ, isingSpin_false, isingSpin_true, ↓reduceIte]
    have hx1 : K₂ + K₀₂ * -1 + K₁₂ * 1 + K₀₁₂ * -1 * 1 = xmp := by dsimp [xmp]; ring
    rw [hx1]; rfl
  have hApm : rhsVec ω W K_free ![true, false] = Lpm - Lpp + Real.log W₁ - Real.log W₀ := by
    rw [rhsVec_simplex2D L₁ L₂ hL₁ hL₂ hW₀ hW₁ K_free true false]
    simp only [K_free, chessFreeCoupling_empty, chessFreeCoupling_zero, chessFreeCoupling_one,
      chessFreeCoupling_univ, isingSpin_false, isingSpin_true, Bool.false_eq_true, ↓reduceIte]
    have hx1 : K₂ + K₀₂ * 1 + K₁₂ * -1 + K₀₁₂ * 1 * -1 = xpm := by dsimp [xpm]; ring
    rw [hx1]
  have hAmm : rhsVec ω W K_free ![false, false] = Lmm - Lpp := by
    rw [rhsVec_simplex2D L₁ L₂ hL₁ hL₂ hW₀ hW₁ K_free false false]
    simp only [K_free, chessFreeCoupling_empty, chessFreeCoupling_zero, chessFreeCoupling_one,
      chessFreeCoupling_univ, isingSpin_false, Bool.false_eq_true, ↓reduceIte]
    have hx1 : K₂ + K₀₂ * -1 + K₁₂ * -1 + K₀₁₂ * -1 * -1 = xmm := by dsimp [xmm]; ring
    rw [hx1]; dsimp [Lmm, Lpp]; ring
  have hK0 : K_sub S₀ = (Lmp - Lpm + Lmm - Lpp + 2 * Real.log W₀ - 2 * Real.log W₁) / 4 := by
    dsimp [K_sub, S₀]; rw [chess_K0_eq L₁ L₂ hL₁ hL₂ W₀ W₁ K_free, hAmp, hApm, hAmm]; ring
  have hK1 : K_sub S₁ = (-Lmp + Lpm + Lmm - Lpp - 2 * Real.log W₀ + 2 * Real.log W₁) / 4 := by
    dsimp [K_sub, S₁]; rw [chess_K1_eq L₁ L₂ hL₁ hL₂ W₀ W₁ K_free, hAmp, hApm, hAmm]; ring
  have hK01 : K_sub S₀₁ = (Lmp + Lpm - Lmm - Lpp) / 4 := by
    dsimp [K_sub, S₀₁]; rw [chess_K01_eq L₁ L₂ hL₁ hL₂ W₀ W₁ K_free, hAmp, hApm, hAmm]; ring
  have hlogLam : Real.log lam = (Lmp + Lpm + Lmm + Lpp) / 4 := by
    dsimp [lam]; rw [chess_lambdaMax_eq L₁ L₂ hL₁ hL₂ hW₀.ne' W₁ K_free]
    have hx2 : K_free ∅ + K_free {0} + K_free {1} + K_free {0, 1} = xpp := by simp [K_free, xpp]
    rw [hx2, Real.log_mul (Real.exp_ne_zero _) (by positivity), Real.log_exp]
    change K_sub S₀ + K_sub S₁ + K_sub S₀₁ + Lpp = _
    rw [hK0, hK1, hK01]; ring
  have hexp01 : Real.exp (2 * (K_sub S₀ + K_sub S₁)) = Real.cosh xmm / Real.cosh xpp := by
    have harg : 2 * (K_sub S₀ + K_sub S₁) = Lmm - Lpp := by rw [hK0, hK1]; ring
    rw [harg, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (by positivity),
      two_mul_cosh_eq, two_mul_cosh_eq]
    field_simp
  have hexp3 : Real.exp (4 * K_sub S₀₁) =
      (Real.cosh xmp * Real.cosh xpm) / (Real.cosh xmm * Real.cosh xpp) := by
    have harg : 4 * K_sub S₀₁ = (Lmp + Lpm) - (Lmm + Lpp) := by rw [hK01]; ring
    rw [harg, Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log (by positivity),
      Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_log (by positivity),
      two_mul_cosh_eq, two_mul_cosh_eq, two_mul_cosh_eq, two_mul_cosh_eq]
    field_simp
  exact ⟨hK0, hK1, hK01, hlogLam, hexp01, hexp3⟩

private def chessOkLogSum (n₁ n₂ den : ℤ) (u₁ u₂ : ℕ) (aLo aHi : ℤ) : Bool :=
  decide ((expIvlQ aLo 100000000000000).2 ≤
      u₁ * (expIvlQ n₁ den).1 + u₂ * (expIvlQ n₂ den).1) &&
  decide (u₁ * (expIvlQ n₁ den).2 + u₂ * (expIvlQ n₂ den).2 ≤
      (expIvlQ aHi 100000000000000).1)

private def chessCheckAll : Bool :=
  chessOkLogSum 1072 (-1072) 1000 1 1 118281227504608 118281227504610 &&
  chessOkLogSum (-912) 912 1000 1 1 106160804257876 106160804257878 &&
  chessOkLogSum (-2712) 2712 1000 1 1 271639978018754 271639978018756 &&
  chessOkLogSum 7352 (-7352) 1000 1 1 735200041127645 735200041127647 &&
  chessOkLogSum 0 0 1 2 0 69314718055994 69314718055996 &&
  chessOkLogSum 0 0 1 3 0 109861228866810 109861228866812 &&
  decide (21719383860263 * expScaleD ≤
    (expIvlQ 1231282050908883 400000000000000).1 * 10 ^ 12) &&
  decide ((expIvlQ 1231282050908891 400000000000000).2 * 10 ^ 12 ≤
    21719383860265 * expScaleD) &&
  decide (72573081012060 * expScaleD ≤
    (expIvlQ 856918813623035 200000000000000).1 * 10 ^ 12) &&
  decide ((expIvlQ 856918813623039 200000000000000).2 * 10 ^ 12 ≤
    72573081012064 * expScaleD) &&
  decide (137792138083 * expScaleD ≤
    (expIvlQ (-856918813623039) 200000000000000).1 * 10 ^ 13) &&
  decide ((expIvlQ (-856918813623035) 200000000000000).2 * 10 ^ 13 ≤
    137792138085 * expScaleD)

private lemma chessCheckAll_eq_true : chessCheckAll = true := by decide

private lemma chessOkLogSum_sound {n₁ n₂ den : ℤ} {u₁ u₂ : ℕ} {aLo aHi : ℤ}
    (hden : 0 < den) (hu : 0 < u₁ ∨ 0 < u₂)
    (h : chessOkLogSum n₁ n₂ den u₁ u₂ aLo aHi = true) :
    (aLo : ℝ) / 100000000000000 ≤
        Real.log ((u₁ : ℝ) * Real.exp ((n₁ : ℝ) / den) +
          (u₂ : ℝ) * Real.exp ((n₂ : ℝ) / den)) ∧
      Real.log ((u₁ : ℝ) * Real.exp ((n₁ : ℝ) / den) +
          (u₂ : ℝ) * Real.exp ((n₂ : ℝ) / den)) ≤
        (aHi : ℝ) / 100000000000000 := by
  rw [chessOkLogSum, Bool.and_eq_true] at h
  have hb := @log_two_exp_sum_mem_Icc_of_ivl n₁ n₂ den u₁ u₂ 1 aLo aHi 100000000000000
    hden (by norm_num) Nat.one_pos hu
    (by simpa [mul_one] using of_decide_eq_true h.1)
    (by simpa [mul_one] using of_decide_eq_true h.2)
  simpa using hb

private lemma exp_ge_of_ivl (x : ℝ) {q scale : ℕ} {num den : ℤ}
    (hden : 0 < den) (hs : 0 < scale) (hx : (num : ℝ) / den ≤ x)
    (hdec : q * expScaleD ≤ (expIvlQ num den).1 * scale) :
    (q : ℝ) / scale ≤ Real.exp x := by
  have hE : (0 : ℝ) < expScaleD := expScaleD_pos
  have h1 : (q : ℝ) / scale ≤ ((expIvlQ num den).1 : ℝ) / expScaleD := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hs) hE]; exact_mod_cast hdec
  exact h1.trans ((expIvlQ_sound num den hden).1.trans (Real.exp_le_exp.mpr hx))

private lemma exp_le_of_ivl (x : ℝ) {q scale : ℕ} {num den : ℤ}
    (hden : 0 < den) (hs : 0 < scale) (hx : x ≤ (num : ℝ) / den)
    (hdec : (expIvlQ num den).2 * scale ≤ q * expScaleD) :
    Real.exp x ≤ (q : ℝ) / scale := by
  have hE : (0 : ℝ) < expScaleD := expScaleD_pos
  have h1 : ((expIvlQ num den).2 : ℝ) / expScaleD ≤ (q : ℝ) / scale := by
    rw [div_le_div_iff₀ hE (Nat.cast_pos.mpr hs)]; exact_mod_cast hdec
  exact ((Real.exp_le_exp.mpr hx).trans (expIvlQ_sound num den hden).2).trans h1

private lemma chess_log_bounds :
    let D : ℝ := 100000000000000
    ((118281227504608 : ℝ) / D ≤
        Real.log (Real.exp (1072 / 1000) + Real.exp (-(1072 / 1000))) ∧
      Real.log (Real.exp (1072 / 1000) + Real.exp (-(1072 / 1000))) ≤
        (118281227504610 : ℝ) / D) ∧
    ((106160804257876 : ℝ) / D ≤
        Real.log (Real.exp (-912 / 1000) + Real.exp (-(-912 / 1000))) ∧
      Real.log (Real.exp (-912 / 1000) + Real.exp (-(-912 / 1000))) ≤
        (106160804257878 : ℝ) / D) ∧
    ((271639978018754 : ℝ) / D ≤
        Real.log (Real.exp (-2712 / 1000) + Real.exp (-(-2712 / 1000))) ∧
      Real.log (Real.exp (-2712 / 1000) + Real.exp (-(-2712 / 1000))) ≤
        (271639978018756 : ℝ) / D) ∧
    ((735200041127645 : ℝ) / D ≤
        Real.log (Real.exp (7352 / 1000) + Real.exp (-(7352 / 1000))) ∧
      Real.log (Real.exp (7352 / 1000) + Real.exp (-(7352 / 1000))) ≤
        (735200041127647 : ℝ) / D) ∧
    ((69314718055994 : ℝ) / D ≤ Real.log 2 ∧ Real.log 2 ≤ (69314718055996 : ℝ) / D) ∧
    ((109861228866810 : ℝ) / D ≤ Real.log 3 ∧ Real.log 3 ≤ (109861228866812 : ℝ) / D) := by
  have hchk := chessCheckAll_eq_true
  simp only [chessCheckAll, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  have s1 := chessOkLogSum_sound (by norm_num) (Or.inl Nat.one_pos) h1
  have s2 := chessOkLogSum_sound (by norm_num) (Or.inl Nat.one_pos) h2
  have s3 := chessOkLogSum_sound (by norm_num) (Or.inl Nat.one_pos) h3
  have s4 := chessOkLogSum_sound (by norm_num) (Or.inl Nat.one_pos) h4
  have s5 := chessOkLogSum_sound (by norm_num) (Or.inl (by norm_num)) h5
  have s6 := chessOkLogSum_sound (by norm_num) (Or.inl (by norm_num)) h6
  norm_num at s1 s2 s3 s4 s5 s6 ⊢
  exact ⟨s1, s2, s3, s4, s5, s6⟩

private lemma chess_example_exact (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₁ : ℝ} (hW₁ : 0 < W₁) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := chessExampleProfile L₁ L₂ hL₁ hL₂ W₁
    let K := disorderDerivedCoupling ω W chessExampleKFree
    let lam := disorderLambdaMax ω W chessExampleKFree
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    let Lpp := Real.log (Real.exp (1072 / 1000) + Real.exp (-(1072 / 1000)))
    let Lmp := Real.log (Real.exp (-912 / 1000) + Real.exp (-(-912 / 1000)))
    let Lpm := Real.log (Real.exp (-2712 / 1000) + Real.exp (-(-2712 / 1000)))
    let Lmm := Real.log (Real.exp (7352 / 1000) + Real.exp (-(7352 / 1000)))
    K S₀ = (Lmp - Lpm + Lmm - Lpp - 2 * Real.log W₁) / 4 ∧
      K S₁ = (-Lmp + Lpm + Lmm - Lpp + 2 * Real.log W₁) / 4 ∧
      K S₀₁ = (Lmp + Lpm - Lmm - Lpp) / 4 ∧
      Real.log lam = (Lmp + Lpm + Lmm + Lpp) / 4 := by
  intro ω W K lam S₀ S₁ S₀₁ Lpp Lmp Lpm Lmm
  have h := chess_couplings_exact L₁ L₂ hL₁ hL₂ one_pos hW₁
    (12 / 10) (-202 / 100) (-112 / 100) (3012 / 1000)
  rcases h with ⟨hK0, hK1, hK01, hlogLam, -, -⟩
  have hxpp : (12 / 10 : ℝ) + -202 / 100 + -112 / 100 + 3012 / 1000 = 1072 / 1000 := by norm_num
  have hxmp : (12 / 10 : ℝ) - -202 / 100 + -112 / 100 - 3012 / 1000 = -912 / 1000 := by norm_num
  have hxpm : (12 / 10 : ℝ) + -202 / 100 - -112 / 100 - 3012 / 1000 = -2712 / 1000 := by norm_num
  have hxmm : (12 / 10 : ℝ) - -202 / 100 - -112 / 100 + 3012 / 1000 = 7352 / 1000 := by norm_num
  dsimp only [K, lam, W]
  rw [chessExampleProfile_def, chessExampleKFree_def]
  rw [hxpp, hxmp, hxpm, hxmm] at hK0 hK1 hK01 hlogLam
  rw [Real.log_one, mul_zero] at hK0 hK1
  refine ⟨?_, ?_, hK01, hlogLam⟩
  · convert hK0 using 2; ring
  · convert hK1 using 2; ring

/-- Certified numerical verification of the Section 3.1 checkerboard-triangular example
(``) at $W_0 = 1$, $W_1 = 2$, $K_{\omega^2} = 1.2$,
$K_{\omega^0,\omega^2} = -2.02$, $K_{\omega^1,\omega^2} = -1.12$, and
$K_{\omega^0,\omega^1,\omega^2} = 3.012$. -/
theorem chess_example_values (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := chessExampleProfile L₁ L₂ hL₁ hL₂ 2
    let K := disorderDerivedCoupling ω W chessExampleKFree
    let lam := disorderLambdaMax ω W chessExampleKFree
    |K ⟨{0}, Finset.singleton_nonempty 0⟩ - 0.7820255093754221| < 1 / 10 ^ 11 ∧
      |K ⟨{1}, Finset.singleton_nonempty 1⟩ - 2.3025685587397597| < 1 / 10 ^ 11 ∧
      |K ⟨{0, 1}, ⟨0, by simp⟩⟩ - (-1.1892012158890553)| < 1 / 10 ^ 11 ∧
      |lam - 21.719383860264113| < 1 / 10 ^ 10 ∧
      |Real.log lam - 3.0782051272722186| < 1 / 10 ^ 11 := by
  intro ω W K lam
  rcases chess_example_exact L₁ L₂ hL₁ hL₂ (by norm_num : (0 : ℝ) < 2) with
    ⟨hK0, hK1, hK01, hlogLam⟩
  rcases chess_log_bounds with ⟨hSpp, hSmp, hSpm, hSmm, hlog2, -⟩
  have hlogLam_bnd :
      (1231282050908883 : ℝ) / 400000000000000 ≤ Real.log lam ∧
      Real.log lam ≤ (1231282050908891 : ℝ) / 400000000000000 := by
    rw [hlogLam]; constructor <;> linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2,
      hSpm.1, hSpm.2, hSmm.1, hSmm.2]
  have hlam_pos : 0 < lam :=
    disorderLambdaMax_pos ω (chessExampleProfile_pos L₁ L₂ hL₁ hL₂ (by norm_num)) _
  have hchk := chessCheckAll_eq_true
  simp only [chessCheckAll, Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, hlamLo_dec⟩, hlamHi_dec⟩, _⟩, _⟩, _⟩, _⟩
  have hlam_lo : (21719383860263 : ℝ) / 10 ^ 12 ≤ lam := by
    have h := exp_ge_of_ivl (Real.log lam) (num := 1231282050908883) (den := 400000000000000)
      (by norm_num) (by positivity) (by push_cast; exact hlogLam_bnd.1)
      (of_decide_eq_true hlamLo_dec)
    rw [Real.exp_log hlam_pos] at h; norm_num at h ⊢; exact h
  have hlam_hi : lam ≤ (21719383860265 : ℝ) / 10 ^ 12 := by
    have h := exp_le_of_ivl (Real.log lam) (num := 1231282050908891) (den := 400000000000000)
      (by norm_num) (by positivity) (by push_cast; exact hlogLam_bnd.2)
      (of_decide_eq_true hlamHi_dec)
    rw [Real.exp_log hlam_pos] at h; norm_num at h ⊢; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [K]; rw [hK0, abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2, hlog2.1, hlog2.2]
  · dsimp only [K]; rw [hK1, abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2, hlog2.1, hlog2.2]
  · dsimp only [K]; rw [hK01, abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2]
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith [hlogLam_bnd.1, hlogLam_bnd.2]

/-- Thermodynamic-limit free energy theorem for the Section 3.1 checkerboard-triangular numerical
example (``). -/
theorem chess_example_tendsto_freeEnergy (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := chessExampleProfile L₁ L₂ hL₁ hL₂ 2
    Tendsto (fun L_tot : ℕ ↦ (L_tot : ℝ)⁻¹ *
        Real.log (if h0 : L_tot = 0 then 1 else
          @helicalPartition L_tot ⟨h0⟩ 2 ω
            (combinedCoupling chessExampleKFree
              (disorderDerivedCoupling ω W chessExampleKFree))))
      atTop (𝓝 (Real.log (disorderLambdaMax ω W chessExampleKFree))) := by
  intro ω W
  dsimp only [W]; rw [chessExampleProfile_def]
  exact tendsto_freeEnergy_chess L₁ L₂ hL₁ hL₂ one_pos (by norm_num) chessExampleKFree

end ChessExample

/-! ### 2. Gauge-Invariance Remark (``) -/

section RemarkChess

/-- General $W_1$-gauge invariance for the 2D checkerboard-triangular model
(``): for all $L_1, L_2 \ge 2$, $W_0, W_1, W_1' > 0$, and $K_{\mathrm{free}}$,
changing $W_1 \mapsto W_1'$ preserves $K_{\omega^0} + K_{\omega^1}$, the total external field
$K_{\omega^0} + K_{\omega^1} + K_{\omega^2}$, $K_{\omega^0,\omega^1}$, and $\lambda_{\max}$. -/
theorem chess_remark_gauge_invariance (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ W₁' : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (hW₁' : 0 < W₁')
    (K_free : Finset (Fin 2) → ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    let W' := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁'
    let K := disorderDerivedCoupling ω W K_free
    let K' := disorderDerivedCoupling ω W' K_free
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    K' S₀ = K S₀ - (1 / 2 : ℝ) * Real.log (W₁' / W₁) ∧
      K' S₁ = K S₁ + (1 / 2 : ℝ) * Real.log (W₁' / W₁) ∧
      K' S₀ + K' S₁ = K S₀ + K S₁ ∧
      K' S₀ + K' S₁ + K_free ∅ = K S₀ + K S₁ + K_free ∅ ∧
      K' S₀₁ = K S₀₁ ∧
      disorderLambdaMax ω W' K_free = disorderLambdaMax ω W K_free := by
  intro ω W W' K K' S₀ S₁ S₀₁
  rcases simplex_gauge_invariance (by omega : 2 ≤ 2) ![L₁, L₂]
    (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) hW₀ hW₁ hW₁' K_free with ⟨hK0, hK1, hsum, hother, hlam⟩
  have hS01_ne0 : S₀₁ ≠ S₀ := by decide
  have hS01_ne1 : S₀₁ ≠ S₁ := by decide
  exact ⟨hK0, hK1, hsum, congrArg (· + K_free ∅) hsum, hother S₀₁ hS01_ne0 hS01_ne1, hlam⟩

/-- Certified numerical verification of Remark `` at $W_1 = 3$. -/
theorem chess_remark_W1_eq_3_values (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := chessExampleProfile L₁ L₂ hL₁ hL₂ 2
    let W' := chessExampleProfile L₁ L₂ hL₁ hL₂ 3
    let K := disorderDerivedCoupling ω W chessExampleKFree
    let K' := disorderDerivedCoupling ω W' chessExampleKFree
    let lam := disorderLambdaMax ω W chessExampleKFree
    let lam' := disorderLambdaMax ω W' chessExampleKFree
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    |K' S₀ - 0.5792929553213402| < 1 / 10 ^ 11 ∧
      |K' S₁ - 2.505301112793842| < 1 / 10 ^ 11 ∧
      K' S₀ + K' S₁ = K S₀ + K S₁ ∧
      |K' S₀ + K' S₁ - 3.084594068115182| < 1 / 10 ^ 11 ∧
      K' S₀₁ = K S₀₁ ∧
      lam' = lam := by
  intro ω W W' K K' lam lam' S₀ S₁ S₀₁
  have hg := chess_remark_gauge_invariance L₁ L₂ hL₁ hL₂ one_pos
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 3) chessExampleKFree
  rcases hg with ⟨-, -, hsum, -, hK01, hlam⟩
  rcases chess_example_exact L₁ L₂ hL₁ hL₂ (by norm_num : (0 : ℝ) < 3) with ⟨hK0', hK1', -, -⟩
  rcases chess_log_bounds with ⟨hSpp, hSmp, hSpm, hSmm, -, hlog3⟩
  have hsum' : K' S₀ + K' S₁ = K S₀ + K S₁ := by
    dsimp only [K', K, W', W]; rw [chessExampleProfile_def, chessExampleProfile_def]; exact hsum
  have hK01' : K' S₀₁ = K S₀₁ := by
    dsimp only [K', K, W', W]; rw [chessExampleProfile_def, chessExampleProfile_def]; exact hK01
  have hlam' : lam' = lam := by
    dsimp only [lam', lam, W', W]
    rw [chessExampleProfile_def, chessExampleProfile_def]; exact hlam
  refine ⟨?_, ?_, hsum', ?_, hK01', hlam'⟩
  · dsimp only [K', S₀]
    rw [hK0', abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2, hlog3.1, hlog3.2]
  · dsimp only [K', S₁]
    rw [hK1', abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2, hlog3.1, hlog3.2]
  · dsimp only [K', S₀, S₁]
    rw [hK0', hK1', abs_lt]; constructor <;>
      linarith [hSpp.1, hSpp.2, hSmp.1, hSmp.2, hSpm.1, hSpm.2, hSmm.1, hSmm.2]

end RemarkChess

/-! ### 3. Comparison with Wu (1985) (``--``) -/

section WuComparison

/-- Wu (1985) quadratic coefficient $A_W = \sinh(2(K_3^W + K^W))$ (``). -/
noncomputable def wuAW (K₃W KW : ℝ) : ℝ := Real.sinh (2 * (K₃W + KW))

lemma wuAW_def (K₃W KW : ℝ) : wuAW K₃W KW = Real.sinh (2 * (K₃W + KW)) := by rw [wuAW]

/-- Wu (1985) quadratic coefficient $C_W = \sinh(2(K_3^W - K^W))$ (``). -/
noncomputable def wuCW (K₃W KW : ℝ) : ℝ := Real.sinh (2 * (K₃W - KW))

lemma wuCW_def (K₃W KW : ℝ) : wuCW K₃W KW = Real.sinh (2 * (K₃W - KW)) := by rw [wuCW]

/-- Wu (1985) quadratic coefficient
$B_W = \exp(2 K_3^W)\cosh(2(K_1^W + K_2^W)) - \exp(-2 K_3^W)\cosh(2(K_1^W - K_2^W))$
(``). -/
noncomputable def wuBW (K₁W K₂W K₃W : ℝ) : ℝ :=
  Real.exp (2 * K₃W) * Real.cosh (2 * (K₁W + K₂W)) -
    Real.exp (-2 * K₃W) * Real.cosh (2 * (K₁W - K₂W))

lemma wuBW_def (K₁W K₂W K₃W : ℝ) :
    wuBW K₁W K₂W K₃W =
      Real.exp (2 * K₃W) * Real.cosh (2 * (K₁W + K₂W)) -
        Real.exp (-2 * K₃W) * Real.cosh (2 * (K₁W - K₂W)) := by
  rw [wuBW]

/-- Wu (1985) root $t_1^W = (-B_W + \sqrt{B_W^2 - 4 A_W C_W}) / (2 A_W)$
(``). -/
noncomputable def wuT1W (K₁W K₂W K₃W KW : ℝ) : ℝ :=
  (-wuBW K₁W K₂W K₃W +
      Real.sqrt ((wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW)) /
    (2 * wuAW K₃W KW)

lemma wuT1W_def (K₁W K₂W K₃W KW : ℝ) :
    wuT1W K₁W K₂W K₃W KW =
      (-wuBW K₁W K₂W K₃W +
          Real.sqrt ((wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW)) /
        (2 * wuAW K₃W KW) := by
  rw [wuT1W]

/-- Wu (1985) root $t_2^W = (-B_W - \sqrt{B_W^2 - 4 A_W C_W}) / (2 A_W)$
(``). -/
noncomputable def wuT2W (K₁W K₂W K₃W KW : ℝ) : ℝ :=
  (-wuBW K₁W K₂W K₃W -
      Real.sqrt ((wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW)) /
    (2 * wuAW K₃W KW)

lemma wuT2W_def (K₁W K₂W K₃W KW : ℝ) :
    wuT2W K₁W K₂W K₃W KW =
      (-wuBW K₁W K₂W K₃W -
          Real.sqrt ((wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW)) /
        (2 * wuAW K₃W KW) := by
  rw [wuT2W]

/-- Wu (1985) coupling $L'_W = \ln(t^W) / 2$ (``). -/
noncomputable def wuLPrimeW (tW : ℝ) : ℝ := Real.log tW / 2

lemma wuLPrimeW_def (tW : ℝ) : wuLPrimeW tW = Real.log tW / 2 := by rw [wuLPrimeW]

/-- Wu (1985) partition-function eigenvalue $F_W$ (``). -/
noncomputable def wuFW (K₁W K₂W K₃W KW L'W : ℝ) : ℝ :=
  Real.sqrt (-2 * (Real.sinh (2 * K₁W) * Real.sinh (2 * K₂W) +
    Real.sinh (2 * KW) * Real.sinh (2 * L'W)) / Real.sinh (2 * K₃W))

lemma wuFW_def (K₁W K₂W K₃W KW L'W : ℝ) :
    wuFW K₁W K₂W K₃W KW L'W =
      Real.sqrt (-2 * (Real.sinh (2 * K₁W) * Real.sinh (2 * K₂W) +
        Real.sinh (2 * KW) * Real.sinh (2 * L'W)) / Real.sinh (2 * K₃W)) := by
  rw [wuFW]

/-- Wu (1985) disorder-trajectory field $\sinh(L_W)$ (``). -/
noncomputable def wuSinhLW (K₁W K₂W KW L'W : ℝ) : ℝ :=
  (Real.exp (-K₁W - K₂W) * Real.sinh (2 * L'W + KW) -
      Real.exp (K₁W + K₂W) * Real.sinh KW) /
    Real.sqrt (2 * Real.cosh (2 * (K₁W + K₂W)) + 2 * Real.cosh (2 * (KW + L'W)))

lemma wuSinhLW_def (K₁W K₂W KW L'W : ℝ) :
    wuSinhLW K₁W K₂W KW L'W =
      (Real.exp (-K₁W - K₂W) * Real.sinh (2 * L'W + KW) -
          Real.exp (K₁W + K₂W) * Real.sinh KW) /
        Real.sqrt (2 * Real.cosh (2 * (K₁W + K₂W)) + 2 * Real.cosh (2 * (KW + L'W))) := by
  rw [wuSinhLW]

private lemma cosh_pp_mm_eq (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    4 * Real.cosh (K₂ + K₀₂ + K₁₂ + K₀₁₂) * Real.cosh (K₂ - K₀₂ - K₁₂ + K₀₁₂) =
      2 * Real.cosh (2 * (K₁₂ + K₀₂)) + 2 * Real.cosh (2 * (K₀₁₂ + K₂)) := by
  simp only [Real.cosh_eq, sub_eq_add_neg, mul_add, neg_add, neg_neg, two_mul,
    Real.exp_add, Real.exp_neg]
  have he : Real.exp K₂ ≠ 0 := Real.exp_ne_zero _
  have ha : Real.exp K₀₂ ≠ 0 := Real.exp_ne_zero _
  have hb : Real.exp K₁₂ ≠ 0 := Real.exp_ne_zero _
  have hc : Real.exp K₀₁₂ ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

private lemma cosh_mp_pm_eq (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    4 * Real.cosh (K₂ - K₀₂ + K₁₂ - K₀₁₂) * Real.cosh (K₂ + K₀₂ - K₁₂ - K₀₁₂) =
      2 * Real.cosh (2 * (K₁₂ - K₀₂)) + 2 * Real.cosh (2 * (K₀₁₂ - K₂)) := by
  have h := cosh_pp_mm_eq K₂ (-K₀₂) K₁₂ (-K₀₁₂)
  rw [show 2 * (-K₀₁₂ + K₂) = -(2 * (K₀₁₂ - K₂)) by ring, Real.cosh_neg] at h
  convert h using 4; ring

private lemma sinh_prod_sum_eq (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    2 * (Real.cosh (K₂ - K₀₂ + K₁₂ - K₀₁₂) * Real.cosh (K₂ + K₀₂ - K₁₂ - K₀₁₂) -
        Real.cosh (K₂ + K₀₂ + K₁₂ + K₀₁₂) * Real.cosh (K₂ - K₀₂ - K₁₂ + K₀₁₂)) =
      -2 * (Real.sinh (2 * K₁₂) * Real.sinh (2 * K₀₂) +
        Real.sinh (2 * K₀₁₂) * Real.sinh (2 * K₂)) := by
  have h1 := cosh_pp_mm_eq K₂ K₀₂ K₁₂ K₀₁₂
  have h2 := cosh_mp_pm_eq K₂ K₀₂ K₁₂ K₀₁₂
  have hid : ∀ x y : ℝ, Real.cosh (2 * (x - y)) - Real.cosh (2 * (x + y)) =
      -2 * (Real.sinh (2 * x) * Real.sinh (2 * y)) := fun x y ↦ by
    simp only [Real.cosh_eq, Real.sinh_eq, sub_eq_add_neg, neg_mul, mul_add, neg_add, neg_neg,
      two_mul, Real.exp_add, Real.exp_neg]
    have hx : Real.exp x ≠ 0 := Real.exp_ne_zero _
    have hy : Real.exp y ≠ 0 := Real.exp_ne_zero _
    field_simp
    ring
  linarith [hid K₁₂ K₀₂, hid K₀₁₂ K₂]

private lemma wuSinhLW_num_eq (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    Real.exp (-K₁₂ - K₀₂) * Real.sinh (2 * K₂ + K₀₁₂) -
        Real.exp (K₁₂ + K₀₂) * Real.sinh K₀₁₂ =
      Real.cosh (K₂ - K₀₂ - K₁₂ + K₀₁₂) * Real.exp K₂ -
        Real.cosh (K₂ + K₀₂ + K₁₂ + K₀₁₂) * Real.exp (-K₂) := by
  simp only [Real.sinh_eq, Real.cosh_eq, sub_eq_add_neg, neg_add, neg_neg,
    two_mul, Real.exp_add, Real.exp_neg]
  have he : Real.exp K₂ ≠ 0 := Real.exp_ne_zero _
  have ha : Real.exp K₀₂ ≠ 0 := Real.exp_ne_zero _
  have hb : Real.exp K₁₂ ≠ 0 := Real.exp_ne_zero _
  have hc : Real.exp K₀₁₂ ≠ 0 := Real.exp_ne_zero _
  field_simp
  ring

/-- **General exact algebraic equivalence with Wu (1985)** (``--
``): for ALL $L_1, L_2 \ge 2$, $W_0, W_1 > 0$, and $K_2, K_{02}, K_{12},
K_{012} \in \mathbb{R}$, with $K_1^W = K_{12}$, $K_2^W = K_{02}$, $K_3^W = K_{\omega^0,\omega^1}$,
and $K^W = K_{012}$:
1. $t = \exp(2 K_2)$ solves $A_W t^2 + B_W t + C_W = 0$ identically;
2. whenever $\sinh(2 K_3^W) \ne 0$, $F_W(K_1^W, K_2^W, K_3^W, K^W, K_2) = \lambda_{\max}$;
3. unconditionally,
   $\sinh(L_W)(K_1^W, K_2^W, K^W, K_2) = \sinh(K_{\omega^0} + K_{\omega^1} + K_2)$. -/
theorem wu1985_general_identities (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {W₀ W₁ : ℝ} (hW₀ : 0 < W₀) (hW₁ : 0 < W₁) (K₂ K₀₂ K₁₂ K₀₁₂ : ℝ) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := simplexProfile (by omega) ![L₁, L₂] (Fin.forall_fin_two.mpr ⟨hL₁, hL₂⟩) W₀ W₁
    let K_free := chessFreeCoupling K₂ K₀₂ K₁₂ K₀₁₂
    let K_sub := disorderDerivedCoupling ω W K_free
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    let K₁W := K₁₂
    let K₂W := K₀₂
    let K₃W := K_sub S₀₁
    let KW := K₀₁₂
    let t := Real.exp (2 * K₂)
    (wuAW K₃W KW * t ^ 2 + wuBW K₁W K₂W K₃W * t + wuCW K₃W KW = 0) ∧
      (Real.sinh (2 * K₃W) ≠ 0 →
        wuFW K₁W K₂W K₃W KW K₂ = disorderLambdaMax ω W K_free) ∧
      wuSinhLW K₁W K₂W KW K₂ = Real.sinh (K_sub S₀ + K_sub S₁ + K₂) := by
  intro ω W K_free K_sub S₀ S₁ S₀₁ K₁W K₂W K₃W KW t
  have hex := chess_couplings_exact L₁ L₂ hL₁ hL₂ hW₀ hW₁ K₂ K₀₂ K₁₂ K₀₁₂
  rcases hex with ⟨-, -, -, -, hexp01, hexp3⟩
  set xpp := K₂ + K₀₂ + K₁₂ + K₀₁₂
  set xmp := K₂ - K₀₂ + K₁₂ - K₀₁₂
  set xpm := K₂ + K₀₂ - K₁₂ - K₀₁₂
  set xmm := K₂ - K₀₂ - K₁₂ + K₀₁₂
  set cpp := Real.cosh xpp
  set cmp := Real.cosh xmp
  set cpm := Real.cosh xpm
  set cmm := Real.cosh xmm
  have hcpp_pos : 0 < cpp := Real.cosh_pos xpp
  have hcmm_pos : 0 < cmm := Real.cosh_pos xmm
  have he3_pos : Real.exp (2 * K₃W) ≠ 0 := Real.exp_ne_zero _
  have he4_eq : Real.exp (4 * K₃W) = (Real.exp (2 * K₃W)) ^ 2 := by
    rw [show (4 * K₃W : ℝ) = 2 * K₃W + 2 * K₃W by ring, Real.exp_add]; ring
  have hquad : wuAW K₃W KW * t ^ 2 + wuBW K₁W K₂W K₃W * t + wuCW K₃W KW = 0 := by
    have hmul : (2 * Real.exp (2 * K₃W)) *
        (wuAW K₃W KW * t ^ 2 + wuBW K₁W K₂W K₃W * t + wuCW K₃W KW) = 0 := by
      rw [wuAW_def, wuBW_def, wuCW_def, Real.sinh_eq, Real.sinh_eq]
      have hA1 : Real.exp (2 * (K₃W + KW)) = Real.exp (2 * K₃W) * Real.exp (2 * KW) := by
        rw [mul_add, Real.exp_add]
      have hA2 : Real.exp (-(2 * (K₃W + KW))) =
          (Real.exp (2 * K₃W))⁻¹ * (Real.exp (2 * KW))⁻¹ := by
        rw [show -(2 * (K₃W + KW)) = -(2 * K₃W) + -(2 * KW) by ring, Real.exp_add, Real.exp_neg,
          Real.exp_neg]
      have hC1 : Real.exp (2 * (K₃W - KW)) = Real.exp (2 * K₃W) * (Real.exp (2 * KW))⁻¹ := by
        rw [show 2 * (K₃W - KW) = 2 * K₃W + -(2 * KW) by ring, Real.exp_add, Real.exp_neg]
      have hC2 : Real.exp (-(2 * (K₃W - KW))) =
          (Real.exp (2 * K₃W))⁻¹ * Real.exp (2 * KW) := by
        rw [show -(2 * (K₃W - KW)) = -(2 * K₃W) + 2 * KW by ring, Real.exp_add, Real.exp_neg]
      have hBn : Real.exp (-2 * K₃W) = (Real.exp (2 * K₃W))⁻¹ := by
        rw [neg_mul]; exact Real.exp_neg _
      rw [hA1, hA2, hC1, hC2, hBn]
      have hsplit : (2 * Real.exp (2 * K₃W)) *
          ((Real.exp (2 * K₃W) * Real.exp (2 * KW) -
              (Real.exp (2 * K₃W))⁻¹ * (Real.exp (2 * KW))⁻¹) / 2 * t ^ 2 +
            (Real.exp (2 * K₃W) * Real.cosh (2 * (K₁W + K₂W)) -
              (Real.exp (2 * K₃W))⁻¹ * Real.cosh (2 * (K₁W - K₂W))) * t +
            (Real.exp (2 * K₃W) * (Real.exp (2 * KW))⁻¹ -
              (Real.exp (2 * K₃W))⁻¹ * Real.exp (2 * KW)) / 2) =
          (Real.exp (2 * K₃W)) ^ 2 * (Real.exp (2 * KW) * t ^ 2 +
              2 * Real.cosh (2 * (K₁W + K₂W)) * t + (Real.exp (2 * KW))⁻¹) -
            ((Real.exp (2 * KW))⁻¹ * t ^ 2 + 2 * Real.cosh (2 * (K₁W - K₂W)) * t +
              Real.exp (2 * KW)) := by field_simp; ring
      rw [hsplit, ← he4_eq]
      have h_ex : ∀ a b : ℝ, 2 * Real.cosh (2 * (a + b)) =
          Real.exp (2 * a) * Real.exp (2 * b) + (Real.exp (2 * a))⁻¹ * (Real.exp (2 * b))⁻¹ :=
        fun a b ↦ by
          rw [Real.cosh_eq, mul_add, Real.exp_add,
            show -(2 * a + 2 * b) = -(2 * a) + -(2 * b) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_neg]
          ring
      have ht_ne : t ≠ 0 := Real.exp_ne_zero _
      have hc1 : Real.exp (2 * KW) * t ^ 2 + 2 * Real.cosh (2 * (K₁W + K₂W)) * t +
          (Real.exp (2 * KW))⁻¹ = 4 * t * cpp * cmm := by
        have hpm_eq := cosh_pp_mm_eq K₂ K₀₂ K₁₂ K₀₁₂
        have hc_eq : 2 * Real.cosh (2 * (KW + K₂)) =
            Real.exp (2 * KW) * t + (Real.exp (2 * KW))⁻¹ * t⁻¹ := h_ex KW K₂
        dsimp only [cpp, cmm, xpp, xmm, K₁W, K₂W, KW] at hpm_eq ⊢
        calc Real.exp (2 * K₀₁₂) * t ^ 2 + 2 * Real.cosh (2 * (K₁₂ + K₀₂)) * t +
              (Real.exp (2 * K₀₁₂))⁻¹
            = t * (2 * Real.cosh (2 * (K₁₂ + K₀₂)) +
                (Real.exp (2 * K₀₁₂) * t + (Real.exp (2 * K₀₁₂))⁻¹ * t⁻¹)) := by
              field_simp; ring
          _ = t * (4 * Real.cosh xpp * Real.cosh xmm) := by rw [← hc_eq, ← hpm_eq]
          _ = 4 * t * Real.cosh xpp * Real.cosh xmm := by ring
      have hc2 : (Real.exp (2 * KW))⁻¹ * t ^ 2 + 2 * Real.cosh (2 * (K₁W - K₂W)) * t +
          Real.exp (2 * KW) = 4 * t * cmp * cpm := by
        have hmp_eq := cosh_mp_pm_eq K₂ K₀₂ K₁₂ K₀₁₂
        have hc_eq : 2 * Real.cosh (2 * (KW - K₂)) =
            Real.exp (2 * KW) * t⁻¹ + (Real.exp (2 * KW))⁻¹ * t := by
          have h := h_ex KW (-K₂)
          rw [← sub_eq_add_neg, mul_neg, Real.exp_neg, inv_inv] at h
          exact h
        dsimp only [cmp, cpm, xmp, xpm, K₁W, K₂W, KW] at hmp_eq ⊢
        calc (Real.exp (2 * K₀₁₂))⁻¹ * t ^ 2 + 2 * Real.cosh (2 * (K₁₂ - K₀₂)) * t +
              Real.exp (2 * K₀₁₂)
            = t * (2 * Real.cosh (2 * (K₁₂ - K₀₂)) +
                (Real.exp (2 * K₀₁₂) * t⁻¹ + (Real.exp (2 * K₀₁₂))⁻¹ * t)) := by
              field_simp; ring
          _ = t * (4 * Real.cosh xmp * Real.cosh xpm) := by rw [← hc_eq, ← hmp_eq]
          _ = 4 * t * Real.cosh xmp * Real.cosh xpm := by ring
      change Real.exp (4 * K₃W) * _ - _ = 0
      rw [hc1, hc2, hexp3]
      field_simp [hcmm_pos.ne', hcpp_pos.ne']; ring
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero he3_pos)
  have hFW : Real.sinh (2 * K₃W) ≠ 0 →
      wuFW K₁W K₂W K₃W KW K₂ = disorderLambdaMax ω W K_free := by
    intro hsinh
    set lam := disorderLambdaMax ω W K_free
    have hlam_pos : 0 < lam :=
      disorderLambdaMax_pos ω (simplexProfile_pos (by omega) _ _ hW₀ hW₁) K_free
    have hlam_eq : lam = Real.exp (K_sub S₀ + K_sub S₁ + K₃W) * (2 * cpp) := by
      dsimp [lam]; rw [chess_lambdaMax_eq L₁ L₂ hL₁ hL₂ hW₀.ne' W₁ K_free]
      have hx : K_free ∅ + K_free {0} + K_free {1} + K_free {0, 1} = xpp := by simp [K_free, xpp]
      rw [hx, two_mul_cosh_eq]
    have hlam_sq : lam ^ 2 = 4 * Real.exp (2 * K₃W) * cmm * cpp := by
      rw [hlam_eq]
      have he_sq : (Real.exp (K_sub S₀ + K_sub S₁ + K₃W)) ^ 2 =
          Real.exp (2 * (K_sub S₀ + K_sub S₁)) * Real.exp (2 * K₃W) := by
        rw [sq, ← Real.exp_add, show (K_sub S₀ + K_sub S₁ + K₃W) + (K_sub S₀ + K_sub S₁ + K₃W) =
          2 * (K_sub S₀ + K_sub S₁) + 2 * K₃W by ring, Real.exp_add]
      calc (Real.exp (K_sub S₀ + K_sub S₁ + K₃W) * (2 * cpp)) ^ 2
          = (Real.exp (K_sub S₀ + K_sub S₁ + K₃W)) ^ 2 * (4 * cpp ^ 2) := by ring
        _ = ((cmm / cpp) * Real.exp (2 * K₃W)) * (4 * cpp ^ 2) := by rw [he_sq, hexp01]
        _ = 4 * Real.exp (2 * K₃W) * cmm * cpp := by field_simp [hcpp_pos.ne']
    have hrad : -2 * (Real.sinh (2 * K₁W) * Real.sinh (2 * K₂W) +
        Real.sinh (2 * KW) * Real.sinh (2 * K₂)) / Real.sinh (2 * K₃W) = lam ^ 2 := by
      have hsinh_eq : Real.sinh (2 * K₃W) =
          (Real.exp (4 * K₃W) - 1) / (2 * Real.exp (2 * K₃W)) := by
        rw [Real.sinh_eq, Real.exp_neg, he4_eq]; field_simp
      rw [div_eq_iff hsinh, hlam_sq, hsinh_eq]
      have hLHS : 4 * Real.exp (2 * K₃W) * cmm * cpp *
          ((Real.exp (4 * K₃W) - 1) / (2 * Real.exp (2 * K₃W))) =
          2 * cmm * cpp * (Real.exp (4 * K₃W) - 1) := by field_simp [he3_pos]; ring
      rw [hLHS, hexp3]
      have hRHS : 2 * cmm * cpp * (cmp * cpm / (cmm * cpp) - 1) =
          2 * (cmp * cpm - cpp * cmm) := by field_simp [hcmm_pos.ne', hcpp_pos.ne']
      rw [hRHS]; exact (sinh_prod_sum_eq K₂ K₀₂ K₁₂ K₀₁₂).symm
    rw [wuFW_def, hrad, Real.sqrt_sq hlam_pos.le]
  have hSinhLW : wuSinhLW K₁W K₂W KW K₂ = Real.sinh (K_sub S₀ + K_sub S₁ + K₂) := by
    set e01 := Real.exp (K_sub S₀ + K_sub S₁)
    have he01_pos : 0 < e01 := Real.exp_pos _
    have he01_sq : e01 ^ 2 = cmm / cpp := by
      dsimp [e01]; rw [sq, ← Real.exp_add, show K_sub S₀ + K_sub S₁ + (K_sub S₀ + K_sub S₁) =
        2 * (K_sub S₀ + K_sub S₁) by ring]
      exact hexp01
    have hden_sqrt :
        Real.sqrt (2 * Real.cosh (2 * (K₁W + K₂W)) + 2 * Real.cosh (2 * (KW + K₂))) =
          2 * cpp * e01 := by
      have hden_sq : 2 * Real.cosh (2 * (K₁W + K₂W)) + 2 * Real.cosh (2 * (KW + K₂)) =
          (2 * cpp * e01) ^ 2 := by
        rw [← cosh_pp_mm_eq K₂ K₀₂ K₁₂ K₀₁₂]
        calc 4 * cpp * cmm = 4 * cpp ^ 2 * (cmm / cpp) := by field_simp [hcpp_pos.ne']
          _ = (2 * cpp * e01) ^ 2 := by rw [← he01_sq]; ring
      rw [hden_sq, Real.sqrt_sq (mul_pos (mul_pos two_pos hcpp_pos) he01_pos).le]
    rw [wuSinhLW_def, hden_sqrt, wuSinhLW_num_eq K₂ K₀₂ K₁₂ K₀₁₂]
    have hcmm_eq : Real.cosh (K₂ - K₀₂ - K₁₂ + K₀₁₂) = cpp * e01 ^ 2 := by
      change cmm = cpp * e01 ^ 2; rw [he01_sq]; field_simp [hcpp_pos.ne']
    have hcpp_eq : Real.cosh (K₂ + K₀₂ + K₁₂ + K₀₁₂) = cpp := rfl
    have hsum_exp : Real.exp (K_sub S₀ + K_sub S₁ + K₂) = e01 * Real.exp K₂ := Real.exp_add _ _
    have hneg_exp : Real.exp (-(K_sub S₀ + K_sub S₁ + K₂)) = e01⁻¹ * Real.exp (-K₂) := by
      rw [neg_add, Real.exp_add, Real.exp_neg]
    rw [hcmm_eq, hcpp_eq, Real.sinh_eq, hsum_exp, hneg_exp]
    field_simp [hcpp_pos.ne', he01_pos.ne']
  exact ⟨hquad, hFW, hSinhLW⟩

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : -x < x)]

private lemma sinh_neg_of_neg {x : ℝ} (hx : x < 0) : Real.sinh x < 0 := by
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (by linarith : x < -x)]

/-- Certified numerical Wu (1985) verification (``, ``) for
the Section 3.1 checkerboard-triangular example at $W_1 = 2$. -/
theorem wu1985_example_verification (L₁ L₂ : ℕ) (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂) :
    let ω := simplex2DSupport L₁ L₂ hL₁ hL₂
    let W := chessExampleProfile L₁ L₂ hL₁ hL₂ 2
    let K_sub := disorderDerivedCoupling ω W chessExampleKFree
    let lam := disorderLambdaMax ω W chessExampleKFree
    let S₀ : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
    let S₁ : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
    let S₀₁ : NonemptySubset 2 := ⟨{0, 1}, ⟨0, by simp⟩⟩
    let K₁W : ℝ := -112 / 100
    let K₂W : ℝ := -202 / 100
    let K₃W := K_sub S₀₁
    let KW : ℝ := 3012 / 1000
    0 < wuAW K₃W KW ∧
      wuCW K₃W KW < 0 ∧
      0 < (wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW ∧
      0 ≤ 2 * wuAW K₃W KW * Real.exp (2 * (12 / 10)) + wuBW K₁W K₂W K₃W ∧
      wuT1W K₁W K₂W K₃W KW = Real.exp (2 * (12 / 10)) ∧
      wuLPrimeW (wuT1W K₁W K₂W K₃W KW) = 12 / 10 ∧
      wuFW K₁W K₂W K₃W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) = lam ∧
      |wuFW K₁W K₂W K₃W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) - 21.719383860264113| <
        1 / 10 ^ 10 ∧
      wuSinhLW K₁W K₂W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) =
        Real.sinh (K_sub S₀ + K_sub S₁ + 12 / 10) ∧
      |wuSinhLW K₁W K₂W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) - 36.27965089912661| <
        1 / 10 ^ 10 := by
  intro ω W K_sub lam S₀ S₁ S₀₁ K₁W K₂W K₃W KW
  have hval := chess_example_values L₁ L₂ hL₁ hL₂
  rcases hval with ⟨-, -, hK01_bnd, hlam_bnd, -⟩
  have hK3_bnd : -1.19 < K₃W ∧ K₃W < -1.18 := by
    change |K₃W - (-1.1892012158890553)| < 1 / 10 ^ 11 at hK01_bnd
    have h := abs_lt.mp hK01_bnd
    constructor <;> linarith
  have hAW_pos : 0 < wuAW K₃W KW := by
    rw [wuAW_def]
    have harg : 0 < 2 * (K₃W + KW) := by dsimp [KW]; linarith [hK3_bnd.1]
    exact sinh_pos_of_pos harg
  have hCW_neg : wuCW K₃W KW < 0 := by
    rw [wuCW_def]
    have harg : 2 * (K₃W - KW) < 0 := by dsimp [KW]; linarith [hK3_bnd.2]
    exact sinh_neg_of_neg harg
  have hdisc_pos : 0 < (wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW := by
    have hprod : wuAW K₃W KW * wuCW K₃W KW < 0 := mul_neg_of_pos_of_neg hAW_pos hCW_neg
    nlinarith [sq_nonneg (wuBW K₁W K₂W K₃W)]
  have hwu := wu1985_general_identities L₁ L₂ hL₁ hL₂ one_pos (by norm_num : (0 : ℝ) < 2)
    (12 / 10) (-202 / 100) (-112 / 100) (3012 / 1000)
  dsimp only at hwu
  rw [← chessExampleProfile_def L₁ L₂ hL₁ hL₂ 2, ← chessExampleKFree_def] at hwu
  rcases hwu with ⟨hquad, hFW_gen, hSinh_gen⟩
  set t := Real.exp (2 * (12 / 10))
  change wuAW K₃W KW * t ^ 2 + wuBW K₁W K₂W K₃W * t + wuCW K₃W KW = 0 at hquad
  change Real.sinh (2 * K₃W) ≠ 0 →
    wuFW K₁W K₂W K₃W KW (12 / 10) = lam at hFW_gen
  change wuSinhLW K₁W K₂W KW (12 / 10) = Real.sinh (K_sub S₀ + K_sub S₁ + 12 / 10) at hSinh_gen
  have ht_pos : 0 < t := Real.exp_pos _
  have hlin_pos : 0 < 2 * wuAW K₃W KW * t + wuBW K₁W K₂W K₃W := by
    have hmul : (2 * wuAW K₃W KW * t + wuBW K₁W K₂W K₃W) * t =
        wuAW K₃W KW * t ^ 2 - wuCW K₃W KW := by
      linarith
    have hrhs_pos : 0 < wuAW K₃W KW * t ^ 2 - wuCW K₃W KW := by
      have ha : 0 < wuAW K₃W KW * t ^ 2 := mul_pos hAW_pos (sq_pos_of_pos ht_pos)
      linarith
    rw [← hmul] at hrhs_pos
    exact pos_of_mul_pos_left hrhs_pos ht_pos.le
  have hlin_nn : 0 ≤ 2 * wuAW K₃W KW * t + wuBW K₁W K₂W K₃W := hlin_pos.le
  have ht1 : wuT1W K₁W K₂W K₃W KW = t := by
    have hsq : (2 * wuAW K₃W KW * t + wuBW K₁W K₂W K₃W) ^ 2 =
        (wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW := by
      linear_combination (4 * wuAW K₃W KW) * hquad
    have hsqrt : Real.sqrt ((wuBW K₁W K₂W K₃W) ^ 2 - 4 * wuAW K₃W KW * wuCW K₃W KW) =
        2 * wuAW K₃W KW * t + wuBW K₁W K₂W K₃W := by
      rw [← hsq, Real.sqrt_sq hlin_nn]
    rw [wuT1W_def, hsqrt]
    have hA_ne : 2 * wuAW K₃W KW ≠ 0 := (mul_pos two_pos hAW_pos).ne'
    field_simp [hA_ne]
    ring
  have hLPrime : wuLPrimeW (wuT1W K₁W K₂W K₃W KW) = 12 / 10 := by
    rw [ht1, wuLPrimeW_def, Real.log_exp]; ring
  have hsinh2K3_ne : Real.sinh (2 * K₃W) ≠ 0 := by
    have h2K3_neg : 2 * K₃W < 0 := by linarith [hK3_bnd.2]
    exact (sinh_neg_of_neg h2K3_neg).ne
  have hFW_eq : wuFW K₁W K₂W K₃W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) = lam := by
    rw [hLPrime]; exact hFW_gen hsinh2K3_ne
  have hSinh_eq : wuSinhLW K₁W K₂W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) =
      Real.sinh (K_sub S₀ + K_sub S₁ + 12 / 10) := by
    rw [hLPrime]; exact hSinh_gen
  have hSinh_bnd :
      |wuSinhLW K₁W K₂W KW (wuLPrimeW (wuT1W K₁W K₂W K₃W KW)) - 36.27965089912661| <
        1 / 10 ^ 10 := by
    rw [hSinh_eq, Real.sinh_eq]
    rcases chess_example_exact L₁ L₂ hL₁ hL₂ (by norm_num : (0 : ℝ) < 2) with ⟨hK0, hK1, -, -⟩
    rcases chess_log_bounds with ⟨hSpp, -, -, hSmm, -, -⟩
    set y := K_sub S₀ + K_sub S₁ + 12 / 10
    have hy_bnd : (856918813623035 : ℝ) / 200000000000000 ≤ y ∧
        y ≤ (856918813623039 : ℝ) / 200000000000000 := by
      dsimp only [y, K_sub, S₀, S₁]
      rw [hK0, hK1]
      constructor <;> linarith [hSpp.1, hSpp.2, hSmm.1, hSmm.2]
    have hchk := chessCheckAll_eq_true
    simp only [chessCheckAll, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨⟨_, hpLo⟩, hpHi⟩, hnLo⟩, hnHi⟩
    have hexp_pos_lo := exp_ge_of_ivl y (num := 856918813623035) (den := 200000000000000)
      (by norm_num) (by positivity) (by push_cast; exact hy_bnd.1) (of_decide_eq_true hpLo)
    have hexp_pos_hi := exp_le_of_ivl y (num := 856918813623039) (den := 200000000000000)
      (by norm_num) (by positivity) (by push_cast; exact hy_bnd.2) (of_decide_eq_true hpHi)
    have hexp_neg_lo := exp_ge_of_ivl (-y) (num := -856918813623039) (den := 200000000000000)
      (by norm_num) (by positivity) (by push_cast; linarith [hy_bnd.2])
      (of_decide_eq_true hnLo)
    have hexp_neg_hi := exp_le_of_ivl (-y) (num := -856918813623035) (den := 200000000000000)
      (by norm_num) (by positivity) (by push_cast; linarith [hy_bnd.1])
      (of_decide_eq_true hnHi)
    norm_num at hexp_pos_lo hexp_pos_hi hexp_neg_lo hexp_neg_hi ⊢
    rw [abs_lt]; constructor <;> linarith
  exact ⟨hAW_pos, hCW_neg, hdisc_pos, hlin_nn, ht1, hLPrime, hFW_eq,
    by rw [hFW_eq]; exact hlam_bnd, hSinh_eq, hSinh_bnd⟩

end WuComparison

end Papers.arxiv_2103_08425

end
