module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica R. Johnson, James A. Rossmanith,
   Christine Vaughan, "Positivity-Preserving Lax–Wendroff Discontinuous Galerkin Schemes for
   Quadrature-Based Moment-Closure Approximations of Kinetic Models", arXiv:2111.03709,
   https://arxiv.org/abs/2111.03709, DOI: https://doi.org/10.1007/s10915-023-02117-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03709.BGKSchemeStep

/-!
# Asymptotic Limit Theorems for the HyQMOM–BGK Predictor–Corrector Steps

Formalizes the single-step `ε → 0⁺` convergence theorems (`numerics_bgk.tex:457-482`) of Johnson,
Rossmanith, and Vaughan (`arXiv:2111.03709`): `tendsto_bgkPredMat_inv_mulVec_comp`,
`hyqmomBGK_pred_limit`, `hyqmomBGK_postPred_limit`, and `hyqmomBGK_corr_limit`.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped Matrix Topology

namespace Papers.arxiv_2111_03709

private lemma fin5_cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide

/-! ### 6. Asymptotic-Preserving Property Lemma (`numerics_bgk.tex:457–482`) -/

section AsymptoticPreservingLemma

/-- Convergent-RHS extension of `tendsto_bgkPredMat_inv_mulVec`: if `v ε → vLim` as `ε → 0⁺`, then
`((dt / 2) • 1 + ε • L)⁻¹ *ᵥ v ε → (2 / dt) • vLim`. -/
theorem tendsto_bgkPredMat_inv_mulVec_comp (M_O : ℕ) {dt : ℝ} (hdt : 0 < dt)
    {v : ℝ → Fin (M_O * (M_O + 1) / 2) → ℝ} {vLim : Fin (M_O * (M_O + 1) / 2) → ℝ}
    (hv : Filter.Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds vLim)) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((dt / 2) • (1 : Matrix (Fin (M_O * (M_O + 1) / 2))
        (Fin (M_O * (M_O + 1) / 2)) ℝ) + ε • predStiffnessMat M_O)⁻¹ *ᵥ v ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / dt) • vLim)) := by
  let B : ℝ → Matrix (Fin (M_O * (M_O + 1) / 2)) (Fin (M_O * (M_O + 1) / 2)) ℝ :=
    fun ε ↦ (dt / 2) • 1 + ε • predStiffnessMat M_O
  have hv_coord : ∀ j, Filter.Tendsto (fun ε ↦ v ε j) (nhdsWithin 0 (Set.Ioi 0)) (nhds (vLim j)) :=
    tendsto_pi_nhds.mp hv
  have hnorm_zero : Filter.Tendsto
      (fun ε ↦ (2 / dt) * ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (v ε - vLim)‖)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hsum : Filter.Tendsto (fun ε ↦ ∑ j : Fin (M_O * (M_O + 1) / 2), (v ε j - vLim j) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hs := tendsto_finsetSum (Finset.univ : Finset (Fin (M_O * (M_O + 1) / 2)))
        fun j _ ↦ ((hv_coord j).sub (tendsto_const_nhds (x := vLim j))).pow 2
      simpa using hs
    have hsq : ∀ ε, ‖(EuclideanSpace.equiv (Fin (M_O * (M_O + 1) / 2)) ℝ).symm
        (v ε - vLim)‖ =
        Real.sqrt (∑ j : Fin (M_O * (M_O + 1) / 2), (v ε j - vLim j) ^ 2) := by
      intro ε
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
      congr 1
    simp_rw [hsq]
    have hsqrt : Filter.Tendsto
        (fun ε ↦ Real.sqrt (∑ j : Fin (M_O * (M_O + 1) / 2), (v ε j - vLim j) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt 0)) :=
      (Real.continuous_sqrt.continuousAt.tendsto).comp hsum
    simpa [Real.sqrt_zero, mul_zero] using hsqrt.const_mul (2 / dt)
  have hconst := tendsto_pi_nhds.mp (tendsto_bgkPredMat_inv_mulVec M_O hdt vLim)
  rw [tendsto_pi_nhds]; intro i
  have hdiff_zero : Filter.Tendsto (fun ε ↦ ((B ε)⁻¹ *ᵥ (v ε - vLim)) i)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hpos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 ≤ ε :=
      Filter.Eventually.mono self_mem_nhdsWithin fun _ h ↦ le_of_lt h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hnorm_zero.neg) hnorm_zero
      ?_ ?_
    · filter_upwards [hpos] with ε hε
      have hbd :=
        (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℝ).symm ((B ε)⁻¹ *ᵥ (v ε - vLim))) i).trans
          (euclideanNorm_bgkPredMat_inv_mulVec_le M_O hdt hε (v ε - vLim))
      rw [Real.norm_eq_abs] at hbd
      exact neg_le_of_abs_le hbd
    · filter_upwards [hpos] with ε hε
      have hbd :=
        (PiLp.norm_apply_le ((EuclideanSpace.equiv _ ℝ).symm ((B ε)⁻¹ *ᵥ (v ε - vLim))) i).trans
          (euclideanNorm_bgkPredMat_inv_mulVec_le M_O hdt hε (v ε - vLim))
      rw [Real.norm_eq_abs] at hbd
      exact le_of_abs_le hbd
  have hsplit : (fun ε ↦ ((B ε)⁻¹ *ᵥ v ε) i) =
      fun ε ↦ ((B ε)⁻¹ *ᵥ (v ε - vLim)) i + ((B ε)⁻¹ *ᵥ vLim) i := by
    ext ε
    rw [Matrix.mulVec_sub, Pi.sub_apply, sub_add_cancel]
  rw [hsplit]
  simpa using hdiff_zero.add (hconst i)

private lemma tendsto_primToCons {α : ℝ → Fin 5 → ℝ} {αLim : Fin 5 → ℝ}
    (hα : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds αLim))
    (hρ : αLim 0 ≠ 0) (hp : αLim 2 ≠ 0) :
    Filter.Tendsto (fun ε ↦ primToCons (α ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (primToCons αLim)) := by
  have hc := tendsto_pi_nhds.mp hα
  rw [tendsto_pi_nhds]; intro i
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · simpa [primToCons_apply] using hc 0
  · simpa [primToCons_apply] using (hc 0).mul (hc 1)
  · simpa [primToCons_apply] using ((hc 0).mul ((hc 1).pow 2)).add (hc 2)
  · simpa [primToCons_apply] using
      (((hc 0).mul ((hc 1).pow 3)).add (((hc 2).const_mul 3).mul (hc 1))).add (hc 3)
  · simp only [primToCons_apply, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
    exact (((((hc 0).mul ((hc 1).pow 4)).add (((hc 2).const_mul 6).mul ((hc 1).pow 2))).add
      (((hc 3).const_mul 4).mul (hc 1))).add
      ((((((hc 2).pow 2).div (hc 0) hρ).add (((hc 3).pow 2).div (hc 2) hp))).add (hc 4)))

private lemma tendsto_hyqmomFlux_primToCons {α : ℝ → Fin 5 → ℝ} {αLim : Fin 5 → ℝ}
    (hα : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds αLim))
    (hρ : αLim 0 ≠ 0) (hp : αLim 2 ≠ 0) :
    Filter.Tendsto (fun ε ↦ hyqmomFlux (primToCons (α ε))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (hyqmomFlux (primToCons αLim))) := by
  have hc := tendsto_pi_nhds.mp hα
  have hpc := tendsto_pi_nhds.mp (tendsto_primToCons hα hρ hp)
  have hev0 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ε 0 ≠ 0 := (hc 0).eventually_ne hρ
  have hev2 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), α ε 2 ≠ 0 := (hc 2).eventually_ne hp
  have hm5_prim : Filter.Tendsto (fun ε ↦ hyqmomClosureM5Prim (α ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomClosureM5Prim αLim)) := by
    simp_rw [hyqmomClosureM5Prim_def, fourthCentralOfPrim_apply]
    have h4c := ((((hc 2).pow 2).div (hc 0) hρ).add (((hc 3).pow 2).div (hc 2) hp)).add (hc 4)
    exact ((((((hc 0).mul ((hc 1).pow 5)).add (((hc 2).const_mul 10).mul ((hc 1).pow 3))).add
      (((hc 3).const_mul 10).mul ((hc 1).pow 2))).add ((h4c.const_mul 5).mul (hc 1))).add
      (((hc 3).const_mul 2 |>.mul h4c).div (hc 2) hp)).sub
      (((hc 3).pow 3).div ((hc 2).pow 2) (pow_ne_zero 2 hp))
  have hm5 : Filter.Tendsto (fun ε ↦ hyqmomClosureM5Cons (primToCons (α ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomClosureM5Cons (primToCons αLim))) := by
    rw [hyqmomClosureM5Cons_primToCons hρ hp]
    refine hm5_prim.congr' ?_
    filter_upwards [hev0, hev2] with ε h0 h2
    exact (hyqmomClosureM5Cons_primToCons h0 h2).symm
  rw [tendsto_pi_nhds]; intro i
  fin_cases i
  · simpa [hyqmomFlux_apply] using hpc 1
  · simpa [hyqmomFlux_apply] using hpc 2
  · simpa [hyqmomFlux_apply] using hpc 3
  · simpa [hyqmomFlux_apply] using hpc 4
  · simpa [hyqmomFlux_apply] using hm5

private lemma tendsto_hyqmomPrimMatrix {α : ℝ → Fin 5 → ℝ} {αLim : Fin 5 → ℝ}
    (hα : Filter.Tendsto α (nhdsWithin 0 (Set.Ioi 0)) (nhds αLim))
    (hρ : αLim 0 ≠ 0) (hp : αLim 2 ≠ 0) (i j : Fin 5) :
    Filter.Tendsto (fun ε ↦ hyqmomPrimMatrix (α ε) i j)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomPrimMatrix αLim i j)) := by
  have hc := tendsto_pi_nhds.mp hα
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl <;>
    rcases fin5_cases j with rfl | rfl | rfl | rfl | rfl <;>
    first
    | (simp [hyqmomPrimMatrix_apply]; done)
    | simpa [hyqmomPrimMatrix_apply] using tendsto_const_nhds (x := (1 : ℝ))
    | simpa [hyqmomPrimMatrix_apply] using hc 0
    | simpa [hyqmomPrimMatrix_apply] using hc 1
    | simpa [hyqmomPrimMatrix_apply] using (hc 0).inv₀ hρ
    | simpa [hyqmomPrimMatrix_apply] using (hc 2).const_mul 3
    | simpa [hyqmomPrimMatrix_apply, Pi.div_def] using
        (((hc 2).pow 2).div ((hc 0).pow 2) (pow_ne_zero 2 hρ)).neg
    | simpa [hyqmomPrimMatrix_apply] using (hc 3).const_mul 4
    | simpa [hyqmomPrimMatrix_apply, Pi.div_def] using
        ((((hc 3).pow 2).div ((hc 2).pow 2) (pow_ne_zero 2 hp)).neg.sub ((hc 2).div (hc 0) hρ))
    | simpa [hyqmomPrimMatrix_apply, Pi.div_def] using
        (hc 1).add (((hc 3).const_mul 2).div (hc 2) hp)
    | simpa [hyqmomPrimMatrix_apply] using (hc 4).const_mul 5
    | simpa [hyqmomPrimMatrix_apply, Pi.div_def] using
        ((((hc 4).const_mul 2).mul (hc 3)).div ((hc 2).pow 2) (pow_ne_zero 2 hp)).neg
    | simpa [hyqmomPrimMatrix_apply, Pi.div_def] using ((hc 4).const_mul 2).div (hc 2) hp

private lemma tendsto_lxwPredRHS (M_O : ℕ) (dt dx : ℝ) (A : Fin M_O → Fin 5 → ℝ)
    {W : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hW : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds WLim))
    (hρ : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 0) a ≠ 0)
    (hp : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 2) a ≠ 0)
    (c : Fin (M_O * (M_O + 1) / 2)) (m : Fin 5) :
    Filter.Tendsto (fun ε ↦ lxwPredRHS M_O dt dx A (W ε) c m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwPredRHS M_O dt dx A WLim c m)) := by
  have hc := fun b m' ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW b) m'
  simp_rw [lxwPredRHS_def]
  refine (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ ?_).const_mul (1 / 4 : ℝ) |>.add tendsto_const_nhds
  let a := finProdFinEquiv (i, j)
  have hval : Filter.Tendsto (fun ε m' ↦ ∑ b : Fin (M_O * (M_O + 1) / 2),
      W ε b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun m' ↦ ∑ b : Fin (M_O * (M_O + 1) / 2),
        WLim b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))) := by
    rw [tendsto_pi_nhds]; intro m'
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hc b m').mul tendsto_const_nhds
  have hxi : Filter.Tendsto (fun ε m' ↦ ∑ b : Fin (M_O * (M_O + 1) / 2),
      W ε b m' * deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun m' ↦ ∑ b : Fin (M_O * (M_O + 1) / 2),
        WLim b m' *
          deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j))) := by
    rw [tendsto_pi_nhds]; intro m'
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hc b m').mul tendsto_const_nhds
  have hρa : (∑ b : Fin (M_O * (M_O + 1) / 2),
      WLim b 0 * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j)) ≠ 0 := by
    have ha := hρ a
    simpa [a, mulVec_C1mat_eq_predEval, tensorGLNode_finProdFinEquiv, predEval_apply,
      mul_comm] using ha
  have hpa : (∑ b : Fin (M_O * (M_O + 1) / 2),
      WLim b 2 * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j)) ≠ 0 := by
    have ha := hp a
    simpa [a, mulVec_C1mat_eq_predEval, tensorGLNode_finProdFinEquiv, predEval_apply,
      mul_comm] using ha
  have hθ : Filter.Tendsto (fun ε ↦ predTheta dt dx
      (fun m' ↦ ∑ b, W ε b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
      (fun m' ↦ ∑ b, W ε b m' *
        deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (predTheta dt dx
        (fun m' ↦ ∑ b, WLim b m' * dgSpaceTimeBasisFun M_O b (glNode M_O i) (glNode M_O j))
        (fun m' ↦ ∑ b, WLim b m' *
          deriv (fun x ↦ dgSpaceTimeBasisFun M_O b (glNode M_O i) x) (glNode M_O j)) m)) := by
    simp_rw [predTheta_apply, Matrix.mulVec, dotProduct]
    refine (tendsto_finsetSum Finset.univ fun k _ ↦
      (tendsto_hyqmomPrimMatrix hval hρa hpa m k).mul ((tendsto_pi_nhds.mp hxi) k)).const_mul _
  exact tendsto_const_nhds.mul hθ

/-- **Asymptotic limit of the BGK prediction step** (`numerics_bgk.tex:466–470`): as `ε → 0⁺`,
columns `0..2` converge to `lxwPicardStep`, column `3` converges to `0`, and column `4` converges
to `C2mat *ᵥ (2 p^*_a² / ρ^*_a)` whenever both `WPrevLim` and `WStar := lxwPicardStep ... WPrevLim`
have nonzero `C1mat` nodal densities and pressures. -/
theorem hyqmomBGK_pred_limit (M_O : ℕ) {dt : ℝ} (hdt : 0 < dt) (dx : ℝ)
    (A : Fin M_O → Fin 5 → ℝ)
    {WPrev : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WPrevLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hW : Filter.Tendsto WPrev (nhdsWithin 0 (Set.Ioi 0)) (nhds WPrevLim))
    (hρ_prev : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WPrevLim b 0) a ≠ 0)
    (hp_prev : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WPrevLim b 2) a ≠ 0)
    (hρ_star : ∀ a : Fin (M_O * M_O),
      (C1mat M_O *ᵥ fun b ↦ lxwPicardStep M_O dt dx A WPrevLim b 0) a ≠ 0)
    (hp_star : ∀ a : Fin (M_O * M_O),
      (C1mat M_O *ᵥ fun b ↦ lxwPicardStep M_O dt dx A WPrevLim b 2) a ≠ 0) :
    let WStar := lxwPicardStep M_O dt dx A WPrevLim
    Filter.Tendsto (fun ε ↦ bgkPicardStep M_O dt dx ε A (WPrev ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun b m ↦
        if m.val < 3 then WStar b m
        else if m = 3 then 0
        else (C2mat M_O *ᵥ fun a ↦
          2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
            ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) b)) := by
  intro WStar
  have hRHS := tendsto_lxwPredRHS M_O dt dx A hW hρ_prev hp_prev
  have h02 : ∀ m : Fin 5, m.val < 3 →
      Filter.Tendsto (fun ε b ↦ lxwPicardStep M_O dt dx A (WPrev ε) b m)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun b ↦ WStar b m)) := fun m _ ↦ by
    rw [tendsto_pi_nhds]; intro b
    simp_rw [lxwPicardStep_def, Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_const_nhds.mul (hRHS c m)
  have hId0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have h3_rhs : Filter.Tendsto (fun ε ↦ ε • fun c ↦ lxwPredRHS M_O dt dx A (WPrev ε) c 3)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [tendsto_pi_nhds]; intro c
    simpa [zero_mul] using hId0.mul (hRHS c 3)
  have h3 : Filter.Tendsto (fun ε ↦ bgkPicardHeatCol M_O dt dx ε A (WPrev ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [bgkPicardHeatCol_def, smul_zero] using tendsto_bgkPredMat_inv_mulVec_comp M_O hdt h3_rhs
  let WPre : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ := fun ε b' m' ↦
    if m'.val < 3 then lxwPicardStep M_O dt dx A (WPrev ε) b' m'
    else if m' = 3 then bgkPicardHeatCol M_O dt dx ε A (WPrev ε) b'
    else WPrev ε b' 4
  have hWPre_0 : Filter.Tendsto (fun ε b' ↦ WPre ε b' 0) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun b' ↦ WStar b' 0)) := by simpa [WPre] using h02 0 (by decide)
  have hWPre_2 : Filter.Tendsto (fun ε b' ↦ WPre ε b' 2) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun b' ↦ WStar b' 2)) := by simpa [WPre] using h02 2 (by decide)
  have hWPre_3 : Filter.Tendsto (fun ε b' ↦ WPre ε b' 3) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (0 : Fin (M_O * (M_O + 1) / 2) → ℝ)) := by
    rw [tendsto_pi_nhds]; intro b'
    simpa [WPre] using tendsto_pi_nhds.mp h3 b'
  have hNL : Filter.Tendsto (fun ε ↦ bgkNonlinearPredSource M_O (WPre ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 / ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) := by
    rw [tendsto_pi_nhds]; intro a
    have hρa : Filter.Tendsto (fun ε ↦ (C1mat M_O *ᵥ fun c ↦ WPre ε c 0) a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp hWPre_0) c)
    have hpa : Filter.Tendsto (fun ε ↦ (C1mat M_O *ᵥ fun c ↦ WPre ε c 2) a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a)) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp hWPre_2) c)
    have hha : Filter.Tendsto (fun ε ↦ (C1mat M_O *ᵥ fun c ↦ WPre ε c 3) a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simp_rw [Matrix.mulVec, dotProduct]
      simpa using tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_const_nhds.mul
        ((tendsto_pi_nhds.mp hWPre_3) c)
    simp_rw [bgkNonlinearPredSource_apply]
    simpa using (((hpa.pow 2).const_mul 2).div hρa (hρ_star a)).add
      ((hha.pow 2).div hpa (hp_star a))
  have h4_rhs : Filter.Tendsto (fun ε ↦ ε • (fun c ↦ lxwPredRHS M_O dt dx A (WPrev ε) c 4) +
      (dt / 2) • (C2mat M_O *ᵥ bgkNonlinearPredSource M_O (WPre ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((dt / 2) • (C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)))) := by
    rw [tendsto_pi_nhds]; intro c
    have h1 : Filter.Tendsto (fun ε ↦ ε * lxwPredRHS M_O dt dx A (WPrev ε) c 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa [zero_mul] using hId0.mul (hRHS c 4)
    have h2 : Filter.Tendsto
        (fun ε ↦ (dt / 2) * (C2mat M_O *ᵥ bgkNonlinearPredSource M_O (WPre ε)) c)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((dt / 2) * (C2mat M_O *ᵥ fun a ↦
          2 * ((C1mat M_O *ᵥ fun c' ↦ WStar c' 2) a) ^ 2 /
            ((C1mat M_O *ᵥ fun c' ↦ WStar c' 0) a)) c)) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact (tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hNL) a)).const_mul (dt / 2)
    simpa using h1.add h2
  have h4 : Filter.Tendsto (fun ε ↦ bgkPicardKurtCol M_O dt dx ε A (WPrev ε) (WPre ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a))) := by
    have hres := tendsto_bgkPredMat_inv_mulVec_comp M_O hdt h4_rhs
    have hcancel : (2 / dt) • ((dt / 2) • (C2mat M_O *ᵥ fun a ↦
        2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
          ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a))) =
        (C2mat M_O *ᵥ fun a ↦
          2 * ((C1mat M_O *ᵥ fun c ↦ WStar c 2) a) ^ 2 /
            ((C1mat M_O *ᵥ fun c ↦ WStar c 0) a)) := by
      ext c; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hdt.ne']
    rw [hcancel] at hres
    simp_rw [bgkPicardKurtCol_def]
    exact hres
  rw [tendsto_pi_nhds]; intro b; rw [tendsto_pi_nhds]; intro m
  rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
  · simpa [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide : (0 : Fin 5).val < 3)] using
      (tendsto_pi_nhds.mp (h02 0 (by decide)) b)
  · simpa [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide : (1 : Fin 5).val < 3)] using
      (tendsto_pi_nhds.mp (h02 1 (by decide)) b)
  · simpa [bgkPicardStep_lt_three _ _ _ _ _ _ _ (by decide : (2 : Fin 5).val < 3)] using
      (tendsto_pi_nhds.mp (h02 2 (by decide)) b)
  · simpa [bgkPicardStep_three] using (tendsto_pi_nhds.mp h3 b)
  · simpa [bgkPicardStep_four, WPre] using (tendsto_pi_nhds.mp h4 b)

/-- **Asymptotic vanishing of the post-prediction BGK source** (`numerics_bgk.tex:476`):
when `W ε → WLim` with `WLim · 3 = 0`, `WLim · 4 = C2mat *ᵥ (2 p_a² / ρ_a)`, and nonzero nodal
`ρ_a, p_a`, `bgkPostPredSourceCons M_O (W ε) → 0`. -/
theorem hyqmomBGK_postPred_limit (M_O : ℕ)
    {W : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hW : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds WLim))
    (h3 : ∀ b, WLim b 3 = 0)
    (h4 : (fun b ↦ WLim b 4) = C2mat M_O *ᵥ fun a ↦
      2 * ((C1mat M_O *ᵥ fun b ↦ WLim b 2) a) ^ 2 / ((C1mat M_O *ᵥ fun b ↦ WLim b 0) a))
    (hρ : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 0) a ≠ 0)
    (hp : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 2) a ≠ 0) :
    Filter.Tendsto (fun ε ↦ bgkPostPredSourceCons M_O (W ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hc := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW b) m
  have hzero := bgkPostPredSourceCons_eq_zero_of_eq M_O WLim h3 h4
  rw [← hzero, tendsto_pi_nhds]; intro b; rw [tendsto_pi_nhds]; intro m
  rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · have hfn : ∀ W' : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ,
        bgkPostPredSourceCons M_O W' b 3 =
          ∑ a : Fin (M_O * M_O), C2mat M_O b a * -((C1mat M_O *ᵥ fun c ↦ W' c 3) a) := by
      intro W'
      simp [Matrix.mulVec, dotProduct]
    simp_rw [hfn]
    exact tendsto_finsetSum Finset.univ fun a _ ↦
      (tendsto_const_nhds (x := C2mat M_O b a)).mul
        ((tendsto_finsetSum Finset.univ fun c _ ↦
          (tendsto_const_nhds (x := C1mat M_O a c)).mul (hc c 3)).neg)
  · have hfn : ∀ W' : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ,
        bgkPostPredSourceCons M_O W' b 4 =
          ∑ a : Fin (M_O * M_O), C2mat M_O b a *
            (-((C1mat M_O *ᵥ fun c ↦ W' c 4) a) +
              2 * ((C1mat M_O *ᵥ fun c ↦ W' c 2) a) ^ 2 /
                ((C1mat M_O *ᵥ fun c ↦ W' c 0) a) -
              (4 * ((C1mat M_O *ᵥ fun c ↦ W' c 2) a) *
                ((C1mat M_O *ᵥ fun c ↦ W' c 1) a) *
                ((C1mat M_O *ᵥ fun c ↦ W' c 3) a) +
                ((C1mat M_O *ᵥ fun c ↦ W' c 3) a) ^ 2) /
                ((C1mat M_O *ᵥ fun c ↦ W' c 2) a)) := by
      intro W'
      simp [bgkPostPredSourceCons_apply, Matrix.mulVec, dotProduct]
    simp_rw [hfn]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      (tendsto_const_nhds (x := C2mat M_O b a)).mul ?_
    have hn : ∀ m', Filter.Tendsto (fun ε ↦ (C1mat M_O *ᵥ fun c ↦ W ε c m') a)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C1mat M_O *ᵥ fun c ↦ WLim c m') a)) := fun m' ↦
      tendsto_finsetSum Finset.univ fun c _ ↦ tendsto_const_nhds.mul (hc c m')
    exact (((hn 4).neg.add (((((hn 2).pow 2).const_mul 2)).div (hn 0) (hρ a))).sub
      ((((((hn 2).const_mul 4).mul (hn 1)).mul (hn 3)).add ((hn 3).pow 2)).div (hn 2) (hp a)))

private lemma tendsto_hyqmomSpectralRadius {q : ℝ → Fin 5 → ℝ} {qLim : Fin 5 → ℝ}
    (hq : Filter.Tendsto q (nhdsWithin 0 (Set.Ioi 0)) (nhds qLim))
    (hρ : qLim 0 ≠ 0) (hp : pressureOfCons qLim ≠ 0) :
    Filter.Tendsto (fun ε ↦ hyqmomSpectralRadius (q ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomSpectralRadius qLim)) := by
  have hc := tendsto_pi_nhds.mp hq
  have hden_ne : qLim 1 ^ 2 - qLim 0 * qLim 2 ≠ 0 := by
    rw [pressureOfCons_apply] at hp; intro h0; apply hp; field_simp [hρ]; linarith
  have hα : Filter.Tendsto (fun ε ↦ consToPrim (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (consToPrim qLim)) := by
    rw [tendsto_pi_nhds]; intro i; rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
    · simpa [consToPrim_apply] using hc 0
    · simpa [consToPrim_apply, Pi.div_def] using (hc 1).div (hc 0) hρ
    · simpa [consToPrim_apply] using (hc 2).sub (((hc 1).pow 2).div (hc 0) hρ)
    · simpa [consToPrim_apply] using
        ((hc 3).sub (((((hc 1).const_mul 3).mul (hc 2)).div (hc 0) hρ))).add
          ((((hc 1).pow 3).const_mul 2).div ((hc 0).pow 2) (pow_ne_zero 2 hρ))
    · simp only [consToPrim_apply, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      exact (((((hc 2).pow 3).sub ((((hc 1).const_mul 2).mul (hc 2)).mul (hc 3))).add
        ((hc 0).mul ((hc 3).pow 2))).add (((hc 1).pow 2).mul (hc 4))).sub
        (((hc 0).mul (hc 2)).mul (hc 4)) |>.div (((hc 1).pow 2).sub ((hc 0).mul (hc 2))) hden_ne
  have hαc := tendsto_pi_nhds.mp hα
  have hα0 : consToPrim qLim 0 ≠ 0 := by simpa [consToPrim_apply] using hρ
  have hα2 : consToPrim qLim 2 ≠ 0 := by simpa [consToPrim_apply, pressureOfCons_apply] using hp
  have heigA : Filter.Tendsto (fun ε ↦ hyqmomEigA (consToPrim (q ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomEigA (consToPrim qLim))) := by
    simp_rw [hyqmomEigA_def]
    exact (((hαc 2).div (hαc 0) hα0).add ((hαc 4).div (hαc 2) hα2)).add
      (((hαc 3).div ((hαc 2).const_mul 2) (mul_ne_zero two_ne_zero hα2)).pow 2)
  have heigB : Filter.Tendsto (fun ε ↦ hyqmomEigB (consToPrim (q ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (hyqmomEigB (consToPrim qLim))) := by
    simp_rw [hyqmomEigB_def]
    exact (Real.continuous_sqrt.continuousAt.tendsto).comp
      ((((hαc 4).pow 2).div ((hαc 2).pow 2) (pow_ne_zero 2 hα2)).add ((hαc 4).div (hαc 0) hα0))
  have hsqrt : Filter.Tendsto (fun ε ↦ Real.sqrt (hyqmomEigA (consToPrim (q ε)) +
      hyqmomEigB (consToPrim (q ε)))) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (Real.sqrt (hyqmomEigA (consToPrim qLim) + hyqmomEigB (consToPrim qLim)))) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp (heigA.add heigB)
  have hvel : Filter.Tendsto (fun ε ↦ velocityOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (velocityOfCons qLim)) := by
    simp_rw [velocityOfCons_apply]; exact (hc 1).div (hc 0) hρ
  have hheat : Filter.Tendsto (fun ε ↦ heatFluxOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (heatFluxOfCons qLim)) := by simpa [consToPrim_apply, heatFluxOfCons_apply] using hαc 3
  have hpres : Filter.Tendsto (fun ε ↦ pressureOfCons (q ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (pressureOfCons qLim)) := by simpa [consToPrim_apply, pressureOfCons_apply] using hαc 2
  simp_rw [hyqmomSpectralRadius_eq]
  exact ((hvel.add (hheat.div (hpres.const_mul 2) (mul_ne_zero two_ne_zero hp))).abs).add hsqrt

private lemma tendsto_lxwTimeAvgFlux (M_O : ℕ)
    {WL WR : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLLim WRLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    (hWL : Filter.Tendsto WL (nhdsWithin 0 (Set.Ioi 0)) (nhds WLLim))
    (hWR : Filter.Tendsto WR (nhdsWithin 0 (Set.Ioi 0)) (nhds WRLim))
    (hL_pos : ∀ a : Fin M_O,
      0 < lxwInterfaceLeft M_O WLLim (glNode M_O a) 0 ∧
      0 < lxwInterfaceLeft M_O WLLim (glNode M_O a) 2)
    (hR_pos : ∀ a : Fin M_O,
      0 < lxwInterfaceRight M_O WRLim (glNode M_O a) 0 ∧
      0 < lxwInterfaceRight M_O WRLim (glNode M_O a) 2) :
    Filter.Tendsto
      (fun ε ↦ lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) (WL ε) (WR ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (lxwTimeAvgFlux M_O (rusanovInterfaceSpeed hyqmomSpectralRadius) WLLim WRLim)) := by
  have hcL := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWL b) m
  have hcR := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hWR b) m
  rw [tendsto_pi_nhds]; intro j
  simp_rw [lxwTimeAvgFlux_apply, lxwInterfaceFlux_apply, rusanovFlux_apply]
  refine (tendsto_finsetSum Finset.univ fun a _ ↦ tendsto_const_nhds.mul ?_).const_mul (1 / 2 : ℝ)
  have hαL : Filter.Tendsto (fun ε ↦ lxwInterfaceLeft M_O (WL ε) (glNode M_O a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwInterfaceLeft M_O WLLim (glNode M_O a))) := by
    rw [tendsto_pi_nhds]; intro m; simp_rw [lxwInterfaceLeft_apply]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hcL b m).mul tendsto_const_nhds
  have hαR : Filter.Tendsto (fun ε ↦ lxwInterfaceRight M_O (WR ε) (glNode M_O a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwInterfaceRight M_O WRLim (glNode M_O a))) := by
    rw [tendsto_pi_nhds]; intro m; simp_rw [lxwInterfaceRight_apply]
    exact tendsto_finsetSum Finset.univ fun b _ ↦ (hcR b m).mul tendsto_const_nhds
  have hqL := tendsto_primToCons hαL (hL_pos a).1.ne' (hL_pos a).2.ne'
  have hqR := tendsto_primToCons hαR (hR_pos a).1.ne' (hR_pos a).2.ne'
  have hfL := tendsto_hyqmomFlux_primToCons hαL (hL_pos a).1.ne' (hL_pos a).2.ne'
  have hfR := tendsto_hyqmomFlux_primToCons hαR (hR_pos a).1.ne' (hR_pos a).2.ne'
  have hqL0 : 0 < primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) 0 := (hL_pos a).1
  have hqR0 : 0 < primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)) 0 := (hR_pos a).1
  have hqLp : 0 < pressureOfCons (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a))) := by
    have h2 := congrFun (consToPrim_primToCons (hL_pos a).1.ne' (hL_pos a).2.ne') 2
    have h2' : pressureOfCons (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a))) =
        lxwInterfaceLeft M_O WLLim (glNode M_O a) 2 := by simpa [consToPrim_def] using h2
    rw [h2']; exact (hL_pos a).2
  have hqRp : 0 < pressureOfCons (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))) := by
    have h2 := congrFun (consToPrim_primToCons (hR_pos a).1.ne' (hR_pos a).2.ne') 2
    have h2' : pressureOfCons (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))) =
        lxwInterfaceRight M_O WRLim (glNode M_O a) 2 := by simpa [consToPrim_def] using h2
    rw [h2']; exact (hR_pos a).2
  have hmid : Filter.Tendsto
      (fun ε ↦ (1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O (WL ε) (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O (WR ε) (glNode M_O a))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))))) :=
    (hqL.add hqR).const_smul (1 / 2 : ℝ)
  have hmid_ρ : ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
      primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)))) 0 ≠ 0 := by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; linarith
  have hmid_p :
      pressureOfCons ((1 / 2 : ℝ) • (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)) +
        primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a)))) ≠ 0 := by
    have hp_conc := concaveOn_pressureOfCons.2 hqL0 hqR0
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, ← smul_add] at hp_conc
    linarith
  have hlam : Filter.Tendsto
      (fun ε ↦ rusanovInterfaceSpeed hyqmomSpectralRadius
        (primToCons (lxwInterfaceLeft M_O (WL ε) (glNode M_O a)))
        (primToCons (lxwInterfaceRight M_O (WR ε) (glNode M_O a))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (rusanovInterfaceSpeed hyqmomSpectralRadius
        (primToCons (lxwInterfaceLeft M_O WLLim (glNode M_O a)))
        (primToCons (lxwInterfaceRight M_O WRLim (glNode M_O a))))) := by
    simp_rw [rusanovInterfaceSpeed_def]
    exact (tendsto_hyqmomSpectralRadius hqL hqL0.ne' hqLp.ne').max
      ((tendsto_hyqmomSpectralRadius hqR hqR0.ne' hqRp.ne').max
        (tendsto_hyqmomSpectralRadius hmid hmid_ρ hmid_p))
  exact (((tendsto_pi_nhds.mp hfL j).add (tendsto_pi_nhds.mp hfR j)).const_mul (1 / 2 : ℝ)).sub
    ((hlam.div_const 2).mul ((tendsto_pi_nhds.mp hqR j).sub (tendsto_pi_nhds.mp hqL j)))

private lemma tendsto_lxwCorrUpdate (M_O : ℕ) (dt dx : ℝ) (Q : Fin M_O → Fin 5 → ℝ)
    {W : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {FLeft FRight : ℝ → Fin 5 → ℝ} {FLeftLim FRightLim : Fin 5 → ℝ}
    (hW : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds WLim))
    (hFL : Filter.Tendsto FLeft (nhdsWithin 0 (Set.Ioi 0)) (nhds FLeftLim))
    (hFR : Filter.Tendsto FRight (nhdsWithin 0 (Set.Ioi 0)) (nhds FRightLim))
    (hρ : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 0) a ≠ 0)
    (hp : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 2) a ≠ 0) :
    Filter.Tendsto (fun ε ↦ lxwCorrUpdate M_O dt dx Q (W ε) (FLeft ε) (FRight ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (lxwCorrUpdate M_O dt dx Q WLim FLeftLim FRightLim)) := by
  have hc := fun c m' ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hW c) m'
  rw [tendsto_pi_nhds]; intro ℓ; rw [tendsto_pi_nhds]; intro m
  simp_rw [lxwCorrUpdate_apply]
  refine (tendsto_const_nhds.add ((tendsto_finsetSum Finset.univ fun a _ ↦
    tendsto_finsetSum Finset.univ fun b _ ↦ tendsto_const_nhds.mul ?_).const_mul
    (dt / (2 * dx)))).sub (((tendsto_const_nhds.mul (tendsto_pi_nhds.mp hFR m)).sub
    (tendsto_const_nhds.mul (tendsto_pi_nhds.mp hFL m))).const_mul (dt / dx))
  have hval : Filter.Tendsto (fun ε m' ↦ ∑ c : Fin (M_O * (M_O + 1) / 2),
      W ε c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fun m' ↦ ∑ c : Fin (M_O * (M_O + 1) / 2),
        WLim c m' * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a))) := by
    rw [tendsto_pi_nhds]; intro m'
    exact tendsto_finsetSum Finset.univ fun c _ ↦ (hc c m').mul tendsto_const_nhds
  have hρ_node : (∑ c : Fin (M_O * (M_O + 1) / 2),
      WLim c 0 * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) ≠ 0 := by
    have ha := hρ (finProdFinEquiv (b, a))
    simpa [mulVec_C1mat_eq_predEval, tensorGLNode_finProdFinEquiv, predEval_apply,
      mul_comm] using ha
  have hp_node : (∑ c : Fin (M_O * (M_O + 1) / 2),
      WLim c 2 * dgSpaceTimeBasisFun M_O c (glNode M_O b) (glNode M_O a)) ≠ 0 := by
    have ha := hp (finProdFinEquiv (b, a))
    simpa [mulVec_C1mat_eq_predEval, tensorGLNode_finProdFinEquiv, predEval_apply,
      mul_comm] using ha
  exact tendsto_pi_nhds.mp (tendsto_hyqmomFlux_primToCons hval hρ_node hp_node) m

private lemma tendsto_bgkMaxwellCorrNodes (M_O : ℕ)
    {QTilde : ℝ → Fin M_O → Fin 5 → ℝ} {QTildeLim : Fin M_O → Fin 5 → ℝ}
    (hQT : Filter.Tendsto QTilde (nhdsWithin 0 (Set.Ioi 0)) (nhds QTildeLim))
    (hρ : ∀ a : Fin M_O, (C3mat M_O *ᵥ fun b ↦ QTildeLim b 0) a ≠ 0) :
    Filter.Tendsto (fun ε ↦ bgkMaxwellCorrNodes M_O (QTilde ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (bgkMaxwellCorrNodes M_O QTildeLim)) := by
  have hc := fun b m' ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQT b) m'
  rw [tendsto_pi_nhds]; intro a; rw [tendsto_pi_nhds]; intro m
  have hn : ∀ m', Filter.Tendsto (fun ε ↦ (C3mat M_O *ᵥ fun b ↦ QTilde ε b m') a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C3mat M_O *ᵥ fun b ↦ QTildeLim b m') a)) := fun m' ↦
    tendsto_finsetSum Finset.univ fun b _ ↦ tendsto_const_nhds.mul (hc b m')
  have hu : Filter.Tendsto (fun ε ↦
      (C3mat M_O *ᵥ fun b ↦ QTilde ε b 1) a / (C3mat M_O *ᵥ fun b ↦ QTilde ε b 0) a)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((C3mat M_O *ᵥ fun b ↦ QTildeLim b 1) a / (C3mat M_O *ᵥ fun b ↦ QTildeLim b 0) a)) :=
    (hn 1).div (hn 0) (hρ a)
  have hp : Filter.Tendsto (fun ε ↦ (C3mat M_O *ᵥ fun b ↦ QTilde ε b 2) a -
      ((C3mat M_O *ᵥ fun b ↦ QTilde ε b 1) a) ^ 2 / (C3mat M_O *ᵥ fun b ↦ QTilde ε b 0) a)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((C3mat M_O *ᵥ fun b ↦ QTildeLim b 2) a -
        ((C3mat M_O *ᵥ fun b ↦ QTildeLim b 1) a) ^ 2 /
          (C3mat M_O *ᵥ fun b ↦ QTildeLim b 0) a)) :=
    (hn 2).sub (((hn 1).pow 2).div (hn 0) (hρ a))
  rcases fin5_cases m with rfl | rfl | rfl | rfl | rfl
  · simpa [bgkMaxwellCorrNodes_apply] using hn 0
  · simpa [bgkMaxwellCorrNodes_apply] using (hn 0).mul hu
  · simpa [bgkMaxwellCorrNodes_apply] using ((hn 0).mul (hu.pow 2)).add hp
  · simpa [bgkMaxwellCorrNodes_apply] using ((hn 0).mul (hu.pow 3)).add ((hp.const_mul 3).mul hu)
  · simpa [bgkMaxwellCorrNodes_apply] using
      (((hn 0).mul (hu.pow 4)).add ((hp.const_mul 6).mul (hu.pow 2))).add
        (((hp.pow 2).const_mul 3).div (hn 0) (hρ a))

/-- **Asymptotic limit of the BGK correction update** (`numerics_bgk.tex:474–478`): when
`W ε → WLim`, `FLeft ε → FLeftLim`, `FRight ε → FRightLim`, and `DeltaM ε → 0`, `bgkCorrUpdate`
converges as `ε → 0⁺` to `QTildeLim` on `m < 3` and to `C4mat *ᵥ bgkMaxwellCorrNodes QTildeLim`
on `m = 3, 4`. -/
theorem hyqmomBGK_corr_limit (M_O : ℕ) {dt : ℝ} (hdt : 0 < dt) (dx : ℝ)
    (Q : Fin M_O → Fin 5 → ℝ)
    {W DeltaM : ℝ → Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {WLim : Fin (M_O * (M_O + 1) / 2) → Fin 5 → ℝ}
    {FLeft FRight : ℝ → Fin 5 → ℝ} {FLeftLim FRightLim : Fin 5 → ℝ}
    (hW : Filter.Tendsto W (nhdsWithin 0 (Set.Ioi 0)) (nhds WLim))
    (hDM : Filter.Tendsto DeltaM (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hFL : Filter.Tendsto FLeft (nhdsWithin 0 (Set.Ioi 0)) (nhds FLeftLim))
    (hFR : Filter.Tendsto FRight (nhdsWithin 0 (Set.Ioi 0)) (nhds FRightLim))
    (hρ_st : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 0) a ≠ 0)
    (hp_st : ∀ a : Fin (M_O * M_O), (C1mat M_O *ᵥ fun b ↦ WLim b 2) a ≠ 0)
    (hρ_sp : ∀ a : Fin M_O,
      (C3mat M_O *ᵥ fun b ↦ lxwCorrUpdate M_O dt dx Q WLim FLeftLim FRightLim b 0) a ≠ 0) :
    let QTildeLim := lxwCorrUpdate M_O dt dx Q WLim FLeftLim FRightLim
    Filter.Tendsto
      (fun ε ↦ bgkCorrUpdate M_O dt dx ε Q (W ε) (DeltaM ε) (FLeft ε) (FRight ε))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (fun ℓ m ↦
        if m.val < 3 then QTildeLim ℓ m
        else (C4mat M_O *ᵥ fun a ↦ bgkMaxwellCorrNodes M_O QTildeLim a m) ℓ)) := by
  intro QTildeLim
  have hQT := tendsto_lxwCorrUpdate M_O dt dx Q hW hFL hFR hρ_st hp_st
  have hSHat := tendsto_bgkMaxwellCorrNodes M_O hQT hρ_sp
  have hId0 : Filter.Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id
  have hdt_ne : dt / 2 ≠ 0 := by positivity
  have hc_dm := fun b m ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hDM b) m
  rw [tendsto_pi_nhds]; intro ℓ; rw [tendsto_pi_nhds]; intro m
  by_cases hm : m.val < 3
  · rw [ite_eq_left hm]
    simp_rw [bgkCorrUpdate_lt_three M_O dt dx _ Q _ _ _ _ _ hm]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQT ℓ) m
  · have hm_ge : 3 ≤ m.val := Nat.le_of_not_lt hm
    rw [ite_eq_right hm]
    simp_rw [bgkCorrUpdate_ge_three M_O dt dx _ Q _ _ _ _ _ hm_ge]
    have hden : Filter.Tendsto (fun ε : ℝ ↦ dt / 2 + radauRatio M_O * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (dt / 2)) := by
      simpa using (tendsto_const_nhds.add (hId0.const_mul (radauRatio M_O)))
    have hcoeff1 : Filter.Tendsto (fun ε : ℝ ↦ radauRatio M_O * ε / (dt / 2 + radauRatio M_O * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [Pi.div_def] using (hId0.const_mul (radauRatio M_O)).div hden hdt_ne
    have hcoeff2 : Filter.Tendsto (fun ε : ℝ ↦ (dt / 2) / (dt / 2 + radauRatio M_O * ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa [Pi.div_def, div_self hdt_ne] using
        (tendsto_const_nhds (x := dt / 2)).div hden hdt_ne
    have hR : Filter.Tendsto
        (fun ε ↦ radauRatio M_O * (radauExplicitMat M_O *ᵥ fun b ↦ DeltaM ε b m) ℓ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simp_rw [Matrix.mulVec, dotProduct]
      simpa using (tendsto_finsetSum Finset.univ fun b _ ↦
        (tendsto_const_nhds (x := radauExplicitMat M_O ℓ b)).mul (hc_dm b m)).const_mul
        (radauRatio M_O)
    have hC4 : Filter.Tendsto
        (fun ε ↦ (C4mat M_O *ᵥ fun a ↦
          bgkMaxwellCorrNodes M_O (lxwCorrUpdate M_O dt dx Q (W ε) (FLeft ε) (FRight ε)) a m) ℓ)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((C4mat M_O *ᵥ fun a ↦ bgkMaxwellCorrNodes M_O QTildeLim a m) ℓ)) := by
      simp_rw [Matrix.mulVec, dotProduct]
      exact tendsto_finsetSum Finset.univ fun a _ ↦
        tendsto_const_nhds.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hSHat a) m)
    have hqt := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hQT ℓ) m
    simpa using (hcoeff1.mul hqt).add (hcoeff2.mul (hR.add hC4))

end AsymptoticPreservingLemma

end Papers.arxiv_2111_03709
