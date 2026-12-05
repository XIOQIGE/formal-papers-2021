module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.SingleSIR

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Homogeneous Reduction of the SIR-Flock to a Single SIR System

Formalizes the Section 3.2 homogeneous reduction proposition (`\eqref{C-7}`–`\eqref{C-8}`,
`SIR.tex` lines 590–620) of Ha, Park, and Yang (`arXiv:2110.15539v1`):

- `proposition_3_2_reduction`: when `P.γ = 0`, `P.κ₁ = a / (N - 1)`, `P.b i = b` for all `i`, and
  all particles start at the same initial epidemic vector `W₀ ∈ epidemicSimplex`, every particle's
  epidemic trajectory `W t i` coincides with the classic single-population SIR trajectory
  `Wsingle t` for all `t ≥ 0`.
- `counterexample_sec3_nonzero_gamma`: compiling counterexample demonstrating that `P.γ = 0`
  (printed as `Ψ = 0` in `\eqref{C-7}`) is necessary; when `P.γ > 0`, `a^{ij}(x)` deviates from `1`
  and the reduction fails.

## Main declarations

- `Papers.arxiv_2110_15539.proposition_3_2_reduction`
- `Papers.arxiv_2110_15539.counterexample_sec3_nonzero_gamma`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators

/-- **Section 3.2 Reduction Proposition (`\eqref{C-7}`–`\eqref{C-8}`)**:
Under `\eqref{C-7}` with `γ = 0`, `κ₁ = a / (N - 1)`, and `b i = b` for all `i`, if `Wsingle`
solves the classic SIR ODE `\eqref{B-1}` with initial data `W₀ ∈ epidemicSimplex` and `(W, x)`
solves the SIR-flock `\eqref{A-1}` with identical initial epidemic states `W_i(0) = W₀`, then
`W t i = Wsingle t` for all `t ≥ 0` and all `i ∈ Fin N`. -/
theorem proposition_3_2_reduction {N d : ℕ} (P : FlockInteraction N) {a b : ℝ}
    {W₀ : SIRCompartment} {Wsingle : ℝ → SIRCompartment}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {W : ℝ → Fin N → SIRCompartment}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)}
    (hγ : P.γ = 0) (hκ₁ : P.κ₁ = a / (N - 1 : ℝ)) (hb : ∀ i, P.b i = b)
    (hWs : IsClassicSIRSolution a b W₀ Wsingle)
    (hSol : IsSIRFlockSolution P (fun _ ↦ W₀) x₀ W x) :
    ∀ t ≥ (0 : ℝ), ∀ i : Fin N, W t i = Wsingle t := by
  let toVec : SIRCompartment → EuclideanSpace ℝ (Fin 3) := fun U ↦ WithLp.toLp 2 ![U.S, U.I, U.R]
  let f : (Fin N → EuclideanSpace ℝ (Fin 3)) → (Fin N → EuclideanSpace ℝ (Fin 3)) :=
    fun Y i ↦
      WithLp.toLp 2 ![
        -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y i).ofLp 0 * (Y j).ofLp 1),
        P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y i).ofLp 0 * (Y j).ofLp 1 -
          b * (Y i).ofLp 1,
        b * (Y i).ofLp 1]
  have htoVec_S : ∀ U : SIRCompartment, (toVec U).ofLp 0 = U.S := fun _ ↦ rfl
  have htoVec_I : ∀ U : SIRCompartment, (toVec U).ofLp 1 = U.I := fun _ ↦ rfl
  have htoVec_R : ∀ U : SIRCompartment, (toVec U).ofLp 2 = U.R := fun _ ↦ rfl
  have htoVec_inj : Function.Injective toVec := fun U₁ U₂ heq ↦ by
    have h0 : (toVec U₁).ofLp 0 = (toVec U₂).ofLp 0 := congrArg (fun z ↦ z.ofLp 0) heq
    have h1 : (toVec U₁).ofLp 1 = (toVec U₂).ofLp 1 := congrArg (fun z ↦ z.ofLp 1) heq
    have h2 : (toVec U₁).ofLp 2 = (toVec U₂).ofLp 2 := congrArg (fun z ↦ z.ofLp 2) heq
    rcases U₁ with ⟨s₁, i₁, r₁⟩; rcases U₂ with ⟨s₂, i₂, r₂⟩
    simp only [htoVec_S, htoVec_I, htoVec_R, SIRCompartment.S_mk, SIRCompartment.I_mk,
      SIRCompartment.R_mk] at h0 h1 h2
    simp only [h0, h1, h2]
  let Y₁ : ℝ → Fin N → EuclideanSpace ℝ (Fin 3) := fun t i ↦ toVec (W t i)
  let Y₂ : ℝ → Fin N → EuclideanSpace ℝ (Fin 3) := fun t _ ↦ toVec (Wsingle t)
  have hN1_ne : (N - 1 : ℝ) ≠ 0 := by
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast P.hN
    linarith
  have ha_ij : ∀ (t : ℝ) (i j : Fin N),
      interactionWeight P.L P.γ (x t) i j = if i = j then (0 : ℝ) else 1 := fun t i j ↦ by
    by_cases hij : i = j
    · simp [hij]
    · simp [interactionWeight_def, hij, hγ]
  have hsum_one : ∀ i : Fin N, ∑ j : Fin N, (if i = j then (0 : ℝ) else (1 : ℝ)) = N - 1 := by
    intro i
    calc ∑ j : Fin N, (if i = j then (0 : ℝ) else (1 : ℝ))
        = ∑ j ∈ Finset.univ.erase i, (1 : ℝ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          exact Finset.sum_congr rfl fun j hj ↦ by
            simp only [Finset.mem_erase, ne_eq] at hj
            simp [Ne.symm hj.1]
      _ = ((Finset.univ : Finset (Fin N)).card - 1 : ℕ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), nsmul_eq_mul,
            mul_one]
      _ = N - 1 := by
          rw [Finset.card_univ, Fintype.card_fin]
          have h1 : 1 ≤ N := le_trans (by norm_num) P.hN
          simp [Nat.cast_sub h1]
  have hmap_toVec : Continuous (fun U : SIRCompartment ↦ toVec U) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp <|
      continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd
  have htoVec_hasDeriv : ∀ {g : ℝ → SIRCompartment} {g' : SIRCompartment} {s : ℝ},
      HasDerivAt g g' s → HasDerivAt (fun u ↦ toVec (g u)) (toVec g') s := fun {g g' s} hg ↦ by
    let e : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      { toFun := toVec
        invFun := fun v ↦ (v.ofLp 0, v.ofLp 1, v.ofLp 2)
        map_add' := fun ⟨a₁, b₁, c₁⟩ ⟨a₂, b₂, c₂⟩ ↦ by
          ext k; fin_cases k <;> simp [toVec]
        map_smul' := fun r ⟨a₁, b₁, c₁⟩ ↦ by
          ext k; fin_cases k <;> simp [toVec]
        left_inv := fun ⟨a₁, b₁, c₁⟩ ↦ rfl
        right_inv := fun v ↦ by ext k; fin_cases k <;> rfl
        continuous_toFun := hmap_toVec
        continuous_invFun := by
          have h0 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0 :=
            (continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)
          have h1 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1 :=
            (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
          have h2 : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2 :=
            (continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)
          exact h0.prodMk (h1.prodMk h2) }
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hg
  have hY₁_deriv : ∀ t > (0 : ℝ), HasDerivAt Y₁ (f (Y₁ t)) t := fun t ht ↦ by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have hd := htoVec_hasDeriv (hSol.hasDerivAt_W ht i)
    convert hd using 2
    ext k
    fin_cases k
    · change -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (W t i).S * (W t j).I) =
        (epidemicDeriv P (W t) (x t) i).S
      rw [epidemicDeriv_S]; simp_rw [ha_ij]
    · change P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (W t i).S * (W t j).I -
          b * (W t i).I = (epidemicDeriv P (W t) (x t) i).I
      rw [epidemicDeriv_I]; simp_rw [ha_ij, hb]
    · change b * (W t i).I = (epidemicDeriv P (W t) (x t) i).R
      rw [epidemicDeriv_R, hb]
  have hY₂_deriv : ∀ t > (0 : ℝ), HasDerivAt Y₂ (f (Y₂ t)) t := fun t ht ↦ by
    refine hasDerivAt_pi.2 fun i ↦ ?_
    have hd := htoVec_hasDeriv ((hWs.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht))
    convert hd using 2
    ext k
    have hsum_s : P.κ₁ * ∑ j : Fin N,
        (if i = j then (0 : ℝ) else 1) * (Wsingle t).S * (Wsingle t).I =
        a * (Wsingle t).S * (Wsingle t).I := by
      have hfactor : ∑ j : Fin N,
          (if i = j then (0 : ℝ) else (1 : ℝ)) * (Wsingle t).S * (Wsingle t).I =
          (∑ j : Fin N, (if i = j then (0 : ℝ) else (1 : ℝ))) *
            ((Wsingle t).S * (Wsingle t).I) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
      rw [hfactor, hsum_one i, hκ₁, ← mul_assoc, div_mul_cancel₀ _ hN1_ne]
      ring
    fin_cases k
    · change -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Wsingle t).S * (Wsingle t).I) =
        (classicSIRDeriv a b (Wsingle t)).S
      rw [classicSIRDeriv_S, hsum_s]; ring
    · change P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Wsingle t).S * (Wsingle t).I -
          b * (Wsingle t).I = (classicSIRDeriv a b (Wsingle t)).I
      rw [classicSIRDeriv_I, hsum_s]
    · change b * (Wsingle t).I = (classicSIRDeriv a b (Wsingle t)).R
      rw [classicSIRDeriv_R]
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · intro i; rw [hSol.W_zero, hWs.apply_zero]
  · have hY₁_cont : ContinuousOn Y₁ (Icc 0 t) :=
      continuousOn_pi.2 fun i ↦ hmap_toVec.comp_continuousOn
        ((continuous_apply i).comp_continuousOn (hSol.continuousOn_W.mono Icc_subset_Ici_self))
    have hY₂_cont : ContinuousOn Y₂ (Icc 0 t) :=
      continuousOn_pi.2 fun _ ↦ hmap_toVec.comp_continuousOn
        (hWs.continuousOn.mono Icc_subset_Ici_self)
    obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₁_cont
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hY₂_cont
    let M : ℝ := max (max M₁ M₂) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let L_lip : ℝ := (3 : ℝ) * (P.κ₁ * N * (2 * M) + |b|)
    have hL_lip : ∀ s ∈ Ioo (0 : ℝ) t, ‖f (Y₁ s) - f (Y₂ s)‖ ≤ L_lip * ‖Y₁ s - Y₂ s‖ := by
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) t := Ioo_subset_Icc_self hs
      have hB₁ : ‖Y₁ s‖ ≤ M := (hM₁ s hs').trans ((le_max_left _ _).trans (le_max_left _ _))
      have hB₂ : ‖Y₂ s‖ ≤ M := (hM₂ s hs').trans ((le_max_right _ _).trans (le_max_left _ _))
      have hcomp_bound : ∀ (Z : Fin N → EuclideanSpace ℝ (Fin 3)) (j : Fin N) (k : Fin 3),
          |(Z j).ofLp k| ≤ ‖Z‖ := fun Z j k ↦
        (PiLp.norm_apply_le (Z j) k).trans (norm_le_pi_norm Z j)
      have hflux_diff : ∀ i : Fin N,
          |P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₁ s i).ofLp 0 * (Y₁ s j).ofLp 1 -
            P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₂ s i).ofLp 0 *
              (Y₂ s j).ofLp 1| ≤
          P.κ₁ * N * (2 * M) * ‖Y₁ s - Y₂ s‖ := fun i ↦ by
        have hsum_eq :
            P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₁ s i).ofLp 0 *
                (Y₁ s j).ofLp 1 -
              P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₂ s i).ofLp 0 *
                (Y₂ s j).ofLp 1 =
            P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
              (((Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0) * (Y₁ s j).ofLp 1 +
                (Y₂ s i).ofLp 0 * ((Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
        rw [hsum_eq, abs_mul, abs_of_nonneg P.hκ₁]
        have hterm : ∀ j : Fin N,
            |(if i = j then (0 : ℝ) else (1 : ℝ)) *
              (((Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0) * (Y₁ s j).ofLp 1 +
                (Y₂ s i).ofLp 0 * ((Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1))| ≤
            2 * M * ‖Y₁ s - Y₂ s‖ := fun j ↦ by
          have hw : |(if i = j then (0 : ℝ) else (1 : ℝ))| ≤ 1 := by
            split_ifs <;> norm_num
          have h1 : |(Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0| ≤ ‖Y₁ s - Y₂ s‖ := by
            simpa only [Pi.sub_apply, PiLp.sub_apply] using hcomp_bound (Y₁ s - Y₂ s) i 0
          have h2 : |(Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1| ≤ ‖Y₁ s - Y₂ s‖ := by
            simpa only [Pi.sub_apply, PiLp.sub_apply] using hcomp_bound (Y₁ s - Y₂ s) j 1
          have h3 : |(Y₁ s j).ofLp 1| ≤ M := (hcomp_bound (Y₁ s) j 1).trans hB₁
          have h4 : |(Y₂ s i).ofLp 0| ≤ M := (hcomp_bound (Y₂ s) i 0).trans hB₂
          rw [abs_mul]
          calc |(if i = j then (0 : ℝ) else (1 : ℝ))| *
                |((Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0) * (Y₁ s j).ofLp 1 +
                  (Y₂ s i).ofLp 0 * ((Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1)|
              ≤ 1 * (‖Y₁ s - Y₂ s‖ * M + M * ‖Y₁ s - Y₂ s‖) := by
                refine mul_le_mul hw ((abs_add_le _ _).trans ?_) (abs_nonneg _) zero_le_one
                rw [abs_mul, abs_mul]
                exact add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (norm_nonneg _))
                  (mul_le_mul h4 h2 (abs_nonneg _) (le_trans (abs_nonneg _) h4))
            _ = 2 * M * ‖Y₁ s - Y₂ s‖ := by ring
        calc P.κ₁ * |∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                (((Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0) * (Y₁ s j).ofLp 1 +
                  (Y₂ s i).ofLp 0 * ((Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1))|
            ≤ P.κ₁ * ∑ j : Fin N, |(if i = j then (0 : ℝ) else (1 : ℝ)) *
                (((Y₁ s i).ofLp 0 - (Y₂ s i).ofLp 0) * (Y₁ s j).ofLp 1 +
                  (Y₂ s i).ofLp 0 * ((Y₁ s j).ofLp 1 - (Y₂ s j).ofLp 1))| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) P.hκ₁
          _ ≤ P.κ₁ * ∑ _j : Fin N, (2 * M * ‖Y₁ s - Y₂ s‖) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) P.hκ₁
          _ = P.κ₁ * N * (2 * M) * ‖Y₁ s - Y₂ s‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hL_nonneg : 0 ≤ L_lip * ‖Y₁ s - Y₂ s‖ := by
        dsimp [L_lip]
        exact mul_nonneg (mul_nonneg (by norm_num) (add_nonneg
          (mul_nonneg (mul_nonneg P.hκ₁ (Nat.cast_nonneg _)) (mul_nonneg zero_le_two hM_nn))
          (abs_nonneg _))) (norm_nonneg _)
      rw [pi_norm_le_iff_of_nonneg hL_nonneg]
      intro i
      have hcoord : ∀ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖ ≤
          (P.κ₁ * N * (2 * M) + |b|) * ‖Y₁ s - Y₂ s‖ := fun k ↦ by
        rw [Real.norm_eq_abs, PiLp.sub_apply]
        have hi1 : |(Y₁ s i).ofLp 1 - (Y₂ s i).ofLp 1| ≤ ‖Y₁ s - Y₂ s‖ := by
          simpa only [Pi.sub_apply, PiLp.sub_apply] using hcomp_bound (Y₁ s - Y₂ s) i 1
        fin_cases k
        · dsimp [f]
          have hneg_eq :
              -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₁ s i).ofLp 0 *
                  (Y₁ s j).ofLp 1) -
                -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₂ s i).ofLp 0 *
                  (Y₂ s j).ofLp 1) =
              -(P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₁ s i).ofLp 0 *
                  (Y₁ s j).ofLp 1 -
                P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) * (Y₂ s i).ofLp 0 *
                  (Y₂ s j).ofLp 1) := by ring
          rw [hneg_eq, abs_neg]
          have h0 : 0 ≤ |b| * ‖Y₁ s - Y₂ s‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
          have hle := hflux_diff i
          linarith [h0, hle,
            show (P.κ₁ * N * (2 * M) + |b|) * ‖Y₁ s - Y₂ s‖ =
              P.κ₁ * N * (2 * M) * ‖Y₁ s - Y₂ s‖ + |b| * ‖Y₁ s - Y₂ s‖ by ring]
        · dsimp [f]
          have htri : |P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                (Y₁ s i).ofLp 0 * (Y₁ s j).ofLp 1 - b * (Y₁ s i).ofLp 1 -
              (P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                (Y₂ s i).ofLp 0 * (Y₂ s j).ofLp 1 - b * (Y₂ s i).ofLp 1)| ≤
              |P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                (Y₁ s i).ofLp 0 * (Y₁ s j).ofLp 1 -
               P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                (Y₂ s i).ofLp 0 * (Y₂ s j).ofLp 1| +
              |b * ((Y₁ s i).ofLp 1 - (Y₂ s i).ofLp 1)| := by
            have heq_sub :
                P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                    (Y₁ s i).ofLp 0 * (Y₁ s j).ofLp 1 - b * (Y₁ s i).ofLp 1 -
                  (P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                    (Y₂ s i).ofLp 0 * (Y₂ s j).ofLp 1 - b * (Y₂ s i).ofLp 1) =
                (P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                    (Y₁ s i).ofLp 0 * (Y₁ s j).ofLp 1 -
                  P.κ₁ * ∑ j : Fin N, (if i = j then (0 : ℝ) else 1) *
                    (Y₂ s i).ofLp 0 * (Y₂ s j).ofLp 1) +
                  -(b * ((Y₁ s i).ofLp 1 - (Y₂ s i).ofLp 1)) := by ring
            rw [heq_sub]
            exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          calc _ ≤ P.κ₁ * N * (2 * M) * ‖Y₁ s - Y₂ s‖ + |b| * ‖Y₁ s - Y₂ s‖ :=
                htri.trans (add_le_add (hflux_diff i)
                  (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hi1 (abs_nonneg _)))
            _ = (P.κ₁ * N * (2 * M) + |b|) * ‖Y₁ s - Y₂ s‖ := by ring
        · dsimp [f]
          rw [show b * (Y₁ s i).ofLp 1 - b * (Y₂ s i).ofLp 1 =
              b * ((Y₁ s i).ofLp 1 - (Y₂ s i).ofLp 1) by ring, abs_mul]
          have h0 : 0 ≤ P.κ₁ * (N : ℝ) * (2 * M) * ‖Y₁ s - Y₂ s‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg P.hκ₁ (Nat.cast_nonneg _))
              (mul_nonneg zero_le_two hM_nn)) (norm_nonneg _)
          calc |b| * |(Y₁ s i).ofLp 1 - (Y₂ s i).ofLp 1|
              ≤ |b| * ‖Y₁ s - Y₂ s‖ := mul_le_mul_of_nonneg_left hi1 (abs_nonneg _)
            _ ≤ (P.κ₁ * N * (2 * M) + |b|) * ‖Y₁ s - Y₂ s‖ := by linarith
      have hvec : ‖f (Y₁ s) i - f (Y₂ s) i‖ ≤ ∑ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖ := by
        rw [EuclideanSpace.norm_eq]
        calc Real.sqrt (∑ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖ ^ 2)
            ≤ Real.sqrt ((∑ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖) ^ 2) :=
              Real.sqrt_le_sqrt (Finset.sum_sq_le_sq_sum_of_nonneg fun k _ ↦ norm_nonneg _)
          _ = ∑ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖ :=
              Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      calc ‖(f (Y₁ s) - f (Y₂ s)) i‖
          = ‖f (Y₁ s) i - f (Y₂ s) i‖ := by rfl
        _ ≤ ∑ k : Fin 3, ‖(f (Y₁ s) i - f (Y₂ s) i).ofLp k‖ := hvec
        _ ≤ ∑ _k : Fin 3, (P.κ₁ * N * (2 * M) + |b|) * ‖Y₁ s - Y₂ s‖ :=
            Finset.sum_le_sum fun k _ ↦ hcoord k
        _ = L_lip * ‖Y₁ s - Y₂ s‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [L_lip]; ring
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_deriv_le (f := fun s ↦ Y₁ s - Y₂ s)
      (f' := fun s ↦ f (Y₁ s) - f (Y₂ s)) (t₀ := 0) (δ := 0) (K := L_lip) (ε := 0)
      ⟨le_rfl, ht_pos.le⟩ (hY₁_cont.sub hY₂_cont)
      (fun s hs ↦ (hY₁_deriv s hs.1).sub (hY₂_deriv s hs.1))
      (by
        have h0 : Y₁ 0 - Y₂ 0 = 0 := by
          ext i k; simp [Y₁, Y₂, hSol.W_zero, hWs.apply_zero]
        rw [h0, norm_zero])
      (fun s hs ↦ by simpa only [add_zero] using hL_lip s hs) t ⟨ht_pos.le, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hgr
    have heqY : Y₁ t = Y₂ t := sub_eq_zero.mp (norm_le_zero_iff.mp hgr)
    intro i
    exact htoVec_inj (congrFun heqY i)

private lemma nonneg_of_clamp_zero {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0)
    (hf_zero : ∀ s > (0 : ℝ), f s < 0 → HasDerivAt f 0 s) : ∀ t ≥ (0 : ℝ), 0 ≤ f t := by
  intro t ht
  by_contra! hneg
  let A := {s ∈ Icc (0 : ℝ) t | 0 ≤ f s}
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hf0⟩
  have hAbdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
  let t_star := sSup A
  have ht_star_mem : t_star ∈ Icc 0 t :=
    ⟨le_csSup hAbdd ⟨⟨le_rfl, ht⟩, hf0⟩, csSup_le hAne fun _ hs ↦ hs.1.2⟩
  have hft_star : 0 ≤ f t_star := by
    by_contra! hlt
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (-(f t_star) / 2)
        (by linarith)
    obtain ⟨s, ⟨hs_icc, hfs_nn⟩, hs_gt⟩ :=
      exists_lt_of_lt_csSup hAne (show t_star - δ < t_star by linarith)
    have hs_le : s ≤ t_star := le_csSup hAbdd ⟨hs_icc, hfs_nn⟩
    have hdist : dist s t_star < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hclose := hball hs_icc.1 hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have ht_star_lt : t_star < t := lt_of_le_of_ne ht_star_mem.2 fun heq ↦ by
    rw [heq] at hft_star; linarith
  have hneg_on : ∀ s ∈ Ioo t_star t, f s < 0 := fun s hs ↦ by
    by_contra! hnn
    linarith [le_csSup hAbdd ⟨⟨ht_star_mem.1.trans hs.1.le, hs.2.le⟩, hnn⟩, hs.1]
  have hft_star_eq : f t_star = 0 := by
    refine le_antisymm ?_ hft_star
    by_contra! hpos_f
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (f t_star / 2)
        (by linarith)
    let s₁ := min (t_star + δ / 2) ((t_star + t) / 2)
    have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
    have hs₁_dist : dist s₁ t_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₁_mem.1.le)]
      exact (sub_le_sub_right (min_le_left _ _) _).trans_lt (by linarith)
    have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith [hneg_on s₁ hs₁_mem]
  have hconst_oo : ∀ x y, x ∈ Ioo t_star t → y ∈ Ioo t_star t → f x = f y := fun x y hx hy ↦ by
    refine (convex_Ioo t_star t).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) ?_ ?_ hx hy
    · intro s hs
      exact (hf_zero s (ht_star_mem.1.trans_lt hs.1)
        (hneg_on s hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hds := hf_zero s (ht_star_mem.1.trans_lt hs.1) (hneg_on s hs)
      rw [ContinuousLinearMap.ext_iff]
      intro v
      rw [hds.hasDerivWithinAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hs),
        ContinuousLinearMap.toSpanSingleton_apply, smul_zero, zero_apply]
  have hmid_mem : (t_star + t) / 2 ∈ Ioo t_star t := ⟨by linarith, by linarith⟩
  let c_val : ℝ := f ((t_star + t) / 2)
  have hval_oo : ∀ s ∈ Ioo t_star t, f s = c_val := fun s hs ↦ hconst_oo s _ hs hmid_mem
  have hc_eq_tstar : c_val = f t_star := by
    by_contra! hne
    obtain ⟨δ, _, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont t_star ht_star_mem.1) (|c_val - f t_star| / 2)
        (half_pos (abs_sub_pos.mpr hne))
    let s₁ := min (t_star + δ / 2) ((t_star + t) / 2)
    have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨lt_min (by linarith) (by linarith),
      (min_le_right _ _).trans_lt (by linarith)⟩
    have hs₁_dist : dist s₁ t_star < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hs₁_mem.1.le)]
      exact (sub_le_sub_right (min_le_left _ _) _).trans_lt (by linarith)
    have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
    rw [Real.dist_eq, hval_oo s₁ hs₁_mem] at hclose
    linarith [abs_lt.mp hclose]
  have hc_eq_t : c_val = f t := by
    by_contra! hne
    obtain ⟨δ, _, hball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont t ht) (|c_val - f t| / 2)
        (half_pos (abs_sub_pos.mpr hne))
    let s₁ := max (t - δ / 2) ((t_star + t) / 2)
    have hs₁_mem : s₁ ∈ Ioo t_star t := ⟨(by linarith : t_star < (t_star + t) / 2).trans_le
      (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
    have hs₁_dist : dist s₁ t < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs₁_mem.2), neg_sub]
      have h1 : t - δ / 2 ≤ s₁ := le_max_left _ _
      linarith
    have hclose := hball (ht_star_mem.1.trans hs₁_mem.1.le) hs₁_dist
    rw [Real.dist_eq, hval_oo s₁ hs₁_mem] at hclose
    linarith [abs_lt.mp hclose]
  linarith

private noncomputable def clamp01 (r : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ)

private noncomputable def clampSIRVec (c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(c * clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1)),
    c * clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) - clamp01 (u.ofLp 1), clamp01 (u.ofLp 1)]

private lemma clamp_ode_lip (c : ℝ) (hc : 0 ≤ c) :
    ∀ t ∈ Ici (0 : ℝ), ∀ u v : EuclideanSpace ℝ (Fin 3),
      ‖clampSIRVec c u - clampSIRVec c v‖ ≤ (3 * (2 * c + 1)) * ‖u - v‖ := fun _ _ u v ↦ by
  have hclamp_lip : LipschitzWith 1 clamp01 :=
    LipschitzWith.projIcc (a := (0 : ℝ)) (b := 1) zero_le_one
  have hclamp_bnd : ∀ r : ℝ, clamp01 r ∈ Icc (0 : ℝ) 1 :=
    fun r ↦ (Set.projIcc 0 1 zero_le_one r).2
  have hu0 : |clamp01 (u.ofLp 0)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hclamp_bnd (u.ofLp 0)).1], (hclamp_bnd (u.ofLp 0)).2⟩
  have hv1 : |clamp01 (v.ofLp 1)| ≤ 1 :=
    abs_le.2 ⟨by linarith [(hclamp_bnd (v.ofLp 1)).1], (hclamp_bnd (v.ofLp 1)).2⟩
  have hd0 : |clamp01 (u.ofLp 0) - clamp01 (v.ofLp 0)| ≤ ‖u - v‖ := by
    have h1 : dist (clamp01 (u.ofLp 0)) (clamp01 (v.ofLp 0)) ≤ 1 * dist (u.ofLp 0) (v.ofLp 0) :=
      hclamp_lip.dist_le_mul _ _
    rw [Real.dist_eq, Real.dist_eq, one_mul] at h1
    exact h1.trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 0)
  have hd1 : |clamp01 (u.ofLp 1) - clamp01 (v.ofLp 1)| ≤ ‖u - v‖ := by
    have h1 : dist (clamp01 (u.ofLp 1)) (clamp01 (v.ofLp 1)) ≤ 1 * dist (u.ofLp 1) (v.ofLp 1) :=
      hclamp_lip.dist_le_mul _ _
    rw [Real.dist_eq, Real.dist_eq, one_mul] at h1
    exact h1.trans (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (u - v) 1)
  have hprod : |clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) -
      clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1)| ≤ 2 * ‖u - v‖ := by
    have heq_p : clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) -
        clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1) =
        (clamp01 (u.ofLp 0) - clamp01 (v.ofLp 0)) * clamp01 (v.ofLp 1) +
          clamp01 (u.ofLp 0) * (clamp01 (u.ofLp 1) - clamp01 (v.ofLp 1)) := by ring
    rw [heq_p]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |clamp01 (u.ofLp 0) - clamp01 (v.ofLp 0)| * |clamp01 (v.ofLp 1)| +
          |clamp01 (u.ofLp 0)| * |clamp01 (u.ofLp 1) - clamp01 (v.ofLp 1)|
        ≤ ‖u - v‖ * 1 + 1 * ‖u - v‖ :=
          add_le_add (mul_le_mul hd0 hv1 (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul hu0 hd1 (abs_nonneg _) zero_le_one)
      _ = 2 * ‖u - v‖ := by ring
  let diff := clampSIRVec c u - clampSIRVec c v
  have hvec : ‖diff‖ ≤ ∑ k : Fin 3, ‖diff.ofLp k‖ := by
    rw [EuclideanSpace.norm_eq]
    exact (Real.sqrt_le_sqrt
      (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  refine hvec.trans ?_
  have hc0 : ‖diff.ofLp 0‖ ≤ (2 * c + 1) * ‖u - v‖ := by
    rw [Real.norm_eq_abs]
    dsimp [diff, clampSIRVec]
    rw [show -(c * clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1)) -
        (-(c * clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1))) =
        -(c * (clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) -
          clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1))) by ring,
      abs_neg, abs_mul, abs_of_nonneg hc]
    exact (mul_le_mul_of_nonneg_left hprod hc).trans (by nlinarith [norm_nonneg (u - v)])
  have hc1 : ‖diff.ofLp 1‖ ≤ (2 * c + 1) * ‖u - v‖ := by
    rw [Real.norm_eq_abs]
    dsimp [diff, clampSIRVec]
    rw [show c * clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) - clamp01 (u.ofLp 1) -
        (c * clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1) - clamp01 (v.ofLp 1)) =
        c * (clamp01 (u.ofLp 0) * clamp01 (u.ofLp 1) - clamp01 (v.ofLp 0) * clamp01 (v.ofLp 1)) -
          (clamp01 (u.ofLp 1) - clamp01 (v.ofLp 1)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc]
    exact (add_le_add (mul_le_mul_of_nonneg_left hprod hc) hd1).trans
      (by linarith [show (2 * c + 1) * ‖u - v‖ = c * (2 * ‖u - v‖) + ‖u - v‖ by ring])
  have hc2 : ‖diff.ofLp 2‖ ≤ (2 * c + 1) * ‖u - v‖ := by
    rw [Real.norm_eq_abs]
    dsimp [diff, clampSIRVec]
    exact hd1.trans (by nlinarith [norm_nonneg (u - v)])
  calc ∑ k : Fin 3, ‖diff.ofLp k‖
      = ‖diff.ofLp 0‖ + ‖diff.ofLp 1‖ + ‖diff.ofLp 2‖ := by
        simp [Fin.sum_univ_three, add_assoc]
    _ ≤ (2 * c + 1) * ‖u - v‖ + (2 * c + 1) * ‖u - v‖ + (2 * c + 1) * ‖u - v‖ := by linarith
    _ = (3 * (2 * c + 1)) * ‖u - v‖ := by ring

private noncomputable def sirLinearEquiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] SIRCompartment where
  toFun v := (v.ofLp 0, v.ofLp 1, v.ofLp 2)
  invFun U := WithLp.toLp 2 ![U.S, U.I, U.R]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext k; fin_cases k <;> rfl
  right_inv := fun ⟨_, _, _⟩ ↦ rfl
  continuous_toFun :=
    ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
      (((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)).prodMk
        ((continuous_apply 2).comp (PiLp.continuous_ofLp 2 _)))
  continuous_invFun :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp <|
      continuous_pi fun k ↦ by
        fin_cases k
        · exact continuous_fst
        · exact continuous_fst.comp continuous_snd
        · exact continuous_snd.comp continuous_snd

private lemma exists_single_sir_const_rate (c : ℝ) (hc : 0 ≤ c) :
    ∃ w : ℝ → SIRCompartment,
      w 0 = (1 / 2, 1 / 2, 0) ∧ ContinuousOn w (Ici 0) ∧
      ∀ t ≥ (0 : ℝ), HasDerivWithinAt w
        (-c * (w t).S * (w t).I, c * (w t).S * (w t).I - (w t).I, (w t).I) (Ici 0) t := by
  let W₀ : SIRCompartment := (1 / 2, 1 / 2, 0)
  have hclamp_bnd : ∀ r : ℝ, clamp01 r ∈ Icc (0 : ℝ) 1 :=
    fun r ↦ (Set.projIcc 0 1 zero_le_one r).2
  obtain ⟨V, hV⟩ := ODE.existsUnique_isGlobalODESolutionIci (L := fun _ ↦ 3 * (2 * c + 1))
    (f := fun _ ↦ clampSIRVec c)
    continuousOn_const (fun _ ↦ continuousOn_const) (clamp_ode_lip c hc) (sirLinearEquiv.symm W₀)
  let w : ℝ → SIRCompartment := fun t ↦ sirLinearEquiv (V t)
  have hfrom_deriv : ∀ {t : ℝ} {dV : EuclideanSpace ℝ (Fin 3)},
      HasDerivWithinAt V dV (Ici 0) t → HasDerivWithinAt w (sirLinearEquiv dV) (Ici 0) t :=
    fun hd ↦ sirLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _ hd
  have hw_cont : ContinuousOn w (Ici 0) :=
    sirLinearEquiv.continuous.comp_continuousOn hV.1.continuousOn
  have hw0 : w 0 = W₀ := by
    change sirLinearEquiv (V 0) = W₀
    rw [hV.1.apply_zero, sirLinearEquiv.apply_symm_apply]
  have hS_cont : ContinuousOn (fun s ↦ (w s).S) (Ici 0) := continuous_fst.comp_continuousOn hw_cont
  have hI_cont : ContinuousOn (fun s ↦ (w s).I) (Ici 0) :=
    (continuous_fst.comp continuous_snd).comp_continuousOn hw_cont
  have hR_cont : ContinuousOn (fun s ↦ (w s).R) (Ici 0) :=
    (continuous_snd.comp continuous_snd).comp_continuousOn hw_cont
  have hderiv_w : ∀ s > (0 : ℝ), HasDerivAt w (sirLinearEquiv (clampSIRVec c (V s))) s :=
    fun s hs ↦ (hfrom_deriv (hV.1.hasDerivWithinAt hs.le)).hasDerivAt (Ici_mem_nhds hs)
  have hSIR_apply : ∀ u : EuclideanSpace ℝ (Fin 3),
      sirLinearEquiv (clampSIRVec c u) =
        (-(c * clamp01 (sirLinearEquiv u).S * clamp01 (sirLinearEquiv u).I),
          c * clamp01 (sirLinearEquiv u).S * clamp01 (sirLinearEquiv u).I -
            clamp01 (sirLinearEquiv u).I,
          clamp01 (sirLinearEquiv u).I) := fun _ ↦ rfl
  have hderiv_S : ∀ s > (0 : ℝ),
      HasDerivAt (fun u ↦ (w u).S) (-(c * clamp01 (w s).S * clamp01 (w s).I)) s := fun s hs ↦ by
    have hd := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s (hderiv_w s hs)
    rwa [hSIR_apply] at hd
  have hderiv_I : ∀ s > (0 : ℝ),
      HasDerivAt (fun u ↦ (w u).I) (c * clamp01 (w s).S * clamp01 (w s).I - clamp01 (w s).I) s :=
    fun s hs ↦ by
      have hd := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s (hderiv_w s hs)
      rwa [hSIR_apply] at hd
  have hderiv_R : ∀ s > (0 : ℝ),
      HasDerivAt (fun u ↦ (w u).R) (clamp01 (w s).I) s := fun s hs ↦ by
    have hd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s (hderiv_w s hs)
    rwa [hSIR_apply] at hd
  have hw_sum : ∀ t ≥ (0 : ℝ), (w t).S + (w t).I + (w t).R = 1 := fun t ht ↦ by
    have hderiv : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun u ↦ (w u).S + (w u).I + (w u).R) 0 (Ici 0) s := fun s hs ↦ by
      have hdw := hfrom_deriv (hV.1.hasDerivWithinAt hs)
      rw [hSIR_apply] at hdw
      have hds := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt s hdw
      have hdi := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s hdw
      have hdr := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt s hdw
      refine ((hds.add hdi).add hdr).congr_deriv ?_
      change -(c * clamp01 (w s).S * clamp01 (w s).I) +
          (c * clamp01 (w s).S * clamp01 (w s).I - clamp01 (w s).I) + clamp01 (w s).I = 0
      ring
    have hdiff : DifferentiableOn ℝ (fun u ↦ (w u).S + (w u).I + (w u).R) (Ici 0) :=
      fun s hs ↦ (hderiv s hs).differentiableWithinAt
    have hfd : ∀ s ∈ Ici (0 : ℝ),
        fderivWithin ℝ (fun u ↦ (w u).S + (w u).I + (w u).R) (Ici 0) s = 0 := fun s hs ↦ by
      rw [ContinuousLinearMap.ext_iff]
      intro v
      rw [(hderiv s hs).hasFDerivWithinAt.fderivWithin ((uniqueDiffOn_Ici (0 : ℝ)) s hs),
        ContinuousLinearMap.toSpanSingleton_apply, smul_zero, zero_apply]
    rw [(convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hdiff hfd ht le_rfl, hw0]
    norm_num [W₀]
  have hS_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).S :=
    nonneg_of_clamp_zero hS_cont (by rw [hw0]; norm_num [W₀])
      fun s hs hsneg ↦ by
        have hc0 : clamp01 (w s).S = 0 := by
          dsimp [clamp01]; rw [Set.projIcc_of_le_left zero_le_one hsneg.le]
        have hd := hderiv_S s hs
        rwa [hc0, mul_zero, zero_mul, neg_zero] at hd
  have hI_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).I :=
    nonneg_of_clamp_zero hI_cont (by rw [hw0]; norm_num [W₀])
      fun s hs hsneg ↦ by
        have hc0 : clamp01 (w s).I = 0 := by
          dsimp [clamp01]; rw [Set.projIcc_of_le_left zero_le_one hsneg.le]
        have hd := hderiv_I s hs
        rwa [hc0, mul_zero, sub_zero] at hd
  have hR_nn : ∀ t ≥ (0 : ℝ), 0 ≤ (w t).R := fun t ht ↦ by
    have hmono : MonotoneOn (fun s ↦ (w s).R) (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hR_cont
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hderiv_R s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hderiv_R s hs).deriv]
          exact (hclamp_bnd (w s).I).1)
    have h0 : 0 ≤ (w 0).R := by rw [hw0]
    exact h0.trans (hmono le_rfl ht ht)
  have hw_Icc : ∀ t ≥ (0 : ℝ), (w t).S ∈ Icc 0 1 ∧ (w t).I ∈ Icc 0 1 := fun t ht ↦ by
    have hs := hS_nn t ht
    have hi := hI_nn t ht
    have hr := hR_nn t ht
    have hsum := hw_sum t ht
    exact ⟨⟨hs, by linarith⟩, ⟨hi, by linarith⟩⟩
  refine ⟨w, hw0, hw_cont, fun t ht ↦ ?_⟩
  have hcs : clamp01 (w t).S = (w t).S := by
    dsimp [clamp01]
    rw [Set.projIcc_of_mem zero_le_one (hw_Icc t ht).1]
  have hci : clamp01 (w t).I = (w t).I := by
    dsimp [clamp01]
    rw [Set.projIcc_of_mem zero_le_one (hw_Icc t ht).2]
  have hhd := hfrom_deriv (hV.1.hasDerivWithinAt ht)
  rw [hSIR_apply] at hhd
  convert hhd using 1
  change (-c * (w t).S * (w t).I, c * (w t).S * (w t).I - (w t).I, (w t).I) =
    (-(c * clamp01 (w t).S * clamp01 (w t).I),
      c * clamp01 (w t).S * clamp01 (w t).I - clamp01 (w t).I,
      clamp01 (w t).I)
  rw [hcs, hci]; ring_nf

/-- **Counterexample to `\eqref{C-7}` without `γ = 0`**: on `N = 2, d = 1` with `γ = 1, L = 1`,
`a = 1, b = 1`, `κ₁ = 1`, `κ₂ = κ₃ = 0`, constant spatial positions `x₀ = (0, 1)`, and
`W₀ = (1/2, 1/2, 0)`, global ODE solutions exist yet `a^{01}(0) = 1 / 2 ≠ 1` makes the initial
susceptible derivatives distinct, so `W t i ≠ Wsingle t`. -/
theorem counterexample_sec3_nonzero_gamma :
    ∃ (P : FlockInteraction 2) (a b : ℝ) (W₀ : SIRCompartment) (Wsingle : ℝ → SIRCompartment)
      (x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1)) (W : ℝ → Fin 2 → SIRCompartment)
      (x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      0 < P.γ ∧ P.κ₁ = a / ((2 : ℕ) - 1 : ℝ) ∧ (∀ i, P.b i = b) ∧
      IsClassicSIRSolution a b W₀ Wsingle ∧
      IsSIRFlockSolution P (fun _ ↦ W₀) x₀ W x ∧
      ¬ (∀ t ≥ (0 : ℝ), ∀ i : Fin 2, W t i = Wsingle t) := by
  let P : FlockInteraction 2 :=
    { hN := le_rfl
      α := 1
      β := 2
      hα := le_rfl
      hαβ := one_lt_two
      L := 1
      hL := one_pos
      γ := 1
      hγ := zero_le_one
      ε_a := 1
      hε_a := one_pos
      ε_r := 1
      hε_r := one_pos
      κ₁ := 1
      hκ₁ := zero_le_one
      κ₂ := 0
      hκ₂ := le_rfl
      κ₃ := 0
      hκ₃ := le_rfl
      b := fun _ ↦ 1
      hb := fun _ ↦ one_pos }
  let W₀ : SIRCompartment := (1 / 2, 1 / 2, 0)
  have hW₀_mem : W₀ ∈ epidemicSimplex := mem_epidemicSimplex_of_nonneg (by norm_num [W₀])
    (by norm_num [W₀]) (by norm_num [W₀]) (by norm_num [W₀])
  let x₀ : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  let x : ℝ → Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ x₀
  obtain ⟨Wsingle, hWs0, hWs_cont, hWs_deriv⟩ := exists_single_sir_const_rate 1 zero_le_one
  obtain ⟨w_flock, hwf0, hwf_cont, hwf_deriv⟩ := exists_single_sir_const_rate (1 / 2) (by norm_num)
  let W : ℝ → Fin 2 → SIRCompartment := fun t _ ↦ w_flock t
  have hWs_sol : IsClassicSIRSolution 1 1 W₀ Wsingle :=
    isClassicSIRSolution_iff.2 ⟨one_pos, one_pos, hW₀_mem, hWs_cont, hWs0, fun t ht ↦ by
      have h := hWs_deriv t ht
      convert h using 1
      simp only [classicSIRDeriv_def]
      ring_nf⟩
  have hdist01 : ‖x₀ 0 - x₀ 1‖ = 1 := by
    have hdiff : x₀ 0 - x₀ 1 = WithLp.toLp 2 ![-1] := by
      ext k; fin_cases k; simp [x₀]
    rw [hdiff, EuclideanSpace.norm_eq]
    simp
  have hx_noncoll : ∀ t ≥ (0 : ℝ), IsNoncollisional (x t) := fun _ _ ↦
    isNoncollisional_iff.2 fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
      · intro h
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h
        simp [x, x₀] at h0
      · intro h
        have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z.ofLp 0) h
        simp [x, x₀] at h0
  have ha01 : interactionWeight P.L P.γ x₀ 0 1 = 1 / 2 := by
    rw [interactionWeight_of_ne P.hL P.γ x₀ (by decide : (0 : Fin 2) ≠ 1)]
    simp [P, hdist01]; norm_num
  have ha10 : interactionWeight P.L P.γ x₀ 1 0 = 1 / 2 := by
    rw [interactionWeight_comm, ha01]
  have hSol : IsSIRFlockSolution P (fun _ ↦ W₀) x₀ W x := by
    refine isSIRFlockSolution_iff.2
      ⟨fun _ ↦ hW₀_mem, hx_noncoll, continuousOn_pi.2 fun _ ↦ hwf_cont, continuousOn_const,
      funext fun _ ↦ hwf0, rfl, fun t ht i ↦ ?_, fun t ht i ↦ ?_⟩
    · have hsum_w : ∑ j : Fin 2,
          interactionWeight P.L P.γ (x t) i j * (w_flock t).S * (w_flock t).I =
          (1 / 2 : ℝ) * (w_flock t).S * (w_flock t).I := by
        fin_cases i
        · simp [Fin.sum_univ_two, x, ha01]
        · simp [Fin.sum_univ_two, x, ha10]
      convert hwf_deriv t ht using 1
      rw [epidemicDeriv_def]
      simp only [P, W, hsum_w]
      ring_nf
    · have h0 : posDeriv P (W t) (x t) i = 0 := by simp [posDeriv_def, P]
      rw [h0]
      exact hasDerivWithinAt_const t (Ici 0) (x₀ i)
  refine ⟨P, 1, 1, W₀, Wsingle, x₀, W, x, one_pos, by norm_num [P], fun _ ↦ rfl, hWs_sol, hSol, ?_⟩
  intro hEq
  have hW_S_deriv : HasDerivWithinAt (fun t ↦ (W t 0).S)
      (-(1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ)) (Ici 0) 0 := by
    have hd := hSol.hasDerivWithinAt_S (t := 0) le_rfl 0
    have hsum0 : ∑ j : Fin 2, interactionWeight P.L P.γ (x 0) 0 j * (W 0 0).S * (W 0 j).I =
        (1 / 2 : ℝ) * (1 / 2) * (1 / 2) := by
      simp [Fin.sum_univ_two, x, ha01, W, hwf0]
    have heq_rhs :
        -(P.κ₁ * ∑ j : Fin 2, interactionWeight P.L P.γ (x 0) 0 j * (W 0 0).S * (W 0 j).I) =
        -(1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
      simp [P, hsum0]
    rwa [heq_rhs] at hd
  have hWs_S_deriv : HasDerivWithinAt (fun t ↦ (Wsingle t).S)
      (-(1 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ)) (Ici 0) 0 := by
    have hd := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt 0
      (hWs_sol.hasDerivWithinAt le_rfl)
    change HasDerivWithinAt (fun t ↦ (Wsingle t).S) (classicSIRDeriv 1 1 (Wsingle 0)).S
      (Ici 0) 0 at hd
    have heq_rhs : (classicSIRDeriv 1 1 (Wsingle 0)).S =
        -(1 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
      rw [hWs_sol.apply_zero, classicSIRDeriv_S]
    rwa [heq_rhs] at hd
  have hW_S_eq : HasDerivWithinAt (fun t ↦ (W t 0).S)
      (-(1 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ)) (Ici 0) 0 :=
    hWs_S_deriv.congr (fun t ht ↦ congrArg SIRCompartment.S (hEq t ht 0))
      (congrArg SIRCompartment.S (hEq 0 le_rfl 0))
  have hud0 := (uniqueDiffOn_Ici (0 : ℝ)) 0 le_rfl
  have hderiv_eq : -(1 / 2 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) =
      -(1 : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) := by
    rw [← hW_S_deriv.derivWithin hud0, ← hW_S_eq.derivWithin hud0]
  norm_num at hderiv_eq

end Papers.arxiv_2110_15539
