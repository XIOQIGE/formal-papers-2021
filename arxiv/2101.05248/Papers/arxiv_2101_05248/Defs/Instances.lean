module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2101_05248.Defs.Transformed

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Concrete Instantiations of Hidden Convex-Concave and Bilinear Games

Non-degenerate instances of `HiddenGame` and `HiddenBilinearGame`, together
with verified complete gradient flows, attainable ranges, reparametrization
formulas, von Neumann equilibria, and safety conditions:

* **Identity / Non-Hidden Game**: `coordZero`,
  `evalHiddenGame`, `isSafeInit_evalHiddenGame`.
* **Sigmoid-Hidden Game**: `sigmoidCoord`,
  `gradFlowRange_sigmoidCoord`, `reparamMap_sigmoidCoord`,
  `sigmoidHiddenGame`, `isSafeInit_sigmoidHiddenGame`.
* **1D Regularized WGAN**: `wganF`, `wganG`,
  `wganL`, `wganHiddenGame`,
  `isStrictlyConvexConcave_wganL`,
  `zero_mem_vonNeumannSolutions_wganL`,
  `not_isSafeInit_wganHiddenGame_zero`,
  `isSafeInit_wganHiddenGame_of_ne_zero`.
* **Rock-Paper-Scissors Hidden Bilinear Game**: `rpsMatrix`,
  `barycenterVec`, `barycenterVec_mem_vonNeumannSolutions_rps`,
  `rpsHiddenBilinearGame`,
  `isSafeInit_sigmoid_rps`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* `contents/preliminaries.tex`, `appendix/convex.tex`:
  `evalHiddenGame`, `sigmoidHiddenGame`.
* `contents/insights.tex`: `wganHiddenGame`.
* Appendix D.3 (`appendix/RockPaperScissor.tex`):
  `rpsMatrix`, `rpsHiddenBilinearGame`.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal

namespace Papers.arxiv_2101_05248

private lemma hasGradientAt_single_coord {d : ℕ} (i : Fin d) {φ : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {φ' : ℝ} (hφ : HasDerivAt φ φ' (x i)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ φ (y i))
      (EuclideanSpace.single i φ') x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).toContinuousLinearMap x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).hasFDerivAt
  have hcomp := hφ.hasFDerivAt.comp x hp
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i v) * φ' = φ' * v i
  rw [PiLp.proj_apply, mul_comm]

/-! ### 1. Non-Hidden (Identity) Game -/

section EvalGame

/-- Coordinate projection `x ↦ x 0` on `EuclideanSpace ℝ (Fin 1)`. -/
def coordZero (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0

/-- Defining equality for `coordZero`. -/
theorem coordZero_def (x : EuclideanSpace ℝ (Fin 1)) : coordZero x = x 0 :=
  rfl

@[simp, grind =]
theorem coordZero_apply (x : EuclideanSpace ℝ (Fin 1)) : coordZero x = x 0 :=
  rfl

/-- `coordZero` is `C^n` for every order `n`. -/
theorem contDiff_coordZero {n : WithTop ℕ∞} : ContDiff ℝ n coordZero :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff

/-- Gradient of `coordZero` is identically `EuclideanSpace.single 0 1`. -/
@[simp, grind =]
theorem gradient_coordZero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient coordZero x = EuclideanSpace.single 0 1 :=
  (hasGradientAt_single_coord 0 (hasDerivAt_id' (x 0))).gradient

/-- `coordZero` has a complete gradient flow. -/
theorem hasCompleteGradFlow_coordZero : HasCompleteGradFlow coordZero := by
  refine hasCompleteGradFlow_of_lipschitzGrad (K := 0) ?_
  have heq : gradient coordZero = fun _ ↦ EuclideanSpace.single 0 1 :=
    funext gradient_coordZero
  rw [heq]
  exact LipschitzWith.const _

/-- Explicit formula for the gradient flow of `coordZero`. -/
theorem gradFlow_coordZero (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    gradFlow coordZero hasCompleteGradFlow_coordZero x₀ t =
      x₀ + EuclideanSpace.single 0 t := by
  refine (gradFlow_eq_of_hasDerivAt contDiff_coordZero hasCompleteGradFlow_coordZero
    (γ := fun s ↦ x₀ + EuclideanSpace.single 0 s) (by simp) (fun s ↦ ?_) t).symm
  rw [gradient_coordZero]
  have hs : HasDerivAt (fun u : ℝ ↦ EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) u)
      (EuclideanSpace.single 0 (1 : ℝ)) s := by
    have hclm : HasDerivAt (fun u : ℝ ↦ u • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)
        ((1 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) s :=
      (hasDerivAt_id' s).smul_const _
    have heq : (fun u : ℝ ↦ u • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1) =
        fun u : ℝ ↦ EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) u := by
      funext u
      ext k
      fin_cases k
      simp
    rw [heq, one_smul] at hclm
    exact hclm
  exact hs.const_add x₀

/-- Attainable range of `coordZero` from any `x₀` is all of `ℝ`. -/
@[simp, grind =]
theorem gradFlowRange_coordZero (x₀ : EuclideanSpace ℝ (Fin 1)) :
    gradFlowRange coordZero hasCompleteGradFlow_coordZero x₀ = Set.univ := by
  ext z
  simp only [mem_gradFlowRange_iff, Set.mem_univ, iff_true]
  refine ⟨z - x₀ 0, ?_⟩
  rw [gradFlow_coordZero, coordZero_apply, PiLp.add_apply, PiLp.single_eq_same]
  ring

/-- Explicit formula for `reparamMap coordZero`. -/
@[simp, grind =]
theorem reparamMap_coordZero (x₀ : EuclideanSpace ℝ (Fin 1)) (z : ℝ) :
    reparamMap coordZero hasCompleteGradFlow_coordZero x₀ z = EuclideanSpace.single 0 z := by
  have hev := eval_reparamMap coordZero hasCompleteGradFlow_coordZero x₀
    (z := z) (by simp)
  ext k
  fin_cases k
  simpa [coordZero_apply] using hev

/-- Non-hidden game with `f i x = x 0` and `g j y = y 0` on `1`-dimensional blocks. -/
def evalHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L) :
    HiddenGame N M (fun _ ↦ 1) (fun _ ↦ 1) where
  f _ := coordZero
  g _ := coordZero
  L := L
  fContDiff _ := contDiff_coordZero
  gContDiff _ := contDiff_coordZero
  LContDiff := hLC
  LConvexConcave := hLCC

@[simp, grind =]
theorem evalHiddenGame_f {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} (i : Fin N) :
    (evalHiddenGame L hLC hLCC).f i = coordZero :=
  rfl

@[simp, grind =]
theorem evalHiddenGame_g {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} (j : Fin M) :
    (evalHiddenGame L hLC hLCC).g j = coordZero :=
  rfl

@[simp, grind =]
theorem evalHiddenGame_L {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} :
    (evalHiddenGame L hLC hLCC).L = L :=
  rfl

/-- Every initialization is safe for every `(p, q)` in `evalHiddenGame`. -/
theorem isSafeInit_evalHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (θ₀ : MinParam (fun _ : Fin N ↦ 1)) (φ₀ : MaxParam (fun _ : Fin M ↦ 1))
    (p : EuclideanSpace ℝ (Fin N)) (q : EuclideanSpace ℝ (Fin M)) :
    IsSafeInit (evalHiddenGame L hLC hLCC)
      (fun _ ↦ hasCompleteGradFlow_coordZero) (fun _ ↦ hasCompleteGradFlow_coordZero)
      θ₀ φ₀ p q := by
  refine ⟨fun i hzero ↦ ?_, fun j hzero ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp [evalHiddenGame_f, gradient_coordZero] at h1
  · have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp [evalHiddenGame_g, gradient_coordZero] at h1
  · simp [evalHiddenGame_f]
  · simp [evalHiddenGame_g]

/-- Payoff of `evalHiddenGame` coincides with `L` under coordinate identification. -/
theorem payoff_evalHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (θ : MinParam (fun _ : Fin N ↦ 1)) (φ : MaxParam (fun _ : Fin M ↦ 1)) :
    (evalHiddenGame L hLC hLCC).payoff θ φ =
      L (WithLp.toLp 2 (fun i ↦ θ i 0)) (WithLp.toLp 2 (fun j ↦ φ j 0)) :=
  rfl

end EvalGame

/-! ### 2. Sigmoid-Hidden Game -/

section SigmoidGame

/-- Sigmoid coordinate activation `x ↦ Real.sigmoid (x 0)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def sigmoidCoord (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.sigmoid (x 0)

/-- Defining equality for `sigmoidCoord`. -/
theorem sigmoidCoord_def (x : EuclideanSpace ℝ (Fin 1)) :
    sigmoidCoord x = Real.sigmoid (x 0) :=
  rfl

@[simp, grind =]
theorem sigmoidCoord_apply (x : EuclideanSpace ℝ (Fin 1)) :
    sigmoidCoord x = Real.sigmoid (x 0) :=
  rfl

/-- `sigmoidCoord` is `C^n` for every order `n`. -/
theorem contDiff_sigmoidCoord {n : WithTop ℕ∞} : ContDiff ℝ n sigmoidCoord :=
  (contDiff_sigmoid.of_le le_top).comp
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff

/-- Gradient of `sigmoidCoord` at `x` is `EuclideanSpace.single 0 (sigmoidDeriv (x 0))`. -/
@[simp, grind =]
theorem gradient_sigmoidCoord (x : EuclideanSpace ℝ (Fin 1)) :
    gradient sigmoidCoord x = EuclideanSpace.single 0 (sigmoidDeriv (x 0)) :=
  (hasGradientAt_single_coord 0 (hasDerivAt_sigmoid_eq (x 0))).gradient

/-- Every point of `EuclideanSpace ℝ (Fin 1)` is non-stationary for `sigmoidCoord`. -/
theorem gradient_sigmoidCoord_ne_zero (x : EuclideanSpace ℝ (Fin 1)) :
    gradient sigmoidCoord x ≠ 0 := by
  intro hzero
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
  simp only [gradient_sigmoidCoord, PiLp.single_eq_same, PiLp.zero_apply] at h0
  exact (sigmoidDeriv_pos (x 0)).ne' h0

/-- `sigmoidCoord` has a complete gradient flow (bounded `C²` gradient). -/
theorem hasCompleteGradFlow_sigmoidCoord : HasCompleteGradFlow sigmoidCoord := by
  refine hasCompleteGradFlow_of_boundedGrad contDiff_sigmoidCoord ⟨1 / 4, fun x ↦ ?_⟩
  rw [gradient_sigmoidCoord, PiLp.norm_single, Real.norm_of_nonneg (sigmoidDeriv_nonneg (x 0))]
  exact sigmoidDeriv_le_quarter (x 0)

/-- Attainable range of `sigmoidCoord` from any `x₀` is `Set.Ioo 0 1`. -/
@[simp, grind =]
theorem gradFlowRange_sigmoidCoord (x₀ : EuclideanSpace ℝ (Fin 1)) :
    gradFlowRange sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀ = Set.Ioo (0 : ℝ) 1 := by
  let γ := gradFlow sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀
  let u : ℝ → ℝ := fun t ↦ γ t 0
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (sigmoidDeriv (u t)) t := fun t ↦ by
    have hp := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_gradFlow sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀ t)
    simpa [u, Function.comp_def, gradient_sigmoidCoord] using hp
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu_deriv t).continuousAt
  have hu_mono : StrictMono u := strictMono_of_deriv_pos fun t ↦ by
    rw [(hu_deriv t).deriv]
    exact sigmoidDeriv_pos (u t)
  ext p
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hp ↦ ?_⟩
  · dsimp only at ht
    rw [← ht, sigmoidCoord_apply]
    exact ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩
  · set x₁ : ℝ := logit p
    have hub_pos : ∃ t₁ : ℝ, x₁ ≤ u t₁ := by
      by_contra hlt
      push Not at hlt
      have hcc : Set.Icc (u 0) x₁ |>.Nonempty := ⟨u 0, le_rfl, (hlt 0).le⟩
      obtain ⟨m, -, hm_min⟩ := isCompact_Icc.exists_isMinOn hcc
        (contDiff_sigmoidDeriv (n := 1)).continuous.continuousOn
      set c : ℝ := sigmoidDeriv m
      have hc : 0 < c := sigmoidDeriv_pos m
      have hle_c : ∀ t ≥ 0, u 0 + c * t ≤ u t := fun t ht ↦ by
        let ψ : ℝ → ℝ := fun s ↦ u 0 + c * s - u s
        have hψ : ∀ s : ℝ, HasDerivAt ψ (c - sigmoidDeriv (u s)) s := fun s ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ u 0 + c * r) c s := by
            simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).const_add (u 0)
          exact h1.fun_sub (hu_deriv s)
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
          fun s _ ↦ (hψ s).continuousAt.continuousWithinAt
        have hψ_nonpos : ∀ s ∈ Set.Ico 0 t, c - sigmoidDeriv (u s) ≤ 0 := fun s hs ↦ by
          have hus : u s ∈ Set.Icc (u 0) x₁ := ⟨hu_mono.monotone hs.1, (hlt s).le⟩
          exact sub_nonpos.mpr (hm_min hus)
        have hres := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
          hψ_cont (fun s _ ↦ (hψ s).hasDerivWithinAt) (by simp [ψ])
          continuousOn_const (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
          hψ_nonpos (right_mem_Icc.mpr ht)
        linarith
      have hbig := hle_c (max 0 ((x₁ - u 0) / c + 1)) (le_max_left _ _)
      have hgt : x₁ < u 0 + c * max 0 ((x₁ - u 0) / c + 1) := by
        have h1 : (x₁ - u 0) / c + 1 ≤ max 0 ((x₁ - u 0) / c + 1) := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_div_cancel₀ (x₁ - u 0) hc.ne']
      exact (hlt _).not_ge (hgt.le.trans hbig)
    have hlb_neg : ∃ t₀ : ℝ, u t₀ ≤ x₁ := by
      by_contra hlt
      push Not at hlt
      have hcc : Set.Icc x₁ (u 0) |>.Nonempty := ⟨u 0, (hlt 0).le, le_rfl⟩
      obtain ⟨m, -, hm_min⟩ := isCompact_Icc.exists_isMinOn hcc
        (contDiff_sigmoidDeriv (n := 1)).continuous.continuousOn
      set c : ℝ := sigmoidDeriv m
      have hc : 0 < c := sigmoidDeriv_pos m
      have hle_c : ∀ t ≥ 0, u (-t) ≤ u 0 - c * t := fun t ht ↦ by
        let ψ : ℝ → ℝ := fun s ↦ u (-s) - (u 0 - c * s)
        have hψ : ∀ s : ℝ, HasDerivAt ψ (-sigmoidDeriv (u (-s)) + c) s := fun s ↦ by
          have h1 := ((hu_deriv (-s)).scomp s (hasDerivAt_neg s))
          have h2 : HasDerivAt (fun r : ℝ ↦ u 0 - c * r) (-c) s := by
            simpa only [mul_one] using ((hasDerivAt_id' s).const_mul c).const_sub (u 0)
          exact (h1.fun_sub h2).congr_deriv (by ring)
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
          fun s _ ↦ (hψ s).continuousAt.continuousWithinAt
        have hψ_nonpos : ∀ s ∈ Set.Ico 0 t, -sigmoidDeriv (u (-s)) + c ≤ 0 := fun s hs ↦ by
          have hus : u (-s) ∈ Set.Icc x₁ (u 0) :=
            ⟨(hlt (-s)).le, hu_mono.monotone (neg_nonpos.mpr hs.1)⟩
          have hle : c ≤ sigmoidDeriv (u (-s)) := hm_min hus
          linarith
        have hres := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := t)
          hψ_cont (fun s _ ↦ (hψ s).hasDerivWithinAt) (by simp [ψ])
          continuousOn_const (fun s _ ↦ (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
          hψ_nonpos (right_mem_Icc.mpr ht)
        linarith
      have hbig := hle_c (max 0 ((u 0 - x₁) / c + 1)) (le_max_left _ _)
      have hlt_b : u 0 - c * max 0 ((u 0 - x₁) / c + 1) < x₁ := by
        have h1 : (u 0 - x₁) / c + 1 ≤ max 0 ((u 0 - x₁) / c + 1) := le_max_right _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 hc.le, mul_div_cancel₀ (u 0 - x₁) hc.ne']
      exact (hlt _).not_ge (hbig.trans hlt_b.le)
    obtain ⟨t₁, ht₁⟩ := hub_pos
    obtain ⟨t₀, ht₀⟩ := hlb_neg
    have ht01 : t₀ ≤ t₁ := by
      by_contra hgt
      exact (ht₁.trans_lt (hu_mono (not_le.mp hgt))).not_ge ht₀
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc ht01 hu_cont.continuousOn ⟨ht₀, ht₁⟩
    refine ⟨t, ?_⟩
    change Real.sigmoid (u t) = p
    rw [ht]
    exact sigmoid_logit hp

/-- Explicit formula for `reparamMap sigmoidCoord` on `Set.Ioo 0 1`. -/
theorem reparamMap_sigmoidCoord (x₀ : EuclideanSpace ℝ (Fin 1)) {z : ℝ}
    (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀ z =
      EuclideanSpace.single 0 (logit z) := by
  have hev := eval_reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀
    (z := z) (by rw [gradFlowRange_sigmoidCoord]; exact hz)
  have hsig : Real.sigmoid ((reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀ z) 0) =
      Real.sigmoid (logit z) := by
    rw [← sigmoidCoord_apply, hev, sigmoid_logit hz]
  have h0 : (reparamMap sigmoidCoord hasCompleteGradFlow_sigmoidCoord x₀ z) 0 = logit z := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Real.sigmoid_strictMono hlt).ne hsig
    · exact (Real.sigmoid_strictMono hgt).ne' hsig
  ext k
  fin_cases k
  simpa using h0

/-- Sigmoid-hidden game with `f i x = Real.sigmoid (x 0)` and `g j y = Real.sigmoid (y 0)`. -/
noncomputable def sigmoidHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L) :
    HiddenGame N M (fun _ ↦ 1) (fun _ ↦ 1) where
  f _ := sigmoidCoord
  g _ := sigmoidCoord
  L := L
  fContDiff _ := contDiff_sigmoidCoord
  gContDiff _ := contDiff_sigmoidCoord
  LContDiff := hLC
  LConvexConcave := hLCC

@[simp, grind =]
theorem sigmoidHiddenGame_f {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} (i : Fin N) :
    (sigmoidHiddenGame L hLC hLCC).f i = sigmoidCoord :=
  rfl

@[simp, grind =]
theorem sigmoidHiddenGame_g {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} (j : Fin M) :
    (sigmoidHiddenGame L hLC hLCC).g j = sigmoidCoord :=
  rfl

@[simp, grind =]
theorem sigmoidHiddenGame_L {N M : ℕ}
    {L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ}
    {hLC : ContDiff ℝ 2 (Function.uncurry L)} {hLCC : IsConvexConcave L} :
    (sigmoidHiddenGame L hLC hLCC).L = L :=
  rfl

/-- Every initialization `(θ₀, φ₀)` in `sigmoidHiddenGame` is safe for every `(p, q)` with
entries in `(0, 1)`. -/
theorem isSafeInit_sigmoidHiddenGame {N M : ℕ}
    (L : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M) → ℝ)
    (hLC : ContDiff ℝ 2 (Function.uncurry L)) (hLCC : IsConvexConcave L)
    (θ₀ : MinParam (fun _ : Fin N ↦ 1)) (φ₀ : MaxParam (fun _ : Fin M ↦ 1))
    {p : EuclideanSpace ℝ (Fin N)} {q : EuclideanSpace ℝ (Fin M)}
    (hp : ∀ i, p i ∈ Set.Ioo (0 : ℝ) 1) (hq : ∀ j, q j ∈ Set.Ioo (0 : ℝ) 1) :
    IsSafeInit (sigmoidHiddenGame L hLC hLCC)
      (fun _ ↦ hasCompleteGradFlow_sigmoidCoord) (fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
      θ₀ φ₀ p q := by
  refine ⟨fun i ↦ gradient_sigmoidCoord_ne_zero (θ₀ i),
    fun j ↦ gradient_sigmoidCoord_ne_zero (φ₀ j), fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [sigmoidHiddenGame_f, gradFlowRange_sigmoidCoord] using hp i
  · simpa [sigmoidHiddenGame_g, gradFlowRange_sigmoidCoord] using hq j

end SigmoidGame

/-! ### 3. 1D Regularized WGAN (`contents/insights.tex`) -/

section WGANGame

/-- Minimizing player's quadratic operator `f₀(α) = αstar ^ 2 - (α 0) ^ 2` for the 1D
regularized WGAN. -/
def wganF (αstar : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  αstar ^ 2 - (x 0) ^ 2

/-- Maximizing player's identity operator `g₀(v) = v 0` for the 1D regularized WGAN. -/
def wganG (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  y 0

/-- Utility `L(x, y) = x 0 * y 0 - (y 0) ^ 2 / 2` for the 1D regularized WGAN. -/
noncomputable def wganL (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 * y 0 - (y 0) ^ 2 / 2

@[simp, grind =]
theorem wganF_apply (αstar : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    wganF αstar x = αstar ^ 2 - (x 0) ^ 2 :=
  rfl

@[simp, grind =]
theorem wganG_apply (y : EuclideanSpace ℝ (Fin 1)) : wganG y = y 0 :=
  rfl

@[simp, grind =]
theorem wganL_apply (x y : EuclideanSpace ℝ (Fin 1)) :
    wganL x y = x 0 * y 0 - (y 0) ^ 2 / 2 :=
  rfl

/-- `wganL` is strictly convex-concave on `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`. -/
theorem isStrictlyConvexConcave_wganL : IsStrictlyConvexConcave wganL := by
  have hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ wganL x y) := fun y ↦
    ⟨convex_univ, fun x₁ _ x₂ _ a b _ _ hab ↦ le_of_eq (by
      simp only [wganL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq : (y 0) ^ 2 / 2 = (a + b) * ((y 0) ^ 2 / 2) := by rw [hab, one_mul]
      linarith)⟩
  have hsconc : ∀ x, StrictConcaveOn ℝ Set.univ (fun y ↦ wganL x y) := fun x ↦
    ⟨convex_univ, fun y₁ _ y₂ _ hne a b ha hb hab ↦ by
      have h0 : y₁ 0 ≠ y₂ 0 := fun heq ↦ hne (by ext k; fin_cases k; exact heq)
      have hsq : 0 < a * b * (y₁ 0 - y₂ 0) ^ 2 :=
        mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h0))
      simp only [wganL_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : a * (x 0 * y₁ 0 - (y₁ 0) ^ 2 / 2) + b * (x 0 * y₂ 0 - (y₂ 0) ^ 2 / 2) =
          (a + b) * (x 0 * (a * y₁ 0 + b * y₂ 0)) -
            (a * (y₁ 0) ^ 2 + b * (y₂ 0) ^ 2) / 2 := by
        rw [hab]
        ring
      have h2 : (a + b) * (a * (y₁ 0) ^ 2 + b * (y₂ 0) ^ 2) - (a * y₁ 0 + b * y₂ 0) ^ 2 =
          a * b * (y₁ 0 - y₂ 0) ^ 2 := by ring
      rw [hab, one_mul] at h1 h2
      nlinarith⟩
  exact ⟨⟨hconv, fun x ↦ (hsconc x).concaveOn⟩, fun x _ ↦ Or.inr (hsconc x)⟩

/-- `(0, 0)` is a von Neumann solution of `wganL`. -/
theorem zero_mem_vonNeumannSolutions_wganL :
    ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1))) ∈
      vonNeumannSolutions wganL := by
  intro x y
  simp only [wganL_apply, PiLp.zero_apply, zero_mul, zero_sub]
  exact ⟨by nlinarith [sq_nonneg (y 0)], by simp⟩

/-- Gradient of `wganF αstar` at `x` is `EuclideanSpace.single 0 (-2 * x 0)`. -/
@[simp, grind =]
theorem gradient_wganF (αstar : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (wganF αstar) x = EuclideanSpace.single 0 (-2 * x 0) := by
  have hd : HasDerivAt (fun u : ℝ ↦ αstar ^ 2 - u ^ 2) (-2 * x 0) (x 0) := by
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2) ((2 : ℕ) * x 0 ^ (2 - 1)) (x 0) :=
      hasDerivAt_pow 2 (x 0)
    have hsub : HasDerivAt (fun u : ℝ ↦ αstar ^ 2 - u ^ 2)
        (0 - (2 : ℕ) * x 0 ^ (2 - 1)) (x 0) :=
      (hasDerivAt_const (x 0) (αstar ^ 2)).sub hp
    exact hsub.congr_deriv (by norm_num)
  exact (hasGradientAt_single_coord 0 hd).gradient

/-- `wganF αstar` has a complete gradient flow. -/
theorem hasCompleteGradFlow_wganF (αstar : ℝ) : HasCompleteGradFlow (wganF αstar) := by
  refine hasCompleteGradFlow_of_lipschitzGrad (K := 2) ?_
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [gradient_wganF, gradient_wganF, dist_eq_norm, ← PiLp.single_sub, PiLp.norm_single,
    NNReal.coe_ofNat, Real.norm_eq_abs, dist_eq_norm]
  rw [show -2 * x 0 - -2 * y 0 = (-2) * (x 0 - y 0) by ring, abs_mul, abs_neg,
    abs_of_pos zero_lt_two]
  have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (x - y) 0
  linarith

/-- Explicit formula for the gradient flow of `wganF αstar`. -/
theorem gradFlow_wganF (αstar : ℝ) (x₀ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    gradFlow (wganF αstar) (hasCompleteGradFlow_wganF αstar) x₀ t =
      EuclideanSpace.single 0 (x₀ 0 * Real.exp (-2 * t)) := by
  have hcont : ContDiff ℝ 2 (wganF αstar) :=
    contDiff_const.sub ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 2)
  refine (gradFlow_eq_of_hasDerivAt hcont (hasCompleteGradFlow_wganF αstar)
    (γ := fun s ↦ EuclideanSpace.single 0 (x₀ 0 * Real.exp (-2 * s))) ?_ (fun s ↦ ?_) t).symm
  · ext k; fin_cases k; simp
  · rw [gradient_wganF, PiLp.single_eq_same]
    have hs : HasDerivAt (fun u : ℝ ↦ x₀ 0 * Real.exp (-2 * u))
        (-2 * (x₀ 0 * Real.exp (-2 * s))) s := by
      have h1 := ((hasDerivAt_id' s).const_mul (-2 : ℝ)).exp.const_mul (x₀ 0)
      refine h1.congr_deriv ?_
      simp only [mul_one]
      ring
    have hclm : HasDerivAt
        (fun u : ℝ ↦ (x₀ 0 * Real.exp (-2 * u)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1)
        ((-2 * (x₀ 0 * Real.exp (-2 * s))) • EuclideanSpace.single 0 (1 : ℝ)) s :=
      hs.smul_const _
    have heq :
        (fun u : ℝ ↦ (x₀ 0 * Real.exp (-2 * u)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1) =
        fun u : ℝ ↦ EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (x₀ 0 * Real.exp (-2 * u)) := by
      funext u
      ext k
      fin_cases k
      simp
    have hderiv_eq :
        (-2 * (x₀ 0 * Real.exp (-2 * s))) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1 =
        EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (-2 * (x₀ 0 * Real.exp (-2 * s))) := by
      ext k
      fin_cases k
      simp
    rw [heq, hderiv_eq] at hclm
    exact hclm

/-- Attainable range of `wganF αstar` from any nonzero `x₀` is `Set.Iio (αstar ^ 2)`. -/
theorem gradFlowRange_wganF_of_ne_zero (αstar : ℝ) {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ≠ 0) :
    gradFlowRange (wganF αstar) (hasCompleteGradFlow_wganF αstar) x₀ = Set.Iio (αstar ^ 2) := by
  have hx0_ne : x₀ 0 ≠ 0 := fun h ↦ hx₀ (by ext k; fin_cases k; exact h)
  have hx0_sq : 0 < (x₀ 0) ^ 2 := sq_pos_of_ne_zero hx0_ne
  ext z
  simp only [mem_gradFlowRange_iff, Set.mem_Iio]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [← ht, gradFlow_wganF, wganF_apply, PiLp.single_eq_same]
    have hpos : 0 < (x₀ 0 * Real.exp (-2 * t)) ^ 2 :=
      sq_pos_of_ne_zero (mul_ne_zero hx0_ne (Real.exp_ne_zero _))
    linarith
  · have hpos : 0 < (αstar ^ 2 - z) / (x₀ 0) ^ 2 := div_pos (sub_pos.mpr hz) hx0_sq
    refine ⟨-(Real.log ((αstar ^ 2 - z) / (x₀ 0) ^ 2) / 4), ?_⟩
    rw [gradFlow_wganF, wganF_apply, PiLp.single_eq_same, mul_pow, ← Real.exp_nat_mul]
    have hexp_arg :
        ↑(2 : ℕ) * (-2 * -(Real.log ((αstar ^ 2 - z) / (x₀ 0) ^ 2) / 4)) =
          Real.log ((αstar ^ 2 - z) / (x₀ 0) ^ 2) := by
      rw [Nat.cast_ofNat]
      ring
    rw [hexp_arg, Real.exp_log hpos, mul_div_cancel₀ _ hx0_sq.ne']
    ring

/-- 1D regularized WGAN game from `contents/insights.tex`. -/
noncomputable def wganHiddenGame (αstar : ℝ) : HiddenGame 1 1 (fun _ ↦ 1) (fun _ ↦ 1) where
  f _ := wganF αstar
  g _ := wganG
  L := wganL
  fContDiff _ := contDiff_const.sub ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.pow 2)
  gContDiff _ := contDiff_coordZero
  LContDiff := by
    have hL1 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst
    have hL2 : ContDiff ℝ 2 (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_snd
    exact (hL1.mul hL2).sub ((hL2.pow 2).div_const 2)
  LConvexConcave := (isStrictlyConvexConcave_wganL).isConvexConcave

/-- Initialization at `θ₀ = 0` is unsafe in `wganHiddenGame αstar`. -/
theorem not_isSafeInit_wganHiddenGame_zero (αstar : ℝ)
    (φ₀ : MaxParam (fun _ : Fin 1 ↦ 1)) (p q : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsSafeInit (wganHiddenGame αstar)
        (fun _ ↦ hasCompleteGradFlow_wganF αstar) (fun _ ↦ hasCompleteGradFlow_coordZero)
        0 φ₀ p q := by
  intro hsafe
  have hne := hsafe.1 0
  apply hne
  change gradient (wganF αstar) 0 = 0
  simp [gradient_wganF]

/-- Any nonzero `θ₀ ≠ 0` is safe for `(0, 0)` in `wganHiddenGame αstar` whenever `αstar ≠ 0`. -/
theorem isSafeInit_wganHiddenGame_of_ne_zero {αstar : ℝ} (hαstar : αstar ≠ 0)
    {θ₀ : MinParam (fun _ : Fin 1 ↦ 1)} (hθ₀ : θ₀ ≠ 0)
    (φ₀ : MaxParam (fun _ : Fin 1 ↦ 1)) :
    IsSafeInit (wganHiddenGame αstar)
      (fun _ ↦ hasCompleteGradFlow_wganF αstar) (fun _ ↦ hasCompleteGradFlow_coordZero)
      θ₀ φ₀ 0 0 := by
  have hθ0_block : θ₀ 0 ≠ 0 := fun h ↦ hθ₀ (by ext i k; fin_cases i; exact congrArg (fun v ↦ v k) h)
  have hθ0_coord : θ₀ 0 0 ≠ 0 := fun h ↦ hθ0_block (by ext k; fin_cases k; exact h)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [Fin.eq_zero i]
    change gradient (wganF αstar) (θ₀ 0) ≠ 0
    rw [gradient_wganF]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp only [PiLp.single_eq_same, PiLp.zero_apply] at h0
    exact hθ0_coord (by linarith)
  · rw [Fin.eq_zero j]
    change gradient coordZero (φ₀ 0) ≠ 0
    rw [gradient_coordZero]
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero
    simp at h0
  · rw [Fin.eq_zero i]
    change (0 : ℝ) ∈ gradFlowRange (wganF αstar) (hasCompleteGradFlow_wganF αstar) (θ₀ 0)
    rw [gradFlowRange_wganF_of_ne_zero αstar hθ0_block]
    exact sq_pos_of_ne_zero hαstar
  · rw [Fin.eq_zero j]
    change (0 : ℝ) ∈ gradFlowRange coordZero hasCompleteGradFlow_coordZero (φ₀ 0)
    simp

end WGANGame

/-! ### 4. Rock-Paper-Scissors Hidden Bilinear Game (`appendix/RockPaperScissor.tex`) -/

section RPSGame

/-- Standard 3×3 skew-symmetric Rock-Paper-Scissors payoff matrix. -/
def rpsMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => -1 | 0, 2 => 1
    | 1, 0 => 1  | 1, 2 => -1
    | 2, 0 => -1 | 2, 1 => 1
    | _, _ => 0

/-- Defining equality for `rpsMatrix`. -/
theorem rpsMatrix_def :
    rpsMatrix = Matrix.of (fun i j : Fin 3 ↦
      match i, j with
      | 0, 1 => -1 | 0, 2 => 1
      | 1, 0 => 1  | 1, 2 => -1
      | 2, 0 => -1 | 2, 1 => 1
      | _, _ => 0) :=
  rfl

/-- `rpsMatrix` is skew-symmetric: `rpsMatrixᵀ = -rpsMatrix`. -/
theorem rpsMatrix_transpose : rpsMatrixᵀ = -rpsMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rpsMatrix]

/-- Uniform barycenter vector `(1/3, 1/3, 1/3)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def barycenterVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 / 3 : ℝ))

@[simp, grind =]
theorem barycenterVec_apply (i : Fin 3) : barycenterVec i = 1 / 3 :=
  rfl

/-- `(barycenterVec, barycenterVec)` is a von Neumann solution of `bilinearPayoff rpsMatrix`. -/
theorem barycenterVec_mem_vonNeumannSolutions_rps :
    (barycenterVec, barycenterVec) ∈ vonNeumannSolutions (bilinearPayoff rpsMatrix) := by
  have hmul : rpsMatrix *ᵥ barycenterVec.ofLp = 0 := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, rpsMatrix]
  have hmul_t : rpsMatrixᵀ *ᵥ barycenterVec.ofLp = 0 := by
    rw [rpsMatrix_transpose, Matrix.neg_mulVec, hmul, neg_zero]
  intro x y
  have hleft : bilinearPayoff rpsMatrix barycenterVec y = 0 := by
    rw [bilinearPayoff_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose rpsMatrix
      barycenterVec.ofLp, hmul_t, zero_dotProduct]
  have hright : bilinearPayoff rpsMatrix x barycenterVec = 0 := by
    rw [bilinearPayoff_apply, hmul, dotProduct_zero]
  have hmid : bilinearPayoff rpsMatrix barycenterVec barycenterVec = 0 := by
    rw [bilinearPayoff_apply, hmul, dotProduct_zero]
  rw [hleft, hright, hmid]
  exact ⟨le_rfl, le_rfl⟩

/-- Rock-Paper-Scissors `HiddenBilinearGame` with sigmoid activations. -/
noncomputable def rpsHiddenBilinearGame : HiddenBilinearGame 3 3 3 3 :=
  HiddenBilinearGame.ofSeparable rpsMatrix (fun _ ↦ Real.sigmoid) (fun _ ↦ Real.sigmoid)
    (fun _ ↦ contDiff_sigmoid.of_le le_top)
    (fun _ ↦ contDiff_sigmoid.of_le le_top)

/-- Payoff of `rpsHiddenBilinearGame` agrees with `sigmoidHiddenGame (bilinearPayoff rpsMatrix)`. -/
theorem payoff_rpsHiddenBilinearGame_eq
    (θ : MinParam (fun _ : Fin 3 ↦ 1)) (φ : MaxParam (fun _ : Fin 3 ↦ 1)) :
    rpsHiddenBilinearGame.payoff
        (WithLp.toLp 2 (fun i ↦ θ i 0)) (WithLp.toLp 2 (fun j ↦ φ j 0)) =
      (sigmoidHiddenGame (bilinearPayoff rpsMatrix)
        (contDiff_bilinearPayoff rpsMatrix) (isConvexConcave_bilinearPayoff rpsMatrix)).payoff
        θ φ :=
  rfl

/-- Every initialization `(θ₀, φ₀)` in `sigmoidHiddenGame (bilinearPayoff rpsMatrix)` is safe for
`(barycenterVec, barycenterVec)`. -/
theorem isSafeInit_sigmoid_rps
    (θ₀ : MinParam (fun _ : Fin 3 ↦ 1)) (φ₀ : MaxParam (fun _ : Fin 3 ↦ 1)) :
    IsSafeInit
      (sigmoidHiddenGame (bilinearPayoff rpsMatrix)
        (contDiff_bilinearPayoff rpsMatrix) (isConvexConcave_bilinearPayoff rpsMatrix))
      (fun _ ↦ hasCompleteGradFlow_sigmoidCoord) (fun _ ↦ hasCompleteGradFlow_sigmoidCoord)
      θ₀ φ₀ barycenterVec barycenterVec :=
  isSafeInit_sigmoidHiddenGame (bilinearPayoff rpsMatrix)
    (contDiff_bilinearPayoff rpsMatrix) (isConvexConcave_bilinearPayoff rpsMatrix) θ₀ φ₀
    (fun i ↦ by rw [barycenterVec_apply]; norm_num)
    (fun j ↦ by rw [barycenterVec_apply]; norm_num)

end RPSGame

end Papers.arxiv_2101_05248
