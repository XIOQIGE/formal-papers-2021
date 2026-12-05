module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James V. Burke, Qiuying Lin, "Convergence
   of the Gradient Sampling Algorithm on Directionally Lipschitz Functions", arXiv:2107.04918,
   https://arxiv.org/abs/2107.04918. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import Papers.arxiv_2107_04918.ConvergenceCorollaries

import PaperLib.Optimization.VariationalAnalysis.MordukhovichSubdiff
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Provides compiling Lean 4 counterexamples on genuine carriers satisfying every standing assumption
for the four mathematical errata in Burke and Lin (`arXiv:2107.04918v1`), together with a joint
intended-domain non-vacuity witness on a non-Lipschitzian directionally Lipschitz function:

1. `erratum1_cantor_frechet_not_in_gradHull` (`lem:grad and rsg`, Section 2.4, lines 1039–1049):
   for the Cantor function `f = TauCeti.cantorFunction` and `Q = B_1(0) \ cantorSet`, `f` is
   continuous on `B_1(0)`, `Q` is open and of full Lebesgue measure in `B_1(0)`, and `f` is `C^∞` on
   `Q` with `∇f ≡ 0` on `Q` (so `G_1(0) = {0}`), yet `1/2 ∈ ∂̂ f(0)`.
2. `erratum2_large_eps_no_armijo_step` (`lem:stepsize`, Section 3.1, lines 1448–1471): for
   `f(x) = x ^ 2` at `x̄ = 1` with `ε = 2` (violating `ε ≤ η`), all standing assumptions `ℋ` and
   all three regularity conditions in `(12)` hold, yet for every `δ > 0` and `τ ∈ (0, ε / 3)`
   there is a nonempty open `Vbar ⊆ ⋂_{x ∈ B_τ(1)} V_ε(1, x, δ)` whose samples yield `d = +1` and
   no Armijo descent step at `x = 1`.
3. `erratum3_pos_tol_nubar_below_nuOpt` (`cor:convergence1` (c), Section 3.1, line 1688): for
   `f(x) = if 0 ≤ x then x ^ (1/3) else 10 * (-x) ^ (1/3)` (`D = {0}ᶜ`) with `ε_{opt} = 1`,
   `ν_{opt} = 1/5`, `ε_0 = 4`, `ν_0 = 1/4`, `θ_ε = 1/2`, `θ_ν = 6/7`, two initial null steps while
   `ε_k > ε_{opt}` reduce `ν_2 = 9/49 < 1/5 = ν_{opt}`, after which an infinite Armijo trajectory
   converges to `0` (`∂_C f(0) = ∅`) with `ν_k = 9/49 < ν_{opt}` for all `k ≥ 2`.
4. `erratum4_fixed_radius_cluster_not_clarke_stationary` (`cor:convergence2` (d), Section 3.1,
   line 1749): for `f(x₁, x₂) = ((2 x₁ - 1) ^ 3 + 1) / 6 + 100 x₂ ^ 2` on `ℝ²` with
   `ε_{opt} = ε_0 = 1`, `ν_{opt} = ν_0 = 0`, `θ_ν = 0`, `θ_ε = 1`, `m = 3`, an infinite GS
   trajectory `x^k = (0, 2^{-(k+2)}) → (0, 0)` has `‖g^k‖ → 0` and
   `(0, 0) ∈ ⋂_{δ > 0} G_{1 + δ}(0, 0)`, yet `(0, 0) ∉ ∂_C f(0, 0) = {(1, 0)}`.
5. `joint_nonvacuity_nonlipschitz_witness`: on `f(x) = if x ≤ 0 then x else √x` (`D = {0}ᶜ`),
   `SatisfiesHypothesisH f D`, `IsDirectionallyLipschitz f`, `IsACOnSegmentsOn f univ`, and all
   three regularity conditions in `(12)` at `x̄ = 0` hold simultaneously.
-/

@[expose] public section

open Filter MeasureTheory Real Set Topology
open scoped InnerProductSpace Pointwise ENNReal NNReal

namespace Papers.arxiv_2107_04918

section ErrataAndNonVacuity

private lemma innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → ℝ} (hf : ContDiff ℝ 1 f) (x : H) :
    VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) x = {gradient f x} := by
  have hstrict : HasStrictFDerivAt f (innerSL ℝ (gradient f x)) x := by
    have h1 :=
      hf.contDiffAt.hasStrictFDerivAt (hf.differentiable one_ne_zero x).hasFDerivAt one_ne_zero
    have hgrad : fderiv ℝ f x = innerSL ℝ (gradient f x) := by
      ext v
      rw [innerSL_apply_apply, gradient, InnerProductSpace.toDual_symm_apply]
    rwa [hgrad] at h1
  have hlip : VariationalAnalysis.IsLocallyLipschitzAt f x :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hf.locallyLipschitz x
  rw [VariationalAnalysis.innerErealClarkeSubdiff_coe_eq_clarkeGradSubdiff hlip,
    hstrict.clarkeGradSubdiff_eq_singleton]

/-! ### Erratum 1: `lem:grad and rsg` (`main.tex` lines 1039–1049) -/

private lemma tail_geom_tsum {r c : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hc0 : 0 ≤ c) (m : ℕ) :
    (∑' i : ℕ, if m ≤ i then c * r ^ (i + 1) else 0) = c * r ^ (m + 1) * (1 - r)⁻¹ := by
  have hgeom : Summable (fun i : ℕ ↦ c * r ^ (i + 1)) := by
    have h1 := (summable_geometric_of_lt_one hr0 hr1).mul_left (c * r)
    convert h1 using 1
    funext i; rw [pow_succ']; ring
  have hsum : Summable (fun i : ℕ ↦ if m ≤ i then c * r ^ (i + 1) else 0) :=
    Summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity)
      (fun i ↦ by
        split_ifs
        · exact le_rfl
        · positivity) hgeom
  rw [← hsum.sum_add_tsum_nat_add m]
  have hzero : ∑ i ∈ Finset.range m, (if m ≤ i then c * r ^ (i + 1) else 0) = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      ite_eq_right (fun h ↦ absurd h (not_le.2 (Finset.mem_range.1 hi)))
  rw [hzero, zero_add]
  have hshift : (fun k : ℕ ↦ if m ≤ k + m then c * r ^ (k + m + 1) else 0) =
      fun k : ℕ ↦ (c * r ^ (m + 1)) * r ^ k := by
    funext k
    simp only [Nat.le_add_left, ↓reduceIte]
    have hexp : k + m + 1 = (m + 1) + k := by omega
    rw [hexp, pow_add]
    ring
  rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]

private lemma half_mul_le_cantorFunction_of_lt_one {z : ℝ} (hz : z < 1) :
    (1 / 2 : ℝ) * z ≤ TauCeti.cantorFunction z := by
  by_cases hz0 : z ≤ 0
  · rw [TauCeti.cantorFunction_of_nonpos hz0]
    linarith
  push Not at hz0
  have hex : ∃ n : ℕ, 1 / (3 : ℝ) ^ (n + 1) ≤ z := by
    have ht : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 3 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)
    obtain ⟨n, hn⟩ := (ht.eventually (Iio_mem_nhds hz0)).exists
    refine ⟨n, ?_⟩
    rw [one_div_pow] at hn
    linarith
  classical
  let n : ℕ := Nat.find hex
  have hn_le : 1 / (3 : ℝ) ^ (n + 1) ≤ z := Nat.find_spec hex
  have hz_lt : z < 1 / (3 : ℝ) ^ n := by
    cases hn_eq : n with
    | zero => simp; linarith
    | succ m =>
      by_contra hnot
      push Not at hnot
      have hlt : m < n := by omega
      exact Nat.find_min hex hlt hnot
  let sn : ℕ → Bool := fun i ↦ decide (n + 1 ≤ i)
  have hsn_t : (cantorSetEquivNatToBool.symm sn : ℝ) = 1 / (3 : ℝ) ^ (n + 1) := by
    change Real.ofDigits (fun i ↦ cond (sn i) (2 : Fin 3) 0) = 1 / (3 : ℝ) ^ (n + 1)
    rw [Real.ofDigits]
    have hfun : (fun i : ℕ ↦ Real.ofDigitsTerm (fun j ↦ cond (sn j) (2 : Fin 3) 0) i) =
        fun i : ℕ ↦ if n + 1 ≤ i then (2 : ℝ) * (1 / 3 : ℝ) ^ (i + 1) else 0 := by
      funext i
      by_cases hi : n + 1 ≤ i
      · simp [sn, hi, Real.ofDigitsTerm, div_eq_mul_inv, show n < i by omega]
      · simp [sn, hi, Real.ofDigitsTerm]
        omega
    rw [hfun, tail_geom_tsum (by norm_num) (by norm_num) (by norm_num), one_div_pow]
    have hpos3 : (0 : ℝ) < (3 : ℝ) ^ (n + 2) := by positivity
    rw [pow_succ']
    field_simp [hpos3.ne']
    ring
  have hsn_d : Real.ofDigits (fun i ↦ cond (sn i) (1 : Fin 2) 0) = 1 / (2 : ℝ) ^ (n + 1) := by
    rw [Real.ofDigits]
    have hfun : (fun i : ℕ ↦ Real.ofDigitsTerm (fun j ↦ cond (sn j) (1 : Fin 2) 0) i) =
        fun i : ℕ ↦ if n + 1 ≤ i then (1 : ℝ) * (1 / 2 : ℝ) ^ (i + 1) else 0 := by
      funext i
      by_cases hi : n + 1 ≤ i
      · simp [sn, hi, Real.ofDigitsTerm, div_eq_mul_inv, show n < i by omega]
      · simp [sn, hi, Real.ofDigitsTerm]
        omega
    rw [hfun, tail_geom_tsum (by norm_num) (by norm_num) (by norm_num), one_div_pow]
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 2) := by positivity
    rw [pow_succ']
    field_simp [hpos2.ne']
    ring
  have hcf_ge : 1 / (2 : ℝ) ^ (n + 1) ≤ TauCeti.cantorFunction z := by
    have := TauCeti.monotone_cantorFunction hn_le
    rwa [← hsn_t, TauCeti.cantorFunction_cantorSetEquivNatToBool_symm, hsn_d] at this
  have h23_nat : (2 : ℕ) ^ n ≤ 3 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have h23R : ((2 : ℝ) ^ n) ≤ (3 : ℝ) ^ n := by exact_mod_cast h23_nat
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hmul_le : (1 / 2 : ℝ) * z ≤ (1 / 2 : ℝ) * (1 / (3 : ℝ) ^ n) := by linarith
  have hid : (1 / 2 : ℝ) * (1 / (3 : ℝ) ^ n) = 1 / (2 * (3 : ℝ) ^ n) := by ring
  have hdiv : 1 / (2 * (3 : ℝ) ^ n) ≤ 1 / (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  linarith

/-- **Counterexample to Lemma `lem:grad and rsg` (`main.tex` lines 1039–1049)**:
For `f = TauCeti.cantorFunction` and `Q = B_1(0) \ cantorSet`, `f` is continuous on `B_1(0)`,
`Q` is open and of full Lebesgue measure in `B_1(0)`, and `f` is `C^∞` on `Q` with `∇f ≡ 0` on
`Q` (so `G_1(0) = {0}`), yet `1/2 ∈ ∂̂ f(0)`. -/
theorem erratum1_cantor_frechet_not_in_gradHull :
    let f : ℝ → ℝ := TauCeti.cantorFunction
    let Q : Set ℝ := Metric.ball 0 1 \ cantorSet
    ContinuousOn f (Metric.ball 0 1) ∧
    IsOpen Q ∧
    volume (Metric.ball 0 1 \ Q) = 0 ∧
    ContDiffOn ℝ 1 f Q ∧
    (1 / 2 : ℝ) ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (f z : EReal)) 0 ∧
    (1 / 2 : ℝ) ∉ gradHull f Q 1 0 := by
  dsimp only
  refine ⟨TauCeti.continuous_cantorFunction.continuousOn,
    Metric.isOpen_ball.sdiff isClosed_cantorSet, ?_, ?_, ?_, ?_⟩
  · refine measure_mono_null (fun x hx ↦ ?_) TauCeti.volume_cantorSet
    exact by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
  · intro x hx
    have hconst : ContDiffAt ℝ 1 (fun _ : ℝ ↦ TauCeti.cantorFunction x) x := contDiffAt_const
    exact (hconst.congr_of_eventuallyEq
      (TauCeti.cantorFunction_eventuallyEq_of_notMem hx.2)).contDiffWithinAt
  · rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, ?_⟩
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with z hz
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hz
    have hle := half_mul_le_cantorFunction_of_lt_one hz.2
    simp only [TauCeti.cantorFunction_zero, EReal.coe_zero, EReal.toReal_zero, sub_zero,
      innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
    rw [EReal.coe_le_coe_iff]
    have hpos : 0 ≤ c * ‖z‖ := mul_nonneg hc.le (norm_nonneg z)
    linarith
  · have hsub : gradHull TauCeti.cantorFunction (Metric.ball 0 1 \ cantorSet) 1 0 ⊆
        ({0} : Set ℝ) := by
      rw [gradHull_def]
      refine isClosed_singleton.closure_subset_iff.2 (convexHull_min ?_ (convex_singleton (0 : ℝ)))
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_singleton_iff]
      exact (TauCeti.hasDerivAt_cantorFunction_of_notMem hx.2.2).hasGradientAt.gradient
    intro hmem
    have h0 := hsub hmem
    rw [mem_singleton_iff] at h0
    norm_num at h0

/-! ### Erratum 2: `lem:stepsize` (`main.tex` lines 1448–1471) -/

/-- **Counterexample to Lemma `lem:stepsize` (`main.tex` lines 1448–1471)**:
For `f(x) = x ^ 2` at `x̄ = 1` with `β = γ = 1/2`, `m = 2`, and `ε = 2`, all standing assumptions
`ℋ` and all three regularity conditions in `(12)` hold at `x̄ = 1`, yet for every `δ > 0` and
every `τ ∈ (0, ε / 3)` there exists a nonempty open set `Vbar ⊆ ⋂_{x ∈ B_τ(1)} V_ε(1, x, δ)`
such that at `x = 1 ∈ B_τ(1)`, for every `y ∈ Vbar` and every `j : ℕ`, the Armijo inequality
`f(x + γ^j d) < f(x) - β γ^j ‖g‖` fails. -/
theorem erratum2_large_eps_no_armijo_step :
    let f : ℝ → ℝ := fun x ↦ x ^ 2
    let xbar : ℝ := 1
    let ε : ℝ := 2
    let β : ℝ := 1 / 2
    let γ : ℝ := 1 / 2
    SatisfiesHypothesisH f univ ∧
    IsACOnSegmentsOn f univ ∧
    (0 : ℝ) ∉ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar ∧
    (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar).Nonempty ∧
    (-projConvex (VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) xbar) 0 ∈
      interior (polarSet (innerErealClarkeHorizonSubdiff (fun z ↦ (f z : EReal)) xbar))) ∧
    ∀ δ > 0, ∀ τ ∈ Ioo (0 : ℝ) (ε / 3), ∃ Vbar : Set (Fin 2 → ℝ),
      IsOpen Vbar ∧ Vbar.Nonempty ∧
      (∀ x ∈ Metric.ball xbar τ, Vbar ⊆ approxDescentSet f univ 2 ε δ xbar x) ∧
      ∀ y ∈ Vbar,
        let g := projConvex (convexHull ℝ (range (fun i ↦ gradient f (y i)))) 0
        ∀ j : ℕ, f (xbar - β * (γ ^ j) * ‖g‖) ≤ f (xbar + (γ ^ j) • (-‖g‖⁻¹ • g)) := by
  dsimp only
  have hf_diff : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := fun x ↦ by
    simpa using (hasDerivAt_pow 2 x)
  have hf_grad : ∀ x : ℝ, gradient (fun z : ℝ ↦ z ^ 2) x = 2 * x := fun x ↦
    (hf_diff x).hasGradientAt.gradient
  have hf_cd : ContDiff ℝ 1 (fun z : ℝ ↦ z ^ 2) := contDiff_id.pow 2
  have hf_lip : LocallyLipschitz (fun z : ℝ ↦ z ^ 2) := fun z ↦ hf_cd.locallyLipschitz z
  have hclarke1 :
      VariationalAnalysis.innerErealClarkeSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1 = {2} := by
    rw [innerErealClarkeSubdiff_coe_eq_singleton_of_contDiff hf_cd 1, hf_grad]
    norm_num
  have hhor1 :
      innerErealClarkeHorizonSubdiff
        (fun z : ℝ ↦ ((z ^ 2 : ℝ) : EReal)) 1 = {0} := by
    rw [(horizonCone_innerErealClarkeSubdiff_eq ⟨2, hclarke1 ▸ mem_singleton 2⟩).symm, hclarke1]
    exact horizonCone_eq_singleton_zero_of_isBounded
      (singleton_nonempty 2) Bornology.isBounded_singleton
  refine ⟨⟨hf_cd.continuous, isOpen_univ, hf_cd.contDiffOn, by simp⟩,
    LocallyLipschitz.isACOnSegmentsOn hf_lip, ?_, ?_, ?_, ?_⟩
  · rw [hclarke1]; simp
  · rw [hclarke1]; exact singleton_nonempty 2
  · rw [hclarke1, hhor1]
    have hp : projConvex ({2} : Set ℝ) 0 = 2 :=
      projConvex_mem isClosed_singleton (convex_singleton 2) (singleton_nonempty 2) 0
    have hpol : polarSet ({0} : Set ℝ) = univ := by
      ext v; simp [mem_polarSet_iff]
    rw [hp, hpol, interior_univ]
    exact mem_univ _
  · intro δ hδ τ hτ
    let r : ℝ := min (1 / 4 : ℝ) (δ / 2)
    have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hδ)
    let Vbar : Set (Fin 2 → ℝ) := Set.pi univ (fun _ ↦ Ioo (-r) (-r / 2))
    refine ⟨Vbar, isOpen_set_pi finite_univ (fun _ _ ↦ isOpen_Ioo),
      ⟨fun _ ↦ -3 * r / 4, fun _ _ ↦ ⟨by linarith, by linarith⟩⟩, ?_, ?_⟩
    · intro x hx y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
      have hrho_nonneg : 0 ≤ rhoEps (fun z : ℝ ↦ z ^ 2) univ 2 1 := Metric.infDist_nonneg
      refine ⟨fun i _ ↦ ⟨?_, mem_univ _⟩, ?_⟩
      · obtain ⟨hy1, hy2⟩ := hy i (mem_univ i)
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        have hr_le : r ≤ 1 / 4 := min_le_left _ _
        refine ⟨by linarith [hτ.2], by linarith [hτ.2]⟩
      · have hmem_ch : gradient (fun z : ℝ ↦ z ^ 2) (y 0) ∈
            convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i))) :=
          subset_convexHull ℝ _ (mem_range_self 0)
        have hdist_le : Metric.infDist 0
            (convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)))) ≤
            dist 0 (gradient (fun z : ℝ ↦ z ^ 2) (y 0)) :=
          Metric.infDist_le_dist_of_mem hmem_ch
        obtain ⟨hy01, hy02⟩ := hy 0 (mem_univ 0)
        rw [hf_grad, dist_zero_left, Real.norm_eq_abs, abs_of_neg (by linarith)] at hdist_le
        have hr_le_d : r ≤ δ / 2 := min_le_right _ _
        linarith
    · intro y hy
      set K : Set ℝ := convexHull ℝ (range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)))
      have hKne : K.Nonempty := ⟨gradient (fun z : ℝ ↦ z ^ 2) (y 0),
        subset_convexHull ℝ _ (mem_range_self 0)⟩
      have hKcl : IsClosed K := ((Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)).isClosed
      have hKconv : Convex ℝ K := convex_convexHull ℝ _
      have hg_mem : projConvex K 0 ∈ K := projConvex_mem hKcl hKconv hKne 0
      have hK_neg : ∀ v ∈ K, v < 0 := by
        have hsub : range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)) ⊆ Iio 0 := by
          rintro _ ⟨i, rfl⟩
          dsimp only
          rw [hf_grad, mem_Iio]
          have := (hy i (mem_univ i)).2
          linarith
        exact convexHull_min hsub (convex_Iio (0 : ℝ))
      have hK_gt : ∀ v ∈ K, -1 / 2 < v := by
        have hsub : range (fun i : Fin 2 ↦ gradient (fun z : ℝ ↦ z ^ 2) (y i)) ⊆ Ioi (-1 / 2) := by
          rintro _ ⟨i, rfl⟩
          dsimp only
          rw [hf_grad, mem_Ioi]
          have := (hy i (mem_univ i)).1
          have hr_le : r ≤ 1 / 4 := min_le_left _ _
          linarith
        exact convexHull_min hsub (convex_Ioi (-1 / 2 : ℝ))
      have hg_neg : projConvex K 0 < 0 := hK_neg _ hg_mem
      have hg_gt : -1 / 2 < projConvex K 0 := hK_gt _ hg_mem
      have hg_norm : ‖projConvex K 0‖ = -projConvex K 0 := Real.norm_of_nonpos hg_neg.le
      have hdir : -‖projConvex K 0‖⁻¹ • projConvex K 0 = (1 : ℝ) := by
        rw [smul_eq_mul, hg_norm]
        have hne : projConvex K 0 ≠ 0 := hg_neg.ne
        field_simp [hne]
      intro j
      rw [hdir, smul_eq_mul, mul_one]
      have ht_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j := by positivity
      have ht_le1 : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hgn_nn : 0 ≤ ‖projConvex K 0‖ := norm_nonneg _
      have hgn_le : ‖projConvex K 0‖ ≤ 1 / 2 := by linarith
      let u : ℝ := 1 / 2 * (1 / 2 : ℝ) ^ j * ‖projConvex K 0‖
      have hu_nn : 0 ≤ u := by positivity
      have hu_le1 : u ≤ 1 := by
        change 1 / 2 * (1 / 2 : ℝ) ^ j * ‖projConvex K 0‖ ≤ 1
        have h1 : 1 / 2 * (1 / 2 : ℝ) ^ j * ‖projConvex K 0‖ ≤ 1 / 2 * 1 * (1 / 2) := by
          gcongr
        linarith
      have hle1 : (1 - u) ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      have hge1 : (1 : ℝ) ≤ (1 + (1 / 2) ^ j) ^ 2 := by nlinarith
      have hle1' : (1 - 1 / 2 * (1 / 2 : ℝ) ^ j * ‖projConvex K 0‖) ^ 2 ≤ 1 := hle1
      linarith

/-! ### Erratum 3: `cor:convergence1` (c) (`main.tex` line 1688) -/

private noncomputable def asymCubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.rpow x (1 / 3 : ℝ) else 10 * Real.rpow (-x) (1 / 3 : ℝ)

private lemma asymCubeRoot_nonneg (x : ℝ) : 0 ≤ asymCubeRoot x := by
  dsimp [asymCubeRoot]; split_ifs
  · exact Real.rpow_nonneg (by linarith) _
  · exact mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)

private lemma asymCubeRoot_continuous : Continuous asymCubeRoot := by
  have heq : asymCubeRoot = fun x ↦
      Real.rpow (max x 0) (1 / 3 : ℝ) + 10 * Real.rpow (max (-x) 0) (1 / 3 : ℝ) := by
    funext x; dsimp [asymCubeRoot]; split_ifs with hx
    · have h1 : max x 0 = x := max_eq_left hx
      have h2 : max (-x) 0 = 0 := max_eq_right (by linarith)
      simp [h1, h2]
    · push Not at hx
      have h1 : max x 0 = 0 := max_eq_right hx.le
      have h2 : max (-x) 0 = -x := max_eq_left (by linarith)
      simp [h1, h2]
  rw [heq]
  exact ((Real.continuous_rpow_const (by norm_num)).comp (continuous_id.max continuous_const)).add
    (continuous_const.mul
      ((Real.continuous_rpow_const (by norm_num)).comp (continuous_neg.max continuous_const)))

private lemma asymCubeRoot_hasDerivAt_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt asymCubeRoot ((1 / 3 : ℝ) * Real.rpow x (-2 / 3 : ℝ)) x := by
  have heq : asymCubeRoot =ᶠ[𝓝 x] fun z : ℝ ↦ Real.rpow z (1 / 3 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    simp [asymCubeRoot, hz.le]
  have hd :=
    (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hx.ne')).congr_of_eventuallyEq heq
  refine hd.congr_deriv ?_
  norm_num

private lemma asymCubeRoot_hasDerivAt_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt asymCubeRoot (-(10 / 3 : ℝ) * Real.rpow (-x) (-2 / 3 : ℝ)) x := by
  have heq : asymCubeRoot =ᶠ[𝓝 x] fun z : ℝ ↦ 10 * Real.rpow (-z) (1 / 3 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with z hz
    simp [asymCubeRoot, not_le.2 hz]
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.rpow (-z) (1 / 3 : ℝ))
      ((1 / 3 : ℝ) * Real.rpow (-x) (1 / 3 - 1) * (-1)) x := by
    change HasDerivAt ((fun u : ℝ ↦ Real.rpow u (1 / 3 : ℝ)) ∘ fun z : ℝ ↦ -z) _ x
    exact (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl (neg_pos.2 hx).ne')).comp
      x (hasDerivAt_id x).neg
  refine ((h1.const_mul 10).congr_of_eventuallyEq heq).congr_deriv ?_
  norm_num; ring

private lemma asymCubeRoot_hypothesisH : SatisfiesHypothesisH asymCubeRoot ({0}ᶜ : Set ℝ) where
  continuous_f := asymCubeRoot_continuous
  isOpen_D := isOpen_compl_singleton
  contDiffOn_D := by
    intro x hx
    rw [mem_compl_iff, mem_singleton_iff] at hx
    rcases lt_trichotomy x 0 with hneg | rfl | hpos
    · have heq : asymCubeRoot =ᶠ[𝓝 x] fun z : ℝ ↦ 10 * Real.rpow (-z) (1 / 3 : ℝ) := by
        filter_upwards [Iio_mem_nhds hneg] with z hz
        simp [asymCubeRoot, not_le.2 hz]
      have hcd : ContDiffAt ℝ 1 (fun z : ℝ ↦ 10 * Real.rpow (-z) (1 / 3 : ℝ)) x :=
        contDiffAt_const.mul
          ((Real.contDiffAt_rpow_const (Or.inl (neg_pos.2 hneg).ne')).comp x contDiffAt_id.neg)
      exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
    · exact absurd rfl hx
    · have heq : asymCubeRoot =ᶠ[𝓝 x] fun z : ℝ ↦ Real.rpow z (1 / 3 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hpos] with z hz
        simp [asymCubeRoot, hz.le]
      have hcd : ContDiffAt ℝ 1 (fun z : ℝ ↦ Real.rpow z (1 / 3 : ℝ)) x :=
        Real.contDiffAt_rpow_const (Or.inl hpos.ne')
      exact (hcd.congr_of_eventuallyEq heq).contDiffWithinAt
  ae_mem_D := by simp

private lemma zero_mem_asymCubeRoot_innerErealClarkeSubdiff_zero :
    (0 : ℝ) ∈ VariationalAnalysis.innerErealClarkeSubdiff
      (fun z ↦ (asymCubeRoot z : EReal)) 0 := by
  have h0_frechet : (0 : ℝ) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun z ↦ (asymCubeRoot z : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ⟨1, zero_lt_one, fun y _ ↦ ?_⟩⟩
    have h00 : asymCubeRoot 0 = 0 := by simp [asymCubeRoot]
    rw [h00, EReal.coe_zero, EReal.toReal_zero, zero_add, inner_zero_left, sub_zero, zero_sub]
    rw [EReal.coe_le_coe_iff]
    have hnonneg : 0 ≤ asymCubeRoot y := asymCubeRoot_nonneg y
    have heps_nn : 0 ≤ ε * ‖y‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith
  have h0_lim : (0 : ℝ) ∈ VariationalAnalysis.innerLimitingSubdiff
      (fun z ↦ (asymCubeRoot z : EReal)) 0 :=
    VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ h0_frechet
  have h0_hzn : (0 : ℝ) ∈ VariationalAnalysis.innerHorizonSubdiff
      (fun z ↦ (asymCubeRoot z : EReal)) 0 := by
    rw [VariationalAnalysis.mem_innerHorizonSubdiff_iff_exists_seq]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun _ ↦ 0, fun _ ↦ 0,
      fun n ↦ (1 : ℝ) / ((n : ℝ) + 1), fun _ ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat,
      fun _ ↦ h0_frechet, tendsto_const_nhds, ?_, by simp⟩
    have h00 : asymCubeRoot 0 = 0 := by simp [asymCubeRoot]
    simp [h00]
  have hlsc : VariationalAnalysis.IsLocallyLowerSemicontinuousAt
      (fun z ↦ (asymCubeRoot z : EReal)) 0 :=
    isLocallyLowerSemicontinuousAt_coe_of_continuousOn isOpen_univ (mem_univ 0)
      asymCubeRoot_continuous.continuousOn
  rw [VariationalAnalysis.innerErealClarkeSubdiff_eq_closure_convexHull_add hlsc]
  refine subset_closure ?_
  have hmem : (0 : ℝ) + 0 ∈
      convexHull ℝ (VariationalAnalysis.innerLimitingSubdiff
        (fun z ↦ (asymCubeRoot z : EReal)) 0) +
      convexHull ℝ (VariationalAnalysis.innerHorizonSubdiff
        (fun z ↦ (asymCubeRoot z : EReal)) 0) :=
    Set.add_mem_add (subset_convexHull ℝ _ h0_lim) (subset_convexHull ℝ _ h0_hzn)
  simpa only [add_zero] using hmem

/-- **Counterexample to Corollary `cor:convergence1` (c) (`main.tex` line 1688)**:
For `f(x) = if 0 ≤ x then x ^ (1/3) else 10 * (-x) ^ (1/3)` (`D = {0}ᶜ`) with `ε_{opt} = 1`,
`ν_{opt} = 1/5`, `ε_0 = 4`, `ν_0 = 1/4`, `θ_ε = 1/2`, `θ_ν = 6/7`, and `x^0 = 2`, there exists a
valid `GSRun f D P` that executes two initial null steps while `ε_k > ε_{opt}` (reducing
`ν_2 = 9/49 < 1/5 = ν_{opt}`), followed by an infinite Armijo trajectory converging to `0`
(where `0 ∈ ∂_C f(0)`), so outcomes `(a)` and `(b)` fail while outcome `(c)` holds with
`ν_k = 9/49 < ν_{opt}` for all `k ≥ 2`. -/
theorem erratum3_pos_tol_nubar_below_nuOpt :
    let f : ℝ → ℝ :=
      fun x ↦ if 0 ≤ x then Real.rpow x (1 / 3 : ℝ) else 10 * Real.rpow (-x) (1 / 3 : ℝ)
    let D : Set ℝ := ({0} : Set ℝ)ᶜ
    let P : GSParams ℝ := {
      epsOpt := 1, nuOpt := 1 / 5, eps0 := 4, nu0 := 1 / 4, m := 2,
      beta := 1 / 2, gamma := 1 / 2, thetaEps := 1 / 2, thetaNu := 6 / 7,
      hm := by simp, hepsOpt := by norm_num, hnuOpt := by norm_num,
      heps0 := by norm_num, heps0_pos := by norm_num, hnu0 := by norm_num,
      hbeta := ⟨by norm_num, by norm_num⟩, hgamma := ⟨by norm_num, by norm_num⟩,
      hthetaEps := ⟨by norm_num, by norm_num⟩, hthetaNu := ⟨by norm_num, by norm_num⟩
    }
    ∃ R : GSRun f D P,
      SatisfiesHypothesisH f D ∧
      0 < P.epsOpt ∧ 0 < P.nuOpt ∧
      P.thetaEps ∈ Ioo (0 : ℝ) 1 ∧ P.thetaNu ∈ Ioo (0 : ℝ) 1 ∧
      (∀ k i, R.active k → R.sample k i ∈ D) ∧
      (∀ k, R.active k) ∧
      (∀ k, 0 ≤ f (R.x k)) ∧
      Tendsto R.x atTop (𝓝 0) ∧
      (0 : ℝ) ∈ VariationalAnalysis.innerErealClarkeSubdiff (fun z ↦ (f z : EReal)) 0 ∧
      (∀ k ≥ 2, R.nu k = 9 / 49) ∧
      (9 / 49 : ℝ) < P.nuOpt := by
  dsimp only
  change ∃ R : GSRun asymCubeRoot ({0} : Set ℝ)ᶜ _,
    SatisfiesHypothesisH asymCubeRoot ({0} : Set ℝ)ᶜ ∧ _
  let xSeq : ℕ → ℝ := fun k ↦ if k ≤ 2 then 2 else (1 / 2 : ℝ) ^ (k - 3)
  let epsSeq : ℕ → ℝ := fun k ↦ if k = 0 then 4 else if k = 1 then 2 else 1
  let nuSeq : ℕ → ℝ := fun k ↦ if k = 0 then 1 / 4 else if k = 1 then 3 / 14 else 9 / 49
  let tSeq : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else if k = 2 then 1 else (1 / 2 : ℝ) ^ (k - 3)
  let gSeq : ℕ → ℝ := fun k ↦ gradient asymCubeRoot (xSeq k)
  have hxSeq_pos : ∀ k, 0 < xSeq k := by
    intro k; dsimp [xSeq]; split_ifs <;> positivity
  have hgSeq_eq : ∀ k, gSeq k = (1 / 3 : ℝ) * Real.rpow (xSeq k) (-2 / 3 : ℝ) := fun k ↦
    (asymCubeRoot_hasDerivAt_pos (hxSeq_pos k)).hasGradientAt.gradient
  have hg2_bounds : 1 / 5 < gradient asymCubeRoot 2 ∧ gradient asymCubeRoot 2 < 3 / 14 := by
    rw [(asymCubeRoot_hasDerivAt_pos (by norm_num : (0 : ℝ) < 2)).hasGradientAt.gradient]
    have hrp_pos : 0 < Real.rpow (2 : ℝ) (-2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hrp_cube : Real.rpow (2 : ℝ) (-2 / 3 : ℝ) ^ (3 : ℕ) = 1 / 4 := by
      have h1 : Real.rpow (Real.rpow (2 : ℝ) (-2 / 3 : ℝ)) (3 : ℝ) =
          Real.rpow (2 : ℝ) (-2 / 3 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      have hm : Real.rpow (Real.rpow (2 : ℝ) (-2 / 3 : ℝ)) (3 : ℝ) =
          Real.rpow (2 : ℝ) ((-2 / 3 : ℝ) * 3) :=
        (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (-2 / 3 : ℝ) 3).symm
      rw [← h1, hm]
      have heq_exp : (-2 / 3 : ℝ) * 3 = -(2 : ℝ) := by norm_num
      have hr2 : Real.rpow (2 : ℝ) (-2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by
        change (2 : ℝ) ^ (-2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (2 : ℝ), Real.rpow_two]
      rw [heq_exp, hr2]; norm_num
    simp only [starRingEnd_apply, star_trivial]
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (Real.rpow (2 : ℝ) (-2 / 3 : ℝ)),
        sq_nonneg (Real.rpow (2 : ℝ) (-2 / 3 : ℝ) - 3 / 5)]
    · nlinarith [sq_nonneg (Real.rpow (2 : ℝ) (-2 / 3 : ℝ)),
        sq_nonneg (Real.rpow (2 : ℝ) (-2 / 3 : ℝ) - 9 / 14)]
  have hg_gt_fifth : ∀ k ≥ 2, 1 / 5 < gSeq k := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hgt2
    · dsimp [gSeq, xSeq]; norm_num; exact hg2_bounds.1
    · rw [hgSeq_eq k]
      have hx_le1 : xSeq k ≤ 1 := by
        dsimp [xSeq]; simp only [not_le.2 (by omega : 2 < k), ↓reduceIte]
        exact pow_le_one₀ (by norm_num) (by norm_num)
      have hge1 : 1 ≤ Real.rpow (xSeq k) (-2 / 3 : ℝ) := by
        have hneg_eq : (-2 / 3 : ℝ) = -(2 / 3 : ℝ) := by norm_num
        have hrneg : Real.rpow (xSeq k) (-(2 / 3 : ℝ)) =
            (Real.rpow (xSeq k) (2 / 3 : ℝ))⁻¹ :=
          Real.rpow_neg (hxSeq_pos k).le (2 / 3 : ℝ)
        rw [hneg_eq, hrneg]
        exact (one_le_inv₀ (Real.rpow_pos_of_pos (hxSeq_pos k) _)).2
          (Real.rpow_le_one (hxSeq_pos k).le hx_le1 (by norm_num))
      linarith
  let P : GSParams ℝ := {
    epsOpt := 1, nuOpt := 1 / 5, eps0 := 4, nu0 := 1 / 4, m := 2,
    beta := 1 / 2, gamma := 1 / 2, thetaEps := 1 / 2, thetaNu := 6 / 7,
    hm := by simp, hepsOpt := by norm_num, hnuOpt := by norm_num,
    heps0 := by norm_num, heps0_pos := by norm_num, hnu0 := by norm_num,
    hbeta := ⟨by norm_num, by norm_num⟩, hgamma := ⟨by norm_num, by norm_num⟩,
    hthetaEps := ⟨by norm_num, by norm_num⟩, hthetaNu := ⟨by norm_num, by norm_num⟩
  }
  let R : GSRun asymCubeRoot ({0} : Set ℝ)ᶜ P := {
    x := xSeq
    sample := fun k _ ↦ xSeq k
    g := gSeq
    eps := epsSeq
    nu := nuSeq
    t := tSeq
    active := fun _ ↦ True
    hx0 := by simp [xSeq]
    heps0 := by simp [epsSeq, P]
    hnu0 := by simp [nuSeq, P]
    hactive0 := trivial
    hsample_ball := fun k _ _ ↦ by
      rw [Metric.mem_closedBall, dist_self]
      dsimp [epsSeq]; split_ifs <;> norm_num
    hg_def := fun k _ ↦ by
      have hset : insert (gradient asymCubeRoot (xSeq k))
          (range (fun _ : Fin P.m ↦ gradient asymCubeRoot (xSeq k))) =
          {gradient asymCubeRoot (xSeq k)} := by
        ext v; simp
      rw [hset, convexHull_singleton]
      exact (projConvex_mem isClosed_singleton (convex_singleton _) (singleton_nonempty _) 0).symm
    hactive_succ := fun k ↦ by
      refine ⟨fun _ ↦ ⟨trivial, fun _ ↦ (hxSeq_pos k).ne', ?_⟩, fun _ ↦ trivial⟩
      rintro (hgrad0 | ⟨hgn, hepsn⟩)
      · have hpos : 0 < gSeq k := by
          by_cases hk2 : k ≤ 1
          · have : xSeq k = 2 := by dsimp [xSeq]; simp [show k ≤ 2 by omega]
            dsimp [gSeq]; rw [this]; linarith [hg2_bounds.1]
          · linarith [hg_gt_fifth k (by omega)]
        exact hpos.ne' hgrad0
      · by_cases hk0 : k = 0
        · subst hk0; simp [epsSeq, P] at hepsn
        · by_cases hk1 : k = 1
          · subst hk1; simp [epsSeq, P] at hepsn
          · have hgt := hg_gt_fifth k (by omega)
            rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hgn
            dsimp [P] at hgn
            linarith
    hstep_null := fun k _ hgn ↦ by
      have hk_lt2 : k < 2 := by
        by_contra hge2
        push Not at hge2
        have hgt := hg_gt_fifth k hge2
        rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at hgn
        have hnu_le : nuSeq k ≤ 9 / 49 := by
          dsimp [nuSeq]; split_ifs <;> first | omega | norm_num
        linarith
      interval_cases k
      · simp [nuSeq, epsSeq, tSeq, xSeq, P]; norm_num
      · simp [nuSeq, epsSeq, tSeq, xSeq, P]; norm_num
    hstep_armijo := fun k _ hnu_lt ↦ by
      have hk_ge2 : 2 ≤ k := by
        by_contra hlt2
        push Not at hlt2
        interval_cases k
        · dsimp [gSeq, xSeq, nuSeq] at hnu_lt
          norm_num at hnu_lt
          rw [abs_of_pos (by linarith [hg2_bounds.1])] at hnu_lt
          linarith [hg2_bounds.2]
        · dsimp [gSeq, xSeq, nuSeq] at hnu_lt
          norm_num at hnu_lt
          rw [abs_of_pos (by linarith [hg2_bounds.1])] at hnu_lt
          linarith [hg2_bounds.2]
      have hg_pos : 0 < gSeq k := by linarith [hg_gt_fifth k hk_ge2]
      have hdir : -‖gSeq k‖⁻¹ • gSeq k = (-1 : ℝ) := by
        rw [smul_eq_mul, Real.norm_of_nonneg hg_pos.le]
        field_simp [hg_pos.ne']
      have hnu_eq : nuSeq (k + 1) = nuSeq k := by
        dsimp [nuSeq]; split_ifs <;> first | rfl | omega
      have heps_eq : epsSeq (k + 1) = epsSeq k := by
        dsimp [epsSeq]; split_ifs <;> first | rfl | omega
      rcases eq_or_lt_of_le hk_ge2 with rfl | hk_gt2
      · have hf2 : (5 / 4 : ℝ) ≤ asymCubeRoot 2 := by
          simp only [asymCubeRoot, show (0 : ℝ) ≤ 2 by norm_num, ↓reduceIte]
          have hcube : Real.rpow (2 : ℝ) (1 / 3 : ℝ) ^ (3 : ℕ) = 2 := by
            have h1 : Real.rpow (Real.rpow (2 : ℝ) (1 / 3 : ℝ)) (3 : ℝ) =
                Real.rpow (2 : ℝ) (1 / 3 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
            have hm : Real.rpow (Real.rpow (2 : ℝ) (1 / 3 : ℝ)) (3 : ℝ) =
                Real.rpow (2 : ℝ) ((1 / 3 : ℝ) * 3) :=
              (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) (1 / 3 : ℝ) 3).symm
            rw [← h1, hm]
            norm_num
          have hrp_nn : 0 ≤ Real.rpow (2 : ℝ) (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
          nlinarith [sq_nonneg (Real.rpow (2 : ℝ) (1 / 3 : ℝ)),
            sq_nonneg (Real.rpow (2 : ℝ) (1 / 3 : ℝ) - 5 / 4)]
        have hg2_lt : gSeq 2 < 3 / 14 := by
          dsimp [gSeq, xSeq]; norm_num; exact hg2_bounds.2
        refine ⟨hnu_eq, heps_eq, ⟨0, ?_, ?_, fun j' hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩,
          ?_, fun _ ↦ ?_, ?_, ?_⟩
        · simp [tSeq, P]
        · rw [hdir]
          have ht : tSeq 2 = 1 := by simp [tSeq]
          have hx2 : xSeq 2 = 2 := by simp [xSeq]
          rw [ht, hx2, smul_eq_mul, one_mul, Real.norm_of_nonneg hg_pos.le]
          have hf1 : asymCubeRoot (2 + -1) = 1 := by
            have : (2 : ℝ) + -1 = 1 := by norm_num
            rw [this]; simp [asymCubeRoot]
          dsimp [P]; ring_nf at hf1 ⊢; linarith
        · exact (hxSeq_pos 3).ne'
        · rw [hdir]
          have ht : tSeq 2 = 1 := by simp [tSeq]
          have hx2 : xSeq 2 = 2 := by simp [xSeq]
          have hx3 : xSeq 3 = 1 := by simp [xSeq]
          rw [ht, hx2, hx3, smul_eq_mul]; norm_num
        · have ht : tSeq 2 = 1 := by simp [tSeq]
          have hx2 : xSeq 2 = 2 := by simp [xSeq]
          have hx3 : xSeq 3 = 1 := by simp [xSeq]
          rw [ht, hx2, hx3, Real.norm_of_nonneg hg_pos.le]
          have hf1 : asymCubeRoot 1 = 1 := by simp [asymCubeRoot]
          dsimp [P]; ring_nf at hf1 ⊢; linarith
        · rw [hdir]
          have ht : tSeq 2 = 1 := by simp [tSeq]
          have hx2 : xSeq 2 = 2 := by simp [xSeq]
          have hx3 : xSeq 3 = 1 := by simp [xSeq]
          rw [ht, hx2, hx3, smul_eq_mul]
          norm_num [epsSeq]
      · have hx_eq : xSeq k = (1 / 2 : ℝ) ^ (k - 3) := by
          dsimp [xSeq]; simp [not_le.2 hk_gt2]
        have ht_eq : tSeq k = (1 / 2 : ℝ) ^ (k - 3) := by
          dsimp [tSeq]; simp [not_le.2 (by omega : 1 < k), show k ≠ 2 by omega]
        have hx_next : xSeq (k + 1) = (1 / 2 : ℝ) ^ (k - 2) := by
          dsimp [xSeq]; simp [not_le.2 (by omega : 2 < k + 1), show k + 1 - 3 = k - 2 by omega]
        have hstep_zero : xSeq k + tSeq k • (-‖gSeq k‖⁻¹ • gSeq k) = 0 := by
          rw [hdir, hx_eq, ht_eq, smul_eq_mul]; ring
        have hprod_eq : xSeq k * gSeq k = (1 / 3 : ℝ) * asymCubeRoot (xSeq k) := by
          rw [hgSeq_eq k]
          have hxp := hxSeq_pos k
          simp only [asymCubeRoot, hxp.le, ↓reduceIte]
          have hrp : xSeq k * Real.rpow (xSeq k) (-2 / 3 : ℝ) = Real.rpow (xSeq k) (1 / 3 : ℝ) := by
            have h1 : Real.rpow (xSeq k) 1 * Real.rpow (xSeq k) (-2 / 3 : ℝ) =
                Real.rpow (xSeq k) (1 + (-2 / 3 : ℝ)) := (Real.rpow_add hxp 1 (-2 / 3 : ℝ)).symm
            have h1' : Real.rpow (xSeq k) (1 : ℝ) = xSeq k := Real.rpow_one (xSeq k)
            rw [h1'] at h1
            convert h1 using 2
            norm_num
          rw [← mul_assoc, mul_comm (xSeq k) (1 / 3 : ℝ), mul_assoc, hrp]
        have hf_pos : 0 < asymCubeRoot (xSeq k) := by
          have hxp := hxSeq_pos k
          simp only [asymCubeRoot, hxp.le, ↓reduceIte]
          exact Real.rpow_pos_of_pos hxp _
        refine ⟨hnu_eq, heps_eq, ⟨k - 3, ?_, ?_, ?_⟩, ?_, fun h0 ↦ ?_, ?_, ?_⟩
        · dsimp [P]; exact ht_eq
        · rw [hstep_zero, Real.norm_of_nonneg hg_pos.le, ht_eq, ← hx_eq]
          have hf0 : asymCubeRoot 0 = 0 := by simp [asymCubeRoot]
          rw [hf0]; dsimp [P]; ring_nf at hprod_eq ⊢; linarith
        · intro j' hj'
          rw [hdir, smul_eq_mul, mul_neg_one, Real.norm_of_nonneg hg_pos.le]
          dsimp [P]
          have hpow_ge : 2 * xSeq k ≤ (1 / 2 : ℝ) ^ j' := by
            rw [hx_eq]
            have h1 : (1 / 2 : ℝ) ^ (k - 3) ≤ (1 / 2 : ℝ) ^ (j' + 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            rw [pow_succ'] at h1; linarith
          have hneg_arg : xSeq k + -((1 / 2 : ℝ) ^ j') < 0 := by linarith [hxSeq_pos k]
          have harg_ge : xSeq k ≤ -((xSeq k) + -((1 / 2 : ℝ) ^ j')) := by linarith
          have hf_ge : 10 * asymCubeRoot (xSeq k) ≤
              asymCubeRoot (xSeq k + -((1 / 2 : ℝ) ^ j')) := by
            have hxp := hxSeq_pos k
            simp only [asymCubeRoot, hxp.le, not_le.2 hneg_arg, ↓reduceIte]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hxp.le harg_ge (by norm_num)) (by norm_num)
          have hnn : 0 ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ j' * gSeq k := by positivity
          linarith
        · exact (hxSeq_pos (k + 1)).ne'
        · rw [hstep_zero, mem_compl_iff, mem_singleton_iff] at h0
          exact absurd rfl h0
        · have hhalf_cbrt : Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) ≤ 4 / 5 := by
            have hcube : Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) ^ (3 : ℕ) = 1 / 2 := by
              have h1 : Real.rpow (Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ)) (3 : ℝ) =
                  Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
              have hm : Real.rpow (Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ)) (3 : ℝ) =
                  Real.rpow (1 / 2 : ℝ) ((1 / 3 : ℝ) * 3) :=
                (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 / 3 : ℝ) 3).symm
              rw [← h1, hm]; norm_num
            have hrp_nn : 0 ≤ Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
            nlinarith [sq_nonneg (Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ)),
              sq_nonneg (Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) - 4 / 5)]
          have hx_step : xSeq (k + 1) = (1 / 2 : ℝ) * xSeq k := by
            rw [hx_next, hx_eq]
            have hexp : k - 2 = (k - 3) + 1 := by omega
            rw [hexp, pow_succ']
          have hf_next_le : asymCubeRoot (xSeq (k + 1)) ≤ (4 / 5 : ℝ) * asymCubeRoot (xSeq k) := by
            have hxp1 := hxSeq_pos (k + 1)
            have hxp := hxSeq_pos k
            simp only [asymCubeRoot, hxp1.le, hxp.le, ↓reduceIte]
            have hmul_rp : Real.rpow (xSeq (k + 1)) (1 / 3 : ℝ) =
                Real.rpow (1 / 2 : ℝ) (1 / 3 : ℝ) * Real.rpow (xSeq k) (1 / 3 : ℝ) := by
              rw [hx_step]
              exact Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hxp.le
            rw [hmul_rp]
            exact mul_le_mul_of_nonneg_right hhalf_cbrt (Real.rpow_nonneg hxp.le _)
          rw [Real.norm_of_nonneg hg_pos.le, ht_eq, ← hx_eq]
          dsimp [P]
          linarith [hf_next_le, hprod_eq, hf_pos]
        · rw [hstep_zero, zero_sub, norm_neg, hx_next, ht_eq]
          have heps_k : epsSeq k = 1 := by
            dsimp [epsSeq]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega]
          rw [heps_k]
          have hle1 : (1 / 2 : ℝ) ^ (k - 2) ≤ (1 / 2 : ℝ) ^ (k - 3) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          have hle2 : (1 / 2 : ℝ) ^ (k - 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          rw [Real.norm_of_nonneg (by positivity)]
          exact le_min hle1 hle2
  }
  refine ⟨R, asymCubeRoot_hypothesisH, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩,
    fun k _ _ ↦ (hxSeq_pos k).ne', fun _ ↦ trivial,
    fun k ↦ asymCubeRoot_nonneg (xSeq k), ?_, zero_mem_asymCubeRoot_innerErealClarkeSubdiff_zero,
    fun k hk ↦ by dsimp [R, nuSeq]; simp [show k ≠ 0 by omega, show k ≠ 1 by omega],
    by norm_num⟩
  have ht : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k - 3)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_sub_atTop_nat 3)
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  dsimp [R, xSeq]
  rw [ite_eq_right_iff.2 (fun h ↦ by omega)]

end ErrataAndNonVacuity

end Papers.arxiv_2107_04918
