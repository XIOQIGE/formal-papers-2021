module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hai Le, Alexei Novikov, "Thresholding
   Greedy Pursuit for Sparse Recovery Problems", arXiv:2103.11893 (v1),
   https://arxiv.org/abs/2103.11893. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11893.Deterministic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import Papers.arxiv_2103_11893.ExactRecoveryBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Probability.Distributions.Beta.Cdf
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Erratum Counterexample for Theorem 1.2 of `arXiv:2103.11893v1`

Constructive probabilistic counterexample showing that the sample-complexity condition
`M c₀ √(log N) / √N ≤ 1 / 4` cannot be omitted from Theorem 1.2, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2103_11893

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace NNReal Matrix

noncomputable section

private noncomputable def complexToRealIsometryLocal (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ (ι ⊕ ι) where
  toFun z := TauCeti.complexToRealEuclidean ι z.ofLp
  invFun x := WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm x)
  left_inv z := by
    change WithLp.toLp 2 ((TauCeti.complexToRealEuclidean ι).symm
      (TauCeti.complexToRealEuclidean ι z.ofLp)) = z
    simp
  right_inv x := (TauCeti.complexToRealEuclidean ι).apply_symm_apply x
  map_add' z w := map_add (TauCeti.complexToRealEuclidean ι) z.ofLp w.ofLp
  map_smul' r z := map_smul (TauCeti.complexToRealEuclidean ι) r z.ofLp
  norm_map' z := by
    have hsq : ‖TauCeti.complexToRealEuclidean ι z.ofLp‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, TauCeti.inner_complexToRealEuclidean, dotProduct_comm,
        ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma uniformSphereMeasure_coord_eq_zero {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).real
      {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
        (u : EuclideanSpace ℂ (Fin N)) i = 0} = 0 := by
  let s : Finset (Fin N ⊕ Fin N) := {Sum.inl i, Sum.inr i}
  have hs_ne : Sum.inl i ≠ Sum.inr i := by simp
  have hs_pos : s.Nonempty := ⟨Sum.inl i, by simp [s]⟩
  let j : Fin N := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hji : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [j] at hv
    split_ifs at hv with hi <;> omega
  have hsc_pos : sᶜ.Nonempty := ⟨Sum.inl j, by simp [s, hji]⟩
  have hs_card : s.card = 2 := Finset.card_pair hs_ne
  have hsc_card : sᶜ.card = 2 * (N - 1) := by
    rw [Finset.card_compl, Fintype.card_sum, Fintype.card_fin, hs_card]
    omega
  have hbeta := TauCeti.Probability.map_sum_sq_uniformSphereMeasure (ι := Fin N ⊕ Fin N)
    hs_pos hsc_pos
  rw [hs_card, hsc_card] at hbeta
  have h1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have h2 : ((2 * (N - 1) : ℕ) : ℝ) / 2 = (N : ℝ) - 1 := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast
    ring
  rw [h1, h2] at hbeta
  let φ := complexToRealIsometryLocal (Fin N)
  let gφ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) 1 :=
    Subtype.map φ fun x hx ↦ by simpa using hx
  have hgφ_meas : Measurable gφ := φ.continuous.measurable.subtype_map _
  have hmap_φ : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).map gφ =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin N ⊕ Fin N)) :=
    φ.map_uniformSphereMeasure
  have hsub : {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 |
      (u : EuclideanSpace ℂ (Fin N)) i = 0} ⊆
      gφ ⁻¹' ((fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) 1 ↦
        ∑ k ∈ s, ((y : EuclideanSpace ℝ (Fin N ⊕ Fin N)) k) ^ 2) ⁻¹' {0}) := by
    intro u hu
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, gφ, Subtype.map_coe,
      s, Finset.sum_pair hs_ne] at hu ⊢
    have hre : (φ (u : EuclideanSpace ℂ (Fin N))) (Sum.inl i) =
        ((u : EuclideanSpace ℂ (Fin N)) i).re := by
      change (TauCeti.complexToRealEuclidean (Fin N)
        (u : EuclideanSpace ℂ (Fin N)).ofLp) (Sum.inl i) = _
      simp
    have him : (φ (u : EuclideanSpace ℂ (Fin N))) (Sum.inr i) =
        ((u : EuclideanSpace ℂ (Fin N)) i).im := by
      change (TauCeti.complexToRealEuclidean (Fin N)
        (u : EuclideanSpace ℂ (Fin N)).ofLp) (Sum.inr i) = _
      simp
    rw [hre, him, hu]
    norm_num
  have hprob_beta : IsProbabilityMeasure (betaMeasure (1 : ℝ) ((N : ℝ) - 1)) :=
    isProbabilityMeasureBeta one_pos (by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith)
  have hnull : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))
      (gφ ⁻¹' ((fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin N ⊕ Fin N)) 1 ↦
        ∑ k ∈ s, ((y : EuclideanSpace ℝ (Fin N ⊕ Fin N)) k) ^ 2) ⁻¹' {0})) = 0 := by
    rw [← Measure.map_apply hgφ_meas ((measurableSet_singleton 0).preimage (by fun_prop)),
      hmap_φ, ← Measure.map_apply (by fun_prop) (measurableSet_singleton 0), hbeta]
    refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp
      (TauCeti.Probability.ae_mem_Ioo_betaMeasure (1 : ℝ) ((N : ℝ) - 1)))
    simp only [Set.mem_singleton_iff] at hx
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, hx, lt_self_iff_false, false_and, not_false_eq_true]
  simp [Measure.real, measure_mono_null hsub hnull]

private lemma orthCompProj_one_apply {N : ℕ} (Ω : Finset (Fin N))
    (y : EuclideanSpace ℂ (Fin N)) (r : Fin N) :
    orthCompProj (1 : Matrix (Fin N) (Fin N) ℂ) Ω y r = if r ∈ Ω then 0 else y r := by
  let p : EuclideanSpace ℂ (Fin N) := ∑ j ∈ Ω, y j • col (1 : Matrix (Fin N) (Fin N) ℂ) j
  have hp_mem : p ∈ colSpan (1 : Matrix (Fin N) (Fin N) ℂ) Ω := by
    rw [colSpan_def]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  have hcol1 : ∀ k : Fin N, col (1 : Matrix (Fin N) (Fin N) ℂ) k = EuclideanSpace.single k 1 :=
    fun k ↦ by
      ext i
      simp [col_apply, Matrix.one_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hp_apply : ∀ i : Fin N, p i = if i ∈ Ω then y i else 0 := fun i ↦ by
    have hsum : p i = ∑ j ∈ Ω, y j * (col (1 : Matrix (Fin N) (Fin N) ℂ) j) i := by
      simp [p, Finset.sum_apply]
    rw [hsum]
    have hterms : ∀ j ∈ Ω, y j * (col (1 : Matrix (Fin N) (Fin N) ℂ) j) i =
        if j = i then y i else 0 := fun j _ ↦ by
      rw [hcol1 j, EuclideanSpace.single, PiLp.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [Finset.sum_congr rfl hterms, Finset.sum_ite_eq']
  have horth : y - p ∈ (colSpan (1 : Matrix (Fin N) (Fin N) ℂ) Ω)ᗮ := by
    rw [Submodule.mem_orthogonal, colSpan_def]
    intro z hz
    refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
      (fun u v _ _ hu hv ↦ by rw [inner_add_left, hu, hv, add_zero])
      (fun c u _ hu ↦ by rw [inner_smul_left, hu, mul_zero]) hz
    rcases hw with ⟨j, hj, rfl⟩
    have hj' : j ∈ Ω := Finset.mem_coe.mp hj
    dsimp only
    rw [hcol1 j, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.sub_apply, hp_apply j]
    simp [hj']
  have hproj : (colSpan (1 : Matrix (Fin N) (Fin N) ℂ) Ω).starProjection y = p :=
    Submodule.eq_starProjection_of_mem_orthogonal hp_mem horth
  rw [orthCompProj_apply, hproj, PiLp.sub_apply, hp_apply r]
  split_ifs <;> simp

/-- **Probabilistic counterexample showing necessity of the sample-complexity bound in Theorem
1.2**: without `M c₀ √(log N) / √N ≤ 1 / 4` (from
`\label{mutualcondition}`), all stated hypotheses of Theorem 1.2—including `K = N^γ`, unit-norm
columns, `M * μ(A) ≤ 1/4`, `|supp(x)| = M`, `τ = tgpTau A c₀`,
`c₀ = √(2 (γ + κ))`, and exact uniformity of `e / ‖e‖₂` on the complex unit sphere—hold for
`N = K = 32`, `M = 31`, `γ = κ = 1` (`c₀ = 2`), `A = 1` (`μ = 0`),
`x i = if i.1 = 31 then 0 else (1000 : ℂ) ^ (31 - i.1)`, and `e u = u`, yet the false-discovery
exclusion event `{u | tgpOutput A (b u) τ ⊆ support x}` has probability `0 < 15 / 16 =
1 - 2 / N ^ κ`. -/
theorem erratum_no_false_discoveries_counterexample :
    ∃ (N K M : ℕ) (A : Matrix (Fin N) (Fin K) ℂ) (x : Fin K → ℂ)
      (b e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → EuclideanSpace ℂ (Fin N))
      (e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1)
      (γ κ c₀ τ : ℝ),
      2 ≤ N ∧ HasUnitColumns A ∧ 0 ≤ γ ∧ (K : ℝ) = (N : ℝ) ^ γ ∧ 0 < κ ∧
      c₀ = Real.sqrt (2 * (γ + κ)) ∧
      HasLaw (fun u ↦ TauCeti.sphereDirection e₀ (e u))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) ∧
      1 ≤ M ∧ (M : ℝ) * mutualCoherence A ≤ 1 / 4 ∧
      ¬ ((M : ℝ) * (4 * c₀ * Real.sqrt (Real.log N)) ≤ Real.sqrt N) ∧
      (support x).card = M ∧ (∀ u, b u = WithLp.toLp 2 (A *ᵥ x) + e u) ∧
      τ = tgpTau A c₀ ∧ c₀ * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ ∧
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))).real
        {u | tgpOutput A (b u) τ ⊆ support x} < 1 - 2 / (N : ℝ) ^ κ := by
  let N : ℕ := 32
  let M : ℕ := 31
  let A : Matrix (Fin N) (Fin N) ℂ := 1
  let iLast : Fin N := ⟨31, by norm_num⟩
  let x : Fin N → ℂ := fun i ↦ if i = iLast then 0 else (1000 : ℂ) ^ (31 - i.1)
  let e : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → EuclideanSpace ℂ (Fin N) :=
    fun u ↦ (u : EuclideanSpace ℂ (Fin N))
  let b : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 → EuclideanSpace ℂ (Fin N) :=
    fun u ↦ WithLp.toLp 2 (A *ᵥ x) + e u
  let e₀ : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 :=
    ⟨EuclideanSpace.single ⟨0, by norm_num⟩ 1, by simp⟩
  let τ : ℝ := tgpTau A 2
  have hN : 2 ≤ N := by norm_num
  have hcol : ∀ k : Fin N, col A k = EuclideanSpace.single k 1 := fun k ↦ by
    ext r
    simp [A, col_apply, Matrix.one_apply, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  have hA : HasUnitColumns A := fun i ↦ by rw [hcol i]; simp
  have hμ0 : mutualCoherence A = 0 := by
    apply le_antisymm _ (mutualCoherence_nonneg A)
    change ((Finset.univ.sup fun p : Fin N × Fin N ↦
      if p.1 ≠ p.2 then ‖⟪col A p.1, col A p.2⟫_ℂ‖₊ else 0 : ℝ≥0) : ℝ) ≤ ((0 : ℝ≥0) : ℝ)
    rw [NNReal.coe_le_coe, Finset.sup_le_iff]
    intro p _
    split_ifs with hp
    · rw [hcol p.1, hcol p.2, EuclideanSpace.inner_single_left, EuclideanSpace.single,
        PiLp.single_apply]
      simp [hp]
    · exact le_rfl
  have hc₀ : (2 : ℝ) = Real.sqrt (2 * (1 + 1)) := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdir : (fun u : Metric.sphere (0 : EuclideanSpace ℂ (Fin N)) 1 ↦
      TauCeti.sphereDirection e₀ (e u)) = id := by
    ext1 u
    exact TauCeti.sphereDirection_coe e₀ u
  have he_law : HasLaw (fun u ↦ TauCeti.sphereDirection e₀ (e u))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin N))) := by
    rw [hdir]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hlog32_gt : (3 : ℝ) < Real.log 32 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    have hlog2 := Real.log_two_gt_d9
    norm_num
    linarith
  have hlog32_lt : Real.log 32 < 7 / 2 := by
    have h32 : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    rw [h32, Real.log_pow]
    have hlog2 := Real.log_two_lt_d9
    norm_num
    linarith
  have hM_N_fails : ¬ ((M : ℝ) * (4 * 2 * Real.sqrt (Real.log N)) ≤ Real.sqrt N) := by
    dsimp [N, M]
    intro hle
    have hsqrt_log : 1 < Real.sqrt (Real.log 32) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hsqrt_N : Real.sqrt 32 < 6 := by
      rw [← show Real.sqrt (6 ^ 2) = 6 from Real.sqrt_sq (by norm_num)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hx_supp : support x = Finset.univ.erase iLast := by
    ext i
    simp only [mem_support_iff, Finset.mem_erase, Finset.mem_univ, and_true]
    by_cases hi : i = iLast
    · subst hi; simp [x]
    · simp only [x, hi, ↓reduceIte, ne_eq, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and,
        not_false_eq_true]
  have hx_card : (support x).card = M := by
    rw [hx_supp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    norm_num [N, M]
  have hτ_pos : 0 < τ := by
    rw [show τ = tgpTau A 2 from rfl, tgpTau_def]
    refine Real.sqrt_pos.mpr ?_
    rw [hμ0]
    positivity
  have hτ_sq_lt : τ ^ 2 < 7 / 12 := by
    rw [show τ = tgpTau A 2 from rfl, tgpTau_sq A 2 (by norm_num) (by norm_num), hμ0]
    dsimp [N]
    linarith
  have hc₀_τ : (2 : ℝ) * (Real.sqrt (Real.log N) / Real.sqrt N) ≤ τ :=
    c₀_mul_sqrt_log_div_sqrt_le_tau (by norm_num) rfl
  refine ⟨N, N, M, A, x, b, e, e₀, 1, 1, 2, τ, hN, hA, zero_le_one, by simp [N], zero_lt_one,
    hc₀, he_law, by norm_num [M], by simp [hμ0], hM_N_fails, hx_card, fun _ ↦ rfl, rfl, hc₀_τ, ?_⟩
  have hsub_zero : {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 32)) 1 |
      tgpOutput A (b u) τ ⊆ support x} ⊆
      {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 32)) 1 |
        (u : EuclideanSpace ℂ (Fin 32)) iLast = 0} := by
    intro u hu_good
    by_contra hu_ne
    have hbx_eq : ∀ r : Fin 32, (b u) r = x r + (u : EuclideanSpace ℂ (Fin 32)) r := fun r ↦ by
      simp [b, A, e, Matrix.one_mulVec]
    have hcontra_full : ∀ n : ℕ, (tgpIter A (b u) τ n).1 = support x → False := by
      intro n heq_supp
      have hsub_n1 : (tgpIter A (b u) τ (n + 1)).1 ⊆ support x :=
        (tgpIter_fst_subset_tgpOutput A (b u) hτ_pos (n + 1)).trans hu_good
      have hiLast_not : iLast ∉ (tgpIter A (b u) τ n).1 := by
        rw [heq_supp, hx_supp]; simp
      have hbn_eq : ∀ r : Fin 32, (tgpIter A (b u) τ n).2 r =
          if r ∈ (tgpIter A (b u) τ n).1 then 0 else x r + (u : EuclideanSpace ℂ (Fin 32)) r :=
        fun r ↦ by
          rw [tgpIter_snd_eq_orthCompProj, orthCompProj_one_apply, hbx_eq]
      have hbn_single : (tgpIter A (b u) τ n).2 =
          ((u : EuclideanSpace ℂ (Fin 32)) iLast) • col A iLast := by
        ext r
        rw [hbn_eq r, PiLp.smul_apply, smul_eq_mul, hcol iLast, EuclideanSpace.single,
          PiLp.single_apply]
        by_cases hr : r = iLast
        · subst hr; simp [hiLast_not, x]
        · have hr_supp : r ∈ (tgpIter A (b u) τ n).1 := by
            rw [heq_supp, hx_supp]
            exact Finset.mem_erase.mpr ⟨hr, Finset.mem_univ _⟩
          simp [hr, hr_supp]
      have hbn_norm : ‖(tgpIter A (b u) τ n).2‖ = ‖(u : EuclideanSpace ℂ (Fin 32)) iLast‖ := by
        rw [hbn_single, norm_smul, hA iLast, mul_one]
      have hbn_pos : 0 < ‖(tgpIter A (b u) τ n).2‖ := by
        rw [hbn_norm]
        exact norm_pos_iff.mpr hu_ne
      have hinner_eq : ‖⟪col A iLast, (tgpIter A (b u) τ n).2⟫_ℂ‖ =
          ‖(u : EuclideanSpace ℂ (Fin 32)) iLast‖ := by
        rw [hbn_single, inner_smul_right, hcol iLast, EuclideanSpace.inner_single_left,
          EuclideanSpace.single, PiLp.single_apply]
        simp
      have hproxy_eq : tgpProxy A (tgpIter A (b u) τ n).2 iLast = 1 := by
        rw [tgpProxy_apply, hinner_eq, hbn_norm, div_self (norm_ne_zero_iff.mpr hu_ne)]
      have hτ_lt1 : τ < 1 := by
        have hτ2 : τ ^ 2 < 1 ^ 2 := by linarith
        nlinarith [tgpTau_nonneg A 2]
      have hiLast_new : iLast ∈ tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) :=
        (mem_tgpSupp_iff _ _ _).mpr (by rw [hproxy_eq]; exact hτ_lt1)
      have hnew_ne : tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) ≠ ∅ :=
        Finset.nonempty_iff_ne_empty.mp ⟨iLast, hiLast_new⟩
      have hstep_n : (tgpIter A (b u) τ (n + 1)).1 =
          (tgpIter A (b u) τ n).1 ∪ tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) := by
        change (if _ then _ else _ : Finset (Fin 32) × EuclideanSpace ℂ (Fin 32)).1 = _
        split_ifs with hstop
        · exfalso
          rcases hstop with h0 | h0
          · exact hnew_ne h0
          · exact hbn_pos.ne' (by simp [h0])
        · rfl
      have hiLast_n1 : iLast ∈ (tgpIter A (b u) τ (n + 1)).1 := by
        rw [hstep_n]
        exact Finset.mem_union_right _ hiLast_new
      have hiLast_supp := hsub_n1 hiLast_n1
      rw [hx_supp, Finset.mem_erase] at hiLast_supp
      exact hiLast_supp.1 rfl
    have hprog : ∀ n ≤ M, n ≤ (tgpIter A (b u) τ n).1.card := by
      intro n
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn1
        have hn : n ≤ M := Nat.le_of_succ_le hn1
        have hcard_n : n ≤ (tgpIter A (b u) τ n).1.card := ih hn
        have hsub_n : (tgpIter A (b u) τ n).1 ⊆ support x :=
          (tgpIter_fst_subset_tgpOutput A (b u) hτ_pos n).trans hu_good
        have hne_supp : (tgpIter A (b u) τ n).1 ≠ support x := fun heq ↦ hcontra_full n heq
        have hssub : (tgpIter A (b u) τ n).1 ⊂ support x := lt_of_le_of_ne hsub_n hne_supp
        have hdiff_ne : (support x \ (tgpIter A (b u) τ n).1).Nonempty :=
          Finset.sdiff_nonempty.mpr hssub.not_subset
        let k : Fin 32 := (support x \ (tgpIter A (b u) τ n).1).min' hdiff_ne
        have hk_mem : k ∈ support x \ (tgpIter A (b u) τ n).1 := Finset.min'_mem _ hdiff_ne
        have hk_supp : k ∈ support x := (Finset.mem_sdiff.mp hk_mem).1
        have hk_not : k ∉ (tgpIter A (b u) τ n).1 := (Finset.mem_sdiff.mp hk_mem).2
        have hk_ne_last : k ≠ iLast := by
          rw [hx_supp, Finset.mem_erase] at hk_supp
          exact hk_supp.1
        have hk_lt31 : k.1 < 31 := by
          have hk32 := k.isLt
          have hne31 : k.1 ≠ 31 := fun h ↦ hk_ne_last (Fin.ext h)
          omega
        have hk_min : ∀ r ∈ support x \ (tgpIter A (b u) τ n).1, k ≤ r :=
          fun r hr ↦ Finset.min'_le _ r hr
        have hbn_eq : ∀ r : Fin 32, (tgpIter A (b u) τ n).2 r =
            if r ∈ (tgpIter A (b u) τ n).1 then 0 else x r + (u : EuclideanSpace ℂ (Fin 32)) r :=
          fun r ↦ by
            rw [tgpIter_snd_eq_orthCompProj, orthCompProj_one_apply, hbx_eq]
        let X : ℝ := (1000 : ℝ) ^ (31 - k.1)
        have hX_ge : (1000 : ℝ) ≤ X := by
          have h1 : 1 ≤ 31 - k.1 := by omega
          have hpow : (1000 : ℝ) ^ 1 ≤ (1000 : ℝ) ^ (31 - k.1) :=
            pow_le_pow_right₀ (by norm_num) h1
          simpa [X] using hpow
        have hX_norm : ‖x k‖ = X := by
          simp only [x, hk_ne_last, ↓reduceIte, norm_pow, Complex.norm_ofNat, X]
        have hu_coord_le : ∀ r : Fin 32, ‖(u : EuclideanSpace ℂ (Fin 32)) r‖ ≤ 1 := fun r ↦ by
          calc
            ‖(u : EuclideanSpace ℂ (Fin 32)) r‖ ≤ ‖(u : EuclideanSpace ℂ (Fin 32))‖ :=
              PiLp.norm_apply_le _ r
            _ = 1 := norm_eq_of_mem_sphere u
        have hbn_k_ge : (99 / 100 : ℝ) * X ≤ ‖⟪col A k, (tgpIter A (b u) τ n).2⟫_ℂ‖ := by
          have hinner_k : ⟪col A k, (tgpIter A (b u) τ n).2⟫_ℂ =
              x k + (u : EuclideanSpace ℂ (Fin 32)) k := by
            rw [hcol k, EuclideanSpace.inner_single_left, map_one, one_mul, hbn_eq k]
            simp [hk_not]
          rw [hinner_k]
          have htri := norm_sub_norm_le (x k) (-((u : EuclideanSpace ℂ (Fin 32)) k))
          rw [sub_neg_eq_add, norm_neg, hX_norm] at htri
          have hk1 := hu_coord_le k
          linarith
        let remX : EuclideanSpace ℂ (Fin 32) := WithLp.toLp 2 fun r ↦
          if r ∈ (tgpIter A (b u) τ n).1 then 0 else x r
        let remU : EuclideanSpace ℂ (Fin 32) := WithLp.toLp 2 fun r ↦
          if r ∈ (tgpIter A (b u) τ n).1 then 0 else (u : EuclideanSpace ℂ (Fin 32)) r
        have hbn_split : (tgpIter A (b u) τ n).2 = remX + remU := by
          ext r
          simp only [hbn_eq r, remX, remU, PiLp.add_apply]
          split_ifs <;> simp
        have hremU_le : ‖remU‖ ≤ 1 := by
          have hsq : ‖remU‖ ^ 2 ≤ ‖(u : EuclideanSpace ℂ (Fin 32))‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_le_sum fun r _ ↦ ?_
            simp only [remU]
            split_ifs
            · simp
            · exact le_rfl
          rw [norm_eq_of_mem_sphere u, one_pow] at hsq
          nlinarith [norm_nonneg remU]
        have hremX_sq_le : ‖remX‖ ^ 2 ≤ (101 / 100 : ℝ) * X ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsplit : ∑ r : Fin 32, ‖remX r‖ ^ 2 =
              ‖remX k‖ ^ 2 + ∑ r ∈ Finset.univ.erase k, ‖remX r‖ ^ 2 := by
            rw [← Finset.add_sum_erase Finset.univ (fun r ↦ ‖remX r‖ ^ 2) (Finset.mem_univ k)]
          have hk_term : ‖remX k‖ ^ 2 = X ^ 2 := by
            simp only [remX, hk_not, ↓reduceIte, hX_norm]
          have hother : ∑ r ∈ Finset.univ.erase k, ‖remX r‖ ^ 2 ≤ (1 / 100 : ℝ) * X ^ 2 := by
            have hterm : ∀ r ∈ Finset.univ.erase k, ‖remX r‖ ^ 2 ≤ (X / 1000) ^ 2 := fun r hr ↦ by
              have hr_ne : r ≠ k := (Finset.mem_erase.mp hr).1
              by_cases hr_n : r ∈ (tgpIter A (b u) τ n).1
              · have hr0 : remX r = 0 := by simp [remX, hr_n]
                rw [hr0, norm_zero, zero_pow two_ne_zero]
                positivity
              · by_cases hr_last : r = iLast
                · have hr0 : remX r = 0 := by simp [remX, x, hr_last]
                  rw [hr0, norm_zero, zero_pow two_ne_zero]
                  positivity
                · have hr_supp : r ∈ support x := by
                    rw [hx_supp, Finset.mem_erase]
                    exact ⟨hr_last, Finset.mem_univ _⟩
                  have hr_diff : r ∈ support x \ (tgpIter A (b u) τ n).1 :=
                    Finset.mem_sdiff.mpr ⟨hr_supp, hr_n⟩
                  have hkr : k < r := lt_of_le_of_ne (hk_min r hr_diff) hr_ne.symm
                  have hpow_le : (1000 : ℝ) ^ (31 - r.1) ≤ X / 1000 := by
                    have hle_exp : 31 - r.1 + 1 ≤ 31 - k.1 := by
                      have : k.1 < r.1 := hkr
                      omega
                    calc
                      (1000 : ℝ) ^ (31 - r.1) = (1000 : ℝ) ^ (31 - r.1 + 1) / 1000 := by
                        rw [pow_succ]; ring
                      _ ≤ (1000 : ℝ) ^ (31 - k.1) / 1000 :=
                        div_le_div_of_nonneg_right
                          (pow_le_pow_right₀ (by norm_num) hle_exp) (by norm_num)
                      _ = X / 1000 := rfl
                  have hxr : ‖remX r‖ ≤ X / 1000 := by
                    simpa [remX, hr_n, x, hr_last] using hpow_le
                  exact pow_le_pow_left₀ (norm_nonneg _) hxr 2
            calc
              ∑ r ∈ Finset.univ.erase k, ‖remX r‖ ^ 2
                  ≤ ∑ _r ∈ Finset.univ.erase k, (X / 1000) ^ 2 := Finset.sum_le_sum hterm
              _ = ((Finset.univ.erase k).card : ℝ) * (X / 1000) ^ 2 := by simp
              _ ≤ 32 * (X / 1000) ^ 2 := by
                have hcard_le : ((Finset.univ.erase k).card : ℝ) ≤ 32 := by
                  have hc : (Finset.univ.erase k).card ≤ 32 :=
                    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 32)
                  exact_mod_cast hc
                exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ ≤ (1 / 100 : ℝ) * X ^ 2 := by
                have hsq : 32 * (X / 1000) ^ 2 = (32 / 1000000 : ℝ) * X ^ 2 := by ring
                rw [hsq]
                nlinarith [sq_nonneg X]
          rw [hsplit, hk_term]
          linarith
        have hremX_le : ‖remX‖ ≤ (101 / 100 : ℝ) * X := by
          have hsq : ‖remX‖ ^ 2 ≤ ((101 / 100 : ℝ) * X) ^ 2 := by
            have h1 : (101 / 100 : ℝ) * X ^ 2 ≤ ((101 / 100 : ℝ) * X) ^ 2 := by
              nlinarith [sq_nonneg X]
            exact hremX_sq_le.trans h1
          nlinarith [norm_nonneg remX]
        have hbn_le : ‖(tgpIter A (b u) τ n).2‖ ≤ (102 / 100 : ℝ) * X := by
          calc
            ‖(tgpIter A (b u) τ n).2‖ = ‖remX + remU‖ := by rw [hbn_split]
            _ ≤ ‖remX‖ + ‖remU‖ := norm_add_le _ _
            _ ≤ (101 / 100 : ℝ) * X + 1 := add_le_add hremX_le hremU_le
            _ ≤ (102 / 100 : ℝ) * X := by linarith
        have hbn_pos : 0 < ‖(tgpIter A (b u) τ n).2‖ := by
          have hpos_inner : 0 < ‖⟪col A k, (tgpIter A (b u) τ n).2⟫_ℂ‖ := by linarith
          have hcs := @norm_inner_le_norm ℂ _ _ _ _ (col A k) (tgpIter A (b u) τ n).2
          rw [hA k, one_mul] at hcs
          linarith
        have hproxy_gt : τ < tgpProxy A (tgpIter A (b u) τ n).2 k := by
          rw [tgpProxy_apply, lt_div_iff₀ hbn_pos]
          have htau_sq : τ ^ 2 ≤ 7 / 12 := hτ_sq_lt.le
          have h1 : (τ * ‖(tgpIter A (b u) τ n).2‖) ^ 2 ≤
              (7 / 12 : ℝ) * ((102 / 100 : ℝ) * X) ^ 2 := by
            rw [mul_pow]
            have hbn2 : ‖(tgpIter A (b u) τ n).2‖ ^ 2 ≤ ((102 / 100 : ℝ) * X) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hbn_le 2
            exact mul_le_mul htau_sq hbn2 (sq_nonneg _) (by norm_num)
          have h2 : (7 / 12 : ℝ) * ((102 / 100 : ℝ) * X) ^ 2 < ((99 / 100 : ℝ) * X) ^ 2 := by
            have hX2 : 0 < X ^ 2 := by positivity
            nlinarith
          have h3 : ((99 / 100 : ℝ) * X) ^ 2 ≤ ‖⟪col A k, (tgpIter A (b u) τ n).2⟫_ℂ‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) hbn_k_ge 2
          have hsq_lt : (τ * ‖(tgpIter A (b u) τ n).2‖) ^ 2 <
              ‖⟪col A k, (tgpIter A (b u) τ n).2⟫_ℂ‖ ^ 2 := by linarith
          by_contra hle
          push Not at hle
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
          linarith
        have hk_new : k ∈ tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) :=
          (mem_tgpSupp_iff _ _ _).mpr hproxy_gt
        have hnew_ne : tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) ≠ ∅ :=
          Finset.nonempty_iff_ne_empty.mp ⟨k, hk_new⟩
        have hstep_n : (tgpIter A (b u) τ (n + 1)).1 =
            (tgpIter A (b u) τ n).1 ∪ tgpSupp τ (tgpProxy A (tgpIter A (b u) τ n).2) := by
          change (if _ then _ else _ : Finset (Fin 32) × EuclideanSpace ℂ (Fin 32)).1 = _
          split_ifs with hstop
          · exfalso
            rcases hstop with h0 | h0
            · exact hnew_ne h0
            · exact hbn_pos.ne' (by simp [h0])
          · rfl
        have hssub_step : (tgpIter A (b u) τ n).1 ⊂ (tgpIter A (b u) τ (n + 1)).1 := by
          refine Finset.ssubset_iff.mpr ⟨k, hk_not, ?_⟩
          intro r hr
          rw [Finset.mem_insert] at hr
          rcases hr with rfl | hr
          · rw [hstep_n]; exact Finset.mem_union_right _ hk_new
          · rw [hstep_n]; exact Finset.mem_union_left _ hr
        exact Nat.succ_le_of_lt (lt_of_le_of_lt hcard_n (Finset.card_lt_card hssub_step))
    have hM_card : M ≤ (tgpIter A (b u) τ M).1.card := hprog M le_rfl
    have hM_sub : (tgpIter A (b u) τ M).1 ⊆ support x :=
      (tgpIter_fst_subset_tgpOutput A (b u) hτ_pos M).trans hu_good
    have hM_eq : (tgpIter A (b u) τ M).1 = support x :=
      Finset.eq_of_subset_of_card_le hM_sub (hM_card.trans_eq' hx_card.symm)
    exact hcontra_full M hM_eq
  have hzero := uniformSphereMeasure_coord_eq_zero (by norm_num : 2 ≤ 32) iLast
  have hle0 : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin 32))).real
      {u : Metric.sphere (0 : EuclideanSpace ℂ (Fin 32)) 1 |
        tgpOutput A (b u) τ ⊆ support x} ≤ 0 :=
    (measureReal_mono hsub_zero).trans_eq hzero
  have hrhs : (1 : ℝ) - 2 / ((N : ℕ) : ℝ) ^ (1 : ℝ) = 15 / 16 := by norm_num [N]
  rw [hrhs]
  linarith

end

end Papers.arxiv_2103_11893
