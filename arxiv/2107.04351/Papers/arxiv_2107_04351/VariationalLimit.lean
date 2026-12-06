module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank den Hollander, Maarten Markering,
   "Breaking of ensemble equivalence for dense random graphs under a single constraint",
   arXiv:2107.04351, https://arxiv.org/abs/2107.04351, DOI:
   https://doi.org/10.1017/jpr.2022.127. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_04351.Ensembles

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Combinatorics.SimpleGraph.Measurable
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Variational Limit and Ensemble Equivalence

Formalization of the limiting free energy `ψ(θ)`, convergence of the finite-size free energy via
Varadhan's lemma, existence and uniqueness of finite-size canonical multipliers, the variational
limit of specific relative entropy `s_∞` (Definition 1.2, Theorem 1.3), unconditional microcanonical
volume bounds and existence of microcanonically regular sequences, thickened microcanonical
convergence, and tuning-parameter convergence (Lemma 1.4) from `arXiv:2107.04351`, all proved under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_04351

open Filter MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval BoundedContinuousFunction

private theorem half_I_mem_Ioo : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
private noncomputable def halfI : I := ⟨1 / 2, by norm_num, by norm_num⟩
private theorem halfI_val : (halfI : ℝ) = 1 / 2 := rfl
private theorem nonempty_graphonSpaceI : Nonempty GraphonSpaceI :=
  ⟨SeparationQuotient.mk (Graphon.const volume 0)⟩
private theorem rpow_k_inv {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) : (u ^ k) ^ (1 / k) = u := by
  rw [← Real.rpow_mul hu, mul_one_div_cancel hk.ne', Real.rpow_one]
private theorem rpow_inv_k {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : (x ^ (1 / k)) ^ k = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hk.ne', Real.rpow_one]

private theorem mul_homDensity_le_abs {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (a : ℝ) (x : GraphonSpaceI) : a * homDensityOnSpace F x ≤ |a| :=
  (mul_le_mul_of_nonneg_right (le_abs_self a) (homDensityOnSpace_nonneg F x)).trans
    ((mul_le_mul_of_nonneg_left (homDensityOnSpace_le_one F x) (abs_nonneg a)).trans_eq (mul_one _))

private theorem div_sq_log_ncard_mem_Icc (n : ℕ) (S : Set (SimpleGraph (Fin n))) :
    (1 / (n : ℝ) ^ 2) * Real.log (S.ncard : ℝ) ∈ Icc 0 (Real.log 2 / 2) := by
  classical
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  refine ⟨mul_nonneg (by positivity) (by
    rcases Nat.eq_zero_or_pos S.ncard with h0 | hp
    · simp [h0]
    · exact Real.log_nonneg (by exact_mod_cast hp)), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simpa using div_nonneg hlog2 (by norm_num : (0 : ℝ) ≤ 2)
  rcases Nat.eq_zero_or_pos S.ncard with h0 | hp
  · simpa [h0] using div_nonneg hlog2 (by norm_num : (0 : ℝ) ≤ 2)
  let f : SimpleGraph (Fin n) → Set ((⊤ : SimpleGraph (Fin n)).edgeSet) :=
    fun G ↦ {e | (e : Sym2 (Fin n)) ∈ G.edgeSet}
  have hf : Function.Injective f := fun G₁ G₂ h ↦ SimpleGraph.edgeSet_injective <| Set.ext fun e ↦
    by by_cases hd : e.IsDiag
       · simp [hd]
       · have ht : e ∈ (⊤ : SimpleGraph (Fin n)).edgeSet := by
           simpa [SimpleGraph.edgeSet_top] using hd
         have hiff : (⟨e, ht⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₁ ↔
             (⟨e, ht⟩ : (⊤ : SimpleGraph (Fin n)).edgeSet) ∈ f G₂ := by rw [h]
         simpa [f] using hiff
  have hcard : S.ncard ≤ 2 ^ (n.choose 2) := by
    rw [← Nat.card_coe_set_eq]
    calc Nat.card S ≤ Nat.card (SimpleGraph (Fin n)) :=
          Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ ≤ Nat.card (Set ((⊤ : SimpleGraph (Fin n)).edgeSet)) := Nat.card_le_card_of_injective f hf
      _ = 2 ^ Nat.card ((⊤ : SimpleGraph (Fin n)).edgeSet) := by
          simp [Nat.card_eq_fintype_card, Fintype.card_set]
      _ = 2 ^ (n.choose 2) := by
          rw [Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
            SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hlog_le : Real.log (S.ncard : ℝ) ≤ (n.choose 2 : ℝ) * Real.log 2 := by
    simpa [Real.log_pow] using Real.log_le_log (by exact_mod_cast hp)
      (show (S.ncard : ℝ) ≤ (2 : ℝ) ^ (n.choose 2) by exact_mod_cast hcard)
  have hch : 2 * (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hnat : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd, sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact_mod_cast hnat
  rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]; nlinarith

/-! ### 1. Limiting Free Energy and Finite-Size Canonical Multipliers -/

/-- Limiting canonical free energy `ψ(θ) = sup_{x ∈ GraphonSpaceI} (θ * t(F, x) - I(x))`. -/
noncomputable def limitingFreeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) : ℝ :=
  ⨆ x : GraphonSpaceI, (θ * homDensityOnSpace F x - graphonEntropy x)

/-- Definitional unfolding of `limitingFreeEnergy`. -/
theorem limitingFreeEnergy_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) :
    limitingFreeEnergy F θ =
      ⨆ x : GraphonSpaceI, (θ * homDensityOnSpace F x - graphonEntropy x) := by rfl

/-- Boundedness above of the variational objective defining `limitingFreeEnergy`. -/
theorem bddAbove_limitingFreeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) :
    BddAbove (range fun x : GraphonSpaceI ↦ θ * homDensityOnSpace F x - graphonEntropy x) :=
  ⟨|θ| + Real.log 2 / 2, fun _ ⟨x, h⟩ ↦
    h ▸ by linarith [mul_homDensity_le_abs F θ x, (graphonEntropy_mem_Icc x).1]⟩

/-- Expresses `limitingFreeEnergy F θ` in terms of the Erdős–Rényi `p = 1 / 2` graphon rate
function `graphonRateOnSpace (1 / 2)` plus `log 2 / 2`. -/
theorem limitingFreeEnergy_eq_sup_rate_add {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) :
    limitingFreeEnergy F θ =
      (⨆ x : GraphonSpaceI, (θ * homDensityOnSpace F x - graphonRateOnSpace (1 / 2) x)) +
        Real.log 2 / 2 := by
  have : Nonempty GraphonSpaceI := nonempty_graphonSpaceI
  have hbdd : BddAbove (range fun x : GraphonSpaceI ↦
      θ * homDensityOnSpace F x - graphonRateOnSpace (1 / 2) x) :=
    ⟨|θ|, fun _ ⟨x, h⟩ ↦
      h ▸ by linarith [mul_homDensity_le_abs F θ x, graphonRateOnSpace_nonneg half_I_mem_Ioo x]⟩
  rw [limitingFreeEnergy_def]
  refine le_antisymm (ciSup_le fun x ↦ by
    have hx := le_ciSup hbdd x; rw [graphonEntropy_def]; linarith) ?_
  rw [← le_sub_iff_add_le]
  exact ciSup_le fun x ↦ by
    have hx := le_ciSup (bddAbove_limitingFreeEnergy F θ) x; rw [graphonEntropy_def] at hx; linarith

/-- For `θ ≥ 0` and `1 ≤ F.edgeFinset.card`, `limitingFreeEnergy F θ = lSup θ (e(F))`. -/
theorem limitingFreeEnergy_eq_lSup {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {θ : ℝ} (hθ : 0 ≤ θ) :
    limitingFreeEnergy F θ = lSup θ (F.edgeFinset.card : ℝ) := by
  have hk_pos : (0 : ℝ) < (F.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hk
  rw [limitingFreeEnergy_eq_sup_rate_add,
    DenseGraphLimits.chatterjeeDiaconis_sup_eq (μ := (volume : Measure I)) F hθ half_I_mem_Ioo hk]
  obtain ⟨u₀, hu₀⟩ := exists_isLMax hk_pos θ
  rw [← hu₀.lFun_eq_lSup]
  have hpt : ∀ u : I, θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ) ≤
      lFun θ (F.edgeFinset.card : ℝ) u₀ - Real.log 2 / 2 := fun u ↦ by
    have hle := ((isLMax_def _ _ _).mp hu₀).2 (u : ℝ) u.2
    rw [lFun_def, Real.rpow_natCast, bernoulliEntropy_eq_bernoulliRate_sub] at hle; linarith
  have hbdd : BddAbove (range fun u : I ↦
      θ * (u : ℝ) ^ F.edgeFinset.card - bernoulliRate (1 / 2) (u : ℝ)) :=
    ⟨lFun θ (F.edgeFinset.card : ℝ) u₀ - Real.log 2 / 2, fun _ ⟨u, h⟩ ↦ h ▸ hpt u⟩
  refine le_antisymm (by rw [← le_sub_iff_add_le]; exact ciSup_le hpt) ?_
  have hle := le_ciSup hbdd ⟨u₀, ((isLMax_def _ _ _).mp hu₀).1⟩
  rw [lFun_def, Real.rpow_natCast, bernoulliEntropy_eq_bernoulliRate_sub]; linarith

/-- `freeEnergy F n` is 1-Lipschitz in `θ` for every `n > 0`. -/
theorem abs_freeEnergy_sub_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) (θ₁ θ₂ : ℝ) :
    |freeEnergy F n θ₁ - freeEnergy F n θ₂| ≤ |θ₁ - θ₂| := by
  have hstep : ∀ a b : ℝ, a < b → |freeEnergy F n b - freeEnergy F n a| ≤ |b - a| := fun a b h ↦ by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (freeEnergy F n)
      (fun θ ↦ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ) h
      (fun θ _ ↦ (hasDerivAt_freeEnergy F hn θ).continuousAt.continuousWithinAt)
      (fun θ _ ↦ hasDerivAt_freeEnergy F hn θ)
    have heq : freeEnergy F n b - freeEnergy F n a =
        (∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n c) * (b - a) := by
      field_simp [(sub_pos.mpr h).ne'] at hc; linarith
    have h0 : 0 ≤ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n c :=
      integral_nonneg fun G ↦ homDensityFin_nonneg F G
    have h1 : ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n c ≤ 1 :=
      (integral_mono Integrable.of_finite (integrable_const 1)
        fun G ↦ homDensityFin_le_one F G).trans (by simp)
    rw [heq, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, h1⟩)
  rcases lt_trichotomy θ₁ θ₂ with hlt | rfl | hgt
  · rw [abs_sub_comm (freeEnergy F n θ₁), abs_sub_comm θ₁ θ₂]; exact hstep θ₁ θ₂ hlt
  · simp
  · exact hstep θ₂ θ₁ hgt

/-- `limitingFreeEnergy F` is 1-Lipschitz in `θ`. -/
theorem abs_limitingFreeEnergy_sub_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ₁ θ₂ : ℝ) :
    |limitingFreeEnergy F θ₁ - limitingFreeEnergy F θ₂| ≤ |θ₁ - θ₂| := by
  have : Nonempty GraphonSpaceI := nonempty_graphonSpaceI
  have hstep : ∀ a b : ℝ, limitingFreeEnergy F a - limitingFreeEnergy F b ≤ |a - b| := fun a b ↦ by
    rw [sub_le_iff_le_add, limitingFreeEnergy_def]
    refine ciSup_le fun x ↦ ?_
    have hxb := le_ciSup (bddAbove_limitingFreeEnergy F b) x
    rw [limitingFreeEnergy_def]; linarith [mul_homDensity_le_abs F (a - b) x]
  exact abs_le.mpr ⟨by linarith [hstep θ₂ θ₁, abs_sub_comm θ₁ θ₂], hstep θ₁ θ₂⟩

/-- `limitingFreeEnergy F` is 1-Lipschitz (`LipschitzWith 1`). -/
theorem lipschitzWith_limitingFreeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : LipschitzWith 1 (limitingFreeEnergy F) :=
  LipschitzWith.of_dist_le_mul fun θ₁ θ₂ ↦ by
    simpa [Real.dist_eq] using abs_limitingFreeEnergy_sub_le F θ₁ θ₂

/-- `limitingFreeEnergy F` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_limitingFreeEnergy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] : Continuous (limitingFreeEnergy F) :=
  (lipschitzWith_limitingFreeEnergy F).continuous

private theorem tendsto_choose_two_div_sq :
    Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 0) := by
    simpa [zero_div] using
      ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2 : ℝ)).congr fun n ↦ by ring
  have hhalf : Tendsto (fun n : ℕ ↦ (1 : ℝ) / 2 - (1 : ℝ) / (2 * (n : ℝ))) atTop (𝓝 (1 / 2)) := by
    simpa [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ) / 2)).sub hdiv
  refine hhalf.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hchoose : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    have hcast : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rwa [Nat.cast_sub hn, Nat.cast_one] at hcast
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn0]; linarith

private theorem binomialRandom_half_singleton (n : ℕ) (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) halfI {G} =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n.choose 2)) := by
  classical
  have hle : G.edgeSet.ncard ≤ n.choose 2 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
    exact (Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)).trans_eq
      (by rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  have h1 : (unitInterval.toNNReal halfI : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal]; norm_num [halfI]
  have h2 : (unitInterval.toNNReal (σ halfI) : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
    norm_num [halfI]
  rw [SimpleGraph.binomialRandom_singleton, Nat.card_eq_fintype_card, Fintype.card_fin,
    h1, h2, ← pow_add, Nat.add_sub_of_le hle, ENNReal.ofReal_pow (by positivity)]

private noncomputable def homDensityBCF {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ : ℝ) : GraphonSpaceI →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x ↦ θ * homDensityOnSpace F x, continuous_const.mul (continuous_homDensityOnSpace F)⟩

private theorem tendsto_freeEnergy_const {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (θ₀ : ℝ) :
    Tendsto (fun n ↦ freeEnergy F n θ₀) atTop (𝓝 (limitingFreeEnergy F θ₀)) := by
  classical
  have : Nonempty GraphonSpaceI := nonempty_graphonSpaceI
  let ε : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) ^ 2)⁻¹
  have hε_pos : ∀ᶠ n : ℕ in atTop, 0 < ε n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast hn
    change 0 < ((n : ℝ≥0) ^ 2)⁻¹; positivity
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa [ε, one_div, inv_pow] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
  have hvar := (hasLDP_binomialRandomGraphonLaw halfI).tendsto_varadhan_integral_boundedContinuous
    hε_tendsto hε_pos (homDensityBCF F θ₀)
  have hdual : varadhanDual (graphonRateENNReal halfI) (homDensityBCF F θ₀) =
      ((limitingFreeEnergy F θ₀ - Real.log 2 / 2 : ℝ) : EReal) := by
    rw [varadhanDual_eq_sSup_range]
    have hpt : ∀ x : GraphonSpaceI,
        ((homDensityBCF F θ₀ x : ℝ) : EReal) - (graphonRateENNReal halfI x : EReal) =
          ((θ₀ * homDensityOnSpace F x - graphonEntropy x - Real.log 2 / 2 : ℝ) : EReal) := by
      intro x
      rw [graphonRateENNReal_of_mem_Ioo half_I_mem_Ioo, halfI_val, EReal.coe_ennreal_ofReal,
        max_eq_left (graphonRateOnSpace_nonneg half_I_mem_Ioo x), ← EReal.coe_sub]
      congr 1; change θ₀ * homDensityOnSpace F x - graphonRateOnSpace (1 / 2) x = _
      rw [graphonEntropy_def]; ring
    simp_rw [hpt]
    refine le_antisymm (sSup_le fun _ ⟨x, h⟩ ↦ h ▸ by
      rw [EReal.coe_le_coe_iff, limitingFreeEnergy_def]
      linarith [le_ciSup (bddAbove_limitingFreeEnergy F θ₀) x]) ?_
    by_contra hlt; push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff, limitingFreeEnergy_def] at hr2
    obtain ⟨x, hx⟩ := exists_lt_of_lt_ciSup (show r + Real.log 2 / 2 <
      ⨆ x : GraphonSpaceI, (θ₀ * homDensityOnSpace F x - graphonEntropy x) by linarith)
    have hlt' := (le_sSup (mem_range_self x) (s := range fun x : GraphonSpaceI ↦
      ((θ₀ * homDensityOnSpace F x - graphonEntropy x - Real.log 2 / 2 : ℝ) : EReal))).trans_lt hr1
    rw [EReal.coe_lt_coe_iff] at hlt'; linarith
  rw [hdual] at hvar
  have hreal_var : Tendsto (fun n : ℕ ↦
      ((ε n : ℝ) * Real.log (∫ x, Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ))
        ∂binomialRandomGraphonLaw halfI n))) atTop
      (𝓝 (limitingFreeEnergy F θ₀ - Real.log 2 / 2)) := by
    rw [← EReal.tendsto_coe]; refine hvar.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    have hcont : Continuous fun x : GraphonSpaceI ↦
        Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ)) :=
      Real.continuous_exp.comp ((homDensityBCF F θ₀).continuous.div_const _)
    have hint_pos : 0 < ∫ x, Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ))
        ∂binomialRandomGraphonLaw halfI n := by
      refine lt_of_lt_of_le (Real.exp_pos (-|θ₀| / (ε n : ℝ))) ?_
      calc Real.exp (-|θ₀| / (ε n : ℝ))
          = ∫ _x, Real.exp (-|θ₀| / (ε n : ℝ)) ∂binomialRandomGraphonLaw halfI n := by simp
        _ ≤ _ := integral_mono (integrable_const _)
            (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x ↦ by
            refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (NNReal.coe_nonneg _))
            change -|θ₀| ≤ θ₀ * homDensityOnSpace F x
            nlinarith [neg_abs_le θ₀, abs_nonneg θ₀, homDensityOnSpace_nonneg F x,
              homDensityOnSpace_le_one F x]
    rw [ENNReal.log_ofReal_of_pos hint_pos, EReal.coe_mul]
  have hident : ∀ᶠ n : ℕ in atTop,
      freeEnergy F n θ₀ =
        ((ε n : ℝ) * Real.log (∫ x, Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ))
          ∂binomialRandomGraphonLaw halfI n)) +
          ((n.choose 2 : ℝ) / (n : ℝ) ^ 2) * Real.log 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hε_eq : (ε n : ℝ) = ((n : ℝ) ^ 2)⁻¹ := by simp [ε]
    have hcont : Continuous fun x : GraphonSpaceI ↦
        Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ)) :=
      Real.continuous_exp.comp ((homDensityBCF F θ₀).continuous.div_const _)
    have hint_eq : ∫ x, Real.exp (homDensityBCF F θ₀ x / (ε n : ℝ))
        ∂binomialRandomGraphonLaw halfI n =
        (2 : ℝ)⁻¹ ^ (n.choose 2) * canonicalPartitionFun F n θ₀ := by
      rw [binomialRandomGraphonLaw_def,
        integral_map (measurable_mk_finiteGraphGraphon n).aemeasurable hcont.aestronglyMeasurable,
        integral_fintype Integrable.of_finite, canonicalPartitionFun_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun G _ ↦ ?_
      rw [smul_eq_mul, Measure.real, binomialRandom_half_singleton,
        ENNReal.toReal_ofReal (by positivity)]
      congr 2
      change θ₀ * homDensityOnSpace F (SeparationQuotient.mk (finiteGraphGraphon G)) /
          (ε n : ℝ) = _
      rw [homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn G, hε_eq, div_inv_eq_mul]; ring
    rw [hint_eq, Real.log_mul (by positivity) (canonicalPartitionFun_pos F n θ₀).ne',
      Real.log_pow, Real.log_inv, freeEnergy_def, hε_eq]; ring
  have hsum := hreal_var.add (tendsto_choose_two_div_sq.mul_const (Real.log 2))
  rw [show limitingFreeEnergy F θ₀ - Real.log 2 / 2 + 1 / 2 * Real.log 2 =
      limitingFreeEnergy F θ₀ by ring] at hsum
  exact hsum.congr' (hident.mono fun _ hn ↦ hn.symm)

/-- Convergence of the finite-size free energy `ψ_n(θ n) → ψ(θ₀)` along any convergent
sequence `θ n → θ₀`. -/
theorem tendsto_freeEnergy_of_tendsto {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {θ : ℕ → ℝ} {θ₀ : ℝ} (hθ : Tendsto θ atTop (𝓝 θ₀)) :
    Tendsto (fun n ↦ freeEnergy F n (θ n)) atTop (𝓝 (limitingFreeEnergy F θ₀)) := by
  rw [Metric.tendsto_atTop] at hθ ⊢; intro ε hε
  obtain ⟨N₁, hN₁⟩ :=
    (Metric.tendsto_atTop.mp (tendsto_freeEnergy_const F θ₀)) (ε / 2) (by linarith)
  obtain ⟨N₂, hN₂⟩ := hθ (ε / 2) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
  have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have h1 := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn))
  have h2 := hN₂ n ((le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn))
  rw [Real.dist_eq] at h1 h2 ⊢
  have h4 := abs_add_le (freeEnergy F n (θ n) - freeEnergy F n θ₀)
    (freeEnergy F n θ₀ - limitingFreeEnergy F θ₀)
  rw [sub_add_sub_cancel] at h4; linarith [abs_freeEnergy_sub_le F hn1 (θ n) θ₀]

private theorem canonical_tail_bound {V : Type*} [Fintype V] (F : SimpleGraph V) {n : ℕ}
    (A : Finset (SimpleGraph (Fin n))) (G₀ : SimpleGraph (Fin n)) (θ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hbound : ∀ G ∈ A, (n : ℝ) ^ 2 * θ * homDensityFin F G ≤
      (n : ℝ) ^ 2 * θ * homDensityFin F G₀ - (Real.log (((A.card : ℝ) + 1) / δ) + 1)) :
    (∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G)) /
      canonicalPartitionFun F n θ < δ := by
  classical
  set C : ℝ := (A.card : ℝ) + 1
  have hC_pos : 0 < C := by positivity
  have hZ_ge : Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G₀) ≤ canonicalPartitionFun F n θ := by
    rw [canonicalPartitionFun_def]
    exact Finset.single_le_sum
      (f := fun G : SimpleGraph (Fin n) ↦ Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G))
      (fun _ _ ↦ Real.exp_nonneg _) (Finset.mem_univ G₀)
  have hexp : Real.exp (-(Real.log (C / δ) + 1)) < δ / C := by
    calc Real.exp (-(Real.log (C / δ) + 1))
        < Real.exp (-Real.log (C / δ)) := Real.exp_lt_exp.mpr (by linarith)
      _ = δ / C := by rw [Real.exp_neg, Real.exp_log (div_pos hC_pos hδ), inv_div]
  have h1 : (A.card : ℝ) * Real.exp (-(Real.log (C / δ) + 1)) < δ :=
    ((mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hexp hC_pos)).trans_eq (mul_div_cancel₀ δ hC_pos.ne')
  rw [div_lt_iff₀ (canonicalPartitionFun_pos F n θ)]
  calc ∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G)
      ≤ ∑ _G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G₀ - (Real.log (C / δ) + 1)) :=
        Finset.sum_le_sum fun G hG ↦ Real.exp_le_exp.mpr (hbound G hG)
    _ = (A.card : ℝ) * Real.exp (-(Real.log (C / δ) + 1)) *
          Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G₀) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc (A.card : ℝ), ← Real.exp_add]; congr 2; ring
    _ ≤ (A.card : ℝ) * Real.exp (-(Real.log (C / δ) + 1)) * canonicalPartitionFun F n θ :=
        mul_le_mul_of_nonneg_left hZ_ge (by positivity)
    _ < δ * canonicalPartitionFun F n θ :=
        mul_lt_mul_of_pos_right h1 (canonicalPartitionFun_pos F n θ)

private theorem canonical_expectation_strictMono {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) {G₁ G₂ : SimpleGraph (Fin n)}
    (hG : homDensityFin F G₁ < homDensityFin F G₂) :
    StrictMono fun θ : ℝ ↦
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ := by
  classical
  intro θ₁ θ₂ hlt
  dsimp only
  rw [canonicalMeasure_expectation_homDensityFin, canonicalMeasure_expectation_homDensityFin,
    div_lt_div_iff₀ (canonicalPartitionFun_pos F n θ₁) (canonicalPartitionFun_pos F n θ₂)]
  let w : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G)
  let r : SimpleGraph (Fin n) → ℝ := fun G ↦ Real.exp ((n : ℝ) ^ 2 * (θ₂ - θ₁) * homDensityFin F G)
  have hw₂ : ∀ G, Real.exp ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G) = w G * r G := fun G ↦ by
    dsimp [w, r]; rw [← Real.exp_add]; congr 1; ring
  have hdiff_id : 2 * ((∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G) * homDensityFin F G) *
      canonicalPartitionFun F n θ₁ -
      (∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) * homDensityFin F G) *
      canonicalPartitionFun F n θ₂) =
      ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        w G * w H * (r G - r H) * (homDensityFin F G - homDensityFin F H) := by
    simp_rw [canonicalPartitionFun_def, hw₂, Finset.sum_mul, Finset.mul_sum]
    have hA : ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        w G * w H * r H * homDensityFin F H =
        ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
          w G * w H * r G * homDensityFin F G := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hB : ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        w G * w H * r G * homDensityFin F H =
        ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
          w G * w H * r H * homDensityFin F G := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hE : ∀ G H : SimpleGraph (Fin n),
        w G * w H * (r G - r H) * (homDensityFin F G - homDensityFin F H) =
        (w G * w H * r G * homDensityFin F G + w G * w H * r H * homDensityFin F H) -
        (w G * w H * r G * homDensityFin F H + w G * w H * r H * homDensityFin F G) :=
      fun _ _ ↦ by ring
    simp_rw [hE, Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB]
    have h1 : ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        w G * r G * homDensityFin F G * w H =
        ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
          w G * w H * r G * homDensityFin F G :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
        w G * homDensityFin F G * (w H * r H) =
        ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
          w G * w H * r H * homDensityFin F G :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    change 2 * ((∑ G, ∑ H, w G * r G * homDensityFin F G * w H) -
      ∑ G, ∑ H, w G * homDensityFin F G * (w H * r H)) = _
    rw [h1, h2]; ring
  have hnn : ∀ G H : SimpleGraph (Fin n),
      0 ≤ w G * w H * (r G - r H) * (homDensityFin F G - homDensityFin F H) := fun G H ↦ by
    have hw : 0 ≤ w G * w H := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    have hc : 0 ≤ (n : ℝ) ^ 2 * (θ₂ - θ₁) := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hlt.le)
    rcases le_total (homDensityFin F H) (homDensityFin F G) with hle | hle
    · exact mul_nonneg (mul_nonneg hw (sub_nonneg.mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hc)))) (sub_nonneg.mpr hle)
    · rw [mul_assoc, show (r G - r H) * (homDensityFin F G - homDensityFin F H) =
        (r H - r G) * (homDensityFin F H - homDensityFin F G) by ring]
      exact mul_nonneg hw (mul_nonneg (sub_nonneg.mpr
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hc))) (sub_nonneg.mpr hle))
  have hpos : 0 < ∑ G : SimpleGraph (Fin n), ∑ H : SimpleGraph (Fin n),
      w G * w H * (r G - r H) * (homDensityFin F G - homDensityFin F H) := by
    refine Finset.sum_pos' (fun G _ ↦ Finset.sum_nonneg fun H _ ↦ hnn G H)
      ⟨G₂, Finset.mem_univ _, Finset.sum_pos' (fun H _ ↦ hnn G₂ H) ⟨G₁, Finset.mem_univ _, ?_⟩⟩
    have hr : r G₁ < r G₂ := Real.exp_lt_exp.mpr
      (mul_lt_mul_of_pos_left hG (mul_pos (by positivity) (sub_pos.mpr hlt)))
    exact mul_pos (mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (sub_pos.mpr hr))
      (sub_pos.mpr hG)
  linarith

/-- Existence and uniqueness of the finite-size canonical multiplier `θ` realizing
`E_can[t(F, G)] = T` whenever `T` lies strictly between two realized densities (`n > 0`). -/
theorem existsUnique_canonicalMultiplier {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} (hn : 0 < n) {T : ℝ}
    (hT : ∃ G₁ G₂ : SimpleGraph (Fin n), homDensityFin F G₁ < T ∧ T < homDensityFin F G₂) :
    ∃! θ : ℝ, ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ = T := by
  classical
  obtain ⟨G₁, G₂, hG₁, hG₂⟩ := hT
  let E : ℝ → ℝ := fun θ ↦ ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n θ
  have hE_eq : ∀ θ, E θ = (∑ G : SimpleGraph (Fin n),
      Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * homDensityFin F G) /
      canonicalPartitionFun F n θ := canonicalMeasure_expectation_homDensityFin F n
  have hE_cont : Continuous E := by
    rw [show E = fun θ ↦ (∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) * homDensityFin F G) /
        canonicalPartitionFun F n θ from funext hE_eq]
    refine Continuous.div (by fun_prop) ?_ fun θ ↦ (canonicalPartitionFun_pos F n θ).ne'
    rw [show canonicalPartitionFun F n = fun θ ↦ ∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ * homDensityFin F G) from funext (canonicalPartitionFun_def F n)]
    fun_prop
  have hE_strict : StrictMono E := canonical_expectation_strictMono F hn (hG₁.trans hG₂)
  have hlo : ∃ θ₁ : ℝ, E θ₁ < T := by
    set δ : ℝ := (T - homDensityFin F G₁) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    let A : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun G ↦ T - δ ≤ homDensityFin F G
    set C : ℝ := (A.card : ℝ) + 1 with hC_def
    set θ₁ : ℝ := -(Real.log (C / δ) + 1) / ((n : ℝ) ^ 2 * δ)
    have hCδ : 1 < C / δ := by
      rw [one_lt_div hδ]; linarith [hG₂.le.trans (homDensityFin_le_one F G₂),
        homDensityFin_nonneg F G₁, Nat.cast_nonneg (α := ℝ) A.card]
    have hθ₁_neg : θ₁ < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (by linarith [Real.log_pos hCδ])) (by positivity)
    have hmass := canonical_tail_bound F A G₁ θ₁ hδ fun G hG ↦ by
      have harg : (n : ℝ) ^ 2 * θ₁ * δ = -(Real.log (C / δ) + 1) := by
        have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
        simp only [θ₁]; field_simp [hn2, hδ.ne']
      have hG' : T - δ ≤ homDensityFin F G := (Finset.mem_filter.mp hG).2
      have hnθ : (n : ℝ) ^ 2 * θ₁ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hθ₁_neg.le
      rw [← hC_def]; nlinarith
    refine ⟨θ₁, ?_⟩
    rw [hE_eq, div_lt_iff₀ (canonicalPartitionFun_pos F n θ₁)]
    rw [div_lt_iff₀ (canonicalPartitionFun_pos F n θ₁)] at hmass
    have hsplit : ∑ G : SimpleGraph (Fin n),
        Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) * homDensityFin F G ≤
        (T - δ) * canonicalPartitionFun F n θ₁ +
          ∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun G : SimpleGraph (Fin n) ↦ T - δ ≤ homDensityFin F G)]
      have hA : ∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) * homDensityFin F G ≤
          ∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) := Finset.sum_le_sum fun G _ ↦
        mul_le_of_le_one_right (Real.exp_nonneg _) (homDensityFin_le_one F G)
      have hB : ∑ G ∈ Finset.univ.filter
          (fun G : SimpleGraph (Fin n) ↦ ¬ (T - δ ≤ homDensityFin F G)),
          Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) * homDensityFin F G ≤
          (T - δ) * canonicalPartitionFun F n θ₁ := by
        calc _ ≤ ∑ G ∈ Finset.univ.filter
                (fun G : SimpleGraph (Fin n) ↦ ¬ (T - δ ≤ homDensityFin F G)),
                Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) * (T - δ) :=
              Finset.sum_le_sum fun G hG ↦ mul_le_mul_of_nonneg_left
                (le_of_not_ge (Finset.mem_filter.mp hG).2) (Real.exp_nonneg _)
          _ = (T - δ) * ∑ G ∈ Finset.univ.filter
                (fun G : SimpleGraph (Fin n) ↦ ¬ (T - δ ≤ homDensityFin F G)),
                Real.exp ((n : ℝ) ^ 2 * θ₁ * homDensityFin F G) := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (canonicalPartitionFun_def F n θ₁ ▸
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ Real.exp_nonneg _) (by linarith [homDensityFin_nonneg F G₁])
      linarith
    linarith
  have hhi : ∃ θ₂ : ℝ, T < E θ₂ := by
    set δ : ℝ := (homDensityFin F G₂ - T) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    let A : Finset (SimpleGraph (Fin n)) := Finset.univ.filter fun G ↦ homDensityFin F G ≤ T + δ
    set C : ℝ := (A.card : ℝ) + 1 with hC_def
    set θ₂ : ℝ := (Real.log (C / δ) + 1) / ((n : ℝ) ^ 2 * δ)
    have hCδ : 1 < C / δ := by
      rw [one_lt_div hδ]; linarith [homDensityFin_le_one F G₂,
        (homDensityFin_nonneg F G₁).trans hG₁.le, Nat.cast_nonneg (α := ℝ) A.card]
    have hθ₂_pos : 0 < θ₂ := div_pos (by linarith [Real.log_pos hCδ]) (by positivity)
    have hmass := canonical_tail_bound F A G₂ θ₂ hδ fun G hG ↦ by
      have harg : (n : ℝ) ^ 2 * θ₂ * δ = Real.log (C / δ) + 1 := by
        have hn2 : (n : ℝ) ^ 2 ≠ 0 := by positivity
        simp only [θ₂]; field_simp [hn2, hδ.ne']
      have hG' : homDensityFin F G ≤ T + δ := (Finset.mem_filter.mp hG).2
      have hnθ : 0 ≤ (n : ℝ) ^ 2 * θ₂ := by positivity
      rw [← hC_def]; nlinarith
    refine ⟨θ₂, ?_⟩
    rw [hE_eq, lt_div_iff₀ (canonicalPartitionFun_pos F n θ₂)]
    rw [div_lt_iff₀ (canonicalPartitionFun_pos F n θ₂)] at hmass
    set SA : ℝ := ∑ G ∈ A, Real.exp ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G)
    let B := Finset.univ.filter fun G : SimpleGraph (Fin n) ↦ ¬ (homDensityFin F G ≤ T + δ)
    have hnum_ge : (T + δ) * (canonicalPartitionFun F n θ₂ - SA) ≤
        ∑ G : SimpleGraph (Fin n),
          Real.exp ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G) * homDensityFin F G := by
      have hsp : canonicalPartitionFun F n θ₂ - SA =
          ∑ G ∈ B, Real.exp ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G) := by
        rw [canonicalPartitionFun_def, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun G : SimpleGraph (Fin n) ↦ homDensityFin F G ≤ T + δ)]; ring
      rw [hsp, Finset.mul_sum]
      exact (Finset.sum_le_sum fun G hG ↦ by
        nlinarith [lt_of_not_ge (Finset.mem_filter.mp hG).2,
          Real.exp_pos ((n : ℝ) ^ 2 * θ₂ * homDensityFin F G)]).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun G _ _ ↦ mul_nonneg (Real.exp_nonneg _) (homDensityFin_nonneg F G))
    have hSA_nn : 0 ≤ SA := Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hTδ_le : T + δ ≤ 1 := by linarith [homDensityFin_le_one F G₂]
    nlinarith [hTδ_le, canonicalPartitionFun_pos F n θ₂]
  obtain ⟨θ₁, hθ₁⟩ := hlo; obtain ⟨θ₂, hθ₂⟩ := hhi
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (hE_strict.lt_iff_lt.mp (hθ₁.trans hθ₂)).le
    hE_cont.continuousOn ⟨hθ₁.le, hθ₂.le⟩
  exact ⟨θ, hθ, fun θ' hθ' ↦ hE_strict.injective (hθ'.trans hθ.symm)⟩

/-! ### 2. Microcanonical Volume Regularity, Theorem 1.3, and Lemma 1.4 -/

/-- Variational limiting specific relative entropy
`s_∞(T, θ) = ψ(θ) - sup_{x ∈ constrainedGraphons F T} (θ * t(F, x) - I(x))`. -/
noncomputable def specificRelativeEntropyVar {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T θ : ℝ) : ℝ :=
  limitingFreeEnergy F θ -
    ⨆ x : constrainedGraphons F T, (θ * homDensityOnSpace F x.1 - graphonEntropy x.1)

/-- Definitional unfolding of `specificRelativeEntropyVar`. -/
theorem specificRelativeEntropyVar_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T θ : ℝ) :
    specificRelativeEntropyVar F T θ =
      limitingFreeEnergy F θ -
        ⨆ x : constrainedGraphons F T,
          (θ * homDensityOnSpace F x.1 - graphonEntropy x.1) := by rfl

private theorem exists_isMinOn_graphonEntropy {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T : ℝ} (hne : (constrainedGraphons F T).Nonempty) :
    ∃ x₀ ∈ constrainedGraphons F T,
      (∀ x ∈ constrainedGraphons F T, graphonEntropy x₀ ≤ graphonEntropy x) ∧
      sInf (graphonEntropy '' constrainedGraphons F T) = graphonEntropy x₀ := by
  obtain ⟨x₀, hx₀, hx₀_min⟩ := LowerSemicontinuousOn.exists_isMinOn hne
    (isCompact_constrainedGraphons F T) (lowerSemicontinuous_graphonEntropy.lowerSemicontinuousOn _)
  have hmin : ∀ x ∈ constrainedGraphons F T, graphonEntropy x₀ ≤ graphonEntropy x :=
    fun x hx ↦ hx₀_min hx
  have hbdd : BddBelow (graphonEntropy '' constrainedGraphons F T) :=
    ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
  refine ⟨x₀, hx₀, hmin, le_antisymm
    (csInf_le hbdd ⟨x₀, hx₀, rfl⟩)
    (le_csInf (hne.image _) fun _ ⟨y, hy, h⟩ ↦ h ▸ hmin y hy)⟩

/-- When `constrainedGraphons F T` is nonempty,
`specificRelativeEntropyVar F T θ = ψ(θ) - θ * T + inf_{x ∈ \tilde W^*} I(x)`. -/
theorem specificRelativeEntropyVar_eq_add_sInf {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T : ℝ} (hne : (constrainedGraphons F T).Nonempty) (θ : ℝ) :
    specificRelativeEntropyVar F T θ =
      limitingFreeEnergy F θ - θ * T + sInf (graphonEntropy '' constrainedGraphons F T) := by
  obtain ⟨x₀, hx₀, hx₀_min, hsInf⟩ := exists_isMinOn_graphonEntropy F hne
  have : Nonempty (constrainedGraphons F T) := hne.to_subtype
  have hbdd : BddAbove (range fun x : constrainedGraphons F T ↦
      θ * homDensityOnSpace F x.1 - graphonEntropy x.1) :=
    ⟨θ * T - graphonEntropy x₀, fun _ ⟨x, h⟩ ↦ h ▸ by
      dsimp only
      rw [(mem_constrainedGraphons F).mp x.2]; linarith [hx₀_min x.1 x.2]⟩
  have hsup : (⨆ x : constrainedGraphons F T,
      (θ * homDensityOnSpace F x.1 - graphonEntropy x.1)) = θ * T - graphonEntropy x₀ :=
    le_antisymm (ciSup_le fun x ↦ by
      rw [(mem_constrainedGraphons F).mp x.2]; linarith [hx₀_min x.1 x.2])
      (by have hle := le_ciSup hbdd ⟨x₀, hx₀⟩; rwa [(mem_constrainedGraphons F).mp hx₀] at hle)
  rw [specificRelativeEntropyVar_def, hsup, hsInf]; ring

/-- Nonnegativity of `specificRelativeEntropyVar F T θ` whenever `constrainedGraphons F T` is
nonempty. -/
theorem specificRelativeEntropyVar_nonneg {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T : ℝ} (hne : (constrainedGraphons F T).Nonempty) (θ : ℝ) :
    0 ≤ specificRelativeEntropyVar F T θ := by
  have : Nonempty (constrainedGraphons F T) := hne.to_subtype
  rw [specificRelativeEntropyVar_def, sub_nonneg]
  exact ciSup_le fun x ↦ limitingFreeEnergy_def F θ ▸ le_ciSup (bddAbove_limitingFreeEnergy F θ) x.1

/-- `specificRelativeEntropyVar F T θ = 0` iff some constrained graphon achieves
`limitingFreeEnergy F θ`. -/
theorem specificRelativeEntropyVar_eq_zero_iff_exists_max {V : Type*} [Fintype V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {T : ℝ} (hne : (constrainedGraphons F T).Nonempty)
    (θ : ℝ) :
    specificRelativeEntropyVar F T θ = 0 ↔
      ∃ x ∈ constrainedGraphons F T,
        θ * homDensityOnSpace F x - graphonEntropy x = limitingFreeEnergy F θ := by
  obtain ⟨x₀, hx₀, hx₀_min, hsInf⟩ := exists_isMinOn_graphonEntropy F hne
  rw [specificRelativeEntropyVar_eq_add_sInf F hne θ, hsInf]
  refine ⟨fun h0 ↦ ⟨x₀, hx₀, by rw [(mem_constrainedGraphons F).mp hx₀]; linarith⟩,
    fun ⟨x, hx, hmax⟩ ↦ ?_⟩
  have h2 : θ * homDensityOnSpace F x₀ - graphonEntropy x₀ ≤ limitingFreeEnergy F θ :=
    limitingFreeEnergy_def F θ ▸ le_ciSup (bddAbove_limitingFreeEnergy F θ) x₀
  rw [(mem_constrainedGraphons F).mp hx] at hmax; rw [(mem_constrainedGraphons F).mp hx₀] at h2
  linarith [hx₀_min x hx]

/-- Ensemble equivalence (**Definition 1.2**): `n⁻² S_n(P_mic | P_can) → 0`. -/
def IsEnsembleEquivalent {V : Type*} [Fintype V] (F : SimpleGraph V) (T θ : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * relativeEntropy F n (T n) (θ n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsEnsembleEquivalent`. -/
theorem isEnsembleEquivalent_def {V : Type*} [Fintype V] (F : SimpleGraph V) (T θ : ℕ → ℝ) :
    IsEnsembleEquivalent F T θ ↔
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * relativeEntropy F n (T n) (θ n))
        atTop (𝓝 0) := by rfl

/-- Microcanonical volume regularity for a graphical sequence `T n → T₀`:
`n⁻² log |M_n(T n)| → -inf_{x ∈ \tilde W^*(T₀)} I(x)`. -/
def IsMicrocanonicallyRegular {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    (T : ℕ → ℝ) (T₀ : ℝ) : Prop :=
  (∀ᶠ n in atTop, IsGraphical F n (T n)) ∧
    Tendsto T atTop (𝓝 T₀) ∧
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet F n (T n)).ncard : ℝ))
      atTop (𝓝 (-sInf (graphonEntropy '' constrainedGraphons F T₀)))

/-- Definitional unfolding of `IsMicrocanonicallyRegular`. -/
theorem isMicrocanonicallyRegular_def {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T : ℕ → ℝ) (T₀ : ℝ) :
    IsMicrocanonicallyRegular F T T₀ ↔
      (∀ᶠ n in atTop, IsGraphical F n (T n)) ∧
        Tendsto T atTop (𝓝 T₀) ∧
        Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet F n (T n)).ncard : ℝ))
          atTop (𝓝 (-sInf (graphonEntropy '' constrainedGraphons F T₀))) := by rfl

/-- **Theorem 1.3** (`th:Limit`): along any microcanonically regular sequence `T n → T₀` and
convergent canonical multiplier `θ n → θ₀`, the specific relative entropy converges to
`specificRelativeEntropyVar F T₀ θ₀`. -/
theorem th_Limit {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hreg : IsMicrocanonicallyRegular F T T₀) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hne : (constrainedGraphons F T₀).Nonempty) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * relativeEntropy F n (T n) (θ n)) atTop
      (𝓝 (specificRelativeEntropyVar F T₀ θ₀)) := by
  obtain ⟨hgraph, hT, hvol⟩ := (isMicrocanonicallyRegular_def F T T₀).mp hreg
  have hlim := hvol.neg.sub ((hθ.mul hT).sub (tendsto_freeEnergy_of_tendsto F hθ))
  rw [show -(-sInf (graphonEntropy '' constrainedGraphons F T₀)) -
      (θ₀ * T₀ - limitingFreeEnergy F θ₀) = specificRelativeEntropyVar F T₀ θ₀ by
    rw [specificRelativeEntropyVar_eq_add_sInf F hne θ₀]; ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [hgraph, eventually_ge_atTop 1] with n hn_graph hn1
  have hn2 : ((n : ℝ) ^ 2) ≠ 0 := by positivity
  rw [relativeEntropy_eq_of_isGraphical F hn_graph (θ n)]; field_simp [hn2]

private theorem exists_delta_sInf_graphonEntropy_ge {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : GraphonSpaceI, |homDensityOnSpace F x - T₀| ≤ δ →
      sInf (graphonEntropy '' constrainedGraphons F T₀) - ε ≤ graphonEntropy x := by
  by_contra h; push Not at h
  choose x hx_dist hx_ent using fun m : ℕ ↦ h (1 / ((m : ℝ) + 1)) (by positivity)
  obtain ⟨x₀, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq (fun m ↦ mem_univ (x m))
  have hhom_T0 : Tendsto (fun m ↦ homDensityOnSpace F (x (φ m))) atTop (𝓝 T₀) := by
    rw [Metric.tendsto_atTop]; intro r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
    refine ⟨M, fun m hm ↦ ?_⟩
    have h2 : (M : ℝ) ≤ (φ m : ℝ) := by exact_mod_cast hm.trans (hφ_mono.id_le m)
    have h4 : 1 < r * (M : ℝ) := by rwa [div_lt_iff₀ hr, mul_comm] at hM
    exact (Real.dist_eq _ _).trans_lt ((hx_dist (φ m)).trans_lt
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith))
  have hx₀_mem : x₀ ∈ constrainedGraphons F T₀ := (mem_constrainedGraphons F).mpr <|
    tendsto_nhds_unique
      (((continuous_homDensityOnSpace F).continuousAt.tendsto).comp hφ_lim) hhom_T0
  have hbdd : BddBelow (graphonEntropy '' constrainedGraphons F T₀) :=
    ⟨-(Real.log 2 / 2), fun _ ⟨y, _, h⟩ ↦ h ▸ (graphonEntropy_mem_Icc y).1⟩
  have hx₀_ge : sInf (graphonEntropy '' constrainedGraphons F T₀) ≤ graphonEntropy x₀ :=
    csInf_le hbdd ⟨x₀, hx₀_mem, rfl⟩
  have hev : ∀ᶠ m in atTop,
      sInf (graphonEntropy '' constrainedGraphons F T₀) - ε < graphonEntropy (x (φ m)) :=
    hφ_lim.eventually (lowerSemicontinuous_graphonEntropy x₀ _ (by linarith))
  obtain ⟨m, hm⟩ := hev.exists
  linarith [hx_ent (φ m)]

private theorem eventually_open_sub_thick {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (T₀ δ : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      {G : SimpleGraph (Fin n) |
          SeparationQuotient.mk (finiteGraphGraphon G) ∈
            {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| < δ}} ⊆
        thickMicrocanonicalSet F n T₀ δ := by
  filter_upwards [eventually_ge_atTop 1] with n hn1 G hG
  change |homDensityOnSpace F (SeparationQuotient.mk (finiteGraphGraphon G)) - T₀| < δ at hG
  rw [homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn1 G] at hG
  exact (mem_thickMicrocanonicalSet F).mpr hG.le

private theorem eventually_thick_ncard_pos {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ δ : ℝ} (hδ : 0 < δ) (hne : (constrainedGraphons F T₀).Nonempty) :
    ∀ᶠ n : ℕ in atTop, 0 < Nat.card (thickMicrocanonicalSet F n T₀ δ) := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact eventually_card_pos_of_isOpen
    (isOpen_lt ((continuous_homDensityOnSpace F).sub continuous_const).abs continuous_const)
    ⟨x₀, by change |homDensityOnSpace F x₀ - T₀| < δ
            rwa [(mem_constrainedGraphons F).mp hx₀, sub_self, abs_zero]⟩
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) (eventually_open_sub_thick F T₀ δ)

private theorem limsup_div_sq_log_card_le_of_closed_nbhd {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ δ ε : ℝ} (hδ : 0 < δ) (hne : (constrainedGraphons F T₀).Nonempty)
    (hδ_ent : ∀ x : GraphonSpaceI, |homDensityOnSpace F x - T₀| ≤ δ →
      sInf (graphonEntropy '' constrainedGraphons F T₀) - ε ≤ graphonEntropy x)
    (A : ∀ n, Set (SimpleGraph (Fin n)))
    (hsub : ∀ᶠ n : ℕ in atTop, A n ⊆
      {G : SimpleGraph (Fin n) |
        SeparationQuotient.mk (finiteGraphGraphon G) ∈
          {x : GraphonSpaceI | |homDensityOnSpace F x - T₀| ≤ δ}}) :
    limsup (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((A n).ncard : ℝ)) atTop ≤
      -sInf (graphonEntropy '' constrainedGraphons F T₀) + ε := by
  let K : Set GraphonSpaceI := {x | |homDensityOnSpace F x - T₀| ≤ δ}
  have hK_closed : IsClosed K :=
    isClosed_le ((continuous_homDensityOnSpace F).sub continuous_const).abs continuous_const
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀K : x₀ ∈ K := by
    change |homDensityOnSpace F x₀ - T₀| ≤ δ
    rw [(mem_constrainedGraphons F).mp hx₀, sub_self, abs_zero]; exact hδ.le
  set rENN : ℝ≥0∞ := ⨅ x ∈ K, graphonRateENNReal halfI x
  have hup : limsup (fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2) atTop ≤
      Real.log 2 / 2 - rENN.toReal :=
    limsup_div_sq_log_card_le_of_isClosed hK_closed ⟨x₀, hx₀K⟩ A hsub
  have hr_ge : ENNReal.ofReal (sInf (graphonEntropy '' constrainedGraphons F T₀) - ε +
      Real.log 2 / 2) ≤ rENN := le_iInf₂ fun x hx ↦ by
    rw [graphonRateENNReal_of_mem_Ioo half_I_mem_Ioo, halfI_val]
    exact ENNReal.ofReal_le_ofReal (by linarith [hδ_ent x hx, graphonEntropy_def x])
  have hr_lt : rENN < ⊤ := (iInf₂_le x₀ hx₀K).trans_lt
    (by rw [graphonRateENNReal_of_mem_Ioo half_I_mem_Ioo]; exact ENNReal.ofReal_lt_top)
  have hr_toReal : sInf (graphonEntropy '' constrainedGraphons F T₀) - ε + Real.log 2 / 2 ≤
      rENN.toReal := by
    have h1 := ENNReal.toReal_mono hr_lt.ne hr_ge
    by_cases hnn : 0 ≤ sInf (graphonEntropy '' constrainedGraphons F T₀) - ε + Real.log 2 / 2
    · rwa [ENNReal.toReal_ofReal hnn] at h1
    · push Not at hnn; exact hnn.le.trans ENNReal.toReal_nonneg
  have hrew : (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((A n).ncard : ℝ)) =
      fun n : ℕ ↦ Real.log (Nat.card (A n) : ℝ) / (n : ℝ) ^ 2 := by
    ext n; rw [Nat.card_coe_set_eq]; ring
  rw [hrew]; linarith

/-- Unconditional upper bound on microcanonical exponential volume for ANY sequence `T n → T₀`. -/
theorem limsup_div_sq_log_card_microcanonical_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T : ℕ → ℝ} {T₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀)) (hne : (constrainedGraphons F T₀).Nonempty) :
    limsup (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet F n (T n)).ncard : ℝ))
      atTop ≤ -sInf (graphonEntropy '' constrainedGraphons F T₀) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδ_ent⟩ := exists_delta_sInf_graphonEntropy_ge F (T₀ := T₀) hε
  refine limsup_div_sq_log_card_le_of_closed_nbhd F hδ hne hδ_ent
    (fun n ↦ microcanonicalSet F n (T n)) ?_
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hT) δ hδ
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn G hG
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hTn : |T n - T₀| ≤ δ := (Real.dist_eq (T n) T₀ ▸ hN n ((le_max_left N 1).trans hn)).le
  change |homDensityOnSpace F (SeparationQuotient.mk (finiteGraphGraphon G)) - T₀| ≤ δ
  rwa [homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn1 G, (mem_microcanonicalSet F).mp hG]

private theorem le_liminf_div_sq_log_card_thick {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] {T₀ δ : ℝ} (hδ : 0 < δ)
    (hne : (constrainedGraphons F T₀).Nonempty) :
    -sInf (graphonEntropy '' constrainedGraphons F T₀) ≤
      liminf (fun n : ℕ ↦
        (1 / (n : ℝ) ^ 2) * Real.log ((thickMicrocanonicalSet F n T₀ δ).ncard : ℝ)) atTop := by
  obtain ⟨x₀, hx₀, _, hsInf⟩ := exists_isMinOn_graphonEntropy F hne
  have hlow := le_liminf_div_sq_log_card_of_mem_isOpen
    (isOpen_lt ((continuous_homDensityOnSpace F).sub continuous_const).abs continuous_const)
    (by change |homDensityOnSpace F x₀ - T₀| < δ
        rwa [(mem_constrainedGraphons F).mp hx₀, sub_self, abs_zero])
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) (eventually_open_sub_thick F T₀ δ)
  have hrew : (fun n : ℕ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((thickMicrocanonicalSet F n T₀ δ).ncard : ℝ)) =
      fun n : ℕ ↦ Real.log (Nat.card (thickMicrocanonicalSet F n T₀ δ) : ℝ) / (n : ℝ) ^ 2 := by
    ext n; rw [Nat.card_coe_set_eq]; ring
  rw [hrew, hsInf, graphonEntropy_def]; linarith

private theorem card_image_homDensityFin_le {V : Type*} [Fintype V] (F : SimpleGraph V) (n : ℕ)
    (S : Set (SimpleGraph (Fin n))) :
    (homDensityFin F '' S).ncard ≤ n ^ Fintype.card V + 1 := by
  classical
  have hbound : ∀ G : SimpleGraph (Fin n), Nat.card (F →g G) ≤ n ^ Fintype.card V := fun G ↦
    (Nat.card_le_card_of_injective (fun f : F →g G ↦ (f : V → Fin n))
      fun _ _ h ↦ DFunLike.coe_injective h).trans_eq (by simp [Nat.card_eq_fintype_card])
  let g : Fin (n ^ Fintype.card V + 1) → ℝ := fun k ↦ (k.1 : ℝ) / ((n : ℝ) ^ Fintype.card V)
  have hsub : homDensityFin F '' S ⊆ range g := fun _ ⟨G, _, h⟩ ↦ h ▸
    ⟨⟨Nat.card (F →g G), Nat.lt_succ_of_le (hbound G)⟩,
      by simp only [g, homDensityFin_def, Fintype.card_fin]⟩
  calc (homDensityFin F '' S).ncard
      ≤ (range g).ncard := Set.ncard_le_ncard hsub (Set.finite_range g)
    _ ≤ Fintype.card (Fin (n ^ Fintype.card V + 1)) := by
        rw [Set.ncard_eq_toFinset_card _ (Set.finite_range g),
          show (Set.finite_range g).toFinset = Finset.univ.image g by ext x; simp]
        exact Finset.card_image_le
    _ = n ^ Fintype.card V + 1 := Fintype.card_fin _

private theorem tendsto_div_sq_log_pow_add_one (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ) ^ 2) * Real.log ((n : ℝ) ^ m + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((m : ℝ) + 1) * (Real.log (n : ℝ) / (n : ℝ) ^ 2)) atTop (𝓝 0) := by
    have hlog : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using
      ((hlog.mul tendsto_one_div_atTop_nhds_zero_nat).const_mul ((m : ℝ) + 1)).congr fun n ↦ by ring
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 1] with n _
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) m]))
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ^ m + 1 ≤ (n : ℝ) ^ (m + 1) := by
      rw [pow_succ]; nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ (n : ℝ) by linarith) (n := m)]
    have hlog_le : Real.log ((n : ℝ) ^ m + 1) ≤ ((m : ℝ) + 1) * Real.log (n : ℝ) := by
      have hl := Real.log_le_log (by positivity) hle
      rwa [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)).trans_eq
      (by ring)

private def mkStrictSeq (N₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (N₀ 0) 1
  | m + 1 => max (mkStrictSeq N₀ m + 1) (N₀ (m + 1))

private theorem mkStrictSeq_ge (N₀ : ℕ → ℕ) (m : ℕ) : N₀ m ≤ mkStrictSeq N₀ m := by
  cases m <;> simp [mkStrictSeq]

private theorem strictMono_mkStrictSeq (N₀ : ℕ → ℕ) : StrictMono (mkStrictSeq N₀) :=
  strictMono_nat_of_lt_succ fun m ↦ by simp only [mkStrictSeq]; omega

/-- Existence of a microcanonically regular graphical sequence `T n → T₀` for every finite simple
graph `F` with `1 ≤ F.edgeFinset.card` and every `T₀ ∈ [0, 1]`. -/
theorem exists_isMicrocanonicallyRegular {V : Type*} [Fintype V] (F : SimpleGraph V)
    [DecidableRel F.Adj] (hk : 1 ≤ F.edgeFinset.card) {T₀ : ℝ} (hT₀ : T₀ ∈ Icc (0 : ℝ) 1) :
    ∃ T : ℕ → ℝ, IsMicrocanonicallyRegular F T T₀ := by
  classical
  have hne : (constrainedGraphons F T₀).Nonempty := nonempty_constrainedGraphons F hk hT₀
  set L : ℝ := -sInf (graphonEntropy '' constrainedGraphons F T₀)
  have hstep : ∀ m : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      0 < (thickMicrocanonicalSet F n T₀ (1 / ((m : ℝ) + 1))).ncard ∧
      L - 1 / ((m : ℝ) + 1) ≤ (1 / (n : ℝ) ^ 2) *
        Real.log ((thickMicrocanonicalSet F n T₀ (1 / ((m : ℝ) + 1))).ncard : ℝ) := fun m ↦ by
    set δ : ℝ := 1 / ((m : ℝ) + 1); have hδ : 0 < δ := by positivity
    have hev := eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (show L - δ < L by linarith) (le_liminf_div_sq_log_card_thick F hδ hne))
      ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_ncard_mem_Icc n _).1⟩⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_thick_ncard_pos F hδ hne).and hev)
    exact ⟨N, fun n hn ↦ ⟨by rw [← Nat.card_coe_set_eq]; exact (hN n hn).1, (hN n hn).2.le⟩⟩
  choose N₀ hN₀ using hstep
  let N : ℕ → ℕ := mkStrictSeq N₀
  have hN_ge := mkStrictSeq_ge N₀; have hN_strict := strictMono_mkStrictSeq N₀
  let idx : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun m ↦ N m ≤ n) n
  have hidx_le : ∀ n, N 0 ≤ n → N (idx n) ≤ n :=
    fun n hn ↦ Nat.findGreatest_spec (P := fun m ↦ N m ≤ n) (Nat.zero_le n) hn
  have hidx_ge : ∀ m n, N m ≤ n → m ≤ idx n :=
    fun m n hmn ↦ Nat.le_findGreatest ((hN_strict.id_le m).trans hmn) hmn
  have hchoose_T : ∀ n, ∃ t : ℝ, N 0 ≤ n → IsGraphical F n t ∧ |t - T₀| ≤ 1 / ((idx n : ℝ) + 1) ∧
      (thickMicrocanonicalSet F n T₀ (1 / ((idx n : ℝ) + 1))).ncard ≤
        (n ^ Fintype.card V + 1) * (microcanonicalSet F n t).ncard := fun n ↦ by
    by_cases hn : N 0 ≤ n
    · set m := idx n
      set S : Set (SimpleGraph (Fin n)) := thickMicrocanonicalSet F n T₀ (1 / ((m : ℝ) + 1))
      have hS_ne : S.Nonempty :=
        (Set.ncard_pos S.toFinite).mp (hN₀ m n ((hN_ge m).trans (hidx_le n hn))).1
      let vals : Finset ℝ := (homDensityFin F '' S).toFinite.toFinset
      have hvals_ne : vals.Nonempty :=
        let ⟨G, hG⟩ := hS_ne; ⟨homDensityFin F G, (Set.Finite.mem_toFinset _).mpr ⟨G, hG, rfl⟩⟩
      obtain ⟨t, ht_mem, ht_max⟩ :=
        Finset.exists_max_image vals (fun r ↦ (microcanonicalSet F n r).ncard) hvals_ne
      obtain ⟨G₀, hG₀S, hG₀t⟩ := (Set.Finite.mem_toFinset _).mp ht_mem
      refine ⟨t, fun _ ↦ ⟨(isGraphical_def F n t).mpr ⟨G₀, (mem_microcanonicalSet F).mpr hG₀t⟩,
        by rw [← hG₀t]; exact (mem_thickMicrocanonicalSet F).mp hG₀S, ?_⟩⟩
      have hS_sub : S.toFinite.toFinset ⊆
          vals.biUnion fun r ↦ (microcanonicalSet F n r).toFinite.toFinset := fun G hG ↦
        Finset.mem_biUnion.mpr ⟨homDensityFin F G,
          (Set.Finite.mem_toFinset _).mpr ⟨G, (Set.Finite.mem_toFinset _).mp hG, rfl⟩,
          (Set.Finite.mem_toFinset _).mpr ((mem_microcanonicalSet F).mpr rfl)⟩
      have hcard_le : S.ncard ≤ vals.card * (microcanonicalSet F n t).ncard := by
        rw [Set.ncard_eq_toFinset_card S S.toFinite]
        calc S.toFinite.toFinset.card
            ≤ (vals.biUnion fun r ↦ (microcanonicalSet F n r).toFinite.toFinset).card :=
              Finset.card_le_card hS_sub
          _ ≤ ∑ r ∈ vals, ((microcanonicalSet F n r).toFinite.toFinset).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ vals, (microcanonicalSet F n t).ncard := Finset.sum_le_sum fun r hr ↦ by
              rw [← Set.ncard_eq_toFinset_card _ (microcanonicalSet F n r).toFinite]
              exact ht_max r hr
          _ = vals.card * (microcanonicalSet F n t).ncard := by simp
      have hvals_le : vals.card ≤ n ^ Fintype.card V + 1 := by
        rw [← Set.ncard_eq_toFinset_card _ (homDensityFin F '' S).toFinite]
        exact card_image_homDensityFin_le F n S
      exact hcard_le.trans (Nat.mul_le_mul_right _ hvals_le)
    · exact ⟨T₀, fun h ↦ absurd h hn⟩
  choose T hT_spec using hchoose_T
  have hT_lim : Tendsto T atTop (𝓝 T₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    refine ⟨N M, fun n hn ↦ ?_⟩
    have hn0 : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le M)).trans hn
    have h2 : (M : ℝ) ≤ (idx n : ℝ) := by exact_mod_cast hidx_ge M n hn
    have h3 : 1 < ε * (M : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hM
    exact (Real.dist_eq _ _).trans_lt ((hT_spec n hn0).2.1.trans_lt
      (by rw [div_lt_iff₀ (by positivity)]; nlinarith))
  refine ⟨T, (isMicrocanonicallyRegular_def F T T₀).mpr
    ⟨eventually_atTop.mpr ⟨N 0, fun n hn ↦ (hT_spec n hn).1⟩, hT_lim, ?_⟩⟩
  have hlow : L ≤ liminf (fun n : ℕ ↦
      (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet F n (T n)).ncard : ℝ)) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hpen := (tendsto_div_sq_log_pow_add_one (Fintype.card V)).eventually
      (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
    have hev : ∀ᶠ n : ℕ in atTop,
        L - ε ≤ (1 / (n : ℝ) ^ 2) * Real.log ((microcanonicalSet F n (T n)).ncard : ℝ) := by
      filter_upwards [eventually_ge_atTop (N M), hpen] with n hn hpen_n
      have hn0 : N 0 ≤ n := (hN_strict.monotone (Nat.zero_le M)).trans hn
      obtain ⟨hgr, _, hcard⟩ := hT_spec n hn0
      have hS_spec := hN₀ (idx n) n ((hN_ge (idx n)).trans (hidx_le n hn0))
      have hM_le : (M : ℝ) ≤ (idx n : ℝ) := by exact_mod_cast hidx_ge M n hn
      have h3 : 2 < ε * (M : ℝ) := by rwa [div_lt_iff₀ hε, mul_comm] at hM
      have hδ_lt : 1 / ((idx n : ℝ) + 1) < ε / 2 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      have hmic_pos : (0 : ℝ) < ((microcanonicalSet F n (T n)).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ((isGraphical_def F n (T n)).mp hgr)
      have hlog_card := Real.log_le_log (by exact_mod_cast hS_spec.1) (show
          ((thickMicrocanonicalSet F n T₀ (1 / ((idx n : ℝ) + 1))).ncard : ℝ) ≤
            ((n : ℝ) ^ Fintype.card V + 1) * ((microcanonicalSet F n (T n)).ncard : ℝ) by
        exact_mod_cast hcard)
      rw [Real.log_mul (by positivity) hmic_pos.ne'] at hlog_card
      have hdiv := mul_le_mul_of_nonneg_left hlog_card (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ) ^ 2)
      rw [mul_add] at hdiv; linarith [hS_spec.2]
    linarith [le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun n ↦
      (div_sq_log_ncard_mem_Icc n _).2) hev]
  exact tendsto_of_le_liminf_of_limsup_le hlow
    (limsup_div_sq_log_card_microcanonical_le F hT_lim hne)
    ⟨Real.log 2 / 2, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_ncard_mem_Icc n _).2⟩⟩
    ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_ncard_mem_Icc n _).1⟩⟩

private theorem uniformOn_real_singleton_mem {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} {G : α} (hG : G ∈ S) :
    (ProbabilityTheory.uniformOn S).real {G} = (S.ncard : ℝ)⁻¹ := by
  classical
  have hf := S.toFinite
  have h1 := ProbabilityTheory.uniformOn_apply_finset (s := hf.toFinset) (t := {G})
  simp only [Finset.coe_singleton, Set.Finite.coe_toFinset] at h1
  have hi : hf.toFinset ∩ {G} = {G} :=
    Finset.inter_eq_right.mpr (Finset.singleton_subset_iff.mpr (hf.mem_toFinset.mpr hG))
  rw [Measure.real, h1, hi, Finset.card_singleton, Nat.cast_one, one_div,
    Set.ncard_eq_toFinset_card S hf, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem uniformOn_real_singleton_notMem {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} {G : α} (hG : G ∉ S) :
    (ProbabilityTheory.uniformOn S).real {G} = 0 := by
  classical
  have hf := S.toFinite
  have h1 := ProbabilityTheory.uniformOn_apply_finset (s := hf.toFinset) (t := {G})
  simp only [Finset.coe_singleton, Set.Finite.coe_toFinset] at h1
  have hi : hf.toFinset ∩ {G} = ∅ := by ext H; simp [hG]
  rw [Measure.real, h1, hi, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div, ENNReal.toReal_zero]

private theorem sum_uniformOn_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Set α} (hS : S.Nonempty) :
    ∑ G : α, (ProbabilityTheory.uniformOn S).real {G} = 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn S) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn S.toFinite hS
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

private theorem toReal_klDiv_uniformOn_canonical {V : Type*} [Fintype V] (F : SimpleGraph V)
    {n : ℕ} {S : Set (SimpleGraph (Fin n))} (hS : S.Nonempty) (θ : ℝ) :
    (InformationTheory.klDiv (ProbabilityTheory.uniformOn S) (canonicalMeasure F n θ)).toReal =
      -Real.log (S.ncard : ℝ) -
        (n : ℝ) ^ 2 *
          (θ * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - freeEnergy F n θ) := by
  classical
  have : IsProbabilityMeasure (ProbabilityTheory.uniformOn S) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn S.toFinite hS
  have hkl := TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (μ := ProbabilityTheory.uniformOn S) (ν := canonicalMeasure F n θ)
    (canonicalMeasure_singleton_ne_zero F n θ)
  have hpos_card : (0 : ℝ) < (S.ncard : ℝ) := by exact_mod_cast (Set.ncard_pos S.toFinite).mpr hS
  have hprob := sum_uniformOn_real_singleton hS
  have hsum : ∑ G : SimpleGraph (Fin n),
      (ProbabilityTheory.uniformOn S).real {G} *
        Real.log ((ProbabilityTheory.uniformOn S).real {G} /
          (canonicalMeasure F n θ).real {G}) =
      -Real.log (S.ncard : ℝ) -
        (n : ℝ) ^ 2 *
          (θ * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - freeEnergy F n θ) := by
    have hterm : ∀ G : SimpleGraph (Fin n),
        (ProbabilityTheory.uniformOn S).real {G} *
          Real.log ((ProbabilityTheory.uniformOn S).real {G} /
            (canonicalMeasure F n θ).real {G}) =
          (ProbabilityTheory.uniformOn S).real {G} *
            (-Real.log (S.ncard : ℝ) + (n : ℝ) ^ 2 * freeEnergy F n θ) -
          ((n : ℝ) ^ 2 * θ) *
            ((ProbabilityTheory.uniformOn S).real {G} * homDensityFin F G) := fun G ↦ by
      by_cases hG : G ∈ S
      · rw [uniformOn_real_singleton_mem hG, canonicalMeasure_singleton, div_eq_mul_inv,
          Real.log_mul (inv_ne_zero hpos_card.ne') (inv_ne_zero (Real.exp_pos _).ne'),
          Real.log_inv, Real.log_inv, Real.log_exp]; ring
      · rw [uniformOn_real_singleton_notMem hG]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hprob, one_mul]
    rw [integral_fintype Integrable.of_finite]; simp only [smul_eq_mul]; ring
  have hnonneg : 0 ≤ ∑ G : SimpleGraph (Fin n),
      (ProbabilityTheory.uniformOn S).real {G} *
        Real.log ((ProbabilityTheory.uniformOn S).real {G} /
          (canonicalMeasure F n θ).real {G}) := by
    have h2 := InformationTheory.integral_llr_add_sub_measure_univ_nonneg
      (μ := ProbabilityTheory.uniformOn S) (ν := canonicalMeasure F n θ)
      (TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero
        (canonicalMeasure_singleton_ne_zero F n θ)) Integrable.of_finite
    rw [integral_fintype Integrable.of_finite, probReal_univ, probReal_univ,
      add_sub_cancel_right] at h2
    exact h2.trans_eq (Finset.sum_congr rfl fun G _ ↦ by
      rw [smul_eq_mul, Measure.llr_eq_log_real_div_real_singleton _ _ _
        (canonicalMeasure_singleton_ne_zero F n θ G) (measure_ne_top _ _)])
  rw [hkl, probReal_univ, probReal_univ, add_sub_cancel_right, ENNReal.toReal_ofReal hnonneg, hsum]

/-- Thickened microcanonical relative-entropy limit (iterated `n → ∞` then `δ ↓ 0`):
no microcanonical regularity assumption is needed for `thickMicrocanonicalMeasure`. -/
theorem th_Limit_thick {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hθ : Tendsto θ atTop (𝓝 θ₀)) (hne : (constrainedGraphons F T₀).Nonempty) :
    ∀ ε > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ᶠ n : ℕ in atTop,
      |(1 / (n : ℝ) ^ 2) *
          (InformationTheory.klDiv (thickMicrocanonicalMeasure F n T₀ δ)
            (canonicalMeasure F n (θ n))).toReal -
          specificRelativeEntropyVar F T₀ θ₀| < ε := by
  classical
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_ent⟩ :=
    exists_delta_sInf_graphonEntropy_ge F (T₀ := T₀) (show 0 < ε / 4 by linarith)
  set δ₀ : ℝ := min δ₁ (ε / (4 * (|θ₀| + 1)))
  refine ⟨δ₀, lt_min hδ₁ (by positivity), fun δ hδ ↦ ?_⟩
  have hδ_bound : (|θ₀| + 1) * δ < ε / 4 := by
    have h1 : δ < ε / (4 * (|θ₀| + 1)) := hδ.2.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1; linarith
  have hvol_lo : ∀ᶠ n : ℕ in atTop,
      -sInf (graphonEntropy '' constrainedGraphons F T₀) - ε / 4 <
        (1 / (n : ℝ) ^ 2) * Real.log ((thickMicrocanonicalSet F n T₀ δ).ncard : ℝ) :=
    eventually_lt_of_lt_liminf
      (lt_of_lt_of_le (by linarith) (le_liminf_div_sq_log_card_thick F hδ.1 hne))
      ⟨0, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_ncard_mem_Icc n _).1⟩⟩
  have hup_vol := limsup_div_sq_log_card_le_of_closed_nbhd F hδ.1 hne
    (fun x hx ↦ hδ₁_ent x (hx.trans (hδ.2.le.trans (min_le_left _ _))))
    (fun n ↦ thickMicrocanonicalSet F n T₀ δ) <| by
    filter_upwards [eventually_ge_atTop 1] with n hn1 G hG
    change |homDensityOnSpace F (SeparationQuotient.mk (finiteGraphGraphon G)) - T₀| ≤ δ
    rw [homDensityOnSpace_mk, homDensity_finiteGraphGraphon F hn1 G]
    exact (mem_thickMicrocanonicalSet F).mp hG
  have hvol_hi : ∀ᶠ n : ℕ in atTop,
      (1 / (n : ℝ) ^ 2) * Real.log ((thickMicrocanonicalSet F n T₀ δ).ncard : ℝ) <
        -sInf (graphonEntropy '' constrainedGraphons F T₀) + ε / 2 :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hup_vol (by linarith))
      ⟨Real.log 2 / 2, eventually_atTop.mpr ⟨0, fun n _ ↦ (div_sq_log_ncard_mem_Icc n _).2⟩⟩
  have hpsi_ev := (Metric.tendsto_atTop.mp (tendsto_freeEnergy_of_tendsto F hθ)) (ε / 8)
    (by linarith) |> fun ⟨N, hN⟩ ↦
      eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  have hθ_ev := (Metric.tendsto_atTop.mp hθ) (min 1 (ε / (8 * (|T₀| + 1)))) (by positivity) |>
    fun ⟨N, hN⟩ ↦ eventually_atTop.mpr ⟨N, fun n hn ↦ by simpa [Real.dist_eq] using hN n hn⟩
  filter_upwards [eventually_thick_ncard_pos F hδ.1 hne, hvol_lo, hvol_hi, hpsi_ev, hθ_ev,
    eventually_ge_atTop 1] with n hn_pos hn_lo hn_hi hn_psi hn_θ hn1
  set S : Set (SimpleGraph (Fin n)) := thickMicrocanonicalSet F n T₀ δ
  have hS_ne : S.Nonempty := (Set.ncard_pos S.toFinite).mp (by rwa [← Nat.card_coe_set_eq])
  have hprob := sum_uniformOn_real_singleton hS_ne
  have hmean_diff : |(∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - T₀| ≤ δ := by
    have hrew : (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - T₀ =
        ∑ G : SimpleGraph (Fin n),
          (ProbabilityTheory.uniformOn S).real {G} * (homDensityFin F G - T₀) := by
      rw [integral_fintype Integrable.of_finite]
      simp_rw [smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hprob, one_mul]
    rw [hrew]
    calc _ ≤ ∑ G : SimpleGraph (Fin n),
            |(ProbabilityTheory.uniformOn S).real {G} * (homDensityFin F G - T₀)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ G : SimpleGraph (Fin n), (ProbabilityTheory.uniformOn S).real {G} * δ :=
          Finset.sum_le_sum fun G _ ↦ by
            rw [abs_mul, abs_of_nonneg measureReal_nonneg]
            by_cases hG : G ∈ S
            · exact mul_le_mul_of_nonneg_left
                ((mem_thickMicrocanonicalSet F).mp hG) measureReal_nonneg
            · rw [uniformOn_real_singleton_notMem hG, zero_mul, zero_mul]
      _ = δ := by rw [← Finset.sum_mul, hprob, one_mul]
  have hn2 : ((n : ℝ) ^ 2) ≠ 0 := by positivity
  have hval : (1 / (n : ℝ) ^ 2) *
      (InformationTheory.klDiv (thickMicrocanonicalMeasure F n T₀ δ)
        (canonicalMeasure F n (θ n))).toReal =
      -((1 / (n : ℝ) ^ 2) * Real.log (S.ncard : ℝ)) -
        θ n * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) + freeEnergy F n (θ n) := by
    rw [thickMicrocanonicalMeasure_def, toReal_klDiv_uniformOn_canonical F hS_ne (θ n)]
    field_simp [hn2]; ring
  rw [hval, specificRelativeEntropyVar_eq_add_sInf F hne θ₀]
  have hθ_abs : |θ n| ≤ |θ₀| + 1 := by linarith [hn_θ.1, abs_sub_abs_le_abs_sub (θ n) θ₀]
  have hθ_T0 : |θ n - θ₀| * |T₀| < ε / 8 := by
    have h1 := hn_θ.2; rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg (θ n - θ₀), abs_nonneg T₀]
  have hprod_diff : |θ n * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - θ₀ * T₀| <
      3 * ε / 8 := by
    rw [show θ n * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - θ₀ * T₀ =
        θ n * ((∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - T₀) +
          (θ n - θ₀) * T₀ by ring]
    calc _ ≤ |θ n| * |(∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - T₀| +
            |θ n - θ₀| * |T₀| := by
          simpa [abs_mul] using abs_add_le
            (θ n * ((∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - T₀)) ((θ n - θ₀) * T₀)
      _ ≤ (|θ₀| + 1) * δ + |θ n - θ₀| * |T₀| := by gcongr
      _ < 3 * ε / 8 := by linarith
  have hvol_diff : |((1 / (n : ℝ) ^ 2) * Real.log (S.ncard : ℝ)) -
      (-sInf (graphonEntropy '' constrainedGraphons F T₀))| < ε / 2 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  set Vd := (1 / (n : ℝ) ^ 2) * Real.log (S.ncard : ℝ) -
    (-sInf (graphonEntropy '' constrainedGraphons F T₀))
  set Pd := θ n * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) - θ₀ * T₀
  set Fd := freeEnergy F n (θ n) - limitingFreeEnergy F θ₀
  rw [show -((1 / (n : ℝ) ^ 2) * Real.log (S.ncard : ℝ)) -
      θ n * (∫ G, homDensityFin F G ∂ProbabilityTheory.uniformOn S) + freeEnergy F n (θ n) -
      (limitingFreeEnergy F θ₀ - θ₀ * T₀ + sInf (graphonEntropy '' constrainedGraphons F T₀)) =
      (-Vd - Pd) + Fd by dsimp [Vd, Pd, Fd]; ring]
  have htri1 := abs_add_le (-Vd - Pd) Fd
  have htri2 := abs_sub (-Vd) Pd
  rw [abs_neg] at htri2; linarith

/-- **Lemma 1.4** (`lemma:tuningparameter`): if `T n → T₀`, `θ n → θ₀`, and eventually
`E_can[t(F, G)] = T n`, then `θ₀` maximizes `t ↦ t * T₀ - ψ(t)` over `ℝ`. -/
theorem lemma_tuningparameter {V : Type*} [Fintype V] (F : SimpleGraph V) [DecidableRel F.Adj]
    {T θ : ℕ → ℝ} {T₀ θ₀ : ℝ}
    (hT : Tendsto T atTop (𝓝 T₀)) (hθ : Tendsto θ atTop (𝓝 θ₀))
    (hsoft : ∀ᶠ n in atTop,
      ∫ G : SimpleGraph (Fin n), homDensityFin F G ∂canonicalMeasure F n (θ n) = T n) :
    IsMaxOn (fun t ↦ t * T₀ - limitingFreeEnergy F t) univ θ₀ := fun t _ ↦
  le_of_tendsto_of_tendsto
    ((tendsto_const_nhds.mul hT).sub (tendsto_freeEnergy_of_tendsto F tendsto_const_nhds))
    ((hθ.mul hT).sub (tendsto_freeEnergy_of_tendsto F hθ)) <| by
    filter_upwards [hsoft, eventually_ge_atTop 1] with n hn_soft hn1
    exact (canonical_soft_constraint_iff_isMaxOn F hn1 (T n) (θ n)).mp hn_soft (mem_univ t)

end Papers.arxiv_2107_04351
