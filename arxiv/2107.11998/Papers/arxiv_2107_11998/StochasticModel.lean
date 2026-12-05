module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashok Kumar Pathak, Mohd. Arshad, Qazi J.
   Azhad, Mukti Khetan, Arvind Pandey, "A Novel Bivariate Generalized Weibull Distribution with
   Properties and Applications", arXiv:2107.11998 (v1), https://arxiv.org/abs/2107.11998, DOI:
   https://doi.org/10.1080/01966324.2023.2239963. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.Distributions.GeneralizedSibuya.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2107_11998.Defs

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bivariate Generalized Weibull Distribution: Stochastic Construction and Submodels

Formalizes the Sibuya first-success trial law, random-minimum construction over i.i.d. Weibull
sequences, named BGE/BGR submodels, and $\theta = 1$ independence from Section 2 of Pathak, Arshad,
Azhad, Khetan, and Pandey, *"A Novel Bivariate Generalized Weibull Distribution with Properties and
Applications"* (`arXiv:2107.11998v1`) under standard Lean axioms:

* **Sibuya first-success trial law and probability generating function**:
  product and binomial representations `sibuyaTrialPMF_eq_prod`, `sibuyaTrialPMF_eq_choose`, and
  closed-form PGF `pgf_sibuyaTrial` on $[0, 1]$ via `ProbabilityTheory.genSibuyaPMF` and
  `ProbabilityTheory.genSibuyaMeasure`.
* **Stochastic random-minimum construction**:
  mutually independent i.i.d. Weibull sequences and Sibuya count on
  `MeasureTheory.Measure.infinitePi` (`bgwWeibullLaw`, `bgwTrialMeasure`, `bgwTrialMinX`,
  `bgwTrialMinY`), proving the conditioning/PGF survival chain `bgwTrial_jointSurvival_eq_tsum`,
  `bgwTrial_jointSurvival_eq`, and pushforward law identity `map_bgwTrialMin_eq_bgwMeasure`.
* **Named submodels and independence specialization**:
  bivariate generalized exponential (`bgeCDF`, `bgeMeasure`, `fst_bgeMeasure_eq_ewMeasure`,
  `snd_bgeMeasure_eq_ewMeasure`), bivariate generalized Rayleigh (`bgrCDF`, `bgrMeasure`,
  `fst_bgrMeasure_eq_ewMeasure`, `snd_bgrMeasure_eq_ewMeasure`), product factorization and
  `ProbabilityTheory.IndepFun` at $\theta = 1$, and intended-domain witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_11998

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Sibuya first-success trial law and probability generating function -/

/-- Product representation of the first-success trial mass function for independent Bernoulli
trials with $i$-th success probability $\theta / i$:
$\mathbb{P}(K = k) = \bigl(\prod_{i=1}^{k-1} (1 - \theta / i)\bigr) (\theta / k)$ for $k \ge 1$. -/
theorem sibuyaTrialPMF_eq_prod {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    genSibuyaPMF 1 θ k = (∏ i ∈ Finset.Ico 1 k, (1 - θ / (i : ℝ))) * (θ / (k : ℝ)) := by
  rw [genSibuyaPMF_eq_prod le_rfl hk θ, mul_comm]
  congr 1
  · rw [Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun r _hr ↦ ?_
    push_cast; rfl
  · push_cast; ring

/-- Generalized binomial representation of the first-success trial mass function:
$\mathbb{P}(K = k) = (-1)^{k - 1} \binom{\theta}{k}$ for $k \ge 1$. -/
theorem sibuyaTrialPMF_eq_choose {k : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    genSibuyaPMF 1 θ k = (-1 : ℝ) ^ (k - 1) * Ring.choose θ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  simpa using genSibuyaPMF_one_left_eq_choose θ j

/-- Probability generating function of the Sibuya first-success count $K$ on $[0, 1]$:
$\mathbb{E}[s^K] = 1 - (1 - s)^\theta$ for $0 < \theta \le 1$ and $s \in [0, 1]$. -/
theorem pgf_sibuyaTrial {θ s : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.Probability.pgf id (genSibuyaMeasure 1 θ) s = 1 - (1 - s) ^ θ := by
  have hu : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
  simpa using pow_mul_pgf_id_genSibuyaMeasure (m := 1) le_rfl
    (by simpa using hθ0) (by simpa using hθ1) (u := s) hu

/-! ### 2. Stochastic minimum construction over i.i.d. Weibull sequences and Sibuya count -/

/-- Rate-parameterized univariate Weibull law $\mathrm{W}(a, b)$ with survival $e^{-b x^a}$ on
$[0, \infty)$, defined on canonical `TauCeti.Probability.weibullMeasure`. -/
def bgwWeibullLaw (a b : ℝ) : Measure ℝ :=
  TauCeti.Probability.weibullMeasure a (b ^ (-1 / a))

/-- Definitional expansion of `bgwWeibullLaw`. -/
theorem bgwWeibullLaw_def (a b : ℝ) :
    bgwWeibullLaw a b = TauCeti.Probability.weibullMeasure a (b ^ (-1 / a)) := by rfl

/-- Identification of `bgwWeibullLaw a b` with `ewMeasure a b 1` for $a, b > 0$. -/
theorem bgwWeibullLaw_eq_ewMeasure {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    bgwWeibullLaw a b = ewMeasure a b 1 :=
  (ewMeasure_theta_one_eq_weibullMeasure ha hb).symm

/-- `bgwWeibullLaw a b` is a probability measure for $a, b > 0$. -/
theorem isProbabilityMeasure_bgwWeibullLaw {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (bgwWeibullLaw a b) := by
  rw [bgwWeibullLaw_eq_ewMeasure ha hb]
  exact isProbabilityMeasure_ewMeasure ha hb one_pos

/-- Joint product law on $((ℕ \to ℝ) \times (ℕ \to ℝ) \times ℕ)$ of two independent i.i.d.
Weibull sequences $\{U_i\}$, $\{V_i\}$ and an independent Sibuya count $K$. -/
def bgwTrialMeasure (a b₁ b₂ θ : ℝ) : Measure ((ℕ → ℝ) × (ℕ → ℝ) × ℕ) :=
  (Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₁).prod
    ((Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₂).prod (genSibuyaMeasure 1 θ))

/-- Definitional expansion of `bgwTrialMeasure`. -/
theorem bgwTrialMeasure_def (a b₁ b₂ θ : ℝ) :
    bgwTrialMeasure a b₁ b₂ θ =
      (Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₁).prod
        ((Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₂).prod (genSibuyaMeasure 1 θ)) := by
  rfl

/-- `bgwTrialMeasure` is a probability measure at valid parameters. -/
theorem isProbabilityMeasure_bgwTrialMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    IsProbabilityMeasure (bgwTrialMeasure a b₁ b₂ θ) := by
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₁
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₂
  have := isProbabilityMeasure_genSibuyaMeasure le_rfl hθ0 (by simpa using hθ1)
  rw [bgwTrialMeasure_def]; infer_instance

/-- Random minimum $X = \min(U_1, \dots, U_K)$ on the BGW trial space (defaulting to $0$ on the
null event $K = 0$). -/
def bgwTrialMinX (ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ) : ℝ :=
  if h : 1 ≤ ω.2.2 then (Finset.Icc 1 ω.2.2).inf' (Finset.nonempty_Icc.mpr h) ω.1 else 0

/-- Definitional expansion of `bgwTrialMinX`. -/
theorem bgwTrialMinX_def (ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ) :
    bgwTrialMinX ω =
      if h : 1 ≤ ω.2.2 then (Finset.Icc 1 ω.2.2).inf' (Finset.nonempty_Icc.mpr h) ω.1 else 0 := by
  rfl

/-- Random minimum $Y = \min(V_1, \dots, V_K)$ on the BGW trial space (defaulting to $0$ on the
null event $K = 0$). -/
def bgwTrialMinY (ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ) : ℝ :=
  if h : 1 ≤ ω.2.2 then (Finset.Icc 1 ω.2.2).inf' (Finset.nonempty_Icc.mpr h) ω.2.1 else 0

/-- Definitional expansion of `bgwTrialMinY`. -/
theorem bgwTrialMinY_def (ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ) :
    bgwTrialMinY ω =
      if h : 1 ≤ ω.2.2 then
        (Finset.Icc 1 ω.2.2).inf' (Finset.nonempty_Icc.mpr h) ω.2.1
      else 0 := by
  rfl

private lemma measurable_finset_inf'_eval {s : Finset ℕ} (hs : s.Nonempty) :
    Measurable (fun u : ℕ → ℝ ↦ s.inf' hs u) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simpa using measurable_pi_apply i
  | cons i t hni ht ih =>
    have hfun : (fun u : ℕ → ℝ ↦ (Finset.cons i t hni).inf' (Finset.cons_nonempty hni) u) =
        fun u ↦ min (u i) (t.inf' ht u) := by ext u; exact Finset.inf'_cons ht u
    rw [hfun]; exact (measurable_pi_apply i).min ih

/-- Measurability of `bgwTrialMinX`. -/
@[fun_prop]
theorem measurable_bgwTrialMinX : Measurable bgwTrialMinX := by
  let g : ℕ → (ℕ → ℝ) → ℝ := fun k u ↦
    if h : 1 ≤ k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0
  have hg : ∀ k, Measurable (g k) := fun k ↦ by
    by_cases h : 1 ≤ k
    · simpa [g, h] using measurable_finset_inf'_eval (Finset.nonempty_Icc.mpr h)
    · simp [g, h]
  intro s hs
  have hpre : bgwTrialMinX ⁻¹' s =
      ⋃ k : ℕ, (Prod.fst ⁻¹' (g k ⁻¹' s)) ∩
        ((fun ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ ↦ ω.2.2) ⁻¹' {k}) := by
    ext ⟨u, v, k⟩; simp [bgwTrialMinX_def, g]
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦
    (measurable_fst (hg k hs)).inter
      ((measurable_snd.comp measurable_snd) (measurableSet_singleton k))

/-- Measurability of `bgwTrialMinY`. -/
@[fun_prop]
theorem measurable_bgwTrialMinY : Measurable bgwTrialMinY := by
  have heq : bgwTrialMinY = fun ω : (ℕ → ℝ) × (ℕ → ℝ) × ℕ ↦
      bgwTrialMinX (ω.2.1, ω.1, ω.2.2) := by
    ext ω; rw [bgwTrialMinY_def, bgwTrialMinX_def]
  rw [heq]
  exact measurable_bgwTrialMinX.comp
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- Conditioning decomposition of the joint survival of $(X, Y) = (\min_{i \le K} U_i,
\min_{i \le K} V_i)$ under `bgwTrialMeasure`:
$\mathbb{P}(X > x, Y > y) = \sum_{k=0}^\infty (\mathbb{P}(U_1 > x)\,\mathbb{P}(V_1 > y))^{k+1}
\mathbb{P}(K = k + 1)$. -/
theorem bgwTrial_jointSurvival_eq_tsum {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    (bgwTrialMeasure a b₁ b₂ θ).real {ω | x < bgwTrialMinX ω ∧ y < bgwTrialMinY ω} =
      ∑' k : ℕ,
        ((bgwWeibullLaw a b₁).real (Set.Ioi x) *
          (bgwWeibullLaw a b₂).real (Set.Ioi y)) ^ (k + 1) *
          genSibuyaPMF 1 θ (k + 1) := by
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₁
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₂
  have := isProbabilityMeasure_genSibuyaMeasure le_rfl hθ0 (by simpa using hθ1)
  have := isProbabilityMeasure_bgwTrialMeasure ha hb₁ hb₂ hθ0 hθ1
  let E : Set ((ℕ → ℝ) × (ℕ → ℝ) × ℕ) := {ω | x < bgwTrialMinX ω ∧ y < bgwTrialMinY ω}
  have hE : MeasurableSet E :=
    (measurableSet_Ioi.preimage measurable_bgwTrialMinX).inter
      (measurableSet_Ioi.preimage measurable_bgwTrialMinY)
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₁
  let P₂ := Measure.infinitePi fun _ : ℕ ↦ bgwWeibullLaw a b₂
  let PK := genSibuyaMeasure 1 θ
  have hprod : bgwTrialMeasure a b₁ b₂ θ E =
      ∫⁻ k : ℕ, P₁ {u | x < if h : 1 ≤ k then
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0} *
        P₂ {v | y < if h : 1 ≤ k then
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v else 0} ∂PK := by
    rw [show bgwTrialMeasure a b₁ b₂ θ = P₁.prod (P₂.prod PK) from bgwTrialMeasure_def a b₁ b₂ θ,
      Measure.prod_apply hE]
    have hinner : ∀ u : ℕ → ℝ, (P₂.prod PK) (Prod.mk u ⁻¹' E) =
        ∫⁻ k : ℕ, (if x < (if h : 1 ≤ k then
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0) then
          P₂ {v | y < if h : 1 ≤ k then
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v else 0} else 0) ∂PK := by
      intro u
      rw [Measure.prod_apply_symm (hE.preimage measurable_prodMk_left)]
      refine lintegral_congr fun k ↦ ?_
      by_cases hxk : x < (if h : 1 ≤ k then
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hxk h]
        congr 1; ext v; simp [E, bgwTrialMinX_def, bgwTrialMinY_def, hxk]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxk]
        have hempty : (fun v ↦ (v, k)) ⁻¹' (Prod.mk u ⁻¹' E) = ∅ := by
          ext v; simp [E, bgwTrialMinX_def, hxk]
        rw [hempty, measure_empty]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap]
    · refine lintegral_congr fun k ↦ ?_
      have hmeas_uk : MeasurableSet {u : ℕ → ℝ | x < if h : 1 ≤ k then
          (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0} := by
        by_cases hk : 1 ≤ k
        · simp only [hk, ↓reduceDIte]
          exact measurableSet_Ioi.preimage
            (measurable_finset_inf'_eval (Finset.nonempty_Icc.mpr hk))
        · simp [hk]
      have hind : (fun u : ℕ → ℝ ↦ if x < (if h : 1 ≤ k then
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0) then
          P₂ {v | y < if h : 1 ≤ k then
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v else 0} else 0) =
          Set.indicator {u | x < if h : 1 ≤ k then
            (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0}
            (fun _ ↦ P₂ {v | y < if h : 1 ≤ k then
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v else 0}) := by ext u; rfl
      rw [hind, lintegral_indicator hmeas_uk, setLIntegral_const, mul_comm]
    · refine Measurable.aemeasurable fun s hs ↦ ?_
      have hdecomp : (Function.uncurry fun (u : ℕ → ℝ) (k : ℕ) ↦
          if x < (if h : 1 ≤ k then
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0) then
            P₂ {v | y < if h : 1 ≤ k then
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v else 0} else 0) ⁻¹' s =
          ⋃ k : ℕ, ({u : ℕ → ℝ | (if x < (if h : 1 ≤ k then
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) u else 0) then
            P₂ {v | y < if h : 1 ≤ k then
              (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr h) v
            else 0} else 0) ∈ s} ×ˢ {k}) := by
        ext ⟨u, k⟩; simp
      rw [hdecomp]
      refine MeasurableSet.iUnion fun k ↦ MeasurableSet.prod ?_ (measurableSet_singleton k)
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceDIte]
        exact Measurable.ite
          (measurableSet_Ioi.preimage (measurable_finset_inf'_eval (Finset.nonempty_Icc.mpr hk)))
          measurable_const measurable_const hs
      · simp only [hk, ↓reduceDIte]; exact measurable_const hs
  have hPK_sum : bgwTrialMeasure a b₁ b₂ θ E =
      ∑' k : ℕ, (bgwWeibullLaw a b₁ (Set.Ioi x) * bgwWeibullLaw a b₂ (Set.Ioi y)) ^ (k + 1) *
        ENNReal.ofReal (genSibuyaPMF 1 θ (k + 1)) := by
    rw [hprod, show PK = genSibuyaMeasure 1 θ from rfl, genSibuyaMeasure_def,
      discreteRenewalMeasure_def, lintegral_sum_measure]
    simp_rw [lintegral_smul_measure, lintegral_dirac]
    rw [tsum_eq_zero_add' CompleteLattice.summable, genSibuyaPMF_zero, ENNReal.ofReal_zero,
      zero_smul, zero_add]
    refine tsum_congr fun k ↦ ?_
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    simp only [hk1, ↓reduceDIte, smul_eq_mul]
    have hpi₁ : P₁ {u | x < (Finset.Icc 1 (k + 1)).inf' (Finset.nonempty_Icc.mpr hk1) u} =
        (bgwWeibullLaw a b₁ (Set.Ioi x)) ^ (k + 1) := by
      have hset : {u : ℕ → ℝ | x < (Finset.Icc 1 (k + 1)).inf' (Finset.nonempty_Icc.mpr hk1) u} =
          Set.pi (Finset.Icc 1 (k + 1)) (fun _ ↦ Set.Ioi x) := by ext u; simp [Finset.lt_inf'_iff]
      dsimp only [P₁]
      rw [hset, Measure.infinitePi_pi (fun _ : ℕ ↦ bgwWeibullLaw a b₁)
        (fun _ _ ↦ measurableSet_Ioi), Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    have hpi₂ : P₂ {v | y < (Finset.Icc 1 (k + 1)).inf' (Finset.nonempty_Icc.mpr hk1) v} =
        (bgwWeibullLaw a b₂ (Set.Ioi y)) ^ (k + 1) := by
      have hset : {v : ℕ → ℝ | y < (Finset.Icc 1 (k + 1)).inf' (Finset.nonempty_Icc.mpr hk1) v} =
          Set.pi (Finset.Icc 1 (k + 1)) (fun _ ↦ Set.Ioi y) := by ext v; simp [Finset.lt_inf'_iff]
      dsimp only [P₂]
      rw [hset, Measure.infinitePi_pi (fun _ : ℕ ↦ bgwWeibullLaw a b₂)
        (fun _ _ ↦ measurableSet_Ioi), Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
    rw [hpi₁, hpi₂, mul_pow, mul_comm (ENNReal.ofReal _)]
  have hconv : ∀ k : ℕ,
      (bgwWeibullLaw a b₁ (Set.Ioi x) * bgwWeibullLaw a b₂ (Set.Ioi y)) ^ (k + 1) *
        ENNReal.ofReal (genSibuyaPMF 1 θ (k + 1)) =
      ENNReal.ofReal
        (((bgwWeibullLaw a b₁).real (Set.Ioi x) *
          (bgwWeibullLaw a b₂).real (Set.Ioi y)) ^ (k + 1) *
          genSibuyaPMF 1 θ (k + 1)) := fun k ↦ by
    rw [ENNReal.ofReal_mul (pow_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) _),
      ENNReal.ofReal_pow (mul_nonneg measureReal_nonneg measureReal_nonneg),
      ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal]
  simp_rw [hconv] at hPK_sum
  have hs_le : |(bgwWeibullLaw a b₁).real (Set.Ioi x) *
      (bgwWeibullLaw a b₂).real (Set.Ioi y)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg)]
    exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one
  have hsumm : Summable (fun k : ℕ ↦
      ((bgwWeibullLaw a b₁).real (Set.Ioi x) * (bgwWeibullLaw a b₂).real (Set.Ioi y)) ^ (k + 1) *
        genSibuyaPMF 1 θ (k + 1)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_genSibuyaPMF_mul_pow le_rfl hθ0 (by simpa using hθ1) hs_le)).congr
      fun _ ↦ mul_comm _ _
  rw [measureReal_def, hPK_sum, ← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (pow_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) _)
      (genSibuyaPMF_nonneg le_rfl hθ0.le (by simpa using hθ1) (k + 1))) hsumm,
    ENNReal.toReal_ofReal (tsum_nonneg fun k ↦
      mul_nonneg (pow_nonneg (mul_nonneg measureReal_nonneg measureReal_nonneg) _)
        (genSibuyaPMF_nonneg le_rfl hθ0.le (by simpa using hθ1) (k + 1)))]

/-- Joint survival of the stochastic minimum construction $(X, Y)$ equals `bgwSurvival` across
all $(x, y) \in \mathbb{R}^2$. -/
theorem bgwTrial_jointSurvival_eq {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    (bgwTrialMeasure a b₁ b₂ θ).real {ω | x < bgwTrialMinX ω ∧ y < bgwTrialMinY ω} =
      bgwSurvival a b₁ b₂ θ x y := by
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₁
  have := isProbabilityMeasure_bgwWeibullLaw ha hb₂
  have := isProbabilityMeasure_ewMeasure ha hb₁ one_pos
  have := isProbabilityMeasure_ewMeasure ha hb₂ one_pos
  rw [bgwTrial_jointSurvival_eq_tsum ha hb₁ hb₂ hθ0 hθ1 x y]
  set s : ℝ := (bgwWeibullLaw a b₁).real (Set.Ioi x) * (bgwWeibullLaw a b₂).real (Set.Ioi y)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg measureReal_nonneg measureReal_nonneg,
      (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans measureReal_le_one⟩
  have hs_abs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs_mem.1], hs_mem.2⟩
  have htsum : (∑' k : ℕ, s ^ (k + 1) * genSibuyaPMF 1 θ (k + 1)) =
      TauCeti.Probability.pgf id (genSibuyaMeasure 1 θ) s := by
    rw [pgf_id_genSibuyaMeasure_eq le_rfl hθ0 (by simpa using hθ1) hs_abs,
      (summable_genSibuyaPMF_mul_pow le_rfl hθ0 (by simpa using hθ1) hs_abs).tsum_eq_zero_add,
      genSibuyaPMF_zero, zero_mul, zero_add]
    exact tsum_congr fun k ↦ mul_comm _ _
  rw [htsum, pgf_sibuyaTrial hθ0 hθ1 hs_mem]
  have hw₁ : (bgwWeibullLaw a b₁).real (Set.Ioi x) = ewSurvival a b₁ 1 x := by
    rw [bgwWeibullLaw_eq_ewMeasure ha hb₁, Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← survivalFun_def, survivalFun_ewMeasure_eq ha hb₁ one_pos x]
  have hw₂ : (bgwWeibullLaw a b₂).real (Set.Ioi y) = ewSurvival a b₂ 1 y := by
    rw [bgwWeibullLaw_eq_ewMeasure ha hb₂, Measure.measureReal_Ioi_eq_one_sub_cdf,
      ← survivalFun_def, survivalFun_ewMeasure_eq ha hb₂ one_pos y]
  rw [show s = ewSurvival a b₁ 1 x * ewSurvival a b₂ 1 y by rw [← hw₁, ← hw₂]]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [ewSurvival_of_nonneg hx, ewSurvival_of_nonneg hy, bgwSurvival_of_nonneg hx hy,
        Real.rpow_one, Real.rpow_one, sub_sub_cancel, sub_sub_cancel, ← Real.exp_add, bgwZ_apply]
      ring_nf
    · rw [ewSurvival_of_nonneg hx, ewSurvival_of_neg (not_le.mp hy),
        bgwSurvival_of_neg_right (not_le.mp hy), ewSurvival_of_nonneg hx,
        Real.rpow_one, sub_sub_cancel, mul_one]
  · by_cases hy : 0 ≤ y
    · rw [ewSurvival_of_neg (not_le.mp hx), ewSurvival_of_nonneg hy,
        bgwSurvival_of_neg_left (not_le.mp hx), ewSurvival_of_nonneg hy,
        Real.rpow_one, sub_sub_cancel, one_mul]
    · rw [ewSurvival_of_neg (not_le.mp hx), ewSurvival_of_neg (not_le.mp hy),
        bgwSurvival_of_neg_neg (not_le.mp hx) (not_le.mp hy), mul_one, sub_self,
        Real.zero_rpow hθ0.ne', sub_zero]

private lemma cdf_fst_of_jointSurvival_eq {μ₁ μ₂ : Measure (ℝ × ℝ)}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hS : ∀ x y, jointSurvival μ₁ x y = jointSurvival μ₂ x y) (x : ℝ) :
    cdf μ₁.fst x = cdf μ₂.fst x := by
  have hlim : ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
      Tendsto (fun n : ℕ ↦ jointSurvival μ x (-(n : ℝ))) atTop (𝓝 (1 - cdf μ.fst x)) := by
    intro μ _
    have hmono : Monotone (fun n : ℕ ↦ Set.Ioi x ×ˢ Set.Ioi (-(n : ℝ))) := fun m n hmn ↦
      Set.prod_mono Subset.rfl (Set.Ioi_subset_Ioi (neg_le_neg (Nat.cast_le.mpr hmn)))
    have hunion : (⋃ n : ℕ, Set.Ioi x ×ˢ Set.Ioi (-(n : ℝ))) = Set.Ioi x ×ˢ Set.univ := by
      ext ⟨u, v⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
      exact ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦
        let ⟨n, hn⟩ := exists_nat_gt (-v); ⟨n, hu, neg_lt.mp hn⟩⟩
    have hm := tendsto_measure_iUnion_atTop (μ := μ) hmono
    rw [hunion] at hm
    have hfst : μ.real (Set.Ioi x ×ˢ Set.univ) = 1 - cdf μ.fst x := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.fst,
        map_measureReal_apply measurable_fst measurableSet_Ioi]; simp [Set.prod_univ]
    rw [← hfst, measureReal_def]
    simp_rw [jointSurvival_def, measureReal_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hm
  linarith [tendsto_nhds_unique (hlim μ₁) ((hlim μ₂).congr fun n : ℕ ↦ (hS x (-(n : ℝ))).symm)]

/-- The pushforward law of $(X, Y) = (\min_{i \le K} U_i, \min_{i \le K} V_i)$ under
`bgwTrialMeasure` equals `bgwMeasure a b₁ b₂ θ`. -/
theorem map_bgwTrialMin_eq_bgwMeasure {a b₁ b₂ θ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgwTrialMeasure a b₁ b₂ θ).map (fun ω ↦ (bgwTrialMinX ω, bgwTrialMinY ω)) =
      bgwMeasure a b₁ b₂ θ := by
  have hpT := isProbabilityMeasure_bgwTrialMeasure ha hb₁ hb₂ hθ0 hθ1
  have hpB := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ hθ0 hθ1
  have hmeas : Measurable (fun ω ↦ (bgwTrialMinX ω, bgwTrialMinY ω)) :=
    measurable_bgwTrialMinX.prodMk measurable_bgwTrialMinY
  let μT := (bgwTrialMeasure a b₁ b₂ θ).map (fun ω ↦ (bgwTrialMinX ω, bgwTrialMinY ω))
  have hpμT : IsProbabilityMeasure μT :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr hpT
  have hS : ∀ x y, jointSurvival μT x y = jointSurvival (bgwMeasure a b₁ b₂ θ) x y := fun x y ↦ by
    rw [jointSurvival_def, map_measureReal_apply hmeas (measurableSet_Ioi.prod measurableSet_Ioi)]
    change (bgwTrialMeasure a b₁ b₂ θ).real {ω | x < bgwTrialMinX ω ∧ y < bgwTrialMinY ω} = _
    rw [bgwTrial_jointSurvival_eq ha hb₁ hb₂ hθ0 hθ1 x y,
      jointSurvival_bgwMeasure_eq ha hb₁ hb₂ hθ0 hθ1 x y]
  have hfst : ∀ x, cdf μT.fst x = cdf (bgwMeasure a b₁ b₂ θ).fst x :=
    cdf_fst_of_jointSurvival_eq hS
  have hsnd : ∀ y, cdf μT.snd y = cdf (bgwMeasure a b₁ b₂ θ).snd y := by
    have : IsProbabilityMeasure (μT.map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hpμT
    have : IsProbabilityMeasure ((bgwMeasure a b₁ b₂ θ).map Prod.swap) :=
      (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr hpB
    have hS_swap : ∀ y x, jointSurvival (μT.map Prod.swap) y x =
        jointSurvival ((bgwMeasure a b₁ b₂ θ).map Prod.swap) y x := fun y x ↦ by
      rw [jointSurvival_def, jointSurvival_def,
        map_measureReal_apply measurable_swap (measurableSet_Ioi.prod measurableSet_Ioi),
        map_measureReal_apply measurable_swap (measurableSet_Ioi.prod measurableSet_Ioi)]
      have hpre : Prod.swap ⁻¹' (Set.Ioi y ×ˢ Set.Ioi x) = Set.Ioi x ×ˢ Set.Ioi y := by
        ext ⟨u, v⟩; simp [and_comm]
      rw [hpre]; simpa [jointSurvival_def] using hS x y
    intro y
    have h := cdf_fst_of_jointSurvival_eq hS_swap y
    have h1 : (μT.map Prod.swap).fst = μT.snd := by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
    have h2 : ((bgwMeasure a b₁ b₂ θ).map Prod.swap).fst = (bgwMeasure a b₁ b₂ θ).snd := by
      rw [Measure.fst, Measure.map_map measurable_fst measurable_swap]; rfl
    rwa [h1, h2] at h
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  linarith [jointSurvival_eq μT x y, jointSurvival_eq (bgwMeasure a b₁ b₂ θ) x y,
    hS x y, hfst x, hsnd y]

/-! ### 3. Named submodels, independence at $\theta = 1$, and intended-domain witnesses -/

/-- Bivariate generalized exponential (BGE) cumulative distribution function ($a = 1$). -/
def bgeCDF (b₁ b₂ θ x y : ℝ) : ℝ := bgwCDF 1 b₁ b₂ θ x y

/-- Definitional expansion of `bgeCDF`. -/
theorem bgeCDF_def (b₁ b₂ θ x y : ℝ) : bgeCDF b₁ b₂ θ x y = bgwCDF 1 b₁ b₂ θ x y := by rfl

/-- Closed-form BGE distribution function on $[0, \infty)^2$:
$(1 - e^{-b_1 x})^\theta + (1 - e^{-b_2 y})^\theta - (1 - e^{-(b_1 x + b_2 y)})^\theta$. -/
@[simp, grind =]
theorem bgeCDF_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b₁ b₂ θ : ℝ) :
    bgeCDF b₁ b₂ θ x y =
      (1 - Real.exp (-b₁ * x)) ^ θ + (1 - Real.exp (-b₂ * y)) ^ θ -
        (1 - Real.exp (-(b₁ * x + b₂ * y))) ^ θ := by
  rw [bgeCDF_def, bgwCDF_of_nonneg hx hy, bgwZ_apply, Real.rpow_one, Real.rpow_one]

/-- `bgeCDF` vanishes when $x < 0$. -/
@[simp, grind =]
theorem bgeCDF_of_neg_left {x : ℝ} (hx : x < 0) (b₁ b₂ θ y : ℝ) :
    bgeCDF b₁ b₂ θ x y = 0 := by rw [bgeCDF_def]; exact bgwCDF_of_neg_left hx 1 b₁ b₂ θ y

/-- `bgeCDF` vanishes when $y < 0$. -/
@[simp, grind =]
theorem bgeCDF_of_neg_right {y : ℝ} (hy : y < 0) (b₁ b₂ θ x : ℝ) :
    bgeCDF b₁ b₂ θ x y = 0 := by rw [bgeCDF_def]; exact bgwCDF_of_neg_right hy 1 b₁ b₂ θ x

/-- Bivariate generalized exponential (BGE) probability measure ($a = 1$). -/
def bgeMeasure (b₁ b₂ θ : ℝ) : Measure (ℝ × ℝ) := bgwMeasure 1 b₁ b₂ θ

/-- Definitional expansion of `bgeMeasure`. -/
theorem bgeMeasure_def (b₁ b₂ θ : ℝ) : bgeMeasure b₁ b₂ θ = bgwMeasure 1 b₁ b₂ θ := by rfl

/-- `bgeMeasure` is a probability measure for $b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isProbabilityMeasure_bgeMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : IsProbabilityMeasure (bgeMeasure b₁ b₂ θ) := by
  rw [bgeMeasure_def]; exact isProbabilityMeasure_bgwMeasure one_pos hb₁ hb₂ hθ0 hθ1

/-- Joint CDF of `bgeMeasure` equals `bgeCDF`. -/
theorem jointCdf_bgeMeasure_eq {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    jointCdf (bgeMeasure b₁ b₂ θ) x y = bgeCDF b₁ b₂ θ x y := by
  rw [bgeMeasure_def, bgeCDF_def]; exact jointCdf_bgwMeasure_eq one_pos hb₁ hb₂ hθ0 hθ1 x y

/-- First marginal measure of `bgeMeasure` at valid parameters is `ewMeasure 1 b₁ θ`. -/
theorem fst_bgeMeasure_eq_ewMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgeMeasure b₁ b₂ θ).fst = ewMeasure 1 b₁ θ := by
  rw [bgeMeasure_def]; exact fst_bgwMeasure_eq_ewMeasure one_pos hb₁ hb₂ hθ0 hθ1

/-- Second marginal measure of `bgeMeasure` at valid parameters is `ewMeasure 1 b₂ θ`. -/
theorem snd_bgeMeasure_eq_ewMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgeMeasure b₁ b₂ θ).snd = ewMeasure 1 b₂ θ := by
  rw [bgeMeasure_def]; exact snd_bgwMeasure_eq_ewMeasure one_pos hb₁ hb₂ hθ0 hθ1

/-- Bivariate generalized Rayleigh (BGR) cumulative distribution function ($a = 2$). -/
def bgrCDF (b₁ b₂ θ x y : ℝ) : ℝ := bgwCDF 2 b₁ b₂ θ x y

/-- Definitional expansion of `bgrCDF`. -/
theorem bgrCDF_def (b₁ b₂ θ x y : ℝ) : bgrCDF b₁ b₂ θ x y = bgwCDF 2 b₁ b₂ θ x y := by rfl

/-- Closed-form BGR distribution function on $[0, \infty)^2$:
$(1 - e^{-b_1 x^2})^\theta + (1 - e^{-b_2 y^2})^\theta - (1 - e^{-(b_1 x^2 + b_2 y^2)})^\theta$. -/
@[simp, grind =]
theorem bgrCDF_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (b₁ b₂ θ : ℝ) :
    bgrCDF b₁ b₂ θ x y =
      (1 - Real.exp (-b₁ * x ^ 2)) ^ θ + (1 - Real.exp (-b₂ * y ^ 2)) ^ θ -
        (1 - Real.exp (-(b₁ * x ^ 2 + b₂ * y ^ 2))) ^ θ := by
  rw [bgrCDF_def, bgwCDF_of_nonneg hx hy, bgwZ_apply]; norm_cast

/-- `bgrCDF` vanishes when $x < 0$. -/
@[simp, grind =]
theorem bgrCDF_of_neg_left {x : ℝ} (hx : x < 0) (b₁ b₂ θ y : ℝ) :
    bgrCDF b₁ b₂ θ x y = 0 := by rw [bgrCDF_def]; exact bgwCDF_of_neg_left hx 2 b₁ b₂ θ y

/-- `bgrCDF` vanishes when $y < 0$. -/
@[simp, grind =]
theorem bgrCDF_of_neg_right {y : ℝ} (hy : y < 0) (b₁ b₂ θ x : ℝ) :
    bgrCDF b₁ b₂ θ x y = 0 := by rw [bgrCDF_def]; exact bgwCDF_of_neg_right hy 2 b₁ b₂ θ x

/-- Bivariate generalized Rayleigh (BGR) probability measure ($a = 2$). -/
def bgrMeasure (b₁ b₂ θ : ℝ) : Measure (ℝ × ℝ) := bgwMeasure 2 b₁ b₂ θ

/-- Definitional expansion of `bgrMeasure`. -/
theorem bgrMeasure_def (b₁ b₂ θ : ℝ) : bgrMeasure b₁ b₂ θ = bgwMeasure 2 b₁ b₂ θ := by rfl

/-- `bgrMeasure` is a probability measure for $b_1, b_2 > 0$ and $0 < \theta \le 1$. -/
theorem isProbabilityMeasure_bgrMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : IsProbabilityMeasure (bgrMeasure b₁ b₂ θ) := by
  rw [bgrMeasure_def]; exact isProbabilityMeasure_bgwMeasure two_pos hb₁ hb₂ hθ0 hθ1

/-- Joint CDF of `bgrMeasure` equals `bgrCDF`. -/
theorem jointCdf_bgrMeasure_eq {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (x y : ℝ) :
    jointCdf (bgrMeasure b₁ b₂ θ) x y = bgrCDF b₁ b₂ θ x y := by
  rw [bgrMeasure_def, bgrCDF_def]; exact jointCdf_bgwMeasure_eq two_pos hb₁ hb₂ hθ0 hθ1 x y

/-- First marginal measure of `bgrMeasure` at valid parameters is `ewMeasure 2 b₁ θ`. -/
theorem fst_bgrMeasure_eq_ewMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgrMeasure b₁ b₂ θ).fst = ewMeasure 2 b₁ θ := by
  rw [bgrMeasure_def]; exact fst_bgwMeasure_eq_ewMeasure two_pos hb₁ hb₂ hθ0 hθ1

/-- Second marginal measure of `bgrMeasure` at valid parameters is `ewMeasure 2 b₂ θ`. -/
theorem snd_bgrMeasure_eq_ewMeasure {b₁ b₂ θ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (bgrMeasure b₁ b₂ θ).snd = ewMeasure 2 b₂ θ := by
  rw [bgrMeasure_def]; exact snd_bgwMeasure_eq_ewMeasure two_pos hb₁ hb₂ hθ0 hθ1

/-- At $\theta = 1$, `bgwCDF` factors on $[0, \infty)^2$ into the product of univariate Weibull
distribution functions. -/
theorem bgwCDF_theta_one {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (a b₁ b₂ : ℝ) :
    bgwCDF a b₁ b₂ 1 x y = (1 - Real.exp (-b₁ * x ^ a)) * (1 - Real.exp (-b₂ * y ^ a)) := by
  rw [bgwCDF_of_nonneg hx hy, bgwZ_apply, neg_add, ← neg_mul, ← neg_mul, Real.exp_add,
    Real.rpow_one, Real.rpow_one, Real.rpow_one]; ring

/-- At $\theta = 1$, `bgwPDFReal` factors pointwise as
`ewPDFReal a b₁ 1 x * ewPDFReal a b₂ 1 y`. -/
theorem bgwPDFReal_theta_one (a b₁ b₂ x y : ℝ) :
    bgwPDFReal a b₁ b₂ 1 x y = ewPDFReal a b₁ 1 x * ewPDFReal a b₂ 1 y := by
  by_cases hv : 0 < a ∧ 0 < b₁ ∧ 0 < b₂ ∧ 0 < x ∧ 0 < y
  · rcases hv with ⟨ha, hb₁, hb₂, hx, hy⟩
    rw [bgwPDFReal_of_pos ha hb₁ hb₂ one_pos le_rfl hx hy,
      ewPDFReal_of_pos ha hb₁ one_pos hx, ewPDFReal_of_pos ha hb₂ one_pos hy]
    have hz : 0 < bgwZ a b₁ b₂ x y := bgwZ_pos hb₁ hb₂ hx.le hy.le (Or.inl hx)
    have h1e_ne : 1 - Real.exp (-bgwZ a b₁ b₂ x y) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz))).ne'
    have hcanc : (1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ ((1 : ℝ) - 2) *
        (1 - 1 * Real.exp (-bgwZ a b₁ b₂ x y)) = 1 := by
      rw [show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one, one_mul, inv_mul_cancel₀ h1e_ne]
    rw [mul_assoc _ ((1 - Real.exp (-bgwZ a b₁ b₂ x y)) ^ ((1 : ℝ) - 2)), hcanc, mul_one]
    simp only [sub_self, Real.rpow_zero, mul_one, bgwZ_apply]
    rw [neg_add, ← neg_mul, ← neg_mul, Real.exp_add]
    ring
  · have hlhs : bgwPDFReal a b₁ b₂ 1 x y = 0 := by
      rw [bgwPDFReal_def, ite_eq_right_iff.mpr]
      exact fun h ↦ False.elim (hv ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩)
    rw [hlhs]; symm
    by_cases ha : 0 < a
    · by_cases hb₁ : 0 < b₁
      · by_cases hb₂ : 0 < b₂
        · by_cases hx : 0 < x
          · rw [ewPDFReal_of_nonpos (not_lt.mp fun hy ↦ hv ⟨ha, hb₁, hb₂, hx, hy⟩), mul_zero]
          · rw [ewPDFReal_of_nonpos (not_lt.mp hx), zero_mul]
        · rw [ewPDFReal_of_rate_nonpos (not_lt.mp hb₂), mul_zero]
      · rw [ewPDFReal_of_rate_nonpos (not_lt.mp hb₁), zero_mul]
    · rw [ewPDFReal_of_shape_nonpos (not_lt.mp ha), zero_mul]

/-- At $\theta = 1$ with $a, b_1, b_2 > 0$, `bgwMeasure a b₁ b₂ 1` is the product measure of its
Weibull marginals `ewMeasure a b₁ 1` and `ewMeasure a b₂ 1`. -/
theorem bgwMeasure_theta_one_eq_prod {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    bgwMeasure a b₁ b₂ 1 = (ewMeasure a b₁ 1).prod (ewMeasure a b₂ 1) := by
  have := isProbabilityMeasure_bgwMeasure ha hb₁ hb₂ one_pos le_rfl
  have := isProbabilityMeasure_ewMeasure ha hb₁ one_pos
  have := isProbabilityMeasure_ewMeasure ha hb₂ one_pos
  refine eq_of_jointCdf_eq fun x y ↦ ?_
  rw [jointCdf_bgwMeasure_eq ha hb₁ hb₂ one_pos le_rfl x y, jointCdf_prod,
    cdf_ewMeasure_eq ha hb₁ one_pos x, cdf_ewMeasure_eq ha hb₂ one_pos y]
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · rw [bgwCDF_theta_one hx hy, ewCDF_of_nonneg hx, ewCDF_of_nonneg hy,
        Real.rpow_one, Real.rpow_one]
    · rw [bgwCDF_of_neg_right (not_le.mp hy), ewCDF_of_neg (not_le.mp hy), mul_zero]
  · rw [bgwCDF_of_neg_left (not_le.mp hx), ewCDF_of_neg (not_le.mp hx), zero_mul]

/-- At $\theta = 1$ with $a, b_1, b_2 > 0$, the coordinate projections `Prod.fst` and `Prod.snd`
are independent under `bgwMeasure a b₁ b₂ 1`. -/
theorem indepFun_fst_snd_bgwMeasure_theta_one {a b₁ b₂ : ℝ} (ha : 0 < a) (hb₁ : 0 < b₁)
    (hb₂ : 0 < b₂) :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (bgwMeasure a b₁ b₂ 1) := by
  have := isProbabilityMeasure_ewMeasure ha hb₁ one_pos
  have := isProbabilityMeasure_ewMeasure ha hb₂ one_pos
  rw [bgwMeasure_theta_one_eq_prod ha hb₁ hb₂]
  exact indepFun_prod measurable_id measurable_id

/-- Concrete intended-domain witness confirming `bgwMeasure 2 1 (3 / 2) (1 / 2)` is a probability
measure with strictly positive interior density. -/
theorem isProbabilityMeasure_bgwMeasure_witness :
    IsProbabilityMeasure (bgwMeasure 2 1 (3 / 2) (1 / 2)) ∧
      0 < bgwPDFReal 2 1 (3 / 2) (1 / 2) 1 1 := by
  refine ⟨isProbabilityMeasure_bgwMeasure (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), ?_⟩
  exact (bgwPDFReal_pos_iff (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).mpr ⟨zero_lt_one, zero_lt_one⟩

end Papers.arxiv_2107_11998

end
