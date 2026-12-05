module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianqian Zhang, Aidin Ferdowsi, Walid Saad,
   "Distributed Generative Adversarial Networks for mmWaveChannel Modeling in Wireless UAV
   Networks", arXiv:2102.10836 (v1), https://arxiv.org/abs/2102.10836. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Distributed GAN Framework, Eq. (4) Pushforward, JSD Bridge, and Nash Equilibria

Formalizes Section III-A (``, ``, ``,
``) and the game-theoretic equilibrium foundations of Section IV-B of
`arXiv:2102.10836v1` under standard Lean axioms on a directed UAV network `G : Digraph ι`:

1. In-neighbor mixture weights (`inNeighbors`, `totalSampleWeight`, `localWeight`, `neighborWeight`)
   and mixture distributions (`mixtureDist`, `integrable_mixtureDist`,
   `integral_mixtureDist_eq_one`, single-predecessor ring specializations).
2. Expectation-form local value `localValueExpectation` and Eq. (4) pushforward identity
   `localValueExpectation_eq_localValue`.
3. Optimal discriminator `optimalDiscriminator`, pointwise/integral maximality, density bridge
   `toReal_jensenShannonDiv_withDensity` to canonical `InformationTheory.jensenShannonDiv`, and
   exact minimum characterizations for `localValue` and `totalUtility`.
4. Function-space zero-sum Nash equilibria (`isNashEquilibriumOn_localGANGame`,
   `isNashEquilibriumOn_distributedGANGame`) and the concrete two-UAV witness
   `exists_distributedGAN_witness`.
-/

public section

namespace Papers.arxiv_2102_10836

open Finset MeasureTheory
open scoped NNReal ENNReal

/-! ### Section III-A: In-Neighbor Mixture Weights and Mixture Distributions -/

section MixtureWeights

variable {ι : Type*} [Fintype ι]

/-- In-neighbors $\mathcal{N}_i = \{j \in \mathcal{I} \mid e_{ji} \in \mathcal{E}\}$ in `G`. -/
noncomputable def inNeighbors (G : Digraph ι) (i : ι) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ G.Adj j i

/-- Membership in `inNeighbors G i` is directed adjacency `G.Adj j i`. -/
@[simp, grind =]
theorem mem_inNeighbors_iff {G : Digraph ι} {i j : ι} : j ∈ inNeighbors G i ↔ G.Adj j i := by
  classical simp [inNeighbors]

/-- Cardinality of `inNeighbors G i` equals `G.inDegree i`. -/
@[simp]
theorem card_inNeighbors_eq_inDegree (G : Digraph ι) (i : ι) :
    #(inNeighbors G i) = G.inDegree i := by
  classical rw [inNeighbors, G.inDegree_eq_card_filter]

/-- Effective sample denominator $S_i + \eta \sum_{j \in \mathcal{N}_i} S_j$ (Section III-A). -/
noncomputable def totalSampleWeight (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i : ι) : ℝ :=
  S i + eta * ∑ j ∈ inNeighbors G i, S j

/-- Definitional unfolding of `totalSampleWeight`. -/
lemma totalSampleWeight_def (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i : ι) :
    totalSampleWeight G S eta i = S i + eta * ∑ j ∈ inNeighbors G i, S j := by rfl

/-- When $S_k > 0$ and $\eta > 0$, `totalSampleWeight G S eta i > 0`. -/
theorem totalSampleWeight_pos (G : Digraph ι) {S : ι → ℝ} {eta : ℝ}
    (hS : ∀ k, 0 < S k) (heta : 0 < eta) (i : ι) : 0 < totalSampleWeight G S eta i := by
  rw [totalSampleWeight_def]
  have hsum : 0 ≤ ∑ j ∈ inNeighbors G i, S j := Finset.sum_nonneg fun j _ ↦ (hS j).le
  linarith [hS i, mul_nonneg heta.le hsum]

/-- Local dataset mixture weight $\pi_i = S_i / (S_i + \eta \sum_{j \in \mathcal{N}_i} S_j)$. -/
noncomputable def localWeight (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i : ι) : ℝ :=
  S i / totalSampleWeight G S eta i

/-- Definitional unfolding of `localWeight`. -/
lemma localWeight_def (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i : ι) :
    localWeight G S eta i = S i / totalSampleWeight G S eta i := by rfl

/-- Neighbor weight $\pi^g_{ij} = \eta S_j / (S_i + \eta \sum_{k \in \mathcal{N}_i} S_k)$. -/
noncomputable def neighborWeight (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i j : ι) : ℝ :=
  (eta * S j) / totalSampleWeight G S eta i

/-- Definitional unfolding of `neighborWeight`. -/
lemma neighborWeight_def (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (i j : ι) :
    neighborWeight G S eta i j = (eta * S j) / totalSampleWeight G S eta i := by rfl

/-- When $S_k > 0$ and $\eta > 0$, `localWeight G S eta i > 0`. -/
theorem localWeight_pos (G : Digraph ι) {S : ι → ℝ} {eta : ℝ}
    (hS : ∀ k, 0 < S k) (heta : 0 < eta) (i : ι) : 0 < localWeight G S eta i :=
  div_pos (hS i) (totalSampleWeight_pos G hS heta i)

/-- When $S_k > 0$ and $\eta > 0$, `neighborWeight G S eta i j > 0`. -/
theorem neighborWeight_pos (G : Digraph ι) {S : ι → ℝ} {eta : ℝ}
    (hS : ∀ k, 0 < S k) (heta : 0 < eta) (i j : ι) : 0 < neighborWeight G S eta i j :=
  div_pos (mul_pos heta (hS j)) (totalSampleWeight_pos G hS heta i)

/-- **Partition of unity**: $\pi_i + \sum_{j \in \mathcal{N}_i} \pi^g_{ij} = 1$. -/
theorem localWeight_add_sum_neighborWeight (G : Digraph ι) {S : ι → ℝ} {eta : ℝ}
    (hS : ∀ k, 0 < S k) (heta : 0 < eta) (i : ι) :
    localWeight G S eta i + ∑ j ∈ inNeighbors G i, neighborWeight G S eta i j = 1 := by
  simp only [localWeight_def, neighborWeight_def, ← Finset.sum_div, ← add_div, ← Finset.mul_sum]
  exact div_self (totalSampleWeight_pos G hS heta i).ne'

/-- Homogeneous simplification: for $S_k = s_0 \ne 0$, $\pi_i = 1 / (1 + \eta N_i)$. -/
theorem localWeight_const (G : Digraph ι) {s0 : ℝ} (hs0 : s0 ≠ 0) (eta : ℝ) (i : ι) :
    localWeight G (fun _ ↦ s0) eta i = 1 / (1 + eta * (G.inDegree i : ℝ)) := by
  rw [localWeight_def, totalSampleWeight_def, Finset.sum_const, card_inNeighbors_eq_inDegree,
    nsmul_eq_mul, show s0 + eta * ((G.inDegree i : ℝ) * s0) = s0 * (1 + eta * (G.inDegree i : ℝ))
      by ring, div_mul_eq_div_div, div_self hs0]

/-- Homogeneous simplification: for $S_k = s_0 \ne 0$, $\pi^g_{ij} = \eta / (1 + \eta N_i)$. -/
theorem neighborWeight_const (G : Digraph ι) {s0 : ℝ} (hs0 : s0 ≠ 0) (eta : ℝ) (i j : ι) :
    neighborWeight G (fun _ ↦ s0) eta i j = eta / (1 + eta * (G.inDegree i : ℝ)) := by
  rw [neighborWeight_def, totalSampleWeight_def, Finset.sum_const, card_inNeighbors_eq_inDegree,
    nsmul_eq_mul, mul_comm eta s0,
    show s0 + eta * ((G.inDegree i : ℝ) * s0) = s0 * (1 + eta * (G.inDegree i : ℝ)) by ring,
    mul_div_mul_left _ _ hs0]

/-- Mixture density $f^b_i(x) = \pi_i f_i(x) + \sum_{j \in \mathcal{N}_i} \pi^g_{ij} f^g_j(x)$. -/
noncomputable def mixtureDist {Ω : Type*} (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι) (x : Ω) : ℝ :=
  localWeight G S eta i * f i x +
    ∑ j ∈ inNeighbors G i, neighborWeight G S eta i j * fg j x

/-- Definitional unfolding of `mixtureDist`. -/
lemma mixtureDist_def {Ω : Type*} (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι) (x : Ω) :
    mixtureDist G S eta f fg i x =
      localWeight G S eta i * f i x +
        ∑ j ∈ inNeighbors G i, neighborWeight G S eta i j * fg j x := by rfl

/-- Nonnegativity of `mixtureDist` from nonnegative local and neighbor densities. -/
theorem mixtureDist_nonneg {Ω : Type*} (G : Digraph ι) {S : ι → ℝ} {eta : ℝ}
    (hS : ∀ k, 0 < S k) (heta : 0 < eta) {f fg : ι → Ω → ℝ}
    (hf : ∀ k x, 0 ≤ f k x) (hfg : ∀ k x, 0 ≤ fg k x) (i : ι) (x : Ω) :
    0 ≤ mixtureDist G S eta f fg i x := by
  rw [mixtureDist_def]
  exact add_nonneg (mul_nonneg (localWeight_pos G hS heta i).le (hf i x))
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (neighborWeight_pos G hS heta i j).le (hfg j x))

omit [Fintype ι] in
private lemma integrable_and_integral_weighted_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (w : ι → ℝ) {fg : ι → Ω → ℝ} (s : Finset ι) (hint : ∀ j ∈ s, Integrable (fg j) μ) :
    Integrable (fun x ↦ ∑ j ∈ s, w j * fg j x) μ ∧
      (∫ x, (∑ j ∈ s, w j * fg j x) ∂μ) = ∑ j ∈ s, w j * ∫ x, fg j x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    obtain ⟨ih_i, ih_e⟩ := ih fun k hk ↦ hint k (Finset.mem_insert_of_mem hk)
    have hj_i := (hint j (Finset.mem_insert_self j s)).const_mul (w j)
    simp only [Finset.sum_insert hj]
    exact ⟨hj_i.add ih_i, by rw [integral_add hj_i ih_i, integral_const_mul, ih_e]⟩

/-- Integrability of `mixtureDist` when $f_i$ and each $f^g_j$ ($j \in \mathcal{N}_i$) are
integrable on $(\Omega, \mu)$. -/
theorem integrable_mixtureDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) {f fg : ι → Ω → ℝ} (i : ι)
    (hf_int : Integrable (f i) μ) (hfg_int : ∀ j ∈ inNeighbors G i, Integrable (fg j) μ) :
    Integrable (mixtureDist G S eta f fg i) μ := by
  have hEq : mixtureDist G S eta f fg i = fun x ↦
      localWeight G S eta i * f i x + ∑ j ∈ inNeighbors G i, neighborWeight G S eta i j * fg j x :=
    funext fun x ↦ mixtureDist_def G S eta f fg i x
  rw [hEq]
  exact (hf_int.const_mul _).add
    (integrable_and_integral_weighted_sum μ (neighborWeight G S eta i) _ hfg_int).1

/-- **Probability conservation**: $\int_\Omega f^b_i(x)\,d\mu(x) = 1$ for unit-integral densities.
-/
theorem integral_mixtureDist_eq_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : Digraph ι) {S : ι → ℝ} {eta : ℝ} (hS : ∀ k, 0 < S k) (heta : 0 < eta)
    {f fg : ι → Ω → ℝ} (i : ι) (hf_int : Integrable (f i) μ)
    (hfg_int : ∀ j ∈ inNeighbors G i, Integrable (fg j) μ)
    (hf_one : ∫ x, f i x ∂μ = 1) (hfg_one : ∀ j ∈ inNeighbors G i, ∫ x, fg j x ∂μ = 1) :
    ∫ x, mixtureDist G S eta f fg i x ∂μ = 1 := by
  obtain ⟨hsum_int, hsum_eq⟩ :=
    integrable_and_integral_weighted_sum μ (neighborWeight G S eta i) (inNeighbors G i) hfg_int
  simp only [mixtureDist_def]
  rw [integral_add (hf_int.const_mul _) hsum_int, integral_const_mul, hf_one, mul_one, hsum_eq,
    Finset.sum_congr rfl fun j hj ↦ by rw [hfg_one j hj, mul_one]]
  exact localWeight_add_sum_neighborWeight G hS heta i

/-- Homogeneous unique-in-neighbor simplification: $f^b_i = (f_i + \eta f^g_j) / (1 + \eta)$. -/
theorem mixtureDist_singleton_inNeighbor {Ω : Type*} (G : Digraph ι) {s0 : ℝ} (hs0 : s0 ≠ 0)
    (eta : ℝ) (f fg : ι → Ω → ℝ) {i j : ι} (hN : inNeighbors G i = {j}) (x : Ω) :
    mixtureDist G (fun _ ↦ s0) eta f fg i x = (f i x + eta * fg j x) / (1 + eta) := by
  have hdeg : G.inDegree i = 1 := by rw [← card_inNeighbors_eq_inDegree, hN, Finset.card_singleton]
  rw [mixtureDist_def, hN, Finset.sum_singleton, localWeight_const G hs0,
    neighborWeight_const G hs0, hdeg, Nat.cast_one, mul_one]
  ring

/-- At $\eta = 1$ with unique in-neighbor $j$, $f^b_i = (f_i + f^g_j) / 2$ (Section IV-B). -/
theorem mixtureDist_singleton_inNeighbor_eta_one {Ω : Type*} (G : Digraph ι) {s0 : ℝ}
    (hs0 : s0 ≠ 0) (f fg : ι → Ω → ℝ) {i j : ι} (hN : inNeighbors G i = {j}) (x : Ω) :
    mixtureDist G (fun _ ↦ s0) 1 f fg i x = (f i x + fg j x) / 2 := by
  rw [mixtureDist_singleton_inNeighbor G hs0 1 f fg hN x]; ring

end MixtureWeights

/-! ### Section III-A & IV-B: Local Value, Pushforward, Optimal Discriminator, and JSD Bridge -/

section MinMaxGameAndJSD

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- Pointwise GAN log-likelihood integrand $\ell(a, b, y) = a \log y + b \log(1 - y)$ (Eq. (4)). -/
noncomputable def ganIntegrand (a b y : ℝ) : ℝ :=
  a * Real.log y + b * Real.log (1 - y)

/-- Definitional unfolding of `ganIntegrand`. -/
lemma ganIntegrand_def (a b y : ℝ) : ganIntegrand a b y = a * Real.log y + b * Real.log (1 - y) :=
  by rfl

private lemma ganIntegrand_half (a b : ℝ) : ganIntegrand a b (1 / 2) = (-Real.log 2) * (a + b) := by
  rw [ganIntegrand_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]; ring

/-- Density-integral local value functional $V_i(D_i, f^g)$ (``, Eq. (4)). -/
noncomputable def localValue (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι) (Di : Ω → ℝ) : ℝ :=
  ∫ s, ganIntegrand (mixtureDist G S eta f fg i s) (fg i s) (Di s) ∂μ

/-- Definitional unfolding of `localValue`. -/
lemma localValue_def (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι) (Di : Ω → ℝ) :
    localValue μ G S eta f fg i Di =
      ∫ s, ganIntegrand (mixtureDist G S eta f fg i s) (fg i s) (Di s) ∂μ := by rfl

/-- Expectation-form local value functional
$\mathbb{E}_{s \sim \mu^b_i}[\log D_i(s)] + \mathbb{E}_{z \sim \nu^z_i}[\log(1 - D_i(G_i(z)))]$
(``, Eq. (4), lines 273–278). -/
noncomputable def localValueExpectation {Z : Type*} [MeasurableSpace Z]
    (μb : Measure Ω) (νz : Measure Z) (Gi : Z → Ω) (Di : Ω → ℝ) : ℝ :=
  (∫ s, Real.log (Di s) ∂μb) + ∫ z, Real.log (1 - Di (Gi z)) ∂νz

/-- Definitional unfolding of `localValueExpectation`. -/
lemma localValueExpectation_def {Z : Type*} [MeasurableSpace Z]
    (μb : Measure Ω) (νz : Measure Z) (Gi : Z → Ω) (Di : Ω → ℝ) :
    localValueExpectation μb νz Gi Di =
      (∫ s, Real.log (Di s) ∂μb) + ∫ z, Real.log (1 - Di (Gi z)) ∂νz := by rfl

/-- **Eq. (4) pushforward identity (``, lines 273–278)**:
when $\mu^b_i = f^b_i \, d\mu$ and $\nu^z_i.\mathrm{map}\ G_i = f^g_i \, d\mu$,
`localValueExpectation` equals the density integral `localValue`. -/
theorem localValueExpectation_eq_localValue {Z : Type*} [MeasurableSpace Z] (μ : Measure Ω)
    (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (f fg : ι → Ω → ℝ) (i : ι)
    (μb : Measure Ω) (νz : Measure Z) (Gi : Z → Ω) (Di : Ω → ℝ)
    (hμb : μb = μ.withDensity (fun s ↦ ENNReal.ofReal (mixtureDist G S eta f fg i s)))
    (hmap : νz.map Gi = μ.withDensity (fun s ↦ ENNReal.ofReal (fg i s)))
    (hGi : AEMeasurable Gi νz)
    (hlog_meas : AEStronglyMeasurable (fun s ↦ Real.log (1 - Di s)) (νz.map Gi))
    (hfb_meas : AEMeasurable (mixtureDist G S eta f fg i) μ)
    (hfg_meas : AEMeasurable (fg i) μ)
    (hfb_nn : ∀ s, 0 ≤ mixtureDist G S eta f fg i s) (hfg_nn : ∀ s, 0 ≤ fg i s)
    (hint1 : Integrable (fun s ↦ mixtureDist G S eta f fg i s * Real.log (Di s)) μ)
    (hint2 : Integrable (fun s ↦ fg i s * Real.log (1 - Di s)) μ) :
    localValueExpectation μb νz Gi Di = localValue μ G S eta f fg i Di := by
  have h1 : ∫ s, Real.log (Di s) ∂μb =
      ∫ s, mixtureDist G S eta f fg i s * Real.log (Di s) ∂μ := by
    rw [hμb, integral_withDensity_eq_integral_toReal_smul₀ hfb_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext s; rw [ENNReal.toReal_ofReal (hfb_nn s), smul_eq_mul]
  have h2 : ∫ z, Real.log (1 - Di (Gi z)) ∂νz = ∫ s, fg i s * Real.log (1 - Di s) ∂μ := by
    rw [← MeasureTheory.integral_map hGi hlog_meas, hmap,
      integral_withDensity_eq_integral_toReal_smul₀ hfg_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    congr 1; ext s; rw [ENNReal.toReal_ofReal (hfg_nn s), smul_eq_mul]
  rw [localValueExpectation_def, h1, h2, ← integral_add hint1 hint2, localValue_def]; rfl

/-- Total network utility $V(D, f^g) = \sum_{i=1}^I V_i(D_i, f^g)$ (``, Eq. (5)). -/
noncomputable def totalUtility (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (D : ι → Ω → ℝ) : ℝ :=
  ∑ i : ι, localValue μ G S eta f fg i (D i)

/-- Definitional unfolding of `totalUtility`. -/
lemma totalUtility_def (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (D : ι → Ω → ℝ) :
    totalUtility μ G S eta f fg D = ∑ i : ι, localValue μ G S eta f fg i (D i) := by rfl

/-- Optimal discriminator $D_i^*(s) = f^b_i(s) / (f^b_i(s) + f^g_i(s))$ (Section IV-B). -/
noncomputable def optimalDiscriminator (a b : ℝ) : ℝ :=
  a / (a + b)

/-- Definitional unfolding of `optimalDiscriminator`. -/
lemma optimalDiscriminator_def (a b : ℝ) : optimalDiscriminator a b = a / (a + b) := by rfl

/-- For $a, b > 0$, `optimalDiscriminator a b > 0`. -/
theorem optimalDiscriminator_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < optimalDiscriminator a b := div_pos ha (add_pos ha hb)

/-- For $a, b > 0$, $1 - \mathrm{optimalDiscriminator}\ a\ b = b / (a + b)$. -/
theorem one_sub_optimalDiscriminator {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - optimalDiscriminator a b = b / (a + b) := by
  rw [optimalDiscriminator_def, one_sub_div (add_pos ha hb).ne', add_sub_cancel_left]

/-- For $a, b > 0$, `optimalDiscriminator a b < 1`. -/
theorem optimalDiscriminator_lt_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalDiscriminator a b < 1 := by
  rw [← sub_pos, one_sub_optimalDiscriminator ha hb]; exact div_pos hb (add_pos ha hb)

/-- For $a, b > 0$, `optimalDiscriminator a b = 1 / 2 ↔ a = b` (Section IV-B, line 438). -/
theorem optimalDiscriminator_eq_half_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    optimalDiscriminator a b = 1 / 2 ↔ a = b := by
  rw [optimalDiscriminator_def, div_eq_div_iff (add_pos ha hb).ne' two_ne_zero]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ganIntegrand_sub_optimal {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy0 : 0 < y) (hy1 : y < 1) :
    ganIntegrand a b y - ganIntegrand a b (optimalDiscriminator a b) =
      a * (Real.log (y / optimalDiscriminator a b) - (y / optimalDiscriminator a b - 1)) +
        b * (Real.log ((1 - y) / (1 - optimalDiscriminator a b)) -
          ((1 - y) / (1 - optimalDiscriminator a b) - 1)) := by
  set yStar := optimalDiscriminator a b
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have h1 : a * (y / yStar - 1) = (a + b) * y - a := by
    rw [show yStar = a / (a + b) from rfl]; field_simp [ha.ne', hab]
  have h2 : b * ((1 - y) / (1 - yStar) - 1) = (a + b) * (1 - y) - b := by
    rw [one_sub_optimalDiscriminator ha hb]; field_simp [hb.ne', hab]
  have hlin : a * (y / yStar - 1) + b * ((1 - y) / (1 - yStar) - 1) = 0 := by rw [h1, h2]; ring
  simp only [ganIntegrand_def]
  rw [Real.log_div hy0.ne' (optimalDiscriminator_pos ha hb).ne',
    Real.log_div (sub_pos.mpr hy1).ne' (sub_pos.mpr (optimalDiscriminator_lt_one ha hb)).ne']
  linarith

/-- **Pointwise discriminator maximization (Eq. (6) & Section IV-B)**:
for $a, b > 0$ and $y \in (0, 1)$, $\ell(a, b, y) \le \ell(a, b, D^*(a, b))$. -/
theorem ganIntegrand_le_optimal {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy0 : 0 < y) (hy1 : y < 1) :
    ganIntegrand a b y ≤ ganIntegrand a b (optimalDiscriminator a b) := by
  have h1 := sub_nonpos.mpr
    (Real.log_le_sub_one_of_pos (div_pos hy0 (optimalDiscriminator_pos ha hb)))
  have h2 := sub_nonpos.mpr (Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hy1) (sub_pos.mpr (optimalDiscriminator_lt_one ha hb))))
  have hle : ganIntegrand a b y - ganIntegrand a b (optimalDiscriminator a b) ≤ 0 := by
    rw [ganIntegrand_sub_optimal ha hb hy0 hy1]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h1)
      (mul_nonpos_of_nonneg_of_nonpos hb.le h2)
  linarith

/-- **Strict uniqueness of the optimal discriminator**:
for $a, b > 0$ and $y \in (0, 1)$, $\ell(a, b, y) = \ell(a, b, D^*(a, b)) \iff y = D^*(a, b)$. -/
theorem ganIntegrand_eq_optimal_iff {a b y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hy0 : 0 < y) (hy1 : y < 1) :
    ganIntegrand a b y = ganIntegrand a b (optimalDiscriminator a b) ↔
      y = optimalDiscriminator a b := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hyStar0 := optimalDiscriminator_pos ha hb
  have h1 := sub_neg.mpr (Real.log_lt_sub_one_of_pos (div_pos hy0 hyStar0)
    fun h ↦ hne ((div_eq_one_iff_eq hyStar0.ne').mp h))
  have h2 := sub_nonpos.mpr (Real.log_le_sub_one_of_pos
    (div_pos (sub_pos.mpr hy1) (sub_pos.mpr (optimalDiscriminator_lt_one ha hb))))
  have hlt : ganIntegrand a b y - ganIntegrand a b (optimalDiscriminator a b) < 0 := by
    rw [ganIntegrand_sub_optimal ha hb hy0 hy1]
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg ha h1)
      (mul_nonpos_of_nonneg_of_nonpos hb.le h2)
  linarith

/-- **Integral optimality of $D_i^*$**: $V_i(D_i, f^g) \le V_i(D_i^*, f^g)$. -/
theorem localValue_le_optimal (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι) (Di : Ω → ℝ)
    (hfb : ∀ s, 0 < mixtureDist G S eta f fg i s) (hfg : ∀ s, 0 < fg i s)
    (hDi0 : ∀ s, 0 < Di s) (hDi1 : ∀ s, Di s < 1)
    (hint : Integrable (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s) (Di s)) μ)
    (hintOpt : Integrable (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
      (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) μ) :
    localValue μ G S eta f fg i Di ≤
      localValue μ G S eta f fg i
        (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) :=
  integral_mono hint hintOpt fun s ↦ ganIntegrand_le_optimal (hfb s) (hfg s) (hDi0 s) (hDi1 s)

/-- **Integral optimality of $\{D_i^*\}$ for total utility**: $V(D, f^g) \le V(D^*, f^g)$. -/
theorem totalUtility_le_optimal (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (D : ι → Ω → ℝ)
    (hfb : ∀ i s, 0 < mixtureDist G S eta f fg i s) (hfg : ∀ i s, 0 < fg i s)
    (hD0 : ∀ i s, 0 < D i s) (hD1 : ∀ i s, D i s < 1)
    (hint : ∀ i, Integrable
      (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s) (D i s)) μ)
    (hintOpt : ∀ i, Integrable (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
      (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) μ) :
    totalUtility μ G S eta f fg D ≤
      totalUtility μ G S eta f fg
        (fun i s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) :=
  Finset.sum_le_sum fun i _ ↦
    localValue_le_optimal μ G S eta f fg i (D i) (hfb i) (hfg i) (hD0 i) (hD1 i)
      (hint i) (hintOpt i)

/-- Pointwise Jensen–Shannon divergence density integrand. -/
noncomputable def pointwiseJSD (a b : ℝ) : ℝ :=
  (1 / 2) * (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2)))

/-- Definitional unfolding of `pointwiseJSD`. -/
lemma pointwiseJSD_def (a b : ℝ) :
    pointwiseJSD a b =
      (1 / 2) * (a * Real.log (a / ((a + b) / 2)) + b * Real.log (b / ((a + b) / 2))) := by rfl

/-- **Pointwise JSD decomposition**:
$\ell(a, b, D^*(a, b)) = -(a + b) \log 2 + 2 \cdot \mathrm{pointwiseJSD}(a, b)$. -/
theorem ganIntegrand_optimal_eq_neg_log_two_add_two_pointwiseJSD {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ganIntegrand a b (optimalDiscriminator a b) = -(a + b) * Real.log 2 + 2 * pointwiseJSD a b := by
  have hab : 0 < a + b := add_pos ha hb
  have hm : 0 < (a + b) / 2 := half_pos hab
  rw [ganIntegrand_def, pointwiseJSD_def, one_sub_optimalDiscriminator ha hb,
    optimalDiscriminator_def,
    show a / (a + b) = (a / ((a + b) / 2)) / 2 by field_simp [hab.ne'],
    show b / (a + b) = (b / ((a + b) / 2)) / 2 by field_simp [hab.ne'],
    Real.log_div (div_pos ha hm).ne' two_ne_zero, Real.log_div (div_pos hb hm).ne' two_ne_zero]
  ring

/-- For $a, b > 0$, $\mathrm{pointwiseJSD}(a, b) \ge 0$. -/
theorem pointwiseJSD_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ pointwiseJSD a b := by
  have hle := ganIntegrand_le_optimal ha hb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [ganIntegrand_half, ganIntegrand_optimal_eq_neg_log_two_add_two_pointwiseJSD ha hb] at hle
  linarith

/-- For $a, b > 0$, $\mathrm{pointwiseJSD}(a, b) = 0 \iff a = b$. -/
theorem pointwiseJSD_eq_zero_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pointwiseJSD a b = 0 ↔ a = b := by
  have hiff := ganIntegrand_eq_optimal_iff ha hb (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [ganIntegrand_half, ganIntegrand_optimal_eq_neg_log_two_add_two_pointwiseJSD ha hb,
    eq_comm (a := (1 : ℝ) / 2), optimalDiscriminator_eq_half_iff ha hb] at hiff
  exact ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by have := hiff.mpr h; linarith⟩

private lemma integrable_ganIntegrand_half {μ : Measure Ω} {a b : Ω → ℝ}
    (ha : Integrable a μ) (hb : Integrable b μ) :
    Integrable (fun s ↦ ganIntegrand (a s) (b s) (1 / 2)) μ := by
  simp_rw [ganIntegrand_half]; exact (ha.add hb).const_mul (-Real.log 2)

/-- **Lower bound on UAV $i$'s optimal discriminator value**: $V_i(D_i^*, f^g) \ge -2 \log 2$. -/
theorem localValue_optimal_ge_neg_two_log_two (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ)
    (eta : ℝ) (f fg : ι → Ω → ℝ) (i : ι)
    (hfb_pos : ∀ s, 0 < mixtureDist G S eta f fg i s) (hfg_pos : ∀ s, 0 < fg i s)
    (hfb_int : Integrable (mixtureDist G S eta f fg i) μ) (hfg_int : Integrable (fg i) μ)
    (hfb_one : ∫ s, mixtureDist G S eta f fg i s ∂μ = 1) (hfg_one : ∫ s, fg i s ∂μ = 1)
    (hintOpt : Integrable (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
      (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) μ) :
    -2 * Real.log 2 ≤
      localValue μ G S eta f fg i
        (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) := by
  have hle := localValue_le_optimal μ G S eta f fg i (fun _ ↦ 1 / 2) hfb_pos hfg_pos
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (integrable_ganIntegrand_half hfb_int hfg_int) hintOpt
  have hval : localValue μ G S eta f fg i (fun _ ↦ 1 / 2) = -2 * Real.log 2 := by
    rw [localValue_def]; simp_rw [ganIntegrand_half]
    rw [integral_const_mul, integral_add hfb_int hfg_int, hfb_one, hfg_one]; ring
  linarith

/-- When $f^g_i = f^b_i$, $V_i(D_i^*, f^g) = -2 \log 2$. -/
theorem localValue_optimal_eq_neg_two_log_two_of_eq (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ)
    (eta : ℝ) (f fg : ι → Ω → ℝ) (i : ι)
    (hfb_pos : ∀ s, 0 < mixtureDist G S eta f fg i s)
    (hEq_dist : ∀ s, fg i s = mixtureDist G S eta f fg i s)
    (hfb_one : ∫ s, mixtureDist G S eta f fg i s ∂μ = 1) :
    localValue μ G S eta f fg i
        (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
      -2 * Real.log 2 := by
  rw [localValue_def]
  have hEq : (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
      (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) =
      fun s ↦ (-2 * Real.log 2) * mixtureDist G S eta f fg i s := by
    ext s
    rw [show optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s) = 1 / 2 by
      rw [hEq_dist s]; exact (optimalDiscriminator_eq_half_iff (hfb_pos s) (hfb_pos s)).mpr rfl,
      hEq_dist s, ganIntegrand_half]; ring
  rw [hEq, integral_const_mul, hfb_one, mul_one]

private lemma integrable_mul_log_div_midpoint {μ : Measure Ω} {a b : Ω → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b) (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (ha_int : Integrable a μ) (hb_int : Integrable b μ) :
    Integrable (fun s ↦ a s * Real.log (a s / ((a s + b s) / 2))) μ := by
  have hmeas : Measurable (fun s ↦ a s * Real.log (a s / ((a s + b s) / 2))) :=
    ha_meas.mul ((ha_meas.div ((ha_meas.add hb_meas).div_const 2)).log)
  refine (ha_int.add hb_int).mono' hmeas.aestronglyMeasurable (ae_of_all _ fun s ↦ ?_)
  set m := (a s + b s) / 2
  have hm : 0 < m := half_pos (add_pos (ha s) (hb s))
  set u := a s / m
  have hu0 : 0 < u := div_pos (ha s) hm
  have hu2 : u ≤ 2 := (div_le_iff₀ hm).mpr (by dsimp only [m]; linarith [hb s])
  have habs : |u * Real.log u| ≤ 2 := abs_le.mpr ⟨by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)) hu0.le
    rw [Real.log_inv, mul_sub, mul_inv_cancel₀ hu0.ne', mul_one] at h; linarith, by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu0) hu0.le; nlinarith⟩
  rw [show a s * Real.log (a s / m) = m * (u * Real.log u) by
      rw [← mul_assoc]; congr 1; dsimp only [u]; field_simp [hm.ne'],
    Real.norm_eq_abs, abs_mul, abs_of_pos hm]
  have hbd := mul_le_mul_of_nonneg_left habs hm.le
  change m * |u * Real.log u| ≤ a s + b s; dsimp only [m] at hbd ⊢; linarith

private lemma isProbabilityMeasure_withDensity_of_integral_eq_one {μ : Measure Ω} {a : Ω → ℝ}
    (ha : ∀ s, 0 < a s) (ha_int : Integrable a μ) (ha_one : ∫ s, a s ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity (fun s ↦ ENNReal.ofReal (a s))) :=
  ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ha_int (ae_of_all _ fun s ↦ (ha s).le),
    ha_one, ENNReal.ofReal_one]⟩

private lemma midpoint_withDensity_eq (μ : Measure Ω) {a b : Ω → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b) (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s) :
    (2⁻¹ : ℝ≥0) • μ.withDensity (fun s ↦ ENNReal.ofReal (a s)) +
        (2⁻¹ : ℝ≥0) • μ.withDensity (fun s ↦ ENNReal.ofReal (b s)) =
      μ.withDensity (fun s ↦ ENNReal.ofReal ((a s + b s) / 2)) := by
  change ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.withDensity (fun s ↦ ENNReal.ofReal (a s)) +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) • μ.withDensity (fun s ↦ ENNReal.ofReal (b s)) = _
  rw [← withDensity_smul _ ha_meas.ennreal_ofReal, ← withDensity_smul _ hb_meas.ennreal_ofReal,
    ← withDensity_add_left (ha_meas.ennreal_ofReal.const_smul _)]
  congr 1; ext s
  have h2 : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by norm_num : (0 : ℝ) ≤ 1 / 2)]; congr 1; ext; norm_num
  change ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (a s) +
      ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (b s) = _
  rw [← mul_add, h2, ← ENNReal.ofReal_add (ha s).le (hb s).le,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1; ring

private lemma toReal_klDiv_withDensity_midpoint (μ : Measure Ω) [SigmaFinite μ] {a b : Ω → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b) (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (ha_int : Integrable a μ) (hb_int : Integrable b μ)
    (ha_one : ∫ s, a s ∂μ = 1) (hb_one : ∫ s, b s ∂μ = 1) :
    (InformationTheory.klDiv (μ.withDensity (fun s ↦ ENNReal.ofReal (a s)))
      (μ.withDensity (fun s ↦ ENNReal.ofReal ((a s + b s) / 2)))).toReal =
      ∫ s, a s * Real.log (a s / ((a s + b s) / 2)) ∂μ := by
  let m : Ω → ℝ := fun s ↦ (a s + b s) / 2
  have hm_meas : Measurable m := (ha_meas.add hb_meas).div_const 2
  have hm_pos : ∀ s, 0 < m s := fun s ↦ half_pos (add_pos (ha s) (hb s))
  have hm_one : ∫ s, m s ∂μ = 1 := by
    dsimp only [m]; rw [integral_div, integral_add ha_int hb_int, ha_one, hb_one]; norm_num
  let μa := μ.withDensity (fun s ↦ ENNReal.ofReal (a s))
  let μb := μ.withDensity (fun s ↦ ENNReal.ofReal (b s))
  let μm := μ.withDensity (fun s ↦ ENNReal.ofReal (m s))
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one ha ha_int ha_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hm_pos
    ((ha_int.add hb_int).div_const 2) hm_one
  have hac : μa ≪ μm := Measure.AbsolutelyContinuous.mk fun E _ hE ↦ by
    rw [show μm = (2⁻¹ : ℝ≥0) • μa + (2⁻¹ : ℝ≥0) • μb from
      (midpoint_withDensity_eq μ ha_meas hb_meas ha hb).symm] at hE
    have hz : ((2⁻¹ : ℝ≥0) • μa) E = 0 := (add_eq_zero.mp (by simpa [add_apply] using hE)).1
    simpa [smul_apply] using hz
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp)]
  have h1 := Measure.rnDeriv_withDensity_right μa μ hm_meas.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun s ↦ (ENNReal.ofReal_pos.mpr (hm_pos s)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity μ ha_meas.ennreal_ofReal
  have hllr : MeasureTheory.llr μa μm =ᵐ[μa] fun s ↦ Real.log (a s / m s) :=
    (withDensity_absolutelyContinuous _ _).ae_eq (by
      filter_upwards [h1, h2] with s hs1 hs2
      dsimp only [MeasureTheory.llr] at hs1 hs2 ⊢
      rw [hs1, hs2, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (hm_pos s),
        ENNReal.toReal_ofReal (div_nonneg (ha s).le (hm_pos s).le)])
  rw [integral_congr_ae hllr, integral_withDensity_eq_integral_toReal_smul
    ha_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1; ext s; rw [ENNReal.toReal_ofReal (ha s).le, smul_eq_mul]

/-- **Density-integral bridge to canonical `InformationTheory.jensenShannonDiv`**:
for measurable positive probability densities $a, b$ with respect to a $\sigma$-finite measure
$\mu$, log-ratio integrability holds automatically and
$(D_{\mathrm{JS}}(a\,d\mu, b\,d\mu)).\mathrm{toReal} = \int \mathrm{pointwiseJSD}(a, b)\,d\mu$.
-/
theorem toReal_jensenShannonDiv_withDensity (μ : Measure Ω) [SigmaFinite μ] {a b : Ω → ℝ}
    (ha_meas : Measurable a) (hb_meas : Measurable b) (ha : ∀ s, 0 < a s) (hb : ∀ s, 0 < b s)
    (ha_int : Integrable a μ) (hb_int : Integrable b μ)
    (ha_one : ∫ s, a s ∂μ = 1) (hb_one : ∫ s, b s ∂μ = 1) :
    (InformationTheory.jensenShannonDiv
      (μ.withDensity (fun s ↦ ENNReal.ofReal (a s)))
      (μ.withDensity (fun s ↦ ENNReal.ofReal (b s)))).toReal =
      ∫ s, pointwiseJSD (a s) (b s) ∂μ := by
  let μa := μ.withDensity (fun s ↦ ENNReal.ofReal (a s))
  let μb := μ.withDensity (fun s ↦ ENNReal.ofReal (b s))
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one ha ha_int ha_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hb hb_int hb_one
  have hne : InformationTheory.jensenShannonDiv μa μb ≠ ∞ :=
    InformationTheory.jensenShannonDiv_ne_top
  rw [InformationTheory.jensenShannonDiv_def] at hne ⊢
  obtain ⟨h1_ne, h2_ne⟩ := ENNReal.add_ne_top.mp hne
  have hmid := midpoint_withDensity_eq μ ha_meas hb_meas ha hb
  have hkl1 := hmid.symm ▸
    toReal_klDiv_withDensity_midpoint μ ha_meas hb_meas ha hb ha_int hb_int ha_one hb_one
  have hkl2 : (InformationTheory.klDiv μb ((2⁻¹ : ℝ≥0) • μa + (2⁻¹ : ℝ≥0) • μb)).toReal =
      ∫ s, b s * Real.log (b s / ((a s + b s) / 2)) ∂μ := by
    rw [show (2⁻¹ : ℝ≥0) • μa + (2⁻¹ : ℝ≥0) • μb =
        μ.withDensity (fun s ↦ ENNReal.ofReal ((b s + a s) / 2)) by
      rw [hmid]; congr 1; ext s; rw [add_comm],
      toReal_klDiv_withDensity_midpoint μ hb_meas ha_meas hb ha hb_int ha_int hb_one ha_one]
    congr 1; ext s; rw [add_comm]
  have hint1 := integrable_mul_log_div_midpoint ha_meas hb_meas ha hb ha_int hb_int
  have hint2 : Integrable (fun s ↦ b s * Real.log (b s / ((a s + b s) / 2))) μ := by
    simpa [add_comm] using integrable_mul_log_div_midpoint hb_meas ha_meas hb ha hb_int ha_int
  rw [ENNReal.toReal_add h1_ne h2_ne, ENNReal.toReal_mul, ENNReal.toReal_mul, hkl1, hkl2,
    show ((2⁻¹ : ℝ≥0) : ℝ≥0∞).toReal = 1 / 2 by norm_num, ← mul_add, ← integral_add hint1 hint2,
    ← integral_const_mul]
  rfl

/-- **Exact JSD representation of UAV $i$'s optimal discriminator value**:
$V_i(D_i^*, f^g) = -2 \log 2 + 2 \cdot (D_{\mathrm{JS}}(\mu^b_i, \mu^g_i)).\mathrm{toReal}$. -/
theorem localValue_optimal_eq_neg_two_log_two_add_two_jensenShannonDiv
    (μ : Measure Ω) [SigmaFinite μ] (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι)
    (hfb_meas : Measurable (mixtureDist G S eta f fg i)) (hfg_meas : Measurable (fg i))
    (hfb_pos : ∀ s, 0 < mixtureDist G S eta f fg i s) (hfg_pos : ∀ s, 0 < fg i s)
    (hfb_int : Integrable (mixtureDist G S eta f fg i) μ) (hfg_int : Integrable (fg i) μ)
    (hfb_one : ∫ s, mixtureDist G S eta f fg i s ∂μ = 1) (hfg_one : ∫ s, fg i s ∂μ = 1) :
    localValue μ G S eta f fg i
        (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
      -2 * Real.log 2 +
        2 * (InformationTheory.jensenShannonDiv
          (μ.withDensity (fun s ↦ ENNReal.ofReal (mixtureDist G S eta f fg i s)))
          (μ.withDensity (fun s ↦ ENNReal.ofReal (fg i s)))).toReal := by
  have hint1 := integrable_mul_log_div_midpoint hfb_meas hfg_meas hfb_pos hfg_pos hfb_int hfg_int
  have hint2 : Integrable
      (fun s ↦ fg i s * Real.log (fg i s / ((mixtureDist G S eta f fg i s + fg i s) / 2))) μ := by
    simpa [add_comm] using
      integrable_mul_log_div_midpoint hfg_meas hfb_meas hfg_pos hfb_pos hfg_int hfb_int
  have hjsd_int : Integrable (fun s ↦ pointwiseJSD (mixtureDist G S eta f fg i s) (fg i s)) μ :=
    (hint1.add hint2).const_mul (1 / 2)
  have hlin_eq : (fun s ↦ -(mixtureDist G S eta f fg i s + fg i s) * Real.log 2) =
      fun s ↦ (-Real.log 2) * (mixtureDist G S eta f fg i s + fg i s) := by ext s; ring
  have hlin_int : Integrable (fun s ↦ -(mixtureDist G S eta f fg i s + fg i s) * Real.log 2) μ :=
    hlin_eq ▸ (hfb_int.add hfg_int).const_mul (-Real.log 2)
  rw [localValue_def, toReal_jensenShannonDiv_withDensity μ hfb_meas hfg_meas hfb_pos hfg_pos
    hfb_int hfg_int hfb_one hfg_one,
    show (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
        (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) =
      fun s ↦ -(mixtureDist G S eta f fg i s + fg i s) * Real.log 2 +
        2 * pointwiseJSD (mixtureDist G S eta f fg i s) (fg i s) from
      funext fun s ↦
        ganIntegrand_optimal_eq_neg_log_two_add_two_pointwiseJSD (hfb_pos s) (hfg_pos s),
    integral_add hlin_int (hjsd_int.const_mul 2), integral_const_mul, hlin_eq,
    integral_const_mul, integral_add hfb_int hfg_int, hfb_one, hfg_one]
  ring

/-- **Almost-everywhere equality characterization**:
$V_i(D_i^*, f^g) = -2 \log 2 \iff f^g_i =_{\text{a.e.}} f^b_i$. -/
theorem localValue_optimal_eq_neg_two_log_two_iff_ae_eq
    (μ : Measure Ω) [SigmaFinite μ] (G : Digraph ι) (S : ι → ℝ) (eta : ℝ)
    (f fg : ι → Ω → ℝ) (i : ι)
    (hfb_meas : Measurable (mixtureDist G S eta f fg i)) (hfg_meas : Measurable (fg i))
    (hfb_pos : ∀ s, 0 < mixtureDist G S eta f fg i s) (hfg_pos : ∀ s, 0 < fg i s)
    (hfb_int : Integrable (mixtureDist G S eta f fg i) μ) (hfg_int : Integrable (fg i) μ)
    (hfb_one : ∫ s, mixtureDist G S eta f fg i s ∂μ = 1) (hfg_one : ∫ s, fg i s ∂μ = 1) :
    localValue μ G S eta f fg i
        (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
        -2 * Real.log 2 ↔
      fg i =ᵐ[μ] mixtureDist G S eta f fg i := by
  let μb := μ.withDensity (fun s ↦ ENNReal.ofReal (mixtureDist G S eta f fg i s))
  let μg := μ.withDensity (fun s ↦ ENNReal.ofReal (fg i s))
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hfb_pos hfb_int hfb_one
  have _ := isProbabilityMeasure_withDensity_of_integral_eq_one hfg_pos hfg_int hfg_one
  rw [localValue_optimal_eq_neg_two_log_two_add_two_jensenShannonDiv μ G S eta f fg i
    hfb_meas hfg_meas hfb_pos hfg_pos hfb_int hfg_int hfb_one hfg_one,
    show (-2 * Real.log 2 + 2 * (InformationTheory.jensenShannonDiv μb μg).toReal =
      -2 * Real.log 2) ↔ (InformationTheory.jensenShannonDiv μb μg).toReal = 0 from
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩,
    ENNReal.toReal_eq_zero_iff,
    or_iff_left (InformationTheory.jensenShannonDiv_ne_top (μ := μb) (ν := μg)),
    InformationTheory.jensenShannonDiv_eq_zero_iff,
    MeasureTheory.withDensity_eq_iff_of_sigmaFinite hfb_meas.ennreal_ofReal.aemeasurable
      hfg_meas.ennreal_ofReal.aemeasurable]
  exact ⟨fun h ↦ h.mono fun s hs ↦
      ((ENNReal.ofReal_eq_ofReal_iff (hfb_pos s).le (hfg_pos s).le).mp hs).symm,
    fun h ↦ h.mono fun s hs ↦ by dsimp only; rw [hs]⟩

/-- **Lower bound on total network utility**: $V(D^*, f^g) \ge -2 |\mathcal{I}| \log 2$. -/
theorem totalUtility_optimal_ge_neg_two_card_log_two (μ : Measure Ω) (G : Digraph ι) (S : ι → ℝ)
    (eta : ℝ) (f fg : ι → Ω → ℝ)
    (hfb_pos : ∀ i s, 0 < mixtureDist G S eta f fg i s) (hfg_pos : ∀ i s, 0 < fg i s)
    (hfb_int : ∀ i, Integrable (mixtureDist G S eta f fg i) μ)
    (hfg_int : ∀ i, Integrable (fg i) μ)
    (hfb_one : ∀ i, ∫ s, mixtureDist G S eta f fg i s ∂μ = 1)
    (hfg_one : ∀ i, ∫ s, fg i s ∂μ = 1)
    (hintOpt : ∀ i, Integrable (fun s ↦ ganIntegrand (mixtureDist G S eta f fg i s) (fg i s)
      (optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s))) μ) :
    -2 * (Fintype.card ι : ℝ) * Real.log 2 ≤
      totalUtility μ G S eta f fg
        (fun i s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) := by
  have hsum : ∑ _i : ι, (-2 * Real.log 2) ≤ totalUtility μ G S eta f fg
      (fun i s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) :=
    Finset.sum_le_sum fun i _ ↦ localValue_optimal_ge_neg_two_log_two μ G S eta f fg i
      (hfb_pos i) (hfg_pos i) (hfb_int i) (hfg_int i) (hfb_one i) (hfg_one i) (hintOpt i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum; linarith

/-- **Global minimum characterization of total network utility (Eqs. (5)–(6))**:
$V(D^*, f^g) = -2 |\mathcal{I}| \log 2 \iff \forall i, f^g_i =_{\text{a.e.}} f^b_i$. -/
theorem totalUtility_optimal_eq_neg_two_card_log_two_iff_ae_eq
    (μ : Measure Ω) [SigmaFinite μ] (G : Digraph ι) (S : ι → ℝ) (eta : ℝ) (f fg : ι → Ω → ℝ)
    (hfb_meas : ∀ i, Measurable (mixtureDist G S eta f fg i)) (hfg_meas : ∀ i, Measurable (fg i))
    (hfb_pos : ∀ i s, 0 < mixtureDist G S eta f fg i s) (hfg_pos : ∀ i s, 0 < fg i s)
    (hfb_int : ∀ i, Integrable (mixtureDist G S eta f fg i) μ)
    (hfg_int : ∀ i, Integrable (fg i) μ)
    (hfb_one : ∀ i, ∫ s, mixtureDist G S eta f fg i s ∂μ = 1)
    (hfg_one : ∀ i, ∫ s, fg i s ∂μ = 1) :
    totalUtility μ G S eta f fg
        (fun i s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
        -2 * (Fintype.card ι : ℝ) * Real.log 2 ↔
      ∀ i, fg i =ᵐ[μ] mixtureDist G S eta f fg i := by
  let j : ι → ℝ := fun i ↦ 2 * (InformationTheory.jensenShannonDiv
    (μ.withDensity (fun s ↦ ENNReal.ofReal (mixtureDist G S eta f fg i s)))
    (μ.withDensity (fun s ↦ ENNReal.ofReal (fg i s)))).toReal
  have hterm : ∀ i, localValue μ G S eta f fg i
      (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
      -2 * Real.log 2 + j i := fun i ↦
    localValue_optimal_eq_neg_two_log_two_add_two_jensenShannonDiv μ G S eta f fg i
      (hfb_meas i) (hfg_meas i) (hfb_pos i) (hfg_pos i) (hfb_int i) (hfg_int i)
      (hfb_one i) (hfg_one i)
  have htot : totalUtility μ G S eta f fg
      (fun i s ↦ optimalDiscriminator (mixtureDist G S eta f fg i s) (fg i s)) =
      -2 * (Fintype.card ι : ℝ) * Real.log 2 + ∑ i : ι, j i := by
    rw [totalUtility_def]; simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [htot, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (by norm_num) ENNReal.toReal_nonneg]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · rw [← localValue_optimal_eq_neg_two_log_two_iff_ae_eq μ G S eta f fg i
      (hfb_meas i) (hfg_meas i) (hfb_pos i) (hfg_pos i) (hfb_int i) (hfg_int i)
      (hfb_one i) (hfg_one i), hterm i]
    have hi := h i (Finset.mem_univ i); dsimp only [j]; rw [hi, add_zero]
  · have hi := (localValue_optimal_eq_neg_two_log_two_iff_ae_eq μ G S eta f fg i
      (hfb_meas i) (hfg_meas i) (hfb_pos i) (hfg_pos i) (hfb_int i) (hfg_int i)
      (hfb_one i) (hfg_one i)).mpr (h i)
    rw [hterm i] at hi; dsimp only [j] at hi; linarith

end MinMaxGameAndJSD

/-! ### Section IV-B: Function-Space Zero-Sum Nash Equilibria -/

section NashEquilibria

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

/-- **Local UAV zero-sum GAN Nash equilibrium (`GameTheory.IsNashEquilibriumOn`)**:
for a fixed positive probability density `fb`, in the function-space zero-sum game between
discriminator $D : \Omega \to (0, 1)$ and generator density $g$, $(\mathrm{const}\ (1/2), f^b)$ is
a Nash equilibrium. -/
theorem isNashEquilibriumOn_localGANGame (μ : Measure Ω) {fb : Ω → ℝ}
    (hfb_pos : ∀ s, 0 < fb s) (hfb_int : Integrable fb μ) (hfb_one : ∫ s, fb s ∂μ = 1) :
    GameTheory.IsNashEquilibriumOn
      (X := fun _ : Fin 2 ↦ Ω → ℝ)
      (fun p ↦
        if p = 0 then
          {D : Ω → ℝ | (∀ s, 0 < D s ∧ D s < 1) ∧
            Integrable (fun s ↦ fb s * Real.log (D s)) μ ∧
            Integrable (fun s ↦ fb s * Real.log (1 - D s)) μ}
        else
          {g : Ω → ℝ | (∀ s, 0 < g s) ∧ Integrable g μ ∧ ∫ s, g s ∂μ = 1})
      (fun p x ↦
        if p = 0 then ∫ s, ganIntegrand (fb s) (x 1 s) (x 0 s) ∂μ
        else -(∫ s, ganIntegrand (fb s) (x 1 s) (x 0 s) ∂μ))
      (fun p ↦ if p = 0 then (fun _ ↦ 1 / 2) else fb) := by
  set xStar : Fin 2 → Ω → ℝ := fun p ↦ if p = 0 then (fun _ ↦ 1 / 2) else fb
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩
  · fin_cases p <;> dsimp [xStar]
    · exact ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩, hfb_int.mul_const _, hfb_int.mul_const _⟩
    · exact ⟨hfb_pos, hfb_int, hfb_one⟩
  · fin_cases p <;> dsimp [xStar] at hy ⊢
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      refine integral_mono (hy.2.1.add hy.2.2) (integrable_ganIntegrand_half hfb_int hfb_int)
        fun s ↦ ?_
      rw [((optimalDiscriminator_eq_half_iff (hfb_pos s) (hfb_pos s)).mpr rfl).symm]
      exact ganIntegrand_le_optimal (hfb_pos s) (hfb_pos s) (hy.1 s).1 (hy.1 s).2
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      simp only [Fin.isValue, ↓reduceIte]
      have hval : ∀ g : Ω → ℝ, Integrable g μ → (∫ s, g s ∂μ = 1) →
          ∫ s, ganIntegrand (fb s) (g s) (1 / 2) ∂μ = -2 * Real.log 2 := fun g hg_i hg_1 ↦ by
        simp_rw [ganIntegrand_half]
        rw [integral_const_mul, integral_add hfb_int hg_i, hfb_one, hg_1]; ring
      rw [hval y hy.2.1 hy.2.2, hval fb hfb_int hfb_one]

/-- **Network-wide distributed GAN two-team zero-sum Nash equilibrium (Eqs. (5)–(6))**:
given any positive probability-density fixed point $f^{g*}_i = f^b_i$, $((1/2)_i, f^{g*})$ is a
`GameTheory.IsNashEquilibriumOn` for the zero-sum network utility game $(V, -V)$. -/
theorem isNashEquilibriumOn_distributedGANGame (μ : Measure Ω) (G : Digraph ι)
    {S : ι → ℝ} {eta : ℝ} (hS : ∀ k, 0 < S k) (heta : 0 < eta) {f fgStar : ι → Ω → ℝ}
    (hf_int : ∀ i, Integrable (f i) μ) (hf_one : ∀ i, ∫ s, f i s ∂μ = 1)
    (hfgStar_pos : ∀ i s, 0 < fgStar i s) (hfgStar_int : ∀ i, Integrable (fgStar i) μ)
    (hfgStar_one : ∀ i, ∫ s, fgStar i s ∂μ = 1)
    (hfp : ∀ i s, fgStar i s = mixtureDist G S eta f fgStar i s) :
    GameTheory.IsNashEquilibriumOn
      (X := fun _ : Fin 2 ↦ ι → Ω → ℝ)
      (fun p ↦
        if p = 0 then
          {D : ι → Ω → ℝ | ∀ i, (∀ s, 0 < D i s ∧ D i s < 1) ∧
            Integrable (fun s ↦ ganIntegrand (fgStar i s) (fgStar i s) (D i s)) μ}
        else
          {fg : ι → Ω → ℝ | ∀ i, (∀ s, 0 < fg i s) ∧ Integrable (fg i) μ ∧
            ∫ s, fg i s ∂μ = 1})
      (fun p x ↦
        if p = 0 then totalUtility μ G S eta f (x 1) (x 0)
        else -totalUtility μ G S eta f (x 1) (x 0))
      (fun p ↦ if p = 0 then (fun _ _ ↦ 1 / 2) else fgStar) := by
  set xStar : Fin 2 → ι → Ω → ℝ := fun p ↦ if p = 0 then (fun _ _ ↦ 1 / 2) else fgStar
  rw [GameTheory.isNashEquilibriumOn_iff]
  refine ⟨fun p ↦ ?_, fun p y hy ↦ ?_⟩
  · fin_cases p <;> dsimp [xStar]
    · exact fun i ↦ ⟨fun _ ↦ ⟨by norm_num, by norm_num⟩,
        integrable_ganIntegrand_half (hfgStar_int i) (hfgStar_int i)⟩
    · exact fun i ↦ ⟨hfgStar_pos i, hfgStar_int i, hfgStar_one i⟩
  · fin_cases p <;> dsimp [xStar] at hy ⊢
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [totalUtility_def, totalUtility_def]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [localValue_def, localValue_def]; simp_rw [fun s ↦ (hfp i s).symm]
      refine integral_mono (hy i).2
        (integrable_ganIntegrand_half (hfgStar_int i) (hfgStar_int i)) fun s ↦ ?_
      rw [((optimalDiscriminator_eq_half_iff (hfgStar_pos i s) (hfgStar_pos i s)).mpr rfl).symm]
      exact ganIntegrand_le_optimal (hfgStar_pos i s) (hfgStar_pos i s)
        ((hy i).1 s).1 ((hy i).1 s).2
    · rw [Function.update_self, Function.update_of_ne (by decide)]
      simp only [Fin.isValue, ↓reduceIte]
      have hval : ∀ fg : ι → Ω → ℝ, (∀ i, Integrable (fg i) μ) → (∀ i, ∫ s, fg i s ∂μ = 1) →
          totalUtility μ G S eta f fg (fun _ _ ↦ 1 / 2) =
            ∑ _i : ι, (-2 * Real.log 2) := fun fg hfg_i hfg_1 ↦ by
        rw [totalUtility_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [localValue_def]; simp_rw [ganIntegrand_half]
        rw [integral_const_mul,
          integral_add (integrable_mixtureDist μ G S eta i (hf_int i) (fun j _ ↦ hfg_i j))
            (hfg_i i),
          integral_mixtureDist_eq_one μ G hS heta i (hf_int i) (fun j _ ↦ hfg_i j)
            (hf_one i) (fun j _ ↦ hfg_1 j),
          hfg_1 i]
        ring
      rw [hval y (fun i ↦ (hy i).2.1) (fun i ↦ (hy i).2.2), hval fgStar hfgStar_int hfgStar_one]

end NashEquilibria

/-! ### Non-Vacuity Witness on a Concrete Two-UAV Network -/

section NonVacuityWitness

/-- **Joint non-vacuity witness**: on `Bool` with counting measure and a heterogeneous two-UAV
directed ring (`0 ↔ 1`, $f_0 \ne f_1$), `localValueExpectation_eq_localValue`,
`localValue_optimal_eq_neg_two_log_two_add_two_jensenShannonDiv`, and
`isNashEquilibriumOn_distributedGANGame` hold simultaneously. -/
theorem exists_distributedGAN_witness :
    ∃ (G : Digraph (Fin 2)) (S : Fin 2 → ℝ) (eta : ℝ) (f fgStar : Fin 2 → Bool → ℝ)
      (μb νz : Measure Bool) (Gi : Bool → Bool) (Di : Bool → ℝ),
      f 0 ≠ f 1 ∧
      localValueExpectation μb νz Gi Di = localValue Measure.count G S eta f fgStar 0 Di ∧
      localValue Measure.count G S eta f fgStar 0
          (fun s ↦ optimalDiscriminator (mixtureDist G S eta f fgStar 0 s) (fgStar 0 s)) =
        -2 * Real.log 2 +
          2 * (InformationTheory.jensenShannonDiv
            (Measure.count.withDensity
              (fun s ↦ ENNReal.ofReal (mixtureDist G S eta f fgStar 0 s)))
            (Measure.count.withDensity (fun s ↦ ENNReal.ofReal (fgStar 0 s)))).toReal ∧
      GameTheory.IsNashEquilibriumOn
        (X := fun _ : Fin 2 ↦ Fin 2 → Bool → ℝ)
        (fun p ↦
          if p = 0 then
            {D : Fin 2 → Bool → ℝ | ∀ i, (∀ s, 0 < D i s ∧ D i s < 1) ∧
              Integrable (fun s ↦ ganIntegrand (fgStar i s) (fgStar i s) (D i s)) Measure.count}
          else
            {fg : Fin 2 → Bool → ℝ | ∀ i, (∀ s, 0 < fg i s) ∧
              Integrable (fg i) Measure.count ∧ ∫ s, fg i s ∂Measure.count = 1})
        (fun p x ↦
          if p = 0 then totalUtility Measure.count G S eta f (x 1) (x 0)
          else -totalUtility Measure.count G S eta f (x 1) (x 0))
        (fun p ↦ if p = 0 then (fun _ _ ↦ 1 / 2) else fgStar) := by
  let G : Digraph (Fin 2) := { Adj := fun j i ↦ j ≠ i }
  let S : Fin 2 → ℝ := fun _ ↦ 1
  let f : Fin 2 → Bool → ℝ := fun i b ↦
    if i = 0 then (if b then 3 / 4 else 1 / 4) else (if b then 1 / 4 else 3 / 4)
  let fgStar : Fin 2 → Bool → ℝ := fun i b ↦
    if i = 0 then (if b then 7 / 12 else 5 / 12) else (if b then 5 / 12 else 7 / 12)
  let μb : Measure Bool :=
    Measure.count.withDensity (fun s ↦ ENNReal.ofReal (mixtureDist G S 1 f fgStar 0 s))
  let νz : Measure Bool := Measure.count.withDensity (fun s ↦ ENNReal.ofReal (fgStar 0 s))
  have hN0 : inNeighbors G 0 = {1} := by
    ext j; simp only [Fin.isValue, mem_inNeighbors_iff, mem_singleton]; fin_cases j <;> decide
  have hN1 : inNeighbors G 1 = {0} := by
    ext j; simp only [Fin.isValue, mem_inNeighbors_iff, mem_singleton]; fin_cases j <;> decide
  have hfp : ∀ i s, fgStar i s = mixtureDist G S 1 f fgStar i s := fun i s ↦ by
    fin_cases i <;> dsimp
    · rw [mixtureDist_singleton_inNeighbor_eta_one G one_ne_zero f fgStar hN0 s]
      cases s <;> norm_num [f, fgStar]
    · rw [mixtureDist_singleton_inNeighbor_eta_one G one_ne_zero f fgStar hN1 s]
      cases s <;> norm_num [f, fgStar]
  have hf_int : ∀ i, Integrable (f i) Measure.count := fun _ ↦ Integrable.of_finite
  have hfgStar_int : ∀ i, Integrable (fgStar i) Measure.count := fun _ ↦ Integrable.of_finite
  have hfgStar_pos : ∀ i s, 0 < fgStar i s := fun i s ↦ by
    fin_cases i <;> cases s <;> norm_num [fgStar]
  have hf_one : ∀ i, ∫ s, f i s ∂Measure.count = 1 := fun i ↦ by
    rw [MeasureTheory.integral_count]; fin_cases i <;> norm_num [f]
  have hfgStar_one : ∀ i, ∫ s, fgStar i s ∂Measure.count = 1 := fun i ↦ by
    rw [MeasureTheory.integral_count]; fin_cases i <;> norm_num [fgStar]
  have hfb0_eq : mixtureDist G S 1 f fgStar 0 = fgStar 0 := funext fun s ↦ (hfp 0 s).symm
  refine ⟨G, S, 1, f, fgStar, μb, νz, id, fun _ ↦ 1 / 2, ?_, ?_, ?_, ?_⟩
  · intro h; have htrue := congr_fun h true; norm_num [f] at htrue
  · exact localValueExpectation_eq_localValue Measure.count G S 1 f fgStar 0 μb νz id
      (fun _ ↦ 1 / 2) rfl (by simp [νz]) aemeasurable_id
      Measurable.of_discrete.aestronglyMeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable
      (fun s ↦ by rw [hfb0_eq]; exact (hfgStar_pos 0 s).le)
      (fun s ↦ (hfgStar_pos 0 s).le) Integrable.of_finite Integrable.of_finite
  · exact localValue_optimal_eq_neg_two_log_two_add_two_jensenShannonDiv Measure.count G S 1
      f fgStar 0 Measurable.of_discrete Measurable.of_discrete
      (fun s ↦ by rw [hfb0_eq]; exact hfgStar_pos 0 s) (hfgStar_pos 0)
      (by rw [hfb0_eq]; exact hfgStar_int 0) (hfgStar_int 0)
      (by rw [hfb0_eq]; exact hfgStar_one 0) (hfgStar_one 0)
  · exact isNashEquilibriumOn_distributedGANGame Measure.count G (fun _ ↦ one_pos) one_pos
      hf_int hf_one hfgStar_pos hfgStar_int hfgStar_one hfp

end NonVacuityWitness

end Papers.arxiv_2102_10836
