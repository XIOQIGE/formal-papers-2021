module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai
   Hoang, Pham Tran Vu, Eryk Dutkiewicz, "Enabling Large-Scale Federated Learning over Wireless
   Edge Networks", arXiv:2109.10489 (v1), https://arxiv.org/abs/2109.10489. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Papers.arxiv_2109_10489.LatencyReduction

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Rounding Algorithm and Approximation Bound (`arXiv:2109.10489v1`, Section 5)

Formalizes Algorithm 1 and Theorem 2 (`camera_proof.tex`,
lines 499--528) of Thinh Quang Dinh, Diep N. Nguyen, Dinh Thai Hoang, Pham Tran Vu, and Eryk
Dutkiewicz, *"Enabling Large-Scale Federated Learning over Wireless Edge Networks"*
(`arXiv:2109.10489v1`):

- **Row-wise independent categorical rounding (Algorithm 1)**: given a fractional association
  matrix $\mathbf{A}^\dagger \in [0, 1]^{K \times M}$ with row sums $1$, `rowCatMeasure A_dag k`
  defines the discrete categorical distribution on `Fin M` assigning mass $a^\dagger_{km}$ to edge
  node $m$, and `algRoundingMeasure A_dag` forms the independent product measure on assignments
  $\omega : \mathrm{Fin}\ K \to \mathrm{Fin}\ M$. Each sample produces a binary association matrix
  `algAssocMatrix ω` and equal-rate allocation `algRateMatrix net ω` feasible for $\mathscr{P}_1$,
  recovering $\mathbf{A}^\dagger$ with probability $1$ whenever $\mathbf{A}^\dagger$ is already
  binary (`algRoundingMeasure_eq_of_isAssocMatrix`).
- **Single-edge multiplicative Chernoff tail bound**: under normalized single-user fronthaul
  latency $D / B^{\mathrm{fr}}_m \le 1$, the realized fronthaul latency at edge node $m$ exceeds
  $2 y^\dagger + 2 \ln K$ with probability at most $1 / K$.
- **Theorem 2 (`theorem2_randomized_rounding_approx`)**: combining the single-edge Chernoff bound
  with a union bound over all $M$ edge nodes and the backhaul bound $D / B^{\mathrm{bk}}_m \le
  y^\dagger$, Algorithm 1 achieves total uplink aggregation latency at most
  $(2 \ln K / y^\dagger + 3) y^\dagger \le (2 \ln K / y^\dagger + 3) \mathrm{OPT}(\mathscr{P}_2)$
  with probability at least $1 - M / K$.

## Main declarations

- `Papers.arxiv_2109_10489.rowCatMeasure`, `Papers.arxiv_2109_10489.algRoundingMeasure`:
  row-wise categorical distributions and product probability space for Algorithm 1.
- `Papers.arxiv_2109_10489.algAssocMatrix`, `Papers.arxiv_2109_10489.algRateMatrix`,
  `Papers.arxiv_2109_10489.algOutput_isFeasibleP1`,
  `Papers.arxiv_2109_10489.algRoundingMeasure_eq_of_isAssocMatrix`: Algorithm 1 output
  matrices and exact preservation of binary LP solutions.
- `Papers.arxiv_2109_10489.theorem2_randomized_rounding_approx`: Theorem 2 high-probability
  approximation guarantee for Algorithm 1.

## Source correspondence

- Section 5, Algorithm 1 (`\label{algorithm:heu_per_plan}`, `camera_proof.tex`, lines 499--521):
  `rowCatMeasure`, `algRoundingMeasure`, `algAssocMatrix`, `algRateMatrix`,
  `algRoundingMeasure_eq_of_isAssocMatrix`.
- Section 5, Theorem 2 (`camera_proof.tex`, lines 522--528): `theorem2_randomized_rounding_approx`.

## Formalization Notes

- Theorem 2 (`camera_proof.tex`, lines 522--525) omits the unit-step normalization
  $D / B^{\mathrm{fr}}_m \le 1$ (needed for $[0, 1]$-bounded multiplicative Chernoff bounds with
  unscaled additive term $2 \ln K$) and the backhaul scale condition $D / B^{\mathrm{bk}}_m \le
  y^\dagger$ (needed so realized backhaul latency $D / B^{\mathrm{bk}}_m$ does not jump
  discontinuously above $y^\dagger$ when $\sum_k a^\dagger_{km} < 1$); both hypotheses are stated
  explicitly in `theorem2_randomized_rounding_approx` (see `README.md#formalization-notes` and
  `BenchmarksAndErrata.lean` for counterexamples when omitted).
-/

public section

namespace Papers.arxiv_2109_10489

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Algorithm 1: Independent Row-Wise Categorical Randomized Rounding -/

section Algorithm1

/-- Categorical probability measure on `Fin M` for user `k` induced by row `k` of a fractional
association matrix `A_dag`, placing mass `ENNReal.ofReal (A_dag k m)` on each edge node `m`. -/
noncomputable def rowCatMeasure {K M : ℕ} (A_dag : Matrix (Fin K) (Fin M) ℝ) (k : Fin K) :
    Measure (Fin M) :=
  Measure.sum fun m : Fin M ↦ ENNReal.ofReal (A_dag k m) • Measure.dirac m

/-- Definitional unfolding of `rowCatMeasure`. -/
lemma rowCatMeasure_def {K M : ℕ} (A_dag : Matrix (Fin K) (Fin M) ℝ) (k : Fin K) :
    rowCatMeasure A_dag k =
      Measure.sum fun m : Fin M ↦ ENNReal.ofReal (A_dag k m) • Measure.dirac m := by
  rfl

/-- Singleton measure of `{m}` under `rowCatMeasure A_dag k`. -/
lemma rowCatMeasure_singleton {K M : ℕ} (A_dag : Matrix (Fin K) (Fin M) ℝ)
    (k : Fin K) (m : Fin M) :
    rowCatMeasure A_dag k {m} = ENNReal.ofReal (A_dag k m) := by
  rw [rowCatMeasure_def, Measure.sum_apply _ (measurableSet_singleton m), tsum_fintype]
  have hsingle : ∀ j : Fin M,
      (ENNReal.ofReal (A_dag k j) • Measure.dirac j) {m} =
        if j = m then ENNReal.ofReal (A_dag k m) else 0 := by
    intro j
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton m)]
    by_cases hjm : j = m
    · subst hjm
      simp
    · simp [hjm]
  simp_rw [hsingle]
  simp

/-- Singleton real measure of `{m}` under `rowCatMeasure A_dag k` when `0 ≤ A_dag k m`. -/
lemma rowCatMeasure_real_singleton {K M : ℕ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hnonneg : ∀ k m, 0 ≤ A_dag k m) (k : Fin K) (m : Fin M) :
    (rowCatMeasure A_dag k).real {m} = A_dag k m := by
  rw [measureReal_def, rowCatMeasure_singleton, ENNReal.toReal_ofReal (hnonneg k m)]

/-- When `A_dag` is a valid fractional association matrix, `rowCatMeasure A_dag k` is a
probability measure for every user `k`. -/
lemma isProbabilityMeasure_rowCatMeasure {K M : ℕ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsFractionalAssocMatrix A_dag) (k : Fin K) :
    IsProbabilityMeasure (rowCatMeasure A_dag k) := by
  have hA1 := (isFractionalAssocMatrix_iff A_dag).mp hA
  refine ⟨?_⟩
  have huniv : (Set.univ : Set (Fin M)) = ⋃ m : Fin M, ({m} : Set (Fin M)) := by
    ext x
    simp
  rw [huniv, measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
    (fun m ↦ measurableSet_singleton m), tsum_fintype]
  simp_rw [rowCatMeasure_singleton]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ (hA1.1 k m).1), hA1.2 k, ENNReal.ofReal_one]

/-- Product probability measure on `Fin K → Fin M` implementing the independent row-wise
randomized rounding step of Algorithm 1. -/
noncomputable def algRoundingMeasure {K M : ℕ} (A_dag : Matrix (Fin K) (Fin M) ℝ) :
    Measure (Fin K → Fin M) :=
  Measure.pi (rowCatMeasure A_dag)

/-- Definitional unfolding of `algRoundingMeasure`. -/
lemma algRoundingMeasure_def {K M : ℕ} (A_dag : Matrix (Fin K) (Fin M) ℝ) :
    algRoundingMeasure A_dag = Measure.pi (rowCatMeasure A_dag) := by
  rfl

/-- `algRoundingMeasure A_dag` is a probability measure whenever `IsFractionalAssocMatrix A_dag`. -/
lemma isProbabilityMeasure_algRoundingMeasure {K M : ℕ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsFractionalAssocMatrix A_dag) :
    IsProbabilityMeasure (algRoundingMeasure A_dag) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag k) :=
    isProbabilityMeasure_rowCatMeasure hA
  rw [algRoundingMeasure_def]
  infer_instance

/-- Binary association matrix `A^{(Alg)}` produced by Algorithm 1 from sampled assignment `ω`. -/
def algAssocMatrix {K M : ℕ} (ω : Fin K → Fin M) : Matrix (Fin K) (Fin M) ℝ :=
  assocMatrixOfAssign ω

/-- Definitional unfolding of `algAssocMatrix`. -/
lemma algAssocMatrix_def {K M : ℕ} (ω : Fin K → Fin M) :
    algAssocMatrix ω = assocMatrixOfAssign ω := by
  rfl

/-- Equal-rate fronthaul allocation `R^{(Alg)}` produced by Algorithm 1 from sampled assignment `ω`.
-/
noncomputable def algRateMatrix {K M : ℕ} (net : EdgeFLNetwork M) (ω : Fin K → Fin M) :
    Matrix (Fin K) (Fin M) ℝ :=
  equalRateAlloc net (algAssocMatrix ω)

/-- Definitional unfolding of `algRateMatrix`. -/
lemma algRateMatrix_def {K M : ℕ} (net : EdgeFLNetwork M) (ω : Fin K → Fin M) :
    algRateMatrix net ω = equalRateAlloc net (algAssocMatrix ω) := by
  rfl

/-- Every rounded output `(algAssocMatrix ω, algRateMatrix net ω)` is feasible for `P_1` with
positive associated rates. -/
lemma algOutput_isFeasibleP1 {K M : ℕ} (net : EdgeFLNetwork M) (ω : Fin K → Fin M) :
    IsFeasibleP1 net (algAssocMatrix ω) (algRateMatrix net ω) ∧
      HasPositiveAssocRates (algAssocMatrix ω) (algRateMatrix net ω) :=
  isFeasibleP1_equalRateAlloc net (isAssocMatrix_assocMatrixOfAssign ω)

/-- Under Algorithm 1's independent row-wise rounding of a fractional association matrix `A_dag`,
the marginal probability that user `k` is assigned to edge node `m` equals `A_dag k m`. -/
lemma algRoundingMeasure_real_entry_eq {K M : ℕ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hA : IsFractionalAssocMatrix A_dag) (k : Fin K) (m : Fin M) :
    (algRoundingMeasure A_dag).real {ω | algAssocMatrix ω k m = 1} = A_dag k m := by
  have : ∀ j : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag j) :=
    isProbabilityMeasure_rowCatMeasure hA
  have hset : ({ω : Fin K → Fin M | algAssocMatrix ω k m = 1}) = (fun ω ↦ ω k) ⁻¹' {m} := by
    ext ω
    simp [algAssocMatrix_def, assocMatrixOfAssign_apply]
  have hnonneg : ∀ j l, 0 ≤ A_dag j l :=
    fun j l ↦ ((isFractionalAssocMatrix_iff A_dag).mp hA).1 j l |>.1
  rw [hset, measureReal_def, algRoundingMeasure_def,
    (measurePreserving_eval (rowCatMeasure A_dag) k).measure_preimage
      (measurableSet_singleton m).nullMeasurableSet,
    ← measureReal_def, rowCatMeasure_real_singleton hnonneg]

/-- If `A_dag` is already binary (`IsAssocMatrix A_dag`), Algorithm 1 recovers `A_dag` with
probability `1`. -/
theorem algRoundingMeasure_eq_of_isAssocMatrix {K M : ℕ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hBin : IsAssocMatrix A_dag) :
    (algRoundingMeasure A_dag).real {ω | algAssocMatrix ω = A_dag} = 1 := by
  have hFrac : IsFractionalAssocMatrix A_dag := isFractionalAssocMatrix_of_isAssocMatrix hBin
  have : ∀ k : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag k) :=
    isProbabilityMeasure_rowCatMeasure hFrac
  have : IsProbabilityMeasure (algRoundingMeasure A_dag) :=
    isProbabilityMeasure_algRoundingMeasure hFrac
  let a₀ : Fin K → Fin M := assignOfAssocMatrix A_dag hBin
  have ha₀_eq : algAssocMatrix a₀ = A_dag := by
    ext k m
    rw [algAssocMatrix_def, assocMatrixOfAssign_apply]
    by_cases hkm : a₀ k = m
    · simp only [hkm, ↓reduceIte]
      exact ((mem_assocUsers_iff A_dag m k).mp
        ((assignOfAssocMatrix_eq_iff A_dag hBin k m).mp hkm)).symm
    · simp only [hkm, ↓reduceIte]
      have hnot1 : A_dag k m ≠ 1 := fun h1 ↦
        hkm ((assignOfAssocMatrix_eq_iff A_dag hBin k m).mpr
          ((mem_assocUsers_iff A_dag m k).mpr h1))
      exact (((isAssocMatrix_iff A_dag).mp hBin).1 k m).resolve_right hnot1 |>.symm
  have hsub : ({a₀} : Set (Fin K → Fin M)) ⊆ {ω | algAssocMatrix ω = A_dag} := by
    intro ω hω
    rw [Set.mem_singleton_iff] at hω
    subst hω
    exact ha₀_eq
  have h1 : (algRoundingMeasure A_dag).real {a₀} = 1 := by
    have hpi : ({a₀} : Set (Fin K → Fin M)) =
        Set.univ.pi fun k : Fin K ↦ ({a₀ k} : Set (Fin M)) := by
      ext ω
      simp [funext_iff]
    rw [measureReal_def, algRoundingMeasure_def, hpi, Measure.pi_pi]
    have hprod : ∏ k : Fin K, rowCatMeasure A_dag k {a₀ k} = 1 := by
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [rowCatMeasure_singleton]
      have h1k : A_dag k (a₀ k) = 1 :=
        (mem_assocUsers_iff A_dag (a₀ k) k).mp (mem_assocUsers_assignOfAssocMatrix A_dag hBin k)
      rw [h1k, ENNReal.ofReal_one]
    rw [hprod, ENNReal.toReal_one]
  exact le_antisymm measureReal_le_one (h1 ▸ measureReal_mono hsub)

end Algorithm1

/-! ### Chernoff Concentration and Theorem 2 Approximation Guarantee -/

section Theorem2

/-- Fronthaul latency contribution `(D / B^{fr}_m) * 1_{ω k = m}` of user `k` to edge node `m`
under randomized rounding. -/
private noncomputable def edgeFronthaulRV {K M : ℕ} (net : EdgeFLNetwork M) (m : Fin M)
    (k : Fin K) (ω : Fin K → Fin M) : ℝ :=
  if ω k = m then net.modelSize / net.fronthaulCap m else 0

/-- Definitional unfolding of `edgeFronthaulRV`. -/
private lemma edgeFronthaulRV_def {K M : ℕ} (net : EdgeFLNetwork M) (m : Fin M)
    (k : Fin K) (ω : Fin K → Fin M) :
    edgeFronthaulRV net m k ω =
      if ω k = m then net.modelSize / net.fronthaulCap m else 0 := by
  rfl

/-- Sum of `edgeFronthaulRV net m k ω` over `k` equals the realized fronthaul latency at edge
node `m` under `(algAssocMatrix ω, algRateMatrix net ω)`. -/
private lemma sum_edgeFronthaulRV_eq {K M : ℕ} (net : EdgeFLNetwork M) (m : Fin M)
    (ω : Fin K → Fin M) :
    (∑ k : Fin K, edgeFronthaulRV net m k ω) =
      net.modelSize * ((assocUsers (algAssocMatrix ω) m).card : ℝ) / net.fronthaulCap m := by
  classical
  have hfilter : assocUsers (algAssocMatrix ω) m =
      Finset.univ.filter fun k : Fin K ↦ ω k = m := by
    rw [algAssocMatrix_def, assocUsers_assocMatrixOfAssign]
  rw [hfilter, Finset.card_filter, Nat.cast_sum]
  have hterm : ∀ k : Fin K,
      edgeFronthaulRV net m k ω =
        net.modelSize * ((if ω k = m then 1 else 0 : ℕ) : ℝ) / net.fronthaulCap m := by
    intro k
    rw [edgeFronthaulRV_def]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]

/-- When `D / B^{fr}_m ≤ 1`, every `edgeFronthaulRV net m k ω` lies in `[0, 1]`. -/
private lemma edgeFronthaulRV_mem_Icc {K M : ℕ} (net : EdgeFLNetwork M) {m : Fin M}
    (hstep : net.modelSize / net.fronthaulCap m ≤ 1) (k : Fin K) (ω : Fin K → Fin M) :
    edgeFronthaulRV net m k ω ∈ Set.Icc (0 : ℝ) 1 := by
  rw [edgeFronthaulRV_def]
  split_ifs
  · exact ⟨div_nonneg net.modelSize_pos.le (net.fronthaulCap_pos m).le, hstep⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- Mutual independence of `(edgeFronthaulRV net m k)_{k}` under `algRoundingMeasure A_dag`. -/
private lemma iIndepFun_edgeFronthaulRV {K M : ℕ} (net : EdgeFLNetwork M)
    {A_dag : Matrix (Fin K) (Fin M) ℝ} (hA : IsFractionalAssocMatrix A_dag) (m : Fin M) :
    iIndepFun (edgeFronthaulRV net m) (algRoundingMeasure A_dag) := by
  have : ∀ k : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag k) :=
    isProbabilityMeasure_rowCatMeasure hA
  rw [algRoundingMeasure_def]
  have hbase : iIndepFun (fun (k : Fin K) (ω : Fin K → Fin M) ↦ ω k)
      (Measure.pi (rowCatMeasure A_dag)) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  exact hbase.comp (fun _ x ↦ if x = m then net.modelSize / net.fronthaulCap m else 0)
    fun _ ↦ Measurable.of_discrete

/-- Expectation of `edgeFronthaulRV net m k` under `algRoundingMeasure A_dag`. -/
private lemma integral_edgeFronthaulRV {K M : ℕ} (net : EdgeFLNetwork M)
    {A_dag : Matrix (Fin K) (Fin M) ℝ} (hA : IsFractionalAssocMatrix A_dag)
    (m : Fin M) (k : Fin K) :
    ∫ ω, edgeFronthaulRV net m k ω ∂(algRoundingMeasure A_dag) =
      (net.modelSize / net.fronthaulCap m) * A_dag k m := by
  have : ∀ j : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag j) :=
    isProbabilityMeasure_rowCatMeasure hA
  have hlaw : HasLaw (fun ω : Fin K → Fin M ↦ ω k) (rowCatMeasure A_dag k)
      (algRoundingMeasure A_dag) := by
    rw [algRoundingMeasure_def]
    exact (measurePreserving_eval (rowCatMeasure A_dag) k).hasLaw
  have hcomp : ∫ ω, (fun x : Fin M ↦
      if x = m then net.modelSize / net.fronthaulCap m else 0) (ω k)
      ∂(algRoundingMeasure A_dag) =
      ∫ x : Fin M, (if x = m then net.modelSize / net.fronthaulCap m else 0)
        ∂(rowCatMeasure A_dag k) :=
    hlaw.integral_comp (f := fun x : Fin M ↦
      if x = m then net.modelSize / net.fronthaulCap m else 0)
      Measurable.of_discrete.aestronglyMeasurable
  change ∫ ω, (fun x : Fin M ↦
      if x = m then net.modelSize / net.fronthaulCap m else 0) (ω k)
      ∂(algRoundingMeasure A_dag) = _
  rw [hcomp, integral_fintype Integrable.of_finite]
  have hnonneg : ∀ j l, 0 ≤ A_dag j l :=
    fun j l ↦ ((isFractionalAssocMatrix_iff A_dag).mp hA).1 j l |>.1
  have hterm : ∀ x : Fin M,
      (rowCatMeasure A_dag k).real {x} •
        (if x = m then net.modelSize / net.fronthaulCap m else 0) =
      if x = m then (net.modelSize / net.fronthaulCap m) * A_dag k m else 0 := by
    intro x
    by_cases hxm : x = m
    · subst hxm
      simp only [↓reduceIte, rowCatMeasure_real_singleton hnonneg, smul_eq_mul, mul_comm]
    · simp only [hxm, ↓reduceIte, smul_zero]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Single-edge multiplicative Chernoff tail bound**: for `2 ≤ K`, normalized single-user
fronthaul latency `D / B^{fr}_m ≤ 1`, and expected fronthaul load
`D * (∑ k, A^†_{km}) / B^{fr}_m ≤ y^†`, the realized fronthaul latency at edge node `m` exceeds
`2 * y^† + 2 * ln K` with probability at most `1 / K`. -/
private lemma singleEdge_fronthaul_tail_le_inv_K {K M : ℕ} (net : EdgeFLNetwork M)
    {y_dag : ℝ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hK : 2 ≤ K) (hA : IsFractionalAssocMatrix A_dag) {m : Fin M}
    (hstep : net.modelSize / net.fronthaulCap m ≤ 1)
    (hmean : net.modelSize * (∑ k : Fin K, A_dag k m) / net.fronthaulCap m ≤ y_dag) :
    (algRoundingMeasure A_dag).real
        {ω | 2 * y_dag + 2 * Real.log K < ∑ k : Fin K, edgeFronthaulRV net m k ω} ≤
      1 / (K : ℝ) := by
  have : IsProbabilityMeasure (algRoundingMeasure A_dag) :=
    isProbabilityMeasure_algRoundingMeasure hA
  have hA1 := (isFractionalAssocMatrix_iff A_dag).mp hA
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hlog_pos : 0 < Real.log K := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  set μ_m : ℝ := ∑ k : Fin K, ∫ ω, edgeFronthaulRV net m k ω ∂(algRoundingMeasure A_dag)
  have hμ_eq : μ_m = net.modelSize * (∑ k : Fin K, A_dag k m) / net.fronthaulCap m := by
    simp_rw [μ_m, integral_edgeFronthaulRV net hA m, ← Finset.mul_sum]
    ring
  have hμ_nonneg : 0 ≤ μ_m := by
    rw [hμ_eq]
    have hsum_nn : 0 ≤ ∑ k : Fin K, A_dag k m := Finset.sum_nonneg fun k _ ↦ (hA1.1 k m).1
    have hD : 0 ≤ net.modelSize := net.modelSize_pos.le
    have hB : 0 ≤ net.fronthaulCap m := (net.fronthaulCap_pos m).le
    positivity
  have hμ_le : μ_m ≤ y_dag := hμ_eq ▸ hmean
  rcases hμ_nonneg.eq_or_lt with hμ0 | hμ_pos
  · have hcol0 : ∑ k : Fin K, A_dag k m = 0 := by
      have h1 : net.modelSize * (∑ k : Fin K, A_dag k m) / net.fronthaulCap m = 0 := by
        linarith [hμ_eq]
      have hD0 : net.modelSize ≠ 0 := ne_of_gt net.modelSize_pos
      have hB0 : net.fronthaulCap m ≠ 0 := ne_of_gt (net.fronthaulCap_pos m)
      have hmul0 : net.modelSize * (∑ k : Fin K, A_dag k m) = 0 :=
        (div_eq_zero_iff.mp h1).resolve_right hB0
      exact (mul_eq_zero.mp hmul0).resolve_left hD0
    have hk0 : ∀ k : Fin K, A_dag k m = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ (hA1.1 j m).1).mp hcol0 k (Finset.mem_univ k)
    have hae_zero : ∀ᵐ ω ∂(algRoundingMeasure A_dag),
        ∑ k : Fin K, edgeFronthaulRV net m k ω = 0 := by
      have hk_ae : ∀ k : Fin K, ∀ᵐ ω ∂(algRoundingMeasure A_dag), ω k ≠ m := by
        intro k
        have hnull : (algRoundingMeasure A_dag) {ω | ω k = m} = 0 := by
          have hpre : ({ω : Fin K → Fin M | ω k = m}) = (fun ω ↦ ω k) ⁻¹' {m} := by ext; simp
          rw [hpre, algRoundingMeasure_def]
          have : ∀ j : Fin K, IsProbabilityMeasure (rowCatMeasure A_dag j) :=
            isProbabilityMeasure_rowCatMeasure hA
          rw [(measurePreserving_eval (rowCatMeasure A_dag) k).measure_preimage
            (measurableSet_singleton m).nullMeasurableSet, rowCatMeasure_singleton, hk0 k,
            ENNReal.ofReal_zero]
        exact ae_iff.mpr (by simpa using hnull)
      filter_upwards [ae_all_iff.mpr hk_ae] with ω hω
      apply Finset.sum_eq_zero
      intro k _
      simp only [edgeFronthaulRV_def, hω k, ↓reduceIte]
    have hnull_tail : (algRoundingMeasure A_dag)
        {ω | 2 * y_dag + 2 * Real.log K < ∑ k : Fin K, edgeFronthaulRV net m k ω} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae_zero)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    rw [measureReal_def, hnull_tail, ENNReal.toReal_zero]
    positivity
  · set a : ℝ := 2 * Real.log K / μ_m
    set b : ℝ := Real.sqrt (4 * Real.log K / μ_m)
    set δ : ℝ := max a b
    have ha_pos : 0 < a := div_pos (by positivity) hμ_pos
    have hδ_pos : 0 < δ := lt_of_lt_of_le ha_pos (le_max_left a b)
    have hthresh : (1 + δ) * μ_m ≤ 2 * y_dag + 2 * Real.log K := by
      have ha_mul : (1 + a) * μ_m ≤ 2 * y_dag + 2 * Real.log K := by
        have h1 : a * μ_m = 2 * Real.log K := div_mul_cancel₀ _ (ne_of_gt hμ_pos)
        linarith
      have hb_mul : (1 + b) * μ_m ≤ 2 * y_dag + 2 * Real.log K := by
        have hsq : (Real.sqrt (Real.log K) - Real.sqrt μ_m) ^ 2 ≥ 0 := sq_nonneg _
        have hsq_exp : Real.sqrt (Real.log K) ^ 2 + Real.sqrt μ_m ^ 2 -
            2 * (Real.sqrt (Real.log K) * Real.sqrt μ_m) ≥ 0 := by linarith
        rw [Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hμ_pos.le] at hsq_exp
        have hbm : b * μ_m = 2 * (Real.sqrt (Real.log K) * Real.sqrt μ_m) := by
          have h4 : 4 * Real.log K / μ_m = (2 * Real.sqrt (Real.log K) / Real.sqrt μ_m) ^ 2 := by
            rw [div_pow, mul_pow, Real.sq_sqrt hlog_pos.le, Real.sq_sqrt hμ_pos.le]
            norm_num
          rw [show b = Real.sqrt (4 * Real.log K / μ_m) from rfl, h4,
            Real.sqrt_sq (by positivity)]
          have hμ_rt : μ_m = Real.sqrt μ_m * Real.sqrt μ_m := (Real.mul_self_sqrt hμ_pos.le).symm
          calc
            2 * Real.sqrt (Real.log K) / Real.sqrt μ_m * μ_m
              = 2 * Real.sqrt (Real.log K) / Real.sqrt μ_m * (Real.sqrt μ_m * Real.sqrt μ_m) := by
                  rw [← hμ_rt]
            _ = 2 * (Real.sqrt (Real.log K) * Real.sqrt μ_m) := by
                  field_simp [ne_of_gt (Real.sqrt_pos.mpr hμ_pos)]
        linarith
      rcases le_total a b with hab | hba
      · have hδb : δ = b := max_eq_right hab
        rwa [hδb]
      · have hδa : δ = a := max_eq_left hba
        rwa [hδa]
    have hsub : {ω | 2 * y_dag + 2 * Real.log K < ∑ k : Fin K, edgeFronthaulRV net m k ω} ⊆
        {ω | (1 + δ) * μ_m ≤ ∑ k : Fin K, edgeFronthaulRV net m k ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hrate : Real.log K ≤ μ_m * δ ^ 2 / (2 + 2 * δ / 3) := by
      have hden_pos : 0 < 2 + 2 * δ / 3 := by positivity
      rw [le_div_iff₀ hden_pos]
      have hden_le : 2 + 2 * δ / 3 ≤ 2 + δ := by linarith
      have h1 : Real.log K * (2 + 2 * δ / 3) ≤ Real.log K * (2 + δ) :=
        mul_le_mul_of_nonneg_left hden_le hlog_pos.le
      refine h1.trans ?_
      rcases le_or_gt δ 2 with hδ2 | hδ2
      · have hb_le : b ≤ δ := le_max_right a b
        have hb_sq : 4 * Real.log K / μ_m ≤ δ ^ 2 := by
          have h0 : 0 ≤ 4 * Real.log K / μ_m := by positivity
          calc
            4 * Real.log K / μ_m = b ^ 2 := (Real.sq_sqrt h0).symm
            _ ≤ δ ^ 2 := sq_le_sq.mpr (by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg hδ_pos.le]
              exact hb_le)
        have h4 : 4 * Real.log K ≤ δ ^ 2 * μ_m := (div_le_iff₀ hμ_pos).mp hb_sq
        nlinarith
      · have ha_le : a ≤ δ := le_max_left a b
        have ha_mul : 2 * Real.log K ≤ δ * μ_m := (div_le_iff₀ hμ_pos).mp ha_le
        nlinarith
    have hchernoff := (iIndepFun_edgeFronthaulRV net hA m).measureReal_sum_ge_one_add_mul_le_exp
      (s := Finset.univ) (δ := δ)
      (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
      (fun k _ ↦ Filter.Eventually.of_forall (edgeFronthaulRV_mem_Icc net hstep k))
      hδ_pos.le
    have hexp_le : Real.exp (-μ_m * δ ^ 2 / (2 + 2 * δ / 3)) ≤ 1 / (K : ℝ) := by
      have hneg : -μ_m * δ ^ 2 / (2 + 2 * δ / 3) ≤ -Real.log K := by
        have halg : -μ_m * δ ^ 2 / (2 + 2 * δ / 3) = -(μ_m * δ ^ 2 / (2 + 2 * δ / 3)) := by ring
        linarith
      calc
        Real.exp (-μ_m * δ ^ 2 / (2 + 2 * δ / 3)) ≤ Real.exp (-Real.log K) :=
          Real.exp_le_exp.mpr hneg
        _ = (Real.exp (Real.log K))⁻¹ := Real.exp_neg _
        _ = 1 / (K : ℝ) := by rw [Real.exp_log hKpos, one_div]
    exact (measureReal_mono hsub).trans (hchernoff.trans hexp_le)

/-- **Theorem 2 (Randomized Rounding Approximation Guarantee)**: Let `2 ≤ K` and let
`(y^†, γ^†, A^†)` be an optimal solution of the LP relaxation `P_4`. Suppose single-user fronthaul
latency is normalized (`D / B^{fr}_m ≤ 1`) and single-packet backhaul latency satisfies
`D / B^{bk}_m ≤ y^†` for every edge node `m`. Then with probability at least `1 - M / K`,
Algorithm 1 produces a feasible routing and rate allocation `(A^{(Alg)}, R^{(Alg)})` whose total
uplink aggregation latency satisfies
`T^u(A^{(Alg)}, R^{(Alg)}) ≤ (2 * ln K / y^† + 3) * y^† ≤ (2 * ln K / y^† + 3) * OPT(P_2)`. -/
theorem theorem2_randomized_rounding_approx {K M : ℕ} [NeZero M] (net : EdgeFLNetwork M)
    {y_dag : ℝ} {γ_dag : Fin M → ℝ} {A_dag : Matrix (Fin K) (Fin M) ℝ}
    (hK : 2 ≤ K)
    (hOpt4 : IsOptimalP4 net y_dag γ_dag A_dag)
    (hstep : ∀ m : Fin M, net.modelSize / net.fronthaulCap m ≤ 1)
    (hbk : ∀ m : Fin M, net.modelSize / net.backhaulCap m ≤ y_dag) :
    1 - (M : ℝ) / (K : ℝ) ≤
      (algRoundingMeasure A_dag).real
        {ω | IsFeasibleP1 net (algAssocMatrix ω) (algRateMatrix net ω) ∧
          totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
            (2 * Real.log K / y_dag + 3) * y_dag ∧
          ∀ A : Matrix (Fin K) (Fin M) ℝ, IsAssocMatrix A →
            totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
              (2 * Real.log K / y_dag + 3) * reducedTotalLatency net A} := by
  have hOpt := (isOptimalP4_iff net y_dag γ_dag A_dag).mp hOpt4
  have hFeas := (isFeasibleP4_iff net y_dag γ_dag A_dag).mp hOpt.1
  have : IsProbabilityMeasure (algRoundingMeasure A_dag) :=
    isProbabilityMeasure_algRoundingMeasure hFeas.1
  have hy_pos : 0 < y_dag := lt_of_lt_of_le
    (div_pos net.modelSize_pos (net.backhaulCap_pos 0)) (hbk 0)
  have hy_ne : y_dag ≠ 0 := ne_of_gt hy_pos
  have hlog_nonneg : 0 ≤ Real.log K :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ K))
  have hbound_pos : 0 ≤ (2 * Real.log K / y_dag + 3) * y_dag := by positivity
  let bad (m : Fin M) : Set (Fin K → Fin M) :=
    {ω | 2 * y_dag + 2 * Real.log K < ∑ k : Fin K, edgeFronthaulRV net m k ω}
  have hbad_meas : ∀ m : Fin M, MeasurableSet (bad m) := fun _ ↦
    measurableSet_lt measurable_const (Finset.measurable_sum _ fun _ _ ↦ Measurable.of_discrete)
  have hbad_prob : ∀ m : Fin M, (algRoundingMeasure A_dag).real (bad m) ≤ 1 / (K : ℝ) := by
    intro m
    have hmean : net.modelSize * (∑ k : Fin K, A_dag k m) / net.fronthaulCap m ≤ y_dag := by
      have hfeas := hFeas.2.2 m
      have hγ_nn : 0 ≤ γ_dag m := by
        rw [hFeas.2.1 m, fractionalBackhaulLatency_def]
        refine le_min (div_nonneg net.modelSize_pos.le (net.backhaulCap_pos m).le) ?_
        have hsum_nn : 0 ≤ ∑ k : Fin K, A_dag k m :=
          Finset.sum_nonneg fun k _ ↦ ((isFractionalAssocMatrix_iff A_dag).mp hFeas.1).1 k m |>.1
        have hD : 0 ≤ net.modelSize := net.modelSize_pos.le
        have hB : 0 ≤ net.backhaulCap m := (net.backhaulCap_pos m).le
        positivity
      linarith
    exact singleEdge_fronthaul_tail_le_inv_K net hK hFeas.1 (hstep m) hmean
  have hunion_le : (algRoundingMeasure A_dag).real (⋃ m : Fin M, bad m) ≤ (M : ℝ) / (K : ℝ) := by
    calc
      (algRoundingMeasure A_dag).real (⋃ m : Fin M, bad m)
        ≤ ∑ m : Fin M, (algRoundingMeasure A_dag).real (bad m) :=
          measureReal_iUnion_fintype_le bad
      _ ≤ ∑ _m : Fin M, (1 / (K : ℝ)) :=
          Finset.sum_le_sum fun m _ ↦ hbad_prob m
      _ = (M : ℝ) / (K : ℝ) := by simp [div_eq_mul_inv]
  have hgood_sub : (⋃ m : Fin M, bad m)ᶜ ⊆
      {ω | IsFeasibleP1 net (algAssocMatrix ω) (algRateMatrix net ω) ∧
        totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
          (2 * Real.log K / y_dag + 3) * y_dag ∧
        ∀ A : Matrix (Fin K) (Fin M) ℝ, IsAssocMatrix A →
          totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
            (2 * Real.log K / y_dag + 3) * reducedTotalLatency net A} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists, bad, Set.mem_ofPred_eq,
      not_lt] at hω
    have hlat : totalUplinkLatencyINC net (algAssocMatrix ω) (algRateMatrix net ω) ≤
        (2 * Real.log K / y_dag + 3) * y_dag := by
      rw [totalUplinkLatencyINC_le_iff net _ _ hbound_pos]
      intro m
      rw [algRateMatrix_def, enUplinkLatencyINC_equalRateAlloc, reducedEnLatency_apply,
        ← sum_edgeFronthaulRV_eq net m ω]
      have hfr := hω m
      have hbk_m : enBackhaulLatencyINC net (algAssocMatrix ω) m ≤ y_dag :=
        (enBackhaulLatencyINC_le_div net (algAssocMatrix ω) m).trans (hbk m)
      have halg : (2 * Real.log K / y_dag + 3) * y_dag = 2 * Real.log K + 3 * y_dag := by
        field_simp [hy_ne]
      linarith
    refine ⟨(algOutput_isFeasibleP1 net ω).1, hlat, fun A hA ↦ ?_⟩
    have hopt_le : y_dag ≤ reducedTotalLatency net A := p4_lower_bound_of_p2 net hOpt4 hA
    have hfac_nn : 0 ≤ 2 * Real.log K / y_dag + 3 := by positivity
    exact hlat.trans (mul_le_mul_of_nonneg_left hopt_le hfac_nn)
  have hcompl : (algRoundingMeasure A_dag).real (⋃ m : Fin M, bad m)ᶜ =
      1 - (algRoundingMeasure A_dag).real (⋃ m : Fin M, bad m) := by
    rw [measureReal_compl (MeasurableSet.iUnion hbad_meas)]
    simp [measureReal_def]
  have hres : 1 - (M : ℝ) / (K : ℝ) ≤
      (algRoundingMeasure A_dag).real (⋃ m : Fin M, bad m)ᶜ := by
    linarith
  exact hres.trans (measureReal_mono hgood_sub)

end Theorem2

end Papers.arxiv_2109_10489
