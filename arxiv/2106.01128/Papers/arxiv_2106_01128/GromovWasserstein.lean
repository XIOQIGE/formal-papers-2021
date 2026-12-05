module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01128.Defs
public import TauCeti.MeasureTheory.OptimalTransport.GromovWasserstein.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gromov-Wasserstein reformulations, low-rank factorizations, and compactness

This module formalizes Sections 2, 3, and 5 of Scetbon–Peyré–Cuturi (`arXiv:2106.01128`):
the quadratic reformulation of the GW energy (eq. `reformulation-GW-obejective`), its bridge to
`TauCeti.gromovWassersteinDistortion`, the exact low-rank factorization of squared Euclidean
distance matrices and quadratic cost updates (Section 3, Algorithm `alg-quad-GW`), the double
low-rank Hadamard-square and factorized gradient identities (Section 5, Algorithm `alg-MDGW-LR`),
and compactness, convexity, and attainment of minima on `Π_{a,b}` and `𝒞(a, b, r, α)`.

## Main results

* `gwEnergy_eq_reformulation`: eq. `reformulation-GW-obejective` (Section 2).
* `isCoupling_couplingMeasure`, `tauCeti_gromovWassersteinDistortion_sq_eq_gwEnergy`: exact
  correspondence between discrete `gwEnergy` and `TauCeti.gromovWassersteinDistortion 2`.
* `entropicOT_eq_mul_relEntropy_add`: equivalence of Algorithm 1's KL projection subproblem with
  entropic OT via `Matrix.relEntropy`.
* `sqEuclidean_lowRankFactorization`: exact rank-`(d + 2)` factorization of squared Euclidean
  distance matrices (Section 3).
* `quadCost_factorized`, `matInner_factorized`, `algQuadGW_eval_eq_gwEnergy`: quadratic-time
  cost and objective identities for Algorithm 2 (`alg-quad-GW`).
* `hadamardSq_lowRankFactorization`, `initCostVector_factorized`, `doubleLowRank_C1_eq`,
  `doubleLowRank_C2_eq`, `doubleLowRank_grad_Q_term`, `doubleLowRank_grad_R_term`,
  `doubleLowRank_omega_eq`, `doubleLowRank_gwEnergy_eq`: linear-time double low-rank identities
  (Section 5, Algorithm `alg-MDGW-LR`).
* `feasibleCAlpha_nonempty`, `feasibleCAlphaPos_nonempty`, `feasibleCAlpha_convex`,
  `feasibleCAlpha_isCompact`, `exists_isMinOn_gwLowRankAlpha`, `exists_isMinOn_lotAlpha`,
  `exists_isMinOn_gwLowRankEnt`: geometry and attainment of minima on `𝒞(a, b, r, α)`.
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2106_01128

universe u

section PolytopeAndReformulation

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The product coupling `P_{i,j} = a_i b_j` lies in `Couplings a b` for `a ∈ Δ_n, b ∈ Δ_m`. -/
theorem productCoupling_mem_couplings {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) :
    Matrix.of (fun i j ↦ a i * b j) ∈ Couplings a b := by
  rw [mem_simplex_iff] at ha hb
  rw [mem_couplings_iff, Matrix.hasMarginals_def]
  refine ⟨fun i j ↦ mul_nonneg (ha.1 i) (hb.1 j), ?_, ?_⟩
  · intro i
    simp only [Matrix.of_apply, ← Finset.mul_sum, hb.2, mul_one]
  · intro j
    simp only [Matrix.of_apply, ← Finset.sum_mul, ha.2, one_mul]

/-- The coupling polytope `Π_{a,b}` is nonempty whenever `a ∈ Δ_n` and `b ∈ Δ_m`. -/
theorem couplings_nonempty {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) :
    (Couplings a b).Nonempty :=
  ⟨Matrix.of fun i j ↦ a i * b j, productCoupling_mem_couplings ha hb⟩

/-- The coupling polytope `Π_{a,b}` is compact (via `TauCeti`'s
`Matrix.isCompact_setOf_nonneg_hasMarginals`). -/
theorem couplings_isCompact (a : n → ℝ) (b : m → ℝ) :
    IsCompact (Couplings a b) := by
  rw [couplings_eq_setOf]
  exact Matrix.isCompact_setOf_nonneg_hasMarginals a b

/-- The coupling polytope `Π_{a,b}` is convex (via `TauCeti`'s
`Matrix.convex_setOf_nonneg_hasMarginals`). -/
theorem couplings_convex (a : n → ℝ) (b : m → ℝ) :
    Convex ℝ (Couplings a b) := by
  rw [couplings_eq_setOf]
  exact Matrix.convex_setOf_nonneg_hasMarginals a b

/-- The quadratic Gromov-Wasserstein energy `𝒬_{A,B}(P)` is nonnegative for nonnegative `P`. -/
theorem gwEnergy_nonneg (A : Matrix n n ℝ) (B : Matrix m m ℝ) {P : Matrix n m ℝ}
    (hP : ∀ i j, 0 ≤ P i j) :
    0 ≤ gwEnergy A B P := by
  rw [gwEnergy_eq_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ ?_
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (hP i j)) (hP i' j')

/-- Every coupling in `Π_{a,b}` with `a ∈ Δ_n` has total mass `1`. -/
theorem sum_couplings_eq_one {a : n → ℝ} {b : m → ℝ} {P : Matrix n m ℝ}
    (ha : a ∈ Simplex n) (hP : P ∈ Couplings a b) :
    ∑ i, ∑ j, P i j = 1 := by
  rw [mem_simplex_iff] at ha
  rw [mem_couplings_iff, Matrix.hasMarginals_def] at hP
  simp_rw [hP.2.1]
  exact ha.2

/-- **GW quadratic reformulation** (Section 2, eq. `reformulation-GW-obejective`):
for any coupling `P ∈ Π_{a,b}` and symmetric `B`,
`𝒬_{A,B}(P) = ⟨A^{⊙2} a, a⟩ + ⟨B^{⊙2} b, b⟩ - 2 ⟨A P B, P⟩`. -/
theorem gwEnergy_eq_reformulation {a : n → ℝ} {b : m → ℝ}
    (A : Matrix n n ℝ) {B : Matrix m m ℝ} (hB : B.IsSymm) {P : Matrix n m ℝ}
    (hP : P ∈ Couplings a b) :
    gwEnergy A B P =
      dotProduct ((A ⊙ A) *ᵥ a) a + dotProduct ((B ⊙ B) *ᵥ b) b -
        2 * matInner (A * P * B) P := by
  rw [mem_couplings_iff, Matrix.hasMarginals_def] at hP
  have hrow := hP.2.1
  have hcol := hP.2.2
  have hterm1 : ∑ i, ∑ j, ∑ i', ∑ j', A i i' ^ 2 * P i j * P i' j' =
      dotProduct ((A ⊙ A) *ᵥ a) a := by
    calc
      ∑ i, ∑ j, ∑ i', ∑ j', A i i' ^ 2 * P i j * P i' j'
          = ∑ i, ∑ i', A i i' ^ 2 * (∑ j, P i j) * (∑ j', P i' j') := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ i, ∑ i', A i i' ^ 2 * a i * a i' := by
        simp_rw [hrow]
      _ = dotProduct ((A ⊙ A) *ᵥ a) a := by
        simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Finset.sum_mul, sq]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
        ring
  have hterm2 : ∑ i, ∑ j, ∑ i', ∑ j', B j j' ^ 2 * P i j * P i' j' =
      dotProduct ((B ⊙ B) *ᵥ b) b := by
    calc
      ∑ i, ∑ j, ∑ i', ∑ j', B j j' ^ 2 * P i j * P i' j'
          = ∑ j, ∑ j', B j j' ^ 2 * (∑ i, P i j) * (∑ i', P i' j') := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        trans ∑ i, ∑ j', ∑ i', B j j' ^ 2 * P i j * P i' j'
        · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        simp_rw [← Finset.mul_sum, mul_assoc, ← Finset.mul_sum]
        rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ j, ∑ j', B j j' ^ 2 * b j * b j' := by
        simp_rw [hcol]
      _ = dotProduct ((B ⊙ B) *ᵥ b) b := by
        simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Finset.sum_mul, sq]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
        ring
  have hterm3 : ∑ i, ∑ j, ∑ i', ∑ j', A i i' * B j j' * P i j * P i' j' =
      matInner (A * P * B) P := by
    rw [matInner_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j' _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    have hBjj : B j' j = B j j' := by
      have := congrFun (congrFun hB j) j'
      simpa only [Matrix.transpose_apply] using this
    rw [hBjj]
    ring
  rw [gwEnergy_eq_sum]
  have hexp : ∀ i j i' j',
      (A i i' - B j j') ^ 2 * P i j * P i' j' =
        (A i i' ^ 2 * P i j * P i' j' + B j j' ^ 2 * P i j * P i' j') -
          2 * (A i i' * B j j' * P i j * P i' j') := fun i j i' j' ↦ by ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 :
      ∑ i, ∑ j, ∑ i', ∑ j', 2 * (A i i' * B j j' * P i j * P i' j') =
        2 * ∑ i, ∑ j, ∑ i', ∑ j', A i i' * B j j' * P i j * P i' j' := by
    simp only [Finset.mul_sum]
  rw [h2, hterm1, hterm2, hterm3]

/-- **Algorithm 1 (`alg-mirror-descent`, L405–407) KL-projection equivalence**:
for any cost matrix `C`, regularization `ε > 0`, Gibbs kernel `K = exp(-C / ε)`, and coupling
`P ∈ Π_{a,b}` with `a ∈ Δ_n`, the entropic OT objective equals `ε * Matrix.relEntropy P K - ε`. -/
theorem entropicOT_eq_mul_relEntropy_sub {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (C : Matrix n m ℝ) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix n m ℝ} (hP : P ∈ Couplings a b) :
    matInner C P - ε * matrixEntropy P =
      ε * Matrix.relEntropy P (Matrix.of fun i j ↦ Real.exp (-C i j / ε)) - ε := by
  have hsum : ∑ i, ∑ j, P i j = 1 := sum_couplings_eq_one ha hP
  rw [matInner_eq_sum, matrixEntropy_eq_neg_sum, Matrix.relEntropy_def]
  simp only [Matrix.of_apply, Real.log_exp]
  have hne : ε ≠ 0 := hε.ne'
  have hinner :
      ∑ i, ∑ j, (C i j * P i j + ε * (P i j * (Real.log (P i j) - 1))) =
        ε * (∑ i, ∑ j, (P i j * Real.log (P i j) - P i j * (-C i j / ε))) -
          ε * (∑ i, ∑ j, P i j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp [hne]
    ring
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hinner
  rw [hsum, mul_one] at hinner
  linarith [hinner]

/-- Continuity of `gwEnergy A B` on `Matrix n m ℝ`. -/
@[fun_prop]
theorem continuous_gwEnergy (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    Continuous (gwEnergy A B) := by
  have hfun : gwEnergy A B =
      fun P ↦ ∑ i, ∑ j, ∑ i', ∑ j', (A i i' - B j j') ^ 2 * P i j * P i' j' := by
    funext P; exact gwEnergy_eq_sum A B P
  rw [hfun]
  fun_prop

/-- Continuity of the entropic GW objective `P ↦ 𝒬_{A,B}(P) - ε H(P)` on `Matrix n m ℝ`. -/
@[fun_prop]
theorem continuous_gwEntropicObj (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) :
    Continuous (fun P : Matrix n m ℝ ↦ gwEnergy A B P - ε * matrixEntropy P) := by
  have hH : Continuous (matrixEntropy (n := n) (m := m)) := by
    have hfun : matrixEntropy (n := n) (m := m) =
        fun P ↦ - ∑ i, ∑ j, (P i j * Real.log (P i j) - P i j) := by
      funext P
      rw [matrixEntropy_eq_neg_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun]
    fun_prop
  exact (continuous_gwEnergy A B).sub (continuous_const.mul hH)

/-- Attainment of the minimum in `GW((a, A), (b, B))` (Section 2, eq. `eq-GW`). -/
theorem exists_isMinOn_gwEnergy {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    ∃ P ∈ Couplings a b,
      IsMinOn (gwEnergy A B) (Couplings a b) P ∧ gwEnergy A B P = gwDiscrepancy a A b B := by
  obtain ⟨P, hP, hmin⟩ :=
    (couplings_isCompact a b).exists_isMinOn (couplings_nonempty ha hb)
      (continuous_gwEnergy A B).continuousOn
  refine ⟨P, hP, hmin, ?_⟩
  rw [gwDiscrepancy_eq_sInf]
  have hleast : IsLeast (gwEnergy A B '' Couplings a b) (gwEnergy A B P) :=
    ⟨⟨P, hP, rfl⟩, fun _ ⟨Q, hQ, hQeq⟩ ↦ hQeq ▸ hmin hQ⟩
  exact hleast.csInf_eq.symm

end PolytopeAndReformulation

/-! ### Bridge to `TauCeti.gromovWassersteinDistortion` -/

section TauCetiBridge

variable {n m : Type*} [Fintype n] [Fintype m]
  [MeasurableSpace n] [DiscreteMeasurableSpace n]
  [MeasurableSpace m] [DiscreteMeasurableSpace m]

/-- The discrete measure `∑ i, a_i δ_i` associated with a nonnegative weight vector `a`. -/
noncomputable def discreteMeasure (a : n → ℝ) : Measure n :=
  Measure.sum fun i ↦ ENNReal.ofReal (a i) • Measure.dirac i

/-- The discrete coupling measure `∑_{i,j} P_{i,j} δ_{(i,j)}` associated with a matrix `P`. -/
noncomputable def couplingMeasure (P : Matrix n m ℝ) : Measure (n × m) :=
  Measure.sum fun p : n × m ↦ ENNReal.ofReal (P p.1 p.2) • Measure.dirac p

omit [DiscreteMeasurableSpace n] [DiscreteMeasurableSpace m] in
/-- Every coupling `P ∈ Couplings a b` induces a `TauCeti.IsCoupling` between `discreteMeasure a`
and `discreteMeasure b`. -/
theorem isCoupling_couplingMeasure {a : n → ℝ} {b : m → ℝ} {P : Matrix n m ℝ}
    (hP : P ∈ Couplings a b) :
    TauCeti.IsCoupling (couplingMeasure P) (discreteMeasure a) (discreteMeasure b) := by
  classical
  rw [mem_couplings_iff, Matrix.hasMarginals_def] at hP
  have hfst : (couplingMeasure P).map Prod.fst = discreteMeasure a := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs, couplingMeasure, discreteMeasure,
      Measure.sum_apply _ (measurable_fst hs), Measure.sum_apply _ hs, tsum_fintype, tsum_fintype,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_fst hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_preimage]
    by_cases hi : i ∈ s
    · simp only [hi, ↓reduceIte, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ hP.1 i j), hP.2.1 i]
    · simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hsnd : (couplingMeasure P).map Prod.snd = discreteMeasure b := by
    ext s hs
    rw [Measure.map_apply measurable_snd hs, couplingMeasure, discreteMeasure,
      Measure.sum_apply _ (measurable_snd hs), Measure.sum_apply _ hs, tsum_fintype, tsum_fintype,
      Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_snd hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_preimage]
    by_cases hj : j ∈ s
    · simp only [hj, ↓reduceIte, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hP.1 i j), hP.2.2 j]
    · simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  exact ⟨hfst, hsnd⟩

/-- **Exact bridge to `TauCeti.gromovWassersteinDistortion`**: for any nonnegative coupling matrix
`P`, the squared `2`-distortion of `couplingMeasure P` in `TauCeti` equals the discrete quadratic
GW energy `gwEnergy A B P`. -/
theorem tauCeti_gromovWassersteinDistortion_sq_eq_gwEnergy
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) {P : Matrix n m ℝ} (hP : ∀ i j, 0 ≤ P i j) :
    (TauCeti.gromovWassersteinDistortion 2
      (fun p : n × n ↦ A p.1 p.2) (fun q : m × m ↦ B q.1 q.2)
      (couplingMeasure P)).toReal ^ 2 = gwEnergy A B P := by
  have _ : IsFiniteMeasure (couplingMeasure P) := by
    refine ⟨?_⟩
    rw [couplingMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top
  rw [TauCeti.gromovWassersteinDistortion_def, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num)]
  swap
  · exact (measurable_of_finite _).aestronglyMeasurable
  rw [eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, eNorm_eq_self]
  set f : (n × m) × (n × m) → ENNReal :=
    fun q ↦ edist (A q.1.1 q.2.1) (B q.1.2 q.2.2) ^ (2 : ℝ)
  have hf_meas : Measurable f := measurable_of_finite f
  have hint :
      ∫⁻ q, f q ∂((couplingMeasure P).prod (couplingMeasure P)) =
        ENNReal.ofReal (gwEnergy A B P) := by
    rw [MeasureTheory.lintegral_prod _ hf_meas.aemeasurable]
    have hl : ∀ g : n × m → ENNReal,
        ∫⁻ x, g x ∂(couplingMeasure P) = ∑ p : n × m, ENNReal.ofReal (P p.1 p.2) * g p := by
      intro g
      rw [couplingMeasure, lintegral_sum_measure, tsum_fintype]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [lintegral_smul_measure, lintegral_dirac' _ (measurable_of_finite g), smul_eq_mul]
    rw [hl]
    simp_rw [hl]
    rw [gwEnergy_eq_sum]
    simp only [Fintype.sum_prod_type]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hP i j)) (hP i' j'))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦
      Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hP i j)) (hP i' j'))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦
        mul_nonneg (mul_nonneg (sq_nonneg _) (hP i j)) (hP i' j'))]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun j' _ ↦
      mul_nonneg (mul_nonneg (sq_nonneg _) (hP i j)) (hP i' j'))]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    have hf_val : f ((i, j), (i', j')) = ENNReal.ofReal ((A i i' - B j j') ^ 2) := by
      simp only [f, edist_dist, Real.dist_eq, ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [hf_val, ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (hP i j)),
      ENNReal.ofReal_mul (sq_nonneg _)]
    ring
  change ((∫⁻ q, f q ∂((couplingMeasure P).prod (couplingMeasure P))) ^ (1 / (2 : ℝ))).toReal ^ 2 =
    gwEnergy A B P
  rw [hint, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul, one_div, Nat.cast_ofNat, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one,
    ENNReal.toReal_ofReal (gwEnergy_nonneg A B hP)]

end TauCetiBridge

/-! ### Section 3: Low-rank cost matrices and Algorithm 2 (`alg-quad-GW`) -/

section LowRankCostMatrices

variable {n m d d' : Type*} [Fintype n] [Fintype m] [Fintype d] [Fintype d']

/-- Left factor `A₁ = [z, 1_n, -√2 Xᵀ] ∈ ℝ^{n × (d+2)}` for a squared Euclidean distance matrix
(Section 3, L453). -/
noncomputable def sqEuclidFactor₁ {k : ℕ} (X : n → EuclideanSpace ℝ (Fin k)) :
    Matrix n (Fin (k + 2)) ℝ :=
  Matrix.of fun i idx ↦
    if h0 : idx.1 = 0 then ‖X i‖ ^ 2
    else if h1 : idx.1 = 1 then 1
    else -Real.sqrt 2 * (X i).ofLp ⟨idx.1 - 2, by omega⟩

/-- Right factor `A₂ = [1_n, z, √2 Xᵀ] ∈ ℝ^{n × (d+2)}` for a squared Euclidean distance matrix
(Section 3, L453). -/
noncomputable def sqEuclidFactor₂ {k : ℕ} (X : n → EuclideanSpace ℝ (Fin k)) :
    Matrix n (Fin (k + 2)) ℝ :=
  Matrix.of fun i idx ↦
    if h0 : idx.1 = 0 then 1
    else if h1 : idx.1 = 1 then ‖X i‖ ^ 2
    else Real.sqrt 2 * (X i).ofLp ⟨idx.1 - 2, by omega⟩

omit [Fintype n] in
/-- **Exact rank-`(d + 2)` factorization of squared Euclidean distance matrices** (Section 3, L453):
`[‖x_i - x_j‖₂²]_{i,j} = A₁ A₂ᵀ` where `A₁ = [z, 1_n, -√2 Xᵀ]` and `A₂ = [1_n, z, √2 Xᵀ]`. -/
theorem sqEuclidean_lowRankFactorization {k : ℕ} (X : n → EuclideanSpace ℝ (Fin k)) :
    LowRankFactorization (Matrix.of fun i j ↦ ‖X i - X j‖ ^ 2)
      (sqEuclidFactor₁ X) (sqEuclidFactor₂ X) := by
  rw [lowRankFactorization_iff]
  ext i j
  rw [Matrix.of_apply, Matrix.mul_apply]
  have hsplit :
      ∑ idx : Fin (k + 2), sqEuclidFactor₁ X i idx * (sqEuclidFactor₂ X)ᵀ idx j =
        ‖X i‖ ^ 2 * 1 + 1 * ‖X j‖ ^ 2 +
          ∑ p : Fin k, (-Real.sqrt 2 * (X i).ofLp p) * (Real.sqrt 2 * (X j).ofLp p) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have h0 : sqEuclidFactor₁ X i 0 * (sqEuclidFactor₂ X)ᵀ 0 j = ‖X i‖ ^ 2 * 1 := by
      simp [sqEuclidFactor₁, sqEuclidFactor₂]
    have h1 : sqEuclidFactor₁ X i (Fin.succ 0) * (sqEuclidFactor₂ X)ᵀ (Fin.succ 0) j =
        1 * ‖X j‖ ^ 2 := by
      simp [sqEuclidFactor₁, sqEuclidFactor₂]
    have hrest :
        ∑ p : Fin k,
            sqEuclidFactor₁ X i p.succ.succ * (sqEuclidFactor₂ X)ᵀ p.succ.succ j =
          ∑ p : Fin k, (-Real.sqrt 2 * (X i).ofLp p) * (Real.sqrt 2 * (X j).ofLp p) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hne0 : (p : ℕ) + 1 + 1 ≠ 0 := by omega
      have hne1 : (p : ℕ) + 1 + 1 ≠ 1 := by omega
      have hsub : (⟨(p : ℕ) + 1 + 1 - 2, by omega⟩ : Fin k) = p := by
        ext; dsimp; omega
      simp only [sqEuclidFactor₁, sqEuclidFactor₂, Matrix.transpose_apply, Matrix.of_apply,
        Fin.val_succ, hne0, hne1, ↓reduceDIte, hsub]
    rw [h0, h1, hrest, add_assoc]
  rw [hsplit]
  have hinner :
      ∑ p : Fin k, (-Real.sqrt 2 * (X i).ofLp p) * (Real.sqrt 2 * (X j).ofLp p) =
        -2 * ⟪X i, X j⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc
      (-Real.sqrt 2 * (X i).ofLp p) * (Real.sqrt 2 * (X j).ofLp p)
          = -(Real.sqrt 2 * Real.sqrt 2) * ((X j).ofLp p * (X i).ofLp p) := by ring
      _ = -2 * ((X j).ofLp p * (X i).ofLp p) := by rw [hsq]
  rw [hinner, norm_sub_sq_real]
  ring

/-- **Factorized gradient cost update** (Section 3, L460; Algorithm 2, Lines 4–5):
if `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`, then `-4 A P B = -4 A₁ (A₂ᵀ P B₁) B₂ᵀ`. -/
theorem quadCost_factorized {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    {A₁ A₂ : Matrix n d ℝ} {B₁ B₂ : Matrix m d' ℝ}
    (hA : LowRankFactorization A A₁ A₂) (hB : LowRankFactorization B B₁ B₂)
    (P : Matrix n m ℝ) :
    (-4 : ℝ) • (A * P * B) = (-4 : ℝ) • (A₁ * (A₂ᵀ * P * B₁) * B₂ᵀ) := by
  rw [lowRankFactorization_iff] at hA hB
  rw [hA, hB]
  simp only [Matrix.mul_assoc]

/-- **Factorized quadratic inner product** (Section 3, L462–465; Algorithm 2, Lines 10–12):
if `A = A₁ A₂ᵀ` and `B = B₁ B₂ᵀ`, writing `G₁ = A₁ᵀ P B₂` and `G₂ = A₂ᵀ P B₁`,
`⟨A P B, P⟩ = 1_dᵀ (G₁ ⊙ G₂) 1_{d'} = ⟨G₁, G₂⟩`. -/
theorem matInner_factorized {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    {A₁ A₂ : Matrix n d ℝ} {B₁ B₂ : Matrix m d' ℝ}
    (hA : LowRankFactorization A A₁ A₂) (hB : LowRankFactorization B B₁ B₂)
    (P : Matrix n m ℝ) :
    matInner (A * P * B) P =
      ∑ k : d, ∑ l : d', ((A₁ᵀ * P * B₂) ⊙ (A₂ᵀ * P * B₁)) k l := by
  rw [lowRankFactorization_iff] at hA hB
  rw [hA, hB, matInner_eq_sum]
  simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ i, ∑ j,
        (∑ j', (∑ i', (∑ k, A₁ i k * A₂ i' k) * P i' j') * (∑ l, B₁ j' l * B₂ j l)) * P i j
      = ∑ i, ∑ j, ∑ i', ∑ j', ∑ k, ∑ l,
          A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l) := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      trans ∑ j', ∑ i', ∑ k, ∑ l,
          A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l)
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      · rw [Finset.sum_comm]
    _ = ∑ k : d, ∑ l : d',
          (∑ j, (∑ i, A₁ i k * P i j) * B₂ j l) *
            (∑ j', (∑ i', A₂ i' k * P i' j') * B₁ j' l) := by
      trans ∑ k : d, ∑ l : d', ∑ i, ∑ j, ∑ i', ∑ j',
          A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l)
      · trans ∑ i, ∑ k, ∑ l, ∑ j, ∑ i', ∑ j',
            A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          trans ∑ j, ∑ k, ∑ l, ∑ i', ∑ j',
              A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l)
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            trans ∑ i', ∑ k, ∑ l, ∑ j',
                A₁ i k * P i j * B₂ j l * (A₂ i' k * P i' j' * B₁ j' l)
            · refine Finset.sum_congr rfl fun i' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        have h1 :
            (∑ j, (∑ i, A₁ i k * P i j) * B₂ j l) = ∑ i, ∑ j, A₁ i k * P i j * B₂ j l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Finset.sum_mul]
        have h2 :
            (∑ j', (∑ i', A₂ i' k * P i' j') * B₁ j' l) =
              ∑ i', ∑ j', A₂ i' k * P i' j' * B₁ j' l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i' _ ↦ ?_
          simp only [Finset.sum_mul]
        rw [h1, h2]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        rw [Finset.mul_sum]

/-- **Algorithm 2 (`alg-quad-GW`, Lines 9–13) objective identity**: under `A = A₁ A₂ᵀ`,
`B = B₁ B₂ᵀ`, and symmetric `B`, Algorithm 2 returns the exact GW energy `𝒬_{A,B}(P)`. -/
theorem algQuadGW_eval_eq_gwEnergy {a : n → ℝ} {b : m → ℝ}
    {A : Matrix n n ℝ} {B : Matrix m m ℝ}
    {A₁ A₂ : Matrix n d ℝ} {B₁ B₂ : Matrix m d' ℝ}
    (hA : LowRankFactorization A A₁ A₂) (hB : LowRankFactorization B B₁ B₂)
    (hBsymm : B.IsSymm) {P : Matrix n m ℝ} (hP : P ∈ Couplings a b) :
    dotProduct (((A₁ * A₂ᵀ) ⊙ (A₁ * A₂ᵀ)) *ᵥ a) a +
        dotProduct (((B₁ * B₂ᵀ) ⊙ (B₁ * B₂ᵀ)) *ᵥ b) b -
        2 * ∑ k : d, ∑ l : d', ((A₁ᵀ * P * B₂) ⊙ (A₂ᵀ * P * B₁)) k l =
      gwEnergy A B P := by
  have hA' : A = A₁ * A₂ᵀ := lowRankFactorization_iff.mp hA
  have hB' : B = B₁ * B₂ᵀ := lowRankFactorization_iff.mp hB
  rw [gwEnergy_eq_reformulation A hBsymm hP, matInner_factorized hA hB P, ← hA', ← hB']

end LowRankCostMatrices

/-! ### Section 5: Hadamard-square lift and Double Low-Rank GW -/

section DoubleLowRank

variable {n d : Type*} [Fintype d]

/-- Row-wise flattened outer-product lift `Ã_i = vec(u_i u_iᵀ) ∈ ℝ^{d × d}` (Section 5,
L724–728). -/
def hadamardLift (U : Matrix n d ℝ) : Matrix n (d × d) ℝ :=
  Matrix.of fun i pq ↦ U i pq.1 * U i pq.2

/-- **Linear-time Hadamard-square factorization** (Section 5, L725–728):
if `A = A₁ A₂ᵀ`, then `A^{⊙2} = Ã₁ Ã₂ᵀ` with `Ã₁ = hadamardLift A₁` and `Ã₂ = hadamardLift A₂`. -/
theorem hadamardSq_lowRankFactorization {A : Matrix n n ℝ} {A₁ A₂ : Matrix n d ℝ}
    (hA : LowRankFactorization A A₁ A₂) :
    LowRankFactorization (A ⊙ A) (hadamardLift A₁) (hadamardLift A₂) := by
  rw [lowRankFactorization_iff] at hA ⊢
  ext i j
  rw [Matrix.hadamard_apply, hA, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hadamardLift, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- **Linear-time evaluation of `x̃ = A^{⊙2} a`** (Section 5, L730–733):
`initCostVector A a = Ã₁ (Ã₂ᵀ a)`. -/
theorem initCostVector_factorized [Fintype n] {A : Matrix n n ℝ} {A₁ A₂ : Matrix n d ℝ}
    (hA : LowRankFactorization A A₁ A₂) (a : n → ℝ) :
    initCostVector A a = hadamardLift A₁ *ᵥ ((hadamardLift A₂)ᵀ *ᵥ a) := by
  rw [initCostVector_eq, lowRankFactorization_iff.mp (hadamardSq_lowRankFactorization hA),
    Matrix.mulVec_mulVec]

/-- **Linear-time constant term `⟨A^{⊙2} a, a⟩ = ⟨Ã₁ᵀ a, Ã₂ᵀ a⟩`** (Section 5, L730–735). -/
theorem hadamardSq_quadForm_factorized [Fintype n] {A : Matrix n n ℝ} {A₁ A₂ : Matrix n d ℝ}
    (hA : LowRankFactorization A A₁ A₂) (a : n → ℝ) :
    dotProduct (initCostVector A a) a =
      dotProduct ((hadamardLift A₁)ᵀ *ᵥ a) ((hadamardLift A₂)ᵀ *ᵥ a) := by
  rw [initCostVector_factorized hA a, dotProduct_comm, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

end DoubleLowRank

/-! ### Geometry of `𝒞(a, b, r, α)` and Double Low-Rank Gradient / Evaluation Identities -/

section FeasibleSetGeometry

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Every `(Q, R, g) ∈ 𝒞(a, b, r)` has `g ∈ Δ_r^*`. -/
theorem feasibleC_g_mem_posSimplex {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    ξ.g ∈ PosSimplex r := by
  rw [mem_simplex_iff] at ha
  rw [mem_feasibleC_iff] at hξ
  rw [mem_posSimplex_iff]
  refine ⟨hξ.2.2.1, ?_⟩
  calc
    ∑ k, ξ.g k = ∑ k, ∑ i, ξ.Q i k := Finset.sum_congr rfl fun k _ ↦ (hξ.2.2.2.2.2.1 k).symm
    _ = ∑ i, ∑ k, ξ.Q i k := Finset.sum_comm
    _ = ∑ i, a i := Finset.sum_congr rfl fun i _ ↦ hξ.2.2.2.1 i
    _ = 1 := ha.2

/-- Every `(Q, R, g) ∈ 𝒞(a, b, r)` has `Q` nonnegative with total sum `1`. -/
theorem feasibleC_sum_Q {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    ∑ i, ∑ k, ξ.Q i k = 1 := by
  rw [mem_simplex_iff] at ha
  rw [mem_feasibleC_iff] at hξ
  simp_rw [hξ.2.2.2.1]
  exact ha.2

/-- Every `(Q, R, g) ∈ 𝒞(a, b, r)` has `R` nonnegative with total sum `1`. -/
theorem feasibleC_sum_R {a : n → ℝ} {b : m → ℝ}
    (hb : b ∈ Simplex m) {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    ∑ j, ∑ k, ξ.R j k = 1 := by
  rw [mem_simplex_iff] at hb
  rw [mem_feasibleC_iff] at hξ
  simp_rw [hξ.2.2.2.2.1]
  exact hb.2

/-- Every `(Q, R, g) ∈ 𝒞(a, b, r)` produces a valid transport coupling `Q diag(1/g) Rᵀ ∈ Π_{a,b}`
(Section 4). -/
theorem feasibleC_coupling_mem_couplings [DecidableEq r] {a : n → ℝ} {b : m → ℝ}
    {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    ξ.coupling ∈ Couplings a b := by
  rw [mem_feasibleC_iff] at hξ
  rcases hξ with ⟨hQ, hR, hg, hQr, hRr, hQc, hRc⟩
  rw [mem_couplings_iff, Matrix.hasMarginals_def]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    rw [LowRankFactor.coupling_apply]
    exact Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (hQ i k) (inv_nonneg.mpr (hg k).le)) (hR j k)
  · intro i
    simp_rw [LowRankFactor.coupling_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ j, ξ.Q i k * (ξ.g k)⁻¹ * ξ.R j k
          = ∑ k, ξ.Q i k * (ξ.g k)⁻¹ * (∑ j, ξ.R j k) := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ k, ξ.Q i k * (ξ.g k)⁻¹ * ξ.g k := by simp_rw [hRc]
      _ = ∑ k, ξ.Q i k := Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_assoc, inv_mul_cancel₀ (hg k).ne', mul_one]
      _ = a i := hQr i
  · intro j
    simp_rw [LowRankFactor.coupling_apply]
    rw [Finset.sum_comm]
    calc
      ∑ k, ∑ i, ξ.Q i k * (ξ.g k)⁻¹ * ξ.R j k
          = ∑ k, (∑ i, ξ.Q i k) * (ξ.g k)⁻¹ * ξ.R j k := by
        refine Finset.sum_congr rfl fun k _ ↦ by
          rw [Finset.sum_mul, Finset.sum_mul]
      _ = ∑ k, ξ.g k * (ξ.g k)⁻¹ * ξ.R j k := by simp_rw [hQc]
      _ = ∑ k, ξ.R j k := Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_inv_cancel₀ (hg k).ne', one_mul]
      _ = b j := hRr j

/-- Every entry of `Q`, `R`, `g` for `ξ ∈ 𝒞(a, b, r)` lies in `[0, 1]`. -/
theorem feasibleC_le_one {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    (∀ i k, ξ.Q i k ≤ 1) ∧ (∀ j k, ξ.R j k ≤ 1) ∧ (∀ k, ξ.g k ≤ 1) := by
  have hg := mem_posSimplex_iff.mp (feasibleC_g_mem_posSimplex ha hξ)
  have hsumQ := feasibleC_sum_Q ha hξ
  have hsumR := feasibleC_sum_R hb hξ
  rw [mem_feasibleC_iff] at hξ
  refine ⟨fun i k ↦ ?_, fun j k ↦ ?_, fun k ↦ ?_⟩
  · have h1 : ξ.Q i k ≤ ∑ k', ξ.Q i k' :=
      Finset.single_le_sum (fun k' _ ↦ hξ.1 i k') (Finset.mem_univ k)
    have h2 : ∑ k', ξ.Q i k' ≤ ∑ i', ∑ k', ξ.Q i' k' :=
      Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun k' _ ↦ hξ.1 i' k') (Finset.mem_univ i)
    linarith
  · have h1 : ξ.R j k ≤ ∑ k', ξ.R j k' :=
      Finset.single_le_sum (fun k' _ ↦ hξ.2.1 j k') (Finset.mem_univ k)
    have h2 : ∑ k', ξ.R j k' ≤ ∑ j', ∑ k', ξ.R j' k' :=
      Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun k' _ ↦ hξ.2.1 j' k')
        (Finset.mem_univ j)
    linarith
  · have h1 : ξ.g k ≤ ∑ k', ξ.g k' :=
      Finset.single_le_sum (fun k' _ ↦ (hg.1 k').le) (Finset.mem_univ k)
    linarith [hg.2]

/-- The uniform product factor `(a 1_rᵀ / |r|, b 1_rᵀ / |r|, 1_r / |r|)` witnessing nonemptiness
of `𝒞(a, b, r, α)` whenever `0 < α ≤ 1 / |r|`. -/
noncomputable def uniformFactor (a : n → ℝ) (b : m → ℝ) : LowRankFactor n m r where
  Q := Matrix.of fun i _ ↦ a i / (Fintype.card r : ℝ)
  R := Matrix.of fun j _ ↦ b j / (Fintype.card r : ℝ)
  g := fun _ ↦ 1 / (Fintype.card r : ℝ)

omit [Fintype n] [Fintype m] in
@[simp]
theorem uniformFactor_Q (a : n → ℝ) (b : m → ℝ) (i : n) (k : r) :
    (uniformFactor (r := r) a b).Q i k = a i / (Fintype.card r : ℝ) := by
  rfl

omit [Fintype n] [Fintype m] in
@[simp]
theorem uniformFactor_R (a : n → ℝ) (b : m → ℝ) (j : m) (k : r) :
    (uniformFactor (r := r) a b).R j k = b j / (Fintype.card r : ℝ) := by
  rfl

omit [Fintype n] [Fintype m] in
@[simp]
theorem uniformFactor_g (a : n → ℝ) (b : m → ℝ) (k : r) :
    (uniformFactor (r := r) a b).g k = 1 / (Fintype.card r : ℝ) := by
  rfl

theorem uniformFactor_mem_feasibleCAlpha [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα : α ≤ 1 / (Fintype.card r : ℝ)) :
    uniformFactor (r := r) a b ∈ feasibleCAlpha a b α := by
  rw [mem_simplex_iff] at ha hb
  have hrpos : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  have hrne : (Fintype.card r : ℝ) ≠ 0 := hrpos.ne'
  rw [mem_feasibleCAlpha_iff, mem_feasibleC_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ ↦ hα⟩
  · intro i _; exact div_nonneg (ha.1 i) hrpos.le
  · intro j _; exact div_nonneg (hb.1 j) hrpos.le
  · intro _; exact one_div_pos.mpr hrpos
  · intro i
    simp only [uniformFactor, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hrne]
  · intro j
    simp only [uniformFactor, Matrix.of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hrne]
  · intro _
    simp only [uniformFactor, Matrix.of_apply, ← Finset.sum_div, ha.2]
  · intro _
    simp only [uniformFactor, Matrix.of_apply, ← Finset.sum_div, hb.2]

/-- `𝒞(a, b, r, α)` is nonempty whenever `a ∈ Δ_n`, `b ∈ Δ_m`, `r` is nonempty, and
`α ≤ 1 / |r|`. -/
theorem feasibleCAlpha_nonempty [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : α ≤ 1 / (Fintype.card r : ℝ)) :
    (feasibleCAlpha (r := r) a b α).Nonempty :=
  ⟨uniformFactor a b, uniformFactor_mem_feasibleCAlpha ha hb hα⟩

/-- `𝒞₊(a, b, r, α)` is nonempty whenever `a ∈ Δ_n^*`, `b ∈ Δ_m^*`, `r` is nonempty, and
`α ≤ 1 / |r|`. -/
theorem feasibleCAlphaPos_nonempty [Nonempty r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ PosSimplex n) (hb : b ∈ PosSimplex m) (hα : α ≤ 1 / (Fintype.card r : ℝ)) :
    (feasibleCAlphaPos (r := r) a b α).Nonempty := by
  have hrpos : (0 : ℝ) < Fintype.card r := Nat.cast_pos.mpr Fintype.card_pos
  have ha' := mem_posSimplex_iff.mp ha
  have hb' := mem_posSimplex_iff.mp hb
  refine ⟨uniformFactor a b, ?_⟩
  rw [mem_feasibleCAlphaPos_iff]
  exact ⟨uniformFactor_mem_feasibleCAlpha (posSimplex_subset_simplex ha)
      (posSimplex_subset_simplex hb) hα,
    fun i _ ↦ div_pos (ha'.1 i) hrpos, fun j _ ↦ div_pos (hb'.1 j) hrpos⟩

/-- `𝒞(a, b, r, α)` is convex. -/
theorem feasibleCAlpha_convex (a : n → ℝ) (b : m → ℝ) (α : ℝ) :
    Convex ℝ (feasibleCAlpha (r := r) a b α) := by
  intro x hx y hy s t hs ht hst
  rw [mem_feasibleCAlpha_iff, mem_feasibleC_iff] at hx hy ⊢
  rcases hx with ⟨⟨hxQ, hxR, hxg, hxQr, hxRr, hxQc, hxRc⟩, hxα⟩
  rcases hy with ⟨⟨hyQ, hyR, hyg, hyQr, hyRr, hyQc, hyRc⟩, hyα⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i k
    simp only [LowRankFactor.add_Q, LowRankFactor.smul_Q, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hxQ i k)) (mul_nonneg ht (hyQ i k))
  · intro j k
    simp only [LowRankFactor.add_R, LowRankFactor.smul_R, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (hxR j k)) (mul_nonneg ht (hyR j k))
  · intro k
    simp only [LowRankFactor.add_g, LowRankFactor.smul_g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hs.eq_or_lt with rfl | hs'
    · have ht1 : t = 1 := by linarith
      rw [ht1, zero_mul, zero_add, one_mul]
      exact hyg k
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hxg k)) (mul_nonneg ht (hyg k).le)
  · intro i
    simp only [LowRankFactor.add_Q, LowRankFactor.smul_Q, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hxQr i, hyQr i]
    calc
      s * a i + t * a i = (s + t) * a i := by ring
      _ = a i := by rw [hst, one_mul]
  · intro j
    simp only [LowRankFactor.add_R, LowRankFactor.smul_R, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hxRr j, hyRr j]
    calc
      s * b j + t * b j = (s + t) * b j := by ring
      _ = b j := by rw [hst, one_mul]
  · intro k
    simp only [LowRankFactor.add_Q, LowRankFactor.smul_Q, LowRankFactor.add_g, LowRankFactor.smul_g,
      Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hxQc k, hyQc k]
  · intro k
    simp only [LowRankFactor.add_R, LowRankFactor.smul_R, LowRankFactor.add_g, LowRankFactor.smul_g,
      Matrix.add_apply, Matrix.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hxRc k, hyRc k]
  · intro k
    simp only [LowRankFactor.add_g, LowRankFactor.smul_g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      α = (s + t) * α := by rw [hst, one_mul]
      _ = s * α + t * α := by ring
      _ ≤ s * x.g k + t * y.g k :=
        add_le_add (mul_le_mul_of_nonneg_left (hxα k) hs) (mul_le_mul_of_nonneg_left (hyα k) ht)

/-- `𝒞(a, b, r, α)` is closed whenever `0 < α`. -/
theorem feasibleCAlpha_isClosed (a : n → ℝ) (b : m → ℝ) {α : ℝ} (hα : 0 < α) :
    IsClosed (feasibleCAlpha (r := r) a b α) := by
  have heq : feasibleCAlpha (r := r) a b α =
      (⋂ i, ⋂ k, {ξ : LowRankFactor n m r | 0 ≤ ξ.Q i k}) ∩
      (⋂ j, ⋂ k, {ξ : LowRankFactor n m r | 0 ≤ ξ.R j k}) ∩
      (⋂ k, {ξ : LowRankFactor n m r | α ≤ ξ.g k}) ∩
      (⋂ i, {ξ : LowRankFactor n m r | ∑ k, ξ.Q i k = a i}) ∩
      (⋂ j, {ξ : LowRankFactor n m r | ∑ k, ξ.R j k = b j}) ∩
      (⋂ k, {ξ : LowRankFactor n m r | ∑ i, ξ.Q i k = ξ.g k}) ∩
      (⋂ k, {ξ : LowRankFactor n m r | ∑ j, ξ.R j k = ξ.g k}) := by
    ext ξ
    simp only [mem_feasibleCAlpha_iff, mem_feasibleC_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hQ, hR, _, hQr, hRr, hQc, hRc⟩, hgα⟩
      exact ⟨⟨⟨⟨⟨⟨hQ, hR⟩, hgα⟩, hQr⟩, hRr⟩, hQc⟩, hRc⟩
    · rintro ⟨⟨⟨⟨⟨⟨hQ, hR⟩, hgα⟩, hQr⟩, hRr⟩, hQc⟩, hRc⟩
      exact ⟨⟨hQ, hR, fun k ↦ hα.trans_le (hgα k), hQr, hRr, hQc, hRc⟩, hgα⟩
  rw [heq]
  refine ((((((isClosed_iInter fun i ↦ isClosed_iInter fun k ↦
      isClosed_le continuous_const (LowRankFactor.continuous_Q_apply i k)).inter
    (isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
      isClosed_le continuous_const (LowRankFactor.continuous_R_apply j k))).inter
    (isClosed_iInter fun k ↦
      isClosed_le continuous_const (LowRankFactor.continuous_g_apply k))).inter
    (isClosed_iInter fun i ↦
      isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun j ↦
      isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun k ↦
      isClosed_eq (by fun_prop) (LowRankFactor.continuous_g_apply k))).inter
    (isClosed_iInter fun k ↦
      isClosed_eq (by fun_prop) (LowRankFactor.continuous_g_apply k))

/-- `𝒞(a, b, r, α)` is compact whenever `a ∈ Δ_n`, `b ∈ Δ_m`, and `0 < α`. -/
theorem feasibleCAlpha_isCompact {a : n → ℝ} {b : m → ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) {α : ℝ} (hα : 0 < α) :
    IsCompact (feasibleCAlpha (r := r) a b α) := by
  refine Metric.isCompact_of_isClosed_isBounded (feasibleCAlpha_isClosed a b hα) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨Real.sqrt 3, fun ξ hξ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hC := feasibleCAlpha_subset_feasibleC a b α hξ
  have hle := feasibleC_le_one ha hb hC
  have hsumQ := feasibleC_sum_Q ha hC
  have hsumR := feasibleC_sum_R hb hC
  have hg := mem_posSimplex_iff.mp (feasibleC_g_mem_posSimplex ha hC)
  rw [mem_feasibleC_iff] at hC
  have hsqQ : ∑ i, ∑ k, ξ.Q i k ^ 2 ≤ 1 := by
    calc
      ∑ i, ∑ k, ξ.Q i k ^ 2 ≤ ∑ i, ∑ k, ξ.Q i k :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
          nlinarith [hC.1 i k, hle.1 i k]
      _ = 1 := hsumQ
  have hsqR : ∑ j, ∑ k, ξ.R j k ^ 2 ≤ 1 := by
    calc
      ∑ j, ∑ k, ξ.R j k ^ 2 ≤ ∑ j, ∑ k, ξ.R j k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ by
          nlinarith [hC.2.1 j k, hle.2.1 j k]
      _ = 1 := hsumR
  have hsqg : ∑ k, ξ.g k ^ 2 ≤ 1 := by
    calc
      ∑ k, ξ.g k ^ 2 ≤ ∑ k, ξ.g k :=
        Finset.sum_le_sum fun k _ ↦ by
          nlinarith [(hg.1 k).le, hle.2.2 k]
      _ = 1 := hg.2
  have hnormsq : ‖ξ‖ ^ 2 ≤ 3 := by
    rw [LowRankFactor.norm_sq_eq]
    linarith
  exact Real.le_sqrt_of_sq_le hnormsq

/-- Continuity of the coupling map `ξ ↦ ξ.coupling` on `𝒞(a, b, r, α)`. -/
theorem continuousOn_coupling_feasibleCAlpha [DecidableEq r] (a : n → ℝ) (b : m → ℝ) (α : ℝ) :
    ContinuousOn (fun ξ : LowRankFactor n m r ↦ ξ.coupling) (feasibleCAlpha a b α) := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hfun : (fun ξ : LowRankFactor n m r ↦ ξ.coupling i j) =
      fun ξ ↦ ∑ k, ξ.Q i k * (ξ.g k)⁻¹ * ξ.R j k := by
    funext ξ
    exact LowRankFactor.coupling_apply ξ i j
  rw [hfun]
  have hterm : ∀ k : r, ContinuousOn
      (fun ξ : LowRankFactor n m r ↦ ξ.Q i k * (ξ.g k)⁻¹ * ξ.R j k) (feasibleCAlpha a b α) := by
    intro k
    refine ((LowRankFactor.continuous_Q_apply i k).continuousOn.mul ?_).mul
      (LowRankFactor.continuous_R_apply j k).continuousOn
    exact (LowRankFactor.continuous_g_apply k).continuousOn.inv₀
      fun ξ hξ ↦ ((mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hξ)).2.2.1 k).ne'
  induction (Finset.univ : Finset r) using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousOn_const
  | insert k s hk ih =>
    have hadd : ContinuousOn
        (fun ξ : LowRankFactor n m r ↦
          ξ.Q i k * (ξ.g k)⁻¹ * ξ.R j k + ∑ x ∈ s, ξ.Q i x * (ξ.g x)⁻¹ * ξ.R j x)
        (feasibleCAlpha a b α) := (hterm k).add ih
    exact hadd.congr fun ξ _ ↦ Finset.sum_insert hk

/-- Continuity of `negEntropy` on `LowRankFactor n m r`. -/
@[fun_prop]
theorem continuous_negEntropy : Continuous (negEntropy (n := n) (m := m) (r := r)) := by
  have hfun : negEntropy (n := n) (m := m) (r := r) =
      fun ξ ↦
        (∑ i, ∑ k, (ξ.Q i k * Real.log (ξ.Q i k) - ξ.Q i k)) +
        (∑ j, ∑ k, (ξ.R j k * Real.log (ξ.R j k) - ξ.R j k)) +
        (∑ k, (ξ.g k * Real.log (ξ.g k) - ξ.g k)) := by
    funext ξ
    rw [negEntropy_eq_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      · refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    · refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun]
  fun_prop

/-- Continuity of `gwFullObj A B ε` on `𝒞(a, b, r, α)`. -/
theorem continuousOn_gwFullObj_feasibleCAlpha [DecidableEq r]
    (a : n → ℝ) (b : m → ℝ) (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε α : ℝ) :
    ContinuousOn (gwFullObj (r := r) A B ε) (feasibleCAlpha a b α) := by
  have hfun : gwFullObj (r := r) A B ε =
      fun ξ ↦ gwEnergy A B ξ.coupling + ε * negEntropy ξ := by
    funext ξ; exact gwFullObj_eq A B ε ξ
  rw [hfun]
  have h1 : ContinuousOn (fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling)
      (feasibleCAlpha a b α) :=
    (continuous_gwEnergy A B).comp_continuousOn (continuousOn_coupling_feasibleCAlpha a b α)
  have h2 : ContinuousOn (fun ξ : LowRankFactor n m r ↦ ε * negEntropy ξ)
      (feasibleCAlpha a b α) :=
    (continuous_const.mul continuous_negEntropy).continuousOn
  exact h1.add h2

/-- Attainment of the minimum in `GW-LR⁽ʳ⁾_{ε,α}((a, A), (b, B))` (Section 4 and Appendix B). -/
theorem exists_isMinOn_gwLowRankEnt [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ε : ℝ) :
    ∃ ξ ∈ feasibleCAlpha (r := r) a b α,
      IsMinOn (gwFullObj A B ε) (feasibleCAlpha a b α) ξ ∧
        gwFullObj A B ε ξ = gwLowRankEnt a A b B r ε α := by
  obtain ⟨ξ, hξ, hmin⟩ :=
    (feasibleCAlpha_isCompact ha hb hα_pos).exists_isMinOn
      (feasibleCAlpha_nonempty ha hb hα_le)
      (continuousOn_gwFullObj_feasibleCAlpha a b A B ε α)
  refine ⟨ξ, hξ, hmin, ?_⟩
  rw [gwLowRankEnt_eq_sInf]
  have himg : (fun ζ : LowRankFactor n m r ↦ gwEnergy A B ζ.coupling - ε * jointEntropy ζ) ''
      feasibleCAlpha a b α = gwFullObj (r := r) A B ε '' feasibleCAlpha a b α := by
    ext y
    simp only [Set.mem_image, gwFullObj_eq_sub_jointEntropy]
  rw [himg]
  have hleast : IsLeast (gwFullObj (r := r) A B ε '' feasibleCAlpha a b α) (gwFullObj A B ε ξ) :=
    ⟨⟨ξ, hξ, rfl⟩, fun _ ⟨ζ, hζ, hζeq⟩ ↦ hζeq ▸ hmin hζ⟩
  exact hleast.csInf_eq.symm

/-- Attainment of the minimum in `GW-LR⁽ʳ⁾_α((a, A), (b, B))` (Section 4). -/
theorem exists_isMinOn_gwLowRankAlpha [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    ∃ ξ ∈ feasibleCAlpha (r := r) a b α,
      IsMinOn (fun ζ : LowRankFactor n m r ↦ gwEnergy A B ζ.coupling) (feasibleCAlpha a b α) ξ ∧
        gwEnergy A B ξ.coupling = gwLowRankAlpha a A b B r α := by
  obtain ⟨ξ, hξ, hmin, heq⟩ := exists_isMinOn_gwLowRankEnt ha hb hα_pos hα_le A B 0
  refine ⟨ξ, hξ, ?_, ?_⟩
  · intro ζ hζ
    have h := hmin hζ
    simpa only [gwFullObj_zero] using h
  · simpa only [gwFullObj_zero, gwLowRankEnt_zero] using heq

/-- Attainment of the minimum in `LOT⁽ʳ⁾_α(C, a, b)` (Section 4, Proposition `prop:init`). -/
theorem exists_isMinOn_lotAlpha [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hα_pos : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (C : Matrix n m ℝ) :
    ∃ ξ ∈ feasibleCAlpha (r := r) a b α,
      IsMinOn (fun ζ : LowRankFactor n m r ↦ matInner C ζ.coupling) (feasibleCAlpha a b α) ξ ∧
        matInner C ξ.coupling = lotAlpha C a b r α := by
  have hcont : ContinuousOn (fun ζ : LowRankFactor n m r ↦ matInner C ζ.coupling)
      (feasibleCAlpha a b α) := by
    have hinner : Continuous (fun P : Matrix n m ℝ ↦ matInner C P) := by
      have hfun : (fun P : Matrix n m ℝ ↦ matInner C P) =
          fun P ↦ ∑ i, ∑ j, C i j * P i j := by
        funext P; exact matInner_eq_sum C P
      rw [hfun]
      fun_prop
    exact hinner.comp_continuousOn (continuousOn_coupling_feasibleCAlpha a b α)
  obtain ⟨ξ, hξ, hmin⟩ :=
    (feasibleCAlpha_isCompact ha hb hα_pos).exists_isMinOn
      (feasibleCAlpha_nonempty ha hb hα_le) hcont
  refine ⟨ξ, hξ, hmin, ?_⟩
  rw [lotAlpha_eq_sInf]
  have hleast : IsLeast ((fun ζ : LowRankFactor n m r ↦ matInner C ζ.coupling) ''
      feasibleCAlpha a b α) (matInner C ξ.coupling) :=
    ⟨⟨ξ, hξ, rfl⟩, fun _ ⟨ζ, hζ, hζeq⟩ ↦ hζeq ▸ hmin hζ⟩
  exact hleast.csInf_eq.symm

/-- For every `ξ ∈ 𝒞(a, b, r)` and symmetric `B`, `gwFullObj` and `gwObjF` differ only by the
constant `⟨A^{⊙2} a, a⟩ + ⟨B^{⊙2} b, b⟩`. -/
theorem gwFullObj_eq_const_add_gwObjF [DecidableEq r] {a : n → ℝ} {b : m → ℝ}
    (A : Matrix n n ℝ) {B : Matrix m m ℝ} (hB : B.IsSymm) (ε : ℝ)
    {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    gwFullObj A B ε ξ =
      dotProduct ((A ⊙ A) *ᵥ a) a + dotProduct ((B ⊙ B) *ᵥ b) b + gwObjF A B ε ξ := by
  rw [gwFullObj_eq, gwObjF_eq, gwEnergy_eq_reformulation A hB (feasibleC_coupling_mem_couplings hξ)]
  ring

/-- Monotonicity `GW((a, A), (b, B)) ≤ GW-LR⁽ʳ⁾((a, A), (b, B))`. -/
theorem gwDiscrepancy_le_gwLowRank [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    gwDiscrepancy a A b B ≤ gwLowRank a A b B r := by
  rw [gwDiscrepancy_eq_sInf, gwLowRank_eq_sInf]
  have hne : ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) '' feasibleC a b).Nonempty :=
    ⟨_, ⟨uniformFactor a b, feasibleCAlpha_subset_feasibleC a b _
      (uniformFactor_mem_feasibleCAlpha ha hb le_rfl), rfl⟩⟩
  have hbdd : BddBelow (gwEnergy A B '' Couplings a b) :=
    ⟨0, fun _ ⟨P, hP, hPeq⟩ ↦ hPeq ▸ gwEnergy_nonneg A B (mem_couplings_iff.mp hP).1⟩
  refine csInf_le_csInf hbdd hne ?_
  rintro _ ⟨ξ, hξ, rfl⟩
  exact ⟨ξ.coupling, feasibleC_coupling_mem_couplings hξ, rfl⟩

/-- Monotonicity `GW-LR⁽ʳ⁾((a, A), (b, B)) ≤ GW-LR⁽ʳ⁾_α((a, A), (b, B))`. -/
theorem gwLowRank_le_gwLowRankAlpha [Nonempty r] [DecidableEq r]
    {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) :
    gwLowRank a A b B r ≤ gwLowRankAlpha a A b B r α := by
  rw [gwLowRank_eq_sInf, gwLowRankAlpha_eq_sInf]
  have hne : ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) ''
      feasibleCAlpha a b α).Nonempty :=
    (feasibleCAlpha_nonempty ha hb hα).image _
  have hbdd : BddBelow ((fun ξ : LowRankFactor n m r ↦ gwEnergy A B ξ.coupling) ''
      feasibleC a b) :=
    ⟨0, fun _ ⟨ξ, hξ, hξeq⟩ ↦
      hξeq ▸ gwEnergy_nonneg A B (mem_couplings_iff.mp (feasibleC_coupling_mem_couplings hξ)).1⟩
  exact csInf_le_csInf hbdd hne (Set.image_mono (feasibleCAlpha_subset_feasibleC a b α))

/-! ### Double low-rank factorized gradient & objective identities (Section 5, Algo 3) -/

omit [Fintype m] in
/-- Factorized `C₁ = A Q diag(1/g) = A₁ (A₂ᵀ Q diag(1/g))` (Section 5, L740). -/
theorem doubleLowRank_C1_eq [DecidableEq r] {d : Type*} [Fintype d]
    {A : Matrix n n ℝ} {A₁ A₂ : Matrix n d ℝ}
    (hA : LowRankFactorization A A₁ A₂) (ξ : LowRankFactor n m r) :
    A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) =
      A₁ * (A₂ᵀ * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) := by
  rw [lowRankFactorization_iff.mp hA]
  simp only [Matrix.mul_assoc]

omit [Fintype n] [Fintype r] in
/-- Factorized `C₂ = Rᵀ B = (Rᵀ B₂) B₁ᵀ` for symmetric `B = B₁ B₂ᵀ` (Section 5, L742). -/
theorem doubleLowRank_C2_eq {d' : Type*} [Fintype d']
    {B : Matrix m m ℝ} {B₁ B₂ : Matrix m d' ℝ}
    (hB : LowRankFactorization B B₁ B₂) (hBsymm : B.IsSymm) (ξ : LowRankFactor n m r) :
    ξ.Rᵀ * B = (ξ.Rᵀ * B₂) * B₁ᵀ := by
  have hB' : B = B₂ * B₁ᵀ := by
    calc
      B = Bᵀ := hBsymm.symm
      _ = (B₁ * B₂ᵀ)ᵀ := by rw [lowRankFactorization_iff.mp hB]
      _ = B₂ * B₁ᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hB', Matrix.mul_assoc]

/-- Factorized `Q`-gradient term via `C₁ = A Q diag(1/g)` and `C₂ = Rᵀ B` (Algorithm 3,
Line 10, with the corrected positive sign on `C₁`). -/
theorem doubleLowRank_grad_Q_term [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ξ : LowRankFactor n m r) :
    let C₁ := A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)
    let C₂ := ξ.Rᵀ * B
    A * ξ.coupling * B * ξ.R * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) =
      C₁ * (C₂ * ξ.R) * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) := by
  simp only [LowRankFactor.coupling_eq_mul, Matrix.mul_assoc]

/-- Factorized `R`-gradient term via `C₁ = A Q diag(1/g)` and `C₂ = Rᵀ B` for symmetric `A, B`
(Algorithm 3, Line 11, with the corrected positive sign on `C₁`). -/
theorem doubleLowRank_grad_R_term [DecidableEq r]
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (ξ : LowRankFactor n m r) :
    let C₁ := A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)
    let C₂ := ξ.Rᵀ * B
    B * ξ.couplingᵀ * A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) =
      C₂ᵀ * (C₁ᵀ * ξ.Q) * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) := by
  simp only [LowRankFactor.coupling_eq_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, hA.eq, hB.eq, Matrix.mul_assoc]

/-- Factorized `g`-gradient diagonal term `ω_k = (Qᵀ C₁ (C₂ R))_{k,k}` (Algorithm 3, Line 12,
with the corrected positive sign on `C₁`). -/
theorem doubleLowRank_omega_eq [DecidableEq r]
    (A : Matrix n n ℝ) (B : Matrix m m ℝ) (ξ : LowRankFactor n m r) (k : r) :
    let C₁ := A * ξ.Q * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)
    let C₂ := ξ.Rᵀ * B
    (ξ.Qᵀ * A * ξ.coupling * B * ξ.R) k k = (ξ.Qᵀ * (C₁ * (C₂ * ξ.R))) k k := by
  simp only [LowRankFactor.coupling_eq_mul, Matrix.mul_assoc]

/-- Factorized low-rank GW energy evaluation via `C₁ = A Q diag(1/g)` and `C₂ = Rᵀ B`
(Algorithm 3, Lines 15–20, with the corrected positive sign on `C₁`). -/
theorem doubleLowRank_gwEnergy_eq [DecidableEq r] {a : n → ℝ} {b : m → ℝ}
    (A : Matrix n n ℝ) {B : Matrix m m ℝ} (hB : B.IsSymm)
    {ξ : LowRankFactor n m r} (hξ : ξ ∈ feasibleC a b) :
    let C₁ := A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)
    let C₂ := ξ.Rᵀ * B
    let G := C₁ * (C₂ * ξ.R)
    gwEnergy A B ξ.coupling =
      dotProduct (initCostVector A a) a + dotProduct (initCostVector B b) b -
        2 * matInner ξ.Q (G * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) := by
  dsimp only
  rw [gwEnergy_eq_reformulation A hB (feasibleC_coupling_mem_couplings hξ)]
  have hinner :
      matInner (A * ξ.coupling * B) ξ.coupling =
        matInner ξ.Q (A * ξ.Q * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) *
          (ξ.Rᵀ * B * ξ.R) * Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹)) := by
    simp only [matInner_eq_sum, LowRankFactor.coupling_eq_mul, Matrix.mul_assoc]
    calc
      ∑ i, ∑ j,
          (A * (ξ.Q * (Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) * (ξ.Rᵀ * B)))) i j *
            (ξ.Q * (Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) * ξ.Rᵀ)) i j
        = ∑ i, ∑ j,
            (A * (ξ.Q * (Matrix.diagonal (fun k ↦ (ξ.g k)⁻¹) * (ξ.Rᵀ * B)))) i j *
              ∑ k, ξ.Q i k * ((ξ.g k)⁻¹ * ξ.R j k) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.diagonal_mul, Matrix.transpose_apply]
      _ = ∑ i, ∑ k, ξ.Q i k *
            ((∑ j, (A * (ξ.Q * (Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹) * (ξ.Rᵀ * B)))) i j *
              ξ.R j k) * (ξ.g k)⁻¹) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      _ = ∑ i, ∑ k, ξ.Q i k *
            (A * (ξ.Q * (Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹) *
              (ξ.Rᵀ * (B * (ξ.R * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹))))))) i k := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        have hmul :
            A * (ξ.Q * (Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹) *
              (ξ.Rᵀ * (B * (ξ.R * Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹)))))) =
            (A * (ξ.Q * (Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹) * (ξ.Rᵀ * B)))) * ξ.R *
              Matrix.diagonal (fun l ↦ (ξ.g l)⁻¹) := by
          simp only [Matrix.mul_assoc]
        rw [hmul, Matrix.mul_diagonal, Matrix.mul_apply]
  rw [hinner, initCostVector_eq, initCostVector_eq]

end FeasibleSetGeometry

end Papers.arxiv_2106_01128

end
