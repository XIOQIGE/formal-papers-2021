module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kozdoba, Shie Mannor, "Dimension Free
   Generalization Bounds for Non Linear Metric Learning", arXiv:2102.03802 (v1),
   https://arxiv.org/abs/2102.03802. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03802.DudleySparseBound

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimension-Free Bounded-Amplification Generalization Bounds

Dimension-free Rademacher complexity and PAC generalization bounds for nonlinear metric learning
in the bounded-amplification regime $\|A\|_{2, \infty} \le a$, together with multi-layer
feature-map reductions, embedding-width normalization monotonicity, and strict growth witnesses.

## Source correspondence

- Appendix C (``,
  ``): `sampleDistanceVectors_boundedAmplificationBall_eq_sum`,
  `rademacherComplexity_add`, `rademacherComplexity_sum`, `rademacherComplexity_smul_of_nonneg`,
  `rademacherComplexity_boundedAmplificationBall_eq_one`.
- Section 4.2 (``):
  `rademacherComplexity_boundedAmplificationBall_le_min_dim`,
  `rademacherComplexity_boundedAmplificationBall_le`.
- Section 4.2 (``):
  `sampleDistanceVectors_composedEmbedding_eq`,
  `rademacherComplexity_composedEmbedding_boundedAmplification_le`,
  `rademacherComplexity_twoLayer_boundedAmplification_le`.
- Section 4.2 (``):
  `sampleDistanceVectors_boundedAmplificationBall_mono_mul`,
  `exists_strict_growth_sampleDistanceVectors`.
- Section 2 + Section 4.1 + Section 4.2 PAC generalization bounds:
  `pac_generalization_bound_metricLearning`,
  `pac_generalization_bound_spectralColL2L1Ball`,
  `pac_generalization_bound_boundedAmplificationBall`,
  `pac_generalization_bound_spectralColL2L1Ball_abs`,
  `pac_generalization_bound_boundedAmplificationBall_abs`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 3 and
4.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal Pointwise RealInnerProductSpace
  Topology

namespace Papers.arxiv_2102_03802

/-! ### Minkowski-Sum Decomposition and Rademacher Additivity -/

section AdditivityProof

private lemma sSup_image2_add {A B : Set ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hbA : BddAbove A) (hbB : BddAbove B) :
    sSup (Set.image2 (· + ·) A B) = sSup A + sSup B := by
  obtain ⟨CA, hCA⟩ := hbA; obtain ⟨CB, hCB⟩ := hbB
  have hbAB : BddAbove (Set.image2 (· + ·) A B) :=
    ⟨CA + CB, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact add_le_add (hCA ha) (hCB hb)⟩
  refine le_antisymm
    (csSup_le (hA.image2 hB) fun _ ⟨a, ha, b, hb, hEq⟩ ↦
      hEq ▸ add_le_add (le_csSup ⟨CA, hCA⟩ ha) (le_csSup ⟨CB, hCB⟩ hb)) ?_
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨a, ha, ha_lt⟩ := exists_lt_of_lt_csSup hA (sub_lt_self (sSup A) (half_pos hη))
  obtain ⟨b, hb, hb_lt⟩ := exists_lt_of_lt_csSup hB (sub_lt_self (sSup B) (half_pos hη))
  linarith [le_csSup hbAB (Set.mem_image2_of_mem ha hb)]

private lemma bddAbove_rad_image {n : ℕ} {H : Set (Fin n → ℝ)}
    (hbdd : ∃ C, ∀ h ∈ H, ∀ i : Fin n, |h i| ≤ C) (ε : Fin n → ℤˣ) :
    BddAbove ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) '' H) := by
  obtain ⟨C, hC⟩ := hbdd; refine ⟨max C 0, ?_⟩; rintro _ ⟨v, hv, rfl⟩
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
  calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i|
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |((ε i : ℤ) : ℝ) * v i| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, max C 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
          rcases Int.units_eq_one_or (ε i) with hε | hε <;>
            simp [hε, (hC v hv i).trans (le_max_left C 0)]) (inv_nonneg.mpr hn_pos.le)
    _ = max C 0 := by simp [hn_pos.ne']

/-- Scalar homogeneity of one-sided Rademacher complexity on $\mathbb{R}^n$:
$\mathfrak{R}(c \cdot \mathcal{H}) = c \, \mathfrak{R}(\mathcal{H})$ for $c \ge 0$. -/
theorem rademacherComplexity_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (H : Set (Fin n → ℝ)) :
    ProbabilityTheory.rademacherComplexity ((fun v ↦ c • v) '' H) =
      c * ProbabilityTheory.rademacherComplexity H := by
  have h1 : ProbabilityTheory.rademacherComplexity ((fun v ↦ c • v) '' H) =
      ProbabilityTheory.empiricalRademacherComplexity ((c • ·) '' H) id := by
    simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity
      ((c • ·) '' H) id).symm
  have h2 : ProbabilityTheory.empiricalRademacherComplexity H id =
      ProbabilityTheory.rademacherComplexity H := by
    simpa using ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity H id
  rw [h1, ProbabilityTheory.empiricalRademacherComplexity_smul_of_nonneg hc H id, h2]

/-- Additivity of one-sided Rademacher complexity under Minkowski addition of nonempty bounded
families in $\mathbb{R}^n$: $\mathfrak{R}(\mathcal{H}_1 + \mathcal{H}_2) =
\mathfrak{R}(\mathcal{H}_1) + \mathfrak{R}(\mathcal{H}_2)$. -/
theorem rademacherComplexity_add {n : ℕ} {H₁ H₂ : Set (Fin n → ℝ)}
    (hH₁ : H₁.Nonempty) (hH₂ : H₂.Nonempty)
    (hbdd₁ : ∃ C, ∀ h ∈ H₁, ∀ i : Fin n, |h i| ≤ C)
    (hbdd₂ : ∃ C, ∀ h ∈ H₂, ∀ i : Fin n, |h i| ≤ C) :
    ProbabilityTheory.rademacherComplexity (H₁ + H₂) =
      ProbabilityTheory.rademacherComplexity H₁ + ProbabilityTheory.rademacherComplexity H₂ := by
  classical
  let rad : (Fin n → ℤˣ) → (Fin n → ℝ) → ℝ :=
    fun ε v ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i
  have hrad_add : ∀ ε u v, rad ε (u + v) = rad ε u + rad ε v := fun ε u v ↦ by
    simp only [rad, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have himg : ∀ ε, (rad ε) '' (H₁ + H₂) = Set.image2 (· + ·) (rad ε '' H₁) (rad ε '' H₂) := by
    intro ε; ext r; simp only [Set.mem_image, Set.mem_add, Set.mem_image2]
    exact ⟨by rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩;
              exact ⟨rad ε u, ⟨u, hu, rfl⟩, rad ε v, ⟨v, hv, rfl⟩, (hrad_add ε u v).symm⟩,
           by rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩;
              exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, hrad_add ε u v⟩⟩
  have hsup : ∀ ε, sSup (rad ε '' (H₁ + H₂)) =
      sSup (rad ε '' H₁) + sSup (rad ε '' H₂) := fun ε ↦
    himg ε ▸ sSup_image2_add (hH₁.image _) (hH₂.image _)
      (bddAbove_rad_image hbdd₁ ε) (bddAbove_rad_image hbdd₂ ε)
  rw [ProbabilityTheory.rademacherComplexity_def, ProbabilityTheory.rademacherComplexity_def,
    ProbabilityTheory.rademacherComplexity_def, Fintype.card_fin]
  simp_rw [show ∀ T : Set (Fin n → ℝ), ∀ ε : Fin n → ℤˣ,
    ((fun v : Fin n → ℝ ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((ε i : ℤ) : ℝ) * v i) '' T) = rad ε '' T
    from fun _ _ ↦ rfl, hsup, Finset.expect_add_distrib]

/-- Finite-sum additivity of one-sided Rademacher complexity over a `Finset` of nonempty bounded
families in $\mathbb{R}^n$:
$\mathfrak{R}\!\left(\bigoplus_{j \in s} \mathcal{H}_j\right) =
\sum_{j \in s} \mathfrak{R}(\mathcal{H}_j)$. -/
theorem rademacherComplexity_sum_finset {n : ℕ} {ι : Type*} (s : Finset ι)
    (H : ι → Set (Fin n → ℝ)) (hne : ∀ j ∈ s, (H j).Nonempty)
    (hbdd : ∀ j ∈ s, ∃ C, ∀ h ∈ H j, ∀ i : Fin n, |h i| ≤ C) :
    ProbabilityTheory.rademacherComplexity
        {g : Fin n → ℝ | ∃ f : ι → Fin n → ℝ, (∀ j ∈ s, f j ∈ H j) ∧ g = ∑ j ∈ s, f j} =
      ∑ j ∈ s, ProbabilityTheory.rademacherComplexity (H j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have heq : {g : Fin n → ℝ | ∃ f : ι → Fin n → ℝ, (∀ j ∈ (∅ : Finset ι), f j ∈ H j) ∧
        g = ∑ j ∈ (∅ : Finset ι), f j} = {(0 : Fin n → ℝ)} := by
      ext g
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.sum_empty,
        true_and, exists_const, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    rw [heq, Finset.sum_empty, ProbabilityTheory.rademacherComplexity_singleton]
  | @insert j₀ t hj₀ ih =>
    let Ht : Set (Fin n → ℝ) :=
      {g : Fin n → ℝ | ∃ f : ι → Fin n → ℝ, (∀ j ∈ t, f j ∈ H j) ∧ g = ∑ j ∈ t, f j}
    have hHt_ne : Ht.Nonempty := by
      have hex : ∀ j, ∃ v : Fin n → ℝ, j ∈ t → v ∈ H j := fun j ↦
        if hj : j ∈ t then let ⟨v, hv⟩ := hne j (Finset.mem_insert_of_mem hj); ⟨v, fun _ ↦ hv⟩
        else ⟨0, fun h ↦ False.elim (hj h)⟩
      choose f hf using hex
      exact ⟨∑ j ∈ t, f j, f, fun j hj ↦ hf j hj, rfl⟩
    have hHt_bdd : ∃ C, ∀ g ∈ Ht, ∀ i : Fin n, |g i| ≤ C := by
      have hexC : ∀ j, ∃ C : ℝ, j ∈ t → ∀ h ∈ H j, ∀ i : Fin n, |h i| ≤ C := fun j ↦
        if hj : j ∈ t then
          let ⟨C, hC⟩ := hbdd j (Finset.mem_insert_of_mem hj)
          ⟨max C 0, fun _ h hh i ↦ (hC h hh i).trans (le_max_left C 0)⟩
        else ⟨0, fun h ↦ False.elim (hj h)⟩
      choose C hC_bd using hexC
      refine ⟨∑ j ∈ t, C j, ?_⟩
      rintro _ ⟨f, hf, rfl⟩ i; rw [Finset.sum_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j hj ↦ hC_bd j hj (f j) (hf j hj) i)
    have hset_eq :
        {g : Fin n → ℝ | ∃ f : ι → Fin n → ℝ, (∀ j ∈ insert j₀ t, f j ∈ H j) ∧
          g = ∑ j ∈ insert j₀ t, f j} = H j₀ + Ht := by
      ext g; simp only [Set.mem_ofPred_eq, Set.mem_add, Ht]
      constructor
      · rintro ⟨f, hf, rfl⟩; rw [Finset.sum_insert hj₀]
        exact ⟨f j₀, hf j₀ (Finset.mem_insert_self j₀ t),
          ∑ j ∈ t, f j, ⟨f, fun j hj ↦ hf j (Finset.mem_insert_of_mem hj), rfl⟩, rfl⟩
      · rintro ⟨u, hu, _, ⟨f, hf, rfl⟩, rfl⟩
        refine ⟨Function.update f j₀ u, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hjt
          · simpa using hu
          · have hne_j : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hjt)
            simpa [hne_j] using hf j hjt
        · rw [Finset.sum_insert hj₀, Function.update_self]; congr 1
          exact Finset.sum_congr rfl fun j hj ↦ by
            have hne_j : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
            simp [hne_j]
    rw [hset_eq, Finset.sum_insert hj₀,
      rademacherComplexity_add (hne j₀ (Finset.mem_insert_self j₀ t)) hHt_ne
        (hbdd j₀ (Finset.mem_insert_self j₀ t)) hHt_bdd,
      ih (fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hbdd j (Finset.mem_insert_of_mem hj))]

/-- Finite-sum additivity of one-sided Rademacher complexity over `Fin k`
($\mathfrak{R}(\bigoplus_{j=1}^k \mathcal{H}_j) = \sum_{j=1}^k \mathfrak{R}(\mathcal{H}_j)$). -/
theorem rademacherComplexity_sum {n k : ℕ} (H : Fin k → Set (Fin n → ℝ))
    (hne : ∀ j : Fin k, (H j).Nonempty)
    (hbdd : ∀ j : Fin k, ∃ C, ∀ h ∈ H j, ∀ i : Fin n, |h i| ≤ C) :
    ProbabilityTheory.rademacherComplexity
        {g : Fin n → ℝ | ∃ f : Fin k → Fin n → ℝ, (∀ j, f j ∈ H j) ∧ g = ∑ j, f j} =
      ∑ j : Fin k, ProbabilityTheory.rademacherComplexity (H j) := by
  simpa using rademacherComplexity_sum_finset Finset.univ H (fun j _ ↦ hne j) (fun j _ ↦ hbdd j)

/-- Minkowski-sum decomposition of `sampleDistanceVectors` over `boundedAmplificationBall`:
for $a \ge 0$, $\mathcal{F}_{X, X', k}(\mathcal{G}_a^k) =
\frac{1}{k} \bigoplus_{j=1}^k \mathcal{F}_{X, X', 1}(\mathcal{G}_a^1)$. -/
theorem sampleDistanceVectors_boundedAmplificationBall_eq_sum {n d k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a) =
      (fun v : Fin n → ℝ ↦ (k : ℝ)⁻¹ • v) ''
        {g : Fin n → ℝ | ∃ f : Fin k → Fin n → ℝ,
          (∀ j : Fin k, f j ∈ sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a)) ∧
          g = ∑ j : Fin k, f j} := by
  ext v; simp only [mem_sampleDistanceVectors_iff, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hA' : ∀ j : Fin k, A.colL2Norm j ≤ a :=
      (A.maxColEuclideanNorm_le_iff_colL2Norm ha).mp (mem_boundedAmplificationBall_iff.mp hA)
    let B : Fin k → Matrix (Fin d) (Fin 1) ℝ := fun j ↦ Matrix.of fun r _ ↦ A r j
    have hB_mem : ∀ j : Fin k, B j ∈ boundedAmplificationBall d 1 a := fun j ↦ by
      rw [mem_boundedAmplificationBall_iff]
      refine ((B j).maxColEuclideanNorm_le_iff_colL2Norm ha).mpr fun c ↦ ?_
      fin_cases c
      have hcol_eq : (B j).colL2Norm 0 = A.colL2Norm j := by
        rw [Matrix.colL2Norm_eq_sqrt_sum, Matrix.colL2Norm_eq_sqrt_sum]; rfl
      exact hcol_eq ▸ hA' j
    have hB_col : ∀ j : Fin k, colVec (B j) 0 = colVec A j := fun j ↦ by
      ext r; simp [colVec_apply, B]
    let f : Fin k → Fin n → ℝ :=
      fun j i ↦ inducedDistance ϕ (B j) (rowVec X i) (rowVec X' i)
    refine ⟨∑ j : Fin k, f j, ⟨f, fun j ↦ ⟨B j, hB_mem j, rfl⟩, rfl⟩, ?_⟩
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, f]
    rw [inducedDistance_eq_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inducedDistance_eq_sum]; simp [hB_col j]
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    choose B hB_mem hf_eq using hf
    let A : Matrix (Fin d) (Fin k) ℝ := Matrix.of fun r j ↦ B j r 0
    have hA_mem : A ∈ boundedAmplificationBall d k a := by
      rw [mem_boundedAmplificationBall_iff]
      refine (A.maxColEuclideanNorm_le_iff_colL2Norm ha).mpr fun j ↦ ?_
      have hBj := ((B j).maxColEuclideanNorm_le_iff_colL2Norm ha).mp
        (mem_boundedAmplificationBall_iff.mp (hB_mem j))
      have hcol_eq : A.colL2Norm j = (B j).colL2Norm 0 := by
        rw [Matrix.colL2Norm_eq_sqrt_sum, Matrix.colL2Norm_eq_sqrt_sum]; rfl
      exact hcol_eq ▸ hBj 0
    have hA_col : ∀ j : Fin k, colVec A j = colVec (B j) 0 := fun j ↦ by
      ext r; simp [colVec_apply, A]
    refine ⟨A, hA_mem, ?_⟩
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [inducedDistance_eq_sum]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hfj : f j i = inducedDistance ϕ (B j) (rowVec X i) (rowVec X' i) :=
      congrFun (hf_eq j) i
    rw [hfj, inducedDistance_eq_sum]; simp [hA_col j]

/-- Embedding-width invariance of one-sided Rademacher complexity in the bounded-amplification
regime: for $k > 0$ and $a \ge 0$, if single-column distance vectors are pointwise bounded on the
sample, then $\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G}_a^k)) =
\mathfrak{R}(\mathcal{F}_{X, X', 1}(\mathcal{G}_a^1))$. -/
theorem rademacherComplexity_boundedAmplificationBall_eq_one_of_bdd {n d k : ℕ} (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hbdd : ∃ C, ∀ v ∈ sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a),
      ∀ i : Fin n, |v i| ≤ C) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) =
      ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let H₁ := sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a)
  have hne : H₁.Nonempty :=
    (sampleDistanceVectors_nonempty_iff X X' ϕ _).mpr ⟨0, zero_mem_boundedAmplificationBall ha⟩
  rw [sampleDistanceVectors_boundedAmplificationBall_eq_sum X X' ϕ ha,
    rademacherComplexity_smul_of_nonneg (inv_nonneg.mpr hk_pos.le),
    rademacherComplexity_sum (fun _ ↦ H₁) (fun _ ↦ hne) (fun _ ↦ hbdd),
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hk_pos.ne']

/-- Embedding-width invariance $\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G}_a^k)) =
\mathfrak{R}(\mathcal{F}_{X, X', 1}(\mathcal{G}_a^1))$ for any $L$-Lipschitz nonlinearity $\phi$
and any $k > 0$, $a \ge 0$. -/
theorem rademacherComplexity_boundedAmplificationBall_eq_one {n d k : ℕ} (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {ϕ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) =
      ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a)) := by
  let b : ℝ := ∑ i : Fin n, (‖rowVec X i‖ + ‖rowVec X' i‖)
  have hb_X : ∀ i : Fin n, ‖rowVec X i‖ ≤ b := fun i ↦
    (le_add_of_nonneg_right (norm_nonneg _)).trans
      (Finset.single_le_sum (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
  have hb_X' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b := fun i ↦
    (le_add_of_nonneg_left (norm_nonneg _)).trans
      (Finset.single_le_sum (fun _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
        (Finset.mem_univ i))
  let ϕ₀ : ℝ → ℝ := fun t ↦ ϕ t - ϕ 0
  have hϕ₀0 : ϕ₀ 0 = 0 := sub_self (ϕ 0)
  have hshift : sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a) =
      sampleDistanceVectors X X' ϕ₀ (boundedAmplificationBall d 1 a) := by
    ext v; simp only [mem_sampleDistanceVectors_iff, inducedDistance_eq_sum]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ by simp [ϕ₀]
  refine rademacherComplexity_boundedAmplificationBall_eq_one_of_bdd hk X X' ϕ ha ?_
  refine ⟨4 * a ^ 2 * b ^ 2 * L ^ 2, fun v hv i ↦ ?_⟩
  rw [hshift] at hv
  obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
  have hbd := inducedDistance_le_of_mem_boundedAmplificationBall (ϕ := ϕ₀) zero_lt_one hϕ₀0 hL
    (fun u v ↦ by simpa [ϕ₀, sub_sub_sub_cancel_right] using hϕlip u v) hA (hb_X i) (hb_X' i)
  exact (abs_of_nonneg hbd.1).trans_le hbd.2

end AdditivityProof

/-! ### Dimension-Free Bounded-Amplification Rademacher Bounds -/

section DimensionFreeBounds

/-- Ambient-dimension-reduced bounded-amplification Rademacher bound (retaining $\min(d, 2n)$
inside the leading logarithm when $d > 0$):
$\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G}_a^k)) \le \frac{1}{n} +
768 \sqrt{\log(2 \min(d, 2n))} \frac{a^2 b^2 L^2}{\sqrt{n}} \log(16 n b^2 a^2 L^2 + 2)$. -/
theorem rademacherComplexity_boundedAmplificationBall_le_min_dim {n d k : ℕ} (hn : 0 < n)
    (hd : 0 < d) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ))) * (a ^ 2 * b ^ 2 * L ^ 2) /
          Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
  rw [rademacherComplexity_boundedAmplificationBall_eq_one hk X X' hL hϕlip ha]
  let T₁ := sampleDistanceVectors X X' ϕ (boundedAmplificationBall d 1 a)
  let T₂ := sampleDistanceVectors X X' ϕ (spectralColL2L1Ball d 1 a a)
  have hsub : T₁ ⊆ T₂ := by
    intro v hv
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
    refine (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr ⟨A, ?_, rfl⟩
    simpa using boundedAmplificationBall_subset_spectralColL2L1Ball hA
  have hbdd : ∃ C, ∀ g ∈ T₂, ∀ i : Fin n, |g i| ≤ C := by
    refine ⟨4 * b ^ 2 * a ^ 2 * L ^ 2, fun g hg i ↦ ?_⟩
    obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hg
    have hA_op : Matrix.spectralNorm A ≤ a := (mem_spectralColL2L1Ball_iff.mp hA).2
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤ 2 * (b * a * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [abs_of_nonneg (inducedDistance_nonneg _ _ _ _), inducedDistance_def, normalizedSqDist_def,
      Nat.cast_one, inv_one, one_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) hdiff 2).trans_eq (by ring)
  have hmono : ProbabilityTheory.rademacherComplexity T₁ ≤
      ProbabilityTheory.rademacherComplexity T₂ := by
    have heq1 : ProbabilityTheory.rademacherComplexity T₁ =
        ProbabilityTheory.empiricalRademacherComplexity T₁ id := by
      simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity T₁ id
        |>.symm)
    have heq2 : ProbabilityTheory.rademacherComplexity T₂ =
        ProbabilityTheory.empiricalRademacherComplexity T₂ id := by
      simpa using (ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity T₂ id
        |>.symm)
    rw [heq1, heq2]
    exact ProbabilityTheory.empiricalRademacherComplexity_mono hsub hbdd
  have hthm := rademacherComplexity_spectralColL2L1Ball_le_min_dim hn hd zero_lt_one
    X X' hb hX hX' hϕ0 hL hϕlip ha ha
  refine hmono.trans (hthm.trans_eq ?_)
  simp only [Nat.cast_one, mul_one, one_mul, div_one]; ring

/-- Dimension-free bounded-amplification Rademacher complexity bound (free of both ambient
dimension $d$ and embedding width $k$):
$\mathfrak{R}(\mathcal{F}_{X, X', k}(\mathcal{G}_a^k)) \le \frac{1}{n} +
768 \sqrt{\log(4 n)} \frac{a^2 b^2 L^2}{\sqrt{n}} \log(16 n b^2 a^2 L^2 + 2)$. -/
theorem rademacherComplexity_boundedAmplificationBall_le {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a)) ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (4 * n)) * (a ^ 2 * b ^ 2 * L ^ 2) / Real.sqrt n) *
        Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) := by
  have hlog4n_nn : 0 ≤ Real.log (4 * n) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 4 * n))
  have hlog_arg_nn : 0 ≤ Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2) :=
    Real.log_nonneg (by linarith [show 0 ≤ 16 * (n : ℝ) * b ^ 2 * a ^ 2 * L ^ 2 by positivity])
  rcases eq_or_lt_of_le (Nat.zero_le d) with rfl | hd
  · have hzero : sampleDistanceVectors X X' ϕ (boundedAmplificationBall 0 k a) =
        {(0 : Fin n → ℝ)} := by
      ext v; simp only [mem_sampleDistanceVectors_iff, Set.mem_singleton_iff]
      have h0 : ∀ (A : Matrix (Fin 0) (Fin k) ℝ) (x : EuclideanSpace ℝ (Fin 0)) (j : Fin k),
          ⟪colVec A j, x⟫ = 0 := fun _ _ _ ↦ by simp [PiLp.inner_apply]
      exact ⟨by rintro ⟨A, _, rfl⟩; ext i; rw [inducedDistance_eq_sum]; simp [h0],
             by rintro rfl; refine ⟨0, zero_mem_boundedAmplificationBall ha, ?_⟩;
                ext i; rw [inducedDistance_eq_sum]; simp [h0]⟩
    rw [hzero, ProbabilityTheory.rademacherComplexity_singleton]; positivity
  · refine (rademacherComplexity_boundedAmplificationBall_le_min_dim hn hd hk X X' hb hX hX'
      hϕ0 hL hϕlip ha).trans ?_
    have hmin_pos : 0 < min d (2 * n) := lt_min hd (by omega)
    have h2min_pos : (0 : ℝ) < 2 * ((min d (2 * n) : ℕ) : ℝ) := by positivity
    have h2min_le : (2 * ((min d (2 * n) : ℕ) : ℝ)) ≤ 4 * (n : ℝ) := by
      have hleR : ((min d (2 * n) : ℕ) : ℝ) ≤ 2 * (n : ℝ) :=
        by exact_mod_cast min_le_right d (2 * n)
      linarith
    have hlog_le : Real.log (2 * (min d (2 * n) : ℕ)) ≤ Real.log (4 * n) :=
      Real.log_le_log h2min_pos h2min_le
    gcongr

end DimensionFreeBounds

/-! ### Multi-Layer Feature-Map Reductions -/

section MultiLayerNetworks

/-- Sample distance vectors after a fixed feature map $g : \mathbb{R}^d \to \mathbb{R}^{d'}$
representing lower network layers coincide with `sampleDistanceVectors` on the transformed sample
matrices $Y, Y' \in \mathbb{R}^{n \times d'}$. -/
theorem sampleDistanceVectors_composedEmbedding_eq {n d d' k : ℕ}
    (X X' : Matrix (Fin n) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d') (Fin k) ℝ)) :
    {v : Fin n → ℝ | ∃ A ∈ 𝒢,
      v = fun i ↦ normalizedSqDist k
        (singleLayerEmbedding ϕ A (g (rowVec X i)))
        (singleLayerEmbedding ϕ A (g (rowVec X' i)))} =
      sampleDistanceVectors
        (Matrix.of fun i r ↦ (g (rowVec X i)).ofLp r)
        (Matrix.of fun i r ↦ (g (rowVec X' i)).ofLp r) ϕ 𝒢 := by
  let Y : Matrix (Fin n) (Fin d') ℝ := Matrix.of fun i r ↦ (g (rowVec X i)).ofLp r
  let Y' : Matrix (Fin n) (Fin d') ℝ := Matrix.of fun i r ↦ (g (rowVec X' i)).ofLp r
  have hY : ∀ i : Fin n, rowVec Y i = g (rowVec X i) := fun i ↦ by ext r; simp [rowVec_apply, Y]
  have hY' : ∀ i : Fin n, rowVec Y' i = g (rowVec X' i) := fun i ↦ by
    ext r; simp [rowVec_apply, Y']
  have hfn : ∀ A : Matrix (Fin d') (Fin k) ℝ,
      (fun i ↦ normalizedSqDist k
        (singleLayerEmbedding ϕ A (g (rowVec X i)))
        (singleLayerEmbedding ϕ A (g (rowVec X' i)))) =
      fun i ↦ inducedDistance ϕ A (rowVec Y i) (rowVec Y' i) := fun A ↦ by
    ext i; rw [inducedDistance_def, hY i, hY' i]
  ext v; simp only [Set.mem_ofPred_eq, mem_sampleDistanceVectors_iff]
  exact exists_congr fun A ↦ and_congr_right fun _ ↦ by rw [hfn A]

/-- Multi-layer bounded-amplification Rademacher complexity bound: for any lower-layer feature map
$g : \mathbb{R}^d \to \mathbb{R}^{d'}$ mapping the $b$-ball into the $B_g$-ball followed by a
final layer $A \in \mathcal{G}_a^k$ with nonlinearity $\phi$, the Rademacher complexity is bounded
independently of $d$, $d'$, and $k$, depending on the final layer solely through $\|A\|_{2,\infty}
\le a$. -/
theorem rademacherComplexity_composedEmbedding_boundedAmplification_le {n d d' k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b Bg : ℝ}
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
    (hBg : 0 ≤ Bg) (hg : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ b → ‖g x‖ ≤ Bg)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|) {a : ℝ} (ha : 0 ≤ a) :
    ProbabilityTheory.rademacherComplexity
        {v : Fin n → ℝ | ∃ A ∈ boundedAmplificationBall d' k a,
          v = fun i ↦ normalizedSqDist k
            (singleLayerEmbedding ϕ A (g (rowVec X i)))
            (singleLayerEmbedding ϕ A (g (rowVec X' i)))} ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (4 * n)) * (a ^ 2 * Bg ^ 2 * L ^ 2) / Real.sqrt n) *
        Real.log (16 * n * Bg ^ 2 * a ^ 2 * L ^ 2 + 2) := by
  rw [sampleDistanceVectors_composedEmbedding_eq]
  let Y : Matrix (Fin n) (Fin d') ℝ := Matrix.of fun i r ↦ (g (rowVec X i)).ofLp r
  let Y' : Matrix (Fin n) (Fin d') ℝ := Matrix.of fun i r ↦ (g (rowVec X' i)).ofLp r
  have hY : ∀ i : Fin n, ‖rowVec Y i‖ ≤ Bg := fun i ↦ by
    have heq : rowVec Y i = g (rowVec X i) := by ext r; simp [rowVec_apply, Y]
    rw [heq]; exact hg _ (hX i)
  have hY' : ∀ i : Fin n, ‖rowVec Y' i‖ ≤ Bg := fun i ↦ by
    have heq : rowVec Y' i = g (rowVec X' i) := by ext r; simp [rowVec_apply, Y']
    rw [heq]; exact hg _ (hX' i)
  exact rademacherComplexity_boundedAmplificationBall_le hn hk Y Y' hBg hY hY' hϕ0 hL hϕlip ha

/-- Concrete two-layer metric-learning Rademacher bound with fixed spectrally bounded first layer
$A_1 \in \mathbb{R}^{d \times d'}$ ($\|A_1\|_{\mathrm{op}} \le a'_1$) and bounded-amplification
output layer $A_2 \in \mathcal{G}_{a_2}^k$, completely free of $d$, $d'$, and $k$. -/
theorem rademacherComplexity_twoLayer_boundedAmplification_le {n d d' k : ℕ}
    (hn : 0 < n) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ i : Fin n, ‖rowVec X i‖ ≤ b) (hX' : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b)
    {ϕ₁ : ℝ → ℝ} (hϕ₁0 : ϕ₁ 0 = 0) {L₁ : ℝ} (hL₁ : 0 ≤ L₁)
    (hϕ₁lip : ∀ u v : ℝ, |ϕ₁ u - ϕ₁ v| ≤ L₁ * |u - v|)
    {A₁ : Matrix (Fin d) (Fin d') ℝ} {a₁' : ℝ} (hA₁ : Matrix.spectralNorm A₁ ≤ a₁')
    {ϕ₂ : ℝ → ℝ} (hϕ₂0 : ϕ₂ 0 = 0) {L₂ : ℝ} (hL₂ : 0 ≤ L₂)
    (hϕ₂lip : ∀ u v : ℝ, |ϕ₂ u - ϕ₂ v| ≤ L₂ * |u - v|)
    {a₂ : ℝ} (ha₂ : 0 ≤ a₂) :
    ProbabilityTheory.rademacherComplexity
        {v : Fin n → ℝ | ∃ A₂ ∈ boundedAmplificationBall d' k a₂,
          v = fun i ↦ normalizedSqDist k
            (singleLayerEmbedding ϕ₂ A₂ (singleLayerEmbedding ϕ₁ A₁ (rowVec X i)))
            (singleLayerEmbedding ϕ₂ A₂ (singleLayerEmbedding ϕ₁ A₁ (rowVec X' i)))} ≤
      (n : ℝ)⁻¹ +
        (768 * Real.sqrt (Real.log (4 * n)) *
          (a₂ ^ 2 * (b * a₁' * L₁) ^ 2 * L₂ ^ 2) / Real.sqrt n) *
        Real.log (16 * n * (b * a₁' * L₁) ^ 2 * a₂ ^ 2 * L₂ ^ 2 + 2) := by
  have ha₁'_nn : 0 ≤ a₁' := (Matrix.spectralNorm_nonneg A₁).trans hA₁
  exact rademacherComplexity_composedEmbedding_boundedAmplification_le hn hk X X' hX hX'
    (singleLayerEmbedding ϕ₁ A₁) (by positivity)
    (fun _ hx ↦ norm_singleLayerEmbedding_le_of_le hϕ₁0 hL₁ hϕ₁lip hA₁ hx)
    hϕ₂0 hL₂ hϕ₂lip ha₂

end MultiLayerNetworks

/-! ### Normalization by $k$: Monotonicity Under Multiples and Strict Expressivity Growth -/

section MetricNormalization

/-- Column-repetition inclusion along multiples of the embedding width: for $m > 0$, $k > 0$, and
$a \ge 0$, $\mathcal{F}_{X, X', k}(\mathcal{G}_a^k) \subseteq
\mathcal{F}_{X, X', m k}(\mathcal{G}_a^{m k})$. -/
theorem sampleDistanceVectors_boundedAmplificationBall_mono_mul {n d k m : ℕ}
    (hm : 0 < m) (hk : 0 < k) (X X' : Matrix (Fin n) (Fin d) ℝ) (ϕ : ℝ → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    sampleDistanceVectors X X' ϕ (boundedAmplificationBall d k a) ⊆
      sampleDistanceVectors X X' ϕ (boundedAmplificationBall d (m * k) a) := by
  intro v hv
  obtain ⟨A, hA, rfl⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp hv
  have hA' : ∀ j : Fin k, A.colL2Norm j ≤ a :=
    (A.maxColEuclideanNorm_le_iff_colL2Norm ha).mp (mem_boundedAmplificationBall_iff.mp hA)
  let e : Fin m × Fin k ≃ Fin (m * k) := finProdFinEquiv
  let B : Matrix (Fin d) (Fin (m * k)) ℝ := Matrix.of fun r j ↦ A r (e.symm j).2
  have hB_mem : B ∈ boundedAmplificationBall d (m * k) a := by
    rw [mem_boundedAmplificationBall_iff]
    refine (B.maxColEuclideanNorm_le_iff_colL2Norm ha).mpr fun j ↦ ?_
    have hcol : B.colL2Norm j = A.colL2Norm (e.symm j).2 := by
      rw [Matrix.colL2Norm_eq_sqrt_sum, Matrix.colL2Norm_eq_sqrt_sum]; rfl
    exact hcol ▸ hA' (e.symm j).2
  have hB_col : ∀ p : Fin m × Fin k, colVec B (e p) = colVec A p.2 := fun p ↦ by
    ext r; simp [colVec_apply, B]
  refine (mem_sampleDistanceVectors_iff _ _ _ _ _).mpr ⟨B, hB_mem, funext fun i ↦ ?_⟩
  rw [inducedDistance_eq_sum, inducedDistance_eq_sum]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsum_eq :
      (∑ j : Fin (m * k), (ϕ ⟪colVec B j, rowVec X i⟫ - ϕ ⟪colVec B j, rowVec X' i⟫) ^ 2) =
        (m : ℝ) * ∑ j : Fin k,
          (ϕ ⟪colVec A j, rowVec X i⟫ - ϕ ⟪colVec A j, rowVec X' i⟫) ^ 2 := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
    simp_rw [hB_col]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hsum_eq, Nat.cast_mul]; field_simp

/-- Strict expressivity growth of $\mathcal{F}_{X, X', k}(\mathcal{G}_a^k)$ with $k$: on $n = 3$
sample pairs in $\mathbb{R}^2$ bounded by $b = \sqrt{2}$ with $\phi = \mathrm{id}$ and $a = 1$,
$\mathcal{F}_{X, X', 1}(\mathcal{G}_1^1) \subsetneq \mathcal{F}_{X, X', 2}(\mathcal{G}_1^2)$. -/
theorem exists_strict_growth_sampleDistanceVectors :
    ∃ (X X' : Matrix (Fin 3) (Fin 2) ℝ),
      (∀ i : Fin 3, ‖rowVec X i‖ ≤ Real.sqrt 2) ∧
      (∀ i : Fin 3, ‖rowVec X' i‖ ≤ Real.sqrt 2) ∧
      sampleDistanceVectors X X' id (boundedAmplificationBall 2 1 1) ⊂
        sampleDistanceVectors X X' id (boundedAmplificationBall 2 2 1) := by
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 0 then 0 else 1)
    else 1
  let X' : Matrix (Fin 3) (Fin 2) ℝ := 0
  have hX_norm : ∀ i : Fin 3, ‖rowVec X i‖ ≤ Real.sqrt 2 := fun i ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [norm_rowVec_sq, Real.sq_sqrt zero_le_two, Fin.sum_univ_two]; fin_cases i <;> norm_num [X]
  have hX'_norm : ∀ i : Fin 3, ‖rowVec X' i‖ ≤ Real.sqrt 2 := fun i ↦ by
    refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [norm_rowVec_sq, Real.sq_sqrt zero_le_two, Fin.sum_univ_two]; fin_cases i <;> norm_num [X']
  have hsub : sampleDistanceVectors X X' id (boundedAmplificationBall 2 1 1) ⊆
      sampleDistanceVectors X X' id (boundedAmplificationBall 2 2 1) := by
    simpa using sampleDistanceVectors_boundedAmplificationBall_mono_mul
      (m := 2) (k := 1) two_pos zero_lt_one X X' id zero_le_one
  refine ⟨X, X', hX_norm, hX'_norm, Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩⟩
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hA₂_mem : A₂ ∈ boundedAmplificationBall 2 2 1 := by
    rw [mem_boundedAmplificationBall_iff]
    refine (A₂.maxColEuclideanNorm_le_iff_colL2Norm zero_le_one).mpr fun j ↦ ?_
    rw [Matrix.colL2Norm_eq_sqrt_sum, Fin.sum_univ_two]
    fin_cases j <;> norm_num [A₂, Matrix.one_apply]
  let v : Fin 3 → ℝ := fun i ↦ inducedDistance id A₂ (rowVec X i) (rowVec X' i)
  have hv_mem2 : v ∈ sampleDistanceVectors X X' id (boundedAmplificationBall 2 2 1) :=
    ⟨A₂, hA₂_mem, rfl⟩
  have hinner : ∀ (i : Fin 3) (j : Fin 2), ⟪colVec A₂ j, rowVec X i⟫ = X i j ∧
      ⟪colVec A₂ j, rowVec X' i⟫ = 0 := fun i j ↦
    ⟨by rw [PiLp.inner_apply, Fin.sum_univ_two]; fin_cases j <;> simp [A₂],
     by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X']⟩
  have hv_vals : v 0 = 1 / 2 ∧ v 1 = 1 / 2 ∧ v 2 = 1 :=
    ⟨by dsimp [v]; rw [inducedDistance_eq_sum, Fin.sum_univ_two, (hinner 0 0).1, (hinner 0 0).2,
          (hinner 0 1).1, (hinner 0 1).2]; norm_num [X],
     by dsimp [v]; rw [inducedDistance_eq_sum, Fin.sum_univ_two, (hinner 1 0).1, (hinner 1 0).2,
          (hinner 1 1).1, (hinner 1 1).2]; norm_num [X],
     by dsimp [v]; rw [inducedDistance_eq_sum, Fin.sum_univ_two, (hinner 2 0).1, (hinner 2 0).2,
          (hinner 2 1).1, (hinner 2 1).2]; norm_num [X]⟩
  obtain ⟨B, _, hB_eq⟩ := (mem_sampleDistanceVectors_iff _ _ _ _ _).mp (hEq.symm ▸ hv_mem2)
  let u₀ : ℝ := B 0 0
  let u₁ : ℝ := B 1 0
  have hB_eval : ∀ i : Fin 3, v i = (u₀ * X i 0 + u₁ * X i 1) ^ 2 := fun i ↦ by
    have h := congrFun hB_eq i
    rw [inducedDistance_eq_sum, Fin.sum_univ_one] at h
    have hx : ⟪colVec B 0, rowVec X i⟫ = u₀ * X i 0 + u₁ * X i 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀, u₁, mul_comm]
    have hx' : ⟪colVec B 0, rowVec X' i⟫ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [X']
    rw [hx, hx'] at h; simpa using h
  have hu0_sq : u₀ ^ 2 = 1 / 2 := by
    have h := hB_eval 0; norm_num [X] at h; exact h.symm.trans hv_vals.1
  have hu1_sq : u₁ ^ 2 = 1 / 2 := by
    have h := hB_eval 1; norm_num [X] at h; exact h.symm.trans hv_vals.2.1
  have hsum_sq : (u₀ + u₁) ^ 2 = 1 := by
    have h := hB_eval 2; norm_num [X] at h; exact h.symm.trans hv_vals.2.2
  have hexp_sq : (u₀ + u₁) ^ 2 = u₀ ^ 2 + 2 * (u₀ * u₁) + u₁ ^ 2 := by ring
  have hprod0 : u₀ * u₁ = 0 := by linarith
  have hsq_prod : (u₀ * u₁) ^ 2 = 1 / 4 := by
    calc (u₀ * u₁) ^ 2 = u₀ ^ 2 * u₁ ^ 2 := by ring
      _ = (1 / 2) * (1 / 2) := by rw [hu0_sq, hu1_sq]
      _ = 1 / 4 := by norm_num
  rw [hprod0] at hsq_prod; norm_num at hsq_prod

end MetricNormalization

/-! ### End-to-End PAC Generalization Bounds (Sparse & Bounded-Amplification Regimes) -/

section PACGeneralizationBounds

private lemma absEmpirical_lossClass_le_four_mul_rademacher {n d k : ℕ} (hn : 0 < n)
    {Y : Type*} (ϕ : ℝ → ℝ) (hϕ0 : ϕ 0 = 0)
    (ℓ : ℝ → Y → ℝ) (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) (h0𝒢 : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ 𝒢)
    (z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y)
    (hbdd : ∃ C, ∀ A ∈ 𝒢, ∀ i : Fin n, inducedDistance ϕ A (z i).1.1 (z i).1.2 ≤ C) :
    let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
    let 𝒢loss : Set (α → ℝ) :=
      (fun (A : Matrix (Fin d) (Fin k) ℝ) (p : α) ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) '' 𝒢
    ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢loss z ≤
      4 * Lℓ * ProbabilityTheory.rademacherComplexity
        (sampleDistanceVectors
          (Matrix.of fun i r ↦ (z i).1.1.ofLp r)
          (Matrix.of fun i r ↦ (z i).1.2.ofLp r) ϕ 𝒢) +
        Real.sqrt (2 * Real.log 2 / n) := by
  intro α 𝒢loss
  let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.1.ofLp r
  let X' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.2.ofLp r
  have hX_row : ∀ i : Fin n, rowVec X i = (z i).1.1 := fun i ↦ by ext r; simp [rowVec_apply, X]
  have hX'_row : ∀ i : Fin n, rowVec X' i = (z i).1.2 := fun i ↦ by ext r; simp [rowVec_apply, X']
  let ℱ_lift : Set (α → ℝ) := {g | ∃ A ∈ 𝒢, g = fun p ↦ inducedDistance ϕ A p.1.1 p.1.2}
  let ψ : α → ℝ → ℝ := fun p ρ ↦ ℓ ρ p.2
  have h0_lift : (0 : α → ℝ) ∈ ℱ_lift := by
    refine ⟨0, h0𝒢, ?_⟩; ext p
    change 0 = inducedDistance ϕ 0 p.1.1 p.1.2; rw [inducedDistance_eq_sum]
    have h0col : ∀ (x : EuclideanSpace ℝ (Fin d)) (j : Fin k),
        ⟪colVec (0 : Matrix (Fin d) (Fin k) ℝ) j, x⟫ = 0 := fun _ _ ↦ by
      rw [PiLp.inner_apply]; simp [colVec_apply]
    simp [h0col, hϕ0]
  obtain ⟨C, hC⟩ := hbdd
  have hℱ_bdd_z : ∀ f ∈ ℱ_lift, ∀ i : Fin n, |f (z i)| ≤ C := by
    rintro _ ⟨A, hA, rfl⟩ i
    exact (abs_of_nonneg (inducedDistance_nonneg ϕ A (z i).1.1 (z i).1.2)).trans_le (hC A hA i)
  have hclass_eq : 𝒢loss = {g : α → ℝ | ∃ f ∈ ℱ_lift, g = fun a ↦ ψ a (f a)} := by
    ext g; simp only [𝒢loss, Set.mem_image, Set.mem_ofPred_eq, ℱ_lift, ψ]
    exact ⟨by rintro ⟨A, hA, rfl⟩; exact ⟨_, ⟨A, hA, rfl⟩, rfl⟩,
           by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; exact ⟨A, hA, rfl⟩⟩
  have hψ0 : ∀ p : α, |ψ p 0| ≤ 1 := fun p ↦
    abs_le.mpr ⟨by linarith [(hℓbdd 0 p.2).1], (hℓbdd 0 p.2).2⟩
  have hcomp := absEmpiricalRademacherComplexity_comp_coord_lipschitz_le hn h0_lift
    ⟨C, hℱ_bdd_z⟩ hLℓ zero_le_one ψ hψ0 (fun p ρ₁ ρ₂ ↦ hℓlip ρ₁ ρ₂ p.2)
  rw [← hclass_eq, one_mul] at hcomp
  let T := sampleDistanceVectors X X' ϕ 𝒢
  have habs_le_two : ProbabilityTheory.absEmpiricalRademacherComplexity ℱ_lift z ≤
      2 * ProbabilityTheory.rademacherComplexity T := by
    have himg : (fun f : α → ℝ ↦ fun i : Fin n ↦ f (z i)) '' ℱ_lift = T := by
      ext v
      simp only [Set.mem_image, ℱ_lift, Set.mem_ofPred_eq, T, mem_sampleDistanceVectors_iff]
      exact ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩;
                exact ⟨A, hA, funext fun i ↦ by rw [hX_row i, hX'_row i]⟩,
             by rintro ⟨A, hA, rfl⟩;
                exact ⟨_, ⟨A, hA, rfl⟩, funext fun i ↦ by rw [hX_row i, hX'_row i]⟩⟩
    have h0_vec : (0 : Fin n → ℝ) ∈ T := by rw [← himg]; exact ⟨0, h0_lift, rfl⟩
    have hvec_bdd : ∀ v ∈ T, ∀ i : Fin n, |v i| ≤ C := by
      rw [← himg]; rintro _ ⟨f, hf, rfl⟩ i; exact hℱ_bdd_z f hf i
    have hae := ProbabilityTheory.absEmpiricalRademacherComplexity_eq_absRademacherComplexity
      ℱ_lift z
    have hae_id : ProbabilityTheory.absRademacherComplexity T =
        ProbabilityTheory.absEmpiricalRademacherComplexity T id := by
      simpa using (ProbabilityTheory.absEmpiricalRademacherComplexity_eq_absRademacherComplexity
        T id).symm
    have he_id : ProbabilityTheory.empiricalRademacherComplexity T id =
        ProbabilityTheory.rademacherComplexity T := by
      simpa using ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity T id
    rw [hae, himg, hae_id, ← he_id]
    exact ProbabilityTheory.absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem h0_vec
      hvec_bdd id
  calc ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢loss z
      ≤ 2 * Lℓ * ProbabilityTheory.absEmpiricalRademacherComplexity ℱ_lift z +
          Real.sqrt (2 * Real.log 2 / n) := hcomp
    _ ≤ 2 * Lℓ * (2 * ProbabilityTheory.rademacherComplexity T) +
          Real.sqrt (2 * Real.log 2 / n) := by gcongr
    _ = 4 * Lℓ * ProbabilityTheory.rademacherComplexity T +
          Real.sqrt (2 * Real.log 2 / n) := by ring

private lemma absPopulation_lossClass_le_of_sample_rademacher {n d k : ℕ} (hn : 0 < n)
    {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] {b : ℝ} (hsupp : ∀ᵐ p ∂P, ‖p.1.1‖ ≤ b ∧ ‖p.1.2‖ ≤ b)
    (ϕ : ℝ → ℝ) (hϕ0 : ϕ 0 = 0)
    (ℓ : ℝ → Y → ℝ) (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ)) (h0𝒢 : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ 𝒢)
    (hbdd_b : ∃ C, ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ∀ A ∈ 𝒢, ∀ i : Fin n, inducedDistance ϕ A (rowVec X i) (rowVec X' i) ≤ C)
    {R : ℝ}
    (hRad : ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) ≤ R) :
    let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
    let 𝒢loss : Set (α → ℝ) :=
      (fun (A : Matrix (Fin d) (Fin k) ℝ) (p : α) ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) '' 𝒢
    ProbabilityTheory.absPopulationRademacherComplexity (Fin n) P 𝒢loss ≤
      4 * Lℓ * R + Real.sqrt (2 * Real.log 2 / n) := by
  intro α 𝒢loss
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have hPn_ae : ∀ᵐ z ∂Pn, ∀ i : Fin n, ‖(z i).1.1‖ ≤ b ∧ ‖(z i).1.2‖ ≤ b :=
    ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hsupp)
  obtain ⟨C, hC⟩ := hbdd_b
  let K : ℝ := 4 * Lℓ * R + Real.sqrt (2 * Real.log 2 / n)
  have hpt : ∀ᵐ z ∂Pn, ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢loss z ≤ K := by
    filter_upwards [hPn_ae] with z hz
    let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.1.ofLp r
    let X' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (z i).1.2.ofLp r
    have hX_row : ∀ i : Fin n, rowVec X i = (z i).1.1 := fun i ↦ by ext r; simp [rowVec_apply, X]
    have hX'_row : ∀ i : Fin n, rowVec X' i = (z i).1.2 := fun i ↦ by
      ext r; simp [rowVec_apply, X']
    have hXz : ∀ i : Fin n, ‖rowVec X i‖ ≤ b := fun i ↦ by rw [hX_row i]; exact (hz i).1
    have hX'z : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b := fun i ↦ by rw [hX'_row i]; exact (hz i).2
    have hbdd_z : ∃ C₀, ∀ A ∈ 𝒢, ∀ i : Fin n, inducedDistance ϕ A (z i).1.1 (z i).1.2 ≤ C₀ :=
      ⟨C, fun A hA i ↦ by rw [← hX_row i, ← hX'_row i]; exact hC X X' hXz hX'z A hA i⟩
    have hstep := absEmpirical_lossClass_le_four_mul_rademacher hn ϕ hϕ0 ℓ hℓbdd hLℓ hℓlip
      𝒢 h0𝒢 z hbdd_z
    exact hstep.trans (add_le_add (mul_le_mul_of_nonneg_left (hRad X X' hXz hX'z) (by positivity))
      le_rfl)
  rw [ProbabilityTheory.absPopulationRademacherComplexity_def]
  calc ∫ z : Fin n → α, ProbabilityTheory.absEmpiricalRademacherComplexity 𝒢loss z ∂Pn
      ≤ ∫ _ : Fin n → α, K ∂Pn :=
        integral_mono_of_nonneg
          (ae_of_all Pn fun z ↦ ProbabilityTheory.absEmpiricalRademacherComplexity_nonneg 𝒢loss z)
          (integrable_const K) hpt
    _ = K := by rw [integral_const, probReal_univ, one_smul]

private lemma population_lossClass_le_of_dist_bdd {n d k : ℕ}
    {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ)
    (ℓ : ℝ → Y → ℝ) (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ))
    (hdist_bdd : ∃ C, ∀ᵐ p ∂P, ∀ A ∈ 𝒢, inducedDistance ϕ A p.1.1 p.1.2 ≤ C) :
    let α := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y
    let 𝒢loss : Set (α → ℝ) :=
      (fun (A : Matrix (Fin d) (Fin k) ℝ) (p : α) ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2) '' 𝒢
    ProbabilityTheory.populationRademacherComplexity (Fin n) P 𝒢loss ≤
      Lℓ * ProbabilityTheory.populationRademacherComplexity (Fin n) (P.map Prod.fst)
        (embeddingDistanceClass ϕ 𝒢) := by
  intro α 𝒢loss
  let β := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let P₁ : Measure β := P.map Prod.fst
  have : IsProbabilityMeasure P₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  let fromEucl : EuclideanSpace ℝ (Fin d × Fin k) → Matrix (Fin d) (Fin k) ℝ :=
    fun v i j ↦ v.ofLp (i, j)
  have hfrom_cont : Continuous fromEucl :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      PiLp.continuous_apply 2 (fun _ : Fin d × Fin k ↦ ℝ) (i, j)
  have hℓ_cont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y) := fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lℓ) fun ρ₁ ρ₂ ↦ by
      rw [Real.coe_toNNReal Lℓ hLℓ, Real.dist_eq, Real.dist_eq]; exact hℓlip ρ₁ ρ₂ y).continuous
  have hcont_pair : ∀ A : Matrix (Fin d) (Fin k) ℝ,
      Continuous (fun q : β ↦ inducedDistance ϕ A q.1 q.2) := fun A ↦ by
    have heq : (fun q : β ↦ inducedDistance ϕ A q.1 q.2) =
        fun q ↦ (k : ℝ)⁻¹ * ∑ j : Fin k, (ϕ ⟪colVec A j, q.1⟫ - ϕ ⟪colVec A j, q.2⟫) ^ 2 :=
      funext fun q ↦ inducedDistance_eq_sum ϕ A q.1 q.2
    rw [heq]; fun_prop
  have hgloss_sep : ProbabilityTheory.HasCountablePointwiseDense 𝒢loss := by
    have hgloss_eq : 𝒢loss = (fun (v : EuclideanSpace ℝ (Fin d × Fin k)) (p : α) ↦
        ℓ (inducedDistance ϕ (fromEucl v) p.1.1 p.1.2) p.2) '' (fromEucl ⁻¹' 𝒢) := by
      ext g; simp only [Set.mem_image, Set.mem_preimage, 𝒢loss]
      exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨(EuclideanSpace.equiv (Fin d × Fin k) ℝ).symm fun q ↦ A q.1 q.2,
        hA, h⟩, fun ⟨v, hv, h⟩ ↦ ⟨fromEucl v, hv, h⟩⟩
    rw [hgloss_eq]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous (fromEucl ⁻¹' 𝒢) _
      fun p ↦ (hℓ_cont p.2).comp ((continuous_inducedDistance hϕ p.1.1 p.1.2).comp hfrom_cont)
  obtain ⟨ℒ₀, hℒ₀_sub, hℒ₀_cnt, hℒ₀_lim⟩ := hgloss_sep
  have hgloss_bdd : ∀ g ∈ 𝒢loss, ∀ p : α, |g p| ≤ (1 : ℝ) := by
    rintro _ ⟨A, _, rfl⟩ p
    have hp := hℓbdd (inducedDistance ϕ A p.1.1 p.1.2) p.2
    change |ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2| ≤ 1
    exact abs_le.mpr ⟨by linarith [hp.1], hp.2⟩
  have hℒ₀_meas : ∀ g ∈ ℒ₀, Measurable g := by
    intro g hg
    obtain ⟨A, _, rfl⟩ := hℒ₀_sub hg
    exact hℓmeas.comp (((hcont_pair A).measurable.comp measurable_fst).prodMk measurable_snd)
  have hint_loss : Integrable (ProbabilityTheory.empiricalRademacherComplexity 𝒢loss) Pn :=
    (ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd P hℒ₀_cnt hℒ₀_meas
      zero_le_one (fun g hg p ↦ hgloss_bdd g (hℒ₀_sub hg) p)).congr
      (ae_of_all Pn fun z ↦
        (ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense hℒ₀_sub hgloss_bdd
          hℒ₀_lim z).symm)
  obtain ⟨C₀, hC₀_ae⟩ := hdist_bdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hC_ae : ∀ᵐ p ∂P, ∀ A ∈ 𝒢, inducedDistance ϕ A p.1.1 p.1.2 ≤ C :=
    hC₀_ae.mono fun p hp A hA ↦ (hp A hA).trans (le_max_left C₀ 0)
  have hemb_sep : ProbabilityTheory.HasCountablePointwiseDense (embeddingDistanceClass ϕ 𝒢) := by
    have hemb_eq : embeddingDistanceClass ϕ 𝒢 =
        (fun (v : EuclideanSpace ℝ (Fin d × Fin k)) (q : β) ↦
          inducedDistance ϕ (fromEucl v) q.1 q.2) '' (fromEucl ⁻¹' 𝒢) := by
      ext f; simp only [mem_embeddingDistanceClass_iff, Set.mem_image, Set.mem_preimage]
      exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨(EuclideanSpace.equiv (Fin d × Fin k) ℝ).symm fun r ↦ A r.1 r.2,
        hA, h.symm⟩, fun ⟨v, hv, h⟩ ↦ ⟨fromEucl v, hv, h.symm⟩⟩
    rw [hemb_eq]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous (fromEucl ⁻¹' 𝒢) _
      fun q ↦ (continuous_inducedDistance hϕ q.1 q.2).comp hfrom_cont
  obtain ⟨𝒟₀, h𝒟₀_sub, h𝒟₀_cnt, h𝒟₀_lim⟩ := hemb_sep
  have h𝒟₀_meas : ∀ f ∈ 𝒟₀, Measurable f := by
    intro f hf
    obtain ⟨A, _, rfl⟩ := (mem_embeddingDistanceClass_iff _ _ _).mp (h𝒟₀_sub hf)
    exact (hcont_pair A).measurable
  let E : Set β := {q : β | ∀ f ∈ 𝒟₀, f q ≤ C}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ f ∈ 𝒟₀, {q : β | f q ≤ C} := by ext q; simp [E]
    rw [hE_eq]
    exact MeasurableSet.biInter h𝒟₀_cnt fun f hf ↦ measurableSet_le (h𝒟₀_meas f hf) measurable_const
  have hE_iff : ∀ q : β, q ∈ E ↔ ∀ A ∈ 𝒢, inducedDistance ϕ A q.1 q.2 ≤ C := fun q ↦ by
    constructor
    · intro hq A hA
      obtain ⟨u, hu, hlim⟩ := h𝒟₀_lim (fun q' ↦ inducedDistance ϕ A q'.1 q'.2) ⟨A, hA, rfl⟩
      exact le_of_tendsto (hlim q) (Eventually.of_forall fun m ↦ hq (u m) (hu m))
    · intro hq f hf
      obtain ⟨A, hA, rfl⟩ := (mem_embeddingDistanceClass_iff _ _ _).mp (h𝒟₀_sub hf)
      exact hq A hA
  have hP₁_E : ∀ᵐ q ∂P₁, q ∈ E :=
    (ae_map_iff measurable_fst.aemeasurable hE_meas).mpr
      (hC_ae.mono fun p hp ↦ (hE_iff p.1).mpr hp)
  have hP₁n_E : ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ P₁), ∀ i : Fin n, x i ∈ E :=
    ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P₁) i).map_eq.symm ▸ hP₁_E)
  have hPn_E : ∀ᵐ z ∂Pn, ∀ i : Fin n, ∀ A ∈ 𝒢, inducedDistance ϕ A (z i).1.1 (z i).1.2 ≤ C :=
    ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq.symm ▸ hC_ae)
  let ℱcut : Set (β → ℝ) := (fun f (q : β) ↦ min C (f q)) '' embeddingDistanceClass ϕ 𝒢
  have hℱcut_sep : ProbabilityTheory.HasCountablePointwiseDense ℱcut := by
    refine ⟨(fun f (q : β) ↦ min C (f q)) '' 𝒟₀, Set.image_mono h𝒟₀_sub, h𝒟₀_cnt.image _, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨u, hu, hlim⟩ := h𝒟₀_lim f hf
    exact ⟨fun m q ↦ min C (u m q), fun m ↦ Set.mem_image_of_mem _ (hu m),
      fun q ↦ tendsto_const_nhds.min (hlim q)⟩
  obtain ⟨𝒞₀, h𝒞₀_sub, h𝒞₀_cnt, h𝒞₀_lim⟩ := hℱcut_sep
  have hℱcut_bdd : ∀ g ∈ ℱcut, ∀ q : β, |g q| ≤ C := by
    rintro _ ⟨_, ⟨A, _, rfl⟩, rfl⟩ q
    have hnn : 0 ≤ min C (inducedDistance ϕ A q.1 q.2) :=
      le_min hC_nn (inducedDistance_nonneg ϕ A q.1 q.2)
    exact (abs_of_nonneg hnn).trans_le (min_le_left _ _)
  have h𝒞₀_meas : ∀ g ∈ 𝒞₀, Measurable g := by
    intro g hg
    obtain ⟨_, ⟨A, _, rfl⟩, rfl⟩ := h𝒞₀_sub hg
    exact measurable_const.min (hcont_pair A).measurable
  have hint_cut : Integrable (ProbabilityTheory.empiricalRademacherComplexity ℱcut)
      (Measure.pi fun _ : Fin n ↦ P₁) :=
    (ProbabilityTheory.integrable_empiricalRademacherComplexity_of_bdd P₁ h𝒞₀_cnt h𝒞₀_meas hC_nn
      (fun g hg q ↦ hℱcut_bdd g (h𝒞₀_sub hg) q)).congr
      (ae_of_all _ fun x ↦
        (ProbabilityTheory.empiricalRademacherComplexity_eq_of_pointwiseDense h𝒞₀_sub hℱcut_bdd
          h𝒞₀_lim x).symm)
  have hrad_cut_ae :
      ProbabilityTheory.empiricalRademacherComplexity ℱcut =ᵐ[Measure.pi fun _ : Fin n ↦ P₁]
        ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢) := by
    filter_upwards [hP₁n_E] with x hx
    rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity,
      ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]
    congr 1
    ext v; simp only [Set.mem_image, ℱcut, mem_embeddingDistanceClass_iff]
    constructor
    · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, rfl⟩
      refine ⟨fun q ↦ inducedDistance ϕ A q.1 q.2, ⟨A, hA, rfl⟩, funext fun i ↦ ?_⟩
      exact (min_eq_right ((hE_iff (x i)).mp (hx i) A hA)).symm
    · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
      refine ⟨fun q ↦ min C (inducedDistance ϕ A q.1 q.2),
        ⟨fun q ↦ inducedDistance ϕ A q.1 q.2, ⟨A, hA, rfl⟩, rfl⟩, funext fun i ↦ ?_⟩
      exact min_eq_right ((hE_iff (x i)).mp (hx i) A hA)
  have hint_emb : Integrable
      (ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢))
      (Measure.pi fun _ : Fin n ↦ P₁) := hint_cut.congr hrad_cut_ae
  have hmp : MeasurePreserving (fun (z : Fin n → α) (i : Fin n) ↦ (z i).1) Pn
      (Measure.pi fun _ : Fin n ↦ P₁) :=
    MeasureTheory.measurePreserving_pi (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ P₁)
      (fun _ ↦ measurable_fst.measurePreserving P)
  have hint_pull : Integrable
      (fun z : Fin n → α ↦ ProbabilityTheory.empiricalRademacherComplexity
        (embeddingDistanceClass ϕ 𝒢) (fun i ↦ (z i).1)) Pn := by
    have hmap_int : Integrable
        (ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢))
        (Pn.map (fun (z : Fin n → α) (i : Fin n) ↦ (z i).1)) := by
      rwa [hmp.map_eq]
    exact hmap_int.comp_measurable hmp.measurable
  have hint_eq : (∫ z : Fin n → α, ProbabilityTheory.empiricalRademacherComplexity
        (embeddingDistanceClass ϕ 𝒢) (fun i ↦ (z i).1) ∂Pn) =
      ProbabilityTheory.populationRademacherComplexity (Fin n) P₁ (embeddingDistanceClass ϕ 𝒢) := by
    have haesm_map : AEStronglyMeasurable
        (ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢))
        (Pn.map (fun (z : Fin n → α) (i : Fin n) ↦ (z i).1)) :=
      hmp.map_eq.symm ▸ hint_emb.aestronglyMeasurable
    rw [ProbabilityTheory.populationRademacherComplexity_def, ← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable haesm_map]
  have hpt : ∀ᵐ z ∂Pn, ProbabilityTheory.empiricalRademacherComplexity 𝒢loss z ≤
      Lℓ * ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢)
        (fun i ↦ (z i).1) := by
    filter_upwards [hPn_E] with z hz
    have hloss_set : 𝒢loss = {f : α → ℝ | ∃ A ∈ 𝒢,
        f = fun p ↦ ℓ (inducedDistance ϕ A p.1.1 p.1.2) p.2} := by
      ext f; simp only [𝒢loss, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨A, hA, h⟩ ↦ ⟨A, hA, h.symm⟩, fun ⟨A, hA, h⟩ ↦ ⟨A, hA, h.symm⟩⟩
    have hstep := empiricalRademacherComplexity_lossSampleClass_le ϕ ℓ hLℓ hℓlip 𝒢 z
      ⟨C, fun A hA i ↦ hz i A hA⟩
    rw [← hloss_set] at hstep
    have hemb_eval : ProbabilityTheory.rademacherComplexity
          (sampleDistanceVectors (Matrix.of fun i r ↦ (z i).1.1.ofLp r)
            (Matrix.of fun i r ↦ (z i).1.2.ofLp r) ϕ 𝒢) =
        ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢)
          (fun i ↦ (z i).1) := by
      rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]
      congr 1
      ext v
      simp only [mem_sampleDistanceVectors_iff, Set.mem_image, mem_embeddingDistanceClass_iff]
      have hX : ∀ i : Fin n,
          rowVec (Matrix.of fun i r ↦ (z i).1.1.ofLp r) i = (z i).1.1 := fun i ↦ by
        ext r; simp [rowVec_apply]
      have hX' : ∀ i : Fin n,
          rowVec (Matrix.of fun i r ↦ (z i).1.2.ofLp r) i = (z i).1.2 := fun i ↦ by
        ext r; simp [rowVec_apply]
      constructor
      · rintro ⟨A, hA, rfl⟩
        exact ⟨_, ⟨A, hA, rfl⟩, funext fun i ↦ by rw [hX i, hX' i]⟩
      · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        exact ⟨A, hA, funext fun i ↦ by rw [hX i, hX' i]⟩
    exact hstep.trans_eq (by rw [hemb_eval])
  rw [ProbabilityTheory.populationRademacherComplexity_def]
  calc ∫ z : Fin n → α, ProbabilityTheory.empiricalRademacherComplexity 𝒢loss z ∂Pn
      ≤ ∫ z : Fin n → α, Lℓ * ProbabilityTheory.empiricalRademacherComplexity
          (embeddingDistanceClass ϕ 𝒢) (fun i ↦ (z i).1) ∂Pn :=
        integral_mono_ae hint_loss (hint_pull.const_mul Lℓ) hpt
    _ = Lℓ * ProbabilityTheory.populationRademacherComplexity (Fin n) P₁
          (embeddingDistanceClass ϕ 𝒢) := by
        rw [integral_const_mul, hint_eq]

private lemma population_embeddingDistanceClass_le_of_sample_rademacher {n d k : ℕ}
    (P₁ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₁] {b : ℝ} (hsupp : ∀ᵐ q ∂P₁, ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b)
    (ϕ : ℝ → ℝ) (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ))
    (hbdd_b : ∃ C, ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ∀ A ∈ 𝒢, ∀ i : Fin n, inducedDistance ϕ A (rowVec X i) (rowVec X' i) ≤ C)
    {R : ℝ}
    (hRad : ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) ≤ R) :
    ProbabilityTheory.populationRademacherComplexity (Fin n) P₁ (embeddingDistanceClass ϕ 𝒢) ≤
      R := by
  let β := EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let P₁n : Measure (Fin n → β) := Measure.pi fun _ : Fin n ↦ P₁
  have hP₁n_ae : ∀ᵐ x ∂P₁n, ∀ i : Fin n, ‖(x i).1‖ ≤ b ∧ ‖(x i).2‖ ≤ b :=
    ae_all_iff.mpr fun i ↦
      ae_of_ae_map (measurable_pi_apply i).aemeasurable
        ((measurePreserving_eval (fun _ : Fin n ↦ P₁) i).map_eq.symm ▸ hsupp)
  obtain ⟨C₀, hC₀⟩ := hbdd_b
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right C₀ 0
  have hnonneg : ∀ᵐ x ∂P₁n,
      0 ≤ ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢) x := by
    filter_upwards [hP₁n_ae] with x hx
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (x i).1.ofLp r
      let X' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (x i).2.ofLp r
      have hX_row : ∀ i : Fin n, rowVec X i = (x i).1 := fun i ↦ by ext r; simp [rowVec_apply, X]
      have hX'_row : ∀ i : Fin n, rowVec X' i = (x i).2 := fun i ↦ by ext r; simp [rowVec_apply, X']
      have hXz : ∀ i : Fin n, ‖rowVec X i‖ ≤ b := fun i ↦ by rw [hX_row i]; exact (hx i).1
      have hX'z : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b := fun i ↦ by rw [hX'_row i]; exact (hx i).2
      refine ProbabilityTheory.empiricalRademacherComplexity_nonneg ⟨C, ?_⟩
      rintro _ ⟨A, hA, rfl⟩ i
      rw [abs_of_nonneg (inducedDistance_nonneg ϕ A (x i).1 (x i).2), ← hX_row i, ← hX'_row i]
      exact (hC₀ X X' hXz hX'z A hA i).trans (le_max_left C₀ 0)
  have hpt : ∀ᵐ x ∂P₁n,
      ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢) x ≤ R := by
    filter_upwards [hP₁n_ae] with x hx
    let X : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (x i).1.ofLp r
    let X' : Matrix (Fin n) (Fin d) ℝ := Matrix.of fun i r ↦ (x i).2.ofLp r
    have hX_row : ∀ i : Fin n, rowVec X i = (x i).1 := fun i ↦ by ext r; simp [rowVec_apply, X]
    have hX'_row : ∀ i : Fin n, rowVec X' i = (x i).2 := fun i ↦ by ext r; simp [rowVec_apply, X']
    have hXz : ∀ i : Fin n, ‖rowVec X i‖ ≤ b := fun i ↦ by rw [hX_row i]; exact (hx i).1
    have hX'z : ∀ i : Fin n, ‖rowVec X' i‖ ≤ b := fun i ↦ by rw [hX'_row i]; exact (hx i).2
    have heq : ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢) x =
        ProbabilityTheory.rademacherComplexity (sampleDistanceVectors X X' ϕ 𝒢) := by
      rw [ProbabilityTheory.empiricalRademacherComplexity_eq_rademacherComplexity]
      congr 1
      ext v
      simp only [Set.mem_image, mem_embeddingDistanceClass_iff, mem_sampleDistanceVectors_iff]
      exact ⟨by rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩;
                exact ⟨A, hA, funext fun i ↦ by rw [hX_row i, hX'_row i]⟩,
             by rintro ⟨A, hA, rfl⟩;
                exact ⟨_, ⟨A, hA, rfl⟩, funext fun i ↦ by rw [hX_row i, hX'_row i]⟩⟩
    rw [heq]
    exact hRad X X' hXz hX'z
  rw [ProbabilityTheory.populationRademacherComplexity_def]
  calc ∫ x : Fin n → β,
          ProbabilityTheory.empiricalRademacherComplexity (embeddingDistanceClass ϕ 𝒢) x ∂P₁n
      ≤ ∫ _ : Fin n → β, R ∂P₁n := integral_mono_of_nonneg hnonneg (integrable_const R) hpt
    _ = R := by rw [integral_const, probReal_univ, one_smul]

/-- Section 2 contracted one-sided uniform PAC Rademacher generalization bound (`main.tex` line
189): for any continuous nonlinearity $\phi$, any measurable bounded loss $\ell : \mathbb{R} \times
Y \to [0, 1]$ that is $L_\ell$-Lipschitz in its first coordinate ($0 \le L_\ell$), and any matrix
class $\mathcal{G}$ whose induced distances are $P$-almost-everywhere uniformly bounded, with
probability at least $1 - \delta$ over i.i.d. samples $z \sim P^n$, every $A \in \mathcal{G}$
satisfies $R_{f^*_A} - \hat{R}_{f^*_A}(z) \le 2 L_\ell \mathfrak{R}_n(\mathcal{F}) +
\sqrt{\frac{\log(1/\delta)}{2n}}$. -/
theorem pac_generalization_bound_metricLearning {n d k : ℕ} (hn : 0 < n) {Y : Type*}
    [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] (ϕ : ℝ → ℝ) (hϕ : Continuous ϕ) (ℓ : ℝ → Y → ℝ)
    (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    (𝒢 : Set (Matrix (Fin d) (Fin k) ℝ))
    (hdist_bdd : ∃ C, ∀ᵐ p ∂P, ∀ A ∈ 𝒢, inducedDistance ϕ A p.1.1 p.1.2 ≤ C)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y | ∀ A ∈ 𝒢,
        expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z ≤
          2 * Lℓ * ProbabilityTheory.populationRademacherComplexity (Fin n) (P.map Prod.fst)
            (embeddingDistanceClass ϕ 𝒢) +
            Real.sqrt (Real.log (1 / δ) / (2 * n))} := by
  have hℓ_cont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y) := fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lℓ) fun ρ₁ ρ₂ ↦ by
      rw [Real.coe_toNNReal Lℓ hLℓ, Real.dist_eq, Real.dist_eq]; exact hℓlip ρ₁ ρ₂ y).continuous
  have hpop := population_lossClass_le_of_dist_bdd (n := n) P ϕ hϕ ℓ hℓmeas hℓbdd hLℓ hℓlip 𝒢
    hdist_bdd
  have hpac := pac_generalization_bound_metricLearning_loss hn P ϕ hϕ ℓ hℓmeas hℓ_cont hℓbdd 𝒢
    hδ hδ1
  exact hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦ (hz A hA).trans (by linarith))

/-- End-to-end one-sided PAC generalization bound in the sparse regime $\mathcal{J}_{a, a'}^k$,
combining the Section 2 contracted PAC bound with the ambient-dimension-reduced sparse Rademacher
estimate (``). -/
theorem pac_generalization_bound_spectralColL2L1Ball {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 0 < k) {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ᵐ p ∂P, ‖p.1.1‖ ≤ b ∧ ‖p.1.2‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    (ℓ : ℝ → Y → ℝ) (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := (n : ℝ)⁻¹ +
      (768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k)) *
        (a * a' * b ^ 2 * L ^ 2) / (k * Real.sqrt n)) *
      Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2)
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y |
        ∀ A ∈ spectralColL2L1Ball d k a a',
          expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z ≤
            2 * Lℓ * R + Real.sqrt (Real.log (1 / δ) / (2 * n))} := by
  intro R
  have hϕ_cont : Continuous ϕ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
      rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]; exact hϕlip u v).continuous
  have hpt_bd : ∀ {x x' : EuclideanSpace ℝ (Fin d)}, ‖x‖ ≤ b → ‖x'‖ ≤ b →
      ∀ A ∈ spectralColL2L1Ball d k a a',
        inducedDistance ϕ A x x' ≤ 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k := by
    intro x x' hx hx' A hA
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hA_op : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op hx
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op hx'
    have hdiff : ‖singleLayerEmbedding ϕ A x - singleLayerEmbedding ϕ A x'‖ ≤ 2 * (b * a' * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [inducedDistance_def, normalizedSqDist_def]
    calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A x - singleLayerEmbedding ϕ A x'‖ ^ 2
        ≤ (k : ℝ)⁻¹ * (2 * (b * a' * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (inv_nonneg.mpr hk_pos.le)
      _ = 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k := by ring
  let P₁ := P.map Prod.fst
  have : IsProbabilityMeasure P₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hsupp₁ : ∀ᵐ q ∂P₁, ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b := by
    have hm : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b} :=
      (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const)
    exact (ae_map_iff measurable_fst.aemeasurable hm).mpr hsupp
  have hpop := population_embeddingDistanceClass_le_of_sample_rademacher (n := n) P₁ hsupp₁ ϕ
    (spectralColL2L1Ball d k a a')
    ⟨4 * b ^ 2 * a' ^ 2 * L ^ 2 / k, fun X X' hX hX' A hA i ↦ hpt_bd (hX i) (hX' i) A hA⟩
    (fun X X' hX hX' ↦
      rademacherComplexity_spectralColL2L1Ball_le_min_dim hn hd hk X X' hb hX hX'
        hϕ0 hL hϕlip ha ha')
  have hpac := pac_generalization_bound_metricLearning hn P ϕ hϕ_cont ℓ hℓmeas hℓbdd hLℓ hℓlip
    (spectralColL2L1Ball d k a a')
    ⟨4 * b ^ 2 * a' ^ 2 * L ^ 2 / k, hsupp.mono fun p hp A hA ↦ hpt_bd hp.1 hp.2 A hA⟩ hδ hδ1
  exact hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦
    (hz A hA).trans (by nlinarith [hpop]))

/-- End-to-end dimension-free one-sided PAC generalization bound in the bounded-amplification
regime $\mathcal{G}_a^k$, completely free of both ambient feature dimension $d$ and embedding width
$k$ (``). -/
theorem pac_generalization_bound_boundedAmplificationBall {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ᵐ p ∂P, ‖p.1.1‖ ≤ b ∧ ‖p.1.2‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    (ℓ : ℝ → Y → ℝ) (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    {a : ℝ} (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := (n : ℝ)⁻¹ +
      (768 * Real.sqrt (Real.log (4 * n)) * (a ^ 2 * b ^ 2 * L ^ 2) / Real.sqrt n) *
      Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y |
        ∀ A ∈ boundedAmplificationBall d k a,
          expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z ≤
            2 * Lℓ * R + Real.sqrt (Real.log (1 / δ) / (2 * n))} := by
  intro R
  have hϕ_cont : Continuous ϕ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
      rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]; exact hϕlip u v).continuous
  let P₁ := P.map Prod.fst
  have : IsProbabilityMeasure P₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hsupp₁ : ∀ᵐ q ∂P₁, ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b := by
    have hm : MeasurableSet {q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
        ‖q.1‖ ≤ b ∧ ‖q.2‖ ≤ b} :=
      (measurableSet_le (continuous_norm.comp continuous_fst).measurable measurable_const).inter
        (measurableSet_le (continuous_norm.comp continuous_snd).measurable measurable_const)
    exact (ae_map_iff measurable_fst.aemeasurable hm).mpr hsupp
  have hpop := population_embeddingDistanceClass_le_of_sample_rademacher (n := n) P₁ hsupp₁ ϕ
    (boundedAmplificationBall d k a)
    ⟨4 * a ^ 2 * b ^ 2 * L ^ 2, fun X X' hX hX' A hA i ↦
      (inducedDistance_le_of_mem_boundedAmplificationBall hk hϕ0 hL hϕlip hA (hX i) (hX' i)).2⟩
    (fun X X' hX hX' ↦
      rademacherComplexity_boundedAmplificationBall_le hn hk X X' hb hX hX' hϕ0 hL hϕlip ha)
  have hpac := pac_generalization_bound_metricLearning hn P ϕ hϕ_cont ℓ hℓmeas hℓbdd hLℓ hℓlip
    (boundedAmplificationBall d k a)
    ⟨4 * a ^ 2 * b ^ 2 * L ^ 2, hsupp.mono fun p hp A hA ↦
      (inducedDistance_le_of_mem_boundedAmplificationBall hk hϕ0 hL hϕlip hA hp.1 hp.2).2⟩ hδ hδ1
  exact hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦
    (hz A hA).trans (by nlinarith [hpop]))

/-- Two-sided PAC generalization bound in the sparse regime $\mathcal{J}_{a, a'}^k$. -/
theorem pac_generalization_bound_spectralColL2L1Ball_abs {n d k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hk : 0 < k) {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ᵐ p ∂P, ‖p.1.1‖ ≤ b ∧ ‖p.1.2‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    (ℓ : ℝ → Y → ℝ) (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    {a a' : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a') {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := (n : ℝ)⁻¹ +
      (768 * Real.sqrt (Real.log (2 * (min d (2 * n) : ℕ) * k)) *
        (a * a' * b ^ 2 * L ^ 2) / (k * Real.sqrt n)) *
      Real.log (16 * n * b ^ 2 * a' ^ 2 * L ^ 2 / k + 2)
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y |
        ∀ A ∈ spectralColL2L1Ball d k a a',
          |expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z| ≤
            8 * Lℓ * R + 2 * Real.sqrt (2 * Real.log 2 / n) +
              4 * Real.sqrt (2 * Real.log (4 / δ) / n)} := by
  intro R
  have hϕ_cont : Continuous ϕ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
      rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]; exact hϕlip u v).continuous
  have hℓ_cont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y) := fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lℓ) fun ρ₁ ρ₂ ↦ by
      rw [Real.coe_toNNReal Lℓ hLℓ, Real.dist_eq, Real.dist_eq]; exact hℓlip ρ₁ ρ₂ y).continuous
  have h0_mem : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ spectralColL2L1Ball d k a a' := by
    rw [mem_spectralColL2L1Ball_iff]; simp [ha, ha']
  have hbdd_b : ∃ C, ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ∀ A ∈ spectralColL2L1Ball d k a a', ∀ i : Fin n,
        inducedDistance ϕ A (rowVec X i) (rowVec X' i) ≤ C := by
    refine ⟨4 * b ^ 2 * a' ^ 2 * L ^ 2 / k, fun X X' hX hX' A hA i ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hA_op : Matrix.spectralNorm A ≤ a' := (mem_spectralColL2L1Ball_iff.mp hA).2
    have h1 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX i)
    have h2 := norm_singleLayerEmbedding_le_of_le hϕ0 hL hϕlip hA_op (hX' i)
    have hdiff : ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ≤ 2 * (b * a' * L) :=
      (norm_sub_le _ _).trans (by linarith)
    rw [inducedDistance_def, normalizedSqDist_def]
    calc (k : ℝ)⁻¹ * ‖singleLayerEmbedding ϕ A (rowVec X i) -
          singleLayerEmbedding ϕ A (rowVec X' i)‖ ^ 2
        ≤ (k : ℝ)⁻¹ * (2 * (b * a' * L)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hdiff 2)
            (inv_nonneg.mpr hk_pos.le)
      _ = 4 * b ^ 2 * a' ^ 2 * L ^ 2 / k := by ring
  have hpop := absPopulation_lossClass_le_of_sample_rademacher hn P hsupp ϕ hϕ0 ℓ hℓbdd hLℓ
    hℓlip (spectralColL2L1Ball d k a a') h0_mem hbdd_b
    (fun X X' hX hX' ↦
      rademacherComplexity_spectralColL2L1Ball_le_min_dim hn hd hk X X' hb hX hX'
        hϕ0 hL hϕlip ha ha')
  have hpac := pac_generalization_bound_metricLearning_abs hn P ϕ hϕ_cont ℓ hℓmeas hℓ_cont hℓbdd
    (spectralColL2L1Ball d k a a') hδ hδ1
  exact hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦ (hz A hA).trans (by linarith))

/-- Two-sided dimension-free PAC generalization bound in the bounded-amplification regime
$\mathcal{G}_a^k$. -/
theorem pac_generalization_bound_boundedAmplificationBall_abs {n d k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {Y : Type*} [MeasurableSpace Y]
    (P : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y))
    [IsProbabilityMeasure P] {b : ℝ} (hb : 0 ≤ b)
    (hsupp : ∀ᵐ p ∂P, ‖p.1.1‖ ≤ b ∧ ‖p.1.2‖ ≤ b)
    {ϕ : ℝ → ℝ} (hϕ0 : ϕ 0 = 0) {L : ℝ} (hL : 0 ≤ L)
    (hϕlip : ∀ u v : ℝ, |ϕ u - ϕ v| ≤ L * |u - v|)
    (ℓ : ℝ → Y → ℝ) (hℓmeas : Measurable (Function.uncurry ℓ))
    (hℓbdd : ∀ ρ : ℝ, ∀ y : Y, ℓ ρ y ∈ Set.Icc 0 1)
    {Lℓ : ℝ} (hLℓ : 0 ≤ Lℓ) (hℓlip : ∀ ρ₁ ρ₂ : ℝ, ∀ y : Y, |ℓ ρ₁ y - ℓ ρ₂ y| ≤ Lℓ * |ρ₁ - ρ₂|)
    {a : ℝ} (ha : 0 ≤ a) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    let R := (n : ℝ)⁻¹ +
      (768 * Real.sqrt (Real.log (4 * n)) * (a ^ 2 * b ^ 2 * L ^ 2) / Real.sqrt n) *
      Real.log (16 * n * b ^ 2 * a ^ 2 * L ^ 2 + 2)
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {z : Fin n → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × Y |
        ∀ A ∈ boundedAmplificationBall d k a,
          |expectedRisk P ϕ ℓ A - empiricalRisk ϕ ℓ A z| ≤
            8 * Lℓ * R + 2 * Real.sqrt (2 * Real.log 2 / n) +
              4 * Real.sqrt (2 * Real.log (4 / δ) / n)} := by
  intro R
  have hϕ_cont : Continuous ϕ :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun u v ↦ by
      rw [Real.coe_toNNReal L hL, Real.dist_eq, Real.dist_eq]; exact hϕlip u v).continuous
  have hℓ_cont : ∀ y : Y, Continuous (fun ρ : ℝ ↦ ℓ ρ y) := fun y ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal Lℓ) fun ρ₁ ρ₂ ↦ by
      rw [Real.coe_toNNReal Lℓ hLℓ, Real.dist_eq, Real.dist_eq]; exact hℓlip ρ₁ ρ₂ y).continuous
  have h0_mem : (0 : Matrix (Fin d) (Fin k) ℝ) ∈ boundedAmplificationBall d k a :=
    zero_mem_boundedAmplificationBall ha
  have hbdd_b : ∃ C, ∀ (X X' : Matrix (Fin n) (Fin d) ℝ),
      (∀ i : Fin n, ‖rowVec X i‖ ≤ b) → (∀ i : Fin n, ‖rowVec X' i‖ ≤ b) →
      ∀ A ∈ boundedAmplificationBall d k a, ∀ i : Fin n,
        inducedDistance ϕ A (rowVec X i) (rowVec X' i) ≤ C :=
    ⟨4 * a ^ 2 * b ^ 2 * L ^ 2, fun X X' hX hX' A hA i ↦
      (inducedDistance_le_of_mem_boundedAmplificationBall hk hϕ0 hL hϕlip hA (hX i) (hX' i)).2⟩
  have hpop := absPopulation_lossClass_le_of_sample_rademacher hn P hsupp ϕ hϕ0 ℓ hℓbdd hLℓ
    hℓlip (boundedAmplificationBall d k a) h0_mem hbdd_b
    (fun X X' hX hX' ↦
      rademacherComplexity_boundedAmplificationBall_le hn hk X X' hb hX hX' hϕ0 hL hϕlip ha)
  have hpac := pac_generalization_bound_metricLearning_abs hn P ϕ hϕ_cont ℓ hℓmeas hℓ_cont hℓbdd
    (boundedAmplificationBall d k a) hδ hδ1
  exact hpac.trans (MeasureTheory.measureReal_mono fun z hz A hA ↦ (hz A hA).trans (by linarith))

end PACGeneralizationBounds

end Papers.arxiv_2102_03802
