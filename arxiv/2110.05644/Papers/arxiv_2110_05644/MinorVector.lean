module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.Preliminaries
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Non-positive minors and sign-reversing vectors (`arXiv:2110.05644`, Section 2)

Formalizes all mathematical definitions, lemmas, observations, corollaries, and theorems in
Section 2 (`main.tex` lines 769–884), together with the minimal-witness reduction (Lemma 7,
`lem:minimalWitness`, `main.tex` lines 897–909) and formalization-note counterexamples.

## Main results

* `exists_minimal_nonpos_minor`: Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909).
* `exists_neg_eigenvalue_of_det_neg`, `pv1_to_pv2_real`: Section 2.1 negative-eigenvalue proof
  of Theorem 1 (`main.tex` L772–780) over `ℝ`.
* `pv1_to_pv2_exact`: exact ordered-field `(PV1) → (PV2)` conversion via `A⁻¹ e_i` and kernels
  (working over `ℚ` and `ℝ`), plus `eigenvector_perturbation_counterexample` for `diag(-1, 2)`.
* `eq_zero_of_isPMatrix_of_nonneg_of_mulVec_nonpos`: Lemma 2 (`lem1`, `main.tex` L785–792).
* `isPMatrix_conj_signatureMatrix_iff`, `isPV2_conj_signatureMatrix_iff`: Lemma 3
  (`lem:conjugation by sign matrix`, `main.tex` L796–802).
* `isPV2_iff_principalSubmatrix_posSupp`: Observation 1 (`obs:strictly positive`, L804–805).
* `pv1_of_pv2_of_pv2Star_procedure`: Corollary 1 (`main.tex` L813–818).
* `reduceTheta`, `reduceVec`, `canReduceAt_invertible_counterexample`: Definition 9 (`main.tex`
  L822–825) and Formalization Note 2 counterexample `diag(-1, 1)`.
* `reduceVec_nonneg_mulVec_nonpos`, `exists_reduceVec_zero`: Lemma 4 (`main.tex` L827–835).
* `exists_reduceVec_ne_zero`: Lemma 5 (`lem:y^i not all zero`, `main.tex` L838–843).
* `lemma_reduce_or_det_zero_counterexample`, `exists_nonpos_minor_or_reduceVec_ne_zero`:
  Formalization Note 3 counterexample and sharp repair of the unnumbered lemma at L846–850.
* `exists_pv1_of_pv2Star`, `exists_pv1_of_pv2`, `isPMatrix_iff_not_exists_pv2`: Algorithm 1 and
  Theorem 2 (`main.tex` L852–883), yielding full equivalence between `(PV1)` and `(PV2)`.
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix

section MinimalWitnessAndPV1ToPV2

/-- Determinant of `principalSubmatrix M α` equals `M.principalMinor α`. -/
theorem det_principalSubmatrix {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R)
    (α : Finset (Fin n)) : (principalSubmatrix M α).det = M.principalMinor α :=
  (Matrix.principalMinor_def M α).symm

/-- Padding a vector on `↥α` with zeros outside `α`. -/
@[expose] def padByZero {n : ℕ} {K : Type*} [Zero K] (α : Finset (Fin n)) (v : ↥α → K) :
    Fin n → K :=
  fun j ↦ if hj : j ∈ α then v ⟨j, hj⟩ else 0

/-- For `i ∈ α`, `(M *ᵥ padByZero α v) i = (principalSubmatrix M α *ᵥ v) ⟨i, hi⟩`. -/
theorem mulVec_padByZero_of_mem {n : ℕ} {K : Type*} [Semiring K] (M : Matrix (Fin n) (Fin n) K)
    (α : Finset (Fin n)) (v : ↥α → K) {i : Fin n} (hi : i ∈ α) :
    (M *ᵥ padByZero α v) i = (principalSubmatrix M α *ᵥ v) ⟨i, hi⟩ := by
  simp only [Matrix.mulVec, dotProduct, padByZero, principalSubmatrix_apply]
  rw [← Finset.sum_subset (Finset.subset_univ α) (fun j _ hj ↦ by simp [hj])]
  rw [← Finset.sum_attach α]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.2]

/-- `padByZero α v` is nonzero iff `v` is nonzero. -/
theorem padByZero_ne_zero_iff {n : ℕ} {K : Type*} [Zero K] (α : Finset (Fin n)) (v : ↥α → K) :
    padByZero α v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro h hv
    apply h
    ext j
    by_cases hj : j ∈ α <;> simp [padByZero, hj, hv]
  · intro hv h
    apply hv
    ext ⟨j, hj⟩
    have := congrFun h j
    simpa [padByZero, hj] using this

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 7 (`lem:minimalWitness`, `main.tex` L897–909)**: given a non-positive principal
minor `α`, there exists a subset `α' ⊆ α` such that either `det(M|_{α'}) = 0`, or
`det(M|_{α'}) < 0` and there exists `i ∈ α'` with `det(M|_{α' \ {i}}) > 0`. -/
theorem exists_minimal_nonpos_minor (M : Matrix (Fin n) (Fin n) K) {α : Finset (Fin n)}
    (hα : IsPV1 M α) :
    ∃ α' ⊆ α, M.principalMinor α' = 0 ∨
      (M.principalMinor α' < 0 ∧ ∃ i ∈ α', 0 < M.principalMinor (α'.erase i)) := by
  classical
  have hrec : ∀ k : ℕ, ∀ β : Finset (Fin n), β.card = k → β ⊆ α → M.principalMinor β ≤ 0 →
      ∃ α' ⊆ α, M.principalMinor α' = 0 ∨
        (M.principalMinor α' < 0 ∧ ∃ i ∈ α', 0 < M.principalMinor (α'.erase i)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro β hcard hsub hle
      rcases eq_or_lt_of_le hle with hzero | hlt
      · exact ⟨β, hsub, Or.inl hzero⟩
      · have hne : β.Nonempty := by
          rcases β.eq_empty_or_nonempty with rfl | hne
          · rw [Matrix.principalMinor_empty] at hlt
            exact absurd hlt (not_lt.mpr zero_le_one)
          · exact hne
        obtain ⟨i, hi⟩ := hne
        by_cases hpos : 0 < M.principalMinor (β.erase i)
        · exact ⟨β, hsub, Or.inr ⟨hlt, i, hi, hpos⟩⟩
        · have hle' : M.principalMinor (β.erase i) ≤ 0 := not_lt.mp hpos
          have hcard' : (β.erase i).card < k := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hi
          exact ih _ hcard' (β.erase i) rfl ((Finset.erase_subset i β).trans hsub) hle'
  exact hrec α.card α rfl Finset.Subset.rfl hα

/-- **Exact ordered-field `(PV1) → (PV2)` conversion**: given `α` with `det(M|_α) ≤ 0` over any
linearly ordered field `K` (including `ℚ` and `ℝ`), there exists a nonzero sign-reversing vector
`x : Fin n → K` (constructed via a kernel vector when `det = 0`, or via `(M|_{α'})⁻¹ e_i` when
`det(M|_{α'}) < 0` and `det(M|_{α' \ {i}}) > 0`). -/
theorem pv1_to_pv2_exact (M : Matrix (Fin n) (Fin n) K) {α : Finset (Fin n)} (hα : IsPV1 M α) :
    ∃ x : Fin n → K, IsPV2 M x := by
  classical
  obtain ⟨α', _, hcase⟩ := exists_minimal_nonpos_minor M hα
  rcases hcase with hzero | ⟨hlt, i, hi, hpos⟩
  · -- Case 1: `det(M|_{α'}) = 0`, pick a nonzero kernel vector and pad with zeros.
    have hdet0 : (principalSubmatrix M α').det = 0 := by
      rwa [det_principalSubmatrix]
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    refine ⟨padByZero α' v, (padByZero_ne_zero_iff α' v).mpr hv_ne, fun j ↦ ?_⟩
    by_cases hj : j ∈ α'
    · rw [mulVec_padByZero_of_mem M α' v hj, hv_ker]
      simp
    · simp [padByZero, hj]
  · -- Case 2: `det(M|_{α'}) < 0` and `det(M|_{α' \ {i}}) > 0`, use `(M|_{α'})⁻¹ *ᵥ e_i`.
    set A := principalSubmatrix M α'
    have hAdet_lt : A.det < 0 := by rwa [det_principalSubmatrix]
    have hAdet_ne : A.det ≠ 0 := ne_of_lt hAdet_lt
    let i' : ↥α' := ⟨i, hi⟩
    let v : ↥α' → K := A⁻¹ *ᵥ Pi.single i' 1
    have hAv : A *ᵥ v = Pi.single i' 1 := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_ne),
        Matrix.one_mulVec]
    have hvi_neg : v i' < 0 := by
      -- Identify `A⁻¹ i' i'` via Cramer's rule and `det(M|_{α' \ {i}}) / det(M|_{α'})`.
      let e : ↥α' ≃ Fin α'.card := Fintype.equivFinOfCardEq (Fintype.card_coe α')
      let A' : Matrix (Fin α'.card) (Fin α'.card) K := A.submatrix e.symm e.symm
      have hA'det : A'.det = A.det := Matrix.det_submatrix_equiv_self e.symm A
      have hA'ne : A'.det ≠ 0 := hA'det.symm ▸ hAdet_ne
      have hdiag : A'⁻¹ (e i') (e i') = A'.principalMinor (Finset.univ.erase (e i')) / A'.det :=
        inv_diag_eq_principalMinor_erase_div_det hA'ne (e i')
      have hsub_inv : A⁻¹ i' i' = A'⁻¹ (e i') (e i') := by
        have h1 : A'⁻¹ = (A⁻¹).submatrix e.symm e.symm := by
          have hmul : A' * (A⁻¹).submatrix e.symm e.symm = 1 := by
            ext r c
            have hinv : A * A⁻¹ = 1 :=
              Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_ne)
            have hEntry := congrFun (congrFun hinv (e.symm r)) (e.symm c)
            simp only [A', Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] at hEntry ⊢
            rw [← e.symm.sum_comp (fun x ↦ A (e.symm r) x * A⁻¹ x (e.symm c))] at hEntry
            simpa [Equiv.apply_eq_iff_eq] using hEntry
          have hunitA' : IsUnit A'.det := isUnit_iff_ne_zero.mpr hA'ne
          calc
            A'⁻¹ = A'⁻¹ * 1 := (Matrix.mul_one _).symm
            _ = A'⁻¹ * (A' * (A⁻¹).submatrix e.symm e.symm) := by rw [hmul]
            _ = (A'⁻¹ * A') * (A⁻¹).submatrix e.symm e.symm := (Matrix.mul_assoc _ _ _).symm
            _ = (A⁻¹).submatrix e.symm e.symm := by
                rw [Matrix.nonsing_inv_mul _ hunitA', Matrix.one_mul]
        rw [h1, Matrix.submatrix_apply, Equiv.symm_apply_apply]
      have hminor_eq : A'.principalMinor (Finset.univ.erase (e i')) =
          M.principalMinor (α'.erase i) := by
        rw [Matrix.principalMinor_def, Matrix.principalMinor_def]
        let f : ↥(Finset.univ.erase (e i')) ≃ ↥(α'.erase i) :=
          { toFun := fun x ↦ ⟨(e.symm x.1).1, by
              refine Finset.mem_erase.mpr ⟨?_, (e.symm x.1).2⟩
              intro heq
              have hx : x.1 ≠ e i' := (Finset.mem_erase.mp x.2).1
              apply hx
              have hsub : e.symm x.1 = i' := Subtype.ext heq
              simpa using congrArg e hsub⟩
            invFun := fun y ↦ ⟨e ⟨y.1, (Finset.mem_erase.mp y.2).2⟩, by
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
              intro heq
              have hne : y.1 ≠ i := (Finset.mem_erase.mp y.2).1
              exact hne (congrArg Subtype.val (e.injective heq))⟩
            left_inv := fun x ↦ by ext; simp
            right_inv := fun y ↦ by ext; simp }
        have hmat : A'.submatrix (Subtype.val : ↥(Finset.univ.erase (e i')) → Fin α'.card)
            Subtype.val =
            (M.submatrix (Subtype.val : ↥(α'.erase i) → Fin n) Subtype.val).submatrix f f := by
          ext r c
          simp [A', A, principalSubmatrix_apply, f]
        rw [hmat, Matrix.det_submatrix_equiv_self]
      have hvi_eq : v i' = A⁻¹ i' i' := by
        simp [v, Matrix.mulVec_single]
      rw [hvi_eq, hsub_inv, hdiag, hminor_eq, hA'det]
      exact div_neg_of_pos_of_neg hpos hAdet_lt
    have hv_ne : v ≠ 0 := fun h ↦ (ne_of_lt hvi_neg) (by simp [h])
    refine ⟨padByZero α' v, (padByZero_ne_zero_iff α' v).mpr hv_ne, fun j ↦ ?_⟩
    by_cases hj : j ∈ α'
    · rw [mulVec_padByZero_of_mem M α' v hj, hAv]
      by_cases hji : j = i
      · subst hji
        simp only [padByZero, hj, ↓reduceDIte]
        have heq : (⟨j, hj⟩ : ↥α') = i' := rfl
        rw [heq, Pi.single_eq_same, mul_one]
        exact hvi_neg.le
      · have hne : (⟨j, hj⟩ : ↥α') ≠ i' := fun h ↦ hji (congrArg Subtype.val h)
        rw [Pi.single_eq_of_ne hne, mul_zero]
    · simp [padByZero, hj]

end MinimalWitnessAndPV1ToPV2

section RealEigenvalueProof

/-- Any real square matrix with strictly negative determinant has a strictly negative real
eigenvalue (`main.tex` L779). -/
theorem exists_neg_eigenvalue_of_det_neg {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hdet : A.det < 0) :
    ∃ lam : ℝ, lam < 0 ∧ ∃ v : Fin k → ℝ, v ≠ 0 ∧ A *ᵥ v = lam • v := by
  have hk : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 : A.det = 1 := Matrix.det_isEmpty
    linarith
  -- Consider `q(s) = (-1)^k * charpoly_A(-s) = det(A + s I)`, which is monic of degree `k ≥ 1`
  -- with `q(0) = det(A) < 0` and `q(s) → +∞` as `s → +∞`.
  let q : Polynomial ℝ := Polynomial.C ((-1 : ℝ) ^ k) * A.charpoly.comp (-Polynomial.X)
  have hq_eval : ∀ s : ℝ, q.eval s = (-1 : ℝ) ^ k * A.charpoly.eval (-s) := by
    intro s
    simp [q, Polynomial.eval_mul, Polynomial.eval_comp]
  have hq0 : q.eval 0 = A.det := by
    rw [hq_eval, neg_zero, ← Polynomial.coeff_zero_eq_eval_zero, Matrix.det_eq_sign_charpoly_coeff,
      Fintype.card_fin]
  have hdeg_char : A.charpoly.natDegree = k := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hmonic_char : A.charpoly.Monic := Matrix.charpoly_monic A
  have hq_deg : q.natDegree = k := by
    have hcomp_deg : (A.charpoly.comp (-Polynomial.X)).natDegree = k := by
      rw [Polynomial.natDegree_comp, hdeg_char, Polynomial.natDegree_neg, Polynomial.natDegree_X,
        mul_one]
    have hc_ne : ((-1 : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [Polynomial.natDegree_C_mul hc_ne, hcomp_deg]
  have hq_lc : q.leadingCoeff = 1 := by
    rw [Polynomial.leadingCoeff, hq_deg, Polynomial.coeff_C_mul]
    have hcoeff : (A.charpoly.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k := by
      have h1 : (-Polynomial.X : Polynomial ℝ).leadingCoeff = -1 := by
        rw [Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X]
      have hdegX : (-Polynomial.X : Polynomial ℝ).natDegree = 1 := by
        rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
      have hcomp_deg : (A.charpoly.comp (-Polynomial.X)).natDegree = k := by
        rw [Polynomial.natDegree_comp, hdeg_char, hdegX, mul_one]
      have hlc := Polynomial.leadingCoeff_comp (p := A.charpoly)
        (q := (-Polynomial.X : Polynomial ℝ)) (by rw [hdegX]; omega)
      rw [Polynomial.leadingCoeff, hcomp_deg] at hlc
      rw [hlc, hmonic_char.leadingCoeff, one_mul, h1, hdeg_char]
    rw [hcoeff, ← mul_pow]
    simp
  have htend : Filter.Tendsto (fun s : ℝ ↦ q.eval s) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := q)
      (by rw [Polynomial.degree_eq_natDegree (by
        intro hq0'
        rw [hq0', Polynomial.leadingCoeff_zero] at hq_lc
        norm_num at hq_lc), hq_deg]; exact_mod_cast hk)
      (by rw [hq_lc]; norm_num)
  obtain ⟨S, hS_pos, hqS⟩ : ∃ S : ℝ, 0 < S ∧ 0 < q.eval S := by
    have h1 := (Filter.tendsto_atTop.mp htend) 1
    rw [Filter.eventually_atTop] at h1
    obtain ⟨M, hM⟩ := h1
    refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right M 1), ?_⟩
    have := hM (max M 1) (le_max_left M 1)
    linarith
  have hmem : (0 : ℝ) ∈ Set.Icc (q.eval 0) (q.eval S) := ⟨hq0.symm ▸ hdet.le, hqS.le⟩
  have hcont : ContinuousOn (fun s : ℝ ↦ q.eval s) (Set.Icc 0 S) :=
    Polynomial.continuousOn q
  obtain ⟨s₀, hs₀_mem, hs₀_zero⟩ := intermediate_value_Icc hS_pos.le hcont hmem
  dsimp only at hs₀_zero
  have hs₀_pos : 0 < s₀ := by
    rcases eq_or_lt_of_le hs₀_mem.1 with rfl | hlt
    · rw [hq0] at hs₀_zero; linarith
    · exact hlt
  have hchar0 : A.charpoly.eval (-s₀) = 0 := by
    have h0 := hq_eval s₀
    rw [hs₀_zero] at h0
    have hpow : (-1 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp h0.symm).resolve_left hpow
  rw [Matrix.eval_charpoly] at hchar0
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hchar0
  refine ⟨-s₀, neg_lt_zero.mpr hs₀_pos, v, hv_ne, ?_⟩
  have hsub' : (-s₀) • v - A *ᵥ v = 0 := by
    have : (Matrix.scalar (Fin k) (-s₀)) *ᵥ v = (-s₀) • v := by
      ext i
      simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]
    rw [← this, ← Matrix.sub_mulVec]
    exact hv_ker
  exact (sub_eq_zero.mp hsub').symm

/-- **Theorem 1 (real-eigenvalue proof, `main.tex` L772–780)**: given a `(PV1)` witness `α` for
`M : Matrix (Fin n) (Fin n) ℝ`, constructs a `(PV2)` sign-reversing vector following the paper's
kernel / negative-eigenvalue argument. -/
theorem pv1_to_pv2_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) {α : Finset (Fin n)}
    (hα : IsPV1 M α) :
    ∃ x : Fin n → ℝ, IsPV2 M x := by
  set A := principalSubmatrix M α
  have hAdet : A.det ≤ 0 := by rwa [det_principalSubmatrix]
  rcases eq_or_lt_of_le hAdet with hzero | hlt
  · obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hzero
    refine ⟨padByZero α v, (padByZero_ne_zero_iff α v).mpr hv_ne, fun j ↦ ?_⟩
    by_cases hj : j ∈ α
    · rw [mulVec_padByZero_of_mem M α v hj, hv_ker]; simp
    · simp [padByZero, hj]
  · let e : ↥α ≃ Fin α.card := Fintype.equivFinOfCardEq (Fintype.card_coe α)
    let A' : Matrix (Fin α.card) (Fin α.card) ℝ := A.submatrix e.symm e.symm
    have hA'det : A'.det < 0 := by
      rwa [Matrix.det_submatrix_equiv_self]
    obtain ⟨lam, hlam, v', hv'_ne, hv'_eig⟩ := exists_neg_eigenvalue_of_det_neg A' hA'det
    let v : ↥α → ℝ := fun i ↦ v' (e i)
    have hv_ne : v ≠ 0 := by
      intro h
      apply hv'_ne
      ext k
      have := congrFun h (e.symm k)
      simpa [v] using this
    have hv_eig : A *ᵥ v = lam • v := by
      ext i
      have h1 := congrFun hv'_eig (e i)
      simp only [A', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Pi.smul_apply, smul_eq_mul] at h1
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v]
      rw [← h1]
      have hsum := e.sum_comp (fun x ↦ A i (e.symm x) * v' x)
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    refine ⟨padByZero α v, (padByZero_ne_zero_iff α v).mpr hv_ne, fun j ↦ ?_⟩
    by_cases hj : j ∈ α
    · rw [mulVec_padByZero_of_mem M α v hj, hv_eig]
      simp only [padByZero, hj, ↓reduceDIte, Pi.smul_apply, smul_eq_mul]
      have hsq : 0 ≤ v ⟨j, hj⟩ * v ⟨j, hj⟩ := mul_self_nonneg _
      nlinarith
    · simp [padByZero, hj]

/-- **Formalization Note witness (Theorem 1 Footnote 1, `main.tex` L779)**: for
`A = diag(-1, 2)`, the unique negative-eigenvalue unit eigenvector `(1, 0)` has a zero
coordinate, and any perturbation `(1, ε)` with `ε ≠ 0` fails to be sign-reversing because
`y₂ (A y)₂ = 2 ε² > 0`. -/
theorem eigenvector_perturbation_counterexample (ε : ℝ) (hε : ε ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 2]
    let y : Fin 2 → ℝ := ![1, ε]
    A.det < 0 ∧ 0 < y 1 * (A *ᵥ y) 1 := by
  intro A y
  refine ⟨?_, ?_⟩
  · simp [A, Matrix.det_diagonal]
  · have hmul : (A *ᵥ y) 1 = 2 * ε := by
      simp [A, y, Matrix.mulVec_diagonal]
    have hy1 : y 1 = ε := by simp [y]
    rw [hmul, hy1]
    have hsq : 0 < ε * ε := mul_self_pos.mpr hε
    linarith

end RealEigenvalueProof

section Section22SignReversingToMinors

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Lemma 2 (`lem1`, `main.tex` L785–792)**: if `A` is a P-matrix, then the only vector
`x ≥ 0` satisfying `A *ᵥ x ≤ 0` is `x = 0`. -/
theorem eq_zero_of_isPMatrix_of_nonneg_of_mulVec_nonpos :
    ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (_hA : IsPMatrix A) {x : Fin m → K}
      (_hx : ∀ i, 0 ≤ x i) (_hAx : ∀ i, (A *ᵥ x) i ≤ 0), x = 0
  | 0, _, _, _, _, _ => by ext i; exact i.elim0
  | m + 1, A, hA, x, hx, hAx => by
    classical
    have hAdet_pos : 0 < A.det := hA.det_pos
    have hAdet_ne : A.det ≠ 0 := ne_of_gt hAdet_pos
    let b : Fin (m + 1) → K := A⁻¹ *ᵥ Pi.single (0 : Fin (m + 1)) 1
    have hAb : A *ᵥ b = Pi.single (0 : Fin (m + 1)) 1 := by
      dsimp only [b]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAdet_ne),
        Matrix.one_mulVec]
    have hb0_pos : 0 < b 0 := by
      have h1 : b 0 = A⁻¹ 0 0 := by simp [b, Matrix.mulVec_single]
      rw [h1, inv_diag_eq_principalMinor_erase_div_det hAdet_ne 0]
      exact div_pos (hA (Finset.univ.erase 0)) hAdet_pos
    let posIdx : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ 0 < b i
    have hpos_ne : posIdx.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0_pos⟩⟩
    obtain ⟨k, hk_mem, hk_min⟩ :=
      posIdx.exists_min_image (fun i ↦ x i / b i) hpos_ne
    have hbk_pos : 0 < b k := (Finset.mem_filter.mp hk_mem).2
    let θ : K := x k / b k
    have hθ_nonneg : 0 ≤ θ := div_nonneg (hx k) hbk_pos.le
    let y : Fin (m + 1) → K := x - θ • b
    have hy_nonneg : ∀ i, 0 ≤ y i := by
      intro i
      simp only [y, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hbi : 0 < b i
      · have hle : θ ≤ x i / b i :=
          hk_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩)
        have hmul : θ * b i ≤ x i := (le_div_iff₀ hbi).mp hle
        linarith
      · have hbi_le : b i ≤ 0 := not_lt.mp hbi
        have hmul : θ * b i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hθ_nonneg hbi_le
        linarith [hx i]
    have hyk : y k = 0 := by
      simp only [y, θ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        div_mul_cancel₀ _ (ne_of_gt hbk_pos), sub_self]
    have hAy_nonpos : ∀ i, (A *ᵥ y) i ≤ 0 := by
      intro i
      have h1 : A *ᵥ y = A *ᵥ x - θ • Pi.single (0 : Fin (m + 1)) 1 := by
        dsimp only [y]
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAb]
      rw [h1]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = 0
      · subst hi
        rw [Pi.single_eq_same, mul_one]
        linarith [hAx 0]
      · rw [Pi.single_eq_of_ne hi, mul_zero, sub_zero]
        exact hAx i
    -- Restrict to `Fin m` by deleting index `k` via `k.succAbove`.
    let Ahat : Matrix (Fin m) (Fin m) K := A.submatrix k.succAbove k.succAbove
    let yhat : Fin m → K := fun j ↦ y (k.succAbove j)
    have hAhat : IsPMatrix Ahat := by
      intro β
      have hinj : Function.Injective k.succAbove := Fin.succAbove_right_injective
      let emb : Fin m ↪ Fin (m + 1) := ⟨k.succAbove, hinj⟩
      have hpm : Ahat.principalMinor β = A.principalMinor (β.map emb) :=
        Matrix.principalMinor_submatrix A emb β
      rw [hpm]
      exact hA (β.map emb)
    have hAhat_yhat : ∀ i : Fin m, (Ahat *ᵥ yhat) i ≤ 0 := by
      intro i
      have hmul : (Ahat *ᵥ yhat) i = (A *ᵥ y) (k.succAbove i) := by
        simp only [Ahat, yhat, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        rw [Fin.sum_univ_succAbove _ k, hyk, mul_zero, zero_add]
      rw [hmul]
      exact hAy_nonpos (k.succAbove i)
    have hyhat_zero : yhat = 0 :=
      eq_zero_of_isPMatrix_of_nonneg_of_mulVec_nonpos Ahat hAhat
        (fun i ↦ hy_nonneg (k.succAbove i)) hAhat_yhat
    have hy_zero : y = 0 := by
      ext i
      by_cases hik : i = k
      · subst hik; exact hyk
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
        exact congrFun hyhat_zero j
    have hx_eq : x = θ • b := sub_eq_zero.mp hy_zero
    have hAx0 : (A *ᵥ x) 0 = θ := by
      rw [hx_eq, Matrix.mulVec_smul, hAb]
      simp
    have hθ_zero : θ = 0 := le_antisymm (hAx0 ▸ hAx 0) hθ_nonneg
    rw [hx_eq, hθ_zero, zero_smul]

omit [IsStrictOrderedRing K] in
/-- **Lemma 3a (`lem:conjugation by sign matrix`, `main.tex` L796–802)**: `D A D` is a P-matrix
if and only if `A` is a P-matrix for any signature matrix `D`. -/
theorem isPMatrix_conj_signatureMatrix_iff {D : Matrix (Fin n) (Fin n) K}
    (hD : IsSignatureMatrix D) (A : Matrix (Fin n) (Fin n) K) :
    IsPMatrix (D * A * D) ↔ IsPMatrix A := by
  simp only [isPMatrix_iff, principalMinor_conj_signatureMatrix hD]

omit [IsStrictOrderedRing K] in
/-- **Lemma 3b (`lem:conjugation by sign matrix`, `main.tex` L796–802)**: `D *ᵥ x` is a
sign-reversing vector for `D A D` if and only if `x` is a sign-reversing vector for `A`. -/
theorem isPV2_conj_signatureMatrix_iff {D : Matrix (Fin n) (Fin n) K}
    (hD : IsSignatureMatrix D) (A : Matrix (Fin n) (Fin n) K) (x : Fin n → K) :
    IsPV2 (D * A * D) (D *ᵥ x) ↔ IsPV2 A x := by
  have hDD : D * D = 1 := isSignatureMatrix_mul_self hD
  have hne_iff : D *ᵥ x ≠ 0 ↔ x ≠ 0 := by
    constructor
    · intro h hx; apply h; rw [hx, Matrix.mulVec_zero]
    · intro hx h; apply hx
      calc
        x = (1 : Matrix (Fin n) (Fin n) K) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (D * D) *ᵥ x := by rw [hDD]
        _ = D *ᵥ (D *ᵥ x) := (Matrix.mulVec_mulVec x D D).symm
        _ = 0 := by rw [h, Matrix.mulVec_zero]
  rcases hD with ⟨d, hd, rfl⟩
  have hcoord : ∀ i, (Matrix.diagonal d *ᵥ x) i *
      ((Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ (Matrix.diagonal d *ᵥ x)) i =
      x i * (A *ᵥ x) i := by
    intro i
    have hmul : (Matrix.diagonal d * A * Matrix.diagonal d) *ᵥ (Matrix.diagonal d *ᵥ x) =
        Matrix.diagonal d *ᵥ (A *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hDD, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
    have hsq : d i * d i = 1 := by rcases hd i with h | h <;> simp [h]
    calc
      d i * x i * (d i * (A *ᵥ x) i) = (d i * d i) * (x i * (A *ᵥ x) i) := by ring
      _ = x i * (A *ᵥ x) i := by rw [hsq, one_mul]
  simp only [isPV2_iff, hne_iff, hcoord]

omit [IsStrictOrderedRing K] in
/-- **Observation 1 (`obs:strictly positive`, `main.tex` L804–805)**: for `x ≥ 0` and
`α := supp_+(x)`, `x` is a sign-reversing vector for `A` iff `x|_α` is a sign-reversing
vector for `A|_α` (equivalently, `x|_α` is a `(PV2*)` witness for `A|_α`). -/
theorem isPV2_iff_principalSubmatrix_posSupp (A : Matrix (Fin n) (Fin n) K) {x : Fin n → K}
    (hx : ∀ i, 0 ≤ x i) :
    IsPV2 A x ↔
      ((fun i : ↥(posSupp x) ↦ x i.1) ≠ 0 ∧
        ∀ i : ↥(posSupp x),
          x i.1 * (principalSubmatrix A (posSupp x) *ᵥ fun j : ↥(posSupp x) ↦ x j.1) i ≤ 0) := by
  set α := posSupp x
  have hzero_out : ∀ j : Fin n, j ∉ α → x j = 0 := by
    intro j hj
    have hnot : ¬ 0 < x j := by simpa [α, mem_posSupp] using hj
    exact le_antisymm (not_lt.mp hnot) (hx j)
  have hmul : ∀ i : ↥α,
      (principalSubmatrix A α *ᵥ fun j : ↥α ↦ x j.1) i = (A *ᵥ x) i.1 := by
    intro i
    simp only [principalSubmatrix_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_coe_sort α (fun j ↦ A i.1 j * x j)]
    rw [Finset.sum_subset (Finset.subset_univ α)]
    intro j _ hj
    rw [hzero_out j hj, mul_zero]
  have hne_iff : x ≠ 0 ↔ (fun i : ↥α ↦ x i.1) ≠ 0 := by
    constructor
    · intro hne h0
      apply hne
      ext j
      by_cases hj : j ∈ α
      · exact congrFun h0 ⟨j, hj⟩
      · exact hzero_out j hj
    · intro hne h0
      apply hne
      ext i
      exact congrFun h0 i.1
  constructor
  · rintro ⟨hne, hle⟩
    refine ⟨hne_iff.mp hne, fun i ↦ ?_⟩
    rw [hmul i]
    exact hle i.1
  · rintro ⟨hne, hle⟩
    refine ⟨hne_iff.mpr hne, fun j ↦ ?_⟩
    by_cases hj : j ∈ α
    · have := hle ⟨j, hj⟩
      rwa [hmul ⟨j, hj⟩] at this
    · rw [hzero_out j hj, zero_mul]

/-- **Corollary 1 (`main.tex` L813–818)**: given a `(PV2)` witness for `A` and any procedure
converting `(PV2*)` witnesses to `(PV1)` witnesses, we obtain a `(PV1)` witness for `A`. -/
theorem pv1_of_pv2_of_pv2Star_procedure (A : Matrix (Fin n) (Fin n) K) {x : Fin n → K}
    (hx : IsPV2 A x)
    (hproc : ∀ {m : ℕ} (B : Matrix (Fin m) (Fin m) K) (y : Fin m → K),
      IsPV2Star B y → ∃ β : Finset (Fin m), IsPV1 B β) :
    ∃ γ : Finset (Fin n), IsPV1 A γ := by
  let d : Fin n → K := fun i ↦ if x i < 0 then -1 else 1
  let D : Matrix (Fin n) (Fin n) K := Matrix.diagonal d
  have hD : IsSignatureMatrix D := ⟨d, fun i ↦ by dsimp [d]; split_ifs <;> simp, rfl⟩
  let y : Fin n → K := D *ᵥ x
  let B : Matrix (Fin n) (Fin n) K := D * A * D
  have hy_pv2 : IsPV2 B y := (isPV2_conj_signatureMatrix_iff hD A x).mpr hx
  have hy_nonneg : ∀ i, 0 ≤ y i := by
    intro i
    simp only [y, D, d, Matrix.mulVec_diagonal]
    split_ifs with h
    · linarith
    · linarith [not_lt.mp h]
  set α := posSupp y
  have hobs := (isPV2_iff_principalSubmatrix_posSupp B hy_nonneg).mp hy_pv2
  let e : ↥α ≃ Fin α.card := Fintype.equivFinOfCardEq (Fintype.card_coe α)
  let B' : Matrix (Fin α.card) (Fin α.card) K := (principalSubmatrix B α).submatrix e.symm e.symm
  let y' : Fin α.card → K := fun j ↦ y (e.symm j).1
  have hy'_star : IsPV2Star B' y' := by
    refine ⟨?_, ?_, ?_⟩
    · intro h0
      apply hobs.1
      ext i
      have := congrFun h0 (e i)
      simpa [y'] using this
    · intro j
      exact (Finset.mem_filter.mp (e.symm j).2).2
    · intro i
      have hpos : 0 < y (e.symm i).1 := (Finset.mem_filter.mp (e.symm i).2).2
      have hmul : (B' *ᵥ y') i = (principalSubmatrix B α *ᵥ fun j : ↥α ↦ y j.1) (e.symm i) := by
        simp only [B', y', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        exact e.symm.sum_comp (fun j ↦ principalSubmatrix B α (e.symm i) j * y j.1)
      have hprod := hobs.2 (e.symm i)
      rw [← hmul] at hprod
      by_contra hgt
      push Not at hgt
      linarith [mul_pos hpos hgt]
  obtain ⟨β, hβ⟩ := hproc B' y' hy'_star
  let emb : Fin α.card ↪ Fin n :=
    ⟨fun j ↦ (e.symm j).1, fun a b h ↦ e.symm.injective (Subtype.ext h)⟩
  refine ⟨β.map emb, ?_⟩
  have hpm1 : B'.principalMinor β = B.principalMinor (β.map emb) := by
    have hB' : B' = B.submatrix emb emb := rfl
    rw [hB', Matrix.principalMinor_submatrix]
  have hpm2 : B.principalMinor (β.map emb) = A.principalMinor (β.map emb) :=
    principalMinor_conj_signatureMatrix hD A (β.map emb)
  rw [isPV1_iff, ← hpm2, ← hpm1]
  exact hβ

/-- **Formalization Note 2 counterexample (`main.tex` L822–825)**: for `M = diag(-1, 1)`,
`M` is invertible (`det(M) = -1 ≠ 0`) and `det(M|_{\{1\}}) = 1 > 0`, yet column `0` of `M⁻¹`
has no positive entry. Thus reducibility at `i` requires `det(M) > 0` as well as
`det(M|_{[n]\setminus\{i\}}) > 0`. -/
theorem canReduceAt_invertible_counterexample :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    M.det ≠ 0 ∧ 0 < M.principalMinor (Finset.univ.erase (0 : Fin 2)) ∧
      ∀ j : Fin 2, ¬ (0 < M⁻¹ j 0) := by
  intro M
  have hdet : M.det = -1 := by simp [M, Matrix.det_diagonal]
  have hinv : M⁻¹ = M := by
    have hmul : M * M = 1 := by
      simp only [M, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      fin_cases i <;> norm_num
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
    calc
      M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * M) := by rw [hmul]
      _ = (M⁻¹ * M) * M := (Matrix.mul_assoc _ _ _).symm
      _ = M := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  refine ⟨by rw [hdet]; norm_num, ?_, ?_⟩
  · have hdiag := inv_diag_eq_principalMinor_erase_div_det (M := M) (by rw [hdet]; norm_num) 0
    rw [hinv, hdet] at hdiag
    have hm00 : M 0 0 = -1 := by simp [M]
    rw [hm00] at hdiag
    have hpm : M.principalMinor (Finset.univ.erase (0 : Fin 2)) = 1 := by linarith
    linarith
  · intro j
    rw [hinv]
    fin_cases j <;> simp [M]

/-- Reduction scalar `θ_i(M, x) = min_{j : (M⁻¹)_{ji} > 0} x_j / (M⁻¹)_{ji}` (`main.tex`
L822–825, correcting the numerator index typo `x_i` to `x_j`). Returns `0` outside the
reducible domain. -/
@[expose] noncomputable def reduceTheta (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (i : Fin n) : K :=
  let S := Finset.univ.filter fun j : Fin n ↦ 0 < M⁻¹ j i
  if hS : S.Nonempty then
    (S.image fun j ↦ x j / M⁻¹ j i).min' (hS.image _)
  else 0

/-- Reduced sign-reversing vector `r_i(M, x) = x - θ_i(M, x) M⁻¹_{• i}` (`main.tex` L822–825). -/
@[expose] noncomputable def reduceVec (M : Matrix (Fin n) (Fin n) K) (x : Fin n → K)
    (i : Fin n) : Fin n → K :=
  x - reduceTheta M x i • (M⁻¹ *ᵥ Pi.single i 1)

/-- When `CanReduceAt M i`, the diagonal entry `(M⁻¹)_{ii}` is strictly positive. -/
theorem inv_diag_pos_of_canReduceAt {M : Matrix (Fin n) (Fin n) K} {i : Fin n}
    (hred : CanReduceAt M i) : 0 < M⁻¹ i i := by
  rw [inv_diag_eq_principalMinor_erase_div_det (ne_of_gt hred.1) i]
  exact div_pos hred.2 hred.1

/-- Properties of `reduceTheta`: when `CanReduceAt M i` and `x > 0`, `θ_i(M, x) > 0`,
`θ_i(M, x) ≤ x j / M⁻¹ j i` whenever `0 < M⁻¹ j i`, and equality is attained at some `k`. -/
theorem reduceTheta_spec {M : Matrix (Fin n) (Fin n) K} {x : Fin n → K} {i : Fin n}
    (hred : CanReduceAt M i) (hx : ∀ j, 0 < x j) :
    0 < reduceTheta M x i ∧
      (∀ j, 0 < M⁻¹ j i → reduceTheta M x i ≤ x j / M⁻¹ j i) ∧
      ∃ k : Fin n, 0 < M⁻¹ k i ∧ reduceTheta M x i = x k / M⁻¹ k i := by
  set S := Finset.univ.filter fun j : Fin n ↦ 0 < M⁻¹ j i
  have hS : S.Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, inv_diag_pos_of_canReduceAt hred⟩⟩
  have hθ_eq : reduceTheta M x i = (S.image fun j ↦ x j / M⁻¹ j i).min' (hS.image _) := by
    simp [reduceTheta, S, hS]
  have hmem := Finset.min'_mem (S.image fun j ↦ x j / M⁻¹ j i) (hS.image _)
  rw [Finset.mem_image] at hmem
  obtain ⟨k, hkS, hk_eq⟩ := hmem
  have hbk : 0 < M⁻¹ k i := (Finset.mem_filter.mp hkS).2
  refine ⟨?_, ?_, k, hbk, hθ_eq.trans hk_eq.symm⟩
  · rw [hθ_eq, ← hk_eq]
    exact div_pos (hx k) hbk
  · intro j hj
    rw [hθ_eq]
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    exact Finset.min'_le (S.image fun r ↦ x r / M⁻¹ r i) (x j / M⁻¹ j i)
      (Finset.mem_image_of_mem _ hjS)

/-- **Lemma 4 (`lem:reduction preserves sign-reversing`, `main.tex` L827–835)**: if `x > 0`
satisfies `M x ≤ 0` and can be reduced at `i`, then `y^i := reduceVec M x i` satisfies
`y^i ≥ 0`, `M y^i ≤ 0`, and `y^i k = 0` for some `k` (so `|supp_+(y^i)| < n`). -/
theorem reduceVec_nonneg_mulVec_nonpos {M : Matrix (Fin n) (Fin n) K} {x : Fin n → K} {i : Fin n}
    (hred : CanReduceAt M i) (hx : ∀ j, 0 < x j) (hMx : ∀ j, (M *ᵥ x) j ≤ 0) :
    (∀ j, 0 ≤ reduceVec M x i j) ∧
      (∀ j, (M *ᵥ reduceVec M x i) j ≤ 0) ∧
      ∃ k : Fin n, reduceVec M x i k = 0 := by
  obtain ⟨hθ_pos, hθ_le, k, hbk, hθ_eq⟩ := reduceTheta_spec hred hx
  have hcol : ∀ j, (M⁻¹ *ᵥ Pi.single i 1) j = M⁻¹ j i := fun j ↦ by simp [Matrix.mulVec_single]
  refine ⟨?_, ?_, k, ?_⟩
  · intro j
    simp only [reduceVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol]
    by_cases hbj : 0 < M⁻¹ j i
    · have hmul : reduceTheta M x i * M⁻¹ j i ≤ x j := (le_div_iff₀ hbj).mp (hθ_le j hbj)
      linarith
    · have hmul : reduceTheta M x i * M⁻¹ j i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hθ_pos.le (not_lt.mp hbj)
      linarith [hx j]
  · intro j
    have hMcol : M *ᵥ (M⁻¹ *ᵥ Pi.single i 1) = Pi.single i 1 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (ne_of_gt hred.1)),
        Matrix.one_mulVec]
    have hMy : M *ᵥ reduceVec M x i = M *ᵥ x - reduceTheta M x i • Pi.single i 1 := by
      simp only [reduceVec, Matrix.mulVec_sub, Matrix.mulVec_smul, hMcol]
    rw [hMy]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, mul_one]
      linarith [hMx j]
    · rw [Pi.single_eq_of_ne hji, mul_zero, sub_zero]
      exact hMx j
  · simp only [reduceVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hcol, hθ_eq,
      div_mul_cancel₀ _ (ne_of_gt hbk), sub_self]

/-- **Lemma 5 (`lem:y^i not all zero`, `main.tex` L838–843)**: if `n ≥ 2`, `M` is reducible,
and `x > 0` is strictly positive, then `reduceVec M x i ≠ 0` for at least one `i : Fin n`. -/
theorem exists_reduceVec_ne_zero (hn : 2 ≤ n) {M : Matrix (Fin n) (Fin n) K}
    (hred : IsReducibleMatrix M) {x : Fin n → K} (hx : ∀ j, 0 < x j) :
    ∃ i : Fin n, reduceVec M x i ≠ 0 := by
  by_contra hall
  push Not at hall
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h0 : x = reduceTheta M x i₀ • (M⁻¹ *ᵥ Pi.single i₀ 1) := sub_eq_zero.mp (hall i₀)
  have h1 : x = reduceTheta M x i₁ • (M⁻¹ *ᵥ Pi.single i₁ 1) := sub_eq_zero.mp (hall i₁)
  have hθ0 : 0 < reduceTheta M x i₀ := (reduceTheta_spec ⟨hred.1, hred.2 i₀⟩ hx).1
  have hMunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (ne_of_gt hred.1)
  have hMx0 : M *ᵥ x = reduceTheta M x i₀ • Pi.single i₀ 1 := by
    conv_lhs => rw [h0]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit,
      Matrix.one_mulVec]
  have hMx1 : M *ᵥ x = reduceTheta M x i₁ • Pi.single i₁ 1 := by
    conv_lhs => rw [h1]
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMunit,
      Matrix.one_mulVec]
  have heq := congrFun (hMx0.symm.trans hMx1) i₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
    Pi.single_eq_of_ne hne, mul_zero] at heq
  linarith

/-- **Formalization Note 3 counterexample (`main.tex` L846–850)**: for `M = (-1) ∈ ℝ^{1×1}`
(and similarly `M = -I₂`), `x > 0` is a strictly-positive sign-reversing vector and `det(M) ≠ 0`,
yet no column of `M⁻¹` has a positive entry (so `reduce_i` cannot be applied). -/
theorem lemma_reduce_or_det_zero_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    let x : Fin 1 → ℝ := ![1]
    IsPV2Star M x ∧ M.det ≠ 0 ∧ ∀ i j : Fin 1, ¬ (0 < M⁻¹ j i) := by
  intro M x
  have hdet : M.det = -1 := by simp [M]
  have hinv : M⁻¹ = M := by
    have hmul : M * M = 1 := by
      simp only [M, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one with i
      fin_cases i; norm_num
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (by rw [hdet]; norm_num)
    calc
      M⁻¹ = M⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = M⁻¹ * (M * M) := by rw [hmul]
      _ = (M⁻¹ * M) * M := (Matrix.mul_assoc _ _ _).symm
      _ = M := by rw [Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
  refine ⟨⟨?_, ?_, ?_⟩, by rw [hdet]; norm_num, ?_⟩
  · intro h; have := congrFun h 0; norm_num [x] at this
  · intro i; fin_cases i; norm_num [x]
  · intro i; fin_cases i; simp [M, x, Matrix.mulVec_diagonal]
  · intro i j; rw [hinv]; fin_cases i; fin_cases j; simp [M]

/-- **Sharp repair of the unnumbered lemma at `main.tex` L846–850**: given a `(PV2*)` witness
`x > 0` with `M x ≤ 0`, either `M` has a non-positive principal minor of size `n` or `n - 1`,
or `n ≥ 2`, `M` is reducible, and there exists `i` with `reduceVec M x i ≠ 0`. -/
theorem exists_nonpos_minor_or_reduceVec_ne_zero (M : Matrix (Fin n) (Fin n) K) {x : Fin n → K}
    (hx : IsPV2Star M x) :
    M.det ≤ 0 ∨ (∃ i : Fin n, M.principalMinor (Finset.univ.erase i) ≤ 0) ∨
      (2 ≤ n ∧ IsReducibleMatrix M ∧ ∃ i : Fin n, reduceVec M x i ≠ 0) := by
  by_cases hdet : M.det ≤ 0
  · exact Or.inl hdet
  · push Not at hdet
    by_cases hminor : ∃ i : Fin n, M.principalMinor (Finset.univ.erase i) ≤ 0
    · exact Or.inr (Or.inl hminor)
    · push Not at hminor
      have hred : IsReducibleMatrix M := ⟨hdet, hminor⟩
      have hn2 : 2 ≤ n := by
        by_contra hlt
        have hn_cases : n = 0 ∨ n = 1 := by omega
        rcases hn_cases with rfl | rfl
        · exact hx.1 (by ext i; exact i.elim0)
        · have hM00 : M 0 0 = M.det := by simp
          have hMx0 : (M *ᵥ x) 0 = M 0 0 * x 0 := by simp [Matrix.mulVec, dotProduct]
          have hpos : 0 < M 0 0 * x 0 := mul_pos (hM00.symm ▸ hdet) (hx.2.1 0)
          linarith [hx.2.2 0]
      exact Or.inr (Or.inr ⟨hn2, hred, exists_reduceVec_ne_zero hn2 hred hx.2.1⟩)

/-- **Theorem 2 / Algorithm 1 (`alg:find nonpositive minor`, `main.tex` L852–883)**: given a
`(PV2*)` witness `x > 0` with `M x ≤ 0`, produces a `(PV1)` witness `β` with `det(M|_β) ≤ 0`. -/
theorem exists_pv1_of_pv2Star :
    ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) K) {x : Fin m → K},
      IsPV2Star M x → ∃ β : Finset (Fin m), IsPV1 M β := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro M x hx
    rcases exists_nonpos_minor_or_reduceVec_ne_zero M hx with hdet | ⟨i, hi⟩ | ⟨_, hred, i, hy_ne⟩
    · refine ⟨Finset.univ, ?_⟩
      rw [isPV1_iff, Matrix.principalMinor_def]
      let e : ↥(Finset.univ : Finset (Fin m)) ≃ Fin m := Equiv.subtypeUnivEquiv Finset.mem_univ
      have heq : M.submatrix (Subtype.val : ↥(Finset.univ : Finset (Fin m)) → Fin m) Subtype.val =
          M.submatrix e e := rfl
      rwa [heq, Matrix.det_submatrix_equiv_self]
    · exact ⟨Finset.univ.erase i, hi⟩
    · set y := reduceVec M x i
      obtain ⟨hy_nonneg, hMy_nonpos, k, hyk⟩ :=
        reduceVec_nonneg_mulVec_nonpos ⟨hred.1, hred.2 i⟩ hx.2.1 hx.2.2
      set β := posSupp y
      have hk_notMem : k ∉ β := by
        simp only [β, mem_posSupp, not_lt]
        exact hyk.le
      have hcard_lt : β.card < m := by
        have hlt := Finset.card_lt_card (show β ⊂ Finset.univ from
          Finset.ssubset_univ_iff.mpr fun h ↦ hk_notMem (h ▸ Finset.mem_univ k))
        simpa using hlt
      let e : ↥β ≃ Fin β.card := Fintype.equivFinOfCardEq (Fintype.card_coe β)
      let M' : Matrix (Fin β.card) (Fin β.card) K :=
        (principalSubmatrix M β).submatrix e.symm e.symm
      let y' : Fin β.card → K := fun j ↦ y (e.symm j).1
      have hy_pv2 : IsPV2 M y :=
        ⟨hy_ne, fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hy_nonneg j) (hMy_nonpos j)⟩
      have hobs := (isPV2_iff_principalSubmatrix_posSupp M hy_nonneg).mp hy_pv2
      have hy'_star : IsPV2Star M' y' := by
        refine ⟨?_, ?_, ?_⟩
        · intro h0
          apply hobs.1
          ext j
          have := congrFun h0 (e j)
          simpa [y'] using this
        · intro j
          exact (Finset.mem_filter.mp (e.symm j).2).2
        · intro j
          have hpos : 0 < y (e.symm j).1 := (Finset.mem_filter.mp (e.symm j).2).2
          have hmul : (M' *ᵥ y') j =
              (principalSubmatrix M β *ᵥ fun r : ↥β ↦ y r.1) (e.symm j) := by
            simp only [M', y', Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
            exact e.symm.sum_comp (fun r ↦ principalSubmatrix M β (e.symm j) r * y r.1)
          have hprod := hobs.2 (e.symm j)
          rw [← hmul] at hprod
          by_contra hgt
          push Not at hgt
          linarith [mul_pos hpos hgt]
      obtain ⟨γ, hγ⟩ := ih β.card hcard_lt M' hy'_star
      let emb : Fin β.card ↪ Fin m :=
        ⟨fun j ↦ (e.symm j).1, fun a b h ↦ e.symm.injective (Subtype.ext h)⟩
      refine ⟨γ.map emb, ?_⟩
      have hM' : M' = M.submatrix emb emb := rfl
      rw [isPV1_iff, ← Matrix.principalMinor_submatrix M emb γ, ← hM']
      exact hγ

/-- Full mathematical `(PV2) → (PV1)` conversion (`main.tex` Section 2.2, Corollary 1 +
Theorem 2). -/
theorem exists_pv1_of_pv2 (M : Matrix (Fin n) (Fin n) K) {x : Fin n → K} (hx : IsPV2 M x) :
    ∃ γ : Finset (Fin n), IsPV1 M γ :=
  pv1_of_pv2_of_pv2Star_procedure M hx fun B _ hy ↦ exists_pv1_of_pv2Star B hy

/-- Equivalence between `IsPMatrix` and the absence of `(PV1)` or `(PV2)` witnesses over any
linearly ordered field `K`. -/
theorem isPMatrix_iff_not_exists_pv2 (M : Matrix (Fin n) (Fin n) K) :
    IsPMatrix M ↔ ¬ ∃ x : Fin n → K, IsPV2 M x := by
  constructor
  · rintro hM ⟨x, hx⟩
    obtain ⟨γ, hγ⟩ := exists_pv1_of_pv2 M hx
    exact (hM γ).not_ge hγ
  · intro hno α
    by_contra hle
    exact hno (pv1_to_pv2_exact M (not_lt.mp hle))

end Section22SignReversingToMinors

end Papers.arxiv_2110_05644
