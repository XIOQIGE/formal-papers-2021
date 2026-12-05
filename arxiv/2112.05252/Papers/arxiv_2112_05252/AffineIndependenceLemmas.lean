module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengqiao Luo, "Polyhedral Analysis of a
   Polytope from a Service Center Location Problem with a Type of Decision-Dependent Customer
   Demand", arXiv:2112.05252, https://arxiv.org/abs/2112.05252. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Interval.Set.Infinite

/-!
# Affine and Linear Independence Lemmas for Polyhedral Facet Analysis

This module formalizes the affine and linear independence lemmas under standard Lean axioms
for proving facetness of lifted and projected facility-location polytopes.

## Main declarations

* `Papers.«arxiv-2112.05252».exists_linearIndependent_of_affineIndependent`: any `n + 1` affinely
  independent vectors contain `n` linearly independent vectors obtained by omitting one index.
* `Papers.«arxiv-2112.05252».affineIndependent_sumElim_of_disjoint_span`: the disjoint-span union
  of an affinely independent family and a linearly independent family is affinely independent.
* `Papers.«arxiv-2112.05252».exists_pos_lt_linearIndependent_add_smul`: small positive ray
  perturbation `u_k + ε • v_k` preserving joint linear independence with `v'`.
* `Papers.«arxiv-2112.05252».not_forall_lemma3b_unrepaired`: counterexample in `ℝ³` showing that
  affine independence of `v` alone does not suffice for the ray-perturbation affine independence
  statement when `0 ∈ affineSpan ℝ (Set.range v)`.
* `Papers.«arxiv-2112.05252».exists_pos_lt_affineIndependent_add_smul`: sharp repaired ray
  perturbation theorem for affine independence under `0 ∉ affineSpan ℝ (Set.range v)`.
* `Papers.«arxiv-2112.05252».exists_pos_lt_affineIndependent_add_smul_of_linearIndependent`:
  corollary under `LinearIndependent ℝ v`.
* `Papers.«arxiv-2112.05252».cyclicDiffVec`,
  `Papers.«arxiv-2112.05252».affineIndependent_cyclicDiffVec`: cyclic basis differences
  `e_i - e_{i + 1}` in `ℝⁿ` are affinely independent.
* `Papers.«arxiv-2112.05252».blockDiffVec`,
  `Papers.«arxiv-2112.05252».affineIndependent_blockDiff`,
  `Papers.«arxiv-2112.05252».affineIndependent_blockDiff_fin`: combined intra-block consecutive
  differences and cyclic inter-block differences form `N = ∑ l, n_l` affinely independent vectors.
* `Papers.«arxiv-2112.05252».PerturbationSpace`,
  `Papers.«arxiv-2112.05252».perturbationSet`,
  `Papers.«arxiv-2112.05252».not_forall_lemma5_unrepaired`,
  `Papers.«arxiv-2112.05252».exists_affineIndependent_perturbationSet`: counterexample when
  `1^n ∈ affineSpan ℝ (Set.range w)` and sharp repaired theorem producing `(l + m + 1) * n`
  affinely independent vectors in `perturbationSet` whenever `ε ≠ 0` and
  `1^n ∉ affineSpan ℝ (Set.range w)`.

## Source correspondence

* Section 2.1, Lemma 1 (`\label{lem:n+1->n}`) ↔ `exists_linearIndependent_of_affineIndependent`
* Section 2.1, Lemma 2 (`\label{lem:aff-indpt}`) ↔ `affineIndependent_sumElim_of_disjoint_span`,
  `affineIndependent_sumElim_of_disjoint_span_pi`
* Section 2.1, Lemma 3(a) (`\label{lem:u+ev_ind}`) ↔ `exists_pos_lt_linearIndependent_add_smul`
* Section 2.1, Lemma 3(b) (`\label{lem:u+ev_ind}`) ↔ `not_forall_lemma3b_unrepaired`,
  `exists_pos_lt_affineIndependent_add_smul`,
  `exists_pos_lt_affineIndependent_add_smul_of_linearIndependent`
* Section 2.1, Lemma 4(a)–(b) (`\label{lem:S^l_W_aff_ind}`) ↔ `cyclicDiffVec`,
  `affineIndependent_cyclicDiffVec`, `blockDiffVec`, `affineIndependent_blockDiff`,
  `blockDiffVecFin`, `affineIndependent_blockDiff_fin`
* Section 2.1, Lemma 5 (`\label{lem:lin-indpt}`) ↔ `PerturbationSpace`, `perturbationSet`,
  `not_forall_lemma5_unrepaired`, `exists_affineIndependent_perturbationSet`

## Formalization notes

Two statement discrepancies in Section 2.1 of `arXiv:2112.05252v1` are documented with explicit
counterexamples and sharp repaired statements:

1. In Lemma 3(b) (`\label{lem:u+ev_ind}`), the final step of the proof deduces `α_k = 0` for all
   `k` from `∑_k α_k v_k = 0`, which requires linear independence of `v` (equivalently,
   `AffineIndependent ℝ v` together with `0 ∉ affineSpan ℝ (Set.range v)`) rather than affine
   independence alone. When `0 ∈ affineSpan ℝ (Set.range v)`, e.g. `v_1 = (1, 0, 0)` and
   `v_2 = (-1, 0, 0)` with `u_1 = (0, 1, 1)`, `u_2 = (0, 1, -1)`, and `v'_1 = (0, 1, 0)` in `ℝ³`,
   every perturbation satisfies `v'_1 = (1/2)(u_1 + ε v_1) + (1/2)(u_2 + ε v_2)` and fails to be
   affinely independent (`not_forall_lemma3b_unrepaired`). Adding
   `0 ∉ affineSpan ℝ (Set.range v)` yields `exists_pos_lt_affineIndependent_add_smul`.
2. In Lemma 5 (`\label{lem:lin-indpt}`), the perturbation scalar `ε` must be nonzero (`ε ≠ 0`),
   and the linearly independent binary vectors `w^1, …, w^n ∈ {0, 1}^n` must satisfy
   `1^n ∉ affineSpan ℝ (Set.range w)`. When `1^n ∈ affineSpan ℝ (Set.range w)` — for instance
   `w^1 = (1, 1)` and `w^2 = (1, 0)` with `l = 2, m = 1, n = 2` and zero base vectors — the entire
   set `S` lies in a codimension-2 affine subspace of `ℝ^8`, so no `8` points of `S` can be
   affinely independent (`not_forall_lemma5_unrepaired`). Under `ε ≠ 0` and
   `1^n ∉ affineSpan ℝ (Set.range w)`, `exists_affineIndependent_perturbationSet` establishes the
   existence of `(l + m + 1) * n` affinely independent vectors in `S`.
-/

public section

namespace Papers.arxiv_2112_05252

/-! ### Section 2.1, Lemma 1: Linearly independent subfamily of affinely independent vectors -/

/-- Any family of `n + 1` affinely independent vectors in a real vector space contains `n`
linearly independent vectors obtained by omitting a single index `i₀`. -/
theorem exists_linearIndependent_of_affineIndependent {V : Type*} [AddCommGroup V] [Module ℝ V]
    {n : ℕ} {v : Fin (n + 1) → V} (hv : AffineIndependent ℝ v) :
    ∃ i₀ : Fin (n + 1), LinearIndependent ℝ (v ∘ i₀.succAbove) := by
  classical
  have hvec_le : vectorSpan ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range v) := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨p₁, ⟨i₁, rfl⟩, p₂, ⟨i₂, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i₁, rfl⟩) (Submodule.subset_span ⟨i₂, rfl⟩)
  have hfin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hn_le : n ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v)) :=
    (hv.finrank_vectorSpan (Fintype.card_fin (n + 1))).symm.trans_le
      (Submodule.finrank_mono hvec_le)
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' ℝ v
  have hκ_fin : Fintype κ := Fintype.ofInjective a ha_inj
  have hcard_κ : Fintype.card κ = Module.finrank ℝ (Submodule.span ℝ (Set.range v)) := by
    rw [← hspan_a, finrank_span_eq_card hli_a]
  let s : Finset (Fin (n + 1)) := Finset.univ.image a
  have hs_card : n ≤ s.card := by
    rw [Finset.card_image_of_injective _ ha_inj, Finset.card_univ, hcard_κ]
    exact hn_le
  obtain ⟨t, hts, ht_card⟩ := Finset.exists_subset_card_eq hs_card
  have hcompl_card : tᶜ.card = 1 := by
    have htot := Finset.card_add_card_compl t
    rw [Fintype.card_fin] at htot
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcompl_card
  refine ⟨i₀, ?_⟩
  have hli_s : LinearIndepOn ℝ v (s : Set (Fin (n + 1))) := by
    have heq : (s : Set (Fin (n + 1))) = Set.range a := by
      ext j
      simp [s]
    rw [heq, linearIndepOn_range_iff ha_inj]
    exact hli_a
  have hli_t : LinearIndepOn ℝ v (t : Set (Fin (n + 1))) :=
    hli_s.mono (Finset.coe_subset.mpr hts)
  have ht_eq : (t : Set (Fin (n + 1))) = Set.range i₀.succAbove := by
    ext j
    have hj_compl : j ∈ tᶜ ↔ j = i₀ := by rw [hi₀, Finset.mem_singleton]
    rw [Finset.mem_coe, ← Finset.notMem_compl, hj_compl]
    exact ⟨fun hj ↦ Fin.exists_succAbove_eq hj, by rintro ⟨k, rfl⟩; exact i₀.succAbove_ne k⟩
  rw [ht_eq, linearIndepOn_range_iff (Fin.succAbove_right_injective)] at hli_t
  exact hli_t

/-! ### Section 2.1, Lemma 2: Disjoint-span union of affine and linear independent families -/

/-- If `v : Fin k → V` is affinely independent, `u : Fin m → V` is linearly independent, and their
linear spans have trivial intersection, then the combined family `Sum.elim v u` is affinely
independent. -/
theorem affineIndependent_sumElim_of_disjoint_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    {k m : ℕ} {v : Fin k → V} {u : Fin m → V} (hv : AffineIndependent ℝ v)
    (hu : LinearIndependent ℝ u)
    (hdisj : Disjoint (Submodule.span ℝ (Set.range u)) (Submodule.span ℝ (Set.range v))) :
    AffineIndependent ℝ (Sum.elim v u) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hwsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw0, Fintype.sum_sum_type] at hwsum
  have h_eq : ∑ j : Fin m, w (Sum.inr j) • u j = -∑ i : Fin k, w (Sum.inl i) • v i :=
    eq_neg_of_add_eq_zero_right hwsum
  have hu_mem : ∑ j : Fin m, w (Sum.inr j) • u j ∈ Submodule.span ℝ (Set.range u) :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hv_mem : ∑ j : Fin m, w (Sum.inr j) • u j ∈ Submodule.span ℝ (Set.range v) := by
    rw [h_eq]
    exact Submodule.neg_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hu_zero : ∑ j : Fin m, w (Sum.inr j) • u j = 0 :=
    hdisj.le_bot ⟨hu_mem, hv_mem⟩
  have hwinr : ∀ j : Fin m, w (Sum.inr j) = 0 :=
    Fintype.linearIndependent_iff.mp hu (fun j ↦ w (Sum.inr j)) hu_zero
  have hw0_inl : ∑ i : Fin k, w (Sum.inl i) = 0 := by
    rw [Fintype.sum_sum_type] at hw0
    simpa [hwinr] using hw0
  have hwsum_inl : ∑ i : Fin k, w (Sum.inl i) • v i = 0 := by
    simpa [hu_zero] using hwsum
  have hwinl : ∀ i : Fin k, w (Sum.inl i) = 0 := by
    rw [affineIndependent_iff_of_fintype] at hv
    refine hv (fun i ↦ w (Sum.inl i)) hw0_inl ?_
    rwa [Finset.weightedVSub_eq_linear_combination _ hw0_inl]
  rintro (i | j)
  · exact hwinl i
  · exact hwinr j

/-- Specialization of `affineIndependent_sumElim_of_disjoint_span` to coordinate space
`Fin n → ℝ`. -/
theorem affineIndependent_sumElim_of_disjoint_span_pi {n k m : ℕ}
    {v : Fin k → Fin n → ℝ} {u : Fin m → Fin n → ℝ} (hv : AffineIndependent ℝ v)
    (hu : LinearIndependent ℝ u)
    (hdisj : Disjoint (Submodule.span ℝ (Set.range u)) (Submodule.span ℝ (Set.range v))) :
    AffineIndependent ℝ (Sum.elim v u) :=
  affineIndependent_sumElim_of_disjoint_span hv hu hdisj

/-! ### Section 2.1, Lemma 3(a): Ray perturbation preserving linear independence -/

/-- Let `B(X)` be the `(m × (n + l))` polynomial matrix with columns `u_k + X • v_k` and `v'_{k'}`.
For any `ε : ℝ`, evaluating `det (B(X)ᵀ * B(X))` at `ε` yields `det (B_εᵀ * B_ε)`. -/
private lemma eval_det_gram_poly {l m n : ℕ} (v u : Fin n → Fin m → ℝ) (v' : Fin l → Fin m → ℝ)
    (ε : ℝ) :
    let BP : Matrix (Fin m) (Fin n ⊕ Fin l) (Polynomial ℝ) :=
      Matrix.of fun i col ↦
        Sum.elim
          (fun k ↦ Polynomial.C (u k i) + Polynomial.C (v k i) * Polynomial.X)
          (fun k' ↦ Polynomial.C (v' k' i)) col
    let Bε : Matrix (Fin m) (Fin n ⊕ Fin l) ℝ :=
      Matrix.of fun i col ↦ Sum.elim (fun k ↦ u k + ε • v k) v' col i
    Polynomial.eval ε (BP.transpose * BP).det = (Bε.transpose * Bε).det := by
  intro BP Bε
  rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext col₁ col₂
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
    map_sum, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  · rcases col₁ with k₁ | k₁
    · simp [BP, Bε]; ring
    · simp [BP, Bε]
  · rcases col₂ with k₂ | k₂
    · simp [BP, Bε]; ring
    · simp [BP, Bε]

/-- A real matrix `M : Matrix (Fin m) ι ℝ` has linearly independent columns if and only if the
Gram matrix `Mᵀ * M` has nonzero determinant. -/
private lemma linearIndependent_cols_iff_det_transpose_mul_self_ne_zero {m : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (M : Matrix (Fin m) ι ℝ) :
    LinearIndependent ℝ M.col ↔ (M.transpose * M).det ≠ 0 := by
  have hker : Function.Injective M.mulVec ↔ Function.Injective (M.transpose * M).mulVec := by
    change Function.Injective M.mulVecLin ↔ Function.Injective (M.transpose * M).mulVecLin
    rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_transpose_mul_self]
  rw [← Matrix.mulVec_injective_iff, hker, Matrix.mulVec_injective_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- If `v : Fin n → Fin m → ℝ` and `v' : Fin l → Fin m → ℝ` are jointly linearly independent,
then for every `r > 0` there exists `ε ∈ (0, r)` such that the perturbed family
`Sum.elim (fun k ↦ u k + ε • v k) v'` is linearly independent. -/
theorem exists_pos_lt_linearIndependent_add_smul {l m n : ℕ}
    {v u : Fin n → Fin m → ℝ} {v' : Fin l → Fin m → ℝ}
    (hlin : LinearIndependent ℝ (Sum.elim v v')) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ LinearIndependent ℝ (Sum.elim (fun k ↦ u k + ε • v k) v') := by
  let BP : Matrix (Fin m) (Fin n ⊕ Fin l) (Polynomial ℝ) :=
    Matrix.of fun i col ↦
      Sum.elim
        (fun k ↦ Polynomial.C (u k i) + Polynomial.C (v k i) * Polynomial.X)
        (fun k' ↦ Polynomial.C (v' k' i)) col
  let P : Polynomial ℝ := (BP.transpose * BP).det
  -- Reversed polynomial `Q(t) = det (AP(t)ᵀ * AP(t))` satisfies `eval 0 Q = det (A₀ᵀ * A₀) ≠ 0`
  let AP : Matrix (Fin m) (Fin n ⊕ Fin l) (Polynomial ℝ) :=
    Matrix.of fun i col ↦
      Sum.elim
        (fun k ↦ Polynomial.C (v k i) + Polynomial.C (u k i) * Polynomial.X)
        (fun k' ↦ Polynomial.C (v' k' i)) col
  let Q : Polynomial ℝ := (AP.transpose * AP).det
  have hQ0 : Polynomial.eval 0 Q ≠ 0 := by
    let A0 : Matrix (Fin m) (Fin n ⊕ Fin l) ℝ :=
      Matrix.of fun i col ↦ Sum.elim v v' col i
    have heval : Polynomial.eval 0 Q = (A0.transpose * A0).det := by
      simpa [A0, Q, AP] using eval_det_gram_poly u v v' 0
    rw [heval]
    have hcol : A0.col = Sum.elim v v' := by
      ext col i
      rfl
    exact (linearIndependent_cols_iff_det_transpose_mul_self_ne_zero A0).mp (hcol ▸ hlin)
  have hQ_ne_zero : Q ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
  -- Since `Q ≠ 0` and `(0, 1)` is infinite, choose `t₀ ∈ (0, 1)` with `eval t₀ Q ≠ 0`
  have hex_t₀ : ∃ t₀ : ℝ, 0 < t₀ ∧ Polynomial.eval t₀ Q ≠ 0 := by
    by_contra! hall_t
    have hinf_t : Set.Infinite {t : ℝ | Polynomial.IsRoot Q t} := by
      refine (Set.Ioo_infinite zero_lt_one).mono fun t ht ↦ ?_
      exact hall_t t ht.1
    exact hQ_ne_zero (Polynomial.eq_zero_of_infinite_isRoot Q hinf_t)
  obtain ⟨t₀, ht₀_pos, hQt₀⟩ := hex_t₀
  have ht₀_ne : t₀ ≠ 0 := ht₀_pos.ne'
  let x₀ : ℝ := t₀⁻¹
  have hx₀_ne : x₀ ≠ 0 := inv_ne_zero ht₀_ne
  -- Relate `eval x₀ P` to `eval t₀ Q` via diagonal column scaling by `x₀` on `Fin n`
  have hPx₀ : Polynomial.eval x₀ P ≠ 0 := by
    let Bx₀ : Matrix (Fin m) (Fin n ⊕ Fin l) ℝ :=
      Matrix.of fun i col ↦ Sum.elim (fun k ↦ u k + x₀ • v k) v' col i
    let At₀ : Matrix (Fin m) (Fin n ⊕ Fin l) ℝ :=
      Matrix.of fun i col ↦ Sum.elim (fun k ↦ v k + t₀ • u k) v' col i
    have hevalP : Polynomial.eval x₀ P = (Bx₀.transpose * Bx₀).det :=
      eval_det_gram_poly v u v' x₀
    have hevalQ : Polynomial.eval t₀ Q = (At₀.transpose * At₀).det :=
      eval_det_gram_poly u v v' t₀
    rw [hevalP]
    have hAt₀_li : LinearIndependent ℝ At₀.col :=
      (linearIndependent_cols_iff_det_transpose_mul_self_ne_zero At₀).mpr (hevalQ ▸ hQt₀)
    have hBx₀_li : LinearIndependent ℝ Bx₀.col := by
      let unitsScale : Fin n ⊕ Fin l → ℝˣ :=
        Sum.elim (fun _ ↦ Units.mk0 x₀ hx₀_ne) (fun _ ↦ 1)
      have hscale : Bx₀.col = fun col ↦ (unitsScale col : ℝ) • At₀.col col := by
        ext col i
        rcases col with k | k'
        · simp only [Matrix.col_apply, Bx₀, At₀, Matrix.of_apply, Sum.elim_inl, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul, unitsScale, Units.val_mk0, x₀]
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht₀_ne, one_mul, add_comm]
        · simp [Bx₀, At₀, unitsScale, Function.swap]
      rw [hscale]
      exact hAt₀_li.units_smul unitsScale
    exact (linearIndependent_cols_iff_det_transpose_mul_self_ne_zero Bx₀).mp hBx₀_li
  have hP_ne_zero : P ≠ 0 := fun h0 ↦ hPx₀ (by simp [h0])
  by_contra! hall
  have hinf : Set.Infinite {ε : ℝ | Polynomial.IsRoot P ε} := by
    refine (Set.Ioo_infinite hr).mono ?_
    intro ε hε
    rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def]
    have hnot_li : ¬ LinearIndependent ℝ (Sum.elim (fun k ↦ u k + ε • v k) v') :=
      hall ε hε.1 hε.2
    let Bε : Matrix (Fin m) (Fin n ⊕ Fin l) ℝ :=
      Matrix.of fun i col ↦ Sum.elim (fun k ↦ u k + ε • v k) v' col i
    have hcol : Bε.col = Sum.elim (fun k ↦ u k + ε • v k) v' := by
      ext col i
      rfl
    have hdet0 : (Bε.transpose * Bε).det = 0 := by
      by_contra hne
      exact hnot_li
        (hcol ▸ (linearIndependent_cols_iff_det_transpose_mul_self_ne_zero Bε).mpr hne)
    rw [← hdet0]
    exact eval_det_gram_poly v u v' ε
  exact hP_ne_zero (Polynomial.eq_zero_of_infinite_isRoot P hinf)

/-! ### Section 2.1, Lemma 3(b): Counterexample and sharp repaired statement -/

/-- Explicit counterexample in `ℝ³` (`m = 3, n = 2, l = 1`) showing that if `v` is affinely
independent with `0 ∈ affineSpan ℝ (Set.range v)`, then even when `v'` is linearly independent,
`span(v') ≤ span(u)`, and `Disjoint (span(v)) (span(u))`, the perturbed family
`Sum.elim (fun k ↦ u k + ε • v k) v'` can fail to be affinely independent for every `ε : ℝ`. -/
theorem not_forall_lemma3b_unrepaired :
    ∃ (l m n : ℕ) (v u : Fin n → Fin m → ℝ) (v' : Fin l → Fin m → ℝ),
      max n l ≤ m ∧ 0 < n ∧
      AffineIndependent ℝ v ∧
      LinearIndependent ℝ v' ∧
      Submodule.span ℝ (Set.range v') ≤ Submodule.span ℝ (Set.range u) ∧
      Disjoint (Submodule.span ℝ (Set.range v)) (Submodule.span ℝ (Set.range u)) ∧
      ∀ ε : ℝ, ¬ AffineIndependent ℝ (Sum.elim (fun k ↦ u k + ε • v k) v') := by
  let v : Fin 2 → Fin 3 → ℝ := ![![1, 0, 0], ![-1, 0, 0]]
  let u : Fin 2 → Fin 3 → ℝ := ![![0, 1, 1], ![0, 1, -1]]
  let v' : Fin 1 → Fin 3 → ℝ := ![![0, 1, 0]]
  refine ⟨1, 3, 2, v, u, v', by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [affineIndependent_iff_of_fintype]; intro w hw0 hwsum
    rw [Finset.weightedVSub_eq_linear_combination _ hw0, Fin.sum_univ_two] at hwsum
    rw [Fin.sum_univ_two] at hw0
    have h0 : w 0 * 1 + w 1 * (-1) = 0 := by simpa [v] using congr_fun hwsum 0
    intro i; fin_cases i
    · change w 0 = 0; linarith
    · change w 1 = 0; linarith
  · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    rw [Fin.sum_univ_one] at hg
    have h1 : g 0 = 0 := by simpa [v'] using congr_fun hg 1
    fin_cases i; exact h1
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨i, rfl⟩; fin_cases i
    change v' 0 ∈ Submodule.span ℝ (Set.range u)
    have heq : v' 0 = (1 / 2 : ℝ) • u 0 + (1 / 2 : ℝ) • u 1 := by
      ext j; fin_cases j <;> norm_num [v', u]
    rw [heq]; exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  · rw [Submodule.disjoint_def]; intro x hxv hxu
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxv
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxu
    ext j; fin_cases j
    · rw [← hβ, Fin.sum_univ_two]; simp [u]
    · rw [Fin.sum_univ_two]; simp [v]
    · rw [Fin.sum_univ_two]; simp [v]
  · intro ε haff; rw [affineIndependent_iff_of_fintype] at haff
    let w : Fin 2 ⊕ Fin 1 → ℝ := Sum.elim ![(1 / 2 : ℝ), (1 / 2 : ℝ)] ![-1]
    have hw0 : ∑ idx, w idx = 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one]; norm_num [w]
    have hwsum :
        Finset.univ.weightedVSub (Sum.elim (fun k ↦ u k + ε • v k) v') w = 0 := by
      rw [Finset.weightedVSub_eq_linear_combination _ hw0, Fintype.sum_sum_type,
        Fin.sum_univ_two, Fin.sum_univ_one]
      ext j; fin_cases j
      · simp [w, u, v, v']
      · simp [w, u, v, v']; norm_num
      · simp [w, u, v, v']
    have hw_inr := haff w hw0 hwsum (Sum.inr 0); norm_num [w] at hw_inr

/-- A finite family `v : ι → V` over `ℝ` is linearly independent if and only if it is affinely
independent and `0 ∉ affineSpan ℝ (Set.range v)`. -/
private lemma linearIndependent_iff_affineIndependent_and_zero_notMem_affineSpan
    {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*} [Finite ι] {v : ι → V} :
    LinearIndependent ℝ v ↔ AffineIndependent ℝ v ∧ (0 : V) ∉ affineSpan ℝ (Set.range v) := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hli
    refine ⟨hli.affineIndependent, fun h0 ↦ ?_⟩
    obtain ⟨w, hw1, hcomb⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype h0
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
    have hw_zero := Fintype.linearIndependent_iff.mp hli w hcomb.symm
    have : (0 : ℝ) = 1 := by simpa [hw_zero] using hw1.symm
    norm_num at this
  · rintro ⟨haff, h0_notMem⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_cases hsum : ∑ i, g i = 0
    · rw [affineIndependent_iff_of_fintype] at haff
      refine haff g hsum ?_
      rwa [Finset.weightedVSub_eq_linear_combination _ hsum]
    · exfalso
      let s : ℝ := ∑ i, g i
      let w : ι → ℝ := fun i ↦ s⁻¹ * g i
      have hw1 : ∑ i, w i = 1 := by
        simp only [w, ← Finset.mul_sum]
        exact inv_mul_cancel₀ hsum
      have h0_eq : (0 : V) = Finset.univ.affineCombination ℝ v w := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
        simp only [w, mul_smul, ← Finset.smul_sum, hg, smul_zero]
      exact h0_notMem (h0_eq ▸ affineCombination_mem_affineSpan hw1 v)

/-- Sharp repaired ray-perturbation theorem for affine independence: if `v : Fin n → Fin m → ℝ` is
affinely independent with `0 ∉ affineSpan ℝ (Set.range v)`, `v' : Fin l → Fin m → ℝ` is linearly
independent, `span(v') ≤ span(u)`, and `Disjoint (span(v)) (span(u))`, then for every `r > 0`
there exists `ε ∈ (0, r)` such that `Sum.elim (fun k ↦ u k + ε • v k) v'` is affinely
independent. -/
theorem exists_pos_lt_affineIndependent_add_smul {l m n : ℕ}
    {v u : Fin n → Fin m → ℝ} {v' : Fin l → Fin m → ℝ}
    (hv : AffineIndependent ℝ v) (hv0 : (0 : Fin m → ℝ) ∉ affineSpan ℝ (Set.range v))
    (hv' : LinearIndependent ℝ v')
    (hspan : Submodule.span ℝ (Set.range v') ≤ Submodule.span ℝ (Set.range u))
    (hdisj : Disjoint (Submodule.span ℝ (Set.range v)) (Submodule.span ℝ (Set.range u)))
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ AffineIndependent ℝ (Sum.elim (fun k ↦ u k + ε • v k) v') := by
  have hv_lin : LinearIndependent ℝ v :=
    linearIndependent_iff_affineIndependent_and_zero_notMem_affineSpan.mpr ⟨hv, hv0⟩
  -- Embed into `Fin (m + 1) → ℝ` by prepending `1` to `v` and `0` to `u`
  let vLift : Fin n → Fin (m + 1) → ℝ := fun k ↦ Fin.cons 1 (v k)
  let uLift : Fin n → Fin (m + 1) → ℝ := fun k ↦ Fin.cons 0 (u k)
  let emptyAux : Fin 0 → Fin (m + 1) → ℝ := Fin.elim0
  have hvLift_lin : LinearIndependent ℝ (Sum.elim vLift emptyAux) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg idx ↦ ?_
    rcases idx with k | k0
    · rw [Fintype.sum_sum_type] at hg
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, Sum.elim_inl] at hg
      have hgv : ∑ j : Fin n, g (Sum.inl j) • v j = 0 := by
        ext i
        simpa [vLift] using congr_fun hg i.succ
      exact Fintype.linearIndependent_iff.mp hv_lin (fun j ↦ g (Sum.inl j)) hgv k
    · exact k0.elim0
  obtain ⟨ε, hε_pos, hε_lt, hε_lift_lin⟩ :=
    exists_pos_lt_linearIndependent_add_smul hvLift_lin hr
  have hε_ne : ε ≠ 0 := hε_pos.ne'
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  -- Deduce affine independence of `fun k ↦ u k + ε • v k` from `hε_lift_lin`
  have huε_aff : AffineIndependent ℝ (fun k ↦ u k + ε • v k) := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw0 hwsum
    rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hwsum
    have hlift_zero : ∑ k : Fin n, w k • (uLift k + ε • vLift k) = 0 := by
      ext j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, uLift, vLift, Fin.cons_zero,
          zero_add, smul_eq_mul, mul_one, ← Finset.sum_mul, hw0, zero_mul, Pi.zero_apply]
      · simpa [uLift, vLift] using congr_fun hwsum i
    have hg_zero :
        ∑ idx : Fin n ⊕ Fin 0,
          Sum.elim w Fin.elim0 idx •
            Sum.elim (fun k ↦ uLift k + ε • vLift k) emptyAux idx = 0 := by
      rw [Fintype.sum_sum_type]
      simpa using hlift_zero
    intro k
    exact Fintype.linearIndependent_iff.mp hε_lift_lin (Sum.elim w Fin.elim0) hg_zero (Sum.inl k)
  -- Show `Disjoint (span (range v')) (span (range (u + ε • v)))`
  have hdisj' :
      Disjoint (Submodule.span ℝ (Set.range v'))
        (Submodule.span ℝ (Set.range fun k ↦ u k + ε • v k)) := by
    rw [Submodule.disjoint_def]
    intro x hxv' hxuε
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hxuε
    have hεv_eq : ε • ∑ k, α k • v k = ∑ k, α k • (u k + ε • v k) - ∑ k, α k • u k := by
      rw [Finset.smul_sum]
      ext i
      simp only [Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hεv_in_v : ε • ∑ k, α k • v k ∈ Submodule.span ℝ (Set.range v) :=
      Submodule.smul_mem _ _
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have hεv_in_u : ε • ∑ k, α k • v k ∈ Submodule.span ℝ (Set.range u) := by
      rw [hεv_eq]
      exact Submodule.sub_mem _ (hspan hxv')
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have hεv_zero : ε • ∑ k, α k • v k = 0 := hdisj.le_bot ⟨hεv_in_v, hεv_in_u⟩
    have hv_sum_zero : ∑ k, α k • v k = 0 := (smul_eq_zero.mp hεv_zero).resolve_left hε_ne
    have hα_zero : ∀ k, α k = 0 := Fintype.linearIndependent_iff.mp hv_lin α hv_sum_zero
    simp [hα_zero]
  exact affineIndependent_sumElim_of_disjoint_span huε_aff hv' hdisj'

/-- Corollary of `exists_pos_lt_affineIndependent_add_smul` under `LinearIndependent ℝ v`. -/
theorem exists_pos_lt_affineIndependent_add_smul_of_linearIndependent {l m n : ℕ}
    {v u : Fin n → Fin m → ℝ} {v' : Fin l → Fin m → ℝ}
    (hv : LinearIndependent ℝ v) (hv' : LinearIndependent ℝ v')
    (hspan : Submodule.span ℝ (Set.range v') ≤ Submodule.span ℝ (Set.range u))
    (hdisj : Disjoint (Submodule.span ℝ (Set.range v)) (Submodule.span ℝ (Set.range u)))
    {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ AffineIndependent ℝ (Sum.elim (fun k ↦ u k + ε • v k) v') := by
  obtain ⟨hv_aff, hv0⟩ :=
    linearIndependent_iff_affineIndependent_and_zero_notMem_affineSpan.mp hv
  exact exists_pos_lt_affineIndependent_add_smul hv_aff hv0 hv' hspan hdisj hr

/-! ### Section 2.1, Lemma 4(a) & 4(b): Cyclic and block difference vectors -/

/-- The `i`-th cyclic consecutive standard-basis difference vector `e_i - e_{(i + 1) mod n}` in
`Fin n → ℝ` for `n > 0`. -/
def cyclicDiffVec (n : ℕ) [NeZero n] (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1 - Pi.single ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ 1

theorem cyclicDiffVec_def (n : ℕ) [NeZero n] (i : Fin n) :
    cyclicDiffVec n i =
      Pi.single i 1 - Pi.single ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ 1 := by
  rfl

@[simp, grind =]
theorem cyclicDiffVec_apply (n : ℕ) [NeZero n] (i j : Fin n) :
    cyclicDiffVec n i j =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) j -
        (Pi.single ⟨(i.1 + 1) % n, Nat.mod_lt _ (NeZero.pos n)⟩ (1 : ℝ) : Fin n → ℝ) j := by
  rfl

/-- For any `n > 0`, the `n` cyclic difference vectors `e_i - e_{i + 1}` in `Fin n → ℝ` are
affinely independent. -/
theorem affineIndependent_cyclicDiffVec (n : ℕ) [NeZero n] :
    AffineIndependent ℝ (cyclicDiffVec n) := by
  have hn_pos : 0 < n := NeZero.pos n
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hwsum
  rw [Finset.weightedVSub_eq_linear_combination _ hw0] at hwsum
  -- Show `w ⟨m, hm⟩ = w ⟨0, hn_pos⟩` by induction on `m < n`
  have hw_const : ∀ (m : ℕ) (hm : m < n), w ⟨m, hm⟩ = w ⟨0, hn_pos⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ihm =>
      intro hm_succ
      have hm_lt : m < n := Nat.lt_of_succ_lt hm_succ
      have hcoord := congr_fun hwsum ⟨m + 1, hm_succ⟩
      simp only [Finset.sum_apply, Pi.smul_apply, cyclicDiffVec_apply, smul_eq_mul,
        Pi.zero_apply, mul_sub, Finset.sum_sub_distrib] at hcoord
      have hsum1 :
          ∑ i : Fin n, w i * (Pi.single i (1 : ℝ) : Fin n → ℝ) ⟨m + 1, hm_succ⟩ =
            w ⟨m + 1, hm_succ⟩ := by
        rw [Finset.sum_eq_single ⟨m + 1, hm_succ⟩]
        · simp
        · intro i _ hne
          simp [Pi.single_eq_of_ne' hne]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      have hsum2 :
          ∑ i : Fin n,
            w i * (Pi.single ⟨(i.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ (1 : ℝ) : Fin n → ℝ)
              ⟨m + 1, hm_succ⟩ = w ⟨m, hm_lt⟩ := by
        rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
        · have hmod : (m + 1) % n = m + 1 := Nat.mod_eq_of_lt hm_succ
          have hfin : (⟨(m + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = ⟨m + 1, hm_succ⟩ :=
            Fin.ext hmod
          simp [hfin]
        · intro i _ hne
          have hne_mod :
              (⟨(i.1 + 1) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) ≠ ⟨m + 1, hm_succ⟩ := by
            intro heq
            have hval : (i.1 + 1) % n = m + 1 := congr_arg Fin.val heq
            have hi2 := i.2
            have hi_lt : i.1 + 1 < n := by
              by_contra! hge
              have hi_eq : i.1 + 1 = n := by omega
              rw [hi_eq, Nat.mod_self] at hval
              omega
            rw [Nat.mod_eq_of_lt hi_lt] at hval
            have hi_eq_m : i.1 = m := by omega
            exact hne (Fin.ext hi_eq_m)
          simp [Pi.single_eq_of_ne' hne_mod]
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum1, hsum2] at hcoord
      have heq : w ⟨m + 1, hm_succ⟩ = w ⟨m, hm_lt⟩ := sub_eq_zero.mp hcoord
      exact heq.trans (ihm hm_lt)
  have hw_all_eq : ∀ i : Fin n, w i = w ⟨0, hn_pos⟩ := fun i ↦ hw_const i.1 i.2
  have hw0_const : (n : ℝ) * w ⟨0, hn_pos⟩ = 0 := by
    have h1 : ∑ i : Fin n, w i = ∑ _i : Fin n, w ⟨0, hn_pos⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hw_all_eq i
    rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hw0
    exact hw0
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hw_zero : w ⟨0, hn_pos⟩ = 0 := (mul_eq_zero.mp hw0_const).resolve_left hn_ne
  intro i
  rw [hw_all_eq i, hw_zero]

/-- Intra-block consecutive difference vector `e^{n_l}_i - e^{n_l}_{i + 1}` in the block space
`(Σ l : Fin k, Fin (n l)) → ℝ` for `p : Σ l : Fin k, Fin (n l - 1)`. -/
def intraBlockDiffVec {k : ℕ} (n : Fin k → ℕ) (p : Σ l : Fin k, Fin (n l - 1)) :
    (Σ l : Fin k, Fin (n l)) → ℝ :=
  Pi.single ⟨p.1, ⟨p.2.1, by omega⟩⟩ 1 - Pi.single ⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩ 1

theorem intraBlockDiffVec_def {k : ℕ} (n : Fin k → ℕ) (p : Σ l : Fin k, Fin (n l - 1)) :
    intraBlockDiffVec n p =
      Pi.single ⟨p.1, ⟨p.2.1, by omega⟩⟩ 1 - Pi.single ⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩ 1 := by
  rfl

/-- Cyclic inter-block difference vector `e^{n_l}_0 - e^{n_{(l + 1) mod k}}_0` in the block space
`(Σ l : Fin k, Fin (n l)) → ℝ` when `k > 0` and each block has size `2 ≤ n l`. -/
def interBlockDiffVec {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) (l : Fin k) :
    (Σ l' : Fin k, Fin (n l')) → ℝ :=
  Pi.single ⟨l, ⟨0, by have := hn l; omega⟩⟩ 1 -
    Pi.single ⟨⟨(l.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩,
      ⟨0, by have := hn ⟨(l.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩; omega⟩⟩ 1

theorem interBlockDiffVec_def {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (l : Fin k) :
    interBlockDiffVec n hn l =
      Pi.single ⟨l, ⟨0, by have := hn l; omega⟩⟩ 1 -
        Pi.single ⟨⟨(l.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩,
          ⟨0, by have := hn ⟨(l.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩; omega⟩⟩ 1 := by
  rfl

/-- Combined family `(⋃_l U^l) ∪ V` of intra-block and cyclic inter-block difference vectors on
`(Σ l : Fin k, Fin (n l)) → ℝ`, indexed by `(Σ l : Fin k, Fin (n l - 1)) ⊕ Fin k`. -/
def blockDiffVec {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) :
    ((Σ l : Fin k, Fin (n l - 1)) ⊕ Fin k) → (Σ l : Fin k, Fin (n l)) → ℝ :=
  Sum.elim (intraBlockDiffVec n) (interBlockDiffVec n hn)

theorem blockDiffVec_def {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) :
    blockDiffVec n hn = Sum.elim (intraBlockDiffVec n) (interBlockDiffVec n hn) := by
  rfl

@[simp, grind =]
theorem blockDiffVec_inl {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (p : Σ l : Fin k, Fin (n l - 1)) :
    blockDiffVec n hn (Sum.inl p) = intraBlockDiffVec n p := by
  rfl

@[simp, grind =]
theorem blockDiffVec_inr {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) (l : Fin k) :
    blockDiffVec n hn (Sum.inr l) = interBlockDiffVec n hn l := by
  rfl

/-- Equivalence identifying the index type `(Σ l : Fin k, Fin (n l - 1)) ⊕ Fin k` of
`blockDiffVec` with `Fin (∑ l, n l)` whenever `∀ l, 2 ≤ n l`. -/
def blockDiffIndexEquiv {k : ℕ} (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) :
    ((Σ l : Fin k, Fin (n l - 1)) ⊕ Fin k) ≃ Fin (∑ l : Fin k, n l) :=
  let eSigma : (Σ l : Fin k, Fin (n l - 1)) ≃ Fin (∑ l : Fin k, (n l - 1)) := finSigmaFinEquiv
  let hsum : (∑ l : Fin k, (n l - 1)) + k = ∑ l : Fin k, n l := by
    calc
      (∑ l : Fin k, (n l - 1)) + k = (∑ l : Fin k, (n l - 1)) + ∑ _l : Fin k, 1 := by simp
      _ = ∑ l : Fin k, ((n l - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ l : Fin k, n l := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have := hn l
        omega
  (eSigma.sumCongr (Equiv.refl (Fin k))).trans (finSumFinEquiv.trans (finCongr hsum))

/-- Transported version of `blockDiffVec` indexed by `Fin (∑ l, n l)` in `Fin (∑ l, n l) → ℝ`
via `finSigmaFinEquiv` and `blockDiffIndexEquiv`. -/
def blockDiffVecFin {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (idx : Fin (∑ l : Fin k, n l)) : Fin (∑ l : Fin k, n l) → ℝ :=
  blockDiffVec n hn ((blockDiffIndexEquiv n hn).symm idx) ∘ finSigmaFinEquiv.symm

theorem blockDiffVecFin_def {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (idx : Fin (∑ l : Fin k, n l)) :
    blockDiffVecFin n hn idx =
      blockDiffVec n hn ((blockDiffIndexEquiv n hn).symm idx) ∘ finSigmaFinEquiv.symm := by
  rfl

/-- Coordinate value of `intraBlockDiffVec n p` at `q : Σ l : Fin k, Fin (n l)`. -/
private lemma intraBlockDiffVec_apply_eq {k : ℕ} (n : Fin k → ℕ)
    (p : Σ l : Fin k, Fin (n l - 1)) (q : Σ l : Fin k, Fin (n l)) :
    intraBlockDiffVec n p q =
      (if p.1 = q.1 ∧ p.2.1 = q.2.1 then (1 : ℝ) else 0) -
        (if p.1 = q.1 ∧ p.2.1 + 1 = q.2.1 then (1 : ℝ) else 0) := by
  rw [intraBlockDiffVec_def, Pi.sub_apply]
  congr 1
  · by_cases h : p.1 = q.1 ∧ p.2.1 = q.2.1
    · rcases q with ⟨ql, qj⟩
      rcases p with ⟨pl, pi⟩
      dsimp at h
      rcases h with ⟨rfl, hval⟩
      have hfin : (⟨pi.1, by omega⟩ : Fin (n pl)) = qj := Fin.ext hval
      rw [hfin, Pi.single_eq_same, ite_eq_left ⟨rfl, hval⟩]
    · have hne : (⟨p.1, ⟨p.2.1, by omega⟩⟩ : Σ l : Fin k, Fin (n l)) ≠ q := by
        intro heq
        apply h
        refine ⟨congr_arg Sigma.fst heq, ?_⟩
        simpa using congr_arg (fun x : Σ l : Fin k, Fin (n l) ↦ x.2.1) heq
      rw [Pi.single_eq_of_ne' hne, ite_eq_right h]
  · by_cases h : p.1 = q.1 ∧ p.2.1 + 1 = q.2.1
    · rcases q with ⟨ql, qj⟩
      rcases p with ⟨pl, pi⟩
      dsimp at h
      rcases h with ⟨rfl, hval⟩
      have hfin : (⟨pi.1 + 1, by omega⟩ : Fin (n pl)) = qj := Fin.ext hval
      rw [hfin, Pi.single_eq_same, ite_eq_left ⟨rfl, hval⟩]
    · have hne : (⟨p.1, ⟨p.2.1 + 1, by omega⟩⟩ : Σ l : Fin k, Fin (n l)) ≠ q := by
        intro heq
        apply h
        refine ⟨congr_arg Sigma.fst heq, ?_⟩
        simpa using congr_arg (fun x : Σ l : Fin k, Fin (n l) ↦ x.2.1) heq
      rw [Pi.single_eq_of_ne' hne, ite_eq_right h]

/-- Coordinate value of `interBlockDiffVec n hn l` at `q : Σ l' : Fin k, Fin (n l')`. -/
private lemma interBlockDiffVec_apply_eq {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (l : Fin k) (q : Σ l' : Fin k, Fin (n l')) :
    interBlockDiffVec n hn l q =
      if q.2.1 = 0 then cyclicDiffVec k l q.1 else 0 := by
  rw [interBlockDiffVec_def, Pi.sub_apply, cyclicDiffVec_apply]
  let lNext : Fin k := ⟨(l.1 + 1) % k, Nat.mod_lt _ (NeZero.pos k)⟩
  split_ifs with hq0
  · rcases q with ⟨l', j⟩
    dsimp at hq0 ⊢
    have hj : j = ⟨0, by have := hn l'; omega⟩ := Fin.ext hq0
    congr 1
    · by_cases hll : l' = l
      · subst hll; simp [hj]
      · have hne : (⟨l', j⟩ : Σ s : Fin k, Fin (n s)) ≠ ⟨l, ⟨0, by have := hn l; omega⟩⟩ :=
          fun h ↦ hll (congr_arg Sigma.fst h)
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hll]
    · by_cases hll : l' = lNext
      · subst hll; simp [hj, lNext]
      · have hne :
            (⟨l', j⟩ : Σ s : Fin k, Fin (n s)) ≠ ⟨lNext, ⟨0, by have := hn lNext; omega⟩⟩ :=
          fun h ↦ hll (congr_arg Sigma.fst h)
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hll]
  · have hne1 : q ≠ ⟨l, ⟨0, by have := hn l; omega⟩⟩ := by
      intro h
      exact hq0 (by simpa using congr_arg (fun x : Σ s : Fin k, Fin (n s) ↦ x.2.1) h)
    have hne2 : q ≠ ⟨lNext, ⟨0, by have := hn lNext; omega⟩⟩ := by
      intro h
      exact hq0 (by simpa using congr_arg (fun x : Σ s : Fin k, Fin (n s) ↦ x.2.1) h)
    rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, sub_zero]

/-- Evaluating a linear combination `∑ p, α p • intraBlockDiffVec n p` at the last coordinate
`⟨l, ⟨n l - 1, _⟩⟩` of block `l` yields `-α ⟨l, ⟨n l - 2, _⟩⟩`. -/
private lemma sum_intraBlockDiffVec_last {k : ℕ} (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l)
    (α : (Σ l : Fin k, Fin (n l - 1)) → ℝ) (l : Fin k) :
    (∑ p : Σ l' : Fin k, Fin (n l' - 1), α p • intraBlockDiffVec n p)
      ⟨l, ⟨n l - 1, by have := hn l; omega⟩⟩ =
      -α ⟨l, ⟨n l - 2, by have := hn l; omega⟩⟩ := by
  have hnl := hn l
  let pLast : Σ l' : Fin k, Fin (n l' - 1) := ⟨l, ⟨n l - 2, by omega⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, intraBlockDiffVec_apply_eq, smul_eq_mul]
  rw [Finset.sum_eq_single pLast]
  · have h1 : ¬ (pLast.1 = l ∧ pLast.2.1 = n l - 1) := by
      simp only [pLast]
      omega
    have h2 : pLast.1 = l ∧ pLast.2.1 + 1 = n l - 1 := ⟨rfl, by dsimp [pLast]; omega⟩
    rw [ite_eq_right h1, ite_eq_left h2]
    ring
  · intro p _ hp_ne
    have h1 : ¬ (p.1 = l ∧ p.2.1 = n l - 1) := by
      rintro ⟨hl, hval⟩
      subst hl
      have hp2 := p.2.2
      omega
    have h2 : ¬ (p.1 = l ∧ p.2.1 + 1 = n l - 1) := by
      rintro ⟨hl, hval⟩
      rcases p with ⟨pl, pi⟩
      dsimp at hl hval
      subst hl
      have hpi : pi.1 = n pl - 2 := by omega
      exact hp_ne (Sigma.ext rfl (heq_of_eq (Fin.ext hpi)))
    rw [ite_eq_right h1, ite_eq_right h2]
    ring
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Evaluating `∑ p, α p • intraBlockDiffVec n p` at an interior coordinate `⟨l, ⟨m + 1, _⟩⟩` with
`m + 1 < n l - 1` yields `α ⟨l, ⟨m + 1, _⟩⟩ - α ⟨l, ⟨m, _⟩⟩`. -/
private lemma sum_intraBlockDiffVec_interior {k : ℕ} (n : Fin k → ℕ)
    (α : (Σ l : Fin k, Fin (n l - 1)) → ℝ) (l : Fin k) (m : ℕ) (hm : m + 1 < n l - 1) :
    (∑ p : Σ l' : Fin k, Fin (n l' - 1), α p • intraBlockDiffVec n p)
      ⟨l, ⟨m + 1, by omega⟩⟩ =
      α ⟨l, ⟨m + 1, hm⟩⟩ - α ⟨l, ⟨m, by omega⟩⟩ := by
  let p₁ : Σ l' : Fin k, Fin (n l' - 1) := ⟨l, ⟨m + 1, hm⟩⟩
  let p₂ : Σ l' : Fin k, Fin (n l' - 1) := ⟨l, ⟨m, by omega⟩⟩
  simp only [Finset.sum_apply, Pi.smul_apply, intraBlockDiffVec_apply_eq, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single p₁]
    · simp [p₁]
    · intro p _ hp_ne
      have hnot : ¬ (p.1 = l ∧ p.2.1 = m + 1) := by
        rintro ⟨hl, hval⟩
        rcases p with ⟨pl, pi⟩
        dsimp at hl hval
        subst hl
        exact hp_ne (Sigma.ext rfl (heq_of_eq (Fin.ext hval)))
      rw [ite_eq_right hnot, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · rw [Finset.sum_eq_single p₂]
    · simp [p₂]
    · intro p _ hp_ne
      have hnot : ¬ (p.1 = l ∧ p.2.1 + 1 = m + 1) := by
        rintro ⟨hl, hval⟩
        rcases p with ⟨pl, pi⟩
        dsimp at hl hval
        subst hl
        have hpi : pi.1 = m := by omega
        exact hp_ne (Sigma.ext rfl (heq_of_eq (Fin.ext hpi)))
      rw [ite_eq_right hnot, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

/-- If `∑ p, α p • intraBlockDiffVec n p` vanishes on all coordinates `⟨l, ⟨j, _⟩⟩` with `1 ≤ j`
(for `2 ≤ n l`), then `α = 0`. -/
private lemma eq_zero_of_sum_intraBlockDiffVec_eq_zero_on_pos {k : ℕ} (n : Fin k → ℕ)
    (hn : ∀ l, 2 ≤ n l) (α : (Σ l : Fin k, Fin (n l - 1)) → ℝ)
    (hzero : ∀ (l : Fin k) (j : Fin (n l)), 0 < j.1 →
      (∑ p : Σ l' : Fin k, Fin (n l' - 1), α p • intraBlockDiffVec n p) ⟨l, j⟩ = 0) :
    ∀ p, α p = 0 := by
  intro ⟨l, ⟨i, hi⟩⟩
  have hnl : 2 ≤ n l := hn l
  -- Prove by induction on `d` for `m` satisfying `m + d + 2 = n l`
  suffices ∀ (d : ℕ) (m : ℕ) (hm : m < n l - 1), m + d + 2 = n l → α ⟨l, ⟨m, hm⟩⟩ = 0 by
    have hi_le : i + 2 ≤ n l := by omega
    exact this (n l - (i + 2)) i hi (by omega)
  intro d
  induction d with
  | zero =>
    intro m hm hd
    have hm_eq : m = n l - 2 := by omega
    subst hm_eq
    have hlast := sum_intraBlockDiffVec_last n hn α l
    have hz := hzero l ⟨n l - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ (Nat.sub_pos_of_lt hnl)
    linarith
  | succ d ihd =>
    intro m hm hd
    have hm1 : m + 1 < n l - 1 := by omega
    have hinter := sum_intraBlockDiffVec_interior n α l m hm1
    have hz := hzero l ⟨m + 1, by omega⟩ (Nat.succ_pos m)
    have hnext : α ⟨l, ⟨m + 1, hm1⟩⟩ = 0 := ihd (m + 1) hm1 (by omega)
    linarith

/-- For `k > 0` and block sizes `n : Fin k → ℕ` with `∀ l, 2 ≤ n l`, the combined family
`blockDiffVec n hn` of intra-block consecutive difference vectors and cyclic inter-block
difference vectors is affinely independent in `(Σ l : Fin k, Fin (n l)) → ℝ`. -/
theorem affineIndependent_blockDiff {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) :
    AffineIndependent ℝ (blockDiffVec n hn) := by
  -- Swap `Sum` order via `Equiv.sumComm` to apply `affineIndependent_sumElim_of_disjoint_span`
  have hcomm :
      blockDiffVec n hn =
        Sum.elim (interBlockDiffVec n hn) (intraBlockDiffVec n) ∘ Equiv.sumComm _ _ := by
    ext (p | l) <;> rfl
  rw [hcomm, affineIndependent_equiv]
  -- 1. `interBlockDiffVec n hn` is affinely independent via embedding `Fin k → ℝ` at index `0`
  let embed0 : (Fin k → ℝ) →ₗ[ℝ] ((Σ l : Fin k, Fin (n l)) → ℝ) :=
    { toFun := fun f q ↦ if q.2.1 = 0 then f q.1 else 0
      map_add' := fun f g ↦ by
        ext q
        by_cases h : q.2.1 = 0 <;> simp [h]
      map_smul' := fun c f ↦ by
        ext q
        by_cases h : q.2.1 = 0 <;> simp [h] }
  have hembed0_inj : Function.Injective embed0 := by
    intro f g hfg
    ext l
    have hq := congr_fun hfg ⟨l, ⟨0, by have := hn l; omega⟩⟩
    simpa [embed0] using hq
  have hinter_eq : interBlockDiffVec n hn = embed0.toAffineMap ∘ cyclicDiffVec k := by
    ext l q
    exact interBlockDiffVec_apply_eq n hn l q
  have hinter_aff : AffineIndependent ℝ (interBlockDiffVec n hn) := by
    rw [hinter_eq]
    exact (affineIndependent_cyclicDiffVec k).map' embed0.toAffineMap hembed0_inj
  -- 2. `intraBlockDiffVec n` is linearly independent
  have hintra_lin : LinearIndependent ℝ (intraBlockDiffVec n) := by
    refine Fintype.linearIndependent_iff.mpr fun α hα ↦
      eq_zero_of_sum_intraBlockDiffVec_eq_zero_on_pos n hn α (fun l j _ ↦ congr_fun hα ⟨l, j⟩)
  -- 3. `Disjoint (span (range intra)) (span (range inter))`
  have hdisj :
      Disjoint (Submodule.span ℝ (Set.range (intraBlockDiffVec n)))
        (Submodule.span ℝ (Set.range (interBlockDiffVec n hn))) := by
    rw [Submodule.disjoint_def]
    intro x hx_intra hx_inter
    obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_intra
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_inter
    have hzero_pos : ∀ (l : Fin k) (j : Fin (n l)), 0 < j.1 →
        (∑ p, α p • intraBlockDiffVec n p) ⟨l, j⟩ = 0 := by
      intro l j hj_pos
      rw [← hβ, Finset.sum_apply]
      refine Finset.sum_eq_zero fun l₀ _ ↦ ?_
      simp only [Pi.smul_apply, interBlockDiffVec_apply_eq, smul_eq_mul]
      have hj_ne : j.1 ≠ 0 := by omega
      rw [ite_eq_right hj_ne, mul_zero]
    have hα0 := eq_zero_of_sum_intraBlockDiffVec_eq_zero_on_pos n hn α hzero_pos
    simp [hα0]
  -- Apply `affineIndependent_sumElim_of_disjoint_span` by reindexing `intraBlockDiffVec` over `Fin`
  let M : ℕ := ∑ l : Fin k, (n l - 1)
  let eSigma : (Σ l : Fin k, Fin (n l - 1)) ≃ Fin M := finSigmaFinEquiv
  let uFin : Fin M → (Σ l : Fin k, Fin (n l)) → ℝ := intraBlockDiffVec n ∘ eSigma.symm
  have huFin_lin : LinearIndependent ℝ uFin :=
    (linearIndependent_equiv eSigma.symm).mpr hintra_lin
  have hrange_uFin : Set.range uFin = Set.range (intraBlockDiffVec n) := by
    ext x
    simp [uFin, eSigma.symm.surjective.range_comp]
  have hdisj_fin :
      Disjoint (Submodule.span ℝ (Set.range uFin))
        (Submodule.span ℝ (Set.range (interBlockDiffVec n hn))) := by
    rwa [hrange_uFin]
  have haff_fin : AffineIndependent ℝ (Sum.elim (interBlockDiffVec n hn) uFin) :=
    affineIndependent_sumElim_of_disjoint_span hinter_aff huFin_lin hdisj_fin
  have heq_sum :
      Sum.elim (interBlockDiffVec n hn) (intraBlockDiffVec n) =
        Sum.elim (interBlockDiffVec n hn) uFin ∘ (Equiv.refl (Fin k)).sumCongr eSigma := by
    ext (l | p)
    · rfl
    · simp [uFin]
  rw [heq_sum, affineIndependent_equiv]
  exact haff_fin

/-- Coordinate-space version of `affineIndependent_blockDiff`: for `k > 0` and `∀ l, 2 ≤ n l`, the
`N = ∑ l, n l` vectors `blockDiffVecFin n hn` in `Fin (∑ l, n l) → ℝ` are affinely independent. -/
theorem affineIndependent_blockDiff_fin {k : ℕ} [NeZero k] (n : Fin k → ℕ) (hn : ∀ l, 2 ≤ n l) :
    AffineIndependent ℝ (blockDiffVecFin n hn) := by
  let linEquiv : ((Σ l : Fin k, Fin (n l)) → ℝ) ≃ₗ[ℝ] (Fin (∑ l : Fin k, n l) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ finSigmaFinEquiv.symm
  have heq :
      blockDiffVecFin n hn =
        linEquiv.toAffineEquiv ∘ blockDiffVec n hn ∘ (blockDiffIndexEquiv n hn).symm := by
    ext idx j
    rfl
  rw [heq, AffineEquiv.affineIndependent_iff, affineIndependent_equiv]
  exact affineIndependent_blockDiff n hn

/-! ### Section 2.1, Lemma 5: Perturbation set counterexample and sharp repaired theorem -/

/-- Ambient direct-sum space `ℝ^{l × n} × ℝ^{m × n} × ℝ^n` for the perturbation construction. -/
abbrev PerturbationSpace (l m n : ℕ) : Type :=
  (Fin l → Fin n → ℝ) × (Fin m → Fin n → ℝ) × (Fin n → ℝ)

/-- Standard matrix unit `e_i ⊗ e_j` in `Fin r → Fin c → ℝ` with entry `1` at `(i, j)` and `0`
elsewhere. -/
def matrixUnit {r c : ℕ} (i : Fin r) (j : Fin c) : Fin r → Fin c → ℝ :=
  Pi.single i (Pi.single j (1 : ℝ) : Fin c → ℝ)

theorem matrixUnit_def {r c : ℕ} (i : Fin r) (j : Fin c) :
    matrixUnit i j = Pi.single i (Pi.single j (1 : ℝ) : Fin c → ℝ) := by
  rfl

@[simp, grind =]
theorem matrixUnit_apply {r c : ℕ} (i i' : Fin r) (j j' : Fin c) :
    matrixUnit i j i' j' = if i' = i ∧ j' = j then 1 else 0 := by
  rw [matrixUnit_def]
  by_cases hi : i' = i
  · subst hi
    simp only [Pi.single_eq_same, true_and]
    by_cases hj : j' = j
    · subst hj; simp
    · simp [hj]
  · simp [hi]

private lemma sum_matrixUnit {r c : ℕ} (i : Fin r) (j : Fin c) :
    ∑ i' : Fin r, ∑ j' : Fin c, matrixUnit i j i' j' = 1 := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [hj']
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- The combined perturbation set `S = (⋃_k (U^k ∪ V^k)) ∪ Y ∪ W` in `PerturbationSpace l m n`,
where `J_k = {j : w k j = 1}`:
- `U^k` perturbs `(u k, v k, w k)` in the first component by `ε • (e_{ij} - e_{i'j})` for `i ≠ i'`
  and `j ∈ J_k`;
- `V^k` perturbs `(u k, v k, w k)` in the second component by `ε • e_{ij}` for `i ∈ Fin m` and
  `j ∈ J_k`;
- `Y` perturbs `(u', v', 1^n)` in the first component by `ε • (e_{0,j} - e_{0,j+1})` for `0 < l`,
  `0 < n`, and `j ∈ Fin n` (with cyclic wrap `n ↦ 0`);
- `W` consists of the base triples `(u k, v k, w k)` for `k ∈ Fin n`. -/
def perturbationSet {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) : Set (PerturbationSpace l m n) :=
  (⋃ k : Fin n,
    {p | ∃ (i i' : Fin l) (j : Fin n), i ≠ i' ∧ w k j = 1 ∧
      p = (u k + ε • (matrixUnit i j - matrixUnit i' j), v k, w k)} ∪
    {p | ∃ (i : Fin m) (j : Fin n), w k j = 1 ∧
      p = (u k, v k + ε • matrixUnit i j, w k)}) ∪
  {p | ∃ (hl : 0 < l) (hn : 0 < n) (j : Fin n),
    let i0 : Fin l := ⟨0, hl⟩
    let jNext : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
    p = (u' + ε • (matrixUnit i0 j - matrixUnit i0 jNext), v', fun _ ↦ 1)} ∪
  {p | ∃ k : Fin n, p = (u k, v k, w k)}

theorem perturbationSet_def {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) :
    perturbationSet u v u' v' w ε =
      (⋃ k : Fin n,
        {p | ∃ (i i' : Fin l) (j : Fin n), i ≠ i' ∧ w k j = 1 ∧
          p = (u k + ε • (matrixUnit i j - matrixUnit i' j), v k, w k)} ∪
        {p | ∃ (i : Fin m) (j : Fin n), w k j = 1 ∧
          p = (u k, v k + ε • matrixUnit i j, w k)}) ∪
      {p | ∃ (hl : 0 < l) (hn : 0 < n) (j : Fin n),
        let i0 : Fin l := ⟨0, hl⟩
        let jNext : Fin n := ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
        p = (u' + ε • (matrixUnit i0 j - matrixUnit i0 jNext), v', fun _ ↦ 1)} ∪
      {p | ∃ k : Fin n, p = (u k, v k, w k)} := by
  rfl

/-- Complete membership characterization for `perturbationSet`. -/
@[simp, grind =]
theorem mem_perturbationSet_iff {l m n : ℕ}
    {u : Fin n → Fin l → Fin n → ℝ} {v : Fin n → Fin m → Fin n → ℝ}
    {u' : Fin l → Fin n → ℝ} {v' : Fin m → Fin n → ℝ}
    {w : Fin n → Fin n → ℝ} {ε : ℝ} {p : PerturbationSpace l m n} :
    p ∈ perturbationSet u v u' v' w ε ↔
      (∃ (k : Fin n) (i i' : Fin l) (j : Fin n), i ≠ i' ∧ w k j = 1 ∧
        p = (u k + ε • (matrixUnit i j - matrixUnit i' j), v k, w k)) ∨
      (∃ (k : Fin n) (i : Fin m) (j : Fin n), w k j = 1 ∧
        p = (u k, v k + ε • matrixUnit i j, w k)) ∨
      (∃ (hl : 0 < l) (hn : 0 < n) (j : Fin n),
        p = (u' + ε • (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩),
          v', fun _ ↦ 1)) ∨
      (∃ k : Fin n, p = (u k, v k, w k)) := by
  rw [perturbationSet_def]
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, exists_or, or_assoc]

/-- Membership of a base vector `(u k, v k, w k)` from `W` in `perturbationSet`. -/
theorem mem_perturbationSet_base {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) (k : Fin n) :
    (u k, v k, w k) ∈ perturbationSet u v u' v' w ε := by
  rw [perturbationSet_def]; exact Or.inr ⟨k, rfl⟩

/-- Membership of a `U^k`-perturbation vector in `perturbationSet`. -/
theorem mem_perturbationSet_first {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) {k : Fin n} {i i' : Fin l} {j : Fin n}
    (hii' : i ≠ i') (hw : w k j = 1) :
    (u k + ε • (matrixUnit i j - matrixUnit i' j), v k, w k) ∈
      perturbationSet u v u' v' w ε := by
  rw [perturbationSet_def]
  exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, Or.inl ⟨i, i', j, hii', hw, rfl⟩⟩))

/-- Membership of a `V^k`-perturbation vector in `perturbationSet`. -/
theorem mem_perturbationSet_second {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) {k : Fin n} (i : Fin m) {j : Fin n} (hw : w k j = 1) :
    (u k, v k + ε • matrixUnit i j, w k) ∈ perturbationSet u v u' v' w ε := by
  rw [perturbationSet_def]
  exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, Or.inr ⟨i, j, hw, rfl⟩⟩))

/-- Membership of a `Y`-perturbation vector in `perturbationSet`. -/
theorem mem_perturbationSet_cyclic {l m n : ℕ}
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    (w : Fin n → Fin n → ℝ) (ε : ℝ) (hl : 0 < l) (hn : 0 < n) (j : Fin n) :
    (u' + ε • (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩),
      v', fun _ ↦ 1) ∈ perturbationSet u v u' v' w ε := by
  rw [perturbationSet_def]; exact Or.inl (Or.inr ⟨hl, hn, j, rfl⟩)

/-- Dimension of `PerturbationSpace l m n` over `ℝ` is `(l + m + 1) * n`. -/
private lemma finrank_perturbationSpace (l m n : ℕ) :
    Module.finrank ℝ (PerturbationSpace l m n) = (l + m + 1) * n := by
  simp only [PerturbationSpace, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  ring

private lemma sum_smul_matrixUnit {r c : ℕ} (s : ℝ) (i : Fin r) (j : Fin c) :
    ∑ i' : Fin r, ∑ j' : Fin c, (s • matrixUnit i j) i' j' = s := by
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_matrixUnit, mul_one]

/-- Explicit counterexample (`l = 2, m = 1, n = 2`) showing that when `w 0 = ![1, 1]` and
`w 1 = ![1, 0]` (so `LinearIndependent ℝ w` and `w i j ∈ {0, 1}`, while
`(fun _ ↦ 1) = w 0 ∈ affineSpan ℝ (Set.range w)`), the set `perturbationSet 0 0 0 0 w ε` lies in
a 6-dimensional affine subspace of `PerturbationSpace 2 1 2 ≅ ℝ^8`, so no `8` points in
`perturbationSet` can be affinely independent for any `ε : ℝ`. -/
theorem not_forall_lemma5_unrepaired :
    let u : Fin 2 → Fin 2 → Fin 2 → ℝ := 0
    let v : Fin 2 → Fin 1 → Fin 2 → ℝ := 0
    let u' : Fin 2 → Fin 2 → ℝ := 0
    let v' : Fin 1 → Fin 2 → ℝ := 0
    let w : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
    LinearIndependent ℝ w ∧
    (∀ i j, w i j = 0 ∨ w i j = 1) ∧
    ∀ (ε : ℝ) (f : Fin ((2 + 1 + 1) * 2) → PerturbationSpace 2 1 2),
      Set.range f ⊆ perturbationSet u v u' v' w ε → ¬ AffineIndependent ℝ f := by
  dsimp only
  let u : Fin 2 → Fin 2 → Fin 2 → ℝ := 0
  let v : Fin 2 → Fin 1 → Fin 2 → ℝ := 0
  let u' : Fin 2 → Fin 2 → ℝ := 0
  let v' : Fin 1 → Fin 2 → ℝ := 0
  let w : Fin 2 → Fin 2 → ℝ := ![![1, 1], ![1, 0]]
  refine ⟨?_, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    rw [Fin.sum_univ_two] at hg
    have h0 : g 0 + g 1 = 0 := by simpa [w] using congr_fun hg 0
    have h1 : g 0 = 0 := by simpa [w] using congr_fun hg 1
    fin_cases i
    · exact h1
    · change g 1 = 0; linarith
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro ε f hsub haff
    have h_invar : ∀ p ∈ perturbationSet u v u' v' w ε,
        (∑ i : Fin 2, ∑ j : Fin 2, p.1 i j) = 0 ∧ p.2.2 0 = 1 := by
      intro p hp; rw [perturbationSet_def] at hp
      rcases hp with ((hpUV | hpY) | hpW)
      · rw [Set.mem_iUnion] at hpUV; rcases hpUV with ⟨k, hpU | hpV⟩
        · rcases hpU with ⟨i, i', j, _, _, rfl⟩
          refine ⟨?_, by fin_cases k <;> simp [w]⟩
          simp only [u, Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, Pi.sub_apply,
            smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
            sum_matrixUnit, sub_self]
        · rcases hpV with ⟨i, j, _, rfl⟩; exact ⟨by simp [u], by fin_cases k <;> simp [w]⟩
      · rcases hpY with ⟨hl, hn, j, rfl⟩
        refine ⟨?_, rfl⟩
        simp only [u', Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, Pi.sub_apply,
          smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum,
          sum_matrixUnit, sub_self]
      · rcases hpW with ⟨k, rfl⟩; exact ⟨by simp [u], by fin_cases k <;> simp [w]⟩
    let Φ : PerturbationSpace 2 1 2 →ₗ[ℝ] (ℝ × ℝ) :=
      { toFun := fun p ↦ (∑ i : Fin 2, ∑ j : Fin 2, p.1 i j, p.2.2 0)
        map_add' := fun p q ↦ Prod.ext (by simp [Finset.sum_add_distrib]) rfl
        map_smul' := fun c p ↦ Prod.ext (by simp; ring) rfl }
    have hvec_ker : vectorSpan ℝ (Set.range f) ≤ LinearMap.ker Φ := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨p₁, ⟨idx₁, rfl⟩, p₂, ⟨idx₂, rfl⟩, rfl⟩
      have hp₁ := h_invar (f idx₁) (hsub ⟨idx₁, rfl⟩)
      have hp₂ := h_invar (f idx₂) (hsub ⟨idx₂, rfl⟩)
      change Φ (f idx₁ - f idx₂) = 0; rw [map_sub, sub_eq_zero]
      exact Prod.ext (hp₁.1.trans hp₂.1.symm) (hp₁.2.trans hp₂.2.symm)
    have hΦ_surj : Function.Surjective Φ := fun ⟨a, b⟩ ↦
      ⟨(a • matrixUnit 0 0, 0, fun j ↦ if j = 0 then b else 0),
        Prod.ext (sum_smul_matrixUnit a 0 0) (by simp [Φ])⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, finrank_perturbationSpace] at hrn
    have hker_dim : Module.finrank ℝ (LinearMap.ker Φ) = 6 := by omega
    have hvec_le_6 : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) ≤ 6 :=
      (Submodule.finrank_mono hvec_ker).trans hker_dim.le
    have hvec_eq_7 : Module.finrank ℝ (vectorSpan ℝ (Set.range f)) = 7 :=
      haff.finrank_vectorSpan (by simp)
    omega

/-- Every matrix `a : Fin l → Fin n → ℝ` with total entry sum `0` lies in the submodule `D`
whenever `(e_{i,j} - e_{i+1,j}, 0, 0) ∈ D` for all `i + 1 < l, j : Fin n` and
`(e_{0,j} - e_{0,j+1}, 0, 0) ∈ D` for all `j : Fin n` (with `0 < l` and `0 < n`). -/
private lemma zeroSum_first_mem_of_diffs {l m n : ℕ} (hl : 0 < l) (hn : 0 < n)
    (D : Submodule ℝ (PerturbationSpace l m n))
    (hrow : ∀ (i : ℕ) (hi : i + 1 < l) (j : Fin n),
      (matrixUnit ⟨i, Nat.lt_of_succ_lt hi⟩ j - matrixUnit ⟨i + 1, hi⟩ j,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D)
    (hcol : ∀ j : Fin n,
      (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D)
    (a : Fin l → Fin n → ℝ) (hsum : (∑ i : Fin l, ∑ j : Fin n, a i j) = 0) :
    (a, (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := by
  let i0 : Fin l := ⟨0, hl⟩
  let j0 : Fin n := ⟨0, hn⟩
  have h_to_i0 : ∀ (r : ℕ) (hr : r < l) (j : Fin n),
      (matrixUnit ⟨r, hr⟩ j - matrixUnit i0 j,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := by
    intro r; induction r with
    | zero =>
      intro hr j; change (matrixUnit i0 j - matrixUnit i0 j, 0, 0) ∈ D
      rw [sub_self]; exact D.zero_mem
    | succ r ihr =>
      intro hr_succ j
      have hr : r < l := Nat.lt_of_succ_lt hr_succ
      have hdiff :
          (matrixUnit ⟨r + 1, hr_succ⟩ j - matrixUnit i0 j,
            (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) =
          (matrixUnit ⟨r, hr⟩ j - matrixUnit i0 j, 0, 0) -
            (matrixUnit ⟨r, hr⟩ j - matrixUnit ⟨r + 1, hr_succ⟩ j, 0, 0) := by ext <;> simp
      rw [hdiff]; exact D.sub_mem (ihr hr j) (hrow r hr_succ j)
  have h_to_j0 : ∀ (c : ℕ) (hc : c < n),
      (matrixUnit i0 ⟨c, hc⟩ - matrixUnit i0 j0,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := by
    intro c; induction c with
    | zero =>
      intro hc; change (matrixUnit i0 j0 - matrixUnit i0 j0, 0, 0) ∈ D
      rw [sub_self]; exact D.zero_mem
    | succ c ihc =>
      intro hc_succ
      have hc : c < n := Nat.lt_of_succ_lt hc_succ
      have h2 := hcol ⟨c, hc⟩
      have hmod : (⟨(c + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨c + 1, hc_succ⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hc_succ)
      rw [hmod] at h2
      have hdiff :
          (matrixUnit i0 ⟨c + 1, hc_succ⟩ - matrixUnit i0 j0,
            (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) =
          (matrixUnit i0 ⟨c, hc⟩ - matrixUnit i0 j0, 0, 0) -
            (matrixUnit i0 ⟨c, hc⟩ - matrixUnit i0 ⟨c + 1, hc_succ⟩, 0, 0) := by ext <;> simp
      rw [hdiff]; exact D.sub_mem (ihc hc) h2
  have h_all : ∀ (i : Fin l) (j : Fin n),
      (matrixUnit i j - matrixUnit i0 j0,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := fun i j ↦ by
    have hadd :
        (matrixUnit i j - matrixUnit i0 j0,
          (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) =
        (matrixUnit i j - matrixUnit i0 j, 0, 0) +
          (matrixUnit i0 j - matrixUnit i0 j0, 0, 0) := by ext <;> simp
    rw [hadd]; exact D.add_mem (h_to_i0 i.1 i.2 j) (h_to_j0 j.1 j.2)
  have ha_eq :
      (a, (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) =
        ∑ i : Fin l, ∑ j : Fin n,
          a i j • (matrixUnit i j - matrixUnit i0 j0,
            (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) := by
    ext x y
    · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
        matrixUnit_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have hterm1 :
          (∑ i : Fin l, ∑ j : Fin n, a i j * (if x = i ∧ y = j then (1 : ℝ) else 0)) = a x y := by
        rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro j _ hj; simp [hj.symm]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      have hterm2 :
          (∑ i : Fin l, ∑ j : Fin n, a i j * (if x = i0 ∧ y = j0 then (1 : ℝ) else 0)) = 0 := by
        by_cases hxy : x = i0 ∧ y = j0 <;> simp [hxy, hsum]
      rw [hterm1, hterm2, sub_zero]
    · simp [Prod.snd_sum]
    · simp [Prod.snd_sum]
  rw [ha_eq]
  exact D.sum_mem fun i _ ↦ D.sum_mem fun j _ ↦ D.smul_mem (a i j) (h_all i j)

/-- Sharp repaired perturbation-set affine independence theorem: for positive integers `l` and `n`,
arbitrary `m : ℕ` and `u, v, u', v'`, linearly independent binary vectors `w : Fin n → Fin n → ℝ`,
nonzero `ε ≠ 0`, and `(fun _ ↦ 1) ∉ affineSpan ℝ (Set.range w)`, there exists an affinely
independent family `f : Fin ((l + m + 1) * n) → PerturbationSpace l m n` contained in
`perturbationSet u v u' v' w ε`. -/
theorem exists_affineIndependent_perturbationSet {l m n : ℕ}
    (hl : 0 < l) (hn : 0 < n)
    (u : Fin n → Fin l → Fin n → ℝ) (v : Fin n → Fin m → Fin n → ℝ)
    (u' : Fin l → Fin n → ℝ) (v' : Fin m → Fin n → ℝ)
    {w : Fin n → Fin n → ℝ} (hw_lin : LinearIndependent ℝ w)
    (hw_bin : ∀ i j, w i j = 0 ∨ w i j = 1)
    {ε : ℝ} (hε : ε ≠ 0)
    (hw_one : (fun _ : Fin n ↦ (1 : ℝ)) ∉ affineSpan ℝ (Set.range w)) :
    ∃ f : Fin ((l + m + 1) * n) → PerturbationSpace l m n,
      Set.range f ⊆ perturbationSet u v u' v' w ε ∧ AffineIndependent ℝ f := by
  classical
  let S : Set (PerturbationSpace l m n) := perturbationSet u v u' v' w ε
  let D : Submodule ℝ (PerturbationSpace l m n) := vectorSpan ℝ S
  have hD_fin : FiniteDimensional ℝ D := .of_injective D.subtype D.injective_subtype
  have hex_k : ∀ j : Fin n, ∃ k : Fin n, w k j = 1 := fun j ↦ by
    by_contra! hall0
    have hall_zero : ∀ k : Fin n, w k j = 0 := fun k ↦ (hw_bin k j).resolve_right (hall0 k)
    let eval_j : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj j
    have hspan_le : Submodule.span ℝ (Set.range w) ≤ LinearMap.ker eval_j := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hall_zero k
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = n := by
      rw [finrank_span_eq_card hw_lin, Fintype.card_fin]
    have heval_surj : Function.Surjective eval_j := fun r ↦ ⟨Pi.single j r, by simp [eval_j]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker eval_j
    rw [LinearMap.range_eq_top.mpr heval_surj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrn
    have hle := Submodule.finrank_mono hspan_le; rw [hspan_dim] at hle; omega
  have hV_mem_D : ∀ (i : Fin m) (j : Fin n),
      ((0 : Fin l → Fin n → ℝ), matrixUnit i j, (0 : Fin n → ℝ)) ∈ D := fun i j ↦ by
    obtain ⟨k, hwkj⟩ := hex_k j
    have hsub_mem : (u k, v k + ε • matrixUnit i j, w k) -ᵥ (u k, v k, w k) ∈ D :=
      vsub_mem_vectorSpan ℝ (mem_perturbationSet_second u v u' v' w ε i hwkj)
        (mem_perturbationSet_base u v u' v' w ε k)
    have heq : ε⁻¹ • ((u k, v k + ε • matrixUnit i j, w k) -ᵥ (u k, v k, w k)) =
        ((0 : Fin l → Fin n → ℝ), matrixUnit i j, (0 : Fin n → ℝ)) := by
      ext <;> simp [vsub_eq_sub, smul_smul, inv_mul_cancel₀ hε]
    rw [← heq]; exact D.smul_mem ε⁻¹ hsub_mem
  have hU_mem_D : ∀ (i : ℕ) (hi : i + 1 < l) (j : Fin n),
      (matrixUnit ⟨i, Nat.lt_of_succ_lt hi⟩ j - matrixUnit ⟨i + 1, hi⟩ j,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := fun i hi j ↦ by
    obtain ⟨k, hwkj⟩ := hex_k j
    let i₁ : Fin l := ⟨i, Nat.lt_of_succ_lt hi⟩; let i₂ : Fin l := ⟨i + 1, hi⟩
    have hii' : i₁ ≠ i₂ := fun h ↦ by have hv := congr_arg Fin.val h; dsimp [i₁, i₂] at hv; omega
    have hsub_mem :
        (u k + ε • (matrixUnit i₁ j - matrixUnit i₂ j), v k, w k) -ᵥ (u k, v k, w k) ∈ D :=
      vsub_mem_vectorSpan ℝ (mem_perturbationSet_first u v u' v' w ε hii' hwkj)
        (mem_perturbationSet_base u v u' v' w ε k)
    have heq :
        ε⁻¹ • ((u k + ε • (matrixUnit i₁ j - matrixUnit i₂ j), v k, w k) -ᵥ (u k, v k, w k)) =
          (matrixUnit i₁ j - matrixUnit i₂ j, (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) := by
      ext <;> simp [vsub_eq_sub, smul_smul, inv_mul_cancel₀ hε]
    rw [← heq]; exact D.smul_mem ε⁻¹ hsub_mem
  let yPt : Fin n → PerturbationSpace l m n := fun j ↦
    (u' + ε • (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩),
      v', fun _ ↦ 1)
  have hyPt_mem_S : ∀ j : Fin n, yPt j ∈ S := fun j ↦
    mem_perturbationSet_cyclic u v u' v' w ε hl hn j
  have h_centroid_mem : (u', v', fun _ : Fin n ↦ (1 : ℝ)) ∈ affineSpan ℝ S := by
    let wt : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hwt_sum : ∑ _j : Fin n, wt _j = 1 := by simp [wt, hn_ne]
    have hrange_sub : Set.range yPt ⊆ S := by rintro _ ⟨j, rfl⟩; exact hyPt_mem_S j
    have hcomb_in_S : Finset.univ.affineCombination ℝ yPt wt ∈ affineSpan ℝ S :=
      affineSpan_mono ℝ hrange_sub (affineCombination_mem_affineSpan hwt_sum yPt)
    have hcomb_eq : Finset.univ.affineCombination ℝ yPt wt = (u', v', fun _ : Fin n ↦ (1 : ℝ)) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hwt_sum]
      have htele : ∀ (x : Fin l) (y : Fin n),
          (∑ j : Fin n, (matrixUnit ⟨0, hl⟩ j x y -
            matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩ x y)) = 0 := fun x y ↦ by
        rw [Finset.sum_sub_distrib, sub_eq_zero]
        let rot : Fin n ≃ Fin n :=
          { toFun := fun j ↦ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩
            invFun := fun j ↦ ⟨(j.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
            left_inv := fun ⟨j, hj⟩ ↦ Fin.ext <| by
              dsimp; by_cases hlast : j + 1 = n
              · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos)]
                omega
              · have hlt : j + 1 < n := by omega
                have heq : j + 1 + (n - 1) = j + n := by omega
                rw [Nat.mod_eq_of_lt hlt, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
            right_inv := fun ⟨j, hj⟩ ↦ Fin.ext <| by
              dsimp; by_cases h0 : j = 0
              · subst h0; have heq : n - 1 + 1 = n := by omega
                rw [zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hn Nat.one_pos), heq, Nat.mod_self]
              · have hj1 : j - 1 < n := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos |>.trans hj
                have heq1 : j + (n - 1) = (j - 1) + n := by omega
                have heq2 : j - 1 + 1 = j := by omega
                rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hj1, heq2, Nat.mod_eq_of_lt hj] }
        exact (Equiv.sum_comp rot (fun j ↦ matrixUnit ⟨0, hl⟩ j x y)).symm
      ext x y
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, Pi.add_apply,
          Pi.sub_apply, yPt, wt, smul_eq_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [htele x y, mul_zero, mul_zero, add_zero]
        have hsum_u' : ∑ _j : Fin n, u' x y = (n : ℝ) * u' x y := by simp
        rw [hsum_u', inv_mul_cancel_left₀ hn_ne]
      · simp [Prod.snd_sum, yPt, wt, hn_ne]
      · simp [Prod.snd_sum, yPt, wt, hn_ne]
    rwa [← hcomb_eq]
  have hY_mem_D : ∀ j : Fin n,
      (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩,
        (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) ∈ D := fun j ↦ by
    have hsub_dir : yPt j -ᵥ (u', v', fun _ : Fin n ↦ (1 : ℝ)) ∈ D := by
      have hdir :=
        AffineSubspace.vsub_mem_direction (mem_affineSpan ℝ (hyPt_mem_S j)) h_centroid_mem
      rwa [direction_affineSpan] at hdir
    have heq : ε⁻¹ • (yPt j -ᵥ (u', v', fun _ : Fin n ↦ (1 : ℝ))) =
        (matrixUnit ⟨0, hl⟩ j - matrixUnit ⟨0, hl⟩ ⟨(j.1 + 1) % n, Nat.mod_lt _ hn⟩,
          (0 : Fin m → Fin n → ℝ), (0 : Fin n → ℝ)) := by
      ext <;> simp [yPt, vsub_eq_sub, smul_smul, inv_mul_cancel₀ hε]
    rw [← heq]; exact D.smul_mem ε⁻¹ hsub_dir
  let φ : PerturbationSpace l m n →ₗ[ℝ] (ℝ × (Fin n → ℝ)) :=
    { toFun := fun p ↦ (∑ i : Fin l, ∑ j : Fin n, p.1 i j, p.2.2)
      map_add' := fun p q ↦ Prod.ext (by simp [Finset.sum_add_distrib]) rfl
      map_smul' := fun c p ↦ Prod.ext (by simp [Finset.mul_sum]) rfl }
  have hker_φ_le_D : LinearMap.ker φ ≤ D := by
    rintro ⟨a, b, c⟩ hp; rw [LinearMap.mem_ker] at hp
    have ha_sum : (∑ i : Fin l, ∑ j : Fin n, a i j) = 0 := congr_arg Prod.fst hp
    have hc_zero : c = 0 := congr_arg Prod.snd hp; subst hc_zero
    have ha_mem := zeroSum_first_mem_of_diffs hl hn D hU_mem_D hY_mem_D a ha_sum
    have hb_eq :
        ((0 : Fin l → Fin n → ℝ), b, (0 : Fin n → ℝ)) =
          ∑ i : Fin m, ∑ j : Fin n,
            b i j • ((0 : Fin l → Fin n → ℝ), matrixUnit i j, (0 : Fin n → ℝ)) := by
      refine Prod.ext (by ext; simp [Prod.fst_sum]) (Prod.ext ?_ (by ext; simp [Prod.snd_sum]))
      ext x y
      simp only [Prod.snd_sum, Prod.fst_sum, Prod.smul_snd, Prod.smul_fst, Finset.sum_apply,
        Pi.smul_apply, matrixUnit_apply, smul_eq_mul]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    have hb_mem : ((0 : Fin l → Fin n → ℝ), b, (0 : Fin n → ℝ)) ∈ D := by
      rw [hb_eq]; exact D.sum_mem fun i _ ↦ D.sum_mem fun j _ ↦ D.smul_mem (b i j) (hV_mem_D i j)
    have hp_split : (a, b, (0 : Fin n → ℝ)) = (a, 0, 0) + (0, b, 0) := by ext <;> simp
    rw [hp_split]; exact D.add_mem ha_mem hb_mem
  have hφ_surj : Function.Surjective φ := fun ⟨s, c⟩ ↦
    ⟨(s • matrixUnit ⟨0, hl⟩ ⟨0, hn⟩, 0, c),
      Prod.ext (sum_smul_matrixUnit s ⟨0, hl⟩ ⟨0, hn⟩) rfl⟩
  have hdim_ker_φ : Module.finrank ℝ (LinearMap.ker φ) = (l + m) * n - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_prod,
      Module.finrank_self, Module.finrank_pi, Fintype.card_fin, finrank_perturbationSpace] at hrn
    have hsplit : (l + m + 1) * n = (l + m) * n + n := by ring
    have hpos : 1 ≤ (l + m) * n := Nat.mul_pos (by omega) hn
    omega
  let π₃ : PerturbationSpace l m n →ₗ[ℝ] (Fin n → ℝ) := LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _
  have hπ₃_surj_on_D : Function.Surjective (π₃.domRestrict D) := by
    let wExt : Fin (n + 1) → Fin n → ℝ := Fin.cons (fun _ ↦ 1) w
    have hwExt_aff : AffineIndependent ℝ wExt := by
      rw [affineIndependent_iff_of_fintype]; intro g hg0 hgsum
      rw [Finset.weightedVSub_eq_linear_combination _ hg0, Fin.sum_univ_succ] at hgsum
      rw [Fin.sum_univ_succ] at hg0
      by_cases hg_zero : g 0 = 0
      · have hgw : ∑ k : Fin n, g k.succ • w k = 0 := by simpa [wExt, hg_zero] using hgsum
        exact Fin.cases hg_zero (Fintype.linearIndependent_iff.mp hw_lin _ hgw)
      · exfalso
        let α : Fin n → ℝ := fun k ↦ -(g 0)⁻¹ * g k.succ
        have hα1 : ∑ k : Fin n, α k = 1 := by
          simp only [α, ← Finset.mul_sum]
          rw [eq_neg_of_add_eq_zero_right hg0, neg_mul_neg, inv_mul_cancel₀ hg_zero]
        have hcomb_eq : (fun _ : Fin n ↦ (1 : ℝ)) = Finset.univ.affineCombination ℝ w α := by
          rw [Finset.affineCombination_eq_linear_combination _ _ _ hα1]
          have h1 : g 0 • (fun _ : Fin n ↦ (1 : ℝ)) = -∑ k : Fin n, g k.succ • w k :=
            eq_neg_of_add_eq_zero_left hgsum
          have h2 := congr_arg ((g 0)⁻¹ • ·) h1
          simp only [inv_smul_smul₀ hg_zero, smul_neg, Finset.smul_sum,
            ← Finset.sum_neg_distrib] at h2
          rw [h2]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ext j; simp [α]; ring
        exact hw_one (hcomb_eq ▸ affineCombination_mem_affineSpan hα1 w)
    have hwExt_span_top : affineSpan ℝ (Set.range wExt) = ⊤ := by
      rw [hwExt_aff.affineSpan_eq_top_iff_card_eq_finrank_add_one, Fintype.card_fin,
        Module.finrank_pi, Fintype.card_fin]
    have hwExt_vec_top : vectorSpan ℝ (Set.range wExt) = ⊤ :=
      AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (Fin n → ℝ) (Fin n → ℝ)
        hwExt_span_top
    let pExt : Fin (n + 1) → PerturbationSpace l m n :=
      Fin.cons (u', v', fun _ ↦ 1) (fun k ↦ (u k, v k, w k))
    have hpExt_in_aff : ∀ idx : Fin (n + 1), pExt idx ∈ affineSpan ℝ S :=
      Fin.cases h_centroid_mem (fun k ↦ mem_affineSpan ℝ (mem_perturbationSet_base u v u' v' w ε k))
    have hπ₃_pExt : ∀ idx : Fin (n + 1), π₃ (pExt idx) = wExt idx := Fin.cases rfl (fun _ ↦ rfl)
    intro y
    have hy_mem : y ∈ vectorSpan ℝ (Set.range wExt) := by rw [hwExt_vec_top]; trivial
    rw [vectorSpan_def] at hy_mem
    induction hy_mem using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨idx₁, rfl⟩, _, ⟨idx₂, rfl⟩, rfl⟩ := hz
      have hdiff_in_D : pExt idx₁ -ᵥ pExt idx₂ ∈ D := by
        have hdir := AffineSubspace.vsub_mem_direction (hpExt_in_aff idx₁) (hpExt_in_aff idx₂)
        rwa [direction_affineSpan] at hdir
      refine ⟨⟨pExt idx₁ -ᵥ pExt idx₂, hdiff_in_D⟩, ?_⟩
      simp [LinearMap.domRestrict_apply, vsub_eq_sub, map_sub, hπ₃_pExt]
    | zero => exact ⟨0, map_zero _⟩
    | add _ _ _ _ hz₁ hz₂ =>
      obtain ⟨x₁, hx₁⟩ := hz₁; obtain ⟨x₂, hx₂⟩ := hz₂
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | smul c _ _ hz =>
      obtain ⟨x, hx⟩ := hz; exact ⟨c • x, by rw [map_smul, hx]⟩
  have hker_le_dom :
      LinearMap.ker φ ≤ Submodule.map D.subtype (LinearMap.ker (π₃.domRestrict D)) := by
    intro p hp; refine ⟨⟨p, hker_φ_le_D hp⟩, ?_, rfl⟩
    change (π₃.domRestrict D) ⟨p, hker_φ_le_D hp⟩ = 0
    rw [LinearMap.mem_ker] at hp; exact congr_arg Prod.snd hp
  have hdim_ker_dom_ge :
      (l + m) * n - 1 ≤ Module.finrank ℝ (LinearMap.ker (π₃.domRestrict D)) := by
    rw [← Submodule.finrank_map_subtype_eq D, ← hdim_ker_φ]
    exact Submodule.finrank_mono hker_le_dom
  have hrn_D := LinearMap.finrank_range_add_finrank_ker (π₃.domRestrict D)
  rw [LinearMap.range_eq_top.mpr hπ₃_surj_on_D, finrank_top, Module.finrank_pi,
    Fintype.card_fin] at hrn_D
  have hpos_lm : 1 ≤ (l + m) * n := Nat.mul_pos (by omega) hn
  have hdim_D_ge : (l + m + 1) * n - 1 ≤ Module.finrank ℝ D := by
    have hcalc : (l + m + 1) * n = n + (l + m) * n := by ring
    omega
  have hS_finDim : FiniteDimensional ℝ (vectorSpan ℝ S) := hD_fin
  obtain ⟨t, ht_sub, _, ht_aff, ht_ncard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (PerturbationSpace l m n) S
  have hS_nonempty : S.Nonempty :=
    ⟨(u ⟨0, hn⟩, v ⟨0, hn⟩, w ⟨0, hn⟩), mem_perturbationSet_base u v u' v' w ε ⟨0, hn⟩⟩
  have haffS_ne_bot : affineSpan ℝ S ≠ ⊥ :=
    (affineSpan_eq_bot ℝ).not.mpr hS_nonempty.ne_empty
  have ht_ncard_ge : (l + m + 1) * n ≤ t.ncard := by
    have hfd : (affineSpan ℝ S).finDim = Module.finrank ℝ (affineSpan ℝ S).direction :=
      AffineSubspace.finDim_eq_finrank haffS_ne_bot
    rw [direction_affineSpan] at hfd
    rw [hfd, WithBot.succ_natCast] at ht_ncard
    have hnc_nat : t.ncard = Module.finrank ℝ D + 1 := Nat.cast_injective ht_ncard
    omega
  have ht_finite : t.Finite := by
    let VSub := vectorSpan ℝ (Set.range ((↑) : t → PerturbationSpace l m n))
    have hvec_t_fin : FiniteDimensional ℝ VSub :=
      FiniteDimensional.of_injective VSub.subtype VSub.injective_subtype
    exact (finiteDimensional_iff_finite ℝ ht_aff).mp hvec_t_fin
  let tFinset : Finset (PerturbationSpace l m n) := ht_finite.toFinset
  have htFinset_card : (l + m + 1) * n ≤ tFinset.card := by
    rwa [Set.ncard_eq_toFinset_card t ht_finite] at ht_ncard_ge
  obtain ⟨sFin, hsFin_sub, hsFin_card⟩ := Finset.exists_subset_card_eq htFinset_card
  let eFin : Fin ((l + m + 1) * n) ≃ sFin := (Fintype.equivFinOfCardEq (by simp [hsFin_card])).symm
  let inc : sFin ↪ t := ⟨fun x ↦ ⟨x.1, ht_finite.mem_toFinset.mp (hsFin_sub x.2)⟩,
    fun _ _ hxy ↦ Subtype.ext (Subtype.mk_eq_mk.mp hxy)⟩
  refine ⟨fun idx ↦ (inc (eFin idx)).1, ?_, ht_aff.comp_embedding (eFin.toEmbedding.trans inc)⟩
  rintro _ ⟨idx, rfl⟩; exact ht_sub (inc (eFin idx)).2

end Papers.arxiv_2112_05252
