module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis, Fulvio Forni,
   "Polyhedral Lyapunov Functions with Fixed Complexity", arXiv:2103.03613 (v1),
   https://arxiv.org/abs/2103.03613. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2103_03613.Prelims

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Section 4 (Initialization): Unit Normalization, Irreducibility, and Counterexamples

Formalizes the vertex-initialization construction from Remark `` of Section 4 of
Kousoulidis and Forni, *Polyhedral Lyapunov Functions with Fixed Complexity* (`arXiv:2103.03613v1`),
under standard Lean axioms:

1. **Unit normalization and initialization matrix**: `unitNormalize` (`‖x‖⁻¹ • x`),
   `initPolyhedronMatrix` (columns `unitNormalize (u j)` followed by
   `unitNormalize (-∑ j, unitNormalize (u j))`).
2. **Repaired sufficient conditions for `(A2)` and irreducibility**:
   - `hasZeroMemInterior_initPolyhedronMatrix`: full span of `{unitNormalize (u j)}` together with
     nonzero sum `∑ j, unitNormalize (u j) ≠ 0` ensures `HasZeroMemInterior`.
   - `hasZeroMemInterior_initPolyhedronMatrix_succ`: simplex case `m = n + 1` under linear
     independence of `{unitNormalize (u j)}`.
   - `colVec_mem_extremePoints_vPolyhedron`, `colVec_notMem_convexHull_ne`,
     `forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix`, and
     `hasZeroMemInterior_and_irreducible_initPolyhedronMatrix_of_linearIndependent`: repaired
     extreme-point and vertex-irreducibility theorems.
3. **Counterexamples to the unconditioned claim in ``**:
   - `exists_colVec_mem_convexHull_ne_initPolyhedronMatrix_fin_one_two`: in dimension `n = 1` with
     `m = 3 ≥ n + 1`, *every* `u : Fin 2 → ℝ¹` yields at least one redundant vertex.
   - `exists_fin_two_three_initPolyhedron_not_hasZeroMemInterior_distinct`,
     `exists_fin_two_three_initPolyhedron_sum_ne_zero_not_hasZeroMemInterior`,
     `exists_fin_two_five_initPolyhedron_span_top_sum_zero`, and
     `exists_fin_two_five_initPolyhedron_hasZeroMemInterior_not_irreducible`: explicit `ℝ²`
     witnesses isolating distinctness, full span, nonzero sum, and non-duplication of the appended
     vertex.

## Main declarations

- `unitNormalize`, `initPolyhedronMatrix`, `hasZeroMemInterior_initPolyhedronMatrix`,
  `hasZeroMemInterior_initPolyhedronMatrix_succ`, `colVec_mem_extremePoints_vPolyhedron`,
  `colVec_notMem_convexHull_ne`, `forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix`,
  `hasZeroMemInterior_and_irreducible_initPolyhedronMatrix_of_linearIndependent`.
- `exists_eq_colVec_of_norm_eq_one_fin_one_three`,
  `exists_colVec_mem_convexHull_ne_of_norm_eq_one_fin_one_three`,
  `exists_colVec_mem_convexHull_ne_initPolyhedronMatrix_fin_one_two`,
  `exists_fin_two_three_initPolyhedron_not_hasZeroMemInterior_distinct`,
  `exists_fin_two_three_initPolyhedron_sum_ne_zero_not_hasZeroMemInterior`,
  `exists_fin_two_five_initPolyhedron_span_top_sum_zero`,
  `exists_fin_two_five_initPolyhedron_hasZeroMemInterior_not_irreducible`.

## Source correspondence

- `paper.tex` (`arXiv:2103.03613v1`),
  Section ``:
  - ``: `unitNormalize`, `initPolyhedronMatrix`,
    `hasZeroMemInterior_initPolyhedronMatrix`, `hasZeroMemInterior_initPolyhedronMatrix_succ`,
    `forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix`,
    `hasZeroMemInterior_and_irreducible_initPolyhedronMatrix_of_linearIndependent`, and the
    counterexamples above.

## Formalization Notes

- `` (`paper.tex`, lines 551–565) asserts that
  sampling `m - 1` vectors in `ℝ^n`, normalizing to unit length, and appending `-∑ u_j` normalized
  to unit length yields `m` irreducible vertices satisfying `(A2)` whenever `m ≥ n + 1`. Counter-
  examples `exists_fin_two_three_initPolyhedron_not_hasZeroMemInterior_distinct`,
  `exists_fin_two_five_initPolyhedron_hasZeroMemInterior_not_irreducible`, and
  `exists_colVec_mem_convexHull_ne_initPolyhedronMatrix_fin_one_two` show this requires explicit
  full-span / nonzero-sum / distinctness (or linear independence for `m = n + 1`) hypotheses and
  fails unconditionally for `n = 1, m = 3`; see `README.md#formalization-notes`.
-/

@[expose] public section

open Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2103_03613

/-! ### 1. Unit Normalization and Candidate Initialization Matrix -/

section PolyhedronInit

/-- Unit normalization `‖x‖⁻¹ • x` in `EuclideanSpace ℝ (Fin n)` (mapping `0` to `0`). -/
noncomputable def unitNormalize {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `unitNormalize`. -/
theorem unitNormalize_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    unitNormalize x = ‖x‖⁻¹ • x :=
  rfl

/-- Normalization at `0` vanishes. -/
@[simp]
theorem unitNormalize_zero {n : ℕ} : unitNormalize (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [unitNormalize_def]

/-- `unitNormalize x = 0` if and only if `x = 0`. -/
@[simp]
theorem unitNormalize_eq_zero_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    unitNormalize x = 0 ↔ x = 0 := by
  rw [unitNormalize_def, smul_eq_zero, inv_eq_zero, norm_eq_zero, or_self]

/-- Every nonzero vector `x` has unit-norm `unitNormalize x`. -/
@[simp]
theorem norm_unitNormalize {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ‖unitNormalize x‖ = 1 := by
  rw [unitNormalize_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

/-- Candidate initialization matrix formed by unit-normalizing `u : Fin m' → ℝ^n` and appending
the unit-normalized opposite sum `unitNormalize (- ∑ j', unitNormalize (u j'))` as column
`Fin.last m'`. -/
noncomputable def initPolyhedronMatrix {n m' : ℕ} (u : Fin m' → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin (m' + 1)) ℝ :=
  Matrix.of fun i j ↦ Fin.snoc (α := fun _ ↦ (Fin n → ℝ))
    (fun j' ↦ (unitNormalize (u j')).ofLp)
    (unitNormalize (- ∑ j' : Fin m', unitNormalize (u j'))).ofLp j i

/-- Column `j.castSucc` of `initPolyhedronMatrix u` equals `unitNormalize (u j)`. -/
@[simp, grind =]
theorem colVec_initPolyhedronMatrix_castSucc {n m' : ℕ}
    (u : Fin m' → EuclideanSpace ℝ (Fin n)) (j : Fin m') :
    colVec (initPolyhedronMatrix u) j.castSucc = unitNormalize (u j) := by
  ext i; simp [initPolyhedronMatrix]

/-- The appended last column of `initPolyhedronMatrix u` equals
`unitNormalize (- ∑ j, unitNormalize (u j))`. -/
@[simp, grind =]
theorem colVec_initPolyhedronMatrix_last {n m' : ℕ}
    (u : Fin m' → EuclideanSpace ℝ (Fin n)) :
    colVec (initPolyhedronMatrix u) (Fin.last m') =
      unitNormalize (- ∑ j : Fin m', unitNormalize (u j)) := by
  ext i; simp [initPolyhedronMatrix]

/-! ### 2. Repaired Sufficient Conditions for `(A2)` and Irreducibility -/

/-- Deterministic initialization theorem: if the unit-normalized sample vectors span `ℝ^n` and
have nonzero sum, then `initPolyhedronMatrix u` satisfies `HasZeroMemInterior`. -/
theorem hasZeroMemInterior_initPolyhedronMatrix {n m' : ℕ}
    {u : Fin m' → EuclideanSpace ℝ (Fin n)}
    (hspan : Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤)
    (hsum : ∑ j : Fin m', unitNormalize (u j) ≠ 0) :
    HasZeroMemInterior (initPolyhedronMatrix u) := by
  rw [hasZeroMemInterior_iff_surjective_and_exists_pos]
  let uNorm : Fin m' → EuclideanSpace ℝ (Fin n) := fun j ↦ unitNormalize (u j)
  let s : EuclideanSpace ℝ (Fin n) := ∑ j : Fin m', uNorm j
  refine ⟨fun y ↦ ?_, ⟨Fin.snoc (fun _ ↦ (1 : ℝ)) ‖s‖, fun j ↦ ?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (show WithLp.toLp 2 y ∈ Submodule.span ℝ (Set.range uNorm) from hspan ▸ trivial)
    have hmul : WithLp.toLp 2 (initPolyhedronMatrix u *ᵥ Fin.snoc c 0) = WithLp.toLp 2 y := by
      rw [toLp_mulVec_eq_sum_smul_colVec, Fin.sum_univ_castSucc]; simpa using hc
    exact ⟨Fin.snoc c 0, congrArg WithLp.ofLp hmul⟩
  · refine Fin.lastCases (by simpa [s, uNorm] using norm_pos_iff.mpr hsum) (fun _ ↦ by simp) j
  · have hmul0 : WithLp.toLp 2 (initPolyhedronMatrix u *ᵥ Fin.snoc (fun _ ↦ (1 : ℝ)) ‖s‖) =
        (0 : EuclideanSpace ℝ (Fin n)) := by
      rw [toLp_mulVec_eq_sum_smul_colVec, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, colVec_initPolyhedronMatrix_castSucc, one_smul, Fin.snoc_last,
        colVec_initPolyhedronMatrix_last]
      change s + ‖s‖ • unitNormalize (-s) = 0
      rw [unitNormalize_def, norm_neg, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hsum),
        one_smul, add_neg_cancel]
    exact congrArg WithLp.ofLp hmul0

/-- Simplex initialization (`m = n + 1`): if `u : Fin n → ℝ^n` has linearly independent unit
normalizations, then `initPolyhedronMatrix u` satisfies `HasZeroMemInterior`. -/
theorem hasZeroMemInterior_initPolyhedronMatrix_succ {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ (fun j ↦ unitNormalize (u j))) :
    HasZeroMemInterior (initPolyhedronMatrix u) := by
  cases n with
  | zero =>
    rw [hasZeroMemInterior_iff_surjective_and_exists_pos]
    exact ⟨fun _ ↦ ⟨0, by ext i; exact i.elim0⟩,
      ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, by ext i; exact i.elim0⟩⟩
  | succ k =>
    have hsum : ∑ j : Fin (k + 1), unitNormalize (u j) ≠ 0 := fun hs ↦ by
      have h1 := (linearIndependent_iff'.mp hli) Finset.univ (fun _ ↦ (1 : ℝ))
        (by simpa using hs) 0 (Finset.mem_univ 0); norm_num at h1
    exact hasZeroMemInterior_initPolyhedronMatrix
      (hli.span_eq_top_of_card_eq_finrank (by simp)) hsum

private lemma norm_le_one_of_mem_vPolyhedron {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    (hbdd : ∀ k, ‖colVec V k‖ ≤ 1) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ vPolyhedron V) :
    ‖x‖ ≤ 1 := by
  obtain ⟨p, hp0, hp1, hxp⟩ := hx
  have hxs : x = ∑ k : Fin m, p k • colVec V k := by rw [← toLp_mulVec_eq_sum_smul_colVec, ← hxp]
  calc ‖x‖ ≤ ∑ k : Fin m, ‖p k • colVec V k‖ := hxs ▸ norm_sum_le _ _
    _ = ∑ k : Fin m, p k * ‖colVec V k‖ :=
        Finset.sum_congr rfl fun k _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hp0 k)]
    _ ≤ ∑ k : Fin m, p k * 1 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbdd k) (hp0 k)
    _ = 1 := by simp [hp1]

private lemma eq_of_norm_eq_one_of_norm_le_one_of_inner_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ ≤ 1) (huv : ⟪u, v⟫_ℝ = 1) :
    u = v := by
  have hsq : ‖u - v‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, hu, huv]; nlinarith [sq_nonneg ‖v‖, norm_nonneg v]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u - v‖, norm_nonneg (u - v)]))

/-- Any unit-norm column of a matrix whose columns all lie in the closed unit ball is an extreme
point of `vPolyhedron V`. -/
theorem colVec_mem_extremePoints_vPolyhedron {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ}
    {j : Fin m} (hbdd : ∀ k, ‖colVec V k‖ ≤ 1) (hnorm : ‖colVec V j‖ = 1) :
    colVec V j ∈ (vPolyhedron V).extremePoints ℝ := by
  refine ⟨colVec_mem_vPolyhedron V j, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
  have hix_le : ⟪colVec V j, x⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
    (by rw [hnorm, one_mul]; exact norm_le_one_of_mem_vPolyhedron hbdd hx)
  have hiy_le : ⟪colVec V j, y⟫_ℝ ≤ 1 := (real_inner_le_norm _ _).trans
    (by rw [hnorm, one_mul]; exact norm_le_one_of_mem_vPolyhedron hbdd hy)
  have hsum_inner : a * ⟪colVec V j, x⟫_ℝ + b * ⟪colVec V j, y⟫_ℝ = 1 := by
    calc a * ⟪colVec V j, x⟫_ℝ + b * ⟪colVec V j, y⟫_ℝ = ⟪colVec V j, a • x + b • y⟫_ℝ := by
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      _ = 1 := by rw [hxy, real_inner_self_eq_norm_sq, hnorm, one_pow]
  exact (eq_of_norm_eq_one_of_norm_le_one_of_inner_eq_one hnorm
    (norm_le_one_of_mem_vPolyhedron hbdd hx) (by nlinarith)).symm ▸ Set.mem_singleton _

/-- A unit-norm column `colVec V j` distinct from every other column of a unit-ball-column matrix
is irreducible (`∉ convexHull ℝ (colVec V '' {k | k ≠ j})`). -/
theorem colVec_notMem_convexHull_ne {n m : ℕ} {V : Matrix (Fin n) (Fin m) ℝ} {j : Fin m}
    (hbdd : ∀ k, ‖colVec V k‖ ≤ 1) (hnorm : ‖colVec V j‖ = 1)
    (hinj : ∀ k, k ≠ j → colVec V k ≠ colVec V j) :
    colVec V j ∉ convexHull ℝ (colVec V '' {k | k ≠ j}) := by
  let t : Set (EuclideanSpace ℝ (Fin n)) := {y | ‖y‖ ≤ 1 ∧ ⟪colVec V j, y⟫_ℝ < 1}
  have ht_conv : Convex ℝ t := fun x hx y hy a b ha hb hab ↦ ⟨by
    calc ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ ≤ a * 1 + b * 1 := by
          gcongr
          · exact hx.1
          · exact hy.1
      _ = 1 := by linarith, by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hx2 : ⟪colVec V j, x⟫_ℝ < 1 := hx.2; have hy2 : ⟪colVec V j, y⟫_ℝ < 1 := hy.2
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy2
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0); nlinarith⟩
  have hsub : colVec V '' {k | k ≠ j} ⊆ t := by
    rintro _ ⟨k, hkne, rfl⟩
    refine ⟨hbdd k, lt_of_le_of_ne ((real_inner_le_norm _ _).trans
      (by rw [hnorm, one_mul]; exact hbdd k)) fun heq ↦ hinj k hkne ?_⟩
    exact (eq_of_norm_eq_one_of_norm_le_one_of_inner_eq_one hnorm (hbdd k) heq).symm
  intro hmem; have hlt : ⟪colVec V j, colVec V j⟫_ℝ < 1 := (convexHull_min hsub ht_conv hmem).2
  rw [real_inner_self_eq_norm_sq, hnorm, one_pow] at hlt; exact lt_irrefl 1 hlt

/-- **Repaired vertex irreducibility for `initPolyhedronMatrix`**: if all input vectors are nonzero,
their unit-normalized sum is nonzero, and all `m' + 1` columns are pairwise distinct, then every
column is both an extreme point and irreducible. -/
theorem forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix {n m' : ℕ}
    {u : Fin m' → EuclideanSpace ℝ (Fin n)} (hnonzero : ∀ j : Fin m', u j ≠ 0)
    (hsum : ∑ j : Fin m', unitNormalize (u j) ≠ 0)
    (hinj : Function.Injective (colVec (initPolyhedronMatrix u))) (j : Fin (m' + 1)) :
    colVec (initPolyhedronMatrix u) j ∈ (vPolyhedron (initPolyhedronMatrix u)).extremePoints ℝ ∧
      colVec (initPolyhedronMatrix u) j ∉
        convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ j}) := by
  have hnorm : ∀ k : Fin (m' + 1), ‖colVec (initPolyhedronMatrix u) k‖ = 1 :=
    Fin.lastCases
      (by simpa [colVec_initPolyhedronMatrix_last] using norm_unitNormalize (neg_ne_zero.mpr hsum))
      fun k ↦ by simpa [colVec_initPolyhedronMatrix_castSucc] using norm_unitNormalize (hnonzero k)
  exact ⟨colVec_mem_extremePoints_vPolyhedron (fun k ↦ (hnorm k).le) (hnorm j),
    colVec_notMem_convexHull_ne (fun k ↦ (hnorm k).le) (hnorm j) fun k hne heq ↦ hne (hinj heq)⟩

/-- **Repaired simplex initialization (`m = n + 1`)**: when `u : Fin n → ℝ^n` has linearly
independent unit normalizations, `initPolyhedronMatrix u` satisfies `HasZeroMemInterior` and every
one of its `n + 1` vertices is an extreme point and irreducible. -/
theorem hasZeroMemInterior_and_irreducible_initPolyhedronMatrix_of_linearIndependent {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hli : LinearIndependent ℝ (fun j ↦ unitNormalize (u j))) :
    HasZeroMemInterior (initPolyhedronMatrix u) ∧
      ∀ j : Fin (n + 1),
        colVec (initPolyhedronMatrix u) j ∈
            (vPolyhedron (initPolyhedronMatrix u)).extremePoints ℝ ∧
          colVec (initPolyhedronMatrix u) j ∉
            convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ j}) := by
  refine ⟨hasZeroMemInterior_initPolyhedronMatrix_succ hli, fun j ↦ ?_⟩
  cases n with
  | zero =>
    have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
    subst hj
    have hemp : colVec (initPolyhedronMatrix u) '' {k : Fin (0 + 1) | k ≠ 0} = ∅ := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro k hk
      exact absurd (Fin.ext (Nat.lt_one_iff.mp k.isLt)) hk
    refine ⟨⟨colVec_mem_vPolyhedron _ _, fun _ _ _ _ _ ↦ Set.mem_singleton_iff.mpr
      (by ext i; exact i.elim0)⟩, ?_⟩
    rw [hemp, convexHull_empty]; exact Set.notMem_empty _
  | succ k =>
    have hnz_norm : ∀ i : Fin (k + 1), unitNormalize (u i) ≠ 0 := hli.ne_zero
    have hnz : ∀ i : Fin (k + 1), u i ≠ 0 := fun i hi ↦ hnz_norm i (by simp [hi])
    let s : EuclideanSpace ℝ (Fin (k + 1)) := ∑ i : Fin (k + 1), unitNormalize (u i)
    have hs : s ≠ 0 := fun h0 ↦ by
      have h1 := (linearIndependent_iff'.mp hli) Finset.univ (fun _ ↦ (1 : ℝ))
        (by simpa [s] using h0) 0 (Finset.mem_univ 0); norm_num at h1
    have hlast_ne : ∀ i : Fin (k + 1),
        colVec (initPolyhedronMatrix u) (Fin.last (k + 1)) ≠
          colVec (initPolyhedronMatrix u) i.castSucc := fun i heq ↦ by
      rw [colVec_initPolyhedronMatrix_last, colVec_initPolyhedronMatrix_castSucc] at heq
      have h0 : ∑ j : Fin (k + 1), (1 + if j = i then ‖s‖ else 0) • unitNormalize (u j) = 0 := by
        simp only [add_smul, one_smul, ite_smul, zero_smul, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        change s + ‖s‖ • unitNormalize (u i) = 0
        rw [← heq, unitNormalize_def, norm_neg, smul_smul,
          mul_inv_cancel₀ (norm_ne_zero_iff.mpr hs), one_smul, add_neg_cancel]
      have hcoeff := (linearIndependent_iff'.mp hli) Finset.univ
        (fun j ↦ 1 + if j = i then ‖s‖ else 0) h0 i (Finset.mem_univ i)
      simp only [↓reduceIte] at hcoeff
      linarith [norm_nonneg s]
    have hinj : Function.Injective (colVec (initPolyhedronMatrix u)) := by
      intro a b
      revert b
      refine Fin.lastCases ?_ (fun i ↦ ?_) a
      · intro b
        refine Fin.lastCases ?_ (fun j' hab ↦ absurd hab (hlast_ne j')) b
        exact fun _ ↦ rfl
      · intro b
        refine Fin.lastCases ?_ (fun j' hab ↦ ?_) b
        · exact fun hab ↦ absurd hab.symm (hlast_ne i)
        · rw [colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc] at hab
          exact congrArg Fin.castSucc (hli.injective hab)
    exact forall_colVec_notMem_convexHull_ne_initPolyhedronMatrix hnz hs hinj j

/-! ### 3. Counterexamples to Unconditioned Vertex Initialization (`rem:init`) -/

/-- In `ℝ¹`, any `1 × 3` unit-column matrix has two equal columns. -/
theorem exists_eq_colVec_of_norm_eq_one_fin_one_three (V : Matrix (Fin 1) (Fin 3) ℝ)
    (hnorm : ∀ j : Fin 3, ‖colVec V j‖ = 1) :
    ∃ i j : Fin 3, i ≠ j ∧ colVec V i = colVec V j := by
  have hcoord : ∀ j : Fin 3, V 0 j = 1 ∨ V 0 j = -1 := fun j ↦ by
    have hsq : ‖colVec V j‖ ^ 2 = 1 := by rw [hnorm j, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, colVec_apply] at hsq
    exact sq_eq_one_iff.mp hsq
  have hext : ∀ i j : Fin 3, V 0 i = V 0 j → colVec V i = colVec V j := fun i j hij ↦ by
    ext k; fin_cases k; exact hij
  have hpair : V 0 0 = V 0 1 ∨ V 0 0 = V 0 2 ∨ V 0 1 = V 0 2 := by
    rcases hcoord 0 with h0 | h0 <;> rcases hcoord 1 with h1 | h1 <;>
      rcases hcoord 2 with h2 | h2 <;> simp [h0, h1, h2]
  rcases hpair with h | h | h
  · exact ⟨0, 1, by decide, hext 0 1 h⟩
  · exact ⟨0, 2, by decide, hext 0 2 h⟩
  · exact ⟨1, 2, by decide, hext 1 2 h⟩

/-- In `ℝ¹`, every `1 × 3` unit-column matrix fails `3`-vertex irreducibility: at least one
column lies in the convex hull of the other two. -/
theorem exists_colVec_mem_convexHull_ne_of_norm_eq_one_fin_one_three
    (V : Matrix (Fin 1) (Fin 3) ℝ) (hnorm : ∀ j : Fin 3, ‖colVec V j‖ = 1) :
    ∃ j : Fin 3, colVec V j ∈ convexHull ℝ (colVec V '' {k | k ≠ j}) := by
  obtain ⟨i, j, hij, heq⟩ := exists_eq_colVec_of_norm_eq_one_fin_one_three V hnorm
  exact ⟨j, heq ▸ subset_convexHull ℝ _ ⟨i, hij, rfl⟩⟩

private lemma mem_convexHull_midpoint_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {m : ℕ} (v : Fin m → E) {a b c : Fin m} (hac : a ≠ c) (hbc : b ≠ c)
    (hmid : (1 / 2 : ℝ) • v a + (1 / 2 : ℝ) • v b = v c) :
    v c ∈ convexHull ℝ (v '' {k | k ≠ c}) := by
  have ha : v a ∈ convexHull ℝ (v '' {k | k ≠ c}) := subset_convexHull ℝ _ ⟨a, hac, rfl⟩
  have hb : v b ∈ convexHull ℝ (v '' {k | k ≠ c}) := subset_convexHull ℝ _ ⟨b, hbc, rfl⟩
  rw [← hmid]
  exact convex_convexHull ℝ _ ha hb (by norm_num) (by norm_num) (by norm_num)

private lemma unitNormalize_fin_one_coord (x : EuclideanSpace ℝ (Fin 1)) :
    (unitNormalize x) 0 = -1 ∨ (unitNormalize x) 0 = 0 ∨ (unitNormalize x) 0 = 1 := by
  have hnorm : ‖x‖ = |x 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy (x 0) 0 with hlt | heq | hgt
  · left; simp [unitNormalize_def, hnorm, abs_of_neg hlt, hlt.ne]
  · right; left; simp [unitNormalize_def, heq]
  · right; right; simp [unitNormalize_def, hnorm, abs_of_pos hgt, hgt.ne']

private lemma ext_fin_one {x y : EuclideanSpace ℝ (Fin 1)} (h : x 0 = y 0) : x = y := by
  ext i; fin_cases i; exact h

/-- **Counterexample (`n = 1, m = 3 ≥ n + 1`)**: for *every* `u : Fin 2 → ℝ^1` without exception,
`initPolyhedronMatrix u` has at least one redundant column lying in the convex hull of the other
two columns. -/
theorem exists_colVec_mem_convexHull_ne_initPolyhedronMatrix_fin_one_two
    (u : Fin 2 → EuclideanSpace ℝ (Fin 1)) :
    ∃ j : Fin 3,
      colVec (initPolyhedronMatrix u) j ∈
        convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ j}) := by
  let v : Fin 3 → EuclideanSpace ℝ (Fin 1) := colVec (initPolyhedronMatrix u)
  have hv0 : v 0 = unitNormalize (u 0) := colVec_initPolyhedronMatrix_castSucc u 0
  have hv1 : v 1 = unitNormalize (u 1) := colVec_initPolyhedronMatrix_castSucc u 1
  have hv2 : v 2 = unitNormalize (-(unitNormalize (u 0) + unitNormalize (u 1))) := by
    simpa [v, Fin.sum_univ_two] using colVec_initPolyhedronMatrix_last u
  have hv2_coord : ∀ c : ℝ, (unitNormalize (u 0)) 0 + (unitNormalize (u 1)) 0 = c →
      v 2 0 = |c|⁻¹ * (-c) := fun c hc ↦ by
    let z : EuclideanSpace ℝ (Fin 1) := -(unitNormalize (u 0) + unitNormalize (u 1))
    have hz0 : z 0 = -c := by
      change -((unitNormalize (u 0)) 0 + (unitNormalize (u 1)) 0) = -c
      linarith
    have hnorm : ‖z‖ = |c| := by
      rw [EuclideanSpace.norm_eq]; simp [hz0, Real.sqrt_sq_eq_abs]
    rw [hv2]
    change (unitNormalize z) 0 = |c|⁻¹ * (-c)
    rw [unitNormalize_def, hnorm]; simp [hz0]
  have hmid : ∀ a b c : Fin 3, a ≠ c → b ≠ c → (1 / 2 : ℝ) * v a 0 + (1 / 2 : ℝ) * v b 0 = v c 0 →
      v c ∈ convexHull ℝ (v '' {k | k ≠ c}) := fun a b c hac hbc h ↦
    mem_convexHull_midpoint_ne v hac hbc (ext_fin_one (by simpa using h))
  have hsame : v 0 0 = v 1 0 → v 0 ∈ convexHull ℝ (v '' {k | k ≠ 0}) := fun h ↦
    subset_convexHull ℝ _ ⟨1, by decide, ext_fin_one h.symm⟩
  rcases unitNormalize_fin_one_coord (u 0) with h0 | h0 | h0 <;>
    rcases unitNormalize_fin_one_coord (u 1) with h1 | h1 | h1
  · exact ⟨0, hsame (by rw [hv0, hv1, h0, h1])⟩
  · have h2 := hv2_coord (-1) (by linarith); norm_num at h2
    exact ⟨1, hmid 0 2 1 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · have h2 := hv2_coord 0 (by linarith); norm_num at h2
    exact ⟨2, hmid 0 1 2 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · have h2 := hv2_coord (-1) (by linarith); norm_num at h2
    exact ⟨0, hmid 1 2 0 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · exact ⟨0, hsame (by rw [hv0, hv1, h0, h1])⟩
  · have h2 := hv2_coord 1 (by linarith); norm_num at h2
    exact ⟨0, hmid 1 2 0 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · have h2 := hv2_coord 0 (by linarith); norm_num at h2
    exact ⟨2, hmid 0 1 2 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · have h2 := hv2_coord 1 (by linarith); norm_num at h2
    exact ⟨1, hmid 0 2 1 (by decide) (by decide) (by rw [hv0, hv1, h0, h1, h2]; norm_num)⟩
  · exact ⟨0, hsame (by rw [hv0, hv1, h0, h1])⟩

/-- **Counterexample (`n = 2, m = 3 ≥ n + 1`, distinct unit vectors)**: antipodal unit vectors
`(1, 0), (-1, 0)` satisfy `u 0 ≠ u 1` and `m ≥ n + 1`, yet `initPolyhedronMatrix u` has column
`2` equal to `0` (hence reducible) and violates `HasZeroMemInterior`. -/
theorem exists_fin_two_three_initPolyhedron_not_hasZeroMemInterior_distinct :
    ∃ u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      u 0 ≠ u 1 ∧ (∀ j, ‖u j‖ = 1) ∧
        colVec (initPolyhedronMatrix u) (Fin.last 2) = 0 ∧
        colVec (initPolyhedronMatrix u) (Fin.last 2) ∈
          convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 2}) ∧
        ¬ HasZeroMemInterior (initPolyhedronMatrix u) := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0]]
  have hnorm : ∀ j : Fin 2, ‖u j‖ = 1 := fun j ↦ by
    fin_cases j <;> (rw [EuclideanSpace.norm_eq]; norm_num [u, Fin.sum_univ_two])
  have hun : ∀ j : Fin 2, unitNormalize (u j) = u j := fun j ↦ by
    rw [unitNormalize_def, hnorm j, inv_one, one_smul]
  have hlast : colVec (initPolyhedronMatrix u) (Fin.last 2) = 0 := by
    rw [colVec_initPolyhedronMatrix_last, Fin.sum_univ_two, hun 0, hun 1]
    have hsum0 : u 0 + u 1 = 0 := by ext i; fin_cases i <;> simp [u]
    simp [hsum0]
  have hred : colVec (initPolyhedronMatrix u) (Fin.last 2) ∈
      convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 2}) := by
    refine mem_convexHull_midpoint_ne (colVec (initPolyhedronMatrix u))
      (a := 0) (b := 1) (c := Fin.last 2) (by decide) (by decide) ?_
    rw [hlast, show (0 : Fin 3) = Fin.castSucc 0 by rfl, show (1 : Fin 3) = Fin.castSucc 1 by rfl,
      colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc, hun 0, hun 1]
    ext i; fin_cases i <;> norm_num [u]
  have hno : ¬ HasZeroMemInterior (initPolyhedronMatrix u) := by
    intro hV
    obtain ⟨p, hp⟩ := hV.surjective_mulVec ![0, 1]
    have hp' : ∑ k : Fin 3, p k • colVec (initPolyhedronMatrix u) k = WithLp.toLp 2 ![0, 1] := by
      rw [← toLp_mulVec_eq_sum_smul_colVec]; exact congrArg (WithLp.toLp 2) hp
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hp'
    rw [Fin.sum_univ_three] at h1
    change p 0 * (colVec (initPolyhedronMatrix u) (Fin.castSucc 0)) 1 +
        p 1 * (colVec (initPolyhedronMatrix u) (Fin.castSucc 1)) 1 +
        p 2 * (colVec (initPolyhedronMatrix u) (Fin.last 2)) 1 = 1 at h1
    rw [colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc, hun 0, hun 1,
      hlast] at h1
    norm_num [u] at h1
  refine ⟨u, fun h ↦ by have h0 := congrArg (fun z ↦ z 0) h; norm_num [u] at h0,
    hnorm, hlast, hred, hno⟩

/-- **Counterexample (`n = 2, m = 3 ≥ n + 1`, nonzero sum)**: distinct nonzero vectors
`(1, 0), (2, 0)` satisfy `u 0 ≠ u 1` and `∑ j, unitNormalize (u j) ≠ 0`, yet
`initPolyhedronMatrix u` duplicates column `0` (`= column 1`) and violates `HasZeroMemInterior`. -/
theorem exists_fin_two_three_initPolyhedron_sum_ne_zero_not_hasZeroMemInterior :
    ∃ u : Fin 2 → EuclideanSpace ℝ (Fin 2),
      u 0 ≠ u 1 ∧ (∀ j, u j ≠ 0) ∧ ∑ j, unitNormalize (u j) ≠ 0 ∧
        colVec (initPolyhedronMatrix u) 0 = colVec (initPolyhedronMatrix u) 1 ∧
        ¬ HasZeroMemInterior (initPolyhedronMatrix u) := by
  let u : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![2, 0]]
  have hnorm0 : ‖u 0‖ = 1 := by rw [EuclideanSpace.norm_eq]; norm_num [u, Fin.sum_univ_two]
  have hnorm1 : ‖u 1‖ = 2 := by
    have hsq : ∑ i : Fin 2, ‖u 1 i‖ ^ 2 = (2 : ℝ) ^ 2 := by
      simp only [Fin.sum_univ_two, u, Matrix.cons_val_one]
      norm_num
    rw [EuclideanSpace.norm_eq, hsq, Real.sqrt_sq (by norm_num)]
  have hu0 : unitNormalize (u 0) = WithLp.toLp 2 ![1, 0] := by
    rw [unitNormalize_def, hnorm0]; ext i; fin_cases i <;> norm_num [u]
  have hu1 : unitNormalize (u 1) = WithLp.toLp 2 ![1, 0] := by
    rw [unitNormalize_def, hnorm1]; ext i; fin_cases i <;> norm_num [u]
  have hno : ¬ HasZeroMemInterior (initPolyhedronMatrix u) := by
    intro hV
    obtain ⟨p, hp⟩ := hV.surjective_mulVec ![0, 1]
    have hp' : ∑ k : Fin 3, p k • colVec (initPolyhedronMatrix u) k = WithLp.toLp 2 ![0, 1] := by
      rw [← toLp_mulVec_eq_sum_smul_colVec]; exact congrArg (WithLp.toLp 2) hp
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hp'
    rw [Fin.sum_univ_three] at h1
    change p 0 * (colVec (initPolyhedronMatrix u) (Fin.castSucc 0)) 1 +
        p 1 * (colVec (initPolyhedronMatrix u) (Fin.castSucc 1)) 1 +
        p 2 * (colVec (initPolyhedronMatrix u) (Fin.last 2)) 1 = 1 at h1
    rw [colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc,
      colVec_initPolyhedronMatrix_last, Fin.sum_univ_two, hu0, hu1] at h1
    simp [unitNormalize_def] at h1
  refine ⟨u, fun h ↦ by have h0 := congrArg (fun z ↦ z 0) h; norm_num [u] at h0,
    fun j ↦ by fin_cases j <;> intro h <;> have h0 := congrArg (fun z ↦ z 0) h <;>
      norm_num [u] at h0,
    fun hs ↦ by
      have h0 := congrArg (fun z ↦ z 0) hs
      rw [Fin.sum_univ_two] at h0
      change (unitNormalize (u 0)) 0 + (unitNormalize (u 1)) 0 = 0 at h0
      rw [hu0, hu1] at h0; norm_num at h0,
    ?_, hno⟩
  change colVec (initPolyhedronMatrix u) (Fin.castSucc 0) =
    colVec (initPolyhedronMatrix u) (Fin.castSucc 1)
  rw [colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc, hu0, hu1]

/-- **Counterexample (`n = 2, m = 5 ≥ n + 1`, full span with zero sum)**: the 4 cross-polytope
directions are distinct unit vectors spanning `ℝ²`, yet their sum is `0`, so the appended 5th
vertex is `0` and lies in the convex hull of the first 4 vertices. -/
theorem exists_fin_two_five_initPolyhedron_span_top_sum_zero :
    ∃ u : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i j, i ≠ j → u i ≠ u j) ∧ (∀ j, ‖u j‖ = 1) ∧
        Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤ ∧
        ∑ j : Fin 4, unitNormalize (u j) = 0 ∧
        colVec (initPolyhedronMatrix u) (Fin.last 4) = 0 ∧
        colVec (initPolyhedronMatrix u) (Fin.last 4) ∈
          convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 4}) := by
  let u : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, -1]]
  have hnorm : ∀ j : Fin 4, ‖u j‖ = 1 := fun j ↦ by
    fin_cases j <;> (rw [EuclideanSpace.norm_eq]; norm_num [u, Fin.sum_univ_two])
  have hun : ∀ j : Fin 4, unitNormalize (u j) = u j := fun j ↦ by
    rw [unitNormalize_def, hnorm j, inv_one, one_smul]
  have hspan : Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy : y = y 0 • unitNormalize (u 0) + y 1 • unitNormalize (u 2) := by
      rw [hun 0, hun 2]; ext i; fin_cases i <;> simp [u]
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hsum : ∑ j : Fin 4, unitNormalize (u j) = 0 := by
    rw [Fin.sum_univ_four, hun 0, hun 1, hun 2, hun 3]
    ext i; fin_cases i <;> norm_num [u]
  have hlast : colVec (initPolyhedronMatrix u) (Fin.last 4) = 0 := by
    rw [colVec_initPolyhedronMatrix_last, hsum, neg_zero, unitNormalize_zero]
  have hred : colVec (initPolyhedronMatrix u) (Fin.last 4) ∈
      convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 4}) := by
    refine mem_convexHull_midpoint_ne (colVec (initPolyhedronMatrix u))
      (a := 0) (b := 1) (c := Fin.last 4) (by decide) (by decide) ?_
    rw [hlast, show (0 : Fin 5) = Fin.castSucc 0 by rfl, show (1 : Fin 5) = Fin.castSucc 1 by rfl,
      colVec_initPolyhedronMatrix_castSucc, colVec_initPolyhedronMatrix_castSucc, hun 0, hun 1]
    ext i; fin_cases i <;> norm_num [u]
  refine ⟨u, fun i j hij h ↦ ?_, hnorm, hspan, hsum, hlast, hred⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (have hc := congrArg (fun z ↦ (z 0, z 1)) h; norm_num [u] at hc)

/-- **Counterexample (`n = 2, m = 5 ≥ n + 1`, full span + nonzero sum + `(A2)` holding)**: even
when the `m - 1` vectors are pairwise distinct unit vectors spanning `ℝ²` with nonzero sum (so
`HasZeroMemInterior` holds), the normalized opposite sum can coincide with an existing vertex,
violating `m`-vertex irreducibility. -/
theorem exists_fin_two_five_initPolyhedron_hasZeroMemInterior_not_irreducible :
    ∃ u : Fin 4 → EuclideanSpace ℝ (Fin 2),
      (∀ i j, i ≠ j → u i ≠ u j) ∧ (∀ j, ‖u j‖ = 1) ∧
        Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤ ∧
        ∑ j : Fin 4, unitNormalize (u j) ≠ 0 ∧
        HasZeroMemInterior (initPolyhedronMatrix u) ∧
        colVec (initPolyhedronMatrix u) (Fin.last 4) = colVec (initPolyhedronMatrix u) 0 ∧
        colVec (initPolyhedronMatrix u) (Fin.last 4) ∈
          convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 4}) := by
  let u : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0],
    WithLp.toLp 2 ![3 / 5, 4 / 5], WithLp.toLp 2 ![3 / 5, -4 / 5]]
  have hnorm : ∀ j : Fin 4, ‖u j‖ = 1 := fun j ↦ by
    fin_cases j <;> (rw [EuclideanSpace.norm_eq]; norm_num [u, Fin.sum_univ_two])
  have hun : ∀ j : Fin 4, unitNormalize (u j) = u j := fun j ↦ by
    rw [unitNormalize_def, hnorm j, inv_one, one_smul]
  have hspan : Submodule.span ℝ (Set.range fun j ↦ unitNormalize (u j)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    have hy : y = (y 0 - (3 / 4) * y 1) • unitNormalize (u 1) +
        ((5 / 4) * y 1) • unitNormalize (u 2) := by
      rw [hun 1, hun 2]; ext i; fin_cases i <;> simp [u] <;> ring
    rw [hy]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
  have hsum_val : ∑ j : Fin 4, unitNormalize (u j) = WithLp.toLp 2 (![6 / 5, 0] : Fin 2 → ℝ) := by
    rw [Fin.sum_univ_four, hun 0, hun 1, hun 2, hun 3]
    ext i; fin_cases i <;> norm_num [u]
  have hsum_ne : ∑ j : Fin 4, unitNormalize (u j) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun z ↦ z 0) (hsum_val.symm.trans h0)
    norm_num at hc
  have hV : HasZeroMemInterior (initPolyhedronMatrix u) :=
    hasZeroMemInterior_initPolyhedronMatrix hspan hsum_ne
  have hcol_eq :
      colVec (initPolyhedronMatrix u) (Fin.last 4) = colVec (initPolyhedronMatrix u) 0 := by
    change colVec (initPolyhedronMatrix u) (Fin.last 4) =
      colVec (initPolyhedronMatrix u) (Fin.castSucc 0)
    rw [colVec_initPolyhedronMatrix_last, colVec_initPolyhedronMatrix_castSucc, hsum_val, hun 0]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![6 / 5, 0] : Fin 2 → ℝ)
    have hnorm_neg : ‖-w‖ = 6 / 5 := by
      rw [norm_neg, EuclideanSpace.norm_eq]
      have hsq : ∑ i : Fin 2, ‖w i‖ ^ 2 = (6 / 5 : ℝ) ^ 2 := by
        simp only [w, Fin.sum_univ_two]; norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    change unitNormalize (-w) = u 0
    rw [unitNormalize_def, hnorm_neg]
    ext i; fin_cases i <;> norm_num [w, u]
  have hred : colVec (initPolyhedronMatrix u) (Fin.last 4) ∈
      convexHull ℝ (colVec (initPolyhedronMatrix u) '' {k | k ≠ Fin.last 4}) :=
    hcol_eq ▸ subset_convexHull ℝ _ ⟨0, by decide, rfl⟩
  refine ⟨u, fun i j hij h ↦ ?_, hnorm, hspan, hsum_ne, hV, hcol_eq, hred⟩
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | (have hc := congrArg (fun z ↦ (z 0, z 1)) h; norm_num [u] at hc)

end PolyhedronInit

end Papers.arxiv_2103_03613

end
