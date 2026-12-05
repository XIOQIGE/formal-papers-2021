module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Balaji, Andrew Lott, Alex Rice,
   "Schur's theorem in integer lattices", arXiv:2112.03127, https://arxiv.org/abs/2112.03127,
   DOI: https://doi.org/10.2140/involve.2022.15.857. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2112_03127.OneDimBounds

import Mathlib.Algebra.Polynomial.Roots

/-!
# Moment-Curve Ramsey Proof of the Higher-Dimensional Lattice Schur Theorem

This module formalizes the moment-curve Vandermonde determinant machinery from Section 3, the main
quantitative higher-dimensional lattice Schur theorem from Section 1, and its modified Schur number
consequences from Section 2 of Vishal Balaji, Andrew Lott, and Alex Rice,
*Schur's Theorem in Integer Lattices* (`SchurLatticeREVISED2.tex`):

1. **Discrete moment curve and consecutive Vandermonde differences**: `momentCurve` models
   `y_t = (t, t^2, ..., t^d)` and `momentDiffMatrix` models the `d × d` consecutive
   row-difference matrix `(v_{l+1}^{m+1} - v_l^{m+1})`. Multiplying the `(d + 1) × (d + 1)`
   Vandermonde matrix on the left by a lower-triangular unipotent row-difference matrix proves
   `(momentDiffMatrix d v).det = (Matrix.vandermonde v).det`, yielding both the explicit product
   formula and the self-contained polynomial-root nonsingularity argument.
2. **Higher-dimensional quantitative lattice Schur theorem**: pulling back an `r`-coloring of
   `[N]^d` along moment-curve differences `y_b - y_a` (`a < b`) to `K_{R_r(k)}` proves that for
   `1 ≤ d`, `d + 1 ≤ k`, and `R_r(k)^d - 1 ≤ N`, every `r`-coloring of `[N]^d` admits a
   monochromatic `d`-nondegenerate Schur `k`-configuration, hence `S^*_d(r, k) ≤ R_r(k)^d - 1`.
3. **General rank bounds, sharpness, and intended-domain witnesses**: combining `S^*_j(r, k)` with
   coordinate-duplication dimension monotonicity proves `S_{d,j}(r, k) ≤ S^*_j(r, k) ≤ R_r(k)^j - 1`
   whenever `1 ≤ j`, `j ≤ d`, and `j + 1 ≤ k` (equivalently `1 ≤ j`, `1 ≤ k`, and
   `j ≤ min d (k - 1)`), together with sharpness at `j = 0` and unconditional witnesses on `[35]^2`
   and `[35]^3` for `r = 2, k = 3`.

## Main declarations

- `momentCurve`, `momentCurve_def`, `momentCurve_apply`, `momentDiffMatrix`,
  `momentDiffMatrix_def`, `momentDiffMatrix_apply`, `momentDiffMatrix_row`: discrete moment
  curve and consecutive difference matrix.
- `det_momentDiffMatrix_eq_det_vandermonde`, `det_momentDiffMatrix`,
  `vandermonde_mulVec_eq_zero_of_injective`, `det_momentDiffMatrix_pos_of_strictMono`,
  `linearIndependent_momentCurve_sub_of_strictMono`: Vandermonde determinant identity,
  polynomial-root nonsingularity, positivity on strictly increasing nodes, and `ℤ`-linear
  independence of consecutive moment-curve differences.
- `hasMonoNondegenSchur_of_ramsey_pow_sub_one_le`,
  `isLatticeSchurRamsey_of_ramsey_pow_sub_one_le`, `exists_isLatticeSchurRamsey_self`,
  `maxModifiedSchurNumber_le_iff`, `lt_maxModifiedSchurNumber_iff`,
  `maxModifiedSchurNumber_le_ramsey_pow_sub_one`: main quantitative lattice Schur theorem and
  `S^*_d(r, k)` threshold bounds.
- `exists_isLatticeSchurRamsey`, `modifiedSchurNumber_le_iff`, `lt_modifiedSchurNumber_iff`,
  `modifiedSchurNumber_le_maxModifiedSchurNumber`, `modifiedSchurNumber_le_ramsey_pow_sub_one`,
  `modifiedSchurNumber_le_ramsey_pow_sub_one_of_le_min`,
  `modifiedSchurNumber_gt_ramsey_pow_zero_sub_one`: general `S_{d,j}(r, k)` existence, threshold
  characterizations, Ramsey-power upper bounds, and `j = 0` boundary sharpness.
- `isLatticeSchurRamsey_two_two_two_three_thirtyFive`,
  `maxModifiedSchurNumber_two_two_three_le_thirtyFive`,
  `modifiedSchurNumber_three_two_two_three_le_thirtyFive`: unconditional two-color
  higher-dimensional witnesses on `[35]^2` and `[35]^3` via `R(3, 3) = 6`.

## Source correspondence

Corresponds to `SchurLatticeREVISED2.tex`:
- Section 1, Theorem 1.5 (lines 113–115) and Section 2 `S^*_d(r, k)` reformulation
  (line 125): `hasMonoNondegenSchur_of_ramsey_pow_sub_one_le`,
  `isLatticeSchurRamsey_of_ramsey_pow_sub_one_le`, `exists_isLatticeSchurRamsey_self`,
  `maxModifiedSchurNumber_le_iff`, `lt_maxModifiedSchurNumber_iff`,
  `maxModifiedSchurNumber_le_ramsey_pow_sub_one`.
- Section 2, Corollary 2.3 (line 135): `exists_isLatticeSchurRamsey`, `modifiedSchurNumber_le_iff`,
  `lt_modifiedSchurNumber_iff`, `modifiedSchurNumber_le_maxModifiedSchurNumber`,
  `modifiedSchurNumber_le_ramsey_pow_sub_one`,
  `modifiedSchurNumber_le_ramsey_pow_sub_one_of_le_min`,
  `modifiedSchurNumber_gt_ramsey_pow_zero_sub_one` (sharpness of `1 ≤ j`).
- Section 3, moment curve and Vandermonde difference-matrix proof (lines 142–163): `momentCurve`,
  `momentDiffMatrix`, `momentDiffMatrix_row`, `det_momentDiffMatrix_eq_det_vandermonde`,
  `det_momentDiffMatrix`, `vandermonde_mulVec_eq_zero_of_injective`,
  `det_momentDiffMatrix_pos_of_strictMono`, `linearIndependent_momentCurve_sub_of_strictMono`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_03127

/-! ### 1. Moment Curve and Consecutive Vandermonde Difference Matrix -/

section MomentCurveAndVandermonde

/-- The `d`-dimensional discrete moment curve `t ↦ (t, t^2, ..., t^d)` over `R`, indexed by
`m : Fin d` via `m ↦ t ^ (m.val + 1)`. -/
def momentCurve {R : Type*} [CommRing R] (d : ℕ) (t : R) : Fin d → R :=
  fun m ↦ t ^ (m.val + 1)

/-- Definitional unfolding of `momentCurve`. -/
lemma momentCurve_def {R : Type*} [CommRing R] (d : ℕ) (t : R) :
    momentCurve d t = fun m ↦ t ^ (m.val + 1) := by rfl

@[simp, grind =]
lemma momentCurve_apply {R : Type*} [CommRing R] (d : ℕ) (t : R) (m : Fin d) :
    momentCurve d t m = t ^ (m.val + 1) := by rfl

/-- The `d × d` consecutive moment-curve difference matrix associated to `v : Fin (d + 1) → R`,
with `(l, m)`-entry `v l.succ ^ (m.val + 1) - v l.castSucc ^ (m.val + 1)`. -/
def momentDiffMatrix {R : Type*} [CommRing R] (d : ℕ) (v : Fin (d + 1) → R) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.of fun l m ↦ v l.succ ^ (m.val + 1) - v l.castSucc ^ (m.val + 1)

/-- Definitional unfolding of `momentDiffMatrix`. -/
lemma momentDiffMatrix_def {R : Type*} [CommRing R] (d : ℕ) (v : Fin (d + 1) → R) :
    momentDiffMatrix d v =
      Matrix.of fun l m ↦ v l.succ ^ (m.val + 1) - v l.castSucc ^ (m.val + 1) := by rfl

@[simp, grind =]
lemma momentDiffMatrix_apply {R : Type*} [CommRing R] (d : ℕ) (v : Fin (d + 1) → R)
    (l m : Fin d) :
    momentDiffMatrix d v l m = v l.succ ^ (m.val + 1) - v l.castSucc ^ (m.val + 1) := by rfl

/-- Row `l` of `momentDiffMatrix d v` equals the consecutive moment-curve difference
`momentCurve d (v l.succ) - momentCurve d (v l.castSucc)`. -/
theorem momentDiffMatrix_row {R : Type*} [CommRing R] (d : ℕ) (v : Fin (d + 1) → R) (l : Fin d) :
    momentDiffMatrix d v l = momentCurve d (v l.succ) - momentCurve d (v l.castSucc) := by
  ext m
  simp [momentDiffMatrix_apply, momentCurve_apply]

private def rowDiffMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Matrix.of <| Fin.cases
    (fun j ↦ if j = 0 then 1 else 0)
    (fun l j ↦ (if j = l.succ then 1 else 0) - (if j = l.castSucc then 1 else 0))

private lemma rowDiffMatrix_isLowerTriangular (R : Type*) [CommRing R] (d : ℕ) :
    (rowDiffMatrix R d).IsLowerTriangular := by
  intro i j hij
  change i < j at hij
  revert hij
  refine Fin.cases ?_ (fun l ↦ ?_) i <;> intro hij
  · have hj0 : j ≠ 0 := hij.ne'
    simp [rowDiffMatrix, hj0]
  · have hjs : j ≠ l.succ := hij.ne'
    have hlt : l.castSucc < l.succ := by simp [Fin.lt_def]
    have hjc : j ≠ l.castSucc := (hlt.trans hij).ne'
    simp [rowDiffMatrix, hjs, hjc]

private lemma det_rowDiffMatrix (R : Type*) [CommRing R] (d : ℕ) :
    (rowDiffMatrix R d).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular _ (rowDiffMatrix_isLowerTriangular R d)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  refine Fin.cases ?_ (fun l ↦ ?_) i
  · simp [rowDiffMatrix]
  · have hne : l.succ ≠ l.castSucc := by simp [Fin.ext_iff]
    simp [rowDiffMatrix, hne]

/-- **Vandermonde difference determinant identity**: for every commutative ring `R`, dimension `d`,
and node tuple `v : Fin (d + 1) → R`, the determinant of the `d × d` consecutive difference matrix
`momentDiffMatrix d v` equals the determinant of the `(d + 1) × (d + 1)` Vandermonde matrix
`Matrix.vandermonde v`. -/
theorem det_momentDiffMatrix_eq_det_vandermonde {R : Type*} [CommRing R] (d : ℕ)
    (v : Fin (d + 1) → R) :
    (momentDiffMatrix d v).det = (Matrix.vandermonde v).det := by
  let W : Matrix (Fin (d + 1)) (Fin (d + 1)) R := rowDiffMatrix R d * Matrix.vandermonde v
  have hW_det : W.det = (Matrix.vandermonde v).det := by
    dsimp [W]
    rw [Matrix.det_mul, det_rowDiffMatrix, one_mul]
  have hW_zero : W 0 0 = 1 := by
    simp [W, rowDiffMatrix, Matrix.mul_apply, Matrix.vandermonde_apply]
  have hW_succ_col : ∀ l : Fin d, W l.succ 0 = 0 := fun l ↦ by
    simp [W, rowDiffMatrix, Matrix.mul_apply, Matrix.vandermonde_apply, Finset.sum_sub_distrib]
  have hW_sub : W.submatrix Fin.succ Fin.succ = momentDiffMatrix d v := by
    ext l m
    simp [W, rowDiffMatrix, momentDiffMatrix_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.vandermonde_apply, sub_mul, Finset.sum_sub_distrib]
  rw [← hW_det, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp [hW_zero, hW_succ_col, hW_sub]

/-- Explicit product formula for the determinant of `momentDiffMatrix d v`. -/
theorem det_momentDiffMatrix {R : Type*} [CommRing R] (d : ℕ) (v : Fin (d + 1) → R) :
    (momentDiffMatrix d v).det = ∏ i : Fin (d + 1), ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [det_momentDiffMatrix_eq_det_vandermonde, Matrix.det_vandermonde]

/-- **Polynomial-root nonsingularity of Vandermonde matrices**: over an integral domain `R`, if
`v : Fin n → R` is injective and `(Matrix.vandermonde v).mulVec a = 0`, then the polynomial
`∑ j : Fin n, a_j X^j` of degree `< n` vanishes at all `n` distinct nodes `v i`, forcing `a = 0`. -/
theorem vandermonde_mulVec_eq_zero_of_injective {R : Type*} [CommRing R] [IsDomain R]
    {n : ℕ} {v a : Fin n → R} (hv : Function.Injective v)
    (ha : (Matrix.vandermonde v).mulVec a = 0) : a = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · ext j; exact Fin.elim0 j
  · let p : Polynomial R := ∑ j : Fin n, Polynomial.C (a j) * Polynomial.X ^ j.val
    have hdeg : p.natDegree < Fintype.card (Fin n) := by
      rw [Fintype.card_fin]
      have hle : p.natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
        exact (Polynomial.natDegree_C_mul_X_pow_le (a j) j.val).trans (by omega)
      omega
    have heval : ∀ i : Fin n, p.eval (v i) = 0 := fun i ↦ by
      have hi := congrFun ha i
      simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.zero_apply] at hi
      rw [Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, mul_comm (a _)] using hi
    have hp0 : p = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hv heval hdeg
    ext j
    have hcoeff : p.coeff j.val = a j := by
      simp [p, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
    rw [Pi.zero_apply, ← hcoeff, hp0, Polynomial.coeff_zero]

/-- For strictly increasing integer nodes `v : Fin (d + 1) → ℤ`, the consecutive moment-curve
difference matrix `momentDiffMatrix d v` has strictly positive determinant. -/
theorem det_momentDiffMatrix_pos_of_strictMono {d : ℕ} {v : Fin (d + 1) → ℤ}
    (hv : StrictMono v) : 0 < (momentDiffMatrix d v).det := by
  rw [det_momentDiffMatrix]
  exact Finset.prod_pos fun i _ ↦
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hv (Finset.mem_Ioi.mp hj))

/-- For strictly increasing integer nodes `v : Fin (d + 1) → ℤ`, the `d` consecutive moment-curve
differences `momentCurve d (v (l + 1)) - momentCurve d (v l)` (`l : Fin d`) are `ℤ`-linearly
independent. -/
theorem linearIndependent_momentCurve_sub_of_strictMono {d : ℕ} {v : Fin (d + 1) → ℤ}
    (hv : StrictMono v) :
    LinearIndependent ℤ
      (fun l : Fin d ↦ momentCurve d (v l.succ) - momentCurve d (v l.castSucc)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hdet_ne : (momentDiffMatrix d v).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact (det_momentDiffMatrix_pos_of_strictMono hv).ne'
  have hmul : (momentDiffMatrix d v).transpose.mulVec g = 0 := by
    ext m
    have hm := congrFun hg m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hm
    simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, momentDiffMatrix_row,
      Pi.sub_apply, Pi.zero_apply, mul_comm (g _)] using hm
  have hsmul : (momentDiffMatrix d v).transpose.det • g = 0 := by
    have hadj := congrArg (momentDiffMatrix d v).transpose.adjugate.mulVec hmul
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
  have hg0 : g = 0 := (smul_eq_zero.mp hsmul).resolve_left hdet_ne
  exact fun l ↦ congrFun hg0 l

end MomentCurveAndVandermonde

/-! ### 2. Higher-Dimensional Lattice Schur Theorem and `S^*_d(r, k)` Bounds -/

section MainTheorem

/-- **Quantitative higher-dimensional lattice Schur theorem**: for `1 ≤ d`, `d + 1 ≤ k`, and
`SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1 ≤ N`, every `r`-coloring
`Δ : latticeBox d N → Fin r` of `[N]^d` admits a monochromatic `d`-nondegenerate Schur
`k`-configuration. -/
theorem hasMonoNondegenSchur_of_ramsey_pow_sub_one_le {N r k d : ℕ}
    (hd : 1 ≤ d) (hk : d + 1 ≤ k)
    (hN : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1 ≤ N)
    (Δ : latticeBox d N → Fin r) :
    HasMonoNondegenSchur d k Δ := by
  let M : ℕ := SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k)
  have hM2 : 2 ≤ M := two_le_multicolorCliqueRamsey (by omega)
  have hR : (⊤ : SimpleGraph (Fin M)).IsEdgeRamsey
      (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k))) :=
    SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey _
  let y : Fin M → Fin d → ℤ := fun a ↦ momentCurve d ((a.val : ℤ) + 1)
  let diff : Fin M → Fin M → Fin d → ℤ := fun a b ↦
    momentCurve d (((max a.val b.val : ℕ) : ℤ) + 1) -
      momentCurve d (((min a.val b.val : ℕ) : ℤ) + 1)
  have hdiff_mem : ∀ a b : Fin M, a ≠ b → diff a b ∈ latticeBox d N := fun a b hab ↦ by
    rw [mem_latticeBox_iff]
    intro m
    have hvne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
    let u : ℕ := min a.val b.val + 1
    let w : ℕ := max a.val b.val + 1
    have hu1 : 1 ≤ u := by dsimp [u]; omega
    have huw : u < w := by dsimp [u, w]; omega
    have hwM : w ≤ M := by have := a.isLt; have := b.isLt; dsimp [w]; omega
    have hpow_pos : 1 ≤ u ^ (m.val + 1) := Nat.one_le_pow _ _ hu1
    have hpow_lt : u ^ (m.val + 1) < w ^ (m.val + 1) :=
      Nat.pow_lt_pow_left huw (Nat.succ_ne_zero m.val)
    have hpow_le : w ^ (m.val + 1) ≤ M ^ d :=
      (Nat.pow_le_pow_left hwM _).trans
        (Nat.pow_le_pow_right (by omega) (by omega : m.val + 1 ≤ d))
    have hval : diff a b m = ((w ^ (m.val + 1) : ℕ) : ℤ) - ((u ^ (m.val + 1) : ℕ) : ℤ) := by
      simp [diff, u, w, momentCurve_apply, Nat.cast_pow]
    rw [hval]
    have hN' : M ^ d - 1 ≤ N := hN
    omega
  let C : SimpleGraph.TopEdgeLabeling (Fin M) (Fin r) :=
    SimpleGraph.EdgeLabeling.mk (fun a b hab ↦ Δ ⟨diff a b, hdiff_mem a b hab⟩) (fun a b _ ↦ by
      congr 1; apply Subtype.ext; dsimp [diff]; rw [Nat.max_comm, Nat.min_comm])
  obtain ⟨col, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hR C
  let S : Finset (Fin M) := Finset.univ.map f.toEmbedding
  have hScard : S.card = k := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let g : Fin k ↪o Fin M := S.orderEmbOfFin hScard
  have hg_col : ∀ (a b : Fin k) (hab : a ≠ b),
      Δ ⟨diff (g a) (g b), hdiff_mem (g a) (g b) (g.injective.ne hab)⟩ = col := by
    intro a b hab
    obtain ⟨ia, _, hia⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hScard a)
    obtain ⟨ib, _, hib⟩ := Finset.mem_map.mp (S.orderEmbOfFin_mem hScard b)
    have hiab : ia ≠ ib := fun h ↦ g.injective.ne hab (hia.symm.trans ((congrArg f h).trans hib))
    have hadj := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f ia) (f ib)).mp
      (f.toHom.map_adj hiab)
    have hmk : Δ ⟨diff (f ia) (f ib), hdiff_mem (f ia) (f ib) hadj.1⟩ = col := by
      simpa only [C, SimpleGraph.EdgeLabeling.get_mk] using hadj.2
    have hsub : (⟨diff (g a) (g b), hdiff_mem (g a) (g b) (g.injective.ne hab)⟩ : latticeBox d N) =
        ⟨diff (f ia) (f ib), hdiff_mem (f ia) (f ib) hadj.1⟩ := by
      apply Subtype.ext; dsimp only
      change f ia = g a at hia; change f ib = g b at hib; rw [hia, hib]
    exact (congrArg Δ hsub).trans hmk
  let iZero : Fin k := ⟨0, by omega⟩
  let iLast : Fin k := ⟨k - 1, by omega⟩
  let x : Fin k → Fin d → ℤ := fun i ↦
    if hi : i.val + 1 < k then y (g ⟨i.val + 1, hi⟩) - y (g i)
    else y (g iLast) - y (g iZero)
  have hx_step : ∀ (i : Fin k) (hi : i.val + 1 < k),
      x i = diff (g i) (g ⟨i.val + 1, hi⟩) ∧ i ≠ ⟨i.val + 1, hi⟩ := fun i hi ↦ by
    have hlt : i < ⟨i.val + 1, hi⟩ := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.val)
    have hglt : (g i).val < (g ⟨i.val + 1, hi⟩).val := g.strictMono hlt
    refine ⟨?_, ne_of_lt hlt⟩
    dsimp [x, y, diff]
    rw [dite_eq_left hi, max_eq_right (le_of_lt hglt), min_eq_left (le_of_lt hglt)]
  have hx_last : x iLast = diff (g iZero) (g iLast) ∧ iZero ≠ iLast := by
    have hlt : iZero < iLast := Fin.mk_lt_mk.mpr (by omega)
    have hglt : (g iZero).val < (g iLast).val := g.strictMono hlt
    have hnot : ¬ (iLast.val + 1 < k) := by change ¬ (k - 1 + 1 < k); omega
    refine ⟨?_, ne_of_lt hlt⟩
    dsimp [x, y, diff]
    rw [dite_eq_right hnot, max_eq_right (le_of_lt hglt), min_eq_left (le_of_lt hglt)]
  have hx_mem : ∀ i : Fin k, x i ∈ latticeBox d N := fun i ↦ by
    by_cases hi : i.val + 1 < k
    · obtain ⟨heq, hne⟩ := hx_step i hi
      rw [heq]; exact hdiff_mem _ _ (g.injective.ne hne)
    · have hilt := i.isLt
      have hilast : i = iLast := Fin.ext (by change i.val = k - 1; omega)
      rw [(congrArg x hilast).trans hx_last.1]
      exact hdiff_mem _ _ (g.injective.ne hx_last.2)
  have hsol : IsSchurSolution x := by
    rw [isSchurSolution_iff]
    refine ⟨by omega, ?_⟩
    let u : ℕ → Fin d → ℤ := fun t ↦ if ht : t < k then y (g ⟨t, ht⟩) else 0
    have hsum_eq : (∑ i : Fin (k - 1), x ⟨i.val, by omega⟩) =
        ∑ i : Fin (k - 1), (u (i.val + 1) - u i.val) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : i.val + 1 < k := by omega
      have hi0 : i.val < k := by omega
      dsimp [x, u]
      rw [dite_eq_left hi1, dite_eq_left hi1, dite_eq_left hi0]
    rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun t ↦ u (t + 1) - u t) (k - 1),
      Finset.sum_range_sub u (k - 1)]
    have hk1 : k - 1 < k := by omega
    have hk0 : 0 < k := by omega
    have hnot : ¬ (k - 1 + 1 < k) := by omega
    dsimp [u, x]
    rw [dite_eq_left hk1, dite_eq_left hk0, dite_eq_right hnot]
  have hnd : IsNondegenSchur d d k x := by
    rw [isNondegenSchur_iff]
    have hdk : d ≤ k := by omega
    refine ⟨hsol, ⟨hdk, ?_⟩⟩
    let v : Fin (d + 1) → ℤ := fun t ↦ ((g (Fin.castLE hk t)).val : ℤ) + 1
    have hv : StrictMono v := fun a b hab ↦ by
      have hcast : Fin.castLE hk a < Fin.castLE hk b := hab
      have hg_ab : (g (Fin.castLE hk a)).val < (g (Fin.castLE hk b)).val := g.strictMono hcast
      dsimp [v]; omega
    have hfun : (fun l : Fin d ↦ x (Fin.castLE hdk l)) =
        fun l : Fin d ↦ momentCurve d (v l.succ) - momentCurve d (v l.castSucc) := by
      ext l m
      have hl : l.val + 1 < k := by omega
      dsimp [x, y, v]
      rw [dite_eq_left hl]
      rfl
    rw [hfun]
    exact linearIndependent_momentCurve_sub_of_strictMono hv
  rw [hasMonoNondegenSchur_iff]
  refine ⟨x, hx_mem, hnd, col, fun i ↦ ?_⟩
  by_cases hi : i.val + 1 < k
  · obtain ⟨heq, hne⟩ := hx_step i hi
    have hsub : (⟨x i, hx_mem i⟩ : latticeBox d N) =
        ⟨diff (g i) (g ⟨i.val + 1, hi⟩), hdiff_mem _ _ (g.injective.ne hne)⟩ := Subtype.ext heq
    rw [hsub]; exact hg_col i ⟨i.val + 1, hi⟩ hne
  · have hilt := i.isLt
    have hilast : i = iLast := Fin.ext (by change i.val = k - 1; omega)
    have hsub : (⟨x i, hx_mem i⟩ : latticeBox d N) =
        ⟨diff (g iZero) (g iLast), hdiff_mem _ _ (g.injective.ne hx_last.2)⟩ :=
      Subtype.ext ((congrArg x hilast).trans hx_last.1)
    rw [hsub]; exact hg_col iZero iLast hx_last.2

/-- Whenever `1 ≤ d`, `d + 1 ≤ k`, and
`SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1 ≤ N`,
`IsLatticeSchurRamsey d d r k N` holds. -/
theorem isLatticeSchurRamsey_of_ramsey_pow_sub_one_le {N r k d : ℕ}
    (hd : 1 ≤ d) (hk : d + 1 ≤ k)
    (hN : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1 ≤ N) :
    IsLatticeSchurRamsey d d r k N := by
  rw [isLatticeSchurRamsey_iff]
  have hM2 : 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) :=
    two_le_multicolorCliqueRamsey (by omega)
  have hpow : 2 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d :=
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ 1 :=
        Nat.pow_le_pow_left hM2 1
      _ ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d :=
        Nat.pow_le_pow_right (by omega) hd
  exact ⟨by omega, hasMonoNondegenSchur_of_ramsey_pow_sub_one_le hd hk hN⟩

/-- Existence of a valid box side length `N` satisfying `IsLatticeSchurRamsey d d r k N` whenever
`1 ≤ d` and `d + 1 ≤ k`. -/
theorem exists_isLatticeSchurRamsey_self {r k d : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    ∃ N, IsLatticeSchurRamsey d d r k N :=
  ⟨SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1,
    isLatticeSchurRamsey_of_ramsey_pow_sub_one_le hd hk le_rfl⟩

/-- Threshold characterization of `maxModifiedSchurNumber` (`S^*_d(r, k)`) for `1 ≤ d` and
`d + 1 ≤ k`. -/
theorem maxModifiedSchurNumber_le_iff {d r k N : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    maxModifiedSchurNumber d r k ≤ N ↔ IsLatticeSchurRamsey d d r k N := by
  rw [maxModifiedSchurNumber_def]
  exact modifiedSchurNumber_le_iff_of_exists (exists_isLatticeSchurRamsey_self hd hk)

/-- Strict lower-bound characterization of `maxModifiedSchurNumber` (`S^*_d(r, k)`) for `1 ≤ d` and
`d + 1 ≤ k`. -/
theorem lt_maxModifiedSchurNumber_iff {d r k N : ℕ} (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    N < maxModifiedSchurNumber d r k ↔ ¬ IsLatticeSchurRamsey d d r k N := by
  rw [← not_le, maxModifiedSchurNumber_le_iff hd hk]

/-- **Quantitative Ramsey-power upper bound on `S^*_d(r, k)`**: for `1 ≤ d` and `d + 1 ≤ k`,
`maxModifiedSchurNumber d r k ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1`. -/
theorem maxModifiedSchurNumber_le_ramsey_pow_sub_one {r k d : ℕ}
    (hd : 1 ≤ d) (hk : d + 1 ≤ k) :
    maxModifiedSchurNumber d r k ≤
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ d - 1 :=
  (maxModifiedSchurNumber_le_iff hd hk).mpr
    (isLatticeSchurRamsey_of_ramsey_pow_sub_one_le hd hk le_rfl)

end MainTheorem

/-! ### 3. General `S_{d,j}(r, k)` Bounds and `j = 0` Boundary Sharpness -/

section GeneralRankBounds

/-- Existence of a valid box side length `N` satisfying `IsLatticeSchurRamsey d j r k N` whenever
`1 ≤ j`, `j ≤ d`, and `j + 1 ≤ k`. -/
theorem exists_isLatticeSchurRamsey {r k d j : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) (hjk : j + 1 ≤ k) :
    ∃ N, IsLatticeSchurRamsey d j r k N := by
  induction hjd with
  | refl => exact exists_isLatticeSchurRamsey_self hj hjk
  | @step n hjn ih => exact (modifiedSchurNumber_succ_le_of_exists (hj.trans hjn) ih).1

/-- Threshold characterization of `modifiedSchurNumber` (`S_{d,j}(r, k)`) for `1 ≤ j`, `j ≤ d`,
and `j + 1 ≤ k`. -/
theorem modifiedSchurNumber_le_iff {d j r k N : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) (hjk : j + 1 ≤ k) :
    modifiedSchurNumber d j r k ≤ N ↔ IsLatticeSchurRamsey d j r k N :=
  modifiedSchurNumber_le_iff_of_exists (exists_isLatticeSchurRamsey hj hjd hjk)

/-- Strict lower-bound characterization of `modifiedSchurNumber` (`S_{d,j}(r, k)`) for `1 ≤ j`,
`j ≤ d`, and `j + 1 ≤ k`. -/
theorem lt_modifiedSchurNumber_iff {d j r k N : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) (hjk : j + 1 ≤ k) :
    N < modifiedSchurNumber d j r k ↔ ¬ IsLatticeSchurRamsey d j r k N := by
  rw [← not_le, modifiedSchurNumber_le_iff hj hjd hjk]

/-- Dimension-reduction bound `S_{d,j}(r, k) ≤ S^*_j(r, k)` whenever `1 ≤ j`, `j ≤ d`, and
`j + 1 ≤ k`. -/
theorem modifiedSchurNumber_le_maxModifiedSchurNumber {r k d j : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) (hjk : j + 1 ≤ k) :
    modifiedSchurNumber d j r k ≤ maxModifiedSchurNumber j r k := by
  induction hjd with
  | refl => rw [maxModifiedSchurNumber_def]
  | @step n hjn ih =>
    exact (modifiedSchurNumber_succ_le_of_exists (hj.trans hjn)
      (exists_isLatticeSchurRamsey hj hjn hjk)).2.trans ih

/-- **General Ramsey-power upper bound on `S_{d,j}(r, k)`**: for `1 ≤ j`, `j ≤ d`, and `j + 1 ≤ k`,
`modifiedSchurNumber d j r k ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ j - 1`. -/
theorem modifiedSchurNumber_le_ramsey_pow_sub_one {r k d j : ℕ}
    (hj : 1 ≤ j) (hjd : j ≤ d) (hjk : j + 1 ≤ k) :
    modifiedSchurNumber d j r k ≤
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ j - 1 :=
  (modifiedSchurNumber_le_maxModifiedSchurNumber hj hjd hjk).trans
    (maxModifiedSchurNumber_le_ramsey_pow_sub_one hj hjk)

/-- Literal `j ≤ min d (k - 1)` formulation of the quantitative Ramsey-power upper bound on
`S_{d,j}(r, k)` for `1 ≤ j` and `1 ≤ k`. -/
theorem modifiedSchurNumber_le_ramsey_pow_sub_one_of_le_min {r k d j : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hjm : j ≤ min d (k - 1)) :
    modifiedSchurNumber d j r k ≤
      SimpleGraph.multicolorCliqueRamsey (fun _ : Fin r ↦ k) ^ j - 1 :=
  modifiedSchurNumber_le_ramsey_pow_sub_one hj (le_min_iff.mp hjm).1
    (Nat.add_le_of_le_sub hk (le_min_iff.mp hjm).2)

/-- **Sharpness of `1 ≤ j`**: at `d = 1, j = 0, r = 1, k = 3` (where `j ≤ min d (k - 1)` holds),
`R_1(3)^0 - 1 = 0 < 2 = modifiedSchurNumber 1 0 1 3`. -/
theorem modifiedSchurNumber_gt_ramsey_pow_zero_sub_one :
    SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 1 ↦ 3) ^ 0 - 1 <
      modifiedSchurNumber 1 0 1 3 := by
  rw [pow_zero, Nat.sub_self, modifiedSchurNumber_zero_three le_rfl, Nat.schurNumber_one]
  decide

end GeneralRankBounds

/-! ### 4. Intended-Domain Higher-Dimensional Multicolor Witnesses -/

section IntendedDomainWitnesses

/-- Unconditional two-color planar non-vacuity witness: since `R(3, 3) = 6` and `6 ^ 2 - 1 = 35`,
every `2`-coloring of `[35]^2` admits a monochromatic `2`-nondegenerate Schur triple. -/
theorem isLatticeSchurRamsey_two_two_two_three_thirtyFive :
    IsLatticeSchurRamsey 2 2 2 3 35 := by
  have hR : SimpleGraph.multicolorCliqueRamsey (fun _ : Fin 2 ↦ 3) = 6 := by
    rw [SimpleGraph.multicolorCliqueRamsey_fin_two, SimpleGraph.cliqueRamsey_three_three]
  exact isLatticeSchurRamsey_of_ramsey_pow_sub_one_le (by decide) (by decide) (by rw [hR]; decide)

/-- Unconditional upper bound `S^*_2(2, 3) ≤ 35` derived from `R(3, 3) = 6`. -/
theorem maxModifiedSchurNumber_two_two_three_le_thirtyFive :
    maxModifiedSchurNumber 2 2 3 ≤ 35 :=
  (maxModifiedSchurNumber_le_iff (by decide) (by decide)).mpr
    isLatticeSchurRamsey_two_two_two_three_thirtyFive

/-- Unconditional three-dimensional rank-`2` upper bound `S_{3,2}(2, 3) ≤ 35` on `[35]^3`. -/
theorem modifiedSchurNumber_three_two_two_three_le_thirtyFive :
    modifiedSchurNumber 3 2 2 3 ≤ 35 :=
  (modifiedSchurNumber_le_maxModifiedSchurNumber (by decide) (by decide) (by decide)).trans
    maxModifiedSchurNumber_two_two_three_le_thirtyFive

end IntendedDomainWitnesses

end Papers.arxiv_2112_03127
