module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Gaál, "Calculating "small" solutions
   of inhomogeneous relative Thue inequalities", arXiv:2102.09942 (arXiv:2102.09942v1),
   https://arxiv.org/abs/2102.09942. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import Papers.arxiv_2102_09942.ElementaryEstimates
public import Papers.arxiv_2102_09942.ImaginaryQuadratic

import Mathlib.Algebra.Order.Round
import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# LLL Bound Reduction and Approximation Lattices for Inhomogeneous Relative Thue Inequalities

This module formalizes Subsection 3.3 of István Gaál,
*Calculating "small" solutions of inhomogeneous relative Thue inequalities* (`arXiv:2102.09942v1`),
in Lean under standard Lean axioms, together with unconditional real-lattice LLL/HKZ basis
existence in real inner product spaces.

## Main declarations

All declarations live in `namespace Papers.arxiv_2102_09942`:

- `realColVec`, `realColVec_mul`, `realColVec_mul_intCast`, `exists_gl_isLovaszReduced_real`:
  real-matrix column vectors in `EuclideanSpace ℝ (Fin r)` and unconditional Hermite–Korkine–
  Zolotarev / LLL reduced basis existence for arbitrary $\mathbb{R}$-linearly independent families
  in real inner product spaces.
- `inhomThueLatticeMatrix`, `totallyRealThueLatticeMatrix`,
  `linearIndependent_inhomThueLatticeCols`, `linearIndependent_totallyRealThueLatticeCols`,
  `inhomThueSolCoeffs`, `inhomThueSolCoeffs_ne_zero`, `norm_sq_inhomThueSolVec`,
  `norm_sq_totallyRealThueSolVec`: approximation lattice $\mathcal{L}(H)$ and solution vector norm
  identities.
- `coordBound_le_of_siegel_linearForm`, `coordBound_le_of_lll_linearForm`,
  `coordBound_le_of_lll_totallyReal`, `coordBound_le_of_lll_first_norm_ge`: Siegel-reduced,
  $(3/4)$-Lovász-reduced, totally real, and full number-field bound reduction theorems.

## Source correspondence

- Subsection 3.3 (``, ``): `inhomThueLatticeMatrix`,
  `totallyRealThueLatticeMatrix`, `linearIndependent_inhomThueLatticeCols`,
  `linearIndependent_totallyRealThueLatticeCols`, `inhomThueSolCoeffs`, `norm_sq_inhomThueSolVec`.
- Subsection 3.3, Theorem 3 (``, ``, ``, ``,
  ``): `coordBound_le_of_siegel_linearForm`, `coordBound_le_of_lll_linearForm`,
  `coordBound_le_of_lll_totallyReal`, `coordBound_le_of_lll_first_norm_ge`.

## Formalization Notes

1. **Bottom-left entry of $\mathcal{L}$ in Subsection 3.3 (line 615)**: since $\omega_1 = 1$ has
   $\mathrm{Im}(\omega_1) = 0$, the entry in the imaginary-part row and first column must be $0$
   rather than $H$ so that the last component of $l$ equals $H\,\mathrm{Im}(\beta_i)$.
2. **Constant $c_{9i}$ vs. $c_{8i}$ in Theorem 3 (``, eq. `\ref{rrr}`)**: substituting
   eq. `\ref{redineq}` ($|\beta_i| \le c_{9i} A^{k - n + 1}$) into $|l|^2$ yields $c_{9i}$ rather
   than $c_{8i}$ in the numerator of eq. `\ref{rrr}`.
   (Under $(3/4)$-Lovász reduction for $m \ge 1$, the sharper bound
   $\|b_0\|^2 \le \frac{2}{3} \cdot 2^{2m} \|l\|^2$ eliminates the $A \ge 2 c_\lambda$ threshold in
   eq. `\ref{AAA}`; under Siegel reduction alone, $A_0 \ge 2$ is required.)
-/

public section

open Matrix Module NumberField
open scoped NumberField

namespace Papers.arxiv_2102_09942

/-! ### 1. Real-Matrix Column Lattices and Unconditional Real-Lattice LLL Existence -/

section RealLLL

/-- The $j$-th column of a real matrix $B \in M_{r \times d}(\mathbb{R})$ viewed as an element of
`EuclideanSpace ℝ (Fin r)`. -/
noncomputable def realColVec {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (j : Fin d) :
    EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 (fun a ↦ B a j)

/-- Definitional unfolding of `realColVec`. -/
theorem realColVec_def {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (j : Fin d) :
    realColVec B j = WithLp.toLp 2 (fun a ↦ B a j) := by rfl

/-- Coordinate evaluation of `realColVec`. -/
@[simp, grind =]
theorem realColVec_apply {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (j : Fin d) (a : Fin r) :
    realColVec B j a = B a j := by rfl

/-- Right multiplication of a real matrix $B$ by $M$ acts by linear combinations on `realColVec`. -/
theorem realColVec_mul {r d s : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (M : Matrix (Fin d) (Fin s) ℝ)
    (j : Fin s) : realColVec (B * M) j = ∑ l : Fin d, M l j • realColVec B l := by
  ext a; simp [realColVec_def, Matrix.mul_apply, mul_comm]

/-- Right multiplication of a real matrix $B$ by an integer matrix $U$ acts by integer linear
combinations on `realColVec`. -/
theorem realColVec_mul_intCast {r d s : ℕ} (B : Matrix (Fin r) (Fin d) ℝ)
    (U : Matrix (Fin d) (Fin s) ℤ) (j : Fin s) :
    realColVec (B * U.map Int.cast) j = ∑ l : Fin d, (U l j : ℝ) • realColVec B l := by
  simpa using realColVec_mul B (U.map Int.cast) j

/-- Squared Euclidean norm of a real linear combination of `realColVec` columns. -/
theorem norm_sq_sum_realColVec {r d : ℕ} (B : Matrix (Fin r) (Fin d) ℝ) (c : Fin d → ℝ) :
    ‖∑ j : Fin d, c j • realColVec B j‖ ^ 2 =
      ∑ a : Fin r, (∑ j : Fin d, c j * B a j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  simp [realColVec_def]

private lemma abs_coord_le_norm_euclidean {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    |x j| ≤ ‖x‖ := by
  have hsq : (x j) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : (x j) ^ 2 = ‖x j‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖x k‖) (Finset.mem_univ j)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (norm_nonneg x))

private noncomputable def basisAct {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (v : Fin d → E) (U : Matrix (Fin d) (Fin d) ℤ) (j : Fin d) : E :=
  ∑ l : Fin d, (U l j : ℝ) • v l

private lemma basisAct_one {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} (v : Fin d → E) :
    basisAct v 1 = v := by
  ext j : 1; simp [basisAct, Matrix.one_apply]

private lemma basisAct_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} (v : Fin d → E)
    (U₁ U₂ : Matrix (Fin d) (Fin d) ℤ) :
    basisAct (basisAct v U₁) U₂ = basisAct v (U₁ * U₂) := by
  ext j : 1
  simp only [basisAct, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by rw [mul_comm]

private lemma sum_basisAct_eq {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ} (v : Fin d → E)
    (U : Matrix (Fin d) (Fin d) ℤ) (z : Fin d → ℤ) :
    ∑ j : Fin d, (z j : ℝ) • basisAct v U j = ∑ l : Fin d, ((U *ᵥ z) l : ℝ) • v l := by
  simp only [basisAct, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]

private lemma linearIndependent_basisAct {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    {v : Fin d → E} (hv : LinearIndependent ℝ v) (U : GL (Fin d) ℤ) :
    LinearIndependent ℝ (basisAct v (U : Matrix (Fin d) (Fin d) ℤ)) := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  have hUc : ∀ l : Fin d, ∑ j : Fin d, ((U : Matrix (Fin d) (Fin d) ℤ) l j : ℝ) * c j = 0 := by
    have hsum : ∑ l : Fin d, (∑ j : Fin d, c j * ((U : Matrix (Fin d) (Fin d) ℤ) l j : ℝ)) •
        v l = 0 := by
      rw [← hc]; simp only [basisAct, Finset.sum_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
    intro l; simpa [mul_comm] using hv _ hsum l
  intro i
  calc c i = ∑ j : Fin d, (((1 : Matrix (Fin d) (Fin d) ℤ) i j : ℤ) : ℝ) * c j := by
        simp [Matrix.one_apply]
    _ = ∑ l : Fin d, (((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i l : ℝ) *
          ∑ j : Fin d, ((U : Matrix (Fin d) (Fin d) ℤ) l j : ℝ) * c j := by
        simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hij := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ ↦ (M i j : ℝ)) U.inv_mul.symm
        simp only [Matrix.mul_apply, Int.cast_sum, Int.cast_mul] at hij
        rw [hij, Finset.sum_mul]
    _ = 0 := by simp [hUc]

private lemma span_int_basisAct {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}
    (v : Fin d → E) (U : GL (Fin d) ℤ) :
    Submodule.span ℤ (Set.range (basisAct v (U : Matrix (Fin d) (Fin d) ℤ))) =
      Submodule.span ℤ (Set.range v) := by
  have hle : ∀ (w : Fin d → E) (M : Matrix (Fin d) (Fin d) ℤ),
      Submodule.span ℤ (Set.range (basisAct w M)) ≤ Submodule.span ℤ (Set.range w) := by
    intro w M
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [basisAct, Int.cast_smul_eq_zsmul]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  refine le_antisymm (hle v _) ?_
  have hinv : basisAct (basisAct v (U : Matrix (Fin d) (Fin d) ℤ))
      ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) = v := by
    rw [basisAct_mul, U.mul_inv, basisAct_one]
  have h2 := hle (basisAct v (U : Matrix (Fin d) (Fin d) ℤ))
    ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ)
  rwa [hinv] at h2

private lemma exists_gl_mulVec_single_zero {d : ℕ} (z : Fin (d + 1) → ℤ) (hz : z ≠ 0) :
    ∃ (V : GL (Fin (d + 1)) ℤ) (c : ℤ),
      c ≠ 0 ∧ (V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z = Pi.single 0 c := by
  suffices h : ∀ (N : ℕ) (z : Fin (d + 1) → ℤ), z ≠ 0 →
      (∑ k : Fin (d + 1), (z k).natAbs) = N →
      ∃ (V : GL (Fin (d + 1)) ℤ) (c : ℤ),
        c ≠ 0 ∧ (V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z = Pi.single 0 c from
    h _ z hz rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro z hz hN
    by_cases hpair : ∃ i j : Fin (d + 1), i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0
    · obtain ⟨i₀, j₀, hij₀, hzi₀, hzj₀⟩ := hpair
      obtain ⟨i, j, hij, hzi, _, hle_abs⟩ :
          ∃ i j : Fin (d + 1), i ≠ j ∧ z i ≠ 0 ∧ z j ≠ 0 ∧ (z i).natAbs ≤ (z j).natAbs := by
        rcases le_total (z i₀).natAbs (z j₀).natAbs with hle | hle
        · exact ⟨i₀, j₀, hij₀, hzi₀, hzj₀, hle⟩
        · exact ⟨j₀, i₀, hij₀.symm, hzj₀, hzi₀, hle⟩
      let s : ℤ := if (0 ≤ z i ∧ 0 ≤ z j) ∨ (z i < 0 ∧ z j < 0) then -1 else 1
      have hdrop_abs : (z j + s * z i).natAbs < (z j).natAbs := by
        have hpos_i : 0 < (z i).natAbs := Int.natAbs_pos.mpr hzi
        dsimp only [s]; split_ifs with hsame <;> omega
      let T : GL (Fin (d + 1)) ℤ := GeneralLinearGroup.transvection j i hij.symm s
      let z' : Fin (d + 1) → ℤ := (T : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z
      have hz'_apply : ∀ k : Fin (d + 1), z' k = if k = j then z j + s * z i else z k := by
        intro k
        change (Matrix.transvection j i s *ᵥ z) k = _
        simp only [Matrix.transvection, Matrix.mulVec, dotProduct, Matrix.add_apply,
          Matrix.one_apply, Matrix.single, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        by_cases hkj : k = j
        · subst hkj
          have hsum_s : (∑ x : Fin (d + 1), (if x = i then s * z x else 0)) = s * z i := by
            simp
          simp only [true_and, ↓reduceIte]
          calc z k + ∑ x : Fin (d + 1), (if i = x then s * z x else 0)
              = z k + ∑ x : Fin (d + 1), (if x = i then s * z x else 0) := by
                congr 1; exact Finset.sum_congr rfl fun x _ ↦ by simp [eq_comm]
            _ = z k + s * z i := by rw [hsum_s]
        · have hj_ne : j ≠ k := Ne.symm hkj
          simp [hkj, hj_ne]
      have hz'_ne : z' ≠ 0 := by
        intro hz'0
        have hi := congrFun hz'0 i
        rw [hz'_apply i] at hi
        split_ifs at hi with hij'
        · exact hij hij'
        · exact hzi hi
      have hsum_lt : (∑ k : Fin (d + 1), (z' k).natAbs) < N := by
        rw [← hN, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have herase : ∑ k ∈ Finset.univ.erase j, (z' k).natAbs =
            ∑ k ∈ Finset.univ.erase j, (z k).natAbs :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkj := Finset.ne_of_mem_erase hk
            rw [hz'_apply k]; simp [hkj]
        have hj_eq : (z' j).natAbs = (z j + s * z i).natAbs := by rw [hz'_apply j]; simp
        rw [herase, hj_eq]
        exact Nat.add_lt_add_right hdrop_abs _
      obtain ⟨V₁, c, hc_ne, hV₁⟩ := ih _ hsum_lt z' hz'_ne rfl
      refine ⟨V₁ * T, c, hc_ne, ?_⟩
      rw [Units.val_mul, ← Matrix.mulVec_mulVec]
      exact hV₁
    · push Not at hpair
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (d + 1), z i₀ ≠ 0 := by
        by_contra! hall; exact hz (funext hall)
      have hother : ∀ k : Fin (d + 1), k ≠ i₀ → z k = 0 :=
        fun k hk ↦ hpair i₀ k hk.symm hi₀
      let S : GL (Fin (d + 1)) ℤ := GeneralLinearGroup.swap ℤ i₀ 0
      refine ⟨S, z i₀, hi₀, ?_⟩
      ext k
      change (Matrix.swap ℤ i₀ 0 *ᵥ z) k = (Pi.single 0 (z i₀) : Fin (d + 1) → ℤ) k
      have hswap_k : (Matrix.swap ℤ i₀ 0 *ᵥ z) k = z (Equiv.swap i₀ 0 k) := by
        simp [Matrix.swap, Matrix.permMatrix_mulVec]
      rw [hswap_k]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : Equiv.swap i₀ 0 k ≠ i₀ := by
          intro h; apply hk0
          have := congrArg (Equiv.swap i₀ 0) h
          simpa using this
        rw [hother _ hne, Pi.single_eq_of_ne hk0]

private lemma exists_shortest_col_zero_gl {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} {v : Fin (d + 1) → E} (hv : LinearIndependent ℝ v) :
    ∃ U₀ : GL (Fin (d + 1)) ℤ,
      let w := basisAct v (U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
      ∀ z : Fin (d + 1) → ℤ, z ≠ 0 → ‖w 0‖ ≤ ‖∑ j : Fin (d + 1), (z j : ℝ) • w j‖ := by
  let T : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] E :=
    { toFun := fun x ↦ ∑ j : Fin (d + 1), x j • v j
      map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    have h := Fintype.linearIndependent_iff.mp hv (fun j ↦ x j) hx
    ext j; exact h j
  obtain ⟨K, _, hanti⟩ := T.exists_antilipschitzWith hker
  have hbound : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), ‖x‖ ≤ (K : ℝ) * ‖T x‖ := fun x ↦ by
    have hd := hanti.le_mul_dist x 0
    simpa [dist_zero_right, map_zero] using hd
  let B : ℤ := ⌈(K : ℝ) * ‖v 0‖⌉
  let box : Finset (Fin (d + 1) → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-B) B
  let cand : Finset (Fin (d + 1) → ℤ) := box.filter fun z ↦ z ≠ 0
  let e₀ : Fin (d + 1) → ℤ := Pi.single 0 1
  have he0_mem : e₀ ∈ cand := by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j ↦ Finset.mem_Icc.mpr ?_, fun h ↦ by simpa [e₀] using congrFun h 0⟩
    let x₀ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun k ↦ (e₀ k : ℝ))
    have hTx₀ : T x₀ = v 0 := by simp [T, x₀, e₀, Pi.single_apply]
    have hj : |(e₀ j : ℝ)| ≤ (B : ℝ) := by
      calc |(e₀ j : ℝ)| = |x₀ j| := rfl
        _ ≤ ‖x₀‖ := abs_coord_le_norm_euclidean x₀ j
        _ ≤ (K : ℝ) * ‖T x₀‖ := hbound x₀
        _ = (K : ℝ) * ‖v 0‖ := by rw [hTx₀]
        _ ≤ (B : ℝ) := Int.le_ceil _
    exact ⟨by exact_mod_cast neg_le_of_abs_le hj, by exact_mod_cast le_of_abs_le hj⟩
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
    Finset.exists_min_image cand (fun z : Fin (d + 1) → ℤ ↦ ‖∑ j, (z j : ℝ) • v j‖) ⟨e₀, he0_mem⟩
  have hz₀_ne : z₀ ≠ 0 := (Finset.mem_filter.mp hz₀_mem).2
  have hz₀_le_v0 : ‖∑ j, (z₀ j : ℝ) • v j‖ ≤ ‖v 0‖ := by
    have h := hz₀_min e₀ he0_mem
    simpa [e₀, Pi.single_apply] using h
  have hz₀_global : ∀ z : Fin (d + 1) → ℤ, z ≠ 0 →
      ‖∑ j, (z₀ j : ℝ) • v j‖ ≤ ‖∑ j : Fin (d + 1), (z j : ℝ) • v j‖ := by
    intro z hz
    by_cases hle : ‖∑ j, (z j : ℝ) • v j‖ ≤ ‖v 0‖
    · refine hz₀_min z (Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hz⟩)
      let xz : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (fun k ↦ (z k : ℝ))
      have hj : |(z j : ℝ)| ≤ (B : ℝ) := by
        calc |(z j : ℝ)| = |xz j| := rfl
          _ ≤ ‖xz‖ := abs_coord_le_norm_euclidean xz j
          _ ≤ (K : ℝ) * ‖T xz‖ := hbound xz
          _ ≤ (K : ℝ) * ‖v 0‖ := mul_le_mul_of_nonneg_left hle (NNReal.coe_nonneg K)
          _ ≤ (B : ℝ) := Int.le_ceil _
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast neg_le_of_abs_le hj,
        by exact_mod_cast le_of_abs_le hj⟩
    · exact hz₀_le_v0.trans (le_of_not_ge hle)
  obtain ⟨V, c, hc_ne, hVz₀⟩ := exists_gl_mulVec_single_zero z₀ hz₀_ne
  let U₀ : GL (Fin (d + 1)) ℤ := V⁻¹
  let w : Fin (d + 1) → E := basisAct v (U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
  let c_vec : Fin (d + 1) → ℤ := Pi.single 0 c
  have hz₀_eq_U₀ : z₀ = (U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ c_vec := by
    change z₀ = ((V⁻¹ : GL (Fin (d + 1)) ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
      Pi.single 0 c
    rw [← hVz₀, Matrix.mulVec_mulVec, V.inv_mul, Matrix.one_mulVec]
  have hz₀_sum : ∑ j, (z₀ j : ℝ) • v j = (c : ℝ) • w 0 := by
    have h := sum_basisAct_eq v (U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) c_vec
    rw [← hz₀_eq_U₀] at h
    rw [← h]; simp [w, c_vec, Pi.single_apply]
  have hw0_le : ‖w 0‖ ≤ ‖∑ j, (z₀ j : ℝ) • v j‖ := by
    rw [hz₀_sum, norm_smul, Real.norm_eq_abs]
    have hc1 : (1 : ℝ) ≤ |(c : ℝ)| := by exact_mod_cast Int.one_le_abs hc_ne
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (norm_nonneg (w 0))
  refine ⟨U₀, fun z hz ↦ hw0_le.trans ?_⟩
  rw [sum_basisAct_eq]
  refine hz₀_global ((U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z) fun hmul ↦ hz ?_
  have : z = (V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
      ((U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, V.mul_inv, Matrix.one_mulVec]
  rw [this, hmul, Matrix.mulVec_zero]

private def liftGLSucc {d : ℕ} (U : GL (Fin d) ℤ) : GL (Fin (d + 1)) ℤ where
  val := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ (U : Matrix (Fin d) (Fin d) ℤ) i' j') j) i
  inv := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ ((U⁻¹ : GL (Fin d) ℤ) : Matrix (Fin d) (Fin d) ℤ) i' j') j) i
  val_inv := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]
    · simp
    · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      have h := congrFun (congrFun U.mul_inv i') j'
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h
  inv_val := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero _).symm]
    · simp
    · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add]
      have h := congrFun (congrFun U.inv_mul i') j'
      simpa [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] using h

private def colZeroReduceGL {d : ℕ} (q : Fin d → ℤ) : GL (Fin (d + 1)) ℤ where
  val := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun j' ↦ -q j') j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ if i' = j' then 1 else 0) j) i
  inv := Matrix.of fun i j ↦
    Fin.cases (Fin.cases 1 (fun j' ↦ q j') j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ if i' = j' then 1 else 0) j) i
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq']
    · simp
    · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j' (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ j') h)]
      simp [Matrix.one_apply, Fin.succ_inj]
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp
    · simp [Matrix.one_apply_ne (Fin.succ_ne_zero _).symm, Finset.sum_ite_eq']
    · simp
    · simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, zero_add, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single j' (fun x _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ j') h)]
      simp [Matrix.one_apply, Fin.succ_inj]

private lemma gsoVec_ortho_of_forall_ortho {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {d : ℕ} (b' : Fin d → E) (w₀ : E)
    (hortho : ∀ i : Fin d, inner ℝ (b' i) w₀ = 0) :
    ∀ i : Fin d, inner ℝ (ZLattice.gsoVec b' i) w₀ = 0 := by
  suffices h : ∀ (n : ℕ) (hn : n < d), inner ℝ (ZLattice.gsoVec b' ⟨n, hn⟩) w₀ = 0 from
    fun i ↦ h i.1 i.2
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [ZLattice.gsoVec_eq_sub_sum, inner_sub_left, hortho ⟨n, hn⟩, sum_inner]
    have hsum : ∑ j ∈ Finset.Iio (⟨n, hn⟩ : Fin d),
        inner ℝ (ZLattice.gsoMu b' ⟨n, hn⟩ j • ZLattice.gsoVec b' j) w₀ = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [inner_smul_left, ih j.1 (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) j.2, mul_zero]
    rw [hsum, sub_zero]

/-- **Unconditional Real-Lattice LLL / HKZ Basis Existence.**
Every $\mathbb{R}$-linearly independent family $v : \mathrm{Fin}\; d \to E$ in a real inner product
space $E$ admits a unimodular integer transformation $U \in \mathrm{GL}_d(\mathbb{Z})$ whose
transformed basis $b_j = \sum_l U_{lj} v_l$ preserves the $\mathbb{Z}$-span, remains
$\mathbb{R}$-linearly independent, and is $\delta$-Lovász-reduced for every $\delta \le 1$ (hence
in particular $(3/4)$-Lovász-reduced and Siegel-reduced). -/
theorem exists_gl_isLovaszReduced_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {d : ℕ} {v : Fin d → E} (hv : LinearIndependent ℝ v) :
    ∃ U : GL (Fin d) ℤ,
      let b : Fin d → E := fun j ↦ ∑ l : Fin d, ((U : Matrix (Fin d) (Fin d) ℤ) l j : ℝ) • v l
      LinearIndependent ℝ b ∧
      Submodule.span ℤ (Set.range b) = Submodule.span ℤ (Set.range v) ∧
      ∀ δ : ℝ, δ ≤ 1 → ZLattice.IsLovaszReduced δ b := by
  induction d with
  | zero =>
    refine ⟨1, ?_, ?_, fun δ _ ↦ ?_⟩
    · change LinearIndependent ℝ (basisAct v 1)
      rw [basisAct_one]; exact hv
    · change Submodule.span ℤ (Set.range (basisAct v 1)) = _
      rw [basisAct_one]
    · rw [ZLattice.isLovaszReduced_iff, ZLattice.isSizeReduced_iff]
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨U₀, hw0_min⟩ := exists_shortest_col_zero_gl hv
    let w : Fin (d + 1) → E := basisAct v (U₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    have hw_li : LinearIndependent ℝ w := linearIndependent_basisAct hv U₀
    have hw0_ne : w 0 ≠ 0 := hw_li.ne_zero 0
    have hw0_norm_pos : 0 < ‖w 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0_ne)
    let μ₀ : E → ℝ := fun x ↦ inner ℝ x (w 0) / ‖w 0‖ ^ 2
    let w' : Fin d → E := fun i ↦ w i.succ - μ₀ (w i.succ) • w 0
    have hw'_ortho : ∀ i : Fin d, inner ℝ (w' i) (w 0) = 0 := fun i ↦ by
      simp only [w', μ₀, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hw0_norm_pos.ne', sub_self]
    have hw'_li : LinearIndependent ℝ w' := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hexp : ((-∑ i : Fin d, c i * μ₀ (w i.succ)) • w 0 +
          ∑ i : Fin d, c i • w i.succ) = 0 := by
        rw [← hc]
        simp only [w', smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, neg_smul]
        abel
      let c_ext : Fin (d + 1) → ℝ := Fin.cases (-∑ i : Fin d, c i * μ₀ (w i.succ)) c
      have hsum : ∑ j : Fin (d + 1), c_ext j • w j = 0 := by
        rw [Fin.sum_univ_succ]; simpa [c_ext] using hexp
      intro i
      exact Fintype.linearIndependent_iff.mp hw_li c_ext hsum i.succ
    obtain ⟨U₁, _, _, hb'_lov⟩ := ih hw'_li
    let b' : Fin d → E := basisAct w' (U₁ : Matrix (Fin d) (Fin d) ℤ)
    have hb'_lov1 : ZLattice.IsLovaszReduced 1 b' := hb'_lov 1 le_rfl
    obtain ⟨hb'_size, hb'_adj⟩ := (ZLattice.isLovaszReduced_iff 1 b').mp hb'_lov1
    have hb'_size_apply := (ZLattice.isSizeReduced_iff b').mp hb'_size
    let U₁_lift : GL (Fin (d + 1)) ℤ := liftGLSucc U₁
    let c_coeff : Fin d → ℝ := fun i ↦
      ∑ l : Fin d, ((U₁ : Matrix (Fin d) (Fin d) ℤ) l i : ℝ) * μ₀ (w l.succ)
    let q : Fin d → ℤ := fun i ↦ round (c_coeff i)
    let U₂ : GL (Fin (d + 1)) ℤ := colZeroReduceGL q
    let U : GL (Fin (d + 1)) ℤ := U₀ * U₁_lift * U₂
    let b : Fin (d + 1) → E := basisAct v (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
    have hb_eq_act : b = basisAct (basisAct w (U₁_lift : Matrix _ _ ℤ)) (U₂ : Matrix _ _ ℤ) := by
      simp [b, w, U, Units.val_mul, basisAct_mul]
    have hu_zero : basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) 0 = w 0 := by
      rw [basisAct, Fin.sum_univ_succ]
      change ((1 : ℤ) : ℝ) • w 0 + ∑ x : Fin d, ((0 : ℤ) : ℝ) • w x.succ = w 0
      simp
    have hu_succ : ∀ i : Fin d,
        basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i.succ =
          b' i + c_coeff i • w 0 := fun i ↦ by
      rw [basisAct, Fin.sum_univ_succ]
      change ((0 : ℤ) : ℝ) • w 0 +
        ∑ x : Fin d, ((U₁ : Matrix (Fin d) (Fin d) ℤ) x i : ℝ) • w x.succ = _
      simp only [Int.cast_zero, zero_smul, zero_add, b', basisAct, w', c_coeff, smul_sub,
        smul_smul, Finset.sum_sub_distrib, Finset.sum_smul]
      abel
    have hb_zero : b 0 = w 0 := by
      rw [hb_eq_act, basisAct, Fin.sum_univ_succ]
      change ((1 : ℤ) : ℝ) • basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) 0 +
        ∑ x : Fin d, ((0 : ℤ) : ℝ) •
          basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) x.succ = w 0
      simp [hu_zero]
    have hb_succ : ∀ i : Fin d, b i.succ = b' i + (c_coeff i - (q i : ℝ)) • w 0 := fun i ↦ by
      rw [hb_eq_act, basisAct, Fin.sum_univ_succ]
      have h0i : (U₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) 0 i.succ = -q i := rfl
      have hii : (U₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i.succ i.succ = 1 := by
        simp [U₂, colZeroReduceGL]
      have hsum_tail : ∑ x : Fin d,
          ((U₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) x.succ i.succ : ℝ) •
            basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) x.succ =
          basisAct w (U₁_lift : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i.succ := by
        rw [Finset.sum_eq_single i]
        · rw [hii, Int.cast_one, one_smul]
        · intro x _ hxi
          have hxi0 : (U₂ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) x.succ i.succ = 0 := by
            simp [U₂, colZeroReduceGL, hxi]
          rw [hxi0, Int.cast_zero, zero_smul]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h0i, hsum_tail, hu_zero, hu_succ i, Int.cast_neg, sub_smul, neg_smul]
      abel
    have hb'_ortho : ∀ i : Fin d, inner ℝ (b' i) (w 0) = 0 := fun i ↦ by
      simp only [b', basisAct, sum_inner, inner_smul_left, RCLike.conj_to_real, hw'_ortho,
        mul_zero, Finset.sum_const_zero]
    have hgso_b'_ortho : ∀ i : Fin d, inner ℝ (ZLattice.gsoVec b' i) (w 0) = 0 :=
      gsoVec_ortho_of_forall_ortho b' (w 0) hb'_ortho
    have hgso_zero : ZLattice.gsoVec b 0 = w 0 := by
      rw [show (0 : Fin (d + 1)) = ⟨0, Nat.succ_pos d⟩ from rfl,
        ZLattice.gsoVec_zero (Nat.succ_pos d)]; exact hb_zero
    have hmu_zero : ∀ i : Fin d, ZLattice.gsoMu b i.succ 0 = c_coeff i - (q i : ℝ) := fun i ↦ by
      rw [ZLattice.gsoMu_def, hgso_zero, hb_succ i, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hb'_ortho i, zero_add, real_inner_self_eq_norm_sq,
        mul_div_cancel_right₀ _ hw0_norm_pos.ne']
    have hgso_succ : ∀ i : Fin d, ZLattice.gsoVec b i.succ = ZLattice.gsoVec b' i := by
      suffices h : ∀ (n : ℕ) (hn : n < d),
          ZLattice.gsoVec b (⟨n, hn⟩ : Fin d).succ = ZLattice.gsoVec b' ⟨n, hn⟩ from
        fun i ↦ h i.1 i.2
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih_n =>
        intro hn
        let i : Fin d := ⟨n, hn⟩
        have hIio : Finset.Iio i.succ =
            insert 0 ((Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective d⟩) := by
          ext j; simp only [Finset.mem_Iio, Finset.mem_insert, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          refine Fin.cases ?_ (fun j' ↦ ?_) j
          · simp [Fin.succ_pos]
          · simp [Fin.succ_ne_zero, Fin.succ_lt_succ_iff]
        have hnotmem : (0 : Fin (d + 1)) ∉
            (Finset.Iio i).map ⟨Fin.succ, Fin.succ_injective d⟩ := by
          simp [Fin.succ_ne_zero]
        rw [ZLattice.gsoVec_eq_sub_sum b i.succ, hIio, Finset.sum_insert hnotmem,
          Finset.sum_map, Function.Embedding.coeFn_mk, hmu_zero i, hgso_zero, hb_succ i]
        have hsum_eq : ∑ r ∈ Finset.Iio i,
            ZLattice.gsoMu b i.succ r.succ • ZLattice.gsoVec b r.succ =
            ∑ r ∈ Finset.Iio i, ZLattice.gsoMu b' i r • ZLattice.gsoVec b' r :=
          Finset.sum_congr rfl fun r hr ↦ by
            have hr_lt : r.1 < n := Fin.lt_def.mp (Finset.mem_Iio.mp hr)
            have hgso_r : ZLattice.gsoVec b r.succ = ZLattice.gsoVec b' r := ih_n r.1 hr_lt r.2
            have hmu_r : ZLattice.gsoMu b i.succ r.succ = ZLattice.gsoMu b' i r := by
              rw [ZLattice.gsoMu_def, ZLattice.gsoMu_def, hgso_r, hb_succ i, inner_add_left,
                inner_smul_left, RCLike.conj_to_real, real_inner_comm (ZLattice.gsoVec b' r) (w 0),
                hgso_b'_ortho r, mul_zero, add_zero]
            rw [hgso_r, hmu_r]
        rw [hsum_eq, ZLattice.gsoVec_eq_sub_sum b' i]
        abel
    have hmu_succ : ∀ i r : Fin d, ZLattice.gsoMu b i.succ r.succ = ZLattice.gsoMu b' i r :=
      fun i r ↦ by
        rw [ZLattice.gsoMu_def, ZLattice.gsoMu_def, hgso_succ r, hb_succ i, inner_add_left,
          inner_smul_left, RCLike.conj_to_real, real_inner_comm (ZLattice.gsoVec b' r) (w 0),
          hgso_b'_ortho r, mul_zero, add_zero]
    refine ⟨U, linearIndependent_basisAct hv U, span_int_basisAct v U, fun δ hδ ↦ ?_⟩
    change ZLattice.IsLovaszReduced δ b
    rw [ZLattice.isLovaszReduced_iff, ZLattice.isSizeReduced_iff]
    refine ⟨fun k j hjk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · exact absurd hjk (Fin.not_lt_zero j)
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
        · rw [hmu_zero k']
          exact abs_sub_round (c_coeff k')
        · rw [hmu_succ k' j']
          exact hb'_size_apply k' j' (Fin.succ_lt_succ_iff.mp hjk)
    · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
      · have hd_pos : 0 < d := by dsimp at hk; omega
        let j₀ : Fin d := ⟨0, hd_pos⟩
        have hsucc_eq : (⟨(0 : Fin (d + 1)).1 + 1, hk⟩ : Fin (d + 1)) = j₀.succ := rfl
        rw [hsucc_eq, hgso_zero]
        have hb1_in_w : ∃ z₁ : Fin (d + 1) → ℤ, z₁ ≠ 0 ∧
            b j₀.succ = ∑ j, (z₁ j : ℝ) • w j := by
          let U_tail : GL (Fin (d + 1)) ℤ := U₁_lift * U₂
          let e₁ : Fin (d + 1) → ℤ := Pi.single j₀.succ 1
          refine ⟨(U_tail : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ e₁, ?_, ?_⟩
          · intro hzero
            have h1 : e₁ = ((U_tail⁻¹ : GL (Fin (d + 1)) ℤ) :
                Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ
                ((U_tail : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) *ᵥ e₁) := by
              rw [Matrix.mulVec_mulVec, U_tail.inv_mul, Matrix.one_mulVec]
            rw [hzero, Matrix.mulVec_zero] at h1
            simpa [e₁] using congrFun h1 j₀.succ
          · have hact : b = basisAct w (U_tail : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) := by
              simp [b, w, U, U_tail, mul_assoc, Units.val_mul, basisAct_mul]
            rw [← sum_basisAct_eq, ← hact]
            simp [e₁, Pi.single_apply]
        obtain ⟨z₁, hz₁_ne, hb1_eq⟩ := hb1_in_w
        have hmin1 : ‖w 0‖ ≤ ‖b j₀.succ‖ := by rw [hb1_eq]; exact hw0_min z₁ hz₁_ne
        have hsq1 : ‖w 0‖ ^ 2 ≤ ‖b j₀.succ‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hmin1 2
        have hpyth : ‖b j₀.succ‖ ^ 2 =
            ‖ZLattice.gsoVec b j₀.succ‖ ^ 2 +
              ZLattice.gsoMu b j₀.succ 0 ^ 2 * ‖w 0‖ ^ 2 := by
          have hdecomp := ZLattice.eq_gsoVec_add_sum b j₀.succ
          have hIio0 : Finset.Iio j₀.succ = {0} := by
            ext r; simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.ext_iff, j₀]
            change r.1 < 1 ↔ r.1 = 0; omega
          rw [hIio0, Finset.sum_singleton, hgso_zero] at hdecomp
          rw [hdecomp, norm_add_sq_real, inner_smul_right, ← hgso_zero,
            ZLattice.gsoVec_orthogonal b (Fin.succ_ne_zero j₀), mul_zero, mul_zero, add_zero,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hδ_le : (δ - ZLattice.gsoMu b j₀.succ 0 ^ 2) * ‖w 0‖ ^ 2 ≤
            (1 - ZLattice.gsoMu b j₀.succ 0 ^ 2) * ‖w 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        linarith
      · have hk'_lt : k'.1 + 1 < d := by dsimp at hk; omega
        let k'_next : Fin d := ⟨k'.1 + 1, hk'_lt⟩
        have hnext_eq : (⟨(k'.succ : Fin (d + 1)).1 + 1, hk⟩ : Fin (d + 1)) = k'_next.succ := rfl
        rw [hnext_eq, hgso_succ k', hgso_succ k'_next, hmu_succ k'_next k']
        have hadj := hb'_adj k' hk'_lt
        exact (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans hadj

end RealLLL

/-! ### 2. Approximation Lattice $\mathcal{L}(H)$ and Linear-Form Bound Reduction -/

section LatticeReduction

/-- Approximation lattice generator matrix $\mathcal{L}(H) \in M_{(2m+3) \times (2m+1)}(\mathbb{R})$
whose top $(2m+1) \times (2m+1)$ block is the identity matrix and whose bottom two rows contain $H$
times the real and imaginary parts of $\omega_0, \dots, \omega_{m-1}$,
$\alpha_i \omega_0, \dots, \alpha_i \omega_{m-1}$, and $\lambda_i$. -/
def inhomThueLatticeMatrix {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ) :
    Matrix (Fin (2 * m + 3)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun r c ↦
    if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
    else if r.1 = 2 * m + 1 then
      if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).re
      else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).re
      else H * lam_i.re
    else
      if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).im
      else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).im
      else H * lam_i.im

/-- Definitional unfolding of `inhomThueLatticeMatrix`. -/
theorem inhomThueLatticeMatrix_def {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ) :
    inhomThueLatticeMatrix ω_c α_i lam_i H = Matrix.of fun r c ↦
      if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
      else if r.1 = 2 * m + 1 then
        if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).re
        else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).re
        else H * lam_i.re
      else
        if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).im
        else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).im
        else H * lam_i.im := by rfl

/-- Entrywise evaluation of `inhomThueLatticeMatrix`. -/
@[simp, grind =]
theorem inhomThueLatticeMatrix_apply {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ)
    (r : Fin (2 * m + 3)) (c : Fin (2 * m + 1)) :
    inhomThueLatticeMatrix ω_c α_i lam_i H r c =
      if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
      else if r.1 = 2 * m + 1 then
        if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).re
        else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).re
        else H * lam_i.re
      else
        if hc1 : c.1 < m then H * (ω_c ⟨c.1, hc1⟩).im
        else if hc2 : c.1 < 2 * m then H * (α_i * ω_c ⟨c.1 - m, by omega⟩).im
        else H * lam_i.im := by rfl

/-- Totally real approximation lattice generator matrix in $M_{(2m+2) \times (2m+1)}(\mathbb{R})$,
omitting the imaginary-part row when all basis elements, roots, and shifts are real. -/
def totallyRealThueLatticeMatrix {m : ℕ} (ω_r : Fin m → ℝ) (α_i lam_i H : ℝ) :
    Matrix (Fin (2 * m + 2)) (Fin (2 * m + 1)) ℝ :=
  Matrix.of fun r c ↦
    if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
    else if hc1 : c.1 < m then H * ω_r ⟨c.1, hc1⟩
    else if hc2 : c.1 < 2 * m then H * (α_i * ω_r ⟨c.1 - m, by omega⟩)
    else H * lam_i

/-- Definitional unfolding of `totallyRealThueLatticeMatrix`. -/
theorem totallyRealThueLatticeMatrix_def {m : ℕ} (ω_r : Fin m → ℝ) (α_i lam_i H : ℝ) :
    totallyRealThueLatticeMatrix ω_r α_i lam_i H = Matrix.of fun r c ↦
      if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
      else if hc1 : c.1 < m then H * ω_r ⟨c.1, hc1⟩
      else if hc2 : c.1 < 2 * m then H * (α_i * ω_r ⟨c.1 - m, by omega⟩)
      else H * lam_i := by rfl

/-- Entrywise evaluation of `totallyRealThueLatticeMatrix`. -/
@[simp, grind =]
theorem totallyRealThueLatticeMatrix_apply {m : ℕ} (ω_r : Fin m → ℝ) (α_i lam_i H : ℝ)
    (r : Fin (2 * m + 2)) (c : Fin (2 * m + 1)) :
    totallyRealThueLatticeMatrix ω_r α_i lam_i H r c =
      if _ : r.1 < 2 * m + 1 then if r.1 = c.1 then 1 else 0
      else if hc1 : c.1 < m then H * ω_r ⟨c.1, hc1⟩
      else if hc2 : c.1 < 2 * m then H * (α_i * ω_r ⟨c.1 - m, by omega⟩)
      else H * lam_i := by rfl

/-- The columns of `inhomThueLatticeMatrix` are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_inhomThueLatticeCols {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ) :
    LinearIndependent ℝ (realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m + 3)) ↦ v ⟨j.1, by omega⟩) ha
  change _ = (0 : ℝ) at hj
  have hsum : (∑ c : Fin (2 * m + 1),
      (a c • realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H) c) ⟨j.1, by omega⟩) = a j := by
    change (∑ c : Fin (2 * m + 1),
      a c * inhomThueLatticeMatrix ω_c α_i lam_i H ⟨j.1, by omega⟩ c) = a j
    rw [Finset.sum_eq_single j]
    · simp [j.2]
    · intro c _ hcj; simp [j.2, Fin.val_ne_of_ne hcj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have happ : (∑ c : Fin (2 * m + 1),
      a c • realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H) c) ⟨j.1, by omega⟩ =
      ∑ c : Fin (2 * m + 1),
        (a c • realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H) c) ⟨j.1, by omega⟩ := by
    simp
  rwa [happ, hsum] at hj

/-- The columns of `totallyRealThueLatticeMatrix` are $\mathbb{R}$-linearly independent. -/
theorem linearIndependent_totallyRealThueLatticeCols {m : ℕ} (ω_r : Fin m → ℝ) (α_i lam_i H : ℝ) :
    LinearIndependent ℝ (realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * m + 2)) ↦ v ⟨j.1, by omega⟩) ha
  change _ = (0 : ℝ) at hj
  have hsum : (∑ c : Fin (2 * m + 1),
      (a c • realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H) c) ⟨j.1, by omega⟩) =
      a j := by
    change (∑ c : Fin (2 * m + 1),
      a c * totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨j.1, by omega⟩ c) = a j
    rw [Finset.sum_eq_single j]
    · simp [j.2]
    · intro c _ hcj; simp [j.2, Fin.val_ne_of_ne hcj.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  have happ : (∑ c : Fin (2 * m + 1),
      a c • realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H) c) ⟨j.1, by omega⟩ =
      ∑ c : Fin (2 * m + 1),
        (a c • realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H) c) ⟨j.1, by omega⟩ := by
    simp
  rwa [happ, hsum] at hj

/-- Integer coefficient vector $(x_0, \dots, x_{m-1}, -y_0, \dots, -y_{m-1}, 1) \in
\mathbb{Z}^{2m+1}$ encoding a coordinate pair $(x, y) \in \mathbb{Z}^m \times \mathbb{Z}^m$. -/
def inhomThueSolCoeffs {m : ℕ} (x y : Fin m → ℤ) : Fin (2 * m + 1) → ℤ :=
  fun c ↦
    if hc1 : c.1 < m then x ⟨c.1, hc1⟩
    else if hc2 : c.1 < 2 * m then -y ⟨c.1 - m, by omega⟩
    else 1

/-- Definitional unfolding of `inhomThueSolCoeffs`. -/
theorem inhomThueSolCoeffs_def {m : ℕ} (x y : Fin m → ℤ) :
    inhomThueSolCoeffs x y = fun c ↦
      if hc1 : c.1 < m then x ⟨c.1, hc1⟩
      else if hc2 : c.1 < 2 * m then -y ⟨c.1 - m, by omega⟩
      else 1 := by rfl

/-- Coordinate evaluation of `inhomThueSolCoeffs`. -/
@[simp, grind =]
theorem inhomThueSolCoeffs_apply {m : ℕ} (x y : Fin m → ℤ) (c : Fin (2 * m + 1)) :
    inhomThueSolCoeffs x y c =
      if hc1 : c.1 < m then x ⟨c.1, hc1⟩
      else if hc2 : c.1 < 2 * m then -y ⟨c.1 - m, by omega⟩
      else 1 := by rfl

/-- `inhomThueSolCoeffs x y` is always nonzero since its $(2m)$-th coordinate is $1$. -/
theorem inhomThueSolCoeffs_ne_zero {m : ℕ} (x y : Fin m → ℤ) :
    inhomThueSolCoeffs x y ≠ 0 := by
  intro h
  have hlast := congrFun h ⟨2 * m, by omega⟩
  have h1 : ¬ 2 * m < m := by omega
  simp [h1] at hlast

private lemma sum_fin_two_mul_add_one {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * m + 1) → M) :
    ∑ c : Fin (2 * m + 1), f c =
      (∑ j : Fin m, f ⟨j.1, by omega⟩) + (∑ j : Fin m, f ⟨m + j.1, by omega⟩) +
        f ⟨2 * m, by omega⟩ := by
  let eqv : Fin ((m + m) + 1) ≃ Fin (2 * m + 1) := finCongr (by omega)
  rw [← Equiv.sum_comp eqv f, Fin.sum_univ_castSucc, Fin.sum_univ_add]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
      (Finset.sum_congr rfl fun _ _ ↦ rfl))
    (congrArg f (Fin.ext (by simp [eqv])))

private lemma sum_fin_two_mul_add_two {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * m + 2) → M) :
    ∑ r : Fin (2 * m + 2), f r =
      (∑ c : Fin (2 * m + 1), f ⟨c.1, by omega⟩) + f ⟨2 * m + 1, by omega⟩ := by
  let eqv : Fin ((2 * m + 1) + 1) ≃ Fin (2 * m + 2) := finCongr (by omega)
  rw [← Equiv.sum_comp eqv f, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
    (congrArg f (Fin.ext (by simp [eqv])))

private lemma sum_fin_two_mul_add_three {m : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin (2 * m + 3) → M) :
    ∑ r : Fin (2 * m + 3), f r =
      (∑ c : Fin (2 * m + 1), f ⟨c.1, by omega⟩) +
        f ⟨2 * m + 1, by omega⟩ + f ⟨2 * m + 2, by omega⟩ := by
  let eqv : Fin (((2 * m + 1) + 1) + 1) ≃ Fin (2 * m + 3) := finCongr (by omega)
  rw [← Equiv.sum_comp eqv f, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ rfl)
      (congrArg f (Fin.ext (by simp [eqv]))))
    (congrArg f (Fin.ext (by simp [eqv])))

private lemma sum_inhomThueSolCoeffs_sq {m : ℕ} (x y : Fin m → ℤ) :
    (∑ c : Fin (2 * m + 1), (inhomThueSolCoeffs x y c : ℝ) ^ 2) =
      (∑ j : Fin m, (x j : ℝ) ^ 2) + (∑ j : Fin m, (y j : ℝ) ^ 2) + 1 := by
  rw [sum_fin_two_mul_add_one]
  have hnm : ¬ 2 * m < m := by omega
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 : ¬ m + j.1 < m := by omega
      have h2 : m + j.1 < 2 * m := by omega
      simp [h1, h2]
  · simp [hnm]

/-- Exact squared Euclidean norm of the lattice vector generated by `inhomThueSolCoeffs x y` in
`inhomThueLatticeMatrix`. -/
theorem norm_sq_inhomThueSolVec {m : ℕ} (ω_c : Fin m → ℂ) (α_i lam_i : ℂ) (H : ℝ)
    (x y : Fin m → ℤ) :
    ‖∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) •
        realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H) j‖ ^ 2 =
      (∑ j : Fin m, (x j : ℝ) ^ 2) + (∑ j : Fin m, (y j : ℝ) ^ 2) + 1 +
        H ^ 2 * ‖(∑ j : Fin m, (x j : ℂ) * ω_c j) -
          α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i‖ ^ 2 := by
  rw [norm_sq_sum_realColVec, sum_fin_two_mul_add_three]
  have htop : ∀ c : Fin (2 * m + 1),
      (∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨c.1, by omega⟩ j) =
        (inhomThueSolCoeffs x y c : ℝ) := fun c ↦ by
    rw [Finset.sum_eq_single c]
    · simp [c.2]
    · intro j _ hjc
      have hne : c.1 ≠ j.1 := Fin.val_ne_of_ne hjc.symm
      simp [c.2, hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [htop]
  rw [sum_inhomThueSolCoeffs_sq]
  set β : ℂ := (∑ j : Fin m, (x j : ℂ) * ω_c j) - α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i
  have hnm : ¬ 2 * m < m := by omega
  have hre : (∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) *
      inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 1, by omega⟩ j) = H * β.re := by
    rw [sum_fin_two_mul_add_one]
    have hs1 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨j.1, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨j.1, by omega⟩) =
        ∑ j : Fin m, H * ((x j : ℝ) * (ω_c j).re) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2]; ring
    have hs2 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨m + j.1, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨m + j.1, by omega⟩) =
        ∑ j : Fin m, -(H * ((y j : ℝ) * (α_i * ω_c j).re)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have h1 : ¬ m + j.1 < m := by omega
        have h2 : m + j.1 < 2 * m := by omega
        simp [h1, h2]; ring
    have hs3 : (inhomThueSolCoeffs x y ⟨2 * m, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ =
        H * lam_i.re := by simp [hnm]
    rw [hs1, hs2, hs3, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hβ_re : β.re = (∑ j : Fin m, (x j : ℝ) * (ω_c j).re) -
        (∑ j : Fin m, (y j : ℝ) * (α_i * ω_c j).re) + lam_i.re := by
      simp only [β, Finset.mul_sum, Complex.add_re, Complex.sub_re, Complex.re_sum]
      congr 2
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_re]; ring
    rw [hβ_re]; ring
  have him : (∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) *
      inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 2, by omega⟩ j) = H * β.im := by
    rw [sum_fin_two_mul_add_one]
    have hs1 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨j.1, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 2, by omega⟩ ⟨j.1, by omega⟩) =
        ∑ j : Fin m, H * ((x j : ℝ) * (ω_c j).im) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2]; ring
    have hs2 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨m + j.1, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 2, by omega⟩ ⟨m + j.1, by omega⟩) =
        ∑ j : Fin m, -(H * ((y j : ℝ) * (α_i * ω_c j).im)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have h1 : ¬ m + j.1 < m := by omega
        have h2 : m + j.1 < 2 * m := by omega
        simp [h1, h2]; ring
    have hs3 : (inhomThueSolCoeffs x y ⟨2 * m, by omega⟩ : ℝ) *
        inhomThueLatticeMatrix ω_c α_i lam_i H ⟨2 * m + 2, by omega⟩ ⟨2 * m, by omega⟩ =
        H * lam_i.im := by simp [hnm]
    rw [hs1, hs2, hs3, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hβ_im : β.im = (∑ j : Fin m, (x j : ℝ) * (ω_c j).im) -
        (∑ j : Fin m, (y j : ℝ) * (α_i * ω_c j).im) + lam_i.im := by
      simp only [β, Finset.mul_sum, Complex.add_im, Complex.sub_im, Complex.im_sum]
      congr 2
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im]
      · exact Finset.sum_congr rfl fun j _ ↦ by simp [Complex.mul_im]; ring
    rw [hβ_im]; ring
  rw [hre, him, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Exact squared Euclidean norm of the lattice vector generated by `inhomThueSolCoeffs x y` in
`totallyRealThueLatticeMatrix`. -/
theorem norm_sq_totallyRealThueSolVec {m : ℕ} (ω_r : Fin m → ℝ) (α_i lam_i H : ℝ)
    (x y : Fin m → ℤ) :
    ‖∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) •
        realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H) j‖ ^ 2 =
      (∑ j : Fin m, (x j : ℝ) ^ 2) + (∑ j : Fin m, (y j : ℝ) ^ 2) + 1 +
        H ^ 2 * ((∑ j : Fin m, (x j : ℝ) * ω_r j) -
          α_i * (∑ j : Fin m, (y j : ℝ) * ω_r j) + lam_i) ^ 2 := by
  rw [norm_sq_sum_realColVec, sum_fin_two_mul_add_two]
  have htop : ∀ c : Fin (2 * m + 1),
      (∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) *
        totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨c.1, by omega⟩ j) =
        (inhomThueSolCoeffs x y c : ℝ) := fun c ↦ by
    rw [Finset.sum_eq_single c]
    · simp [c.2]
    · intro j _ hjc
      have hne : c.1 ≠ j.1 := Fin.val_ne_of_ne hjc.symm
      simp [c.2, hne]
    · intro h; exact absurd (Finset.mem_univ c) h
  simp_rw [htop]
  rw [sum_inhomThueSolCoeffs_sq]
  have hnm : ¬ 2 * m < m := by omega
  have hlast : (∑ j : Fin (2 * m + 1), (inhomThueSolCoeffs x y j : ℝ) *
      totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨2 * m + 1, by omega⟩ j) =
      H * ((∑ j : Fin m, (x j : ℝ) * ω_r j) -
        α_i * (∑ j : Fin m, (y j : ℝ) * ω_r j) + lam_i) := by
    rw [sum_fin_two_mul_add_one]
    have hs1 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨j.1, by omega⟩ : ℝ) *
        totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨j.1, by omega⟩) =
        ∑ j : Fin m, H * ((x j : ℝ) * ω_r j) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [j.2]; ring
    have hs2 : (∑ j : Fin m, (inhomThueSolCoeffs x y ⟨m + j.1, by omega⟩ : ℝ) *
        totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨m + j.1, by omega⟩) =
        ∑ j : Fin m, -(H * α_i * ((y j : ℝ) * ω_r j)) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have h1 : ¬ m + j.1 < m := by omega
        have h2 : m + j.1 < 2 * m := by omega
        simp [h1, h2]; ring
    have hs3 : (inhomThueSolCoeffs x y ⟨2 * m, by omega⟩ : ℝ) *
        totallyRealThueLatticeMatrix ω_r α_i lam_i H ⟨2 * m + 1, by omega⟩ ⟨2 * m, by omega⟩ =
        H * lam_i := by simp [hnm]
    rw [hs1, hs2, hs3, ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
  rw [hlast]; ring

private lemma siegel_solVec_norm_sq_ge {r m : ℕ} {B : Matrix (Fin r) (Fin (2 * m + 1)) ℝ}
    (hli : LinearIndependent ℝ (realColVec B)) {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsSiegelReduced
      (realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖)
    (x y : Fin m → ℤ) :
    (2 * (m : ℝ) + 1) * A0 ^ 2 ≤
      ‖∑ l : Fin (2 * m + 1), (inhomThueSolCoeffs x y l : ℝ) • realColVec B l‖ ^ 2 := by
  let b := realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)
  have hb_act : b = basisAct (realColVec B) (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) := by
    ext j a; simp [b, basisAct, realColVec_mul_intCast]
  have hb_li : LinearIndependent ℝ b := by rw [hb_act]; exact linearIndependent_basisAct hli U
  let z : Fin (2 * m + 1) → ℤ :=
    ((U⁻¹ : GL (Fin (2 * m + 1)) ℤ) : Matrix _ _ ℤ) *ᵥ inhomThueSolCoeffs x y
  have hz_mul : (U : Matrix _ _ ℤ) *ᵥ z = inhomThueSolCoeffs x y := by
    simp [z, Matrix.mulVec_mulVec]
  have hz_ne : z ≠ 0 := fun hz0 ↦
    inhomThueSolCoeffs_ne_zero x y (by rw [← hz_mul, hz0, mulVec_zero])
  have hsvp := hred.first_norm_sq_le hb_li (Nat.succ_pos (2 * m)) hz_ne
  have hl_eq : (∑ j : Fin (2 * m + 1), (z j : ℝ) • b j) =
      ∑ l : Fin (2 * m + 1), (inhomThueSolCoeffs x y l : ℝ) • realColVec B l := by
    rw [hb_act, sum_basisAct_eq, hz_mul]
  rw [show (⟨0, Nat.succ_pos (2 * m)⟩ : Fin (2 * m + 1)) = 0 from rfl,
    Nat.add_sub_cancel, hl_eq] at hsvp
  have hb0_sq : ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) * A0 ^ 2 ≤ ‖b 0‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hb0 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hpow
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hb0_sq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  nlinarith

private lemma sum_coords_sq_le {m : ℕ} {x y : Fin m → ℤ} {A0 : ℝ} (hA_up : coordBound x y ≤ A0) :
    (∑ j : Fin m, (x j : ℝ) ^ 2) + (∑ j : Fin m, (y j : ℝ) ^ 2) ≤ 2 * (m : ℝ) * A0 ^ 2 := by
  have hx : ∑ j : Fin m, (x j : ℝ) ^ 2 ≤ (m : ℝ) * A0 ^ 2 := by
    calc ∑ j : Fin m, (x j : ℝ) ^ 2 ≤ ∑ _j : Fin m, A0 ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj := (abs_left_le_coordBound x y j).trans hA_up
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = (m : ℝ) * A0 ^ 2 := by simp
  have hy : ∑ j : Fin m, (y j : ℝ) ^ 2 ≤ (m : ℝ) * A0 ^ 2 := by
    calc ∑ j : Fin m, (y j : ℝ) ^ 2 ≤ ∑ _j : Fin m, A0 ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ by
            have hj := (abs_right_le_coordBound x y j).trans hA_up
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hj 2
      _ = (m : ℝ) * A0 ^ 2 := by simp
  linarith

private lemma lovasz_first_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : 1 ≤ m) {b : Fin (2 * m + 1) → E} (hb : LinearIndependent ℝ b)
    (hred : ZLattice.IsLovaszReduced (3 / 4) b) {z : Fin (2 * m + 1) → ℤ} (hz : z ≠ 0) :
    (3 / 2 : ℝ) * ‖b 0‖ ^ 2 ≤
      (2 : ℝ) ^ (2 * m) * ‖∑ j : Fin (2 * m + 1), (z j : ℝ) • b j‖ ^ 2 := by
  have hsieg := hred.isSiegelReduced le_rfl
  have hpow : ∀ (k : ℕ) (hk : k < 2 * m + 1),
      ‖ZLattice.gsoVec b 0‖ ^ 2 ≤ (2 : ℝ) ^ k * ‖ZLattice.gsoVec b ⟨k, hk⟩‖ ^ 2 := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; have hk' := Nat.lt_of_succ_lt hk
      calc ‖ZLattice.gsoVec b 0‖ ^ 2
          ≤ (2 : ℝ) ^ k * ‖ZLattice.gsoVec b ⟨k, hk'⟩‖ ^ 2 := ih hk'
        _ ≤ (2 : ℝ) ^ k * (2 * ‖ZLattice.gsoVec b ⟨k + 1, hk⟩‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsieg.2 ⟨k, hk'⟩ hk) (by positivity)
        _ = (2 : ℝ) ^ (k + 1) * ‖ZLattice.gsoVec b ⟨k + 1, hk⟩‖ ^ 2 := by ring
  let s : Finset (Fin (2 * m + 1)) := Finset.univ.filter fun j ↦ z j ≠ 0
  have hs : s.Nonempty := by
    by_contra hne; apply hz; ext j; by_contra hzj
    exact hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hzj⟩⟩
  let k : Fin (2 * m + 1) := s.max' hs
  have hzk : z k ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
  have hz_gt : ∀ j : Fin (2 * m + 1), k < j → z j = 0 := fun j hgt ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)) hgt
  set x : E := ∑ j : Fin (2 * m + 1), (z j : ℝ) • b j
  have hinner_gso : ∀ r : Fin (2 * m + 1), inner ℝ x (ZLattice.gsoVec b r) =
      (∑ j : Fin (2 * m + 1), (z j : ℝ) * ZLattice.gsoMu b j r) * ‖ZLattice.gsoVec b r‖ ^ 2 := by
    intro r; simp only [x, sum_inner, inner_smul_left, RCLike.conj_to_real, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr_pos := (ZLattice.gsoVec_norm_sq_pos hb r).ne'
    rw [ZLattice.gsoMu_def, mul_assoc, div_mul_cancel₀ _ hr_pos]
  have hb0_gso : b 0 = ZLattice.gsoVec b 0 :=
    (ZLattice.gsoVec_zero (b := b) (Nat.succ_pos (2 * m))).symm
  rw [hb0_gso]
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = 0 := Fin.ext hk0
    have hx_eq : x = (z 0 : ℝ) • b 0 := by
      dsimp only [x]
      rw [Finset.sum_eq_single 0]
      · intro j _ hj0
        have hpos : (0 : Fin (2 * m + 1)) < j := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0)
        rw [hz_gt j (hk_eq ▸ hpos), Int.cast_zero, zero_smul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hz0_sq : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs (hk_eq ▸ hzk)
      nlinarith [sq_abs (z 0 : ℝ)]
    have hx_sq : ‖ZLattice.gsoVec b 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hb0_gso, hx_eq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact le_mul_of_one_le_left (sq_nonneg _) hz0_sq
    have h2m : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * m) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [sq_nonneg ‖ZLattice.gsoVec b 0‖]
  · let k' : Fin (2 * m + 1) := ⟨k.1 - 1, by omega⟩
    have hk'_lt : k'.1 + 1 < 2 * m + 1 := by dsimp [k']; omega
    have hk_succ : (⟨k'.1 + 1, hk'_lt⟩ : Fin (2 * m + 1)) = k := Fin.ext (by dsimp [k']; omega)
    set u : E := ZLattice.gsoVec b k
    set w : E := ZLattice.gsoVec b k'
    set μ : ℝ := ZLattice.gsoMu b k k'
    set a : ℝ := (z k : ℝ)
    set c : ℝ := (z k' : ℝ) + a * μ
    have huw : inner ℝ u w = 0 :=
      ZLattice.gsoVec_orthogonal b (by
        intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega)
    have hxu : inner ℝ x u = a * ‖u‖ ^ 2 := by
      rw [hinner_gso k]; congr 1
      rw [Finset.sum_eq_single k]
      · simp [a, ZLattice.gsoMu_self hb k]
      · intro j _ hjk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · simp [ZLattice.gsoMu_eq_zero_of_lt b hlt]
        · simp [hz_gt j hgt]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hxw : inner ℝ x w = c * ‖w‖ ^ 2 := by
      rw [hinner_gso k']; congr 1
      have hne : k' ≠ k := by intro h; have := congrArg Fin.val h; dsimp [k'] at this; omega
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k'),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k⟩)]
      have hrest : ∑ j ∈ (Finset.univ.erase k').erase k, (z j : ℝ) * ZLattice.gsoMu b j k' = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
          have hjk' : j ≠ k' := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          by_cases hlt : j < k'
          · simp [ZLattice.gsoMu_eq_zero_of_lt b hlt]
          · have hgt : k < j := by
              rw [Fin.lt_def] at hlt ⊢; push Not at hlt
              have hv1 : j.1 ≠ k'.1 := Fin.val_ne_of_ne hjk'
              have hv2 : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
              dsimp [k'] at hlt hv1; omega
            simp [hz_gt j hgt]
      rw [hrest, add_zero, ZLattice.gsoMu_self hb k', mul_one]
    set y : E := a • u + c • w
    have hxy_ortho : inner ℝ (x - y) y = 0 := by
      have h1 : inner ℝ (x - y) u = 0 := by
        rw [inner_sub_left, hxu, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          real_inner_comm u w, huw, mul_zero, add_zero, sub_self]
      have h2 : inner ℝ (x - y) w = 0 := by
        rw [inner_sub_left, hxw, inner_add_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real, huw, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, sub_self]
      rw [inner_add_right, inner_smul_right, inner_smul_right, h1, h2,
        mul_zero, mul_zero, add_zero]
    have hy_sq : ‖y‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, huw,
        mul_zero, mul_zero, mul_zero, add_zero, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
    have hx_ge_y : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hsplit : x = (x - y) + y := (sub_add_cancel x y).symm
      have hnx : ‖x‖ ^ 2 = ‖x - y‖ ^ 2 + ‖y‖ ^ 2 := by
        conv_lhs => rw [hsplit]
        rw [norm_add_sq_real, hxy_ortho, mul_zero, add_zero]
      linarith [sq_nonneg ‖x - y‖]
    have hμ_abs : |μ| ≤ 1 / 2 :=
      (ZLattice.isSizeReduced_iff b).mp hred.1 k k' (by rw [Fin.lt_def]; dsimp [k']; omega)
    have hμ_sq : μ ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hμ_abs]
    have hlov_step : (3 / 4 - μ ^ 2) * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have h := hred.2 k' hk'_lt
      rwa [hk_succ] at h
    have hcoeff_ge : (3 / 4 : ℝ) ≤ a ^ 2 * (3 / 4 - μ ^ 2) + c ^ 2 := by
      by_cases ha2 : (2 : ℤ) ≤ |z k|
      · have ha_abs : (2 : ℝ) ≤ |a| := by
          have hcast : (2 : ℝ) ≤ (|z k| : ℝ) := by exact_mod_cast ha2
          simpa [a] using hcast
        have ha_sq : (4 : ℝ) ≤ a ^ 2 := by nlinarith [sq_abs a]
        nlinarith [sq_nonneg c]
      · have ha1 : |z k| = 1 := by
          have hpos : (1 : ℤ) ≤ |z k| := Int.one_le_abs hzk
          omega
        have ha_abs1 : |a| = 1 := by
          have hcast : (|z k| : ℝ) = 1 := by exact_mod_cast ha1
          simpa [a] using hcast
        have ha_sq1 : a ^ 2 = 1 := by rw [← sq_abs, ha_abs1, one_pow]
        have ham_abs : |a * μ| ≤ 1 / 2 := by rw [abs_mul, ha_abs1, one_mul]; exact hμ_abs
        by_cases hzk' : z k' = 0
        · have hc_eq : c = a * μ := by simp [c, hzk']
          rw [hc_eq, mul_pow, ha_sq1, one_mul]; ring_nf; rfl
        · have hq1 : (1 : ℝ) ≤ |(z k' : ℝ)| := by exact_mod_cast Int.one_le_abs hzk'
          have hprod_ge : -|(z k' : ℝ)| ≤ 2 * (z k' : ℝ) * (a * μ) := by
            have habs_le : |(z k' : ℝ) * (a * μ)| ≤ |(z k' : ℝ)| * (1 / 2) := by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left ham_abs (abs_nonneg _)
            linarith [(abs_le.mp habs_le).1]
          have hq_sq : |(z k' : ℝ)| ≤ (z k' : ℝ) ^ 2 := by nlinarith [sq_abs (z k' : ℝ)]
          have hexp : a ^ 2 * (3 / 4 - μ ^ 2) + c ^ 2 =
              3 / 4 + (z k' : ℝ) ^ 2 + 2 * (z k' : ℝ) * (a * μ) := by
            dsimp [c]; nlinarith [ha_sq1]
          linarith
    have hx_ge_w : (3 / 4 : ℝ) * ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg ‖w‖
      have ha_nn : 0 ≤ a ^ 2 := sq_nonneg a
      calc (3 / 4 : ℝ) * ‖w‖ ^ 2
          ≤ (a ^ 2 * (3 / 4 - μ ^ 2) + c ^ 2) * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff_ge hw_nn
        _ = a ^ 2 * ((3 / 4 - μ ^ 2) * ‖w‖ ^ 2) + c ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ a ^ 2 * ‖u‖ ^ 2 + c ^ 2 * ‖w‖ ^ 2 := by gcongr
        _ = ‖y‖ ^ 2 := hy_sq.symm
        _ ≤ ‖x‖ ^ 2 := hx_ge_y
    have hpow_k' : ‖ZLattice.gsoVec b 0‖ ^ 2 ≤ (2 : ℝ) ^ k'.1 * ‖w‖ ^ 2 := hpow k'.1 k'.2
    have h2_le : (2 : ℝ) ^ k'.1 ≤ (2 : ℝ) ^ (2 * m - 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp [k']; omega)
    have h2_split : (2 : ℝ) ^ (2 * m) = 2 * (2 : ℝ) ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
    calc (3 / 2 : ℝ) * ‖ZLattice.gsoVec b 0‖ ^ 2
        ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ k'.1 * ‖w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_k' (by norm_num)
      _ ≤ (3 / 2 : ℝ) * ((2 : ℝ) ^ (2 * m - 1) * ‖w‖ ^ 2) := by gcongr
      _ = (2 : ℝ) ^ (2 * m) * ((3 / 4 : ℝ) * ‖w‖ ^ 2) := by rw [h2_split]; ring
      _ ≤ (2 : ℝ) ^ (2 * m) * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hx_ge_w (by positivity)

private lemma lovasz_solVec_norm_sq_ge {r m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin r) (Fin (2 * m + 1)) ℝ}
    (hli : LinearIndependent ℝ (realColVec B)) {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsLovaszReduced (3 / 4)
      (realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    {A0 : ℝ} (hA0 : 0 ≤ A0)
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖)
    (x y : Fin m → ℤ) :
    (3 / 2 : ℝ) * (2 * (m : ℝ) + 1) * A0 ^ 2 ≤
      ‖∑ l : Fin (2 * m + 1), (inhomThueSolCoeffs x y l : ℝ) • realColVec B l‖ ^ 2 := by
  let b := realColVec (B * (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)
  have hb_act : b = basisAct (realColVec B) (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ) := by
    ext j a; simp [b, basisAct, realColVec_mul_intCast]
  have hb_li : LinearIndependent ℝ b := by rw [hb_act]; exact linearIndependent_basisAct hli U
  let z : Fin (2 * m + 1) → ℤ :=
    ((U⁻¹ : GL (Fin (2 * m + 1)) ℤ) : Matrix _ _ ℤ) *ᵥ inhomThueSolCoeffs x y
  have hz_mul : (U : Matrix _ _ ℤ) *ᵥ z = inhomThueSolCoeffs x y := by
    simp [z, Matrix.mulVec_mulVec]
  have hz_ne : z ≠ 0 := fun hz0 ↦
    inhomThueSolCoeffs_ne_zero x y (by rw [← hz_mul, hz0, mulVec_zero])
  have hsvp := lovasz_first_norm_sq_le hm hb_li hred hz_ne
  have hl_eq : (∑ j : Fin (2 * m + 1), (z j : ℝ) • b j) =
      ∑ l : Fin (2 * m + 1), (inhomThueSolCoeffs x y l : ℝ) • realColVec B l := by
    rw [hb_act, sum_basisAct_eq, hz_mul]
  rw [hl_eq] at hsvp
  have hb0_sq : ((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m) * A0 ^ 2 ≤ ‖b 0‖ ^ 2 := by
    have hpow := pow_le_pow_left₀ (by positivity) hb0 2
    rwa [mul_pow, Real.sq_sqrt (by positivity)] at hpow
  have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hb0_sq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
  nlinarith

private lemma one_le_coordBound_of_pos {m : ℕ} {x y : Fin m → ℤ} (hpos : 0 < coordBound x y) :
    1 ≤ coordBound x y := by
  refine one_le_coordBound_of_ne_zero ?_
  by_contra! h0
  rcases h0 with ⟨rfl, rfl⟩
  simp at hpos

private lemma rpow_bound_of_three_quarters_sq_ineq {A A0 C H n_real k : ℝ} (hA0 : 0 < A0)
    (hA_pos : 0 < A) (hk : k + 1 < n_real) (hC : 0 < C) (hH : 0 < H)
    (hsq : (3 / 4 : ℝ) * A0 ^ 2 ≤ H ^ 2 * (C * A ^ (k - n_real + 1)) ^ 2) :
    A ≤ (2 * C * H / (Real.sqrt 3 * A0)) ^ (1 / (n_real - k - 1)) := by
  have h34_eq : (Real.sqrt 3 * A0 / 2) ^ 2 = (3 / 4 : ℝ) * A0 ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have hrhs_eq : H ^ 2 * (C * A ^ (k - n_real + 1)) ^ 2 =
      (C * H * A ^ (k - n_real + 1)) ^ 2 := by ring
  have hsq_le : (Real.sqrt 3 * A0 / 2) ^ 2 ≤ (C * H * A ^ (k - n_real + 1)) ^ 2 := by linarith
  have hrhs_pos : 0 < C * H * A ^ (k - n_real + 1) :=
    mul_pos (mul_pos hC hH) (Real.rpow_pos_of_pos hA_pos _)
  have hlhs_pos : 0 < Real.sqrt 3 * A0 / 2 := by positivity
  have hlin_le : Real.sqrt 3 * A0 / 2 ≤ C * H * A ^ (k - n_real + 1) := by nlinarith
  have hexp_pos : 0 < n_real - k - 1 := by linarith
  have hpow_pos : 0 < A ^ (n_real - k - 1) := Real.rpow_pos_of_pos hA_pos _
  have hmul : (Real.sqrt 3 * A0 / 2) * A ^ (n_real - k - 1) ≤ C * H := by
    calc (Real.sqrt 3 * A0 / 2) * A ^ (n_real - k - 1)
        ≤ (C * H * A ^ (k - n_real + 1)) * A ^ (n_real - k - 1) :=
          mul_le_mul_of_nonneg_right hlin_le hpow_pos.le
      _ = C * H * (A ^ (k - n_real + 1) * A ^ (n_real - k - 1)) := by ring
      _ = C * H * A ^ ((k - n_real + 1) + (n_real - k - 1)) := by rw [← Real.rpow_add hA_pos]
      _ = C * H := by
          rw [show (k - n_real + 1) + (n_real - k - 1) = 0 by ring, Real.rpow_zero, mul_one]
  have hdiv : A ^ (n_real - k - 1) ≤ 2 * C * H / (Real.sqrt 3 * A0) := by
    rw [le_div_iff₀ (by positivity : 0 < Real.sqrt 3 * A0)]; linarith
  have hrpow := Real.rpow_le_rpow hpow_pos.le hdiv (div_nonneg zero_le_one hexp_pos.le)
  rwa [← Real.rpow_mul hA_pos.le, mul_one_div_cancel hexp_pos.ne', Real.rpow_one] at hrpow

/-- **Linear-Form Bound Reduction (Siegel-Reduced Form).**
If $(x, y) \in \mathbb{Z}^m \times \mathbb{Z}^m$ satisfies $0 < A \le A_0$ with $2 \le A_0$,
$|\sum_j x_j \omega_j - \alpha_i \sum_j y_j \omega_j + \lambda_i| \le C A^{k - n + 1}$ with
$k + 1 < n$, and the columns of $\mathcal{L}(H) U$ form a Siegel-reduced basis whose first vector
satisfies $\|b_0\| \ge \sqrt{(2m+1)2^{2m}}\,A_0$, then
$A \le (2 C H / (\sqrt{3}\,A_0))^{1 / (n - k - 1)}$. -/
theorem coordBound_le_of_siegel_linearForm {m n : ℕ} {ω_c : Fin m → ℂ} {α_i lam_i : ℂ}
    {x y : Fin m → ℤ} {A0 k C H : ℝ} (hA0 : 2 ≤ A0) (hA_up : coordBound x y ≤ A0)
    (hA_pos : 0 < coordBound x y) (hk : k + 1 < (n : ℝ)) (hC : 0 < C) (hH : 0 < H)
    (hlin : ‖(∑ j : Fin m, (x j : ℂ) * ω_c j) - α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i‖ ≤
      C * (coordBound x y) ^ (k - (n : ℝ) + 1))
    {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsSiegelReduced (realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H *
      (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖) :
    coordBound x y ≤ (2 * C * H / (Real.sqrt 3 * A0)) ^ (1 / ((n : ℝ) - k - 1)) := by
  have hcomb := siegel_solVec_norm_sq_ge (linearIndependent_inhomThueLatticeCols ω_c α_i lam_i H)
    hred (by linarith) hb0 x y
  rw [norm_sq_inhomThueSolVec] at hcomb
  have hcoords := sum_coords_sq_le hA_up
  have hlin_sq : H ^ 2 * ‖(∑ j : Fin m, (x j : ℂ) * ω_c j) -
        α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i‖ ^ 2 ≤
      H ^ 2 * (C * (coordBound x y) ^ (k - (n : ℝ) + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlin 2) (sq_nonneg H)
  have h34 : (3 / 4 : ℝ) * A0 ^ 2 ≤ A0 ^ 2 - 1 := by nlinarith
  exact rpow_bound_of_three_quarters_sq_ineq (by linarith) hA_pos hk hC hH (by linarith)

/-- **Linear-Form Bound Reduction (Lovász-Reduced Form).**
For $m \ge 1$, a $(3/4)$-Lovász-reduced basis of the approximation lattice $\mathcal{L}(H)$ with
$\|b_0\| \ge \sqrt{(2m+1)2^{2m}}\,A_0$ yields $A \le (2 C H / (\sqrt{3}\,A_0))^{1 / (n - k - 1)}$
for every positive coordinate bound $0 < A \le A_0$ (without requiring $A_0 \ge 2$). -/
theorem coordBound_le_of_lll_linearForm {m n : ℕ} (hm : 1 ≤ m) {ω_c : Fin m → ℂ} {α_i lam_i : ℂ}
    {x y : Fin m → ℤ} {A0 k C H : ℝ} (hA_up : coordBound x y ≤ A0)
    (hA_pos : 0 < coordBound x y) (hk : k + 1 < (n : ℝ)) (hC : 0 < C) (hH : 0 < H)
    (hlin : ‖(∑ j : Fin m, (x j : ℂ) * ω_c j) - α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i‖ ≤
      C * (coordBound x y) ^ (k - (n : ℝ) + 1))
    {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsLovaszReduced (3 / 4) (realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H *
      (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (inhomThueLatticeMatrix ω_c α_i lam_i H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖) :
    coordBound x y ≤ (2 * C * H / (Real.sqrt 3 * A0)) ^ (1 / ((n : ℝ) - k - 1)) := by
  have h1A0 : 1 ≤ A0 := (one_le_coordBound_of_pos hA_pos).trans hA_up
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcomb := lovasz_solVec_norm_sq_ge hm
    (linearIndependent_inhomThueLatticeCols ω_c α_i lam_i H) hred (by linarith) hb0 x y
  rw [norm_sq_inhomThueSolVec] at hcomb
  have hcoords := sum_coords_sq_le hA_up
  have hlin_sq : H ^ 2 * ‖(∑ j : Fin m, (x j : ℂ) * ω_c j) -
        α_i * (∑ j : Fin m, (y j : ℂ) * ω_c j) + lam_i‖ ^ 2 ≤
      H ^ 2 * (C * (coordBound x y) ^ (k - (n : ℝ) + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlin 2) (sq_nonneg H)
  exact rpow_bound_of_three_quarters_sq_ineq (by linarith) hA_pos hk hC hH (by nlinarith)

/-- **Totally Real Bound Reduction.**
Bound reduction for the $(2m+2) \times (2m+1)$ totally real approximation lattice matrix
`totallyRealThueLatticeMatrix` omitting the imaginary-part row ($m \ge 1$). -/
theorem coordBound_le_of_lll_totallyReal {m n : ℕ} (hm : 1 ≤ m) {ω_r : Fin m → ℝ} {α_i lam_i : ℝ}
    {x y : Fin m → ℤ} {A0 k C H : ℝ} (hA_up : coordBound x y ≤ A0)
    (hA_pos : 0 < coordBound x y) (hk : k + 1 < (n : ℝ)) (hC : 0 < C) (hH : 0 < H)
    (hlin : |(∑ j : Fin m, (x j : ℝ) * ω_r j) - α_i * (∑ j : Fin m, (y j : ℝ) * ω_r j) + lam_i| ≤
      C * (coordBound x y) ^ (k - (n : ℝ) + 1))
    {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsLovaszReduced (3 / 4)
      (realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (totallyRealThueLatticeMatrix ω_r α_i lam_i H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖) :
    coordBound x y ≤ (2 * C * H / (Real.sqrt 3 * A0)) ^ (1 / ((n : ℝ) - k - 1)) := by
  have h1A0 : 1 ≤ A0 := (one_le_coordBound_of_pos hA_pos).trans hA_up
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hcomb := lovasz_solVec_norm_sq_ge hm
    (linearIndependent_totallyRealThueLatticeCols ω_r α_i lam_i H) hred (by linarith) hb0 x y
  rw [norm_sq_totallyRealThueSolVec] at hcomb
  have hcoords := sum_coords_sq_le hA_up
  have hlin_sq : H ^ 2 * ((∑ j : Fin m, (x j : ℝ) * ω_r j) -
        α_i * (∑ j : Fin m, (y j : ℝ) * ω_r j) + lam_i) ^ 2 ≤
      H ^ 2 * (C * (coordBound x y) ^ (k - (n : ℝ) + 1)) ^ 2 :=
    mul_le_mul_of_nonneg_left
      (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hlin 2) (sq_nonneg H)
  exact rpow_bound_of_three_quarters_sq_ineq (by linarith) hA_pos hk hC hH (by nlinarith)

/-- Evaluation of an integral-basis linear combination `coordElem ω x` under a complex embedding
`σ : M →+* ℂ`. -/
theorem map_coordElem_complex {m : ℕ} {M : Type*} [Field M]
    (ω : Module.Basis (Fin m) ℤ (𝓞 M)) (σ : M →+* ℂ) (x : Fin m → ℤ) :
    σ ((coordElem ω x : 𝓞 M) : M) = ∑ j : Fin m, (x j : ℂ) * σ (ω j : M) := by
  rw [coordElem_def, NumberField.RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast]

/-- **Number-Field LLL Bound Reduction.**
For any number field $M$ with integral basis $\omega$, embeddings equivalence $e$, house-realizing
embedding $\sigma : M \to+* \mathbb{C}$, distinct nonzero shifts/roots $\alpha_j$ with $n \ge 2$
and $k + 1 < n$, if $(X_0, Y_0) = (\sum_j x_j \omega_j, \sum_j y_j \omega_j)$ satisfies
$|\prod_j \beta_j| \le c_0 Z^k$ with $i$ minimizing $|\beta_j|$,
$c_{8i}^{\mathrm{corr}} \le A \le A_0$, and a $(3/4)$-Lovász-reduced basis of
$\mathcal{L}(H)$ satisfies $\|b_0\| \ge \sqrt{(2m+1)2^{2m}}\,A_0$, then
$A \le (2 c_{9i}^{\mathrm{corr}} H / (\sqrt{3}\,A_0))^{1 / (n - k - 1)}$. -/
theorem coordBound_le_of_lll_first_norm_ge {m n : ℕ} {M : Type*} [Field M] [NumberField M]
    (ω : Module.Basis (Fin m) ℤ (𝓞 M)) (e : Fin m ≃ (M →+* ℂ)) (hn : 2 ≤ n)
    {α lam : Fin n → ℂ} (hα_inj : Function.Injective α) (hα_ne : ∀ j, α j ≠ 0)
    (x y : Fin m → ℤ) (σ : M →+* ℂ)
    (hσ : embedMax σ ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M) =
      houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M))
    {c0 k eps_i A0 H : ℝ} (hk : k + 1 < (n : ℝ)) (hc0 : 0 < c0) (heps0 : 0 < eps_i)
    (heps1 : eps_i < 1) (hH : 0 < H) {i : Fin n}
    (hprod : ‖∏ j : Fin n,
        linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) j‖ ≤
      c0 * (houseMax ((coordElem ω x : 𝓞 M) : M) ((coordElem ω y : 𝓞 M) : M)) ^ k)
    (hmin : ∀ j : Fin n,
      ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) i‖ ≤
        ‖linearFactor α lam (σ ((coordElem ω x : 𝓞 M) : M)) (σ ((coordElem ω y : 𝓞 M) : M)) j‖)
    (hA_low : constC8Corr ω e α lam c0 k eps_i i ≤ coordBound x y)
    (hA_up : coordBound x y ≤ A0)
    {U : GL (Fin (2 * m + 1)) ℤ}
    (hred : ZLattice.IsLovaszReduced (3 / 4)
      (realColVec (inhomThueLatticeMatrix (fun j ↦ σ (ω j : M)) (α i) (lam i) H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast)))
    (hb0 : Real.sqrt (((2 * m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (2 * m)) * A0 ≤
      ‖realColVec (inhomThueLatticeMatrix (fun j ↦ σ (ω j : M)) (α i) (lam i) H *
        (U : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℤ).map Int.cast) 0‖) :
    coordBound x y ≤
      (2 * constC9Corr ω e α c0 k i * H / (Real.sqrt 3 * A0)) ^ (1 / ((n : ℝ) - k - 1)) := by
  have hc8_pos := constC8Corr_pos ω e hn lam hα_inj hα_ne hc0 k heps0 i
  have hlin0 := norm_linearFactor_le_constC9Corr ω e hn hα_inj hα_ne x y σ hσ (by linarith) hc0
    heps0 heps1 hprod hmin hA_low
  rw [linearFactor_apply, map_coordElem_complex ω σ x, map_coordElem_complex ω σ y] at hlin0
  exact coordBound_le_of_lll_linearForm (pos_of_equiv_embeddings e) hA_up (hc8_pos.trans_le hA_low)
    hk (constC9Corr_pos ω e hα_inj hα_ne hc0 k i) hH hlin0 hred hb0

end LatticeReduction

end Papers.arxiv_2102_09942
