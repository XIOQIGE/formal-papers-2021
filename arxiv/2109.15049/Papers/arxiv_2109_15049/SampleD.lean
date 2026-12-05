module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhua Gao, Li Yang, DaoDe Zhang, Xia Liu,
   "Quantum Identity-Based Encryption from the Learning with Errors Problem", arXiv:2109.15049,
   https://arxiv.org/abs/2109.15049. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2109_15049.DiscreteGaussian
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Klein / GPV08 Discrete Gaussian Preimage Sampler (`SampleD`, Lemma 1 Bullet 2)

This module formalizes **Lemma 1, Bullet 2** (`\label{SixLemma}`, `main.tex:226`, citing
Gentry–Peikert–Vaikuntanathan STOC 2008) unconditionally under standard Lean axioms by
constructing Klein's randomized nearest-plane algorithm `sampleD` and proving its exact
statistical-closeness bound to `discreteGaussianCoset` as well as its Euclidean norm tail bound.

## Main definitions

* `Papers.arxiv_2109_15049.kleinStep`: recursive Klein nearest-plane coefficient sampler.
* `Papers.arxiv_2109_15049.sampleD`: GPV08 preimage sampler `SampleD(A, T_A, u, σ)` returning
  a distribution on `Λ_q^u(A)`.

## Main results

* `Papers.arxiv_2109_15049.colVecs_linearIndependent_of_isLatticeBasis`: any `ℤ`-basis of
  `Λ_q^⊥(A)` (`q > 0`) is `ℝ`-linearly independent with nonzero Gram–Schmidt columns.
* `Papers.arxiv_2109_15049.sampleD_support_mem_coset`: every sample of `sampleD` lies in
  `Λ_q^u(A)`.
* `Papers.arxiv_2109_15049.sampleD_closeTo_discreteGaussian`: if `σ ≥ ‖T̃_A‖ * s` with `s ≥ 1`,
  then `sampleD` is within statistical distance `8 * m * exp (-π * s ^ 2)` of
  `discreteGaussianCoset A u`.
* `Papers.arxiv_2109_15049.sampleD_norm_tail_le`: Euclidean norm tail bound
  `Pr[‖r‖ > t * σ * √m] ≤ 3 * m * exp (-π * t ^ 2 / 2)` for `sampleD`.
-/

public section

namespace Papers.arxiv_2109_15049

open Cslib.Probability InnerProductSpace Real
open scoped BigOperators ENNReal Matrix RealInnerProductSpace

/-! ### Linear Independence and Gram–Schmidt Identities for Lattice Bases -/

/-- Any `ℤ`-basis `B` of `Λ_q^⊥(A)` (`q > 0`) has `ℝ`-linearly independent columns. -/
theorem colVecs_linearIndependent_of_isLatticeBasis {n m q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : IsLatticeBasis A B) :
    LinearIndependent ℝ (colVecs B) := by
  classical
  -- For each `j`, `q • e_j ∈ Λ_q^⊥(A)`, so `∃ z_j, B *ᵥ z_j = q • e_j`.
  have hcol : ∀ j : Fin m, ∃ z : Fin m → ℤ, B *ᵥ z = fun i => if i = j then (q : ℤ) else 0 := by
    intro j
    have hmem : (fun i : Fin m => if i = j then (q : ℤ) else 0) ∈ qAryPerpLattice A := by
      rw [mem_qAryPerpLattice_iff]
      have hzero : (fun k : Fin m => ((if k = j then (q : ℤ) else 0 : ℤ) : ZMod q)) = 0 := by
        funext k
        split_ifs <;> simp
      rw [hzero, Matrix.mulVec_zero]
    obtain ⟨z, hz, _⟩ := isLatticeBasis_existsUnique hB hmem
    exact ⟨z, hz⟩
  choose Z hZ using hcol
  -- Over `ℝ`, `(B.map Int.cast) * ((q : ℝ)⁻¹ • (Matrix.of (fun i j => (Z j i : ℝ)))) = 1`.
  let BR : Matrix (Fin m) (Fin m) ℝ := B.map Int.cast
  let ZR : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => ((q : ℝ)⁻¹ * (Z j i : ℝ))
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hmul : BR * ZR = 1 := by
    ext i j
    simp only [BR, ZR, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hZj := congrFun (hZ j) i
    simp only [Matrix.mulVec, dotProduct] at hZj
    have hZjR : (∑ k : Fin m, (B i k : ℝ) * (Z j k : ℝ)) =
        if i = j then (q : ℝ) else 0 := by
      have hcast := congrArg (Int.cast (R := ℝ)) hZj
      push_cast at hcast
      split_ifs at hcast ⊢ <;> simpa using hcast
    calc ∑ k : Fin m, (B i k : ℝ) * ((q : ℝ)⁻¹ * (Z j k : ℝ))
        = (q : ℝ)⁻¹ * ∑ k : Fin m, (B i k : ℝ) * (Z j k : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (q : ℝ)⁻¹ * (if i = j then (q : ℝ) else 0) := by rw [hZjR]
      _ = if i = j then 1 else 0 := by
            split_ifs
            · exact inv_mul_cancel₀ hqR
            · simp
  have hmul_left : ZR * BR = 1 := mul_eq_one_comm.mp hmul
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmv : BR *ᵥ c = 0 := by
    funext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin m) => v.ofLp i) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      WithLp.ofLp_zero, Pi.zero_apply, colVecs_apply] at hi
    simp only [BR, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    convert hi using 1
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hc0 : c = 0 := by
    calc c = (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ c := (Matrix.one_mulVec c).symm
      _ = (ZR * BR) *ᵥ c := by rw [hmul_left]
      _ = ZR *ᵥ (BR *ᵥ c) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hmv, Matrix.mulVec_zero]
  intro j
  exact congrFun hc0 j

/-- Every Gram–Schmidt column of a `ℤ`-basis of `Λ_q^⊥(A)` (`q > 0`) is nonzero. -/
theorem gramSchmidtCols_ne_zero_of_isLatticeBasis {n m q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : IsLatticeBasis A B) (i : Fin m) :
    gramSchmidtCols B i ≠ 0 := by
  rw [gramSchmidtCols_eq]
  exact gramSchmidt_ne_zero i (colVecs_linearIndependent_of_isLatticeBasis hq hB)

/-- For any linearly independent family `b : Fin m → EuclideanSpace ℝ (Fin m)`, the inner product
`⟪b i, gramSchmidt ℝ b i⟫ = ‖gramSchmidt ℝ b i‖ ^ 2`. -/
theorem inner_self_gramSchmidt {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    ⟪b i, gramSchmidt ℝ b i⟫ = ‖gramSchmidt ℝ b i‖ ^ 2 := by
  have hdef := gramSchmidt_def'' ℝ b i
  conv_lhs => rw [hdef]
  rw [inner_add_left, real_inner_self_eq_norm_sq, sum_inner]
  rw [Finset.sum_eq_zero, add_zero]
  intro j hj
  rw [inner_smul_left, gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hj).ne, mul_zero]

/-- Parseval identity in the Gram–Schmidt orthogonal basis: for any linearly independent
`b : Fin m → EuclideanSpace ℝ (Fin m)` and any `w : EuclideanSpace ℝ (Fin m)`,
`‖w‖² = ∑ i, (⟪w, b̃_i⟫ / ‖b̃_i‖)²`. -/
theorem norm_sq_eq_sum_gramSchmidt {m : ℕ} {b : Fin m → EuclideanSpace ℝ (Fin m)}
    (hb : LinearIndependent ℝ b) (w : EuclideanSpace ℝ (Fin m)) :
    ‖w‖ ^ 2 = ∑ i : Fin m, (⟪w, gramSchmidt ℝ b i⟫ / ‖gramSchmidt ℝ b i‖) ^ 2 := by
  have hgs_ne : ∀ i, gramSchmidt ℝ b i ≠ 0 := fun i => gramSchmidt_ne_zero i hb
  have hortho : Orthonormal ℝ (gramSchmidtNormed ℝ b) := gramSchmidtNormed_orthonormal hb
  let ob : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
      have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
        simp
      have htop : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ b)) = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          ((finrank_span_eq_card hortho.linearIndependent).trans hcard.symm)
      rw [htop, Submodule.top_orthogonal_eq_bot])
  have hparse := ob.sum_sq_norm_inner_right w
  have hob_coe : ∀ i, ob i = gramSchmidtNormed ℝ b i := fun i => by
    simp [ob]
  rw [← hparse]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hob_coe i, gramSchmidtNormed, Real.norm_eq_abs, sq_abs, inner_smul_left, real_inner_comm]
  simp [div_eq_inv_mul]

/-! ### Klein's Randomized Nearest-Plane Algorithm (`SampleD`) -/

/-- Recursive Klein nearest-plane coefficient sampler on `Fin k → ℤ` (`k ≤ m`), sampling
coordinates from index `k - 1` down to `0` using 1D shifted discrete Gaussians. -/
noncomputable def kleinStep {m : ℕ} (b bTilde : Fin m → EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ) (hbTilde : ∀ i, bTilde i ≠ 0) :
    (k : ℕ) → (hk : k ≤ m) → EuclideanSpace ℝ (Fin m) → PMF (Fin k → ℤ)
  | 0, _, _ => PMF.pure Fin.elim0
  | k + 1, hk, c =>
    let i : Fin m := ⟨k, hk⟩
    let center : ℝ := ⟪c, bTilde i⟫ / ‖bTilde i‖ ^ 2
    let width : ℝ := σ / ‖bTilde i‖
    have hw : 0 < width := div_pos hσ (norm_pos_iff.mpr (hbTilde i))
    (discreteGaussian1D hw center).bind fun zk =>
      (kleinStep b bTilde hσ hbTilde k (Nat.le_of_lt hk) (c - (zk : ℝ) • b i)).map
        fun prev => Fin.snoc (α := fun _ => ℤ) prev zk

/-- The residual target at step `j` of `kleinStep` after peeling off indices `j < l < k`:
`c - ∑ l ∈ Ioo j k, z_l • b_l`. -/
noncomputable def kleinResidual {m k : ℕ} (hk : k ≤ m) (b : Fin m → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m)) (z : Fin k → ℤ) (j : Fin k) : EuclideanSpace ℝ (Fin m) :=
  c - ∑ l : Fin k, if j < l then (z l : ℝ) • b ⟨l.val, lt_of_lt_of_le l.isLt hk⟩ else 0

/-- Exact probability formula for `kleinStep`: the probability of coefficient tuple `z : Fin k → ℤ`
is the product over `j : Fin k` of
`discreteGaussian1D (σ / ‖b̃_j‖) (⟪res_j, b̃_j⟫ / ‖b̃_j‖²) (z j)`. -/
theorem kleinStep_apply_ennreal {m : ℕ} (b bTilde : Fin m → EuclideanSpace ℝ (Fin m))
    {σ : ℝ} (hσ : 0 < σ) (hbTilde : ∀ i, bTilde i ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ m) (c : EuclideanSpace ℝ (Fin m)) (z : Fin k → ℤ),
      kleinStep b bTilde hσ hbTilde k hk c z =
        ∏ j : Fin k,
          let idx : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          let hw : 0 < σ / ‖bTilde idx‖ := div_pos hσ (norm_pos_iff.mpr (hbTilde idx))
          discreteGaussian1D hw (⟪kleinResidual hk b c z j, bTilde idx⟫ / ‖bTilde idx‖ ^ 2)
            (z j) := by
  intro k
  induction k with
  | zero =>
    intro hk c z
    have hz : z = Fin.elim0 := funext fun j => Fin.elim0 j
    subst hz
    simp [kleinStep]
  | succ k ih =>
    intro hk c z
    rw [kleinStep, PMF.bind_apply, Fin.prod_univ_castSucc]
    rw [tsum_eq_single (z (Fin.last k))]
    · rw [mul_comm]
      congr 1
      · -- Recursive factor on `Fin k`
        let prevZ : Fin k → ℤ := fun j => z j.castSucc
        rw [PMF.map_apply, tsum_eq_single prevZ]
        · have hsnoc : Fin.snoc (α := fun _ => ℤ) prevZ (z (Fin.last k)) = z := by
            funext j
            refine Fin.lastCases ?_ (fun i => ?_) j
            · simp
            · simp [prevZ]
          simp only [hsnoc, ↓reduceIte]
          rw [ih (Nat.le_of_lt hk) (c - (z (Fin.last k) : ℝ) • b ⟨k, hk⟩) prevZ]
          refine Finset.prod_congr rfl fun j _ => ?_
          -- Residual equality: peeling off `Fin.last k` matches `kleinResidual` on `k + 1`.
          have hres : kleinResidual (Nat.le_of_lt hk) b
              (c - (z (Fin.last k) : ℝ) • b ⟨k, hk⟩) prevZ j =
              kleinResidual hk b c z j.castSucc := by
            simp only [kleinResidual]
            rw [Fin.sum_univ_castSucc]
            have hlt : j.castSucc < Fin.last k := Fin.castSucc_lt_last j
            simp only [hlt, ↓reduceIte, Fin.val_last]
            have hsum_eq : (∑ l : Fin k,
                if j < l then (prevZ l : ℝ) • b ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt hk)⟩
                else 0) =
                ∑ l : Fin k,
                  if j.castSucc < l.castSucc then
                    (z l.castSucc : ℝ) • b ⟨l.castSucc.val, lt_of_lt_of_le l.castSucc.isLt hk⟩
                  else 0 := by
              refine Finset.sum_congr rfl fun l _ => ?_
              simp [prevZ, Fin.castSucc_lt_castSucc_iff]
            rw [hsum_eq, sub_sub, add_comm]
          rw [hres]
          rfl
        · intro prev' hne
          have hne' : z ≠ Fin.snoc (α := fun _ => ℤ) prev' (z (Fin.last k)) := by
            intro h
            apply hne
            funext j
            have := congrFun h j.castSucc
            simpa [prevZ] using this.symm
          simp [hne']
      · -- Last index `Fin.last k`: no index `l > Fin.last k` exists!
        congr 2
        have hres_last : kleinResidual hk b c z (Fin.last k) = c := by
          simp only [kleinResidual]
          have hzero : (∑ l : Fin (k + 1),
              if Fin.last k < l then
                (z l : ℝ) • b ⟨l.val, lt_of_lt_of_le l.isLt hk⟩
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun l _ => ?_
            have hnot : ¬ (Fin.last k < l) := not_lt.mpr (Fin.le_last l)
            simp [hnot]
          rw [hzero, sub_zero]
        rw [hres_last]
        rfl
    · intro zk hzk
      have h0 : ((kleinStep b bTilde hσ hbTilde k (Nat.le_of_lt hk)
          (c - (zk : ℝ) • b ⟨k, hk⟩)).map
            fun prev => Fin.snoc (α := fun _ => ℤ) prev zk) z = 0 := by
        rw [PMF.map_apply]
        refine (tsum_congr fun prev => ?_).trans tsum_zero
        have hne : z ≠ Fin.snoc (α := fun _ => ℤ) prev zk := fun h => hzk (by
          have := congrFun h (Fin.last k)
          simpa using this.symm)
        simp [hne]
      rw [h0, mul_zero]

/-- Key Gram–Schmidt inner-product identity for Klein's sampler:
for `bTilde = gramSchmidt ℝ b`, at every coordinate `j : Fin m`,
`⟪(∑ l, z_l • b_l) - c, b̃_j⟫ / ‖b̃_j‖² = z_j - ⟪kleinResidual le_rfl b c z j, b̃_j⟫ / ‖b̃_j‖²`. -/
theorem klein_coord_identity {m : ℕ} (b : Fin m → EuclideanSpace ℝ (Fin m))
    (c : EuclideanSpace ℝ (Fin m)) (z : Fin m → ℤ) (j : Fin m)
    (hbT : gramSchmidt ℝ b j ≠ 0) :
    ⟪(∑ l : Fin m, (z l : ℝ) • b l) - c, gramSchmidt ℝ b j⟫ / ‖gramSchmidt ℝ b j‖ ^ 2 =
      (z j : ℝ) - ⟪kleinResidual le_rfl b c z j, gramSchmidt ℝ b j⟫ / ‖gramSchmidt ℝ b j‖ ^ 2 := by
  have hnorm2 : ‖gramSchmidt ℝ b j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hbT)
  have hinner : ⟪(∑ l : Fin m, (z l : ℝ) • b l) - c, gramSchmidt ℝ b j⟫ =
      (z j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 - ⟪kleinResidual le_rfl b c z j, gramSchmidt ℝ b j⟫ := by
    simp only [kleinResidual, inner_sub_left, sum_inner]
    have hlow : (∑ l : Fin m, ⟪(z l : ℝ) • b l, gramSchmidt ℝ b j⟫) =
        (z j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 +
          ∑ l : Fin m, ⟪if j < l then (z l : ℝ) • b l else 0, gramSchmidt ℝ b j⟫ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      have hself : ⟪(z j : ℝ) • b j, gramSchmidt ℝ b j⟫ = (z j : ℝ) * ‖gramSchmidt ℝ b j‖ ^ 2 := by
        rw [inner_smul_left, inner_self_gramSchmidt]
        simp
      rw [hself]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      simp only [lt_irrefl, ↓reduceIte, inner_zero_left, zero_add]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hne : l ≠ j := Finset.ne_of_mem_erase hl
      by_cases hlt : j < l
      · simp [hlt]
      · have hlj : l < j := lt_of_le_of_ne (not_lt.mp hlt) hne
        simp only [hlt, ↓reduceIte, inner_zero_left, inner_smul_left]
        have horth : ⟪b l, gramSchmidt ℝ b j⟫ = 0 := by
          rw [real_inner_comm]
          exact gramSchmidt_inv_triangular ℝ b hlj
        rw [horth, mul_zero]
    rw [hlow]
    ring
  rw [hinner, sub_div, mul_div_cancel_right₀ _ hnorm2]

/-- **GPV08 / Klein discrete Gaussian preimage sampler (`SampleD`, Lemma 1 bullet 2,
`main.tex:226`)**: given `A`, a `ℤ`-basis `B` of `Λ_q^⊥(A)` (`q > 0`), a syndrome `u` with
witness `t ∈ Λ_q^u(A)` (chosen from `hne : (qArySyndromeCoset A u).Nonempty`), and `σ > 0`,
samples `z ← kleinStep (colVecs B) (gramSchmidtCols B) hσ ... m (-t)` and returns `t + B *ᵥ z`. -/
noncomputable def sampleD {n m q : ℕ} (hq : 0 < q) (A : Matrix (Fin n) (Fin m) (ZMod q))
    (B : Matrix (Fin m) (Fin m) ℤ) (hB : IsLatticeBasis A B)
    (u : Fin n → ZMod q) (hne : (qArySyndromeCoset A u).Nonempty)
    {σ : ℝ} (hσ : 0 < σ) : PMF (Fin m → ℤ) :=
  let t := hne.some
  (kleinStep (colVecs B) (gramSchmidtCols B) hσ
    (gramSchmidtCols_ne_zero_of_isLatticeBasis hq hB) m le_rfl (-intVecToEuclidean t)).map
    fun z => t + B *ᵥ z

/-- Every vector in the support of `sampleD` lies in the target syndrome coset `Λ_q^u(A)`. -/
theorem sampleD_support_mem_coset {n m q : ℕ} (hq : 0 < q)
    {A : Matrix (Fin n) (Fin m) (ZMod q)} {B : Matrix (Fin m) (Fin m) ℤ}
    (hB : IsLatticeBasis A B) {u : Fin n → ZMod q}
    (hne : (qArySyndromeCoset A u).Nonempty) {σ : ℝ} (hσ : 0 < σ)
    {r : Fin m → ℤ} (hr : r ∈ (sampleD hq A B hB u hne hσ).support) :
    r ∈ qArySyndromeCoset A u := by
  rw [sampleD, PMF.mem_support_map_iff] at hr
  obtain ⟨z, _, rfl⟩ := hr
  refine add_mem_qArySyndromeCoset hne.some_mem ?_
  rw [mem_qAryPerpLattice_iff]
  have hBz : (fun j => ((B *ᵥ z) j : ZMod q)) =
      ∑ k : Fin m, (z k : ZMod q) • (fun i => (B i k : ZMod q)) := by
    funext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hBz]
  have hlin : A *ᵥ (∑ k : Fin m, (z k : ZMod q) • (fun i => (B i k : ZMod q))) =
      ∑ k : Fin m, (z k : ZMod q) • (A *ᵥ (fun i => (B i k : ZMod q))) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, mul_left_comm]
    exact Finset.sum_comm
  rw [hlin]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hcol := isLatticeBasis_cols_mem hB k
  rw [mem_qAryPerpLattice_iff] at hcol
  rw [hcol, smul_zero]

/-- **Lemma 1, Bullet 2 (`SampleD`, `main.tex:226`, GPV08 Theorem 4.1)**:
For any `q > 0`, `A : Matrix (Fin n) (Fin m) (ZMod q)`, `ℤ`-basis `B` of `Λ_q^⊥(A)`, syndrome
`u` with nonempty coset `Λ_q^u(A)`, and `s ≥ 1` such that `gramSchmidtNorm B * s ≤ σ`, the
output distribution of `sampleD` is within statistical distance `8 * m * exp (-π * s ^ 2)` of
`discreteGaussianCoset A u`. -/
theorem sampleD_closeTo_discreteGaussian {n m q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : IsLatticeBasis A B) (u : Fin n → ZMod q)
    (hne : (qArySyndromeCoset A u).Nonempty)
    {σ s : ℝ} (hσ : 0 < σ) (hs : 1 ≤ s) (hmargin : gramSchmidtNorm B * s ≤ σ) :
    CloseTo (sampleD hq A B hB u hne hσ) (discreteGaussianCoset A u hne hσ)
      (ENNReal.ofReal (8 * (m : ℝ) * Real.exp (-π * s ^ 2))) := by
  classical
  set δ : ℝ := 4 * Real.exp (-π * s ^ 2) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have hs2 : 1 ≤ s ^ 2 := by nlinarith
  have hδ_le : δ ≤ 1 / 5 := by
    have hexp : Real.exp (-π * s ^ 2) ≤ Real.exp (-π) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hs2])
    linarith [exp_neg_pi_lt]
  have hli := colVecs_linearIndependent_of_isLatticeBasis hq hB
  have hbT_ne := gramSchmidtCols_ne_zero_of_isLatticeBasis hq hB
  set t := hne.some with ht_def
  have ht_mem : t ∈ qArySyndromeCoset A u := hne.some_mem
  set P : ℝ := ∏ j : Fin m, (σ / ‖gramSchmidtCols B j‖) with hP_def
  have hP_pos : 0 < P :=
    Finset.prod_pos fun j _ => div_pos hσ (norm_pos_iff.mpr (hbT_ne j))
  -- Every width `s_j = σ / ‖b̃_j‖` satisfies `s ≤ s_j`.
  have hsj_ge : ∀ j : Fin m, s ≤ σ / ‖gramSchmidtCols B j‖ := fun j => by
    have hnpos : 0 < ‖gramSchmidtCols B j‖ := norm_pos_iff.mpr (hbT_ne j)
    rw [le_div_iff₀ hnpos]
    have hle := norm_gramSchmidtCols_le B j
    have hspos : 0 ≤ s := by linarith
    nlinarith
  -- Step 1: Pointwise two-sided bound on `(sampleD r).toReal` vs `gaussianRhoVec σ 0 r / P`.
  have hpt : ∀ r : Fin m → ℤ,
      cosetGaussianWeight A u σ r / (P * (1 + δ) ^ m) ≤ (sampleD hq A B hB u hne hσ r).toReal ∧
        (sampleD hq A B hB u hne hσ r).toReal ≤
          cosetGaussianWeight A u σ r / (P * (1 - δ) ^ m) := by
    intro r
    by_cases hr : r ∈ qArySyndromeCoset A u
    · -- `r - t ∈ Λ_q^⊥(A)` has a unique coordinate vector `z : Fin m → ℤ` with `t + B *ᵥ z = r`.
      obtain ⟨z, hz_eq, hz_uniq⟩ :=
        isLatticeBasis_existsUnique hB (sub_mem_qAryPerpLattice hr ht_mem)
      have hrt : t + B *ᵥ z = r := by rw [hz_eq]; abel
      have hmap_single : sampleD hq A B hB u hne hσ r =
          kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne m le_rfl
            (-intVecToEuclidean t) z := by
        rw [sampleD, PMF.map_apply, tsum_eq_single z]
        · have hrt' : r = hne.some + B *ᵥ z := by rw [← ht_def, hrt]
          simp [hrt', ht_def]
        · intro z' hz'
          have hne_r : r ≠ hne.some + B *ᵥ z' := by
            intro h
            apply hz'
            exact hz_uniq z' (by rw [h, ← ht_def]; abel)
          simp [hne_r]
      rw [hmap_single, kleinStep_apply_ennreal, ENNReal.toReal_prod]
      simp_rw [discreteGaussian1D_apply]
      rw [Finset.prod_div_distrib]
      -- Numerator equals `gaussianRhoVec σ 0 r` by Parseval + `klein_coord_identity`.
      have hnum : (∏ j : Fin m, gaussianRho (σ / ‖gramSchmidtCols B j‖)
            (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
              gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2) (z j)) =
          gaussianRhoVec σ 0 r := by
        simp_rw [gaussianRho_eq]
        rw [← Real.exp_sum, gaussianRhoVec_eq, sub_zero]
        congr 1
        have hr_euc : intVecToEuclidean r =
            (∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean t) := by
          rw [← hrt, intVecToEuclidean_add, intVecToEuclidean_mulVec, sub_neg_eq_add, add_comm]
        rw [hr_euc, norm_sq_eq_sum_gramSchmidt hli, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hgs_eq : ∀ j, gramSchmidt ℝ (colVecs B) j = gramSchmidtCols B j :=
          fun j => (congrFun (gramSchmidtCols_eq B) j).symm
        have hcid := klein_coord_identity (colVecs B) (-intVecToEuclidean t) z j
          (by rw [hgs_eq]; exact hbT_ne j)
        rw [← gramSchmidtCols_eq] at hcid
        rw [← hcid, hgs_eq j]
        have hbn : ‖gramSchmidtCols B j‖ ≠ 0 := norm_ne_zero_iff.mpr (hbT_ne j)
        have hσ0 : σ ≠ 0 := hσ.ne'
        field_simp
      rw [hnum]
      -- Denominator lies in `[P * (1 - δ)^m, P * (1 + δ)^m]`.
      have hden_lb : P * (1 - δ) ^ m ≤
          ∏ j : Fin m, ∑' k : ℤ, gaussianRho (σ / ‖gramSchmidtCols B j‖)
            (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
              gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2) k := by
        rw [hP_def]
        have h1d : (1 - δ) ^ m = ∏ _j : Fin m, (1 - δ) := by simp
        rw [h1d, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ => mul_nonneg
            (div_pos hσ (norm_pos_iff.mpr (hbT_ne j))).le (by linarith)) fun j _ => ?_
        have hsj1 : 1 ≤ σ / ‖gramSchmidtCols B j‖ := le_trans hs (hsj_ge j)
        have hbd := (tsum_gaussianRho_bounds hsj1
          (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
            gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2)).1
        have hsq : s ^ 2 ≤ (σ / ‖gramSchmidtCols B j‖) ^ 2 := by
          have := hsj_ge j; nlinarith
        have hexp : Real.exp (-π * (σ / ‖gramSchmidtCols B j‖) ^ 2) ≤ Real.exp (-π * s ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hsq])
        have hposj : 0 ≤ σ / ‖gramSchmidtCols B j‖ := by linarith
        nlinarith
      have hden_ub : (∏ j : Fin m, ∑' k : ℤ, gaussianRho (σ / ‖gramSchmidtCols B j‖)
            (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
              gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2) k) ≤
          P * (1 + δ) ^ m := by
        rw [hP_def]
        have h1d : (1 + δ) ^ m = ∏ _j : Fin m, (1 + δ) := by simp
        rw [h1d, ← Finset.prod_mul_distrib]
        refine Finset.prod_le_prod₀ (fun j _ => (tsum_gaussianRho_pos
            (div_pos hσ (norm_pos_iff.mpr (hbT_ne j))) _).le) fun j _ => ?_
        have hsj1 : 1 ≤ σ / ‖gramSchmidtCols B j‖ := le_trans hs (hsj_ge j)
        have hbd := (tsum_gaussianRho_bounds hsj1
          (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
            gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2)).2
        have hsq : s ^ 2 ≤ (σ / ‖gramSchmidtCols B j‖) ^ 2 := by
          have := hsj_ge j; nlinarith
        have hexp : Real.exp (-π * (σ / ‖gramSchmidtCols B j‖) ^ 2) ≤ Real.exp (-π * s ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hsq])
        have hposj : 0 ≤ σ / ‖gramSchmidtCols B j‖ := by linarith
        nlinarith
      have hden_pos : 0 < ∏ j : Fin m, ∑' k : ℤ, gaussianRho (σ / ‖gramSchmidtCols B j‖)
          (⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean t) z j,
            gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2) k :=
        Finset.prod_pos fun j _ => tsum_gaussianRho_pos (div_pos hσ (norm_pos_iff.mpr (hbT_ne j))) _
      rw [cosetGaussianWeight_of_mem hr]
      have hrho_nn : 0 ≤ gaussianRhoVec σ 0 r := (gaussianRhoVec_pos σ 0 r).le
      constructor
      · exact div_le_div_of_nonneg_left hrho_nn hden_pos hden_ub
      · exact div_le_div_of_nonneg_left hrho_nn (mul_pos hP_pos (pow_pos (by linarith) m)) hden_lb
    · -- Outside the coset, both sides are `0`.
      have hzero : sampleD hq A B hB u hne hσ r = 0 := by
        by_contra hne0
        have hsupp : r ∈ (sampleD hq A B hB u hne hσ).support := by
          rw [PMF.mem_support_iff]
          exact hne0
        exact hr (sampleD_support_mem_coset hq hB hne hσ hsupp)
      rw [hzero, ENNReal.toReal_zero, cosetGaussianWeight_of_not_mem hr, zero_div, zero_div]
      exact ⟨le_rfl, le_rfl⟩
  -- Step 2: Sum the upper bound over `r` for `P * (1 - δ)^m ≤ ∑' r, cosetGaussianWeight A u σ r`.
  have hsum_sample : (∑' r : Fin m → ℤ, (sampleD hq A B hB u hne hσ r).toReal) = 1 := by
    have hto := ENNReal.tsum_toReal_eq (fun r => PMF.apply_ne_top (sampleD hq A B hB u hne hσ) r)
    rw [← hto, PMF.tsum_coe, ENNReal.toReal_one]
  have hsum_sample_summable : Summable fun r : Fin m → ℤ =>
      (sampleD hq A B hB u hne hσ r).toReal :=
    ENNReal.summable_toReal (by rw [PMF.tsum_coe]; exact ENNReal.one_ne_top)
  have hZ_lb : P * (1 - δ) ^ m ≤ ∑' r : Fin m → ℤ, cosetGaussianWeight A u σ r := by
    have hle := hsum_sample_summable.tsum_le_tsum (fun r => (hpt r).2)
      ((summable_cosetGaussianWeight A u hσ).div_const _)
    rw [hsum_sample, tsum_div_const, one_le_div (mul_pos hP_pos (pow_pos (by linarith) m))] at hle
    exact hle
  -- Step 3: Conclude pointwise lower bound `(1 - 2 m δ) * D_{Λ_q^u(A), σ}(r) ≤ sampleD(r)`.
  have hbernoulli : 1 - 2 * (m : ℝ) * δ ≤ ((1 - δ) / (1 + δ)) ^ m := by
    have hratio : 1 - 2 * δ ≤ (1 - δ) / (1 + δ) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h1 : 1 - (m : ℝ) * (2 * δ) ≤ (1 - 2 * δ) ^ m := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -(2 * δ)) (by linarith) m
    have h2 : (1 - 2 * δ) ^ m ≤ ((1 - δ) / (1 + δ)) ^ m :=
      pow_le_pow_left₀ (by linarith) hratio m
    linarith
  have hε_eq : 8 * (m : ℝ) * Real.exp (-π * s ^ 2) = 2 * (m : ℝ) * δ := by
    rw [hδ_def]; ring
  rw [hε_eq]
  refine CloseTo.of_le_apply (by positivity) fun r => ?_
  have hneS : sampleD hq A B hB u hne hσ r ≠ ⊤ := PMF.apply_ne_top _ r
  have hneD : discreteGaussianCoset A u hne hσ r ≠ ⊤ := PMF.apply_ne_top _ r
  rw [← ENNReal.ofReal_toReal hneS, ← ENNReal.ofReal_toReal hneD, ← ENNReal.ofReal_mul']
  · apply ENNReal.ofReal_le_ofReal
    rw [discreteGaussianCoset_apply]
    have hZ_pos : 0 < ∑' y : Fin m → ℤ, cosetGaussianWeight A u σ y :=
      tsum_cosetGaussianWeight_pos hne hσ
    have hW_nn : 0 ≤ cosetGaussianWeight A u σ r := cosetGaussianWeight_nonneg A u σ r
    have hfrac : (1 - 2 * (m : ℝ) * δ) *
        (cosetGaussianWeight A u σ r / ∑' y : Fin m → ℤ, cosetGaussianWeight A u σ y) ≤
        cosetGaussianWeight A u σ r / (P * (1 + δ) ^ m) := by
      have hpow_pos : 0 < P * (1 + δ) ^ m := mul_pos hP_pos (pow_pos (by linarith) m)
      have h1 : ((1 - δ) / (1 + δ)) ^ m *
          (cosetGaussianWeight A u σ r / ∑' y : Fin m → ℤ, cosetGaussianWeight A u σ y) ≤
          cosetGaussianWeight A u σ r / (P * (1 + δ) ^ m) := by
        rw [div_pow, div_mul_div_comm, div_le_div_iff₀
          (mul_pos (pow_pos (by linarith) m) hZ_pos) hpow_pos]
        calc (1 - δ) ^ m * cosetGaussianWeight A u σ r * (P * (1 + δ) ^ m)
            = cosetGaussianWeight A u σ r * (1 + δ) ^ m * (P * (1 - δ) ^ m) := by ring
          _ ≤ cosetGaussianWeight A u σ r * (1 + δ) ^ m *
                (∑' y : Fin m → ℤ, cosetGaussianWeight A u σ y) := by gcongr
          _ = cosetGaussianWeight A u σ r *
                ((1 + δ) ^ m * ∑' y : Fin m → ℤ, cosetGaussianWeight A u σ y) := by ring
      have h0 := mul_le_mul_of_nonneg_right hbernoulli (div_nonneg hW_nn hZ_pos.le)
      exact h0.trans h1
    exact hfrac.trans (hpt r).1
  · exact ENNReal.toReal_nonneg

/-- **Euclidean norm tail bound for `sampleD`**: if `gramSchmidtNorm B ≤ σ`, then for any `t ≥ 0`,
`Pr_{r ← sampleD}[‖r‖ > t * σ * √m] ≤ 3 * m * exp (-π * t ^ 2 / 2)`. -/
theorem sampleD_norm_tail_le {n m q : ℕ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (B : Matrix (Fin m) (Fin m) ℤ)
    (hB : IsLatticeBasis A B) (u : Fin n → ZMod q)
    (hne : (qArySyndromeCoset A u).Nonempty)
    {σ t : ℝ} (hσ : 0 < σ) (ht : 0 ≤ t) (hmargin : gramSchmidtNorm B ≤ σ) :
    ((sampleD hq A B hB u hne hσ).toOuterMeasure
      {r : Fin m → ℤ | t * σ * Real.sqrt m < ‖intVecToEuclidean r‖}).toReal ≤
      3 * (m : ℝ) * Real.exp (-π * t ^ 2 / 2) := by
  classical
  have hli := colVecs_linearIndependent_of_isLatticeBasis hq hB
  have hbT_ne := gramSchmidtCols_ne_zero_of_isLatticeBasis hq hB
  -- Bound the bad-coordinate event directly inside `kleinStep` by induction on `k`.
  have hstep_tail : ∀ (k : ℕ) (hk : k ≤ m) (c : EuclideanSpace ℝ (Fin m)),
      ((kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k hk c).toOuterMeasure
        {z : Fin k → ℤ | ∃ j : Fin k,
          let idx : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
          t * (σ / ‖gramSchmidtCols B idx‖) <
            |(z j : ℝ) - ⟪kleinResidual hk (colVecs B) c z j, gramSchmidtCols B idx⟫ /
              ‖gramSchmidtCols B idx‖ ^ 2|}).toReal ≤
      3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2) := by
    intro k
    induction k with
    | zero =>
      intro hk c
      simp
    | succ k ih =>
      intro hk c
      set idx : Fin m := ⟨k, hk⟩
      set w : ℝ := σ / ‖gramSchmidtCols B idx‖
      have hw1 : 1 ≤ w := by
        rw [one_le_div (norm_pos_iff.mpr (hbT_ne idx))]
        exact (norm_gramSchmidtCols_le B idx).trans hmargin
      have hwpos : 0 < w := by linarith
      set ctr : ℝ := ⟪c, gramSchmidtCols B idx⟫ / ‖gramSchmidtCols B idx‖ ^ 2
      let badTop : Set ℤ := {zk | t * w < |(zk : ℝ) - ctr|}
      let badRec (zk : ℤ) : Set (Fin k → ℤ) :=
        {prev | ∃ j : Fin k,
          let jidx : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt hk)⟩
          t * (σ / ‖gramSchmidtCols B jidx‖) <
            |(prev j : ℝ) -
              ⟪kleinResidual (Nat.le_of_lt hk) (colVecs B) (c - (zk : ℝ) • colVecs B idx) prev j,
                gramSchmidtCols B jidx⟫ / ‖gramSchmidtCols B jidx‖ ^ 2|}
      -- Event inclusion: a bad coordinate in `Fin (k + 1)` is either `Fin.last k` or in `Fin k`.
      let E : Set (Fin (k + 1) → ℤ) := {z | ∃ j : Fin (k + 1),
        let jidx : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
        t * (σ / ‖gramSchmidtCols B jidx‖) <
          |(z j : ℝ) - ⟪kleinResidual hk (colVecs B) c z j, gramSchmidtCols B jidx⟫ /
            ‖gramSchmidtCols B jidx‖ ^ 2|}
      have hbind : (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne (k + 1) hk c).toOuterMeasure
          E ≤
          (discreteGaussian1D hwpos ctr).toOuterMeasure badTop +
            ∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
              (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk) := by
        rw [kleinStep, PMF.toOuterMeasure_bind_apply]
        have hstep : ∀ zk : ℤ,
            discreteGaussian1D hwpos ctr zk *
              ((kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                (c - (zk : ℝ) • colVecs B idx)).map fun prev =>
                  Fin.snoc (α := fun _ => ℤ) prev zk).toOuterMeasure E ≤
            (if zk ∈ badTop then discreteGaussian1D hwpos ctr zk else 0) +
              discreteGaussian1D hwpos ctr zk *
                (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                  (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk) := by
          intro zk
          by_cases hzk : zk ∈ badTop
          · simp only [hzk, ↓reduceIte]
            have hle1 : ((kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                (c - (zk : ℝ) • colVecs B idx)).map fun prev =>
                  Fin.snoc (α := fun _ => ℤ) prev zk).toOuterMeasure E ≤ 1 :=
              pmf_toOuterMeasure_le_one _ E
            calc discreteGaussian1D hwpos ctr zk * _
                ≤ discreteGaussian1D hwpos ctr zk * 1 := by gcongr
              _ = discreteGaussian1D hwpos ctr zk := mul_one _
              _ ≤ _ := le_self_add
          · simp only [hzk, ↓reduceIte, zero_add]
            gcongr
            rw [PMF.toOuterMeasure_map_apply]
            refine (PMF.toOuterMeasure _).mono fun prev hprev => ?_
            obtain ⟨j, hj⟩ := hprev
            refine Fin.lastCases ?_ (fun i => ?_) j hj
            · intro hlast
              exfalso
              apply hzk
              have hres_last : kleinResidual hk (colVecs B) c
                  (Fin.snoc (α := fun _ => ℤ) prev zk) (Fin.last k) = c := by
                simp only [kleinResidual]
                have hzero : (∑ l : Fin (k + 1),
                    if Fin.last k < l then
                      ((Fin.snoc (α := fun _ => ℤ) prev zk l : ℤ) : ℝ) •
                        colVecs B ⟨l.val, lt_of_lt_of_le l.isLt hk⟩
                    else 0) = 0 :=
                  Finset.sum_eq_zero fun l _ => by simp [not_lt.mpr (Fin.le_last l)]
                rw [hzero, sub_zero]
              simpa [badTop, hres_last, w, ctr, idx] using hlast
            · intro hi
              refine ⟨i, ?_⟩
              have hres : kleinResidual hk (colVecs B) c
                  (Fin.snoc (α := fun _ => ℤ) prev zk) i.castSucc =
                  kleinResidual (Nat.le_of_lt hk) (colVecs B)
                    (c - (zk : ℝ) • colVecs B idx) prev i := by
                simp only [kleinResidual]
                rw [Fin.sum_univ_castSucc]
                have hlt : i.castSucc < Fin.last k := Fin.castSucc_lt_last i
                simp only [hlt, ↓reduceIte, Fin.snoc_last, Fin.val_last]
                have hsum_eq : (∑ l : Fin k,
                    if i.castSucc < l.castSucc then
                      ((Fin.snoc (α := fun _ => ℤ) prev zk l.castSucc : ℤ) : ℝ) •
                        colVecs B ⟨l.castSucc.val, lt_of_lt_of_le l.castSucc.isLt hk⟩
                    else 0) =
                    ∑ l : Fin k,
                      if i < l then
                        (prev l : ℝ) • colVecs B ⟨l.val, lt_of_lt_of_le l.isLt (Nat.le_of_lt hk)⟩
                      else 0 := by
                  refine Finset.sum_congr rfl fun l _ => ?_
                  simp [Fin.castSucc_lt_castSucc_iff]
                rw [hsum_eq, sub_sub, add_comm]
              simpa [hres] using hi
        calc (∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
              ((kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                (c - (zk : ℝ) • colVecs B idx)).map fun prev =>
                  Fin.snoc (α := fun _ => ℤ) prev zk).toOuterMeasure E)
            ≤ ∑' zk : ℤ, ((if zk ∈ badTop then discreteGaussian1D hwpos ctr zk else 0) +
                discreteGaussian1D hwpos ctr zk *
                  (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                    (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk)) :=
              tsum_le_tsum hstep
          _ = (∑' zk : ℤ, if zk ∈ badTop then discreteGaussian1D hwpos ctr zk else 0) +
              (∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
                (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                  (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk)) :=
              tsum_add
          _ = (discreteGaussian1D hwpos ctr).toOuterMeasure badTop + _ := by
              congr 1
              rw [PMF.toOuterMeasure_apply]
              exact tsum_congr fun zk => by simp [Set.indicator]
      -- Bound the top term via `discreteGaussian1D_tail_le` and the recursive term via `ih`.
      have htop_le : ((discreteGaussian1D hwpos ctr).toOuterMeasure badTop).toReal ≤
          3 * Real.exp (-π * t ^ 2 / 2) := by
        have h1 := discreteGaussian1D_tail_le hw1 ctr (mul_nonneg ht hwpos.le)
        have hexp : -π * (t * w) ^ 2 / (2 * w ^ 2) = -π * t ^ 2 / 2 := by
          have hw0 : w ≠ 0 := hwpos.ne'
          field_simp
        rw [hexp] at h1
        exact h1
      have hrec_le : (∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
            (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
              (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk)) ≤
          ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
        calc (∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
              (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk))
            ≤ ∑' zk : ℤ, discreteGaussian1D hwpos ctr zk *
                ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
              refine tsum_le_tsum fun zk => ?_
              gcongr
              have hne : (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne k (Nat.le_of_lt hk)
                  (c - (zk : ℝ) • colVecs B idx)).toOuterMeasure (badRec zk) ≠ ⊤ :=
                ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
              rw [← ENNReal.ofReal_toReal hne]
              exact ENNReal.ofReal_le_ofReal (ih (Nat.le_of_lt hk) _)
          _ = (∑' zk : ℤ, discreteGaussian1D hwpos ctr zk) *
                ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := ENNReal.tsum_mul_right
          _ = ENNReal.ofReal (3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2)) := by
              rw [PMF.tsum_coe, one_mul]
      have htop_enn : (discreteGaussian1D hwpos ctr).toOuterMeasure badTop ≤
          ENNReal.ofReal (3 * Real.exp (-π * t ^ 2 / 2)) := by
        have hne : (discreteGaussian1D hwpos ctr).toOuterMeasure badTop ≠ ⊤ :=
          ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ _)
        rw [← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal htop_le
      have htot := hbind.trans (add_le_add htop_enn hrec_le)
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at htot
      have htot_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot
      rw [ENNReal.toReal_ofReal (by positivity)] at htot_real
      calc _ ≤ 3 * Real.exp (-π * t ^ 2 / 2) + 3 * (k : ℝ) * Real.exp (-π * t ^ 2 / 2) := htot_real
        _ = 3 * ((k + 1 : ℕ) : ℝ) * Real.exp (-π * t ^ 2 / 2) := by push_cast; ring
  -- Now relate `‖t + B z‖ > t * σ * √m` to having some bad coordinate `j : Fin m`.
  rw [sampleD, PMF.toOuterMeasure_map_apply]
  have hsub : (fun z : Fin m → ℤ => hne.some + B *ᵥ z) ⁻¹'
      {r : Fin m → ℤ | t * σ * Real.sqrt m < ‖intVecToEuclidean r‖} ⊆
      {z : Fin m → ℤ | ∃ j : Fin m,
        t * (σ / ‖gramSchmidtCols B j‖) <
          |(z j : ℝ) - ⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean hne.some) z j,
            gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2|} := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    by_contra hall
    push Not at hall
    have hnorm_sq : ‖intVecToEuclidean (hne.some + B *ᵥ z)‖ ^ 2 ≤ (t * σ * Real.sqrt m) ^ 2 := by
      have hvec : intVecToEuclidean (hne.some + B *ᵥ z) =
          (∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some) := by
        rw [intVecToEuclidean_add, intVecToEuclidean_mulVec, sub_neg_eq_add, add_comm]
      rw [hvec, norm_sq_eq_sum_gramSchmidt hli]
      have hgs_eq : ∀ j, gramSchmidt ℝ (colVecs B) j = gramSchmidtCols B j :=
        fun j => (congrFun (gramSchmidtCols_eq B) j).symm
      calc ∑ j : Fin m, (⟪(∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some),
              gramSchmidt ℝ (colVecs B) j⟫ / ‖gramSchmidt ℝ (colVecs B) j‖) ^ 2
          ≤ ∑ _j : Fin m, (t * σ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hcid := klein_coord_identity (colVecs B) (-intVecToEuclidean hne.some) z j
              (by rw [hgs_eq]; exact hbT_ne j)
            have hj := hall j
            rw [← gramSchmidtCols_eq] at hcid
            have hnpos : 0 < ‖gramSchmidtCols B j‖ := norm_pos_iff.mpr (hbT_ne j)
            have habs : |⟪(∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some),
                gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖| ≤ t * σ := by
              have heq : ⟪(∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some),
                  gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ =
                  (⟪(∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some),
                    gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2) * ‖gramSchmidtCols B j‖ := by
                field_simp
              rw [heq, hcid, abs_mul, abs_of_pos hnpos]
              calc |(z j : ℝ) - ⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean hne.some) z j,
                      gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2| * ‖gramSchmidtCols B j‖
                  ≤ (t * (σ / ‖gramSchmidtCols B j‖)) * ‖gramSchmidtCols B j‖ := by gcongr
                _ = t * σ := by field_simp
            have hsq : |⟪(∑ l : Fin m, (z l : ℝ) • colVecs B l) - (-intVecToEuclidean hne.some),
                gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖| ^ 2 ≤ (t * σ) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) habs 2
            simpa [hgs_eq, sq_abs] using hsq
        _ = (m : ℝ) * (t * σ) ^ 2 := by simp
        _ = (t * σ * Real.sqrt m) ^ 2 := by
            conv_rhs => rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
            ring
    have hlt_sq : (t * σ * Real.sqrt m) ^ 2 < ‖intVecToEuclidean (hne.some + B *ᵥ z)‖ ^ 2 :=
      pow_lt_pow_left₀ hz (by positivity) (by norm_num)
    linarith
  let badFinal : Set (Fin m → ℤ) :=
    {z : Fin m → ℤ | ∃ j : Fin m,
      t * (σ / ‖gramSchmidtCols B j‖) <
        |(z j : ℝ) - ⟪kleinResidual le_rfl (colVecs B) (-intVecToEuclidean hne.some) z j,
          gramSchmidtCols B j⟫ / ‖gramSchmidtCols B j‖ ^ 2|}
  have hmono : (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne m le_rfl
      (-intVecToEuclidean hne.some)).toOuterMeasure
        ((fun z : Fin m → ℤ => hne.some + B *ᵥ z) ⁻¹'
          {r : Fin m → ℤ | t * σ * Real.sqrt m < ‖intVecToEuclidean r‖}) ≤
      (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne m le_rfl
        (-intVecToEuclidean hne.some)).toOuterMeasure badFinal :=
    (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne m le_rfl
      (-intVecToEuclidean hne.some)).toOuterMeasure.mono hsub
  have hne_top : (kleinStep (colVecs B) (gramSchmidtCols B) hσ hbT_ne m le_rfl
      (-intVecToEuclidean hne.some)).toOuterMeasure badFinal ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one _ badFinal)
  exact (ENNReal.toReal_mono hne_top hmono).trans
    (hstep_tail m le_rfl (-intVecToEuclidean hne.some))

end Papers.arxiv_2109_15049
