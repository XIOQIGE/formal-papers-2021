module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongfang Xu, Vahid Jamali, Xianghao Yu,
   Derrick Wing Kwan Ng, Robert Schober, "Optimal Resource Allocation Design for Large
   IRS-Assisted SWIPT Systems: A Scalable Optimization Framework", arXiv:2104.03346 (v1),
   https://arxiv.org/abs/2104.03346. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03346.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Matrix, PSD, Rank, and Topological Helpers (`arXiv:2104.03346v1`)

Reusable positive-semidefinite, Cauchy–Schwarz (`dotProduct_mulVec_self_eq_re`,
`psd_cauchy_schwarz`), big-M entry-bound (`psd_bigM_bounds`,
`entry_bounds_of_posSemidef_le_smul_one`), rank-at-most-1 minor (`matrix_rank_le_one_iff`),
`Fin 1`/`Fin 2` sum/PSD (`option_fin1_sum`, `fin1_erase_sum`, `psd_fin2_offDiag_bound`), and
topological closedness lemmas shared across `ProblemTransform`, `RankOneSDR`,
`Theorem1Counterexamples`, `PenaltyMethod`, and `BranchAndBoundModel`.
-/

public section

namespace Papers.arxiv_2104_03346

open scoped BigOperators ComplexConjugate ComplexOrder Matrix

/-! ## Hermitian & PSD Algebra Helpers -/

lemma isHermitian_ofReal_smul {ιA : Type*} {a : ℝ} {A : Matrix ιA ιA ℂ}
    (hA : A.IsHermitian) : ((a : ℂ) • A).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, hA.apply i j]

lemma isHermitian_real_smul_add {ιA : Type*} {a c : ℝ} {M N : Matrix ιA ιA ℂ}
    (hM : M.IsHermitian) (hN : N.IsHermitian) :
    ((a : ℂ) • M + (c : ℂ) • N).IsHermitian := by
  ext i j
  have hMi : conj (M j i) = M i j := congr_fun (congr_fun hM i) j
  have hNi : conj (N j i) = N i j := congr_fun (congr_fun hN i) j
  simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
  rw [hMi, hNi]; ring

lemma posSemidef_ofReal_smul {ιA : Type*} {a : ℝ} (ha : 0 ≤ a)
    {A : Matrix ιA ιA ℂ} (hA : A.PosSemidef) : ((a : ℂ) • A).PosSemidef :=
  hA.smul (Complex.nonneg_iff.mpr ⟨ha, rfl⟩)

lemma posSemidef_real_smul_add {ιA : Type*} [Finite ιA] {a c : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) {M N : Matrix ιA ιA ℂ}
    (hM : M.PosSemidef) (hN : N.PosSemidef) :
    ((a : ℂ) • M + (c : ℂ) • N).PosSemidef := by
  have := Fintype.ofFinite ιA
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_real_smul_add hM.isHermitian hN.isHermitian, fun v ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)
  have h2 := Complex.nonneg_iff.mp (hN.dotProduct_mulVec_nonneg v)
  rw [Complex.nonneg_iff]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.add_im, Complex.im_ofReal_mul]
  exact ⟨add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hc h2.1), by rw [← h1.2, ← h2.2]; ring⟩

lemma posSemidef_one {ιA : Type*} [DecidableEq ιA] :
    (1 : Matrix ιA ιA ℂ).PosSemidef := by
  rw [← Matrix.diagonal_one]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ zero_le_one

lemma sum_posSemidef {ιA κ : Type*} (s : Finset κ)
    (f : κ → Matrix ιA ιA ℂ) (hf : ∀ i ∈ s, (f i).PosSemidef) :
    (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma posSemidef_trace_smul_one_sub {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {M : Matrix ιA ιA ℂ} (hM : M.PosSemidef) :
    ((M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef := by
  have hH : M.IsHermitian := hM.isHermitian
  let U : Matrix ιA ιA ℂ := Matrix.IsHermitian.eigenvectorUnitary hH
  let ev : ιA → ℝ := Matrix.IsHermitian.eigenvalues hH
  have hev0 : ∀ i, 0 ≤ ev i := (Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg hH).mp hM
  have htr : M.trace.re = ∑ i, ev i := by
    simpa [ev, Complex.re_sum] using
      congr_arg Complex.re (Matrix.IsHermitian.trace_eq_sum_eigenvalues hH)
  have hev_le : ∀ i, ev i ≤ M.trace.re := fun i ↦ by
    rw [htr]; exact Finset.single_le_sum (fun j _ ↦ hev0 j) (Finset.mem_univ i)
  have hD : (Matrix.diagonal (fun i ↦ ((M.trace.re - ev i : ℝ) : ℂ))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun i ↦
      Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hev_le i), rfl⟩
  have hdiff : (M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) - M =
      U * Matrix.diagonal (fun i ↦ ((M.trace.re - ev i : ℝ) : ℂ)) * Uᴴ := by
    have hMspec : M = Unitary.conjStarAlgAut ℂ _ (Matrix.IsHermitian.eigenvectorUnitary hH)
        (Matrix.diagonal (RCLike.ofReal ∘ ev)) := Matrix.IsHermitian.spectral_theorem hH
    have h1 : (M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) =
        Unitary.conjStarAlgAut ℂ _ (Matrix.IsHermitian.eigenvectorUnitary hH)
          ((M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ)) := by rw [map_smul, map_one]
    have hsub : (M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) - M =
        Unitary.conjStarAlgAut ℂ _ (Matrix.IsHermitian.eigenvectorUnitary hH)
          ((M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) - Matrix.diagonal (RCLike.ofReal ∘ ev)) := by
      rw [map_sub, ← h1, ← hMspec]
    rw [hsub, Unitary.conjStarAlgAut_apply]
    change U * ((M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) -
        Matrix.diagonal (RCLike.ofReal ∘ ev)) * star U = _
    rw [Matrix.star_eq_conjTranspose U]
    congr 2
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    ext i; simp [Function.comp]
  rw [hdiff]; exact hD.mul_mul_conjTranspose_same U

lemma posSemidef_smul_one_sub_of_trace_le {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    {M : Matrix ιA ιA ℂ} (hM : M.PosSemidef) {c : ℝ} (hc : M.trace.re ≤ c) :
    ((c : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef := by
  have hsplit : (c : ℂ) • (1 : Matrix ιA ιA ℂ) - M =
      ((c - M.trace.re : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) +
        ((M.trace.re : ℂ) • (1 : Matrix ιA ιA ℂ) - M) := by
    push_cast; rw [sub_smul]; abel
  rw [hsplit]
  exact (posSemidef_ofReal_smul (sub_nonneg.mpr hc) posSemidef_one).add
    (posSemidef_trace_smul_one_sub hM)

/-- Antisymmetry of the Loewner positive-semidefinite cone: `0 ⪯ A` and `0 ⪯ -A` imply `A = 0`. -/
theorem eq_zero_of_posSemidef_of_neg_posSemidef {ιA : Type*} [Finite ιA]
    {A : Matrix ιA ιA ℂ} (hA : A.PosSemidef) (hneg : (-A).PosSemidef) : A = 0 := by
  have := Fintype.ofFinite ιA
  have h1 : (0 : ℂ) ≤ A.trace := hA.trace_nonneg
  have h2 : (0 : ℂ) ≤ (-A).trace := hneg.trace_nonneg
  rw [Matrix.trace_neg] at h2
  have hle : A.trace ≤ 0 := by
    rw [Complex.nonneg_iff] at h2
    simp only [Complex.neg_re, Complex.neg_im] at h2
    exact Complex.nonpos_iff.mpr ⟨by linarith, by linarith⟩
  exact hA.trace_eq_zero_iff.mp (le_antisymm hle h1)

/-- For any real scalar `β`, the four big-M PSD inequalities automatically imply
`0 ⪯ M ⪯ P^{max} I` and `M̂ ⪯ P^{max} I`. -/
theorem psd_bigM_bounds {ιA : Type*} [DecidableEq ιA]
    {pMax β : ℝ} {M M_hat : Matrix ιA ιA ℂ}
    (h1 : (((β * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat).PosSemidef)
    (h2 : (M_hat - (M - (((1 - β) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef)
    (h3 : (M - M_hat).PosSemidef)
    (h4 : M_hat.PosSemidef) :
    M.PosSemidef ∧
    (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef ∧
    (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat).PosSemidef := by
  have hM : M.PosSemidef := by
    have heq : (M - M_hat) + M_hat = M := sub_add_cancel M M_hat
    simpa only [heq] using h3.add h4
  have hMpMax : (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef := by
    have heq :
        (((β * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat) +
          (M_hat - (M - (((1 - β) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))) =
          ((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      split_ifs <;> push_cast <;> ring
    simpa only [heq] using h1.add h2
  have hMhatpMax : (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat).PosSemidef := by
    have heq :
        (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M) + (M - M_hat) =
          ((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M_hat := by
      abel
    simpa only [heq] using hMpMax.add h3
  exact ⟨hM, hMpMax, hMhatpMax⟩

lemma bigM_mix_psd {ιA : Type*} [Finite ιA] [DecidableEq ιA]
    {pMax a c β₁ β₂ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hac : a + c = 1)
    {M₁ M₂ Mhat₁ Mhat₂ : Matrix ιA ιA ℂ}
    (hx : (((β₁ * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - Mhat₁).PosSemidef ∧
      (Mhat₁ - (M₁ - (((1 - β₁) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
      (M₁ - Mhat₁).PosSemidef ∧ Mhat₁.PosSemidef)
    (hy : (((β₂ * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - Mhat₂).PosSemidef ∧
      (Mhat₂ - (M₂ - (((1 - β₂) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
      (M₂ - Mhat₂).PosSemidef ∧ Mhat₂.PosSemidef) :
    ((((a * β₁ + c * β₂) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) -
      ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂)).PosSemidef ∧
    (((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂) - (((a : ℂ) • M₁ + (c : ℂ) • M₂) -
      (((1 - (a * β₁ + c * β₂)) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
    (((a : ℂ) • M₁ + (c : ℂ) • M₂) - ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂)).PosSemidef ∧
    ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂).PosSemidef := by
  have hacC : (a : ℂ) + (c : ℂ) = 1 := by exact_mod_cast hac
  have heq1 : (((a * β₁ + c * β₂) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) -
      ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂) =
      (a : ℂ) • (((β₁ * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - Mhat₁) +
      (c : ℂ) • (((β₂ * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - Mhat₂) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]; split_ifs <;> push_cast <;> ring
  have heq2 : ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂) - (((a : ℂ) • M₁ + (c : ℂ) • M₂) -
      (((1 - (a * β₁ + c * β₂)) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ)) =
      (a : ℂ) • (Mhat₁ - (M₁ - (((1 - β₁) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))) +
      (c : ℂ) • (Mhat₂ - (M₂ - (((1 - β₂) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))) := by
    ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    split_ifs <;> [ (push_cast; linear_combination -(pMax : ℂ) * hacC); (push_cast; ring) ]
  have heq3 : ((a : ℂ) • M₁ + (c : ℂ) • M₂) - ((a : ℂ) • Mhat₁ + (c : ℂ) • Mhat₂) =
      (a : ℂ) • (M₁ - Mhat₁) + (c : ℂ) • (M₂ - Mhat₂) := by rw [smul_sub, smul_sub]; abel
  exact ⟨heq1 ▸ posSemidef_real_smul_add ha hc hx.1 hy.1,
    heq2 ▸ posSemidef_real_smul_add ha hc hx.2.1 hy.2.1,
    heq3 ▸ posSemidef_real_smul_add ha hc hx.2.2.1 hy.2.2.1,
    posSemidef_real_smul_add ha hc hx.2.2.2 hy.2.2.2⟩

/-! ## Sesquilinear Dot Products & PSD Cauchy–Schwarz -/

lemma dotProduct_mulVec_conj_eq {ιA : Type*} [Fintype ιA]
    {H : Matrix ιA ιA ℂ} (hH : H.IsHermitian) (u v : ιA → ℂ) :
    conj (star u ⬝ᵥ H.mulVec v) = star v ⬝ᵥ H.mulVec u := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul,
    starRingEnd_self_apply]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : conj (H i j) = H j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq j) i
  rw [hij]; ring

lemma dotProduct_mulVec_self_im {ιA : Type*} [Fintype ιA]
    {H : Matrix ιA ιA ℂ} (hH : H.IsHermitian) (x : ιA → ℂ) :
    (star x ⬝ᵥ H.mulVec x).im = 0 := by
  have him : -(star x ⬝ᵥ H.mulVec x).im = (star x ⬝ᵥ H.mulVec x).im := by
    simpa using congr_arg Complex.im (dotProduct_mulVec_conj_eq hH x x)
  linarith

lemma dotProduct_mulVec_self_eq_re {ιA : Type*} [Fintype ιA]
    {H : Matrix ιA ιA ℂ} (hH : H.IsHermitian) (x : ιA → ℂ) :
    star x ⬝ᵥ H.mulVec x = ((star x ⬝ᵥ H.mulVec x).re : ℂ) :=
  Complex.ext rfl (dotProduct_mulVec_self_im hH x)

lemma dotProduct_mulVec_add_smul {ιA : Type*} [Fintype ιA]
    (M : Matrix ιA ιA ℂ) (c d : ℂ) (u v : ιA → ℂ) :
    star (c • u + d • v) ⬝ᵥ M.mulVec (c • u + d • v) =
      conj c * c * (star u ⬝ᵥ M.mulVec u) + conj c * d * (star u ⬝ᵥ M.mulVec v) +
        conj d * c * (star v ⬝ᵥ M.mulVec u) + conj d * d * (star v ⬝ᵥ M.mulVec v) := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, star_add, star_smul, Complex.star_def, smul_eq_mul]
  ring

lemma star_mulVec_dotProduct_eq {ιA : Type*} [Fintype ιA]
    {H : Matrix ιA ιA ℂ} (hH : H.IsHermitian) (u v : ιA → ℂ) :
    star (H.mulVec u) ⬝ᵥ v = star u ⬝ᵥ H.mulVec v := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Complex.star_def, map_sum, map_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : conj (H i j) = H j i := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hH.eq j) i
  rw [hij]; ring

lemma dotProduct_outerProd_mulVec {ιA : Type*} [Fintype ιA]
    (w : EuclideanSpace ℂ ιA) (x : ιA → ℂ) :
    star x ⬝ᵥ (outerProd w).mulVec x = (star x ⬝ᵥ w.ofLp) * (star w.ofLp ⬝ᵥ x) := by
  simp only [dotProduct, Matrix.mulVec, outerProd_apply, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

lemma psd_cauchy_schwarz {ιA : Type*} [Fintype ιA]
    {M : Matrix ιA ιA ℂ} (hM : M.PosSemidef) (h x : ιA → ℂ) :
    Complex.normSq (star h ⬝ᵥ M.mulVec x) ≤
      (star h ⬝ᵥ M.mulVec h).re * (star x ⬝ᵥ M.mulVec x).re := by
  set d : ℝ := (star h ⬝ᵥ M.mulVec h).re
  set a : ℝ := (star x ⬝ᵥ M.mulVec x).re
  set z : ℂ := star h ⬝ᵥ M.mulVec x
  have hd0 : 0 ≤ d := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg h)).1
  have ha0 : 0 ≤ a := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1
  have hxh : star x ⬝ᵥ M.mulVec h = conj z :=
    (dotProduct_mulVec_conj_eq hM.isHermitian h x).symm
  have hhh : star h ⬝ᵥ M.mulVec h = (d : ℂ) := dotProduct_mulVec_self_eq_re hM.isHermitian h
  have hxx : star x ⬝ᵥ M.mulVec x = (a : ℂ) := dotProduct_mulVec_self_eq_re hM.isHermitian x
  have hzz : z * conj z = (Complex.normSq z : ℂ) := Complex.mul_conj z
  have hzc : conj z * z = (Complex.normSq z : ℂ) := by rw [mul_comm, Complex.mul_conj]
  by_cases hzd : d = 0
  · have hns : Complex.normSq z = 0 := by
      by_contra hnz
      have hpos : 0 < Complex.normSq z :=
        lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hnz)
      set r : ℝ := -1 / (a + 1)
      have hquad : 0 ≤ (star ((1 : ℂ) • h + ((r : ℂ) * conj z) • x) ⬝ᵥ
          M.mulVec ((1 : ℂ) • h + ((r : ℂ) * conj z) • x)).re :=
        (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg _)).1
      have hcalc : star ((1 : ℂ) • h + ((r : ℂ) * conj z) • x) ⬝ᵥ
            M.mulVec ((1 : ℂ) • h + ((r : ℂ) * conj z) • x) =
          ((2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * a : ℝ) : ℂ) := by
        rw [dotProduct_mulVec_add_smul, hhh, hxx, hxh]
        rw [show star h ⬝ᵥ M.mulVec x = z from rfl, hzd]
        simp only [map_one, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
        rw [show (1 : ℂ) * ((r : ℂ) * conj z) * z = (r : ℂ) * (conj z * z) by ring,
          show (r : ℂ) * z * 1 * conj z = (r : ℂ) * (z * conj z) by ring,
          show (r : ℂ) * z * ((r : ℂ) * conj z) * (a : ℂ) =
            (r : ℂ) ^ 2 * (z * conj z) * (a : ℂ) by ring, hzz, hzc]
        push_cast; ring
      rw [hcalc, Complex.ofReal_re] at hquad
      have hr : r < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
      have h2 : 0 < 2 + r * a := by
        rw [show 2 + r * a = (a + 2) / (a + 1) by dsimp only [r]; field_simp; ring]; positivity
      have hneg : 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * a < 0 := by
        rw [show 2 * r * Complex.normSq z + r ^ 2 * Complex.normSq z * a =
            Complex.normSq z * r * (2 + r * a) by ring]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpos hr) h2
      linarith
    rw [hns, hzd, zero_mul]
  · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hzd)
    have hv : 0 ≤ (star ((d : ℂ) • x + (-z) • h) ⬝ᵥ M.mulVec ((d : ℂ) • x + (-z) • h)).re :=
      (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg _)).1
    have hv_eq : star ((d : ℂ) • x + (-z) • h) ⬝ᵥ M.mulVec ((d : ℂ) • x + (-z) • h) =
        ((d * (d * a - Complex.normSq z) : ℝ) : ℂ) := by
      rw [dotProduct_mulVec_add_smul, hhh, hxx, hxh, show star h ⬝ᵥ M.mulVec x = z from rfl]
      simp only [map_neg, Complex.conj_ofReal]
      rw [show (d : ℂ) * (-z) * conj z = -(d : ℂ) * (z * conj z) by ring,
        show (-conj z) * (d : ℂ) * z = -(d : ℂ) * (conj z * z) by ring,
        show (-conj z) * (-z) * (d : ℂ) = (d : ℂ) * (z * conj z) by ring, hzz, hzc]
      push_cast; ring
    rw [hv_eq, Complex.ofReal_re] at hv; nlinarith

/-! ## Matrix Entry Bounds, Rank Minors, and Channel Trace Linearity -/

private lemma single_dotProduct_mulVec_single {ιA : Type*} [Fintype ιA] [DecidableEq ιA]
    (a b : ιA) (α β : ℂ) (M : Matrix ιA ιA ℂ) :
    (Pi.single a α : ιA → ℂ) ⬝ᵥ M.mulVec (Pi.single b β) = α * M a b * β := by
  simp only [dotProduct, Matrix.mulVec, Pi.single_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

lemma entry_bounds_of_posSemidef_le_smul_one {ιA : Type*} [Finite ιA] [DecidableEq ιA]
    {pMax : ℝ} {M : Matrix ιA ιA ℂ} (hM0 : M.PosSemidef)
    (hMp : (((pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - M).PosSemidef) (i j : ιA) :
    |(M i j).re| ≤ max 0 pMax ∧ |(M i j).im| ≤ max 0 pMax := by
  have := Fintype.ofFinite ιA
  have hHerm : M.IsHermitian := hM0.isHermitian
  have hQuad0 : ∀ v : ιA → ℂ, 0 ≤ (star v ⬝ᵥ M.mulVec v).re :=
    fun v ↦ (Complex.nonneg_iff.mp (hM0.dotProduct_mulVec_nonneg v)).1
  have hQuad1 : ∀ v : ιA → ℂ,
      0 ≤ (star v ⬝ᵥ (((pMax : ℂ) • (1 : Matrix ιA ιA ℂ)) - M).mulVec v).re :=
    fun v ↦ (Complex.nonneg_iff.mp (hMp.dotProduct_mulVec_nonneg v)).1
  have hstar_single : ∀ a (α : ℂ),
      star (Pi.single a α : ιA → ℂ) = Pi.single a (conj α) := fun a α ↦ by
    ext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
  have hDiagIm : ∀ a : ιA, (M a a).im = 0 := fun a ↦ by
    have hq := (Complex.nonneg_iff.mp (hM0.dotProduct_mulVec_nonneg (Pi.single a 1))).2
    rw [hstar_single a 1, map_one, single_dotProduct_mulVec_single, one_mul, mul_one] at hq
    exact hq.symm
  have hDiag : ∀ a : ιA, 0 ≤ (M a a).re ∧ (M a a).re ≤ pMax := fun a ↦ by
    have h0 := hQuad0 (Pi.single a 1)
    rw [hstar_single a 1, map_one, single_dotProduct_mulVec_single, one_mul, mul_one] at h0
    have h1 := hQuad1 (Pi.single a 1)
    rw [hstar_single a 1, map_one, single_dotProduct_mulVec_single, one_mul, mul_one] at h1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ↓reduceIte,
      mul_one, Complex.sub_re, Complex.ofReal_re] at h1
    exact ⟨h0, by linarith⟩
  have hp : pMax ≤ max 0 pMax := le_max_right 0 pMax
  by_cases hij : i = j
  · subst hij; rw [hDiagIm i, abs_zero, abs_of_nonneg (hDiag i).1]
    exact ⟨(hDiag i).2.trans hp, (hDiag i).1.trans ((hDiag i).2.trans hp)⟩
  · have hPos : ∀ α : ℂ,
        0 ≤ (M i i + α * M i j + conj α * conj (M i j) + (conj α * α) * M j j).re := fun α ↦ by
      have hji : M j i = conj (M i j) := (hHerm.apply j i).symm
      have hst : star ((Pi.single i (1 : ℂ) : ιA → ℂ) + Pi.single j α) =
          Pi.single i 1 + Pi.single j (conj α) := by
        rw [star_add, hstar_single i 1, hstar_single j α, map_one]
      have hq := hQuad0 (Pi.single i 1 + Pi.single j α)
      rw [hst, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
        single_dotProduct_mulVec_single, single_dotProduct_mulVec_single,
        single_dotProduct_mulVec_single, single_dotProduct_mulVec_single, hji] at hq
      have heq : 1 * M i i * 1 + 1 * M i j * α +
          (conj α * conj (M i j) * 1 + conj α * M j j * α) =
          M i i + α * M i j + conj α * conj (M i j) + (conj α * α) * M j j := by ring
      rwa [← heq]
    have h1 := hPos 1; have hm1 := hPos (-1)
    have hI := hPos Complex.I; have hmI := hPos (-Complex.I)
    simp only [map_one, one_mul, mul_one, Complex.add_re, Complex.conj_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, map_neg, neg_mul, mul_neg, neg_neg, Complex.neg_re,
      Complex.conj_I, Complex.conj_im, hDiagIm j, mul_zero, sub_zero, zero_mul] at h1 hm1 hI hmI
    have := (hDiag i).2; have := (hDiag j).2
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma matrix_rank_le_one_iff {ιA : Type*} [Fintype ιA] (A : Matrix ιA ιA ℂ) :
    A.rank ≤ 1 ↔ ∀ i₁ i₂ j₁ j₂ : ιA, A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁ := by
  constructor
  · intro hr i₁ i₂ j₁ j₂
    rw [Matrix.rank_eq_finrank_span_cols] at hr
    let S := Submodule.span ℂ (Set.range A.col)
    have hNotIndep : ¬ LinearIndependent ℂ
        ![(⟨A.col j₁, Submodule.subset_span ⟨j₁, rfl⟩⟩ : S),
          ⟨A.col j₂, Submodule.subset_span ⟨j₂, rfl⟩⟩] := fun hInd ↦ by
      have hcard := hInd.fintype_card_le_finrank
      simp only [Fintype.card_fin] at hcard; dsimp only [S] at hcard; omega
    obtain ⟨c, hsum, k, hk⟩ := Fintype.not_linearIndependent_iff.mp hNotIndep
    have hsum' : c 0 • A.col j₁ + c 1 • A.col j₂ = 0 := by
      simpa [Fin.sum_univ_two] using congr_arg Subtype.val hsum
    have hr1 : c 0 * A i₁ j₁ + c 1 * A i₁ j₂ = 0 := by
      simpa [Matrix.col_apply] using congr_fun hsum' i₁
    have hr2 : c 0 * A i₂ j₁ + c 1 * A i₂ j₂ = 0 := by
      simpa [Matrix.col_apply] using congr_fun hsum' i₂
    fin_cases k
    · change c 0 ≠ 0 at hk; apply mul_left_cancel₀ hk
      linear_combination A i₂ j₂ * hr1 - A i₁ j₂ * hr2
    · change c 1 ≠ 0 at hk; apply mul_left_cancel₀ hk
      linear_combination A i₁ j₁ * hr2 - A i₂ j₁ * hr1
  · intro hdet
    by_cases h0 : A = 0
    · simp [h0]
    · obtain ⟨i₀, j₀, hij⟩ : ∃ i₀ j₀, A i₀ j₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (Matrix.ext hall)
      have hEq : A = Matrix.vecMulVec (fun i ↦ A i j₀) (fun j ↦ A i₀ j / A i₀ j₀) := by
        ext i j; simp only [Matrix.vecMulVec_apply]; field_simp [hij]; exact (hdet i i₀ j₀ j).symm
      exact hEq ▸ Matrix.rank_vecMulVec_le _ _

lemma channelTraceTerm_add {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (A B : Matrix ιA ιA ℂ) :
    channelTraceTerm h₁ h₂ (A + B) =
      channelTraceTerm h₁ h₂ A + channelTraceTerm h₁ h₂ B := by
  simp_rw [channelTraceTerm_eq_quadForm_re, quadForm_add, Complex.add_re]

lemma channelTraceTerm_zero {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) : channelTraceTerm h₁ h₂ 0 = 0 := by
  rw [channelTraceTerm_eq_quadForm_re, quadForm_def]; simp

lemma channelTraceTerm_mix {ιA : Type*} [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) (a c : ℝ) (M N : Matrix ιA ιA ℂ) :
    channelTraceTerm h₁ h₂ ((a : ℂ) • M + (c : ℂ) • N) =
      a * channelTraceTerm h₁ h₂ M + c * channelTraceTerm h₁ h₂ N := by
  simp only [channelTraceTerm_eq_quadForm_re, quadForm_def, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

lemma sum_channelTraceTerm_mix {ιA ιS ιT : Type*} [Fintype ιA] [Fintype ιS] [Fintype ιT]
    (h : ιS → Option ιT → EuclideanSpace ℂ ιA) (a c : ℝ)
    (M N : ιS → Option ιT → ιS → Option ιT → Matrix ιA ιA ℂ) :
    (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (h s t) (h p q) ((a : ℂ) • M s t p q + (c : ℂ) • N s t p q)) =
    a * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (h s t) (h p q) (M s t p q)) +
    c * (∑ s : ιS, ∑ t : Option ιT, ∑ p : ιS, ∑ q : Option ιT,
      channelTraceTerm (h s t) (h p q) (N s t p q)) := by
  simp_rw [channelTraceTerm_mix, Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ## Topology & Closedness Helpers -/

lemma continuous_sum {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) (f : ι → α → M)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    exact ((hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr
      fun a ↦ (Finset.sum_insert (f := fun x ↦ f x a) hi).symm

lemma continuous_matrix_entry {X ιA : Type*} [TopologicalSpace X]
    (i j : ιA) {f : X → Matrix ιA ιA ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ f x i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp hf)

lemma continuous_channelTraceTerm_comp {X ιA : Type*} [TopologicalSpace X] [Fintype ιA]
    (h₁ h₂ : EuclideanSpace ℂ ιA) {f : X → Matrix ιA ιA ℂ} (hf : Continuous f) :
    Continuous (fun x ↦ channelTraceTerm h₁ h₂ (f x)) := by
  simp_rw [channelTraceTerm_eq_quadForm_re, quadForm_def, dotProduct, Matrix.mulVec]
  refine Complex.continuous_re.comp (continuous_sum Finset.univ _ fun a _ ↦ ?_)
  exact continuous_const.mul (continuous_sum Finset.univ _ fun b _ ↦
    (continuous_matrix_entry a b hf).mul continuous_const)

lemma isClosed_forall {α ι : Type*} [TopologicalSpace α] {P : α → ι → Prop}
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} :=
  (show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext x; simp) ▸ isClosed_iInter h

lemma isClosed_and {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∧ Q x} :=
  (show {x | P x ∧ Q x} = {x | P x} ∩ {x | Q x} by ext x; simp) ▸ hP.inter hQ

lemma isClosed_or {α : Type*} [TopologicalSpace α] {P Q : α → Prop}
    (hP : IsClosed {x | P x}) (hQ : IsClosed {x | Q x}) : IsClosed {x | P x ∨ Q x} :=
  (show {x | P x ∨ Q x} = {x | P x} ∪ {x | Q x} by ext x; simp) ▸ hP.union hQ

lemma isClosed_isHermitian {X ιA : Type*} [TopologicalSpace X]
    {f : X → Matrix ιA ιA ℂ} (hf : Continuous f) : IsClosed {x | (f x).IsHermitian} := by
  rw [show {x | (f x).IsHermitian} = {x | ∀ i j, conj (f x j i) = f x i j} by
    ext x; simp [Matrix.IsHermitian, ← Matrix.ext_iff]]
  exact isClosed_forall fun i ↦ isClosed_forall fun j ↦
    isClosed_eq (Complex.continuous_conj.comp (continuous_matrix_entry j i hf))
      (continuous_matrix_entry i j hf)

lemma isClosed_posSemidef {X ιA : Type*} [TopologicalSpace X] [Finite ιA]
    {f : X → Matrix ιA ιA ℂ} (hf : Continuous f) : IsClosed {x | (f x).PosSemidef} := by
  have := Fintype.ofFinite ιA
  have heq : {x | (f x).PosSemidef} = {x | (f x).IsHermitian ∧
      ∀ v : ιA → ℂ, 0 ≤ (star v ⬝ᵥ (f x).mulVec v).re ∧
        (star v ⬝ᵥ (f x).mulVec v).im = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Matrix.posSemidef_iff_dotProduct_mulVec, Complex.nonneg_iff]
    exact ⟨fun ⟨hH, hQ⟩ ↦ ⟨hH, fun v ↦ ⟨(hQ v).1, (hQ v).2.symm⟩⟩,
      fun ⟨hH, hQ⟩ ↦ ⟨hH, fun v ↦ ⟨(hQ v).1, (hQ v).2.symm⟩⟩⟩
  rw [heq]
  refine isClosed_and (isClosed_isHermitian hf) (isClosed_forall fun v ↦ ?_)
  have hDot : Continuous (fun x ↦ star v ⬝ᵥ (f x).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec]
    exact continuous_sum Finset.univ _ fun a _ ↦ continuous_const.mul
      (continuous_sum Finset.univ _ fun b _ ↦
        (continuous_matrix_entry a b hf).mul continuous_const)
  exact isClosed_and (isClosed_le continuous_const (Complex.continuous_re.comp hDot))
    (isClosed_eq (Complex.continuous_im.comp hDot) continuous_const)

lemma isClosed_bigM_cell {X ιA : Type*} [TopologicalSpace X] [Finite ιA] [DecidableEq ιA]
    (pMax : ℝ) {f fh : X → Matrix ιA ιA ℂ} {hb : X → ℝ}
    (hf : Continuous f) (hfh : Continuous fh) (hbc : Continuous hb) :
    IsClosed {x |
      (((hb x * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ) - fh x).PosSemidef ∧
      (fh x - (f x - (((1 - hb x) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ))).PosSemidef ∧
      (f x - fh x).PosSemidef ∧ (fh x).PosSemidef} := by
  have hc1 : Continuous (fun x ↦ ((hb x * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ)) :=
    (Complex.continuous_ofReal.comp (hbc.mul continuous_const)).smul continuous_const
  have hc2 : Continuous (fun x ↦ (((1 - hb x) * pMax : ℝ) : ℂ) • (1 : Matrix ιA ιA ℂ)) :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub hbc).mul continuous_const)).smul continuous_const
  exact isClosed_and (isClosed_posSemidef (hc1.sub hfh))
    (isClosed_and (isClosed_posSemidef (hfh.sub (hf.sub hc2)))
      (isClosed_and (isClosed_posSemidef (hf.sub hfh)) (isClosed_posSemidef hfh)))

lemma option_fin1_sum {α : Type*} [AddCommMonoid α] (f : Option (Fin 1) → α) :
    ∑ t : Option (Fin 1), f t = f none + f (some 0) := by
  rw [Fintype.sum_option, Fin.sum_univ_one]

lemma fin1_erase_sum {α : Type*} [AddCommMonoid α] (k : Fin 1) (f : Fin 1 → α) :
    (∑ r ∈ Finset.univ.erase k, f r) = 0 := by
  fin_cases k; simp

lemma psd_fin2_offDiag_bound {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M.PosSemidef) :
    0 ≤ (M 0 0).re ∧ 0 ≤ (M 1 1).re ∧
      Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re ∧
      (M 0 1).re ≤ (1 / 2 : ℝ) * (M.trace).re ∧
      -(M 0 1).re ≤ (1 / 2 : ℝ) * (M.trace).re := by
  have h00 : 0 ≤ (M 0 0).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).1
  have h11 : 0 ≤ (M 1 1).re := (Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).1
  have hcs := psd_cauchy_schwarz hM ![1, 0] ![0, 1]
  have h01 : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ M.mulVec ![0, 1] = M 0 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have he0 : star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ M.mulVec ![1, 0] = M 0 0 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have he1 : star (![0, 1] : Fin 2 → ℂ) ⬝ᵥ M.mulVec ![0, 1] = M 1 1 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [h01, he0, he1] at hcs
  have hre_sq : (M 0 1).re ^ 2 ≤ Complex.normSq (M 0 1) := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg (M 0 1).im]
  have htr : (M.trace).re = (M 0 0).re + (M 1 1).re := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re]
  have hhalf : (M 0 0).re * (M 1 1).re ≤ ((1 / 2 : ℝ) * (M.trace).re) ^ 2 := by
    rw [htr]; nlinarith [sq_nonneg ((M 0 0).re - (M 1 1).re)]
  have hsq : (M 0 1).re ^ 2 ≤ ((1 / 2 : ℝ) * (M.trace).re) ^ 2 := hre_sq.trans (hcs.trans hhalf)
  have htr0 : 0 ≤ (1 / 2 : ℝ) * (M.trace).re := by rw [htr]; linarith
  exact ⟨h00, h11, hcs, by nlinarith, by nlinarith⟩

lemma psd_fin2_diag_zero_of_entry_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) (h00 : (M 0 0).re = 0 ∨ (M 1 1).re = 0) :
    M 0 1 = 0 ∧ M 1 0 = 0 ∧ (M 0 0).im = 0 ∧ (M 1 1).im = 0 := by
  obtain ⟨_, _, hcs, _, _⟩ := psd_fin2_offDiag_bound hM
  have hns : Complex.normSq (M 0 1) = 0 := by
    have h0 := Complex.normSq_nonneg (M 0 1)
    rcases h00 with h | h <;> simp only [h, zero_mul, mul_zero] at hcs <;> linarith
  have h01 : M 0 1 = 0 := Complex.normSq_eq_zero.mp hns
  have h10 : M 1 0 = 0 := by
    have hconj : conj (M 0 1) = M 1 0 := by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun hM.isHermitian.eq 1) 0
    rw [← hconj, h01, map_zero]
  exact ⟨h01, h10, ((Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))).2).symm,
    ((Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))).2).symm⟩

lemma psd_fin2_eq_zero_of_trace_re_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) (htr : (M.trace).re = 0) : M = 0 := by
  obtain ⟨h00, h11, _, _, _⟩ := psd_fin2_offDiag_bound hM
  have htr' : (M 0 0).re + (M 1 1).re = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] using htr
  have h00_0 : (M 0 0).re = 0 := by linarith
  have h11_0 : (M 1 1).re = 0 := by linarith
  obtain ⟨h01, h10, him0, him1⟩ := psd_fin2_diag_zero_of_entry_zero hM (Or.inl h00_0)
  ext i j; fin_cases i <;> fin_cases j
  · simpa using Complex.ext h00_0 him0
  · simpa using h01
  · simpa using h10
  · simpa using Complex.ext h11_0 him1

end Papers.arxiv_2104_03346
