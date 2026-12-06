module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaik Basheeruddin Shah, Vijay Kumar
   Chakka, Arikatla Satyanarayana Reddy, "Orthogonal and Non-Orthogonal Signal Representations
   Using New Transformation Matrices Having NPM Structure", arXiv:2107.06173 (v1),
   https://arxiv.org/abs/2107.06173, DOI: https://doi.org/10.1109/TSP.2020.2971936. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_06173.ConjugatePairSums
public import Papers.arxiv_2107_06173.Defs
public import Papers.arxiv_2107_06173.NestedPeriodicDFT

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Orthogonal Complex Conjugate Pair Transform (OCCPT) and Its Properties

Formalizes Section VI and the Section VI Appendix proofs of Shah, Chakka, and Reddy
(`arXiv:2107.06173v1`): $v_{p, k} = u_{p, k}$, periodic block structure and orthogonality of
$\mathbf{E}$, the diagonal Gram matrix $\mathbf{E}^T \mathbf{E}$ ($N = 3$ non-scalar witness), NPM
structure of $\mathbf{E}$, matrix and algebraic $N$-point OCCPT pairs ($N = 2$ literal-sum
counterexamples), circular shift, circular convolution, Parseval's relation, periodicity, and exact
relations between OCCPT and DFT coefficients.

## Main declarations

* `Papers.arxiv_2107_06173.ccsSubspace_eq_ccpsSubspace`, `occptPeriodBlock`,
  `occptBlock_apply_eq_occptPeriodBlock_mod`: $v_{p, k} = u_{p, k}$ and single-period block.
* `Papers.arxiv_2107_06173.transpose_occptBlock_mul_self`, `transpose_occptBlock_mul_eq_zero`,
  `transpose_occptMatrix_mul_self`, `conjTranspose_occptMatrix_mul_self`,
  `not_exists_scalar_transpose_occptMatrix_mul_self_three`,
  `divisorSubspace_occptBlock_eq_dftNPMBlock`, `isNestedPeriodicMatrix_occptMatrix`,
  `eq_occptMatrix_mulVec_iff`: orthogonality, diagonal Gram matrix, NPM structure, matrix OCCPT.
* `Papers.arxiv_2107_06173.sum_fin_beta_ccps1_mul_ccps1`,
  `sum_fin_beta_ccps2_mul_ccps1_eq_zero`, `occptVecOfCoeff`, `occptMatrix_mulVec_occptVecOfCoeff`,
  `occptSynth_occptCoeff`, `occptCoeff0_occptSynth`, `occptCoeff1_occptSynth`,
  `occpt_literal_sum_const_two_discrepancy`, `occpt_literal_sum_alt_two_discrepancy`: algebraic
  $N$-point OCCPT pair, mutual inversion, and $N = 2$ literal-sum discrepancy witnesses.
* `Papers.arxiv_2107_06173.occptShiftAngle`, `occptCoeff0_shift_of_le_two`,
  `occptCoeff0_shift_of_three_le`, `occptCoeff1_shift_of_three_le`, `circConv_comm`,
  `occptCoeff0_circConv`, `occptCoeff0_circConv_of_three_le`, `occptCoeff1_circConv_of_three_le`,
  `parseval_occpt`, `parseval_occpt_split`, `occptCoeff0_add_natCast_of_dvd`,
  `occptCoeff1_add_natCast_of_dvd`, `dftAnalysis_div_eq_mul_occptCoeff0_of_le_two`,
  `dftAnalysis_mul_div_of_mem_coprimeSet`: OCCPT properties and DFT coefficient relations.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`): Section VI ``,
  ``, ``, `` (lines 778–860), VI-A
  ``, `` (lines 924–1053), VI-B ``,
  `` (lines 1054–1103), Appendix `` (2274–2356).

## Formalization Notes

See `README.md#formalization-notes` for column-dependent weights $2 N M(p_i)$ in
$\mathbf{E}^T \mathbf{E}$ ($N = 3$ witness) and $p_i \in \{1, 2\}$ index adjustments in
`` / `` ($N = 2$ witnesses).
-/

public section

namespace Papers.arxiv_2107_06173

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

/-! ### Section VI (part 1): Subspace equality $v_{p, k} = u_{p, k}$ and $\mathbf{\hat{E}}_{p_i}$ -/

private lemma dftAtom_one (k n : ℤ) : dftAtom 1 k n = 1 := by
  rw [dftAtom_def, Nat.cast_one, div_one, show 2 * ↑Real.pi * Complex.I * (k : ℂ) * (n : ℂ) =
    ((k * n : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (k * n)

private lemma dftAtom_two_one (n : ℤ) : dftAtom 2 1 n = (ccps1 2 1 n : ℂ) := by
  rw [dftAtom_def, ccps1_two_one, Complex.ofReal_zpow, Complex.ofReal_neg, Complex.ofReal_one,
    show 2 * ↑Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (n : ℂ) / ((2 : ℕ) : ℂ) =
      (n : ℂ) * (↑Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- For $p \ge 3$ and $k \in \mathbb{N}$, $v_{p, k} = \mathrm{span}_{\mathbb{C}}\{S_{p, k},
S_{p, p-k}\}$ equals $u_{p, k} = \mathrm{span}_{\mathbb{C}}\{c_{p, k}^{(1)}, c_{p, k}^{(2)}\}$. -/
theorem ccsSubspace_eq_ccpsSubspace (N : ℕ) {p : ℕ} (hp : 3 ≤ p) (k : ℕ) :
    ccsSubspace N p k = ccpsSubspace N p k := by
  have hc1 : ccps1Vec N p k = dftVec N p k + dftVec N p ((p : ℤ) - (k : ℤ)) := by
    ext n; simpa using ccps1_ofReal_eq_dftAtom_add hp (k : ℤ) (n : ℤ)
  have hc2 : ccps2Vec N p k = (-Complex.I) • (dftVec N p k - dftVec N p ((p : ℤ) - (k : ℤ))) := by
    ext n; simpa [smul_eq_mul] using ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp (k : ℤ) (n : ℤ)
  rw [ccsSubspace_def, ccpsSubspace_def]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro v (rfl | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_span_pair]
    · refine ⟨2⁻¹, 2⁻¹ * Complex.I, ?_⟩
      ext n; rw [hc1, hc2]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    · refine ⟨2⁻¹, -(2⁻¹ * Complex.I), ?_⟩
      ext n; rw [hc1, hc2]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
  · rintro v (rfl | rfl) <;> rw [SetLike.mem_coe, Submodule.mem_span_pair]
    · exact ⟨1, 1, by rw [hc1, one_smul, one_smul]⟩
    · refine ⟨-Complex.I, Complex.I, ?_⟩
      ext n; rw [hc2]; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- For $p \ge 1$ and $k \in \mathrm{ccpsIndexSet}(p)$, $v_{p, k}$ equals $u_{p, k}$. -/
theorem ccsSubspace_eq_ccpsSubspace_of_mem_ccpsIndexSet (N : ℕ) {p k : ℕ} (hp : 1 ≤ p)
    (hk : k ∈ ccpsIndexSet p) : ccsSubspace N p k = ccpsSubspace N p k := by
  by_cases hp3 : 3 ≤ p
  · exact ccsSubspace_eq_ccpsSubspace N hp3 k
  · obtain rfl : k = 1 := by rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, _⟩ <;> omega
    have h12 : dftVec N p (1 : ℕ) = ccps1Vec N p (1 : ℕ) ∧
        dftVec N p ((p : ℤ) - ((1 : ℕ) : ℤ)) = ccps1Vec N p (1 : ℕ) ∧
        ccps2Vec N p (1 : ℕ) = ccps1Vec N p (1 : ℕ) := by
      rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · refine ⟨?_, ?_, ?_⟩ <;> (ext n; simp [dftAtom_one, ccps1_one])
      · exact ⟨by ext n; simp [dftAtom_two_one], by ext n; simp [dftAtom_two_one],
          by ext n; simp [ccps1_two_one]⟩
    rw [ccsSubspace_def, ccpsSubspace_def, h12.1, h12.2.1, h12.2.2]

/-- Single-period $p_i \times \varphi(p_i)$ OCCPT generator block $\mathbf{\hat{E}}_{p_i}$. -/
noncomputable def occptPeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin (divisorOrderEmb N i)) (Fin (divisorOrderEmb N i).totient) ℂ :=
  occptGenBlock (divisorOrderEmb N i) (divisorOrderEmb N i)

theorem occptPeriodBlock_def (N : ℕ) (i : Fin N.divisors.card) :
    occptPeriodBlock N i = occptGenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) := by rfl

@[simp] theorem occptPeriodBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (r : Fin (divisorOrderEmb N i)) (j : Fin (divisorOrderEmb N i).totient) :
    occptPeriodBlock N i r j =
      occptGenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) r j := by rfl

private lemma periodic_nat_mod_eq {p : ℕ} {α : Type*} {f : ℤ → α}
    (hf : Function.Periodic f (p : ℤ)) (n : ℕ) : f (n : ℤ) = f ((n % p : ℕ) : ℤ) := by
  conv_lhs => rw [← Nat.mod_add_div n p]
  rw [show ((n % p + p * (n / p) : ℕ) : ℤ) = ((n % p : ℕ) : ℤ) + (n / p) • (p : ℤ) by
    rw [nsmul_eq_mul]; push_cast; ring]
  exact hf.nsmul (n / p) _

/-- Each divisor block $\mathbf{E}_{p_i}$ repeats $\mathbf{\hat{E}}_{p_i}$ modulo $p_i$. -/
theorem occptBlock_apply_eq_occptPeriodBlock_mod (N : ℕ) (i : Fin N.divisors.card)
    (n : Fin N) (j : Fin (divisorOrderEmb N i).totient) :
    occptBlock N i n j =
      occptPeriodBlock N i ⟨n.1 % divisorOrderEmb N i, Nat.mod_lt _ (divisorOrderEmb_pos i)⟩ j := by
  have hp1 : 1 ≤ divisorOrderEmb N i := divisorOrderEmb_pos i
  rw [occptBlock_apply, occptPeriodBlock_apply, occptGenBlock_apply, occptGenBlock_apply]
  split_ifs
  · rw [periodic_nat_mod_eq (ccps1_add_period_right hp1 _) n.1]
  · rw [periodic_nat_mod_eq (ccps2_add_period_right hp1 _) n.1]
  · rw [periodic_nat_mod_eq (ccps1_add_period_right hp1 1) n.1]

/-! ### Section VI (part 2): Orthogonality of $\mathbf{E}$, diagonal Gram matrix, and NPM structure
-/

private lemma star_occptGenBlock_apply (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    star (occptGenBlock N p n j) = occptGenBlock N p n j := by
  rw [occptGenBlock_apply]; split_ifs <;> exact Complex.conj_ofReal _

private lemma conjTranspose_occptBlock (N : ℕ) (i : Fin N.divisors.card) :
    (occptBlock N i)ᴴ = (occptBlock N i)ᵀ := by
  ext j n; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, occptBlock_apply,
    star_occptGenBlock_apply]

private lemma conjTranspose_occptMatrix (N : ℕ) : (occptMatrix N)ᴴ = (occptMatrix N)ᵀ := by
  ext J n; obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, occptMatrix_def,
    assembleNPM_apply_equiv, occptBlock_apply, star_occptGenBlock_apply]

private lemma two_mul_natCast_mul_ccpsScale_ne_zero (N p : ℕ) [NeZero N] :
    ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ) ≠ 0 := by
  have hpos : 0 < ccpsScale p := by rw [ccpsScale_def]; split_ifs <;> norm_num
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  exact Complex.ofReal_ne_zero.mpr (by positivity)

private def colTag (p : ℕ) (j : Fin p.totient) : Bool × ℕ :=
  if hp3 : 3 ≤ p then (decide (j.1 % 2 ≠ 0), ccsFreqAt p hp3 j) else (false, 1)

private lemma colTag_spec (N p : ℕ) (hp1 : 1 ≤ p) (j : Fin p.totient) :
    (colTag p j).2 ∈ ccpsIndexSet p ∧ ((colTag p j).1 = true → 3 ≤ p) ∧
    ∀ n : Fin N, occptGenBlock N p n j =
      if (colTag p j).1 then (ccps2 p (colTag p j).2 (n : ℤ) : ℂ)
      else (ccps1 p (colTag p j).2 (n : ℤ) : ℂ) := by
  dsimp only [colTag]; by_cases hp3 : 3 ≤ p
  · simp only [hp3, ↓reduceDIte]
    refine ⟨mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, ccsFreqAt_mem hp3 j⟩), fun _ ↦ trivial,
      fun n ↦ ?_⟩
    by_cases hev : j.1 % 2 = 0 <;> simp [occptGenBlock_apply, hp3, hev]
  · simp [hp3, occptGenBlock_apply, mem_ccpsIndexSet_iff, show p ≤ 2 by omega]

private lemma colTag_inj {p : ℕ} (hp1 : 1 ≤ p) {j₁ j₂ : Fin p.totient}
    (h : colTag p j₁ = colTag p j₂) : j₁ = j₂ := by
  dsimp only [colTag] at h; by_cases hp3 : 3 ≤ p
  · simp only [hp3, ↓reduceDIte, Prod.mk.injEq, decide_eq_decide, ccsFreqAt_eq_iff hp3] at h
    exact Fin.ext (by omega)
  · have : p.totient = 1 := by rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> decide
    exact Fin.ext (by have := j₁.2; have := j₂.2; omega)

private lemma transpose_occptGenBlock_mul_apply {N p₁ p₂ : ℕ} [NeZero N] (hp₁ : p₁ ∣ N)
    (hp₂ : p₂ ∣ N) (j₁ : Fin p₁.totient) (j₂ : Fin p₂.totient) :
    ((occptGenBlock N p₁)ᵀ * occptGenBlock N p₂) j₁ j₂ =
      if p₁ = p₂ ∧ colTag p₁ j₁ = colTag p₂ j₂ then ((2 * (N : ℝ) * ccpsScale p₂ : ℝ) : ℂ)
      else 0 := by
  rcases colTag_spec N p₁ (Nat.pos_of_dvd_of_pos hp₁ (NeZero.pos N)) j₁ with ⟨hk₁, hb₁, hc₁⟩
  rcases colTag_spec N p₂ (Nat.pos_of_dvd_of_pos hp₂ (NeZero.pos N)) j₂ with ⟨hk₂, hb₂, hc₂⟩
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun n _ ↦ by
    rw [Matrix.transpose_apply, hc₁ n, hc₂ n]]
  cases h1 : (colTag p₁ j₁).1 <;> cases h2 : (colTag p₂ j₂).1
  · have hs := congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps1_mul_ccps1 hp₁ hp₂ hk₁ hk₂ 0 0)
    simp only [sub_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul] at hs
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.ext_iff, h1, h2, true_and]; rw [hs]
    split_ifs with hp <;> [rw [hp.1]; simp]
  · simpa [h1, h2, sub_zero, Prod.ext_iff] using
      congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps1_mul_ccps2 hp₁ hp₂ (hb₂ h2) hk₁ hk₂ 0 0)
  · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Prod.ext_iff, reduceCtorEq, false_and,
      and_false]
    rw [Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _]
    simpa [sub_zero] using
      congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps1_mul_ccps2 hp₂ hp₁ (hb₁ h1) hk₂ hk₁ 0 0)
  · have hs := congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps2_mul_ccps2 hp₁ hp₂ hk₁ hk₂ 0 0)
    simp only [sub_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
      Complex.ofReal_sum, Complex.ofReal_mul] at hs
    simp only [↓reduceIte, Prod.ext_iff, h1, h2, true_and]; rw [hs]
    split_ifs with hp <;> [rw [hp.1]; simp]

private lemma transpose_occptGenBlock_mul_self {N p : ℕ} [NeZero N] (hp : p ∣ N) :
    (occptGenBlock N p)ᵀ * occptGenBlock N p =
      ((2 * (N : ℝ) * ccpsScale p : ℝ) : ℂ) • (1 : Matrix (Fin p.totient) (Fin p.totient) ℂ) := by
  have hp1 := Nat.pos_of_dvd_of_pos hp (NeZero.pos N)
  ext j₁ j₂; rw [transpose_occptGenBlock_mul_apply hp hp, Matrix.smul_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj; simp
  · simp [hj, show colTag p j₁ ≠ colTag p j₂ from fun h ↦ hj (colTag_inj hp1 h)]

/-- Columns of $\mathbf{\hat{E}}_{p_i}$ are mutually orthogonal:
$\mathbf{\hat{E}}_{p_i}^T \mathbf{\hat{E}}_{p_i} = 2 p_i M(p_i) \mathbf{I}_{\varphi(p_i)}$. -/
theorem transpose_occptPeriodBlock_mul_self (N : ℕ) (i : Fin N.divisors.card) :
    (occptPeriodBlock N i)ᵀ * occptPeriodBlock N i =
      ((2 * (divisorOrderEmb N i : ℝ) * ccpsScale (divisorOrderEmb N i) : ℝ) : ℂ) • 1 := by
  have : NeZero (divisorOrderEmb N i) := ⟨(divisorOrderEmb_pos i).ne'⟩
  rw [occptPeriodBlock_def]; exact transpose_occptGenBlock_mul_self dvd_rfl

/-- Intra-block transpose Gram identity:
$\mathbf{E}_{p_i}^T \mathbf{E}_{p_i} = 2 N M(p_i) \mathbf{I}_{\varphi(p_i)}$. -/
theorem transpose_occptBlock_mul_self (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (occptBlock N i)ᵀ * occptBlock N i =
      ((2 * (N : ℝ) * ccpsScale (divisorOrderEmb N i) : ℝ) : ℂ) • 1 := by
  rw [occptBlock_def]; exact transpose_occptGenBlock_mul_self (divisorOrderEmb_dvd i)

/-- Intra-block Hermitian Gram identity:
$\mathbf{E}_{p_i}^H \mathbf{E}_{p_i} = 2 N M(p_i) \mathbf{I}_{\varphi(p_i)}$. -/
theorem conjTranspose_occptBlock_mul_self (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (occptBlock N i)ᴴ * occptBlock N i =
      ((2 * (N : ℝ) * ccpsScale (divisorOrderEmb N i) : ℝ) : ℂ) • 1 := by
  rw [conjTranspose_occptBlock, transpose_occptBlock_mul_self]

/-- Inter-block transpose orthogonality: $\mathbf{E}_{p_{i_1}}^T \mathbf{E}_{p_{i_2}} = \mathbf{0}$
for $i_1 \ne i_2$. -/
theorem transpose_occptBlock_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) : (occptBlock N i₁)ᵀ * occptBlock N i₂ = 0 := by
  ext j₁ j₂; rw [occptBlock_def, occptBlock_def,
    transpose_occptGenBlock_mul_apply (divisorOrderEmb_dvd i₁) (divisorOrderEmb_dvd i₂)]
  simp [show divisorOrderEmb N i₁ ≠ divisorOrderEmb N i₂ from
    fun h ↦ hne ((divisorOrderEmb N).injective h)]

/-- Inter-block Hermitian orthogonality: $\mathbf{E}_{p_{i_1}}^H \mathbf{E}_{p_{i_2}} = \mathbf{0}$
for $i_1 \ne i_2$. -/
theorem conjTranspose_occptBlock_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) : (occptBlock N i₁)ᴴ * occptBlock N i₂ = 0 := by
  rw [conjTranspose_occptBlock, transpose_occptBlock_mul_eq_zero N hne]

/-- Full-matrix transpose Gram identity $\mathbf{E}^T \mathbf{E} = \mathrm{diag}(2 N M(p_i))$. -/
theorem transpose_occptMatrix_mul_self (N : ℕ) [NeZero N] :
    (occptMatrix N)ᵀ * occptMatrix N = Matrix.diagonal (occptColWeight N) := by
  ext J₁ J₂
  obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (divisorIndexEquiv N).surjective J₁
  obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (divisorIndexEquiv N).surjective J₂
  rw [show ((occptMatrix N)ᵀ * occptMatrix N)
      (divisorIndexEquiv N ⟨i₁, j₁⟩) (divisorIndexEquiv N ⟨i₂, j₂⟩) =
      ((occptBlock N i₁)ᵀ * occptBlock N i₂) j₁ j₂ by simp [Matrix.mul_apply, occptMatrix_def]]
  by_cases hi : i₁ = i₂
  · subst hi; rw [transpose_occptBlock_mul_self N i₁, Matrix.diagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp
    · simp [hj, show divisorIndexEquiv N ⟨i₁, j₁⟩ ≠ divisorIndexEquiv N ⟨i₁, j₂⟩ from
        fun h ↦ hj (Sigma.mk.inj_iff.mp ((divisorIndexEquiv N).injective h)).2.eq]
  · rw [transpose_occptBlock_mul_eq_zero N hi, Matrix.zero_apply, Matrix.diagonal_apply,
      ite_eq_right fun h ↦ hi (congrArg Sigma.fst ((divisorIndexEquiv N).injective h))]

/-- Full-matrix Hermitian Gram identity $\mathbf{E}^H \mathbf{E} = \mathrm{diag}(2 N M(p_i))$. -/
theorem conjTranspose_occptMatrix_mul_self (N : ℕ) [NeZero N] :
    (occptMatrix N)ᴴ * occptMatrix N = Matrix.diagonal (occptColWeight N) := by
  rw [conjTranspose_occptMatrix, transpose_occptMatrix_mul_self]

/-- Boundary witness at $N = 3$: $\mathbf{E}^T \mathbf{E}$ is not a single scalar multiple of the
identity matrix ($p_1 = 1$ has column weight $3$ while $p_2 = 3$ has column weight $6$). -/
theorem not_exists_scalar_transpose_occptMatrix_mul_self_three :
    ¬ ∃ c : ℂ, (occptMatrix 3)ᵀ * occptMatrix 3 = c • 1 := by
  rintro ⟨c, hc⟩; rw [transpose_occptMatrix_mul_self 3] at hc
  rcases show 1 ∈ Set.range (divisorOrderEmb 3) by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]; decide with ⟨i₁, hi₁⟩
  rcases show 3 ∈ Set.range (divisorOrderEmb 3) by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]; decide with ⟨i₃, hi₃⟩
  let J₁ := divisorIndexEquiv 3 ⟨i₁, ⟨0, by rw [hi₁]; decide⟩⟩
  let J₃ := divisorIndexEquiv 3 ⟨i₃, ⟨0, by rw [hi₃]; decide⟩⟩
  have h1 := congrArg (fun A ↦ A J₁ J₁) hc; have h3 := congrArg (fun A ↦ A J₃ J₃) hc
  simp only [J₁, J₃, Matrix.diagonal_apply_eq, occptColWeight_equiv, hi₁, hi₃, ccpsScale_one,
    ccpsScale_of_three_le (le_refl 3), Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    mul_one] at h1 h3
  have hre := congrArg Complex.re (h1.trans h3.symm); norm_num at hre

/-- Divisor blocks $\mathbf{E}_{p_i}$ and $\mathbf{A}_{p_i}$ span the same subspace $s_{p_i}$. -/
theorem divisorSubspace_occptBlock_eq_dftNPMBlock (N : ℕ) (i : Fin N.divisors.card) :
    divisorSubspace N (occptBlock N) i = divisorSubspace N (dftNPMBlock N) i := by
  have hp1 : 1 ≤ divisorOrderEmb N i := divisorOrderEmb_pos i
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · rw [divisorSubspace_dftNPMBlock_eq_biSup_ccsSubspace i hp3]
    simp_rw [ccsSubspace_eq_ccpsSubspace N hp3]
    refine le_antisymm ?_ (iSup₂_le fun k hk ↦ ?_)
    · rw [divisorSubspace_def, Submodule.span_le]; rintro v ⟨j, rfl⟩
      refine Submodule.mem_iSup_of_mem (ccsFreqAt (divisorOrderEmb N i) hp3 j)
        (Submodule.mem_iSup_of_mem (ccsFreqAt_mem hp3 j) ?_)
      rw [ccpsSubspace_def]; change (fun n : Fin N ↦ occptBlock N i n j) ∈ _
      by_cases hev : j.1 % 2 = 0
      · rw [show (fun n : Fin N ↦ occptBlock N i n j) =
            ccps1Vec N (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j) by
          ext n; simp [hp3, hev]]; exact Submodule.subset_span (Set.mem_insert _ _)
      · rw [show (fun n : Fin N ↦ occptBlock N i n j) =
            ccps2Vec N (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j) by
          ext n; simp [hp3, hev]]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · rcases exists_ccsFreqAt_pair hp3 hk with ⟨j₀, j₁, hev₀, hj₁, hk₀, hk₁⟩
      rw [ccpsSubspace_def, Submodule.span_le]; rintro v (rfl | rfl) <;> rw [divisorSubspace_def]
      · exact Submodule.subset_span ⟨j₀, by ext n; simp [hp3, hev₀, hk₀]⟩
      · exact Submodule.subset_span ⟨j₁, by ext n; simp [hp3, show j₁.1 % 2 ≠ 0 by omega, hk₁]⟩
  · have hlow : ∀ p (hp1 : 1 ≤ p) (_ : ¬ 3 ≤ p) (j : Fin p.totient) (n : Fin N),
        occptGenBlock N p n j = dftAtom p (coprimeOrderEmb p hp1 j : ℤ) (n : ℤ) := by
      intro p hp1 hp3' j n; rw [occptGenBlock_apply, dite_eq_right hp3']
      have hm := mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp1 j)
      rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · rw [show coprimeOrderEmb 1 hp1 j = 1 by omega, Nat.cast_one, ccps1_one, dftAtom_one,
          Complex.ofReal_one]
      · have h1 : coprimeOrderEmb 2 hp1 j = 1 := by
          rcases (by omega : coprimeOrderEmb 2 hp1 j = 1 ∨ coprimeOrderEmb 2 hp1 j = 2) with h | h
          · exact h
          · have hc := hm.2; rw [h, Nat.coprime_self] at hc; omega
        rw [h1, Nat.cast_one, dftAtom_two_one]
    rw [divisorSubspace_def, divisorSubspace_def]; congr 2
    exact funext fun j ↦ funext fun n ↦
      ((occptBlock_apply N i n j).trans (hlow _ hp1 hp3 j n)).trans (dftNPMBlock_apply N i n j).symm

private lemma periodic_toNat_emod_eq {N p : ℕ} [NeZero N] {α : Type*}
    {f : ℤ → α} (hf : Function.Periodic f (p : ℤ)) (hp : p ∣ N) (z : ℤ) :
    f ((z % (N : ℤ)).toNat : ℤ) = f z := by
  rw [Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_pos.mpr (NeZero.pos N)).ne')]
  rcases hp with ⟨q, rfl⟩
  have hz : z = z % ((p * q : ℕ) : ℤ) + ((q : ℤ) * (z / ((p * q : ℕ) : ℤ))) • (p : ℤ) := by
    rw [zsmul_eq_mul]; conv_lhs => rw [(Int.emod_add_mul_ediv z ((p * q : ℕ) : ℤ)).symm]
    push_cast; ring
  conv_rhs => rw [hz]
  exact (hf.zsmul ((q : ℤ) * (z / ((p * q : ℕ) : ℤ))) _).symm

/-- The Orthogonal CCPT matrix $\mathbf{E}$ (`occptMatrix N`) is a Nested Periodic Matrix. -/
theorem isNestedPeriodicMatrix_occptMatrix (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (occptBlock N) (occptMatrix N) := by
  rw [occptMatrix_def]
  refine isNestedPeriodicMatrix_of_block_orthogonal (occptBlock N) (fun i ↦ ?_)
    (fun hne ↦ conjTranspose_occptBlock_mul_eq_zero N hne) fun i j ↦ ?_
  · have hw := mem_nonZeroDivisors_of_ne_zero
      (two_mul_natCast_mul_ccpsScale_ne_zero N (divisorOrderEmb N i))
    rw [← Matrix.rank_conjTranspose_mul_self, conjTranspose_occptBlock_mul_self N i,
      Matrix.rank_smul_of_mem_nonZeroDivisors _ hw, Matrix.rank_one, Fintype.card_fin]
  · have hp1 := divisorOrderEmb_pos i; have hdvd := divisorOrderEmb_dvd i
    rcases colTag_spec N (divisorOrderEmb N i) hp1 j with ⟨_, _, hc⟩
    let f : ℤ → ℂ := fun z ↦ if (colTag (divisorOrderEmb N i) j).1 then
      (ccps2 (divisorOrderEmb N i) (colTag (divisorOrderEmb N i) j).2 z : ℂ)
    else (ccps1 (divisorOrderEmb N i) (colTag (divisorOrderEmb N i) j).2 z : ℂ)
    have hf : Function.Periodic f (divisorOrderEmb N i : ℤ) := fun z ↦ by
      dsimp only [f]; split_ifs <;>
        [exact congrArg Complex.ofReal (ccps2_add_period_right hp1 _ z);
          exact congrArg Complex.ofReal (ccps1_add_period_right hp1 _ z)]
    have hext : (extendPeriodic fun n : Fin N ↦ occptBlock N i n j) = f := funext fun z ↦ by
      rw [show (fun n : Fin N ↦ occptBlock N i n j) = fun n : Fin N ↦ f (n : ℤ) from
        funext fun n ↦ (occptBlock_apply N i n j).trans (hc n), extendPeriodic_def]
      exact periodic_toNat_emod_eq hf hdvd z
    rw [hext]; exact hf

/-- Matrix OCCPT synthesis/analysis equivalence: $\mathbf{x} = \mathbf{E} \boldsymbol{\beta}$ iff
$\boldsymbol{\beta} = \mathrm{diag}((2 N M(p_i))^{-1}) \mathbf{E}^T \mathbf{x}$. -/
theorem eq_occptMatrix_mulVec_iff (N : ℕ) [NeZero N] (x β : Fin N → ℂ) :
    x = occptMatrix N *ᵥ β ↔
      β = (Matrix.diagonal (fun J ↦ (occptColWeight N J)⁻¹) * (occptMatrix N)ᵀ) *ᵥ x := by
  have hinv : (occptMatrix N)⁻¹ =
      Matrix.diagonal (fun J ↦ (occptColWeight N J)⁻¹) * (occptMatrix N)ᵀ :=
    Matrix.inv_eq_left_inv <| by
      rw [Matrix.mul_assoc, transpose_occptMatrix_mul_self N, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one (n := Fin N) (α := ℂ) with J
      rw [occptColWeight_def]; exact inv_mul_cancel₀ (two_mul_natCast_mul_ccpsScale_ne_zero N _)
  rw [(isNestedPeriodicMatrix_occptMatrix N).eq_mulVec_iff x β, hinv]

/-! ### Section VI (part 3): Algebraic $N$-point OCCPT pair and $N = 2$ discrepancy witnesses -/

/-- Orthogonality sum $\mathbf{Q} = \sum_{n=0}^{N-1} \beta c_{p_1, k_1}^{(1)}(n)
c_{p_2, k_2}^{(1)}(n)$ in the algebraic OCCPT derivation. -/
theorem sum_fin_beta_ccps1_mul_ccps1 {N p₁ p₂ k₁ k₂ : ℕ} [NeZero N]
    (hp₁ : p₁ ∣ N) (hp₂ : p₂ ∣ N) (hk₁ : k₁ ∈ ccpsIndexSet p₁) (hk₂ : k₂ ∈ ccpsIndexSet p₂)
    (β : ℂ) : (∑ n : Fin N, β * (ccps1 p₁ k₁ (n : ℤ) : ℂ) * (ccps1 p₂ k₂ (n : ℤ) : ℂ)) =
      if p₁ = p₂ ∧ k₁ = k₂ then ((2 * (N : ℝ) * ccpsScale p₂ : ℝ) : ℂ) * β else 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hs := congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps1_mul_ccps1 hp₁ hp₂ hk₁ hk₂ 0 0)
  simp only [sub_zero, Int.cast_zero, mul_zero, zero_div, Real.cos_zero, mul_one,
    Complex.ofReal_sum, Complex.ofReal_mul] at hs
  rw [hs]; split_ifs with h <;> [ (rw [h.1]; push_cast; ring); simp ]

/-- Cross-type orthogonality sum $\mathbf{R} = \sum_{n=0}^{N-1} \beta c_{p_1, k_1}^{(2)}(n)
c_{p_2, k_2}^{(1)}(n) = 0$ for $p_1 \ge 3$. -/
theorem sum_fin_beta_ccps2_mul_ccps1_eq_zero {N p₁ p₂ k₁ k₂ : ℕ} [NeZero N]
    (hp₁ : p₁ ∣ N) (hp₂ : p₂ ∣ N) (hp₁3 : 3 ≤ p₁)
    (hk₁ : k₁ ∈ ccpsIndexSet p₁) (hk₂ : k₂ ∈ ccpsIndexSet p₂) (β : ℂ) :
    (∑ n : Fin N, β * (ccps2 p₁ k₁ (n : ℤ) : ℂ) * (ccps1 p₂ k₂ (n : ℤ) : ℂ)) = 0 := by
  simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm (ccps2 _ _ _ : ℂ)]
  have hs := congrArg (Complex.ofReal : ℝ → ℂ) (sum_fin_ccps1_mul_ccps2 hp₂ hp₁ hp₁3 hk₂ hk₁ 0 0)
  simp only [sub_zero, Int.cast_zero, mul_zero, zero_div, Real.sin_zero, ite_self,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at hs
  rw [hs, mul_zero]

private def totientPairEquiv {p : ℕ} (hp3 : 3 ≤ p) :
    Fin (p.totient / 2) × Bool ≃ Fin p.totient where
  toFun rb := ⟨2 * rb.1.1 + if rb.2 then 1 else 0, by
    have hev := two_mul_card_strictCoprimeHalfSet hp3
    rw [card_strictCoprimeHalfSet hp3] at hev; have := rb.1.2; cases rb.2 <;> dsimp <;> omega⟩
  invFun j := (⟨j.1 / 2, by
    have hev := two_mul_card_strictCoprimeHalfSet hp3
    rw [card_strictCoprimeHalfSet hp3] at hev; omega⟩, decide (j.1 % 2 = 1))
  left_inv := fun ⟨r, b⟩ ↦ by
    cases b <;> [exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_false (by dsimp; omega));
      exact Prod.ext (Fin.ext (by dsimp; omega)) (decide_eq_true (by dsimp; omega))]
  right_inv j := by
    ext; dsimp; by_cases h : j.1 % 2 = 1 <;>
      simp only [h, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] <;> omega

private lemma sum_orderEmbOfFin {s : Finset ℕ} {m : ℕ} (hm : s.card = m) {α : Type*}
    [AddCommMonoid α] (g : ℕ → α) : (∑ i : Fin m, g (s.orderEmbOfFin hm i)) = ∑ x ∈ s, g x :=
  Finset.sum_bij (fun i _ ↦ s.orderEmbOfFin hm i) (fun i _ ↦ Finset.orderEmbOfFin_mem s hm i)
    (fun _ _ _ _ h ↦ (s.orderEmbOfFin hm).injective h)
    (fun x hx ↦ by
      have hr : x ∈ Set.range (s.orderEmbOfFin hm) := by rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hr with ⟨i, rfl⟩; exact ⟨i, Finset.mem_univ i, rfl⟩) fun _ _ ↦ rfl

private lemma sum_divisorIndexEquiv {N : ℕ} {α : Type*} [AddCommMonoid α]
    (F : Fin N → α) (G₀ G₁ : ℕ → ℕ → α)
    (h12 : ∀ (i : Fin N.divisors.card) (j : Fin (divisorOrderEmb N i).totient),
      ¬ 3 ≤ divisorOrderEmb N i → F (divisorIndexEquiv N ⟨i, j⟩) = G₀ (divisorOrderEmb N i) 1)
    (h30 : ∀ (i : Fin N.divisors.card) (hp3 : 3 ≤ divisorOrderEmb N i)
      (j : Fin (divisorOrderEmb N i).totient), j.1 % 2 = 0 →
      F (divisorIndexEquiv N ⟨i, j⟩) = G₀ (divisorOrderEmb N i)
        (ccsFreqAt (divisorOrderEmb N i) hp3 j))
    (h31 : ∀ (i : Fin N.divisors.card) (hp3 : 3 ≤ divisorOrderEmb N i)
      (j : Fin (divisorOrderEmb N i).totient), j.1 % 2 ≠ 0 →
      F (divisorIndexEquiv N ⟨i, j⟩) = G₁ (divisorOrderEmb N i)
        (ccsFreqAt (divisorOrderEmb N i) hp3 j)) :
    (∑ J : Fin N, F J) =
      ∑ p ∈ N.divisors, ∑ k ∈ ccpsIndexSet p, (G₀ p k + if p ≤ 2 then 0 else G₁ p k) := by
  rw [← (divisorIndexEquiv N).sum_comp, Fintype.sum_sigma,
    ← sum_orderEmbOfFin (s := N.divisors) rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← divisorOrderEmb_def]
  have hp1 : 1 ≤ divisorOrderEmb N i := divisorOrderEmb_pos i
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · have hp2 : ¬ divisorOrderEmb N i ≤ 2 := by omega
    rw [ccpsIndexSet_def, ite_eq_right hp2, ← (totientPairEquiv hp3).sum_comp,
      Fintype.sum_prod_type, ← sum_orderEmbOfFin (card_strictCoprimeHalfSet hp3)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← halfCoprimeOrderEmb_def _ hp3, Fintype.sum_bool, ite_eq_right hp2, add_comm,
      h30 i hp3 _ (by dsimp [totientPairEquiv]; omega),
      h31 i hp3 _ (by dsimp [totientPairEquiv]; omega)]
    congr 2 <;> (rw [ccsFreqAt_def]; congr 1; ext; dsimp [totientPairEquiv]; omega)
  · have hp2 : divisorOrderEmb N i ≤ 2 := by omega
    have htot : (divisorOrderEmb N i).totient = 1 := by
      rcases (by omega : divisorOrderEmb N i = 1 ∨ divisorOrderEmb N i = 2) with h | h <;> simp [h]
    rw [ccpsIndexSet_def, ite_eq_left hp2, Finset.sum_singleton, ← (finCongr htot).symm.sum_comp,
      Fin.sum_univ_one, ite_eq_left hp2, add_zero]
    exact h12 i _ hp3

/-- Packs algebraic OCCPT coefficients $(\beta_0, \beta_1)$ into a length-$N$ column vector. -/
noncomputable def occptVecOfCoeff (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (J : Fin N) : ℂ :=
  let ij := (divisorIndexEquiv N).symm J; let p := divisorOrderEmb N ij.1
  if hp3 : 3 ≤ p then
    if ij.2.1 % 2 = 0 then β0 p (ccsFreqAt p hp3 ij.2 : ℤ) else β1 p (ccsFreqAt p hp3 ij.2 : ℤ)
  else β0 p 1

theorem occptVecOfCoeff_def (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (J : Fin N) :
    occptVecOfCoeff N β0 β1 J =
      let ij := (divisorIndexEquiv N).symm J; let p := divisorOrderEmb N ij.1
      if hp3 : 3 ≤ p then
        if ij.2.1 % 2 = 0 then β0 p (ccsFreqAt p hp3 ij.2 : ℤ) else β1 p (ccsFreqAt p hp3 ij.2 : ℤ)
      else β0 p 1 := by rfl

@[simp] theorem occptVecOfCoeff_equiv (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) (i : Fin N.divisors.card)
    (j : Fin (divisorOrderEmb N i).totient) :
    occptVecOfCoeff N β0 β1 (divisorIndexEquiv N ⟨i, j⟩) =
      if hp3 : 3 ≤ divisorOrderEmb N i then
        if j.1 % 2 = 0 then β0 (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j : ℤ)
        else β1 (divisorOrderEmb N i) (ccsFreqAt (divisorOrderEmb N i) hp3 j : ℤ)
      else β0 (divisorOrderEmb N i) 1 := by
  dsimp only [occptVecOfCoeff]; rw [Equiv.symm_apply_apply]

/-- Matrix multiplication $\mathbf{E} \boldsymbol{\beta}$ coincides entrywise with `occptSynth`. -/
theorem occptMatrix_mulVec_occptVecOfCoeff (N : ℕ) (β0 β1 : ℕ → ℤ → ℂ) :
    occptMatrix N *ᵥ occptVecOfCoeff N β0 β1 = occptSynth N β0 β1 := by
  ext n; rw [Matrix.mulVec, dotProduct, occptSynth_def]
  exact sum_divisorIndexEquiv (fun J ↦ occptMatrix N n J * occptVecOfCoeff N β0 β1 J)
    (fun p k ↦ β0 p (k : ℤ) * (ccps1 p (k : ℤ) (n : ℤ) : ℂ))
    (fun p k ↦ β1 p (k : ℤ) * (ccps2 p (k : ℤ) (n : ℤ) : ℂ))
    (fun i j hp3 ↦ by simp [occptMatrix_def, hp3, mul_comm])
    (fun i hp3 j hev ↦ by simp [occptMatrix_def, hp3, hev, mul_comm])
    (fun i hp3 j hodd ↦ by simp [occptMatrix_def, hp3, hodd, mul_comm])

private lemma occptVecOfCoeff_occptCoeff (N : ℕ) (x : Fin N → ℂ) :
    occptVecOfCoeff N (occptCoeff0 N x) (occptCoeff1 N x) =
      (Matrix.diagonal (fun J ↦ (occptColWeight N J)⁻¹) * (occptMatrix N)ᵀ) *ᵥ x := by
  ext J; obtain ⟨⟨i, j⟩, rfl⟩ := (divisorIndexEquiv N).surjective J
  rw [occptVecOfCoeff_equiv, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, occptColWeight_equiv,
    Matrix.mulVec, dotProduct]
  simp_rw [Matrix.transpose_apply, occptMatrix_def, assembleNPM_apply_equiv, occptBlock_apply,
    occptGenBlock_apply, mul_comm _ (x _)]
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · simp only [hp3, ↓reduceDIte]; split_ifs
    · simp only [occptCoeff0_def]
    · simp only [occptCoeff1_def, show ¬ divisorOrderEmb N i ≤ 2 by omega, ↓reduceIte]
  · simp only [hp3, ↓reduceDIte, occptCoeff0_def]

/-- Algebraic $N$-point OCCPT synthesis inverts OCCPT analysis on every $x : \mathrm{Fin}\ N \to
\mathbb{C}$. -/
theorem occptSynth_occptCoeff (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    occptSynth N (occptCoeff0 N x) (occptCoeff1 N x) = x := by
  rw [← occptMatrix_mulVec_occptVecOfCoeff, occptVecOfCoeff_occptCoeff]
  exact ((eq_occptMatrix_mulVec_iff N x _).mpr rfl).symm

private lemma occptVecOfCoeff_occptSynth (N : ℕ) [NeZero N] (β0 β1 : ℕ → ℤ → ℂ) :
    occptVecOfCoeff N (occptCoeff0 N (occptSynth N β0 β1))
      (occptCoeff1 N (occptSynth N β0 β1)) = occptVecOfCoeff N β0 β1 := by
  rw [occptVecOfCoeff_occptCoeff]
  exact ((eq_occptMatrix_mulVec_iff N (occptSynth N β0 β1) _).mp
    (occptMatrix_mulVec_occptVecOfCoeff N β0 β1).symm).symm

/-- Type-1 OCCPT analysis recovers $\beta_0(p, k)$ from `occptSynth N β0 β1` for $p \in D_N$ and
$k \in \mathrm{ccpsIndexSet}(p)$. -/
theorem occptCoeff0_occptSynth (N : ℕ) [NeZero N] (β0 β1 : ℕ → ℤ → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hk : k ∈ ccpsIndexSet p) :
    occptCoeff0 N (occptSynth N β0 β1) p (k : ℤ) = β0 p (k : ℤ) := by
  rcases show p ∈ Set.range (divisorOrderEmb N) by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]; exact hp with ⟨i, rfl⟩
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · have hk3 : k ∈ strictCoprimeHalfSet (divisorOrderEmb N i) := by
      rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, _⟩ | ⟨_, hm⟩ <;> [omega; exact hm]
    rcases exists_ccsFreqAt_pair hp3 hk3 with ⟨j₀, _, hev₀, _, hk₀, _⟩
    simpa [hp3, hev₀, hk₀] using
      congrFun (occptVecOfCoeff_occptSynth N β0 β1) (divisorIndexEquiv N ⟨i, j₀⟩)
  · obtain rfl : k = 1 := by rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, _⟩ <;> omega
    let j₀ : Fin (divisorOrderEmb N i).totient := ⟨0, Nat.totient_pos.mpr (divisorOrderEmb_pos i)⟩
    simpa [hp3] using congrFun (occptVecOfCoeff_occptSynth N β0 β1) (divisorIndexEquiv N ⟨i, j₀⟩)

/-- Type-2 OCCPT analysis recovers $\beta_1(p, k)$ from `occptSynth N β0 β1` for $p \in D_N$ with
$p \ge 3$ and $k \in \hat{U}_p$. -/
theorem occptCoeff1_occptSynth (N : ℕ) [NeZero N] (β0 β1 : ℕ → ℤ → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    occptCoeff1 N (occptSynth N β0 β1) p (k : ℤ) = β1 p (k : ℤ) := by
  rcases show p ∈ Set.range (divisorOrderEmb N) by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]; exact hp with ⟨i, rfl⟩
  rcases exists_ccsFreqAt_pair hp3 hk with ⟨j₀, j₁, _, hj₁, _, hk₁⟩
  simpa [hp3, show j₁.1 % 2 ≠ 0 by omega, hk₁] using
    congrFun (occptVecOfCoeff_occptSynth N β0 β1) (divisorIndexEquiv N ⟨i, j₁⟩)

private lemma sum_literal_two (f : ℕ → ℕ → ℂ) :
    (∑ p ∈ (2 : ℕ).divisors, ∑ k ∈ (Finset.Icc 1 (p / 2)).filter (Nat.Coprime · p), f p k) =
      f 2 1 := by
  rw [show (2 : ℕ).divisors = {1, 2} by decide, Finset.sum_pair (by decide),
    show (Finset.Icc 1 (1 / 2)).filter (Nat.Coprime · 1) = ∅ by decide,
    show (Finset.Icc 1 (2 / 2)).filter (Nat.Coprime · 2) = {1} by decide,
    Finset.sum_empty, zero_add, Finset.sum_singleton]

/-- Boundary discrepancy witness (a) at $N = 2$: for $x(n) = 1$, the literal sum over
$1 \le k \le \lfloor p / 2 \rfloor$ drops $p = 1$ and evaluates to $0 \ne x(n)$. -/
theorem occpt_literal_sum_const_two_discrepancy (n : Fin 2) :
    let x : Fin 2 → ℂ := fun _ ↦ 1
    let β1_raw : ℕ → ℤ → ℂ := fun p k ↦
      ((2 * (2 : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ * ∑ m : Fin 2, x m * (ccps2 p k (m : ℤ) : ℂ)
    let S : ℂ := ∑ p ∈ (2 : ℕ).divisors, ∑ k ∈ (Finset.Icc 1 (p / 2)).filter (Nat.Coprime · p),
      (occptCoeff0 2 x p (k : ℤ) * (ccps1 p (k : ℤ) (n : ℤ) : ℂ) +
        β1_raw p (k : ℤ) * (ccps2 p (k : ℤ) (n : ℤ) : ℂ))
    S = 0 ∧ S ≠ x n := by
  dsimp only; rw [sum_literal_two, occptCoeff0_def, Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [ccps1_two_one, ccpsScale_two]

/-- Boundary discrepancy witness (b) at $N = 2$: for $x(n) = (-1)^n$, retaining an unadjusted
$\beta_{1, 1, 2}$ term at $p = 2$ gives $\beta_{0, 1, 2} = \beta_{1, 1, 2} = 1$ and $2 (-1)^n \ne
(-1)^n$. -/
theorem occpt_literal_sum_alt_two_discrepancy (n : Fin 2) :
    let x : Fin 2 → ℂ := fun m ↦ (-1 : ℂ) ^ (m : ℕ)
    let β1_raw : ℕ → ℤ → ℂ := fun p k ↦
      ((2 * (2 : ℝ) * ccpsScale p : ℝ) : ℂ)⁻¹ * ∑ m : Fin 2, x m * (ccps2 p k (m : ℤ) : ℂ)
    occptCoeff0 2 x 2 1 = 1 ∧ β1_raw 2 1 = 1 ∧
    (∑ p ∈ (2 : ℕ).divisors, ∑ k ∈ (Finset.Icc 1 (p / 2)).filter (Nat.Coprime · p),
      (occptCoeff0 2 x p (k : ℤ) * (ccps1 p (k : ℤ) (n : ℤ) : ℂ) +
        β1_raw p (k : ℤ) * (ccps2 p (k : ℤ) (n : ℤ) : ℂ))) = 2 * x n ∧
    2 * x n ≠ x n := by
  dsimp only
  have hb0 : occptCoeff0 2 (fun m : Fin 2 ↦ (-1 : ℂ) ^ (m : ℕ)) 2 1 = 1 := by
    rw [occptCoeff0_def, Fin.sum_univ_two]; norm_num [ccps1_two_one, ccpsScale_two]
  have hb1 : ((2 * (2 : ℝ) * ccpsScale 2 : ℝ) : ℂ)⁻¹ *
      (∑ m : Fin 2, (-1 : ℂ) ^ (m : ℕ) * (ccps2 2 1 (m : ℤ) : ℂ)) = 1 := by
    rw [Fin.sum_univ_two]; norm_num [ccpsScale_two]
  refine ⟨hb0, hb1, ?_, by fin_cases n <;> norm_num⟩
  rw [sum_literal_two]; simp only [Nat.cast_one, hb0, hb1, one_mul]
  fin_cases n <;> norm_num [ccps1_two_one]

/-! ### Subsection VI-A & Appendix: Circular shift, convolution, Parseval, and periodicity -/

/-- Circular delay $x(((n - j))_N)$ for $j \in \mathbb{N}$ coincides with `circDownshift j x`. -/
theorem extendPeriodic_sub_natCast_eq_circDownshift {N : ℕ} [NeZero N] {α : Type*}
    (j : ℕ) (x : Fin N → α) :
    (fun n : Fin N ↦ extendPeriodic x ((n : ℤ) - (j : ℤ))) = circDownshift j x := by
  ext n; rw [extendPeriodic_def, circDownshift_apply]; congr 1; ext
  change (((n : ℤ) - (j : ℤ)) % (N : ℤ)).toNat = (N - j % N + n.1) % N
  have hlt : j % N < N := Nat.mod_lt j (NeZero.pos N)
  rw [show ((n : ℤ) - (j : ℤ)) % (N : ℤ) = ((n : ℤ) - ↑(j % N)) % (N : ℤ) by
    conv_lhs => rw [← Nat.mod_add_div j N]
    rw [show (n : ℤ) - ↑(j % N + N * (j / N)) =
      ((n : ℤ) - ↑(j % N)) + (-(j / N : ℤ)) * (N : ℤ) by push_cast; ring,
      Int.add_mul_emod_self_right]]
  by_cases hle : j % N ≤ n.1
  · rw [show (n : ℤ) - ↑(j % N) = ↑(n.1 - j % N) by omega,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show n.1 - j % N < N by omega)),
      Int.toNat_natCast, show N - j % N + n.1 = (n.1 - j % N) + N by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (a := n.1 - j % N) (by omega)]
  · rw [show (n : ℤ) - ↑(j % N) = ↑(N - j % N + n.1) + (-1 : ℤ) * (N : ℤ) by omega,
      Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show N - j % N + n.1 < N by omega)),
      Int.toNat_natCast, Nat.mod_eq_of_lt (a := N - j % N + n.1) (by omega)]

/-- Rotation angle $\theta = \frac{2 \pi k ((-m))_N}{p}$ for an $m$-sample circular delay. -/
noncomputable def occptShiftAngle (N p : ℕ) (k : ℕ) (m : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ) * ((((-m) % (N : ℤ)).toNat : ℕ) : ℝ) / (p : ℝ)

theorem occptShiftAngle_def (N p : ℕ) (k : ℕ) (m : ℤ) :
    occptShiftAngle N p k m =
      2 * Real.pi * (k : ℝ) * ((((-m) % (N : ℤ)).toNat : ℕ) : ℝ) / (p : ℝ) := by rfl

private lemma ccps1_add_of_three_le {p : ℕ} (hp3 : 3 ≤ p) (k a b : ℤ) :
    ccps1 p k (a + b) = (2 * ccpsScale p)⁻¹ * ccps1 p k a * ccps1 p k b -
      (ccpsScale p / 2) * ccps2 p k a * ccps2 p k b := by
  rw [ccps1_def, ccps1_def, ccps1_def, ccps2_of_three_le hp3, ccps2_of_three_le hp3,
    ccpsScale_of_three_le hp3, show 2 * Real.pi * (k : ℝ) * ↑(a + b) / (p : ℝ) =
      2 * Real.pi * (k : ℝ) * (a : ℝ) / (p : ℝ) + 2 * Real.pi * (k : ℝ) * (b : ℝ) / (p : ℝ) by
      push_cast; ring, Real.cos_add]; ring

private lemma ccps2_add_of_three_le {p : ℕ} (hp3 : 3 ≤ p) (k a b : ℤ) :
    ccps2 p k (a + b) =
      (2 * ccpsScale p)⁻¹ * (ccps2 p k a * ccps1 p k b + ccps1 p k a * ccps2 p k b) := by
  rw [ccps2_of_three_le hp3, ccps2_of_three_le hp3, ccps2_of_three_le hp3, ccps1_def, ccps1_def,
    ccpsScale_of_three_le hp3, show 2 * Real.pi * (k : ℝ) * ↑(a + b) / (p : ℝ) =
      2 * Real.pi * (k : ℝ) * (a : ℝ) / (p : ℝ) + 2 * Real.pi * (k : ℝ) * (b : ℝ) / (p : ℝ) by
      push_cast; ring, Real.sin_add]; ring

private lemma ccps1_one_add_of_le_two {p : ℕ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (a b : ℤ) :
    ccps1 p 1 (a + b) = (2 * ccpsScale p)⁻¹ * ccps1 p 1 a * ccps1 p 1 b := by
  rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;>
    simp [ccps1_one, ccps1_two_one, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]

/-- Shift decomposition for $c_{p, k}^{(1)}(((n - m))_N)$ when $p \mid N$ and $p \ge 3$. -/
theorem ccps1_shift_mod_eq {N p : ℕ} [NeZero N] (hp : p ∣ N) (hp3 : 3 ≤ p) (k n m : ℤ) :
    ccps1 p k (((n - m) % (N : ℤ)).toNat : ℤ) =
      (2 * ccpsScale p)⁻¹ * ccps1 p k n * ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) -
        (ccpsScale p / 2) * ccps2 p k n * ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ)) := by
  rw [periodic_toNat_emod_eq (ccps1_add_period_right (by omega) k) hp,
    periodic_toNat_emod_eq (ccps1_add_period_right (by omega) k) hp (-m),
    periodic_toNat_emod_eq (ccps2_add_period_right (by omega) k) hp (-m),
    sub_eq_add_neg, ccps1_add_of_three_le hp3]

/-- Shift decomposition for $c_{p, k}^{(2)}(((n - m))_N)$ when $p \mid N$ and $p \ge 3$. -/
theorem ccps2_shift_mod_eq {N p : ℕ} [NeZero N] (hp : p ∣ N) (hp3 : 3 ≤ p) (k n m : ℤ) :
    ccps2 p k (((n - m) % (N : ℤ)).toNat : ℤ) =
      (2 * ccpsScale p)⁻¹ * (ccps2 p k n * ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) +
        ccps1 p k n * ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ))) := by
  rw [periodic_toNat_emod_eq (ccps2_add_period_right (by omega) k) hp,
    periodic_toNat_emod_eq (ccps1_add_period_right (by omega) k) hp (-m),
    periodic_toNat_emod_eq (ccps2_add_period_right (by omega) k) hp (-m),
    sub_eq_add_neg, ccps2_add_of_three_le hp3]

private lemma extendPeriodic_occptSynth_sub (N : ℕ) [NeZero N] (x : Fin N → ℂ) (m : ℤ) :
    (fun n : Fin N ↦ extendPeriodic x ((n : ℤ) - m)) =
      occptSynth N
        (fun p k ↦ ((2 * ccpsScale p : ℝ) : ℂ)⁻¹ *
          (occptCoeff0 N x p k * (ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ) +
            occptCoeff1 N x p k * (ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ)))
        (fun p k ↦ ((2 * ccpsScale p : ℝ) : ℂ)⁻¹ *
            occptCoeff1 N x p k * (ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ) -
          ((ccpsScale p / 2 : ℝ) : ℂ) *
            occptCoeff0 N x p k * (ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ)) := by
  ext n; conv_lhs => rw [← occptSynth_occptCoeff N x]
  rw [extendPeriodic_def, occptSynth_def, occptSynth_def]; dsimp only
  refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  have hpN := Nat.dvd_of_mem_divisors hp; have hp1 := Nat.pos_of_mem_divisors hp
  by_cases hp2 : p ≤ 2
  · obtain rfl : k = 1 := by rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, _⟩ <;> omega
    have hc : ccps1 p 1 ((((n : ℤ) - m) % (N : ℤ)).toNat : ℤ) =
        (2 * ccpsScale p)⁻¹ * ccps1 p 1 (n : ℤ) * ccps1 p 1 ((((-m) % (N : ℤ)).toNat : ℤ)) := by
      rw [periodic_toNat_emod_eq (ccps1_add_period_right hp1 1) hpN,
        periodic_toNat_emod_eq (ccps1_add_period_right hp1 1) hpN (-m),
        sub_eq_add_neg, ccps1_one_add_of_le_two hp1 hp2]
    simp only [Nat.cast_one, occptCoeff1_def, hp2, ↓reduceIte, zero_mul, add_zero, hc]
    push_cast; ring
  · have hp3 : 3 ≤ p := by omega
    simp only [hp2, ↓reduceIte, ccps1_shift_mod_eq hpN hp3 (k : ℤ) (n : ℤ) m,
      ccps2_shift_mod_eq hpN hp3 (k : ℤ) (n : ℤ) m]; push_cast; ring

/-- Shifted type-1 OCCPT coefficient across $p \in D_N$ and $k \in \mathrm{ccpsIndexSet}(p)$. -/
theorem occptCoeff0_shift_eq_linear_comb (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hk : k ∈ ccpsIndexSet p) (m : ℤ) :
    occptCoeff0 N (fun n ↦ extendPeriodic x ((n : ℤ) - m)) p k =
      ((2 * ccpsScale p : ℝ) : ℂ)⁻¹ *
        (occptCoeff0 N x p k * (ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ) +
          occptCoeff1 N x p k * (ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ)) := by
  rw [extendPeriodic_occptSynth_sub N x m, occptCoeff0_occptSynth N _ _ hp hk]

/-- Shifted type-2 OCCPT coefficient for $p \in D_N$, $p \ge 3$, and $k \in \hat{U}_p$. -/
theorem occptCoeff1_shift_eq_linear_comb (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (m : ℤ) :
    occptCoeff1 N (fun n ↦ extendPeriodic x ((n : ℤ) - m)) p k =
      ((2 * ccpsScale p : ℝ) : ℂ)⁻¹ *
        occptCoeff1 N x p k * (ccps1 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ) -
      ((ccpsScale p / 2 : ℝ) : ℂ) *
        occptCoeff0 N x p k * (ccps2 p k ((((-m) % (N : ℤ)).toNat : ℤ)) : ℂ) := by
  rw [extendPeriodic_occptSynth_sub N x m, occptCoeff1_occptSynth N _ _ hp hp3 hk]

/-- Circular-shift property $\hat{\beta}_{0, 1, p} = \beta_{0, 1, p} \cos(\theta)$ for $p \in D_N$
with $p \le 2$. -/
theorem occptCoeff0_shift_of_le_two (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p : ℕ}
    (hp : p ∈ N.divisors) (hp2 : p ≤ 2) (m : ℤ) :
    occptCoeff0 N (fun n ↦ extendPeriodic x ((n : ℤ) - m)) p (1 : ℕ) =
      occptCoeff0 N x p (1 : ℕ) * (Real.cos (occptShiftAngle N p 1 m) : ℂ) := by
  have hk : (1 : ℕ) ∈ ccpsIndexSet p := mem_ccpsIndexSet_iff.mpr (Or.inl ⟨hp2, rfl⟩)
  have hM : ccpsScale p = 1 / 2 := by
    have := Nat.pos_of_mem_divisors hp; rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> simp
  rw [occptCoeff0_shift_eq_linear_comb N x hp hk m, occptCoeff1_def, ite_eq_left hp2, zero_mul,
    add_zero, ccps1_def, occptShiftAngle_def, hM]; push_cast; ring

/-- Circular-shift rotation for $\beta_0$ when $p \in D_N$, $p \ge 3$, and $k \in \hat{U}_p$. -/
theorem occptCoeff0_shift_of_three_le (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (m : ℤ) :
    occptCoeff0 N (fun n ↦ extendPeriodic x ((n : ℤ) - m)) p k =
      (Real.cos (occptShiftAngle N p k m) : ℂ) * occptCoeff0 N x p k +
        (Real.sin (occptShiftAngle N p k m) : ℂ) * occptCoeff1 N x p k := by
  rw [occptCoeff0_shift_eq_linear_comb N x hp (mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, hk⟩)) m,
    ccps1_def, ccpsScale_of_three_le hp3, ccps2_of_three_le hp3, occptShiftAngle_def]
  push_cast; ring

/-- Circular-shift rotation for $\beta_1$ when $p \in D_N$, $p \ge 3$, and $k \in \hat{U}_p$. -/
theorem occptCoeff1_shift_of_three_le (N : ℕ) [NeZero N] (x : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) (m : ℤ) :
    occptCoeff1 N (fun n ↦ extendPeriodic x ((n : ℤ) - m)) p k =
      -(Real.sin (occptShiftAngle N p k m) : ℂ) * occptCoeff0 N x p k +
        (Real.cos (occptShiftAngle N p k m) : ℂ) * occptCoeff1 N x p k := by
  rw [occptCoeff1_shift_eq_linear_comb N x hp hp3 hk m, ccps1_def, ccpsScale_of_three_le hp3,
    ccps2_of_three_le hp3, occptShiftAngle_def]; push_cast; ring

/-- Commutativity of $N$-point circular convolution: $x_1 \circledast x_2 = x_2 \circledast x_1$. -/
theorem circConv_comm {N : ℕ} (x₁ x₂ : Fin N → ℂ) : circConv x₁ x₂ = circConv x₂ x₁ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext n; exact Fin.elim0 n
  · have : NeZero N := ⟨hN.ne'⟩; ext n; rw [circConv_apply, circConv_apply]
    exact Fintype.sum_equiv (Equiv.subLeft n) _ _ fun l ↦ by simp [Equiv.subLeft_apply, mul_comm]

private lemma sum_circConv_bilinear {N p : ℕ} [NeZero N] (x₁ x₂ : Fin N → ℂ) (hp : p ∣ N)
    (f g₁ h₁ g₂ h₂ : ℤ → ℂ) (hf : Function.Periodic f (p : ℤ)) (c₁ c₂ : ℂ)
    (hadd : ∀ r l : ℤ, f (r + l) = c₁ * g₁ l * h₁ r + c₂ * g₂ l * h₂ r) :
    (∑ n : Fin N, circConv x₁ x₂ n * f (n : ℤ)) =
      c₁ * (∑ l : Fin N, x₁ l * g₁ (l : ℤ)) * (∑ r : Fin N, x₂ r * h₁ (r : ℤ)) +
        c₂ * (∑ l : Fin N, x₁ l * g₂ (l : ℤ)) * (∑ r : Fin N, x₂ r * h₂ (r : ℤ)) := by
  have h1 : (∑ n : Fin N, circConv x₁ x₂ n * f (n : ℤ)) =
      ∑ l : Fin N, ∑ r : Fin N,
        (c₁ * ((x₁ l * g₁ (l : ℤ)) * (x₂ r * h₁ (r : ℤ))) +
          c₂ * ((x₁ l * g₂ (l : ℤ)) * (x₂ r * h₂ (r : ℤ)))) := by
    simp_rw [circConv_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦
      (Fintype.sum_equiv (Equiv.addRight l) _ _ fun r ↦ ?_).symm
    change _ = x₁ l * x₂ ((r + l) - l) * f (((r + l : Fin N) : ℕ) : ℤ)
    rw [add_sub_cancel_right, show (((r + l : Fin N) : ℕ) : ℤ) =
        ((((r : ℤ) + (l : ℤ)) % (N : ℤ)).toNat : ℤ) by
      rw [Fin.val_add, Int.toNat_of_nonneg (Int.emod_nonneg _
        (Nat.cast_pos.mpr (NeZero.pos N)).ne'), Int.natCast_emod, Nat.cast_add],
      periodic_toNat_emod_eq hf hp, hadd]; ring
  rw [h1]; simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]

/-- Unified circular-convolution identity for $\beta_0$ across $p \in D_N$ and
$k \in \mathrm{ccpsIndexSet}(p)$. -/
theorem occptCoeff0_circConv (N : ℕ) [NeZero N] (x₁ x₂ : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hk : k ∈ ccpsIndexSet p) :
    occptCoeff0 N (circConv x₁ x₂) p k =
      (N : ℂ) * (occptCoeff0 N x₁ p k * occptCoeff0 N x₂ p k -
        ((ccpsScale p ^ 2 : ℝ) : ℂ) * occptCoeff1 N x₁ p k * occptCoeff1 N x₂ p k) := by
  have hpN := Nat.dvd_of_mem_divisors hp; have hp1 := Nat.pos_of_mem_divisors hp
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hp2 : p ≤ 2
  · obtain rfl : k = 1 := by rcases mem_ccpsIndexSet_iff.mp hk with ⟨_, rfl⟩ | ⟨_, _⟩ <;> omega
    have hM : ccpsScale p = 1 / 2 := by
      rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> simp
    rw [occptCoeff0_def, Nat.cast_one, sum_circConv_bilinear x₁ x₂ hpN
      (fun z ↦ (ccps1 p 1 z : ℂ)) (fun z ↦ (ccps1 p 1 z : ℂ)) (fun z ↦ (ccps1 p 1 z : ℂ)) 0 0
      (fun z ↦ congrArg Complex.ofReal (ccps1_add_period_right hp1 1 z)) 1 0
      (fun r l ↦ by rw [ccps1_one_add_of_le_two hp1 hp2, hM]; push_cast; ring),
      occptCoeff0_def, occptCoeff0_def, occptCoeff1_def, ite_eq_left hp2, hM]
    push_cast; field_simp [hN0]; ring
  · have hp3 : 3 ≤ p := by omega
    rw [occptCoeff0_def, sum_circConv_bilinear x₁ x₂ hpN
      (fun z ↦ (ccps1 p k z : ℂ)) (fun z ↦ (ccps1 p k z : ℂ)) (fun z ↦ (ccps1 p k z : ℂ))
      (fun z ↦ (ccps2 p k z : ℂ)) (fun z ↦ (ccps2 p k z : ℂ))
      (fun z ↦ congrArg Complex.ofReal (ccps1_add_period_right hp1 k z)) (2 : ℂ)⁻¹ (-(2 : ℂ)⁻¹)
      (fun r l ↦ by rw [ccps1_add_of_three_le hp3, ccpsScale_of_three_le hp3]; push_cast; ring),
      occptCoeff0_def, occptCoeff0_def, occptCoeff1_def, occptCoeff1_def,
      ite_eq_right hp2, ite_eq_right hp2, ccpsScale_of_three_le hp3]
    push_cast; field_simp [hN0]; ring

/-- Circular-convolution property $\beta_{0, 1, p} = N \hat{\beta}_{0, 1, p} \tilde{\beta}_{0, 1,
p}$ for $p \in D_N$ with $p \le 2$. -/
theorem occptCoeff0_circConv_of_le_two (N : ℕ) [NeZero N] (x₁ x₂ : Fin N → ℂ) {p : ℕ}
    (hp : p ∈ N.divisors) (hp2 : p ≤ 2) :
    occptCoeff0 N (circConv x₁ x₂) p (1 : ℕ) =
      (N : ℂ) * occptCoeff0 N x₁ p (1 : ℕ) * occptCoeff0 N x₂ p (1 : ℕ) := by
  rw [occptCoeff0_circConv N x₁ x₂ hp (mem_ccpsIndexSet_iff.mpr (Or.inl ⟨hp2, rfl⟩)),
    occptCoeff1_def, ite_eq_left hp2]; ring

/-- Circular-convolution property for $\beta_0$ when $p \in D_N$, $p \ge 3$, and $k \in \hat{U}_p$.
-/
theorem occptCoeff0_circConv_of_three_le (N : ℕ) [NeZero N] (x₁ x₂ : Fin N → ℂ) {p k : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    occptCoeff0 N (circConv x₁ x₂) p k =
      (N : ℂ) * (occptCoeff0 N x₁ p k * occptCoeff0 N x₂ p k -
        occptCoeff1 N x₁ p k * occptCoeff1 N x₂ p k) := by
  rw [occptCoeff0_circConv N x₁ x₂ hp (mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by omega, hk⟩)),
    ccpsScale_of_three_le hp3]; push_cast; ring

/-- Circular-convolution property for $\beta_1$ when $p \in D_N$ and $p \ge 3$ (for all $k \in
\mathbb{N}$, in particular $k \in \hat{U}_p$). -/
theorem occptCoeff1_circConv_of_three_le (N : ℕ) [NeZero N] (x₁ x₂ : Fin N → ℂ) {p : ℕ}
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (k : ℕ) :
    occptCoeff1 N (circConv x₁ x₂) p k =
      (N : ℂ) * (occptCoeff0 N x₁ p k * occptCoeff1 N x₂ p k +
        occptCoeff1 N x₁ p k * occptCoeff0 N x₂ p k) := by
  have hpN := Nat.dvd_of_mem_divisors hp; have hp2 : ¬ p ≤ 2 := by omega
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [occptCoeff1_def, ite_eq_right hp2, sum_circConv_bilinear x₁ x₂ hpN
    (fun z ↦ (ccps2 p k z : ℂ)) (fun z ↦ (ccps1 p k z : ℂ)) (fun z ↦ (ccps2 p k z : ℂ))
    (fun z ↦ (ccps2 p k z : ℂ)) (fun z ↦ (ccps1 p k z : ℂ))
    (fun z ↦ congrArg Complex.ofReal (ccps2_add_period_right (by omega) k z)) (2 : ℂ)⁻¹ (2 : ℂ)⁻¹
    (fun r l ↦ by rw [ccps2_add_of_three_le hp3, ccpsScale_of_three_le hp3]; push_cast; ring),
    occptCoeff0_def, occptCoeff0_def, occptCoeff1_def, occptCoeff1_def,
    ite_eq_right hp2, ite_eq_right hp2, ccpsScale_of_three_le hp3]
  push_cast; field_simp [hN0]

/-- Parseval's relation for the $N$-point OCCPT (unified form across all $p \in D_N$). -/
theorem parseval_occpt (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    (∑ n : Fin N, ‖x n‖ ^ 2) =
      ∑ p ∈ N.divisors, ∑ k ∈ ccpsIndexSet p,
        2 * (N : ℝ) * ccpsScale p *
          (‖occptCoeff0 N x p k‖ ^ 2 + ‖occptCoeff1 N x p k‖ ^ 2) := by
  let β := occptVecOfCoeff N (occptCoeff0 N x) (occptCoeff1 N x)
  have hx : x = occptMatrix N *ᵥ β := by
    rw [occptMatrix_mulVec_occptVecOfCoeff, occptSynth_occptCoeff]
  have hstar_re : ∀ z : ℂ, (star z * z).re = ‖z‖ ^ 2 := fun z ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [Complex.mul_re]
  have hdot : star x ⬝ᵥ x = star β ⬝ᵥ (Matrix.diagonal (occptColWeight N) *ᵥ β) := by
    conv_lhs => rw [hx]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      conjTranspose_occptMatrix_mul_self, ← Matrix.dotProduct_mulVec]
  have hre := congrArg Complex.re hdot
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, hstar_re, Matrix.mulVec_diagonal] at hre
  rw [hre.trans <| Finset.sum_congr rfl fun J _ ↦ by
    rw [occptColWeight_def, ← mul_assoc, mul_comm (star (β J)), mul_assoc,
      Complex.re_ofReal_mul, hstar_re]]
  refine (sum_divisorIndexEquiv
    (fun J ↦ 2 * (N : ℝ) * ccpsScale (divisorOrderEmb N ((divisorIndexEquiv N).symm J).1) *
      ‖β J‖ ^ 2)
    (fun p k ↦ 2 * (N : ℝ) * ccpsScale p * ‖occptCoeff0 N x p k‖ ^ 2)
    (fun p k ↦ 2 * (N : ℝ) * ccpsScale p * ‖occptCoeff1 N x p k‖ ^ 2)
    (fun i j hp3 ↦ by dsimp only [β]; simp [hp3])
    (fun i hp3 j hev ↦ by dsimp only [β]; simp [hp3, hev])
    (fun i hp3 j hodd ↦ by dsimp only [β]; simp [hp3, hodd])).trans
      (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
  by_cases hp2 : p ≤ 2 <;> [simp [hp2, occptCoeff1_def]; simp [hp2, mul_add]]

/-- Parseval's relation for the $N$-point OCCPT separating $p_i \in \{1, 2\}$ from $p_i \ge 3$. -/
theorem parseval_occpt_split (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    (∑ n : Fin N, ‖x n‖ ^ 2) =
      (N : ℝ) * (‖occptCoeff0 N x 1 1‖ ^ 2 + (if 2 ∣ N then ‖occptCoeff0 N x 2 1‖ ^ 2 else 0)) +
        2 * (N : ℝ) * ∑ p ∈ N.divisors.filter (3 ≤ ·), ∑ k ∈ strictCoprimeHalfSet p,
          (‖occptCoeff0 N x p k‖ ^ 2 + ‖occptCoeff1 N x p k‖ ^ 2) := by
  rw [parseval_occpt N x, ← Finset.sum_filter_add_sum_filter_not N.divisors (3 ≤ ·), add_comm]
  congr 1
  · have hset : N.divisors.filter (fun p ↦ ¬ 3 ≤ p) = ({1, 2} : Finset ℕ).filter (· ∣ N) := by
      ext p; simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, NeZero.ne N, not_false_eq_true,
        and_true, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hd, _⟩ ↦ ⟨by have := Nat.pos_of_dvd_of_pos hd (NeZero.pos N); omega, hd⟩,
        fun ⟨h12, hd⟩ ↦ ⟨hd, by omega⟩⟩
    have hlow : (∑ p ∈ N.divisors.filter (fun p ↦ ¬ 3 ≤ p), ∑ k ∈ ccpsIndexSet p,
        2 * (N : ℝ) * ccpsScale p * (‖occptCoeff0 N x p k‖ ^ 2 + ‖occptCoeff1 N x p k‖ ^ 2)) =
        ∑ p ∈ ({1, 2} : Finset ℕ).filter (· ∣ N), (N : ℝ) * ‖occptCoeff0 N x p 1‖ ^ 2 :=
      Finset.sum_congr hset fun p hp ↦ by
        have hp12 : p = 1 ∨ p = 2 := by simpa using (Finset.mem_filter.mp hp).1
        have hp2 : p ≤ 2 := by omega
        have hM : ccpsScale p = 1 / 2 := by rcases hp12 with rfl | rfl <;> simp
        rw [ccpsIndexSet_def, ite_eq_left hp2, Finset.sum_singleton, occptCoeff1_def,
          ite_eq_left hp2, hM]
        simp only [Nat.cast_one, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]; ring
    rw [hlow, Finset.sum_filter, Finset.sum_pair (by decide), ite_eq_left (one_dvd N)]
    split_ifs <;> ring
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2
    rw [ccpsIndexSet_def, ite_eq_right (by omega), ccpsScale_of_three_le hp3, mul_one,
      Finset.mul_sum]

/-- Frequency periodicity of $\beta_{0, k, p}$ with period $p$ ($p \ge 1$). -/
theorem occptCoeff0_add_period (N : ℕ) (x : Fin N → ℂ) {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    occptCoeff0 N x p (k + p) = occptCoeff0 N x p k := by
  simp only [occptCoeff0_def, ccps1_add_period_left hp]

/-- Frequency periodicity of $\beta_{1, k, p}$ with period $p$ ($p \ge 1$). -/
theorem occptCoeff1_add_period (N : ℕ) (x : Fin N → ℂ) {p : ℕ} (hp : 1 ≤ p) (k : ℤ) :
    occptCoeff1 N x p (k + p) = occptCoeff1 N x p k := by
  simp only [occptCoeff1_def, ccps2_add_period_left hp]

/-- Frequency periodicity of $\beta_{0, k, p}$ with period $N$ when $p \mid N$ ($N \ge 1$). -/
theorem occptCoeff0_add_natCast_of_dvd {N p : ℕ} [NeZero N] (x : Fin N → ℂ) (hp : p ∣ N) (k : ℤ) :
    occptCoeff0 N x p (k + N) = occptCoeff0 N x p k := by
  have hp1 := Nat.pos_of_dvd_of_pos hp (NeZero.pos N); rcases hp with ⟨q, rfl⟩
  simpa [nsmul_eq_mul, mul_comm] using
    (Function.Periodic.nsmul (fun m ↦ occptCoeff0_add_period (p * q) x hp1 m) q k)

/-- Frequency periodicity of $\beta_{1, k, p}$ with period $N$ when $p \mid N$ ($N \ge 1$). -/
theorem occptCoeff1_add_natCast_of_dvd {N p : ℕ} [NeZero N] (x : Fin N → ℂ) (hp : p ∣ N) (k : ℤ) :
    occptCoeff1 N x p (k + N) = occptCoeff1 N x p k := by
  have hp1 := Nat.pos_of_dvd_of_pos hp (NeZero.pos N); rcases hp with ⟨q, rfl⟩
  simpa [nsmul_eq_mul, mul_comm] using
    (Function.Periodic.nsmul (fun m ↦ occptCoeff1_add_period (p * q) x hp1 m) q k)

/-! ### Subsection VI-B: Relation between OCCPT and DFT coefficients -/

/-- Periodicity of the $N$-point DFT analysis coefficients: $X(k + N) = X(k)$ for $N \ge 1$. -/
theorem dftAnalysis_add_period (N : ℕ) [NeZero N] (x : Fin N → ℂ) (k : ℤ) :
    dftAnalysis N x (k + N) = dftAnalysis N x k := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftAnalysis_def, dftAnalysis_def]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show -(2 * ↑Real.pi * Complex.I * ↑(k + (N : ℤ)) * ((n : ℤ) : ℂ) / (N : ℂ)) =
      -(2 * ↑Real.pi * Complex.I * (k : ℂ) * ((n : ℤ) : ℂ) / (N : ℂ)) +
        ((-(n : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; field_simp [hNC]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- At $k = 0$, $X(0) = X(N)$ by $N$-periodicity of the DFT. -/
theorem dftAnalysis_zero_eq_natCast (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    dftAnalysis N x 0 = dftAnalysis N x (N : ℤ) := by
  simpa using (dftAnalysis_add_period N x 0).symm

/-- Direct DFT-to-OCCPT relation $X(N k / p) = N (\beta_{0, k, p} - i \beta_{1, k, p})$ for every
$p \in D_N$ and $k \in \mathbb{N}$ (in particular $p \ge 3$ and $k \in \hat{U}_p$). -/
theorem dftAnalysis_mul_div {N p : ℕ} [NeZero N] (x : Fin N → ℂ)
    (hp : p ∈ N.divisors) (k : ℕ) :
    dftAnalysis N x ((N * k / p : ℕ) : ℤ) =
      (N : ℂ) * (occptCoeff0 N x p k - Complex.I * occptCoeff1 N x p k) := by
  have hp0 := Nat.pos_of_mem_divisors hp
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rcases Nat.dvd_of_mem_divisors hp with ⟨q, hNq⟩
  have hq0 : q ≠ 0 := fun h ↦ NeZero.ne N (by rw [hNq, h, mul_zero])
  have htrig : dftAnalysis N x ((N * k / p : ℕ) : ℤ) =
      (∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) : ℂ)) -
        Complex.I * ∑ n : Fin N, x n *
          (Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) : ℂ) := by
    rw [dftAnalysis_def, show N * k / p = q * k by
      rw [hNq, show p * q * k = p * (q * k) by ring, Nat.mul_div_cancel_left _ hp0],
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
    have hNC : (N : ℂ) = (p : ℂ) * (q : ℂ) := by exact_mod_cast hNq
    rw [show -(2 * ↑Real.pi * Complex.I * (((q * k : ℕ) : ℤ) : ℂ) * ((n : ℤ) : ℂ) / (N : ℂ)) =
        ((-(2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by
      rw [hNC]; push_cast; field_simp [hpC, hqC],
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring
  have hc : (∑ n : Fin N, x n * (ccps1 p k (n : ℤ) : ℂ)) = ((2 * ccpsScale p : ℝ) : ℂ) *
      ∑ n : Fin N, x n * (Real.cos (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) : ℂ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by rw [ccps1_def]; push_cast; ring
  rw [htrig, occptCoeff0_def, hc, occptCoeff1_def]; by_cases hp2 : p ≤ 2
  · have hsin : ∀ n : Fin N, Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) = 0 := by
      intro n; rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
      · rw [show 2 * Real.pi * (k : ℝ) * (n : ℝ) / ((1 : ℕ) : ℝ) =
          0 + ((k * n.1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi, Real.sin_zero]
      · rw [show 2 * Real.pi * (k : ℝ) * (n : ℝ) / ((2 : ℕ) : ℝ) =
          (k * n.1 : ℕ) * Real.pi by push_cast; ring]; exact Real.sin_nat_mul_pi _
    have hMC : (ccpsScale p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (by rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> simp)
    simp only [hsin, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, sub_zero, hp2,
      ↓reduceIte]; push_cast; field_simp [hN0, hMC]
  · have hp3 : 3 ≤ p := by omega
    have hs : (∑ n : Fin N, x n * (ccps2 p k (n : ℤ) : ℂ)) = 2 *
        ∑ n : Fin N, x n * (Real.sin (2 * Real.pi * (k : ℝ) * (n : ℝ) / (p : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        rw [ccps2_of_three_le hp3]; push_cast; ring
    rw [ite_eq_right hp2, hs, ccpsScale_of_three_le hp3]; push_cast; field_simp [hN0]

/-- Real/imaginary decomposition of $X(N k / p)$ for $p \in D_N$ and $k \in \mathbb{N}$. -/
theorem dftAnalysis_mul_div_re_im {N p : ℕ} [NeZero N]
    (x : Fin N → ℂ) (hp : p ∈ N.divisors) (k : ℕ) :
    dftAnalysis N x ((N * k / p : ℕ) : ℤ) =
      (N : ℂ) * ((((occptCoeff0 N x p k).re + (occptCoeff1 N x p k).im : ℝ) : ℂ) +
        Complex.I * (((occptCoeff0 N x p k).im - (occptCoeff1 N x p k).re : ℝ) : ℂ)) := by
  rw [dftAnalysis_mul_div x hp k]; congr 1; apply Complex.ext <;> simp

/-- For $p \in D_N$ with $p \le 2$, $X(N / p) = N \beta_{0, 1, p}$. -/
theorem dftAnalysis_div_eq_mul_occptCoeff0_of_le_two {N p : ℕ} [NeZero N] (x : Fin N → ℂ)
    (hp : p ∈ N.divisors) (hp2 : p ≤ 2) :
    dftAnalysis N x ((N / p : ℕ) : ℤ) = (N : ℂ) * occptCoeff0 N x p 1 := by
  simpa [occptCoeff1_def, hp2] using dftAnalysis_mul_div x hp 1

/-- DC DFT relation at $k = 0$: $X(0) = N \beta_{0, 1, 1}$. -/
theorem dftAnalysis_zero_eq_mul_occptCoeff0_one (N : ℕ) [NeZero N] (x : Fin N → ℂ) :
    dftAnalysis N x 0 = (N : ℂ) * occptCoeff0 N x 1 1 := by
  rw [dftAnalysis_zero_eq_natCast N x, show (N : ℤ) = ((N / 1 : ℕ) : ℤ) by simp]
  exact dftAnalysis_div_eq_mul_occptCoeff0_of_le_two x (Nat.one_mem_divisors.mpr (NeZero.ne N))
    (by decide)

/-- Upper-half DFT-to-OCCPT relation for $p \in D_N$, $p \ge 3$, and $k \in \hat{U}_p$:
$X(N (p - k) / p) = N (\beta_{0, k, p} + i \beta_{1, k, p})$. -/
theorem dftAnalysis_mul_sub_div_of_mem_strictCoprimeHalfSet {N p k : ℕ} [NeZero N] (x : Fin N → ℂ)
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    dftAnalysis N x ((N * (p - k) / p : ℕ) : ℤ) =
      (N : ℂ) * (occptCoeff0 N x p k + Complex.I * occptCoeff1 N x p k) := by
  have hk_le : k ≤ p := by have := (mem_strictCoprimeHalfSet_iff.mp hk).2.1.2; omega
  have hp2 : ¬ p ≤ 2 := by omega
  have hc0 : occptCoeff0 N x p ((p - k : ℕ) : ℤ) = occptCoeff0 N x p k := by
    simp only [occptCoeff0_def, Nat.cast_sub hk_le, ccps1_sub_freq (by omega : 1 ≤ p)]
  have hc1 : occptCoeff1 N x p ((p - k : ℕ) : ℤ) = -occptCoeff1 N x p k := by
    simp only [occptCoeff1_def, hp2, ↓reduceIte, Nat.cast_sub hk_le, ccps2_sub_freq hp3,
      Complex.ofReal_neg, mul_neg, Finset.sum_neg_distrib]
  rw [dftAnalysis_mul_div x hp (p - k), hc0, hc1]; ring

/-- Real/imaginary decomposition of $X(N (p - k) / p)$ for $p \in D_N$, $p \ge 3$, and
$k \in \hat{U}_p$. -/
theorem dftAnalysis_mul_sub_div_re_im_of_mem_strictCoprimeHalfSet {N p k : ℕ} [NeZero N]
    (x : Fin N → ℂ) (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hk : k ∈ strictCoprimeHalfSet p) :
    dftAnalysis N x ((N * (p - k) / p : ℕ) : ℤ) =
      (N : ℂ) * ((((occptCoeff0 N x p k).re - (occptCoeff1 N x p k).im : ℝ) : ℂ) +
        Complex.I * (((occptCoeff0 N x p k).im + (occptCoeff1 N x p k).re : ℝ) : ℂ)) := by
  rw [dftAnalysis_mul_sub_div_of_mem_strictCoprimeHalfSet x hp hp3 hk]; congr 1
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- Unified piecewise DFT-to-OCCPT relation for $p \in D_N$ ($p \ge 3$) and $m \in U_p$, with CCS
index $k_0 = m$ on $\hat{U}_p$ and $k_0 = p - m$ on $\tilde{U}_p = U_p \setminus \hat{U}_p$. -/
theorem dftAnalysis_mul_div_of_mem_coprimeSet {N p m : ℕ} [NeZero N] (x : Fin N → ℂ)
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hm : m ∈ coprimeSet p) :
    let k₀ := if m ≤ p / 2 then m else p - m
    dftAnalysis N x ((N * m / p : ℕ) : ℤ) =
      if m ∈ strictCoprimeHalfSet p then
        (N : ℂ) * ((((occptCoeff0 N x p k₀).re + (occptCoeff1 N x p k₀).im : ℝ) : ℂ) +
          Complex.I * (((occptCoeff0 N x p k₀).im - (occptCoeff1 N x p k₀).re : ℝ) : ℂ))
      else
        (N : ℂ) * ((((occptCoeff0 N x p k₀).re - (occptCoeff1 N x p k₀).im : ℝ) : ℂ) +
          Complex.I * (((occptCoeff0 N x p k₀).im + (occptCoeff1 N x p k₀).re : ℝ) : ℂ)) := by
  dsimp only; by_cases hm_half : m ∈ strictCoprimeHalfSet p
  · simp only [hm_half, (mem_strictCoprimeHalfSet_iff.mp hm_half).2.1.2, ↓reduceIte]
    exact dftAnalysis_mul_div_re_im x hp m
  · rcases mem_coprimeSet_iff.mp hm with ⟨⟨hm1, hmp⟩, hcop⟩
    have hnot_le : ¬ m ≤ p / 2 := fun hle ↦
      hm_half (mem_strictCoprimeHalfSet_iff.mpr ⟨by omega, ⟨hm1, hle⟩, hcop⟩)
    have hm_lt : m < p := lt_of_le_of_ne hmp fun h ↦ by
      have hc : m.Coprime p := hcop; rw [h, Nat.coprime_self] at hc; omega
    have hcop' : Nat.Coprime (p - m) p := (Nat.coprime_self_sub_left (le_of_lt hm_lt)).mpr hcop
    have hk₀_half : p - m ∈ strictCoprimeHalfSet p := by
      rw [mem_strictCoprimeHalfSet_iff]; refine ⟨by omega, ⟨by omega, ?_⟩, hcop'⟩
      by_cases hmid : p = 2 * (p - m)
      · exact absurd (Nat.eq_one_of_dvd_coprimes hcop' dvd_rfl ⟨2, by omega⟩) (by omega)
      · omega
    simp only [hm_half, hnot_le, ↓reduceIte]
    simpa [Nat.sub_sub_self (le_of_lt hm_lt)] using
      dftAnalysis_mul_sub_div_re_im_of_mem_strictCoprimeHalfSet x hp hp3 hk₀_half

/-- Upper-half branch of the DFT-to-OCCPT relation for $m \in \tilde{U}_p$ (`upperCoprimeHalfSet p`)
with paired CCS index $k_0 = p - m \in \hat{U}_p$. -/
theorem dftAnalysis_mul_div_of_mem_upperCoprimeHalfSet {N p m : ℕ} [NeZero N] (x : Fin N → ℂ)
    (hp : p ∈ N.divisors) (hp3 : 3 ≤ p) (hm : m ∈ upperCoprimeHalfSet p) :
    dftAnalysis N x ((N * m / p : ℕ) : ℤ) =
      (N : ℂ) *
        ((((occptCoeff0 N x p ((p - m : ℕ) : ℤ)).re -
              (occptCoeff1 N x p ((p - m : ℕ) : ℤ)).im : ℝ) : ℂ) +
          Complex.I *
            (((occptCoeff0 N x p ((p - m : ℕ) : ℤ)).im +
                (occptCoeff1 N x p ((p - m : ℕ) : ℤ)).re : ℝ) : ℂ)) := by
  rcases mem_upperCoprimeHalfSet_iff.mp hm with ⟨hm_cop, hm_not⟩
  rcases mem_coprimeSet_iff.mp hm_cop with ⟨⟨hm1, _⟩, hcop⟩
  have hnot_le : ¬ m ≤ p / 2 := fun hle ↦
    hm_not (mem_strictCoprimeHalfSet_iff.mpr ⟨by omega, ⟨hm1, hle⟩, hcop⟩)
  simpa [hm_not, hnot_le] using dftAnalysis_mul_div_of_mem_coprimeSet x hp hp3 hm_cop

/-- Real-valued signals (`∀ n, (x n).im = 0`) have purely real OCCPT coefficients and simplified
DFT relations. -/
theorem occptCoeff_im_eq_zero_and_dftAnalysis_of_im_eq_zero {N : ℕ} [NeZero N] {x : Fin N → ℂ}
    (hx : ∀ n : Fin N, (x n).im = 0) :
    (∀ p : ℕ, ∀ k : ℤ, (occptCoeff0 N x p k).im = 0 ∧ (occptCoeff1 N x p k).im = 0) ∧
    (∀ {p : ℕ}, p ∈ N.divisors → p ≤ 2 →
      dftAnalysis N x ((N / p : ℕ) : ℤ) = ((N : ℝ) * (occptCoeff0 N x p 1).re : ℂ)) ∧
    (∀ {p m : ℕ}, p ∈ N.divisors → 3 ≤ p → m ∈ coprimeSet p →
      let k₀ := if m ≤ p / 2 then m else p - m
      dftAnalysis N x ((N * m / p : ℕ) : ℤ) =
        if m ∈ strictCoprimeHalfSet p then
          (N : ℂ) * (((occptCoeff0 N x p k₀).re : ℂ) - Complex.I * ((occptCoeff1 N x p k₀).re : ℂ))
        else
          (N : ℂ) * (((occptCoeff0 N x p k₀).re : ℂ) +
            Complex.I * ((occptCoeff1 N x p k₀).re : ℂ))) := by
  have him_sum : ∀ (c : ℝ) (f : Fin N → ℝ),
      (((c : ℂ))⁻¹ * ∑ n : Fin N, x n * (f n : ℂ)).im = 0 := fun c f ↦ by
    rw [show (∑ n : Fin N, x n * (f n : ℂ)) = ((∑ n : Fin N, (x n).re * f n : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      conv_lhs => rw [show x n = ((x n).re : ℂ) from Complex.ext rfl (by simp [hx n])]
      rw [Complex.ofReal_mul], ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_im]
  have him : ∀ p : ℕ, ∀ k : ℤ, (occptCoeff0 N x p k).im = 0 ∧ (occptCoeff1 N x p k).im = 0 :=
    fun p k ↦ ⟨by rw [occptCoeff0_def]; exact him_sum _ _,
      by rw [occptCoeff1_def]; split_ifs <;> [exact Complex.zero_im; exact him_sum _ _]⟩
  refine ⟨him, fun hp hp2 ↦ ?_, fun {p m} hp hp3 hm ↦ ?_⟩
  · rw [dftAnalysis_div_eq_mul_occptCoeff0_of_le_two x hp hp2]
    apply Complex.ext <;> simp [(him _ 1).1]
  · dsimp only; rw [dftAnalysis_mul_div_of_mem_coprimeSet x hp hp3 hm]
    set k₀ := if m ≤ p / 2 then m else p - m
    split_ifs <;> (simp only [(him p k₀).1, (him p k₀).2]; push_cast; ring)

end Papers.arxiv_2107_06173
