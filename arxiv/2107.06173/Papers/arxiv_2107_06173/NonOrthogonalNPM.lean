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

public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2107_06173.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2107_06173.ConjugatePairSums
import Papers.arxiv_2107_06173.NestedPeriodicDFT
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Non-Orthogonal Nested Periodic Matrices (`CCPT^(1)` and `CCPT^(2)`)

Section V of Shah–Chakka–Reddy (`arXiv:2107.06173v1`): rank-2 circulant matrices
$\mathbf{G}_{p, k}^{(1)}, \mathbf{G}_{p, k}^{(2)}$ and ``, 1-step downshifted
CCPS bases of $v_{p, k}$, generator blocks $\mathbf{\hat{C}}_{p_i}, \mathbf{\hat{D}}_{p_i}$,
Ramanujan subspaces, NPM structure of $\mathbf{C}, \mathbf{D}$, and $N \mid 4$ orthogonality.

## Main declarations

* `Papers.arxiv_2107_06173.rank_circulant_ccps1`, `ccps2FactorF`, `ccps2FactorFHat`,
  `circulant_ccps2_eq_neg_I_smul_mul_conjTranspose`, `rank_circulant_ccps2`.
* `Papers.arxiv_2107_06173.circDownshift_one_ccps1Vec`, `circDownshift_one_ccps2Vec`,
  `span_ccps1_shift_eq_ccsSubspace`, `linearIndependent_ccps1_shift_pair`,
  `span_ccps2_shift_eq_ccsSubspace`, `linearIndependent_ccps2_shift_pair`.
* `Papers.arxiv_2107_06173.ccpt1PeriodBlock`, `ccpt2PeriodBlock`,
  `divisorSubspace_ccpt1Block_eq_dftNPMBlock`, `divisorSubspace_ccpt2Block_eq_dftNPMBlock`,
  `isNestedPeriodicMatrix_ccpt1Matrix`, `isNestedPeriodicMatrix_ccpt2Matrix`,
  `ccpt1_synthesis_iff_analysis`, `ccpt2_synthesis_iff_analysis`.
* `Papers.arxiv_2107_06173.sum_fin_ccps1_mul_shift_one`, `sum_fin_ccps2_mul_shift_one`,
  `cos_two_pi_div_eq_zero_iff`, `sum_fin_four_ccps2_mul_shift_one`,
  `isDiag_transpose_ccpt1Matrix_mul_self_iff`, `isDiag_transpose_ccpt2Matrix_mul_self_iff`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2107.06173v1`), Section V ``–
  `` (lines 569–777).

## Formalization Notes

Section V (lines 598, 673, 767) claims $\langle c_{p_i, k}^{(2)}, c_{p_i, k}^{(2)1} \rangle \neq 0$
and non-orthogonality of $\mathbf{C}, \mathbf{D}$ for all $N$. Over $\mathrm{Fin}\ N$ this inner
product equals $2 N \cos(2 \pi k / p_i)$, vanishing on $\hat{U}_{p_i}$ iff $p_i = 4, k = 1$; thus
$\mathbf{C}^T \mathbf{C}$ and $\mathbf{D}^T \mathbf{D}$ are diagonal iff $N \mid 4$. See
`README.md#formalization-notes`. -/

public section
namespace Papers.arxiv_2107_06173
open scoped BigOperators Matrix ComplexConjugate

private lemma strictCoprimeHalfSet_bounds {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    3 ≤ p ∧ 1 ≤ k ∧ 2 * k < p ∧ Nat.Coprime k p := by
  rcases mem_strictCoprimeHalfSet_iff.mp hk with ⟨_, ⟨hk1, _⟩, hcop⟩
  refine ⟨by omega, hk1, ?_, hcop⟩; by_cases heq : 2 * k = p
  · have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨2, by omega⟩; omega
  · omega
private lemma mem_ccpsIndexSet_of_half {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    k ∈ ccpsIndexSet p :=
  mem_ccpsIndexSet_iff.mpr (Or.inr ⟨by have := (strictCoprimeHalfSet_bounds hk).1; omega, hk⟩)
private lemma fin_sub_cast_zmod (M : ℕ) (r c : Fin M) :
    (((r - c : Fin M) : ℤ) : ZMod M) = (r.1 : ZMod M) - (c.1 : ZMod M) := by
  rw [Int.cast_natCast, Fin.sub_def, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_sub (le_of_lt c.2), ZMod.natCast_self, zero_sub, neg_add_eq_sub]
private lemma star_dftAtom (p : ℕ) [NeZero p] (m n : ℤ) :
    star (dftAtom p m n) = dftAtom p ((p : ℤ) - m) n := by
  have hst (x : ZMod p) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
    rw [← starRingEnd_apply, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
  rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, hst]
  congr 1; simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub, neg_mul]
private lemma dftAtom_mul_conj_freq (p : ℕ) [NeZero p] (m : ℤ) (r c : Fin p) :
    dftAtom p m (r : ℤ) * dftAtom p ((p : ℤ) - m) (c : ℤ) =
      dftAtom p m ((r - c : Fin p) : ℤ) := by
  rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, ← AddChar.map_add_eq_mul]
  congr 1; rw [fin_sub_cast_zmod]; simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self]
  ring

/-! ### Section V (part 1): Circulant matrices `G_{p, k}^{(1)}` and `G_{p, k}^{(2)}` -/

private def ccsPairIdx {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) : Fin 2 → Fin p :=
  have hb := strictCoprimeHalfSet_bounds hk; ![⟨k, by omega⟩, ⟨p - k, by omega⟩]
private lemma injective_ccsPairIdx {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    Function.Injective (ccsPairIdx hk) := by
  rcases strictCoprimeHalfSet_bounds hk with ⟨_, _, h2k, _⟩
  have hne : (⟨k, by omega⟩ : Fin p) ≠ ⟨p - k, by omega⟩ := fun h ↦ by
    have hv := Fin.ext_iff.mp h; dsimp at hv; omega
  intro a b hab
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hab hne | exact absurd hab.symm hne

/-- Circulant matrix $\mathbf{G}_{p, k}^{(1)}$ has rank $2$ (`bare_jrnl.tex`, line 570). -/
theorem rank_circulant_ccps1 {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    (Matrix.circulant (fun n : Fin p ↦ (ccps1 p k (n : ℤ) : ℂ))).rank = 2 := by
  rcases strictCoprimeHalfSet_bounds hk with ⟨hp3, _, h2k, _⟩; have : NeZero p := ⟨by omega⟩
  rw [show (fun n : Fin p ↦ (ccps1 p k (n : ℤ) : ℂ)) =
      fun n : Fin p ↦ ∑ i : Fin 2, dftAtom p (ccsPairIdx hk i : ℤ) (n : ℤ) by
    ext n; rw [ccps1_ofReal_eq_dftAtom_add hp3, Fin.sum_univ_two]
    dsimp [ccsPairIdx]; rw [Nat.cast_sub (by omega)]]
  exact rank_circulant_sum_dftAtom p (injective_ccsPairIdx hk)

/-- DFT pair matrix $\mathbf{F} = [S_{p, k},\ S_{p, p - k}]$ (``). -/
noncomputable def ccps2FactorF (p k : ℕ) : Matrix (Fin p) (Fin 2) ℂ :=
  Matrix.of fun (n : Fin p) (j : Fin 2) ↦ if j = 0 then dftAtom p k n else dftAtom p ((p : ℤ) - k) n
theorem ccps2FactorF_def (p k : ℕ) : ccps2FactorF p k = Matrix.of fun (n : Fin p) (j : Fin 2) ↦
    if j = 0 then dftAtom p k n else dftAtom p ((p : ℤ) - k) n := by rfl
@[simp] theorem ccps2FactorF_apply (p k : ℕ) (n : Fin p) (j : Fin 2) : ccps2FactorF p k n j =
    if j = 0 then dftAtom p k n else dftAtom p ((p : ℤ) - k) n := by rfl

/-- Signed DFT pair matrix $\mathbf{\hat{F}} = [S_{p, k},\ -S_{p, p - k}]$
(``). -/
noncomputable def ccps2FactorFHat (p k : ℕ) : Matrix (Fin p) (Fin 2) ℂ :=
  Matrix.of fun (n : Fin p) (j : Fin 2) ↦
    if j = 0 then dftAtom p k n else -dftAtom p ((p : ℤ) - k) n
theorem ccps2FactorFHat_def (p k : ℕ) :
    ccps2FactorFHat p k = Matrix.of fun (n : Fin p) (j : Fin 2) ↦
      if j = 0 then dftAtom p k n else -dftAtom p ((p : ℤ) - k) n := by rfl
@[simp] theorem ccps2FactorFHat_apply (p k : ℕ) (n : Fin p) (j : Fin 2) : ccps2FactorFHat p k n j =
    if j = 0 then dftAtom p k n else -dftAtom p ((p : ℤ) - k) n := by rfl

/-- Entries of $\mathbf{F}^H$ (`bare_jrnl.tex`, lines 625–628). -/
theorem conjTranspose_ccps2FactorF_apply (p : ℕ) [NeZero p] (k : ℕ) (j : Fin 2)
    (n : Fin p) : (ccps2FactorF p k)ᴴ j n =
      if j = 0 then dftAtom p ((p : ℤ) - k) n else dftAtom p k n := by
  rw [Matrix.conjTranspose_apply, ccps2FactorF_apply]; split_ifs <;> simp [star_dftAtom]
/-- Entries of $\mathbf{\hat{F}}^H$ (`bare_jrnl.tex`, lines 632–635). -/
theorem conjTranspose_ccps2FactorFHat_apply (p : ℕ) [NeZero p] (k : ℕ) (j : Fin 2)
    (n : Fin p) : (ccps2FactorFHat p k)ᴴ j n =
      if j = 0 then dftAtom p ((p : ℤ) - k) n else -dftAtom p k n := by
  rw [Matrix.conjTranspose_apply, ccps2FactorFHat_apply]; split_ifs <;> simp [star_dftAtom]

/-- Factorization $\mathbf{G}_{p, k}^{(2)} = -j (\mathbf{F} \mathbf{\hat{F}}^H)$
(``). -/
theorem circulant_ccps2_eq_neg_I_smul_mul_conjTranspose {p : ℕ} (hp3 : 3 ≤ p) (k : ℕ) :
    Matrix.circulant (fun n : Fin p ↦ (ccps2 p k (n : ℤ) : ℂ)) =
      (-Complex.I) • (ccps2FactorF p k * (ccps2FactorFHat p k)ᴴ) := by
  have : NeZero p := ⟨by omega⟩; ext r c
  rw [Matrix.circulant_apply, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp3, Matrix.smul_apply,
    smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [ccps2FactorF_apply, conjTranspose_ccps2FactorFHat_apply, ↓reduceIte, one_ne_zero,
    mul_neg, dftAtom_mul_conj_freq]
  have hrev := dftAtom_mul_conj_freq p ((p : ℤ) - k) r c; rw [sub_sub_cancel] at hrev
  rw [hrev]; ring

/-- The column span of $\mathbf{F}$ equals `ccsSubspace p p k`. -/
theorem span_cols_ccps2FactorF_eq_ccsSubspace (p k : ℕ) :
    Submodule.span ℂ (Set.range (ccps2FactorF p k).col) = ccsSubspace p p k := by
  rw [ccsSubspace_def]; congr 1; ext v
  simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [show (ccps2FactorF p k).col 0 = dftVec p p k by ext n; simp,
    show (ccps2FactorF p k).col 1 = dftVec p p ((p : ℤ) - k) by ext n; simp]; tauto

private lemma conjTranspose_ccps2FactorFHat_mul_self {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    (ccps2FactorFHat p k)ᴴ * ccps2FactorFHat p k = (p : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rcases strictCoprimeHalfSet_bounds hk with ⟨hp3, _, h2k, _⟩; have : NeZero p := ⟨by omega⟩
  let D : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]
  have hFHat : ccps2FactorFHat p k = dftSubmatrix p (ccsPairIdx hk) * D := by
    ext n j; rw [Matrix.mul_diagonal]; fin_cases j
    · simp [ccsPairIdx]
    · simp [ccsPairIdx, Nat.cast_sub (by omega : k ≤ p)]
  have hDH : Dᴴ = D := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  have hD2 : D * D = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [D]
  rw [hFHat, Matrix.conjTranspose_mul, hDH, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (dftSubmatrix p (ccsPairIdx hk)),
    conjTranspose_dftSubmatrix_mul_self p (injective_ccsPairIdx hk), Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, hD2]

/-- Column space of $\mathbf{G}_{p, k}^{(2)}$ equals `ccsSubspace p p k` (line 639). -/
theorem span_cols_circulant_ccps2_eq_ccsSubspace {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    Submodule.span ℂ
        (Set.range (Matrix.circulant (fun n : Fin p ↦ (ccps2 p k (n : ℤ) : ℂ))).col) =
      ccsSubspace p p k := by
  rcases strictCoprimeHalfSet_bounds hk with ⟨hp3, _, _, _⟩
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← span_cols_ccps2FactorF_eq_ccsSubspace, ← Matrix.range_mulVecLin, ← Matrix.range_mulVecLin,
    circulant_ccps2_eq_neg_I_smul_mul_conjTranspose hp3 k]
  refine le_antisymm (fun _ ⟨v, hv⟩ ↦ ⟨(-Complex.I) • ((ccps2FactorFHat p k)ᴴ *ᵥ v), ?_⟩)
    (fun _ ⟨w, hw⟩ ↦ ⟨(Complex.I * (p : ℂ)⁻¹) • (ccps2FactorFHat p k *ᵥ w), ?_⟩)
  · rw [← hv, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  · rw [← hw, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      conjTranspose_ccps2FactorFHat_mul_self hk, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mulVec, smul_smul, smul_smul, show (-Complex.I * (Complex.I * (p : ℂ)⁻¹) *
        (p : ℂ)) = 1 by rw [mul_assoc (-Complex.I), mul_assoc Complex.I, inv_mul_cancel₀ hpC,
        mul_one, neg_mul, Complex.I_mul_I, neg_neg], one_smul]

/-- Circulant matrix $\mathbf{G}_{p, k}^{(2)}$ has rank $2$ (`bare_jrnl.tex`, line 615). -/
theorem rank_circulant_ccps2 {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    (Matrix.circulant (fun n : Fin p ↦ (ccps2 p k (n : ℤ) : ℂ))).rank = 2 := by
  have : NeZero p := ⟨by have := (strictCoprimeHalfSet_bounds hk).1; omega⟩
  rw [Matrix.rank_eq_finrank_span_cols, span_cols_circulant_ccps2_eq_ccsSubspace hk,
    finrank_ccsSubspace dvd_rfl hk]

/-! ### Section V (part 2): Shifted CCPS pairs as bases of `v_{p, k}` -/

private noncomputable abbrev ccpsB (b : Bool) : ℕ → ℤ → ℤ → ℝ := cond b ccps2 ccps1
private noncomputable abbrev ccpsVecB (b : Bool) (N p : ℕ) (k : ℤ) : Fin N → ℂ :=
  cond b (ccps2Vec N p k) (ccps1Vec N p k)
private noncomputable abbrev ccptGenB (b : Bool) (N p : ℕ) : Matrix (Fin N) (Fin p.totient) ℂ :=
  cond b (ccpt2GenBlock N p) (ccpt1GenBlock N p)
private noncomputable abbrev ccptBlockB (b : Bool) (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin N) (Fin (divisorOrderEmb N i).totient) ℂ :=
  cond b (ccpt2Block N i) (ccpt1Block N i)
private noncomputable abbrev ccptMatrixB (b : Bool) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  cond b (ccpt2Matrix N) (ccpt1Matrix N)

private lemma ccpsB_eq_of_zmod_eq (b : Bool) {p : ℕ} [NeZero p] (k : ℤ) {m₁ m₂ : ℤ}
    (h : (m₁ : ZMod p) = (m₂ : ZMod p)) : ccpsB b p k m₁ = ccpsB b p k m₂ := by
  have hper : Function.Periodic (ccpsB b p k) p := by
    cases b
    · exact ccps1_add_period_right (NeZero.pos p) k
    · exact ccps2_add_period_right (NeZero.pos p) k
  rcases (ZMod.intCast_eq_intCast_iff_dvd_sub m₂ m₁ p).mp h.symm with ⟨q, hq⟩
  rw [show m₁ = m₂ + q • (p : ℤ) by rw [zsmul_eq_mul]; linear_combination hq]
  exact hper.zsmul q m₂
private lemma circDownshift_one_ccpsVecB (b : Bool) {N p : ℕ} [NeZero N] (hp : p ∣ N) (k : ℤ)
    (n : Fin N) : circDownshift 1 (ccpsVecB b N p k) n = (ccpsB b p k ((n : ℤ) - 1) : ℂ) := by
  have : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp (NeZero.pos N)).ne'⟩
  rw [circDownshift_apply, show ccpsVecB b N p k (n - Fin.ofNat N 1) =
      (ccpsB b p k ((n - Fin.ofNat N 1 : Fin N) : ℤ) : ℂ) by cases b <;> simp]
  have hz : (((n - Fin.ofNat N 1 : Fin N) : ℤ) : ZMod N) = (((n : ℤ) - 1 : ℤ) : ZMod N) := by
    rw [fin_sub_cast_zmod, Fin.val_ofNat, ZMod.natCast_mod]; simp
  exact congrArg Complex.ofReal (ccpsB_eq_of_zmod_eq b k ((ZMod.intCast_eq_intCast_iff_dvd_sub
    _ _ p).mpr (dvd_trans (Int.natCast_dvd_natCast.mpr hp)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).mp hz))))

/-- For $p \mid N$ (`N ≥ 1`), `circDownshift 1 (ccps1Vec N p k) n = ccps1 p k (n - 1)`. -/
theorem circDownshift_one_ccps1Vec {N p : ℕ} [NeZero N] (hp : p ∣ N) (k : ℤ) (n : Fin N) :
    circDownshift 1 (ccps1Vec N p k) n = (ccps1 p k ((n : ℤ) - 1) : ℂ) :=
  circDownshift_one_ccpsVecB false hp k n
/-- For $p \mid N$ (`N ≥ 1`), `circDownshift 1 (ccps2Vec N p k) n = ccps2 p k (n - 1)`. -/
theorem circDownshift_one_ccps2Vec {N p : ℕ} [NeZero N] (hp : p ∣ N) (k : ℤ) (n : Fin N) :
    circDownshift 1 (ccps2Vec N p k) n = (ccps2 p k ((n : ℤ) - 1) : ℂ) :=
  circDownshift_one_ccpsVecB true hp k n

private lemma span_ccpsVecB_shift (b : Bool) {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    Submodule.span ℂ ({ccpsVecB b N p k, circDownshift 1 (ccpsVecB b N p k)} : Set (Fin N → ℂ)) =
      ccsSubspace N p k := by
  rcases strictCoprimeHalfSet_bounds hk with ⟨hp3, _, h2k, _⟩; have : NeZero p := ⟨by omega⟩
  let c₀ : ℂ := cond b (-Complex.I) 1; let c₁ : ℂ := cond b Complex.I 1
  let α := dftAtom p (-(k : ℤ)) 1; let β := dftAtom p (k : ℤ) 1
  let u := dftVec N p (k : ℤ); let v := dftVec N p ((p : ℤ) - (k : ℤ))
  have hc₀ : c₀ ≠ 0 := by cases b <;> simp [c₀, Complex.I_ne_zero]
  have hc₁ : c₁ ≠ 0 := by cases b <;> simp [c₁, Complex.I_ne_zero]
  have hne : α ≠ β := fun heq ↦ by
    dsimp only [α, β] at heq
    rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, Int.cast_one, mul_one, mul_one,
      Int.cast_neg, Int.cast_natCast] at heq
    have hz := ZMod.injective_toCircle (Subtype.ext (by simpa [ZMod.stdAddChar_apply] using heq))
    have h0 : ((2 * k : ℕ) : ZMod p) = 0 := by
      simpa [two_mul] using (show (k : ZMod p) + (k : ZMod p) = 0 by linear_combination -hz)
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h0); omega
  have heuler (m : ℤ) : (ccpsB b p k m : ℂ) =
      c₀ * dftAtom p k m + c₁ * dftAtom p ((p : ℤ) - k) m := by
    cases b <;> simp only [ccpsB, c₀, c₁, Bool.cond_false, Bool.cond_true,
      ccps1_ofReal_eq_dftAtom_add hp3, ccps2_ofReal_eq_neg_I_mul_dftAtom_sub hp3] <;> ring
  have hsh (m n : ℤ) : dftAtom p m (n - 1) = dftAtom p (-m) 1 * dftAtom p m n := by
    rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar,
      ← AddChar.map_add_eq_mul]; congr 1; simp only [Int.cast_sub, Int.cast_neg, Int.cast_one]; ring
  rw [show circDownshift 1 (ccpsVecB b N p k) = (α * c₀) • u + (β * c₁) • v by
      ext n; rw [circDownshift_one_ccpsVecB b hp, heuler, hsh, hsh,
        show dftAtom p (-((p : ℤ) - k)) 1 = β by
          dsimp only [β]; rw [dftAtom_eq_stdAddChar, dftAtom_eq_stdAddChar]; congr 1
          simp only [Int.cast_neg, Int.cast_sub, Int.cast_natCast, ZMod.natCast_self, zero_sub,
            neg_neg]]
      simp only [Pi.add_apply, Pi.smul_apply, dftVec_apply, smul_eq_mul, u, v, α, β]; ring,
    show ccpsVecB b N p k = c₀ • u + c₁ • v by
      ext n; rw [show ccpsVecB b N p k n = (ccpsB b p k n : ℂ) by cases b <;> simp, heuler]
      simp [u, v], ccsSubspace_def]
  set S := Submodule.span ℂ ({c₀ • u + c₁ • v, (α * c₀) • u + (β * c₁) • v} : Set (Fin N → ℂ))
  have hs0 : c₀ • u + c₁ • v ∈ S := Submodule.subset_span (Set.mem_insert _ _)
  have hs1 : (α * c₀) • u + (β * c₁) • v ∈ S := Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ (rfl | rfl) <;> refine Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rintro x (hx | hx) <;> rw [hx]
    · change u ∈ S
      rw [← show (c₀ * (β - α))⁻¹ • (β • (c₀ • u + c₁ • v) - ((α * c₀) • u + (β * c₁) • v)) = u by
        rw [smul_add, smul_smul, smul_smul, mul_comm β c₁, add_sub_add_right_eq_sub, ← sub_smul,
          smul_smul, show β * c₀ - α * c₀ = c₀ * (β - α) by ring,
          inv_mul_cancel₀ (mul_ne_zero hc₀ (sub_ne_zero.mpr hne.symm)), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem β hs0) hs1)
    · change v ∈ S
      rw [← show (c₁ * (α - β))⁻¹ • (α • (c₀ • u + c₁ • v) - ((α * c₀) • u + (β * c₁) • v)) = v by
        rw [smul_add, smul_smul, smul_smul, add_sub_add_left_eq_sub, ← sub_smul, smul_smul,
          show α * c₁ - β * c₁ = c₁ * (α - β) by ring,
          inv_mul_cancel₀ (mul_ne_zero hc₁ (sub_ne_zero.mpr hne)), one_smul]]
      exact S.smul_mem _ (S.sub_mem (S.smul_mem α hs0) hs1)

/-- Shifted pair `{ccps1Vec N p k, circDownshift 1 (ccps1Vec N p k)}` spans `ccsSubspace N p k`. -/
theorem span_ccps1_shift_eq_ccsSubspace {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    Submodule.span ℂ ({ccps1Vec N p k, circDownshift 1 (ccps1Vec N p k)} : Set (Fin N → ℂ)) =
      ccsSubspace N p k := span_ccpsVecB_shift false hp hk
/-- Shifted pair `{ccps2Vec N p k, circDownshift 1 (ccps2Vec N p k)}` spans `ccsSubspace N p k`. -/
theorem span_ccps2_shift_eq_ccsSubspace {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    Submodule.span ℂ ({ccps2Vec N p k, circDownshift 1 (ccps2Vec N p k)} : Set (Fin N → ℂ)) =
      ccsSubspace N p k := span_ccpsVecB_shift true hp hk

private lemma linearIndependent_pair_of_finrank {V : Type*} [AddCommGroup V] [Module ℂ V]
    {v₀ v₁ : V} (hfin : Module.finrank ℂ (Submodule.span ℂ ({v₀, v₁} : Set V)) = 2) :
    LinearIndependent ℂ ![v₀, v₁] :=
  linearIndependent_iff_card_eq_finrank_span.mpr (by
    rw [Set.finrank, show Set.range ![v₀, v₁] = ({v₀, v₁} : Set V) by
      ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto,
      hfin, Fintype.card_fin])
/-- Linear independence of `![ccps1Vec N p k, circDownshift 1 (ccps1Vec N p k)]` (line 572). -/
theorem linearIndependent_ccps1_shift_pair {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    LinearIndependent ℂ ![ccps1Vec N p k, circDownshift 1 (ccps1Vec N p k)] :=
  linearIndependent_pair_of_finrank
    (by rw [span_ccps1_shift_eq_ccsSubspace hp hk, finrank_ccsSubspace hp hk])
/-- Linear independence of `![ccps2Vec N p k, circDownshift 1 (ccps2Vec N p k)]` (line 643). -/
theorem linearIndependent_ccps2_shift_pair {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    LinearIndependent ℂ ![ccps2Vec N p k, circDownshift 1 (ccps2Vec N p k)] :=
  linearIndependent_pair_of_finrank
    (by rw [span_ccps2_shift_eq_ccsSubspace hp hk, finrank_ccsSubspace hp hk])

/-! ### Section V (part 3): Generator blocks, Ramanujan subspaces, and NPM structure -/

private lemma ccptGenB_apply (b : Bool) (N p : ℕ) (n : Fin N) (j : Fin p.totient) :
    ccptGenB b N p n j = if hp3 : 3 ≤ p then
        if j.1 % 2 = 0 then (ccpsB b p (ccsFreqAt p hp3 j) n : ℂ)
        else (ccpsB b p (ccsFreqAt p hp3 j) ((n : ℤ) - 1) : ℂ)
      else (ccpsB b p 1 n : ℂ) := by cases b <;> simp
private lemma ccptGenB_apply_shift (b : Bool) {N p : ℕ} (hp3 : 3 ≤ p) (n : Fin N)
    (j : Fin p.totient) : ccptGenB b N p n j =
      (ccpsB b p (ccsFreqAt p hp3 j) ((n : ℤ) - if j.1 % 2 = 0 then 0 else 1) : ℂ) := by
  rw [ccptGenB_apply, dite_eq_left hp3]; split_ifs <;> simp
private lemma conjTranspose_ccptGenB (b : Bool) (N p : ℕ) :
    (ccptGenB b N p)ᴴ = (ccptGenB b N p)ᵀ := by
  ext j n; rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, ccptGenB_apply]
  split_ifs <;> simp
private lemma ccptBlockB_eq_gen (b : Bool) (N : ℕ) (i : Fin N.divisors.card) :
    ccptBlockB b N i = ccptGenB b N (divisorOrderEmb N i) := by
  cases b <;> simp [ccpt1Block_def, ccpt2Block_def]
private lemma sum_fin_ccpsB_mul (b : Bool) {N p : ℕ} [NeZero N] (hp : p ∣ N) {k₁ k₂ : ℕ}
    (hk₁ : k₁ ∈ ccpsIndexSet p) (hk₂ : k₂ ∈ ccpsIndexSet p) (l₁ l₂ : ℤ) :
    (∑ n : Fin N, ccpsB b p k₁ ((n : ℤ) - l₁) * ccpsB b p k₂ ((n : ℤ) - l₂)) = if k₁ = k₂ then
      2 * (N : ℝ) * ccpsScale p * Real.cos (2 * Real.pi * k₁ * ((l₁ - l₂ : ℤ) : ℝ) / p) else 0 := by
  cases b
  · simpa using sum_fin_ccps1_mul_ccps1 hp hp hk₁ hk₂ l₁ l₂
  · simpa using sum_fin_ccps2_mul_ccps2 hp hp hk₁ hk₂ l₁ l₂

/-- Single-period $p_i \times \varphi(p_i)$ block $\mathbf{\hat{C}}_{p_i}$ (``). -/
noncomputable def ccpt1PeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin (divisorOrderEmb N i)) (Fin (divisorOrderEmb N i).totient) ℂ :=
  ccpt1GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i)
theorem ccpt1PeriodBlock_def (N : ℕ) (i : Fin N.divisors.card) :
    ccpt1PeriodBlock N i = ccpt1GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) := by rfl
@[simp] theorem ccpt1PeriodBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (r : Fin (divisorOrderEmb N i)) (j : Fin (divisorOrderEmb N i).totient) :
    ccpt1PeriodBlock N i r j = ccpt1GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) r j := by
  rfl
/-- Single-period $p_i \times \varphi(p_i)$ block $\mathbf{\hat{D}}_{p_i}$ (``). -/
noncomputable def ccpt2PeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    Matrix (Fin (divisorOrderEmb N i)) (Fin (divisorOrderEmb N i).totient) ℂ :=
  ccpt2GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i)
theorem ccpt2PeriodBlock_def (N : ℕ) (i : Fin N.divisors.card) :
    ccpt2PeriodBlock N i = ccpt2GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) := by rfl
@[simp] theorem ccpt2PeriodBlock_apply (N : ℕ) (i : Fin N.divisors.card)
    (r : Fin (divisorOrderEmb N i)) (j : Fin (divisorOrderEmb N i).totient) :
    ccpt2PeriodBlock N i r j = ccpt2GenBlock (divisorOrderEmb N i) (divisorOrderEmb N i) r j := by
  rfl

private lemma ccptBlockB_mod (b : Bool) (N : ℕ) (i : Fin N.divisors.card) (n : Fin N)
    (j : Fin (divisorOrderEmb N i).totient) :
    ccptBlockB b N i n j = ccptGenB b (divisorOrderEmb N i) (divisorOrderEmb N i)
        ⟨n.1 % divisorOrderEmb N i, Nat.mod_lt _ (divisorOrderEmb_pos i)⟩ j := by
  have : NeZero (divisorOrderEmb N i) := ⟨(divisorOrderEmb_pos i).ne'⟩
  have hm (k l : ℤ) : ccpsB b (divisorOrderEmb N i) k ((n.1 : ℤ) - l) =
      ccpsB b (divisorOrderEmb N i) k (((n.1 % divisorOrderEmb N i : ℕ) : ℤ) - l) :=
    ccpsB_eq_of_zmod_eq b k (by simp)
  rw [ccptBlockB_eq_gen, ccptGenB_apply, ccptGenB_apply]; split_ifs
  · simpa using congrArg Complex.ofReal (hm _ 0)
  · exact congrArg Complex.ofReal (hm _ 1)
  · simpa using congrArg Complex.ofReal (hm 1 0)
/-- Periodic repetition (``): `ccpt1Block N i` repeats modulo $p_i$. -/
theorem ccpt1Block_apply_eq_ccpt1PeriodBlock_mod (N : ℕ) (i : Fin N.divisors.card) (n : Fin N)
    (j : Fin (divisorOrderEmb N i).totient) : ccpt1Block N i n j =
      ccpt1PeriodBlock N i ⟨n.1 % divisorOrderEmb N i, Nat.mod_lt _ (divisorOrderEmb_pos i)⟩ j := by
  rw [ccpt1PeriodBlock_apply]; exact ccptBlockB_mod false N i n j
/-- Periodic repetition (``): `ccpt2Block N i` repeats modulo $p_i$. -/
theorem ccpt2Block_apply_eq_ccpt2PeriodBlock_mod (N : ℕ) (i : Fin N.divisors.card) (n : Fin N)
    (j : Fin (divisorOrderEmb N i).totient) : ccpt2Block N i n j =
      ccpt2PeriodBlock N i ⟨n.1 % divisorOrderEmb N i, Nat.mod_lt _ (divisorOrderEmb_pos i)⟩ j := by
  rw [ccpt2PeriodBlock_apply]; exact ccptBlockB_mod true N i n j

private lemma conjTranspose_ccptGenB_mul_self_of_ne (b : Bool) {N p : ℕ} [NeZero N] (hp : p ∣ N)
    (hp3 : 3 ≤ p) {j₁ j₂ : Fin p.totient} (hne : j₁.1 / 2 ≠ j₂.1 / 2) :
    ((ccptGenB b N p)ᴴ * ccptGenB b N p) j₁ j₂ = 0 := by
  have hk_ne : ccsFreqAt p hp3 j₁ ≠ ccsFreqAt p hp3 j₂ := mt (ccsFreqAt_eq_iff hp3 j₁ j₂).mp hne
  rw [conjTranspose_ccptGenB, Matrix.mul_apply,
    show (∑ n : Fin N, (ccptGenB b N p)ᵀ j₁ n * ccptGenB b N p n j₂) =
      ((∑ n : Fin N, ccpsB b p (ccsFreqAt p hp3 j₁) ((n : ℤ) - if j₁.1 % 2 = 0 then 0 else 1) *
        ccpsB b p (ccsFreqAt p hp3 j₂) ((n : ℤ) - if j₂.1 % 2 = 0 then 0 else 1) : ℝ) : ℂ) by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Matrix.transpose_apply, ccptGenB_apply_shift b hp3, ccptGenB_apply_shift b hp3,
        Complex.ofReal_mul],
    sum_fin_ccpsB_mul b hp (mem_ccpsIndexSet_of_half (ccsFreqAt_mem hp3 j₁))
      (mem_ccpsIndexSet_of_half (ccsFreqAt_mem hp3 j₂)), ite_eq_right hk_ne, Complex.ofReal_zero]
/-- CCS-wise column orthogonality within `ccpt1GenBlock N p` (`bare_jrnl.tex`, lines 652, 774). -/
theorem conjTranspose_ccpt1GenBlock_mul_self_of_ne {N p : ℕ} [NeZero N] (hp : p ∣ N)
    (hp3 : 3 ≤ p) {j₁ j₂ : Fin p.totient} (hne : j₁.1 / 2 ≠ j₂.1 / 2) :
    ((ccpt1GenBlock N p)ᴴ * ccpt1GenBlock N p) j₁ j₂ = 0 :=
  conjTranspose_ccptGenB_mul_self_of_ne false hp hp3 hne
/-- CCS-wise column orthogonality within `ccpt2GenBlock N p` (`bare_jrnl.tex`, line 652). -/
theorem conjTranspose_ccpt2GenBlock_mul_self_of_ne {N p : ℕ} [NeZero N] (hp : p ∣ N)
    (hp3 : 3 ≤ p) {j₁ j₂ : Fin p.totient} (hne : j₁.1 / 2 ≠ j₂.1 / 2) :
    ((ccpt2GenBlock N p)ᴴ * ccpt2GenBlock N p) j₁ j₂ = 0 :=
  conjTranspose_ccptGenB_mul_self_of_ne true hp hp3 hne

private lemma divisorSubspace_ccptBlockB_eq_dftNPMBlock (b : Bool) (N : ℕ) [NeZero N]
    (i : Fin N.divisors.card) :
    divisorSubspace N (ccptBlockB b N) i = divisorSubspace N (dftNPMBlock N) i := by
  have hvec (p : ℕ) (k : ℤ) (n : Fin N) : (ccpsB b p k n : ℂ) = ccpsVecB b N p k n := by
    cases b <;> simp
  by_cases hp3 : 3 ≤ divisorOrderEmb N i
  · have hcol (j : Fin (divisorOrderEmb N i).totient) : (fun n ↦ ccptBlockB b N i n j) =
        if j.1 % 2 = 0 then ccpsVecB b N (divisorOrderEmb N i) (ccsFreqAt _ hp3 j)
        else circDownshift 1 (ccpsVecB b N (divisorOrderEmb N i) (ccsFreqAt _ hp3 j)) := by
      ext n; split_ifs with hj <;> rw [ccptBlockB_eq_gen, ccptGenB_apply, dite_eq_left hp3]
      · rw [ite_eq_left hj, hvec]
      · rw [ite_eq_right hj, circDownshift_one_ccpsVecB b (divisorOrderEmb_dvd i)]
    rw [divisorSubspace_dftNPMBlock_eq_biSup_ccsSubspace i hp3]
    refine le_antisymm ?_ (iSup₂_le fun k hk ↦ ?_)
    · rw [divisorSubspace_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      have hk := ccsFreqAt_mem hp3 j
      refine Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem hk ?_)
      dsimp only; rw [← span_ccpsVecB_shift b (divisorOrderEmb_dvd i) hk, hcol]; split_ifs
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    · rcases exists_ccsFreqAt_pair hp3 hk with ⟨j₀, j₁, hj₀, hj₁, hk₀, hk₁⟩
      rw [← span_ccpsVecB_shift b (divisorOrderEmb_dvd i) hk, Submodule.span_le]
      rintro v (hv | hv) <;> rw [hv, divisorSubspace_def]
      · refine Submodule.subset_span ⟨j₀, ?_⟩; dsimp only; rw [hcol, ite_eq_left hj₀, hk₀]
      · refine Submodule.subset_span ⟨j₁, ?_⟩; dsimp only
        rw [hcol, ite_eq_right (by omega : j₁.1 % 2 ≠ 0), hk₁]
  · rw [divisorSubspace_def, divisorSubspace_def]; congr 2; ext j n
    have hp1 : 1 ≤ divisorOrderEmb N i := divisorOrderEmb_pos i
    have hcop1 : coprimeOrderEmb (divisorOrderEmb N i) hp1 j = 1 := by
      rcases mem_coprimeSet_iff.mp (coprimeOrderEmb_mem hp1 j) with ⟨⟨_, _⟩, hcop⟩; by_contra hne
      have h2 : coprimeOrderEmb (divisorOrderEmb N i) hp1 j = 2 ∧ divisorOrderEmb N i = 2 :=
        ⟨by omega, by omega⟩
      rw [h2.1, h2.2] at hcop; norm_num at hcop
    rw [ccptBlockB_eq_gen, ccptGenB_apply, dite_eq_right hp3, dftNPMBlock_apply, hcop1]
    rcases (by omega : divisorOrderEmb N i = 1 ∨ divisorOrderEmb N i = 2) with h1 | h2
    · rw [h1, show ccpsB b 1 1 n = 1 by cases b <;> simp [ccps1_one], Complex.ofReal_one]
      have : NeZero (1 : ℕ) := inferInstance
      rw [dftAtom_eq_stdAddChar]
      exact ((congrArg ZMod.stdAddChar (Subsingleton.elim _ (0 : ZMod 1))).trans
        (AddChar.map_zero_eq_one _)).symm
    · rw [h2, show ccpsB b 2 1 n = (-1 : ℝ) ^ n.1 by cases b <;> simp [ccps1_two_one], dftAtom_def,
        show 2 * ↑Real.pi * Complex.I * (((1 : ℕ) : ℤ) : ℂ) * ((n : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
          (n.1 : ℂ) * (↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_nat_mul, Complex.exp_pi_mul_I]; push_cast; rfl
/-- `ccpt1Block N i` and `dftNPMBlock N i` span the same divisor subspace $s_{p_i}$. -/
theorem divisorSubspace_ccpt1Block_eq_dftNPMBlock (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    divisorSubspace N (ccpt1Block N) i = divisorSubspace N (dftNPMBlock N) i :=
  divisorSubspace_ccptBlockB_eq_dftNPMBlock false N i
/-- `ccpt2Block N i` and `dftNPMBlock N i` span the same divisor subspace $s_{p_i}$ (line 670). -/
theorem divisorSubspace_ccpt2Block_eq_dftNPMBlock (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    divisorSubspace N (ccpt2Block N) i = divisorSubspace N (dftNPMBlock N) i :=
  divisorSubspace_ccptBlockB_eq_dftNPMBlock true N i
/-- `ccpt1Block N i` and `rptBlock N i` span the same Ramanujan subspace $s_{p_i}$. -/
theorem divisorSubspace_ccpt1Block_eq_rptBlock (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    divisorSubspace N (ccpt1Block N) i = divisorSubspace N (rptBlock N) i := by
  rw [divisorSubspace_ccpt1Block_eq_dftNPMBlock, divisorSubspace_rptBlock_eq_dftNPMBlock]
/-- `ccpt2Block N i` and `rptBlock N i` span the same Ramanujan subspace $s_{p_i}$ (line 670). -/
theorem divisorSubspace_ccpt2Block_eq_rptBlock (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    divisorSubspace N (ccpt2Block N) i = divisorSubspace N (rptBlock N) i := by
  rw [divisorSubspace_ccpt2Block_eq_dftNPMBlock, divisorSubspace_rptBlock_eq_dftNPMBlock]

private lemma rank_ccptBlockB (b : Bool) (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (ccptBlockB b N i).rank = (divisorOrderEmb N i).totient := by
  rw [Matrix.rank_eq_finrank_span_cols, show Submodule.span ℂ (Set.range (ccptBlockB b N i).col) =
    divisorSubspace N (ccptBlockB b N) i from (divisorSubspace_def N (ccptBlockB b N) i).symm,
    divisorSubspace_ccptBlockB_eq_dftNPMBlock,
    (isNestedPeriodicMatrix_dftNPMMatrix N).finrank_divisorSubspace i]
/-- Each divisor block $\mathbf{C}_{p_i}$ has rank $\varphi(p_i)$. -/
theorem rank_ccpt1Block (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (ccpt1Block N i).rank = (divisorOrderEmb N i).totient := rank_ccptBlockB false N i
/-- Each divisor block $\mathbf{D}_{p_i}$ has rank $\varphi(p_i)$. -/
theorem rank_ccpt2Block (N : ℕ) [NeZero N] (i : Fin N.divisors.card) :
    (ccpt2Block N i).rank = (divisorOrderEmb N i).totient := rank_ccptBlockB true N i

private lemma rank_ccptPeriodB (b : Bool) (N : ℕ) (i : Fin N.divisors.card) :
    (ccptGenB b (divisorOrderEmb N i) (divisorOrderEmb N i)).rank =
      (divisorOrderEmb N i).totient := by
  let p := divisorOrderEmb N i; have : NeZero p := ⟨(divisorOrderEmb_pos i).ne'⟩
  obtain ⟨i_p, hi_p⟩ : p ∈ Set.range (divisorOrderEmb p) := by
    rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]
    exact Nat.mem_divisors.mpr ⟨dvd_rfl, (divisorOrderEmb_pos i).ne'⟩
  have h := rank_ccptBlockB b p i_p; rw [ccptBlockB_eq_gen] at h
  generalize divisorOrderEmb p i_p = q at hi_p h; subst hi_p; exact h
/-- Each single-period block $\mathbf{\hat{C}}_{p_i}$ has rank $\varphi(p_i)$ (``). -/
theorem rank_ccpt1PeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    (ccpt1PeriodBlock N i).rank = (divisorOrderEmb N i).totient := by
  rw [ccpt1PeriodBlock_def]; exact rank_ccptPeriodB false N i
/-- Each single-period block $\mathbf{\hat{D}}_{p_i}$ has rank $\varphi(p_i)$ (line 652). -/
theorem rank_ccpt2PeriodBlock (N : ℕ) (i : Fin N.divisors.card) :
    (ccpt2PeriodBlock N i).rank = (divisorOrderEmb N i).totient := by
  rw [ccpt2PeriodBlock_def]; exact rank_ccptPeriodB true N i

private lemma conjTranspose_ccptBlockB_mul_eq_zero (b : Bool) (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccptBlockB b N i₁)ᴴ * ccptBlockB b N i₂ = 0 := by
  have hcol (i : Fin N.divisors.card) (j) :
      ∃ u, dftNPMBlock N i *ᵥ u = (ccptBlockB b N i).col j := by
    change (ccptBlockB b N i).col j ∈ LinearMap.range (dftNPMBlock N i).mulVecLin
    rw [Matrix.range_mulVecLin, show Submodule.span ℂ (Set.range (dftNPMBlock N i).col) =
      divisorSubspace N (dftNPMBlock N) i from (divisorSubspace_def N (dftNPMBlock N) i).symm,
      ← divisorSubspace_ccptBlockB_eq_dftNPMBlock b N i, divisorSubspace_def]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose U hU using hcol
  have hfac (i) : ccptBlockB b N i = dftNPMBlock N i * (Matrix.of (U i))ᵀ := by
    ext n j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using (congrFun (hU i j) n).symm
  rw [hfac i₁, hfac i₂, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dftNPMBlock N i₁)ᴴ, conjTranspose_dftNPMBlock_mul_eq_zero N hne,
    Matrix.zero_mul, Matrix.mul_zero]
private lemma transpose_ccptBlockB_mul_eq_zero (b : Bool) (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccptBlockB b N i₁)ᵀ * ccptBlockB b N i₂ = 0 := by
  rw [ccptBlockB_eq_gen, ← conjTranspose_ccptGenB, ← ccptBlockB_eq_gen]
  exact conjTranspose_ccptBlockB_mul_eq_zero b N hne
/-- Inter-block orthogonality $\mathbf{C}_{p_{i_1}}^H \mathbf{C}_{p_{i_2}} = 0$ ($i_1 \ne i_2$). -/
theorem conjTranspose_ccpt1Block_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccpt1Block N i₁)ᴴ * ccpt1Block N i₂ = 0 := conjTranspose_ccptBlockB_mul_eq_zero false N hne
/-- Inter-block transpose orthogonality $[\mathbf{C}_{p_{i_1}}]^T [\mathbf{C}_{p_{i_2}}] = 0$. -/
theorem transpose_ccpt1Block_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccpt1Block N i₁)ᵀ * ccpt1Block N i₂ = 0 := transpose_ccptBlockB_mul_eq_zero false N hne
/-- Inter-block orthogonality $\mathbf{D}_{p_{i_1}}^H \mathbf{D}_{p_{i_2}} = 0$ (line 656). -/
theorem conjTranspose_ccpt2Block_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccpt2Block N i₁)ᴴ * ccpt2Block N i₂ = 0 := conjTranspose_ccptBlockB_mul_eq_zero true N hne
/-- Inter-block transpose orthogonality $[\mathbf{D}_{p_{i_1}}]^T [\mathbf{D}_{p_{i_2}}] = 0$. -/
theorem transpose_ccpt2Block_mul_eq_zero (N : ℕ) [NeZero N]
    {i₁ i₂ : Fin N.divisors.card} (hne : i₁ ≠ i₂) :
    (ccpt2Block N i₁)ᵀ * ccpt2Block N i₂ = 0 := transpose_ccptBlockB_mul_eq_zero true N hne

private lemma isNestedPeriodicMatrix_ccptMatrixB (b : Bool) (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (ccptBlockB b N) (ccptMatrixB b N) := by
  rw [show ccptMatrixB b N = assembleNPM N (ccptBlockB b N) by
    cases b <;> first | exact ccpt1Matrix_def N | exact ccpt2Matrix_def N]
  refine isNestedPeriodicMatrix_of_block_orthogonal (ccptBlockB b N) (rank_ccptBlockB b N)
    (fun hne ↦ conjTranspose_ccptBlockB_mul_eq_zero b N hne) fun i j ↦ ?_
  rw [← mem_periodicSubspace_iff,
    (isNestedPeriodicMatrix_dftNPMMatrix N).periodicSubspace_eq_biSup (divisorOrderEmb_dvd i)]
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem dvd_rfl ?_)
  rw [← divisorSubspace_ccptBlockB_eq_dftNPMBlock b N i, divisorSubspace_def]
  exact Submodule.subset_span ⟨j, rfl⟩
/-- The CCPT$^{(1)}$ matrix $\mathbf{C}$ is a Nested Periodic Matrix (`bare_jrnl.tex`, line 587). -/
theorem isNestedPeriodicMatrix_ccpt1Matrix (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (ccpt1Block N) (ccpt1Matrix N) :=
  isNestedPeriodicMatrix_ccptMatrixB false N
/-- The CCPT$^{(2)}$ matrix $\mathbf{D}$ is a Nested Periodic Matrix (`bare_jrnl.tex`, line 661). -/
theorem isNestedPeriodicMatrix_ccpt2Matrix (N : ℕ) [NeZero N] :
    IsNestedPeriodicMatrix N (ccpt2Block N) (ccpt2Matrix N) :=
  isNestedPeriodicMatrix_ccptMatrixB true N
/-- Full rank $r(\mathbf{C}) = N$ of `ccpt1Matrix N`. -/
theorem rank_ccpt1Matrix (N : ℕ) [NeZero N] : (ccpt1Matrix N).rank = N :=
  (isNestedPeriodicMatrix_ccpt1Matrix N).rank_full
/-- Full rank $r(\mathbf{D}) = N$ of `ccpt2Matrix N` (`bare_jrnl.tex`, line 658). -/
theorem rank_ccpt2Matrix (N : ℕ) [NeZero N] : (ccpt2Matrix N).rank = N :=
  (isNestedPeriodicMatrix_ccpt2Matrix N).rank_full
/-- CCPT$^{(1)}$ synthesis/analysis (``, ``). -/
theorem ccpt1_synthesis_iff_analysis (N : ℕ) [NeZero N] (x β : Fin N → ℂ) :
    x = ccpt1Matrix N *ᵥ β ↔ β = (ccpt1Matrix N)⁻¹ *ᵥ x :=
  (isNestedPeriodicMatrix_ccpt1Matrix N).eq_mulVec_iff x β
/-- CCPT$^{(2)}$ synthesis/analysis (``, ``). -/
theorem ccpt2_synthesis_iff_analysis (N : ℕ) [NeZero N] (x β : Fin N → ℂ) :
    x = ccpt2Matrix N *ᵥ β ↔ β = (ccpt2Matrix N)⁻¹ *ᵥ x :=
  (isNestedPeriodicMatrix_ccpt2Matrix N).eq_mulVec_iff x β

/-! ### Section V (part 4): Intra-CCS inner products and sharp `N ∣ 4` orthogonality -/

private lemma sum_fin_ccpsB_mul_shift_one (b : Bool) {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    (∑ n : Fin N, ccpsB b p k n * ccpsB b p k ((n : ℤ) - 1)) =
      2 * (N : ℝ) * Real.cos (2 * Real.pi * k / p) := by
  have hk_idx := mem_ccpsIndexSet_of_half hk
  have hsum := sum_fin_ccpsB_mul b hp hk_idx hk_idx 0 1
  simp only [sub_zero, ↓reduceIte, ccpsScale_of_three_le (strictCoprimeHalfSet_bounds hk).1,
    mul_one] at hsum
  rw [hsum, show 2 * Real.pi * (k : ℝ) * (((0 : ℤ) - 1 : ℤ) : ℝ) / p =
      -(2 * Real.pi * k / p) by push_cast; ring, Real.cos_neg]
/-- Intra-CCS inner product $\langle c_{p,k}^{(1)}, c_{p,k}^{(1)1}\rangle = 2 N \cos(2\pi k/p)$. -/
theorem sum_fin_ccps1_mul_shift_one {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    (∑ n : Fin N, ccps1 p k n * ccps1 p k ((n : ℤ) - 1)) =
      2 * (N : ℝ) * Real.cos (2 * Real.pi * k / p) := sum_fin_ccpsB_mul_shift_one false hp hk
/-- Intra-CCS inner product $\langle c_{p,k}^{(2)}, c_{p,k}^{(2)1}\rangle = 2 N \cos(2\pi k/p)$. -/
theorem sum_fin_ccps2_mul_shift_one {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) :
    (∑ n : Fin N, ccps2 p k n * ccps2 p k ((n : ℤ) - 1)) =
      2 * (N : ℝ) * Real.cos (2 * Real.pi * k / p) := sum_fin_ccpsB_mul_shift_one true hp hk

/-- For $k \in \hat{U}_p$, $\cos(2 \pi k / p) = 0$ holds if and only if $p = 4$ and $k = 1$. -/
theorem cos_two_pi_div_eq_zero_iff {p k : ℕ} (hk : k ∈ strictCoprimeHalfSet p) :
    Real.cos (2 * Real.pi * (k : ℝ) / (p : ℝ)) = 0 ↔ p = 4 ∧ k = 1 := by
  refine ⟨fun hcos ↦ ?_, fun ⟨hp, hk1⟩ ↦ ?_⟩
  · rcases strictCoprimeHalfSet_bounds hk with ⟨hp3, hk1, h2k, hcop⟩
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hpi := Real.pi_pos; have h2kp : (2 : ℝ) * k ≤ p := by exact_mod_cast le_of_lt h2k
    have hθ : 2 * Real.pi * k / p = Real.pi / 2 := Real.injOn_cos
      ⟨le_of_lt (div_pos (mul_pos (by linarith) hk_pos) hp_pos),
        (div_le_iff₀ hp_pos).mpr (by nlinarith)⟩ ⟨by linarith, by linarith⟩
      (hcos.trans Real.cos_pi_div_two.symm)
    have h4k : 4 * k = p := (Nat.cast_inj (R := ℝ)).mp (by
      have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
      have h := congrArg (· * (2 * (p : ℝ))) hθ; field_simp at h; push_cast; linear_combination h)
    exact ⟨by have := Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨4, by omega⟩; omega,
      Nat.eq_one_of_dvd_coprimes hcop dvd_rfl ⟨4, by omega⟩⟩
  · subst hp hk1
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
      Real.cos_pi_div_two]

/-- Repaired non-orthogonality (line 673): $\langle c_{p, k}^{(2)}, c_{p, k}^{(2)1}\rangle \ne 0$
for $p \ne 4$. -/
theorem sum_fin_ccps2_mul_shift_one_ne_zero {N p k : ℕ} [NeZero N] (hp : p ∣ N)
    (hk : k ∈ strictCoprimeHalfSet p) (hp4 : p ≠ 4) :
    (∑ n : Fin N, ccps2 p k n * ccps2 p k ((n : ℤ) - 1)) ≠ 0 := by
  rw [sum_fin_ccps2_mul_shift_one hp hk]
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))) ?_
  rw [ne_eq, cos_two_pi_div_eq_zero_iff hk]; rintro ⟨rfl, _⟩; exact hp4 rfl
/-- Frequency $1$ lies in $\hat{U}_4$. -/
theorem one_mem_strictCoprimeHalfSet_four : 1 ∈ strictCoprimeHalfSet 4 := by
  rw [mem_strictCoprimeHalfSet_iff]; norm_num
/-- Errata witness at $p = 4, k = 1, N = 4$ for $c_{4, 1}^{(1)}$. -/
theorem sum_fin_four_ccps1_mul_shift_one :
    (∑ n : Fin 4, ccps1 4 (1 : ℕ) n * ccps1 4 (1 : ℕ) ((n : ℤ) - 1)) = 0 := by
  rw [sum_fin_ccps1_mul_shift_one dvd_rfl one_mem_strictCoprimeHalfSet_four,
    (cos_two_pi_div_eq_zero_iff one_mem_strictCoprimeHalfSet_four).mpr ⟨rfl, rfl⟩, mul_zero]
/-- Errata witness at $p = 4, k = 1, N = 4$ (`bare_jrnl.tex`, line 673) for $c_{4, 1}^{(2)}$. -/
theorem sum_fin_four_ccps2_mul_shift_one :
    (∑ n : Fin 4, ccps2 4 (1 : ℕ) n * ccps2 4 (1 : ℕ) ((n : ℤ) - 1)) = 0 := by
  rw [sum_fin_ccps2_mul_shift_one dvd_rfl one_mem_strictCoprimeHalfSet_four,
    (cos_two_pi_div_eq_zero_iff one_mem_strictCoprimeHalfSet_four).mpr ⟨rfl, rfl⟩, mul_zero]

private lemma isDiag_transpose_ccptMatrixB_mul_self_iff (b : Bool) (N : ℕ) [NeZero N] :
    ((ccptMatrixB b N)ᵀ * ccptMatrixB b N).IsDiag ↔ N ∣ 4 := by
  have hblk (i₁ j₁ i₂ j₂) : ((ccptMatrixB b N)ᵀ * ccptMatrixB b N) (divisorIndexEquiv N ⟨i₁, j₁⟩)
      (divisorIndexEquiv N ⟨i₂, j₂⟩) = ((ccptBlockB b N i₁)ᵀ * ccptBlockB b N i₂) j₁ j₂ := by
    cases b <;> simp [Matrix.mul_apply, ccpt1Matrix_def, ccpt2Matrix_def]
  have hpair (i : Fin N.divisors.card) (hp3 : 3 ≤ divisorOrderEmb N i)
      {j₁ j₂ : Fin (divisorOrderEmb N i).totient} (hdiv : j₁.1 / 2 = j₂.1 / 2) (hne : j₁ ≠ j₂) :
      ((ccptBlockB b N i)ᵀ * ccptBlockB b N i) j₁ j₂ =
        ((2 * (N : ℝ) * Real.cos (2 * Real.pi * (ccsFreqAt (divisorOrderEmb N i) hp3 j₁ : ℝ) /
          (divisorOrderEmb N i : ℝ)) : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, ← sum_fin_ccpsB_mul_shift_one b (divisorOrderEmb_dvd i)
      (ccsFreqAt_mem hp3 j₁), Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Matrix.transpose_apply, ccptBlockB_eq_gen, ccptGenB_apply_shift b hp3,
      ccptGenB_apply_shift b hp3, (ccsFreqAt_eq_iff hp3 j₂ j₁).mpr hdiv.symm, Complex.ofReal_mul]
    have : j₁.1 ≠ j₂.1 := fun h ↦ hne (Fin.ext h)
    rcases (by omega : (j₁.1 % 2 = 0 ∧ j₂.1 % 2 ≠ 0) ∨ (j₁.1 % 2 ≠ 0 ∧ j₂.1 % 2 = 0)) with
      ⟨he1, ho2⟩ | ⟨ho1, he2⟩
    · simp [he1, ho2]
    · simp [ho1, he2, mul_comm]
  refine ⟨fun hdiag ↦ ?_, fun hN4 J₁ J₂ hJne ↦ ?_⟩
  · by_contra hndvd
    have hN3 : 3 ≤ N ∧ N ≠ 4 := by
      have := NeZero.pos N
      rcases (by omega : N = 1 ∨ N = 2 ∨ N = 4 ∨ (3 ≤ N ∧ N ≠ 4)) with rfl | rfl | rfl | h
      <;> first | exact absurd (by decide) hndvd | exact h
    obtain ⟨i, hi⟩ : N ∈ Set.range (divisorOrderEmb N) := by
      rw [divisorOrderEmb_def, Finset.range_orderEmbOfFin]
      exact Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne N⟩
    have hp3_i : 3 ≤ divisorOrderEmb N i := by omega
    have h1_mem : 1 ∈ strictCoprimeHalfSet (divisorOrderEmb N i) :=
      mem_strictCoprimeHalfSet_iff.mpr ⟨by omega, ⟨le_rfl, by omega⟩, Nat.coprime_one_left _⟩
    rcases exists_ccsFreqAt_pair hp3_i h1_mem with ⟨j₀, j₁, hj₀, hj₁, hk₀, _⟩
    have hj_ne : j₀ ≠ j₁ := fun h ↦ by have hv := Fin.ext_iff.mp h; omega
    have h0 : ((ccptMatrixB b N)ᵀ * ccptMatrixB b N) (divisorIndexEquiv N ⟨i, j₀⟩)
        (divisorIndexEquiv N ⟨i, j₁⟩) = 0 :=
      hdiag (mt (divisorIndexEquiv N).injective.eq_iff.mp
        (fun h ↦ hj_ne (Sigma.mk.inj_iff.mp h).2.eq))
    rw [hblk, hpair i hp3_i (by omega) hj_ne, hk₀, Complex.ofReal_eq_zero, mul_eq_zero,
      mul_eq_zero] at h0
    rcases h0 with (h2 | hN0) | hcos
    · norm_num at h2
    · exact Nat.cast_ne_zero.mpr (NeZero.ne N) hN0
    · exact hN3.2 (hi ▸ ((cos_two_pi_div_eq_zero_iff h1_mem).mp hcos).1)
  · obtain ⟨⟨i₁, j₁⟩, rfl⟩ := (divisorIndexEquiv N).surjective J₁
    obtain ⟨⟨i₂, j₂⟩, rfl⟩ := (divisorIndexEquiv N).surjective J₂
    rw [hblk]; by_cases hi : i₁ = i₂
    · subst hi; have hj_ne : j₁ ≠ j₂ := fun h ↦ hJne (by subst h; rfl)
      have hp4 := dvd_trans (divisorOrderEmb_dvd i₁) hN4
      have hp_le4 := Nat.le_of_dvd (by omega) hp4; have hp1 := divisorOrderEmb_pos i₁
      rcases (by omega : divisorOrderEmb N i₁ = 1 ∨ divisorOrderEmb N i₁ = 2 ∨
          divisorOrderEmb N i₁ = 3 ∨ divisorOrderEmb N i₁ = 4) with h | h | h3 | h4
      · have : (divisorOrderEmb N i₁).totient = 1 := by rw [h]; rfl
        exact absurd (Fin.ext (by omega)) hj_ne
      · have : (divisorOrderEmb N i₁).totient = 1 := by rw [h]; rfl
        exact absurd (Fin.ext (by omega)) hj_ne
      · rw [h3] at hp4; norm_num at hp4
      · have hp3 : 3 ≤ divisorOrderEmb N i₁ := by omega
        have : (divisorOrderEmb N i₁).totient = 2 := by rw [h4]; decide
        have hk_mem := ccsFreqAt_mem hp3 j₁
        rcases strictCoprimeHalfSet_bounds hk_mem with ⟨_, _, h2k, _⟩
        rw [hpair i₁ hp3 (by omega) hj_ne,
          (cos_two_pi_div_eq_zero_iff hk_mem).mpr ⟨h4, by omega⟩, mul_zero, Complex.ofReal_zero]
    · rw [transpose_ccptBlockB_mul_eq_zero b N hi, Matrix.zero_apply]

/-- Sharp orthogonality criterion: $\mathbf{C}^T \mathbf{C}$ is diagonal iff $N \mid 4$. -/
theorem isDiag_transpose_ccpt1Matrix_mul_self_iff (N : ℕ) [NeZero N] :
    ((ccpt1Matrix N)ᵀ * ccpt1Matrix N).IsDiag ↔ N ∣ 4 :=
  isDiag_transpose_ccptMatrixB_mul_self_iff false N
/-- Sharp orthogonality criterion: $\mathbf{D}^T \mathbf{D}$ is diagonal iff $N \mid 4$. -/
theorem isDiag_transpose_ccpt2Matrix_mul_self_iff (N : ℕ) [NeZero N] :
    ((ccpt2Matrix N)ᵀ * ccpt2Matrix N).IsDiag ↔ N ∣ 4 :=
  isDiag_transpose_ccptMatrixB_mul_self_iff true N
/-- Negated form: $\mathbf{C}^T \mathbf{C}$ is non-diagonal if and only if $\neg (N \mid 4)$. -/
theorem not_isDiag_transpose_ccpt1Matrix_mul_self_iff (N : ℕ) [NeZero N] :
    ¬ ((ccpt1Matrix N)ᵀ * ccpt1Matrix N).IsDiag ↔ ¬ N ∣ 4 :=
  not_congr (isDiag_transpose_ccpt1Matrix_mul_self_iff N)
/-- Negated form: $\mathbf{D}^T \mathbf{D}$ is non-diagonal if and only if $\neg (N \mid 4)$. -/
theorem not_isDiag_transpose_ccpt2Matrix_mul_self_iff (N : ℕ) [NeZero N] :
    ¬ ((ccpt2Matrix N)ᵀ * ccpt2Matrix N).IsDiag ↔ ¬ N ∣ 4 :=
  not_congr (isDiag_transpose_ccpt2Matrix_mul_self_iff N)
/-- Errata witness at $N = 4$: $\mathbf{C}^T \mathbf{C}$ is diagonal (lines 598, 767). -/
theorem isDiag_transpose_ccpt1Matrix_four_mul_self : ((ccpt1Matrix 4)ᵀ * ccpt1Matrix 4).IsDiag :=
  (isDiag_transpose_ccpt1Matrix_mul_self_iff 4).mpr dvd_rfl
/-- Errata witness at $N = 4$: $\mathbf{D}^T \mathbf{D}$ is diagonal (lines 673, 767). -/
theorem isDiag_transpose_ccpt2Matrix_four_mul_self : ((ccpt2Matrix 4)ᵀ * ccpt2Matrix 4).IsDiag :=
  (isDiag_transpose_ccpt2Matrix_mul_self_iff 4).mpr dvd_rfl
/-- Concrete non-orthogonality witness at $N = 5$: $\mathbf{C}^T \mathbf{C}$ is not diagonal. -/
theorem not_isDiag_transpose_ccpt1Matrix_five_mul_self :
    ¬ ((ccpt1Matrix 5)ᵀ * ccpt1Matrix 5).IsDiag :=
  (not_isDiag_transpose_ccpt1Matrix_mul_self_iff 5).mpr (by decide)
/-- Concrete non-orthogonality witness at $N = 5$: $\mathbf{D}^T \mathbf{D}$ is not diagonal. -/
theorem not_isDiag_transpose_ccpt2Matrix_five_mul_self :
    ¬ ((ccpt2Matrix 5)ᵀ * ccpt2Matrix 5).IsDiag :=
  (not_isDiag_transpose_ccpt2Matrix_mul_self_iff 5).mpr (by decide)

end Papers.arxiv_2107_06173
