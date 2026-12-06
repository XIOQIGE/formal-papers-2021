module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monu Kadyan, Bikash Bhattacharjya,
   "Switching equivalence of Hermitian adjacency matrices of mixed graphs",
   arXiv:2103.13632 (revised 2023-02-16), https://arxiv.org/abs/2103.13632. Public domain
   dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cycle Gain Counting for Mixed Graphs

This module formalizes the combinatorial counting framework for mixed-graph gain tuples with gains
in `{1, i, -i}`, the 4-component count vector `α(n)` over `{1, -1, i, -i}`, the `4 × 4` transition
matrix `L` and its complement `Q = J_4 - L`, and the closed-form formulas for `α_x(n)`.

## Main declarations

- `Papers.arxiv_2103_13632.mixedGainFinset`, `Papers.arxiv_2103_13632.fourthRoot`,
  `Papers.arxiv_2103_13632.mixedGainTuples`, `Papers.arxiv_2103_13632.tupleGain`.
- `Papers.arxiv_2103_13632.alphaCount`, `Papers.arxiv_2103_13632.alphaVec`.
- `Papers.arxiv_2103_13632.allOnesMatrix`, `Papers.arxiv_2103_13632.transitionL`,
  `Papers.arxiv_2103_13632.complementQ`.
- `Papers.arxiv_2103_13632.alphaVec_succ`, `Papers.arxiv_2103_13632.alphaVec_eq_mulVec_pred`,
  `Papers.arxiv_2103_13632.alphaVec_eq_pow_mulVec`.
- `Papers.arxiv_2103_13632.transitionL_pow_of_odd`,
  `Papers.arxiv_2103_13632.transitionL_pow_of_even`,
  `Papers.arxiv_2103_13632.transitionL_pow`.
- `Papers.arxiv_2103_13632.alphaCount_eq_of_odd_one` (and all parity/root variants), plus
  `Papers.arxiv_2103_13632.card_filter_piFinset_prod_eq`.

## Source correspondence

Section 4 of Monu Kadyan and Bikash Bhattacharjya, *Switching equivalence of Hermitian adjacency
matrices of mixed graphs*, `arXiv:2103.13632`: Lemma 4.2 (`main.tex:470-472`), Lemma 4.3
(`main.tex:482-488`), and closed-form cycle-gain count formulas.
-/

public section

namespace Papers.arxiv_2103_13632

open scoped Matrix

/-! ### Gain Sets, Fourth Roots of Unity, and Tuple Counting -/

/-- The finite set `{1, i, -i} ⊆ ℂ` of permissible edge gains of a mixed graph. -/
noncomputable def mixedGainFinset : Finset ℂ := by classical exact {1, Complex.I, -Complex.I}

lemma mixedGainFinset_def : mixedGainFinset = @insert ℂ (Finset ℂ) _ 1
    (@insert ℂ (Finset ℂ) _ Complex.I {-Complex.I}) := by classical rfl

@[simp, grind =] lemma mem_mixedGainFinset {z : ℂ} :
    z ∈ mixedGainFinset ↔ z = 1 ∨ z = Complex.I ∨ z = -Complex.I := by
  classical simp [mixedGainFinset]

lemma one_mem_mixedGainFinset : (1 : ℂ) ∈ mixedGainFinset := by simp
lemma I_mem_mixedGainFinset : Complex.I ∈ mixedGainFinset := by simp
lemma neg_I_mem_mixedGainFinset : (-Complex.I : ℂ) ∈ mixedGainFinset := by simp

private lemma complex_ne_of_im_ne {a b : ℂ} (h : a.im ≠ b.im) : a ≠ b :=
  fun hab ↦ h (congr_arg Complex.im hab)

lemma neg_one_notMem_mixedGainFinset : (-1 : ℂ) ∉ mixedGainFinset := by
  rw [mem_mixedGainFinset]; push Not
  exact ⟨by norm_num, complex_ne_of_im_ne (by norm_num), complex_ne_of_im_ne (by norm_num)⟩

@[simp] lemma card_mixedGainFinset : mixedGainFinset.card = 3 := by
  classical
  have h1 : (1 : ℂ) ≠ Complex.I := complex_ne_of_im_ne (by norm_num)
  have h2 : (1 : ℂ) ≠ -Complex.I := complex_ne_of_im_ne (by norm_num)
  have h3 : (Complex.I : ℂ) ≠ -Complex.I := complex_ne_of_im_ne (by norm_num)
  have heq : mixedGainFinset = {1, Complex.I, -Complex.I} := by ext z; simp
  rw [heq, Finset.card_insert_of_notMem (by simp [h1, h2]),
    Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

lemma star_mem_mixedGainFinset_iff {z : ℂ} :
    star z ∈ mixedGainFinset ↔ z ∈ mixedGainFinset := by
  simp only [mem_mixedGainFinset, Complex.star_def]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by simpa using congr_arg star h))
    (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inr (by simpa using congr_arg star h)))
      (fun h ↦ Or.inr (Or.inl (by simpa using congr_arg star h)))),
    by rintro (rfl | rfl | rfl) <;> simp⟩

/-- Enumeration of the four fourth roots of unity in `ℂ`: `0 ↦ 1`, `1 ↦ -1`, `2 ↦ i`, `3 ↦ -i`. -/
@[expose] def fourthRoot : Fin 4 → ℂ | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I

lemma fourthRoot_def (k : Fin 4) :
    fourthRoot k = match k with | 0 => 1 | 1 => -1 | 2 => Complex.I | 3 => -Complex.I := rfl

@[simp, grind =] lemma fourthRoot_zero : fourthRoot 0 = 1 := rfl
@[simp, grind =] lemma fourthRoot_one : fourthRoot 1 = -1 := rfl
@[simp, grind =] lemma fourthRoot_two : fourthRoot 2 = Complex.I := rfl
@[simp, grind =] lemma fourthRoot_three : fourthRoot 3 = -Complex.I := rfl

/-- `fourthRoot` is injective on `Fin 4`. -/
theorem fourthRoot_injective : Function.Injective fourthRoot := by
  intro a b hab; have hre := congr_arg Complex.re hab; have him := congr_arg Complex.im hab
  fin_cases a <;> fin_cases b <;> simp only [fourthRoot, Complex.one_re, Complex.one_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im] at hre him ⊢
  all_goals linarith

@[simp] lemma fourthRoot_eq_iff {a b : Fin 4} : fourthRoot a = fourthRoot b ↔ a = b :=
  fourthRoot_injective.eq_iff

/-- Every value of `fourthRoot` lies on the unit circle `Submonoid.unitSphere ℂ`. -/
theorem fourthRoot_mem_circle (k : Fin 4) : fourthRoot k ∈ Submonoid.unitSphere ℂ := by
  fin_cases k <;> simp [Submonoid.unitSphere, fourthRoot]

@[simp] lemma fourthRoot_ne_zero (k : Fin 4) : fourthRoot k ≠ 0 := by fin_cases k <;> simp
@[simp] lemma fourthRoot_pow_four (k : Fin 4) : fourthRoot k ^ 4 = 1 := by
  fin_cases k <;> norm_num [fourthRoot, pow_succ]

/-- The finite set `{1, i, -i}^n` of `n`-tuples of mixed-graph edge gains. -/
@[expose] noncomputable def mixedGainTuples (n : ℕ) : Finset (Fin n → ℂ) :=
  Fintype.piFinset fun _ ↦ mixedGainFinset
lemma mixedGainTuples_def (n : ℕ) :
    mixedGainTuples n = Fintype.piFinset fun _ ↦ mixedGainFinset := rfl
@[simp, grind =] lemma mem_mixedGainTuples {n : ℕ} {z : Fin n → ℂ} :
    z ∈ mixedGainTuples n ↔ ∀ j : Fin n, z j ∈ mixedGainFinset := by
  simp [mixedGainTuples, Fintype.mem_piFinset]
@[simp] lemma card_mixedGainTuples (n : ℕ) : (mixedGainTuples n).card = 3 ^ n := by
  simp [mixedGainTuples, Fintype.card_piFinset]

/-- The product of all coordinates of a tuple `z : Fin n → ℂ`. -/
@[expose] def tupleGain {n : ℕ} (z : Fin n → ℂ) : ℂ := ∏ j : Fin n, z j

lemma tupleGain_def {n : ℕ} (z : Fin n → ℂ) : tupleGain z = ∏ j : Fin n, z j := rfl
@[simp] lemma tupleGain_zero (z : Fin 0 → ℂ) : tupleGain z = 1 := by simp [tupleGain]

lemma tupleGain_succ {n : ℕ} (z : Fin (n + 1) → ℂ) :
    tupleGain z = tupleGain (Fin.init z) * z (Fin.last n) := by
  simp [tupleGain, Fin.prod_univ_castSucc, Fin.init]

lemma tupleGain_mem_range_fourthRoot {n : ℕ} {z : Fin n → ℂ} (hz : z ∈ mixedGainTuples n) :
    ∃ k : Fin 4, tupleGain z = fourthRoot k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    have hinit : Fin.init z ∈ mixedGainTuples n :=
      mem_mixedGainTuples.mpr fun j ↦ (mem_mixedGainTuples.mp hz) j.castSucc
    obtain ⟨k, hk⟩ := ih hinit
    rw [tupleGain_succ, hk]
    have hmul : ∀ (a : Fin 4), ∀ c ∈ mixedGainFinset,
        ∃ m : Fin 4, fourthRoot a * c = fourthRoot m := by
      intro a c hc
      fin_cases a <;> rcases mem_mixedGainFinset.mp hc with rfl | rfl | rfl
      · exact ⟨0, by simp [fourthRoot]⟩
      · exact ⟨2, by simp [fourthRoot]⟩
      · exact ⟨3, by simp [fourthRoot]⟩
      · exact ⟨1, by simp [fourthRoot]⟩
      · exact ⟨3, by simp [fourthRoot]⟩
      · exact ⟨2, by simp [fourthRoot]⟩
      · exact ⟨2, by simp [fourthRoot]⟩
      · exact ⟨1, by simp [fourthRoot]⟩
      · exact ⟨0, by simp [fourthRoot]⟩
      · exact ⟨3, by simp [fourthRoot]⟩
      · exact ⟨0, by simp [fourthRoot]⟩
      · exact ⟨1, by simp [fourthRoot]⟩
    exact hmul k _ ((mem_mixedGainTuples.mp hz) (Fin.last n))

/-- The number `α_x(n)` of tuples `z ∈ {1, i, -i}^n` whose coordinate product equals `x`. -/
@[expose] noncomputable def alphaCount (n : ℕ) (x : ℂ) : ℕ := by
  classical exact ((mixedGainTuples n).filter (fun z ↦ tupleGain z = x)).card

lemma alphaCount_def (n : ℕ) (x : ℂ) : alphaCount n x =
    @Finset.card _ (@Finset.filter _ (fun z ↦ tupleGain z = x) (Classical.decPred _)
      (mixedGainTuples n)) := by classical rfl

/-- The real 4-vector `α(n) = [α_1(n), α_{-1}(n), α_i(n), α_{-i}(n)]^t`. -/
@[expose] noncomputable def alphaVec (n : ℕ) : Fin 4 → ℝ :=
  fun k ↦ (alphaCount n (fourthRoot k) : ℝ)

lemma alphaVec_def (n : ℕ) : alphaVec n = fun k ↦ (alphaCount n (fourthRoot k) : ℝ) := rfl
@[simp, grind =]
lemma alphaVec_apply (n : ℕ) (k : Fin 4) : alphaVec n k = (alphaCount n (fourthRoot k) : ℝ) := rfl

@[simp] lemma alphaCount_zero_one : alphaCount 0 1 = 1 := by classical simp [alphaCount]
lemma alphaCount_zero_of_ne_one {x : ℂ} (hx : x ≠ 1) : alphaCount 0 x = 0 := by
  classical simp [alphaCount, hx.symm]

@[simp] lemma alphaCount_zero_neg_one : alphaCount 0 (-1) = 0 :=
  alphaCount_zero_of_ne_one (by norm_num)
@[simp] lemma alphaCount_zero_I : alphaCount 0 Complex.I = 0 :=
  alphaCount_zero_of_ne_one (complex_ne_of_im_ne (by norm_num))
@[simp] lemma alphaCount_zero_neg_I : alphaCount 0 (-Complex.I) = 0 :=
  alphaCount_zero_of_ne_one (complex_ne_of_im_ne (by norm_num))

lemma alphaVec_zero : alphaVec 0 = ![1, 0, 0, 0] := by
  ext k; fin_cases k <;> simp [alphaVec, fourthRoot]

/-- Evaluation of `α_x(1)` at all four fourth roots of unity. -/
theorem alphaCount_one_eq :
    alphaCount 1 1 = 1 ∧ alphaCount 1 (-1) = 0 ∧
      alphaCount 1 Complex.I = 1 ∧ alphaCount 1 (-Complex.I) = 1 := by
  classical
  have hcard : ∀ x : ℂ, alphaCount 1 x = if x ∈ mixedGainFinset then 1 else 0 := by
    intro x; by_cases hx : x ∈ mixedGainFinset
    · simp only [hx, ↓reduceIte, alphaCount]
      have hfilt : (mixedGainTuples 1).filter (fun z ↦ tupleGain z = x) = {fun _ ↦ x} := by
        ext z; simp only [Finset.mem_filter, mem_mixedGainTuples, Finset.mem_singleton, tupleGain,
          Fin.prod_univ_one]
        exact ⟨fun ⟨_, hzx⟩ ↦ funext fun j ↦ by fin_cases j; exact hzx,
          fun h ↦ h ▸ ⟨fun _ ↦ hx, rfl⟩⟩
      rw [hfilt, Finset.card_singleton]
    · simp only [hx, ↓reduceIte, alphaCount]
      rw [Finset.filter_eq_empty_iff.mpr fun z hz ↦ by
        simp only [mem_mixedGainTuples, tupleGain, Fin.prod_univ_one] at hz ⊢
        exact fun hzx ↦ hx (hzx ▸ hz 0), Finset.card_empty]
  exact ⟨(hcard 1).trans (ite_eq_left one_mem_mixedGainFinset),
    (hcard (-1)).trans (ite_eq_right neg_one_notMem_mixedGainFinset),
    (hcard Complex.I).trans (ite_eq_left I_mem_mixedGainFinset),
    (hcard (-Complex.I)).trans (ite_eq_left neg_I_mem_mixedGainFinset)⟩

lemma alphaVec_one : alphaVec 1 = ![1, 0, 1, 1] := by
  have h := alphaCount_one_eq
  ext k; fin_cases k <;> simp [alphaVec, fourthRoot, h.1, h.2.1, h.2.2.1, h.2.2.2]

/-- The sum of `α_x(n)` over the four fourth roots of unity equals `3^n`. -/
theorem sum_alphaCount_fourthRoot (n : ℕ) : ∑ k : Fin 4, alphaCount n (fourthRoot k) = 3 ^ n := by
  classical
  have hdisj : ((Finset.univ : Finset (Fin 4)).biUnion
      (fun k ↦ (mixedGainTuples n).filter (fun z ↦ tupleGain z = fourthRoot k))) =
      mixedGainTuples n := by
    ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨_, hz, _⟩ ↦ hz, fun hz ↦
      let ⟨k, hk⟩ := tupleGain_mem_range_fourthRoot hz; ⟨k, hz, hk⟩⟩
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4))
      (fun k ↦ (mixedGainTuples n).filter (fun z ↦ tupleGain z = fourthRoot k)) := by
    intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]
    intro z hza hzb; simp only [Finset.mem_filter] at hza hzb
    exact hab (fourthRoot_injective (hza.2.symm.trans hzb.2))
  rw [show ∑ k : Fin 4, alphaCount n (fourthRoot k) =
      ((Finset.univ : Finset (Fin 4)).biUnion
        (fun k ↦ (mixedGainTuples n).filter (fun z ↦ tupleGain z = fourthRoot k))).card from
    (Finset.card_biUnion hpw).symm, hdisj, card_mixedGainTuples]

/-- Complex conjugation preserves the gain-tuple count: `α_{\bar{x}}(n) = α_x(n)`. -/
theorem alphaCount_conj (n : ℕ) (x : ℂ) : alphaCount n (star x) = alphaCount n x := by
  classical unfold alphaCount
  refine Finset.card_bij (fun z _ ↦ fun j ↦ star (z j)) ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_filter, mem_mixedGainTuples] at hz ⊢
    refine ⟨fun j ↦ star_mem_mixedGainFinset_iff.mpr (hz.1 j), ?_⟩
    rw [show tupleGain (fun j ↦ star (z j)) = star (tupleGain z) by simp [tupleGain, star_prod],
      hz.2, star_star]
  · intro z₁ _ z₂ _ h; exact funext fun j ↦ by simpa using congr_arg star (congr_fun h j)
  · intro z hz; refine ⟨fun j ↦ star (z j), ?_, funext fun j ↦ by simp⟩
    simp only [Finset.mem_filter, mem_mixedGainTuples] at hz ⊢
    refine ⟨fun j ↦ star_mem_mixedGainFinset_iff.mpr (hz.1 j), ?_⟩
    rw [show tupleGain (fun j ↦ star (z j)) = star (tupleGain z) by simp [tupleGain, star_prod],
      hz.2]

/-- Cardinality transfer from any finite index type `ι` of cardinality `n` to `alphaCount n x`. -/
theorem card_filter_piFinset_prod_eq {ι : Type*} [Fintype ι]
    {n : ℕ} (hcard : Fintype.card ι = n) (x : ℂ) :
    (by classical exact ((Fintype.piFinset (fun _ : ι ↦ mixedGainFinset)).filter
      (fun f ↦ ∏ i : ι, f i = x)).card) = alphaCount n x := by
  classical
  let e : Fin n ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  unfold alphaCount
  refine Finset.card_bij (fun f _ ↦ f ∘ e) ?_ ?_ ?_
  · intro f hf; simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_mixedGainTuples] at hf ⊢
    exact ⟨fun j ↦ hf.1 (e j),
      (tupleGain_def _).trans ((Fintype.prod_equiv e (fun j ↦ f (e j)) f fun _ ↦ rfl).trans hf.2)⟩
  · intro f₁ _ f₂ _ h; exact funext fun i ↦ by simpa [Function.comp] using congr_fun h (e.symm i)
  · intro z hz; refine ⟨z ∘ e.symm, ?_, funext fun j ↦ by simp [Function.comp]⟩
    simp only [Finset.mem_filter, Fintype.mem_piFinset, mem_mixedGainTuples] at hz ⊢
    exact ⟨fun i ↦ hz.1 (e.symm i),
      (Fintype.prod_equiv e.symm (fun i ↦ z (e.symm i)) z fun _ ↦ rfl).trans
        ((tupleGain_def z).symm.trans hz.2)⟩

/-! ### Transition Matrices `L`, `J_4`, and `Q = J_4 - L` -/

/-- The `n × n` real matrix with all entries equal to `1`. -/
@[expose] def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1

lemma allOnesMatrix_def (n : ℕ) : allOnesMatrix n = Matrix.of (fun _ _ : Fin n ↦ (1 : ℝ)) := rfl
@[simp, grind =] lemma allOnesMatrix_apply (n : ℕ) (i j : Fin n) : allOnesMatrix n i j = 1 := rfl

/-- The `4 × 4` block transition matrix `L = [[I_2, J_2], [J_2, I_2]]`. -/
@[expose] def transitionL : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦ if (i.val < 2) = (j.val < 2) then (if i = j then 1 else 0) else 1
lemma transitionL_def : transitionL = Matrix.of
    (fun i j : Fin 4 ↦ if (i.val < 2) = (j.val < 2) then (if i = j then (1 : ℝ) else 0) else 1) :=
  rfl
@[simp, grind =] lemma transitionL_apply (i j : Fin 4) :
    transitionL i j = if (i.val < 2) = (j.val < 2) then (if i = j then 1 else 0) else 1 := rfl
/-- The `4 × 4` complement matrix `Q = J_4 - L`. -/
@[expose] def complementQ : Matrix (Fin 4) (Fin 4) ℝ := allOnesMatrix 4 - transitionL
lemma complementQ_def : complementQ = allOnesMatrix 4 - transitionL := rfl
@[simp, grind =]
lemma complementQ_apply (i j : Fin 4) : complementQ i j = 1 - transitionL i j := rfl
lemma transitionL_eq_sub : transitionL = allOnesMatrix 4 - complementQ := by
  rw [complementQ_def, sub_sub_cancel]

/-- The complement matrix `Q` is an involution: `Q^2 = I_4`. -/
theorem complementQ_sq : complementQ ^ 2 = 1 := by
  rw [sq]; ext i j; simp only [Matrix.mul_apply, Matrix.one_apply, complementQ_apply,
    transitionL_apply, Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> norm_num

/-- `J_4 * Q = J_4`. -/
theorem allOnesMatrix_mul_complementQ : allOnesMatrix 4 * complementQ = allOnesMatrix 4 := by
  ext i j; simp only [Matrix.mul_apply, allOnesMatrix_apply, complementQ_apply, transitionL_apply,
    Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> norm_num

/-- `Q * J_4 = J_4`. -/
theorem complementQ_mul_allOnesMatrix : complementQ * allOnesMatrix 4 = allOnesMatrix 4 := by
  ext i j; simp only [Matrix.mul_apply, allOnesMatrix_apply, complementQ_apply, transitionL_apply,
    Fin.sum_univ_four]; fin_cases i <;> fin_cases j <;> norm_num

/-- `J_4` and `Q` commute. -/
theorem commute_allOnesMatrix_complementQ : Commute (allOnesMatrix 4) complementQ := by
  rw [Commute, SemiconjBy, allOnesMatrix_mul_complementQ, complementQ_mul_allOnesMatrix]

/-- `J_4^2 = 4 • J_4`. -/
theorem allOnesMatrix_sq : allOnesMatrix 4 ^ 2 = (4 : ℝ) • allOnesMatrix 4 := by
  rw [sq]; ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply,
    Fin.sum_univ_four]; norm_num

private lemma allOnesMatrix_mul_transitionL :
    allOnesMatrix 4 * transitionL = (3 : ℝ) • allOnesMatrix 4 := by
  rw [transitionL_eq_sub, mul_sub, ← sq, allOnesMatrix_sq, allOnesMatrix_mul_complementQ]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply]
  norm_num

private lemma complementQ_mul_transitionL :
    complementQ * transitionL = allOnesMatrix 4 - 1 := by
  rw [transitionL_eq_sub, mul_sub, complementQ_mul_allOnesMatrix, ← sq, complementQ_sq]

/-! ### Recurrence for `α(n)` -/

private lemma alphaCount_succ_eq_sum (n : ℕ) (x : ℂ) :
    alphaCount (n + 1) x =
      alphaCount n x + alphaCount n (-Complex.I * x) + alphaCount n (Complex.I * x) := by
  classical
  let S (c : ℂ) : Finset (Fin (n + 1) → ℂ) :=
    (mixedGainTuples (n + 1)).filter (fun z ↦ tupleGain z = x ∧ z (Fin.last n) = c)
  have hsplit : (mixedGainTuples (n + 1)).filter (fun z ↦ tupleGain z = x) =
      S 1 ∪ S Complex.I ∪ S (-Complex.I) := by
    ext z; simp only [S, Finset.mem_union, Finset.mem_filter, mem_mixedGainTuples]
    exact ⟨fun ⟨hz, hprod⟩ ↦
      (mem_mixedGainFinset.mp (hz (Fin.last n))).elim (fun h ↦ Or.inl (Or.inl ⟨hz, hprod, h⟩))
        (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inr ⟨hz, hprod, h⟩))
          (fun h ↦ Or.inr ⟨hz, hprod, h⟩)),
      by rintro ((⟨hz, hprod, _⟩ | ⟨hz, hprod, _⟩) | ⟨hz, hprod, _⟩) <;> exact ⟨hz, hprod⟩⟩
  have hd12 : Disjoint (S 1) (S Complex.I) := by
    rw [Finset.disjoint_left]; intro z h1 h2; simp only [S, Finset.mem_filter] at h1 h2
    exact complex_ne_of_im_ne (by norm_num) (h1.2.2.symm.trans h2.2.2)
  have hd12_3 : Disjoint (S 1 ∪ S Complex.I) (S (-Complex.I)) := by
    rw [Finset.disjoint_left]; intro z h12 h3
    simp only [S, Finset.mem_union, Finset.mem_filter] at h12 h3
    exact h12.elim (fun h1 ↦ complex_ne_of_im_ne (by norm_num) (h1.2.2.symm.trans h3.2.2))
      (fun h2 ↦ complex_ne_of_im_ne (by norm_num) (h2.2.2.symm.trans h3.2.2))
  have hcardS : ∀ c ∈ mixedGainFinset, ∀ y : ℂ, (∀ w : ℂ, w * c = x ↔ w = y) →
      (S c).card = alphaCount n y := by
    intro c hc y hmul; unfold alphaCount
    refine Finset.card_bij (fun z _ ↦ Fin.init z) ?_ ?_ ?_
    · intro z hz; simp only [S, Finset.mem_filter, mem_mixedGainTuples] at hz ⊢
      refine ⟨fun j ↦ hz.1 j.castSucc, ?_⟩
      have hprod := hz.2.1; rw [tupleGain_succ, hz.2.2] at hprod; exact (hmul _).mp hprod
    · intro z₁ hz₁ z₂ hz₂ hinit; simp only [S, Finset.mem_filter] at hz₁ hz₂
      exact funext fun j ↦
        Fin.lastCases (hz₁.2.2.trans hz₂.2.2.symm) (fun i ↦ congr_fun hinit i) j
    · intro w hw; simp only [Finset.mem_filter, mem_mixedGainTuples] at hw
      let z : Fin (n + 1) → ℂ := Fin.snoc (α := fun _ ↦ ℂ) w c
      have hinit_z : Fin.init z = w := funext fun i ↦ by simp [z, Fin.init]
      refine ⟨z, ?_, hinit_z⟩; simp only [S, Finset.mem_filter, mem_mixedGainTuples]
      refine ⟨fun j ↦ Fin.lastCases (by simpa [z] using hc) (fun i ↦ by simpa [z] using hw.1 i) j,
        ?_, by simp [z]⟩
      rw [tupleGain_succ, hinit_z]; simpa [z] using (hmul _).mpr hw.2
  have hc1 := hcardS 1 one_mem_mixedGainFinset x (fun w ↦ by simp)
  have hcI := hcardS Complex.I I_mem_mixedGainFinset (-Complex.I * x) (fun w ↦
    ⟨fun h ↦ by calc w = w * (Complex.I * -Complex.I) := by simp
      _ = (w * Complex.I) * -Complex.I := by ring
      _ = -Complex.I * x := by rw [h]; ring,
    fun h ↦ by rw [h]; calc -Complex.I * x * Complex.I = x * (-Complex.I * Complex.I) := by ring
      _ = x := by simp⟩)
  have hcnI := hcardS (-Complex.I) neg_I_mem_mixedGainFinset (Complex.I * x) (fun w ↦
    ⟨fun h ↦ by calc w = w * (-Complex.I * Complex.I) := by simp
      _ = (w * -Complex.I) * Complex.I := by ring
      _ = Complex.I * x := by rw [h]; ring,
    fun h ↦ by rw [h]; calc Complex.I * x * -Complex.I = x * (Complex.I * -Complex.I) := by ring
      _ = x := by simp⟩)
  change ((mixedGainTuples (n + 1)).filter (fun z ↦ tupleGain z = x)).card = _
  rw [hsplit, Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
    hc1, hcI, hcnI]

/-- Recurrence relation for the cycle gain count vector: `α(n + 1) = L *ᵥ α(n)`. -/
theorem alphaVec_succ (n : ℕ) : alphaVec (n + 1) = transitionL.mulVec (alphaVec n) := by
  ext k; simp only [alphaVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, transitionL_apply]
  fin_cases k
  · have h := alphaCount_succ_eq_sum n 1; simp only [mul_one] at h; norm_num [fourthRoot, h]; ring
  · have h := alphaCount_succ_eq_sum n (-1); simp only [mul_neg_one, neg_neg] at h
    norm_num [fourthRoot, h]
  · have h := alphaCount_succ_eq_sum n Complex.I
    rw [show (-Complex.I : ℂ) * Complex.I = 1 by simp,
      show (Complex.I : ℂ) * Complex.I = -1 by simp] at h
    norm_num [fourthRoot, h]; ring
  · have h := alphaCount_succ_eq_sum n (-Complex.I)
    rw [show (-Complex.I : ℂ) * -Complex.I = -1 by simp,
      show (Complex.I : ℂ) * -Complex.I = 1 by simp] at h
    norm_num [fourthRoot, h]; ring

/-- For every `n ≥ 1`, `α(n) = L *ᵥ α(n - 1)`. -/
theorem alphaVec_eq_mulVec_pred {n : ℕ} (hn : 1 ≤ n) :
    alphaVec n = transitionL.mulVec (alphaVec (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact alphaVec_succ m

/-- Iterated recurrence: `α(n) = L^n *ᵥ α(0)` for all `n : ℕ`. -/
theorem alphaVec_eq_pow_mulVec (n : ℕ) : alphaVec n = (transitionL ^ n).mulVec (alphaVec 0) := by
  induction n with
  | zero => simp
  | succ n ih => rw [alphaVec_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-! ### Powers of the Transition Matrix `L` -/

/-- Closed-form power formula for `L^n` for every `n : ℕ`, branching on parity. -/
theorem transitionL_pow (n : ℕ) : transitionL ^ n =
    if Odd n then ((3 ^ n + 1 : ℝ) / 4) • allOnesMatrix 4 - complementQ
    else ((3 ^ n - 1 : ℝ) / 4) • allOnesMatrix 4 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih]
    by_cases h : Odd n
    · have hsucc : ¬ Odd (n + 1) := by rwa [Nat.odd_add_one, not_not]
      simp only [h, hsucc, ↓reduceIte]
      rw [sub_mul, smul_mul_assoc, allOnesMatrix_mul_transitionL, complementQ_mul_transitionL,
        smul_smul]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, allOnesMatrix_apply]; rw [pow_succ]; ring
    · have hsucc : Odd (n + 1) := by rwa [Nat.odd_add_one]
      simp only [h, hsucc, ↓reduceIte]
      rw [add_mul, smul_mul_assoc, allOnesMatrix_mul_transitionL, one_mul, smul_smul,
        transitionL_eq_sub]
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        allOnesMatrix_apply]; rw [pow_succ]; ring

/-- Closed-form formula for `L^n` when `n` is odd: `L^n = ((3^n + 1) / 4) • J_4 - Q`. -/
theorem transitionL_pow_of_odd {n : ℕ} (hn : Odd n) :
    transitionL ^ n = ((3 ^ n + 1 : ℝ) / 4) • allOnesMatrix 4 - complementQ := by
  rw [transitionL_pow]; exact ite_eq_left hn

/-- Closed-form formula for `L^n` when `n` is even: `L^n = ((3^n - 1) / 4) • J_4 + I_4`. -/
theorem transitionL_pow_of_even {n : ℕ} (hn : Even n) :
    transitionL ^ n = ((3 ^ n - 1 : ℝ) / 4) • allOnesMatrix 4 + 1 := by
  rw [transitionL_pow]; exact ite_eq_right (Nat.not_odd_iff_even.mpr hn)

/-! ### Closed-Form Formulas for `α_x(n)` -/

private lemma alphaVec_eq_first_col (n : ℕ) (k : Fin 4) :
    (alphaCount n (fourthRoot k) : ℝ) = (transitionL ^ n) k 0 := by
  have h := congr_fun (alphaVec_eq_pow_mulVec n) k
  simp only [alphaVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, fourthRoot_zero,
    fourthRoot_one, fourthRoot_two, fourthRoot_three, alphaCount_zero_one, alphaCount_zero_neg_one,
    alphaCount_zero_I, alphaCount_zero_neg_I, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
    add_zero] at h
  exact h

private lemma alphaCount_cast_odd_aux {n : ℕ} (hn : Odd n) (k : Fin 4) :
    (alphaCount n (fourthRoot k) : ℝ) = ((3 ^ n + 1 : ℝ) / 4) - complementQ k 0 := by
  rw [alphaVec_eq_first_col n k, transitionL_pow_of_odd hn]; simp

private lemma alphaCount_cast_even_aux {n : ℕ} (hn : Even n) (k : Fin 4) :
    (alphaCount n (fourthRoot k) : ℝ) =
      ((3 ^ n - 1 : ℝ) / 4) + (1 : Matrix (Fin 4) (Fin 4) ℝ) k 0 := by
  rw [alphaVec_eq_first_col n k, transitionL_pow_of_even hn]; simp

/-- Real closed form for `α_1(n)` when `n` is odd: `(α_1(n) : ℝ) = (3^n + 1) / 4`. -/
theorem alphaCount_cast_of_odd_one {n : ℕ} (hn : Odd n) :
    (alphaCount n 1 : ℝ) = (3 ^ n + 1 : ℝ) / 4 := by simpa using alphaCount_cast_odd_aux hn 0
/-- Real closed form for `α_{-1}(n)` when `n` is odd: `(α_{-1}(n) : ℝ) = (3^n - 3) / 4`. -/
theorem alphaCount_cast_of_odd_neg_one {n : ℕ} (hn : Odd n) :
    (alphaCount n (-1) : ℝ) = (3 ^ n - 3 : ℝ) / 4 := by
  have h := alphaCount_cast_odd_aux hn 1
  simp only [fourthRoot_one, complementQ_apply, transitionL_apply] at h; norm_num at h; linarith
/-- Real closed form for `α_i(n)` when `n` is odd: `(α_i(n) : ℝ) = (3^n + 1) / 4`. -/
theorem alphaCount_cast_of_odd_I {n : ℕ} (hn : Odd n) :
    (alphaCount n Complex.I : ℝ) = (3 ^ n + 1 : ℝ) / 4 := by
  simpa using alphaCount_cast_odd_aux hn 2
/-- Real closed form for `α_{-i}(n)` when `n` is odd: `(α_{-i}(n) : ℝ) = (3^n + 1) / 4`. -/
theorem alphaCount_cast_of_odd_neg_I {n : ℕ} (hn : Odd n) :
    (alphaCount n (-Complex.I) : ℝ) = (3 ^ n + 1 : ℝ) / 4 := by
  simpa using alphaCount_cast_odd_aux hn 3
/-- Real closed form for `α_1(n)` when `n` is even: `(α_1(n) : ℝ) = (3^n + 3) / 4`. -/
theorem alphaCount_cast_of_even_one {n : ℕ} (hn : Even n) :
    (alphaCount n 1 : ℝ) = (3 ^ n + 3 : ℝ) / 4 := by
  have h := alphaCount_cast_even_aux hn 0; simp only [fourthRoot_zero, Matrix.one_apply] at h
  norm_num at h; linarith
/-- Real closed form for `α_{-1}(n)` when `n` is even: `(α_{-1}(n) : ℝ) = (3^n - 1) / 4`. -/
theorem alphaCount_cast_of_even_neg_one {n : ℕ} (hn : Even n) :
    (alphaCount n (-1) : ℝ) = (3 ^ n - 1 : ℝ) / 4 := by simpa using alphaCount_cast_even_aux hn 1
/-- Real closed form for `α_i(n)` when `n` is even: `(α_i(n) : ℝ) = (3^n - 1) / 4`. -/
theorem alphaCount_cast_of_even_I {n : ℕ} (hn : Even n) :
    (alphaCount n Complex.I : ℝ) = (3 ^ n - 1 : ℝ) / 4 := by
  simpa using alphaCount_cast_even_aux hn 2
/-- Real closed form for `α_{-i}(n)` when `n` is even: `(α_{-i}(n) : ℝ) = (3^n - 1) / 4`. -/
theorem alphaCount_cast_of_even_neg_I {n : ℕ} (hn : Even n) :
    (alphaCount n (-Complex.I) : ℝ) = (3 ^ n - 1 : ℝ) / 4 := by
  simpa using alphaCount_cast_even_aux hn 3

private lemma four_mul_nat_of_cast_add {a b c : ℕ} (h : (a : ℝ) = ((b : ℝ) + c) / 4) :
    4 * a = b + c := Nat.cast_injective (R := ℝ) (by push_cast; linarith)

private lemma four_mul_nat_of_cast_sub {a b c : ℕ} (h : (a : ℝ) = ((b : ℝ) - c) / 4) :
    4 * a = b - c := by
  have hadd : 4 * a + c = b := Nat.cast_injective (R := ℝ) (by push_cast; linarith); omega

private lemma eq_div_four_of_four_mul {a m : ℕ} (h : 4 * a = m) : a = m / 4 := by
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num)]

/-- Exact natural-number relation `4 * α_1(n) = 3^n + 1` for odd `n`. -/
theorem four_mul_alphaCount_of_odd_one {n : ℕ} (hn : Odd n) : 4 * alphaCount n 1 = 3 ^ n + 1 :=
  four_mul_nat_of_cast_add (by simpa using alphaCount_cast_of_odd_one hn)
/-- Exact natural-number relation `4 * α_{-1}(n) = 3^n - 3` for odd `n`. -/
theorem four_mul_alphaCount_of_odd_neg_one {n : ℕ} (hn : Odd n) :
    4 * alphaCount n (-1) = 3 ^ n - 3 :=
  four_mul_nat_of_cast_sub (by simpa using alphaCount_cast_of_odd_neg_one hn)
/-- Exact natural-number relation `4 * α_i(n) = 3^n + 1` for odd `n`. -/
theorem four_mul_alphaCount_of_odd_I {n : ℕ} (hn : Odd n) :
    4 * alphaCount n Complex.I = 3 ^ n + 1 :=
  four_mul_nat_of_cast_add (by simpa using alphaCount_cast_of_odd_I hn)
/-- Exact natural-number relation `4 * α_{-i}(n) = 3^n + 1` for odd `n`. -/
theorem four_mul_alphaCount_of_odd_neg_I {n : ℕ} (hn : Odd n) :
    4 * alphaCount n (-Complex.I) = 3 ^ n + 1 :=
  four_mul_nat_of_cast_add (by simpa using alphaCount_cast_of_odd_neg_I hn)
/-- Exact natural-number relation `4 * α_1(n) = 3^n + 3` for even `n`. -/
theorem four_mul_alphaCount_of_even_one {n : ℕ} (hn : Even n) : 4 * alphaCount n 1 = 3 ^ n + 3 :=
  four_mul_nat_of_cast_add (by simpa using alphaCount_cast_of_even_one hn)
/-- Exact natural-number relation `4 * α_{-1}(n) = 3^n - 1` for even `n`. -/
theorem four_mul_alphaCount_of_even_neg_one {n : ℕ} (hn : Even n) :
    4 * alphaCount n (-1) = 3 ^ n - 1 :=
  four_mul_nat_of_cast_sub (by simpa using alphaCount_cast_of_even_neg_one hn)
/-- Exact natural-number relation `4 * α_i(n) = 3^n - 1` for even `n`. -/
theorem four_mul_alphaCount_of_even_I {n : ℕ} (hn : Even n) :
    4 * alphaCount n Complex.I = 3 ^ n - 1 :=
  four_mul_nat_of_cast_sub (by simpa using alphaCount_cast_of_even_I hn)
/-- Exact natural-number relation `4 * α_{-i}(n) = 3^n - 1` for even `n`. -/
theorem four_mul_alphaCount_of_even_neg_I {n : ℕ} (hn : Even n) :
    4 * alphaCount n (-Complex.I) = 3 ^ n - 1 :=
  four_mul_nat_of_cast_sub (by simpa using alphaCount_cast_of_even_neg_I hn)

/-- Exact natural-number closed form `α_1(n) = (3^n + 1) / 4` for odd `n`. -/
theorem alphaCount_eq_of_odd_one {n : ℕ} (hn : Odd n) : alphaCount n 1 = (3 ^ n + 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_odd_one hn)
/-- Exact natural-number closed form `α_{-1}(n) = (3^n - 3) / 4` for odd `n`. -/
theorem alphaCount_eq_of_odd_neg_one {n : ℕ} (hn : Odd n) : alphaCount n (-1) = (3 ^ n - 3) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_odd_neg_one hn)
/-- Exact natural-number closed form `α_i(n) = (3^n + 1) / 4` for odd `n`. -/
theorem alphaCount_eq_of_odd_I {n : ℕ} (hn : Odd n) : alphaCount n Complex.I = (3 ^ n + 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_odd_I hn)
/-- Exact natural-number closed form `α_{-i}(n) = (3^n + 1) / 4` for odd `n`. -/
theorem alphaCount_eq_of_odd_neg_I {n : ℕ} (hn : Odd n) :
    alphaCount n (-Complex.I) = (3 ^ n + 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_odd_neg_I hn)
/-- Exact natural-number closed form `α_1(n) = (3^n + 3) / 4` for even `n`. -/
theorem alphaCount_eq_of_even_one {n : ℕ} (hn : Even n) : alphaCount n 1 = (3 ^ n + 3) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_even_one hn)
/-- Exact natural-number closed form `α_{-1}(n) = (3^n - 1) / 4` for even `n`. -/
theorem alphaCount_eq_of_even_neg_one {n : ℕ} (hn : Even n) :
    alphaCount n (-1) = (3 ^ n - 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_even_neg_one hn)
/-- Exact natural-number closed form `α_i(n) = (3^n - 1) / 4` for even `n`. -/
theorem alphaCount_eq_of_even_I {n : ℕ} (hn : Even n) : alphaCount n Complex.I = (3 ^ n - 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_even_I hn)
/-- Exact natural-number closed form `α_{-i}(n) = (3^n - 1) / 4` for even `n`. -/
theorem alphaCount_eq_of_even_neg_I {n : ℕ} (hn : Even n) :
    alphaCount n (-Complex.I) = (3 ^ n - 1) / 4 :=
  eq_div_four_of_four_mul (four_mul_alphaCount_of_even_neg_I hn)

/-- For `n ≥ 2`, every fourth root of unity is realized as the product of at least one tuple in
`{1, i, -i}^n`. -/
theorem alphaCount_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) (k : Fin 4) :
    0 < alphaCount n (fourthRoot k) := by
  have hpow : 9 ≤ 3 ^ n :=
    calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  rcases Nat.even_or_odd n with he | ho <;> fin_cases k
  · have h := four_mul_alphaCount_of_even_one he; change 0 < alphaCount n 1; omega
  · have h := four_mul_alphaCount_of_even_neg_one he; change 0 < alphaCount n (-1); omega
  · have h := four_mul_alphaCount_of_even_I he; change 0 < alphaCount n Complex.I; omega
  · have h := four_mul_alphaCount_of_even_neg_I he; change 0 < alphaCount n (-Complex.I); omega
  · have h := four_mul_alphaCount_of_odd_one ho; change 0 < alphaCount n 1; omega
  · have h := four_mul_alphaCount_of_odd_neg_one ho; change 0 < alphaCount n (-1); omega
  · have h := four_mul_alphaCount_of_odd_I ho; change 0 < alphaCount n Complex.I; omega
  · have h := four_mul_alphaCount_of_odd_neg_I ho; change 0 < alphaCount n (-Complex.I); omega

attribute [nolint defsWithUnderscore] allOnesMatrix alphaCount alphaVec complementQ fourthRoot
  mixedGainFinset mixedGainTuples transitionL tupleGain

end Papers.arxiv_2103_13632
