module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.UnitaryDesign
public import Papers.arxiv_2102_01828.ZXGradient

import Papers.arxiv_2102_01828.PauliTransfer
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Non-Vacuity Witnesses (`IsUnitaryTwoDesign`, `ParamGraphLikeZX`)

Constructs unconditional non-degenerate joint witnesses for the paper's main structures and
predicates under standard Lean axioms:

* The 12-element 1-qubit tetrahedral subgroup `A₄ ⊂ PSU(2)` (`tetraEnsemble`), proving
  `IsUnitaryTwoDesign tetraEnsemble` (Theorem 1 non-vacuity).
* A concrete 3-spider 1-parameter graph-like ZX-diagram (`witnessParamGraphLikeZX`), proving
  `IsGraphLike`, strictly non-constant parameterized semantics (`eval 0 ≠ eval π`), and
  Theorem 3's vanishing average gradient.

## Main definitions

* `tetraMatrix`, `tetraEnsemble`: 12-element 1-qubit tetrahedral unitary ensemble (`A₄ ⊂ PSU(2)`).
* `witnessParamGraphLikeZX`: concrete 1-input, 1-output, 1-parameter graph-like ZX-diagram.

## Main results

* `tetraEnsemble_isUnitaryTwoDesign`: `IsUnitaryTwoDesign tetraEnsemble`.
* `witnessParamGraphLikeZX_nondegenerate`: joint non-vacuity witness for Definition 1 and
  Theorems 2–4.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-- One-qubit Pauli matrix on `Fin 1 → Bool`. -/
private noncomputable def q1Pauli (k : Fin 4) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  pauliString (fun _ : Fin 1 => k)

/-- The 12-element tetrahedral unitary matrices (`A₄ ⊂ PSU(2)`):
`{I, X, Y, Z}` and `(1/2)(I + s₁ i X + s₂ i Y + s₃ i Z)` for `(s₁, s₂, s₃) ∈ {±1}³`. -/
noncomputable def tetraMatrix : Fin 12 → Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ
  | ⟨0, _⟩ => q1Pauli 0
  | ⟨1, _⟩ => q1Pauli 1
  | ⟨2, _⟩ => q1Pauli 2
  | ⟨3, _⟩ => q1Pauli 3
  | ⟨4, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 + I • q1Pauli 1 + I • q1Pauli 2 + I • q1Pauli 3)
  | ⟨5, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 + I • q1Pauli 1 + I • q1Pauli 2 - I • q1Pauli 3)
  | ⟨6, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 + I • q1Pauli 1 - I • q1Pauli 2 + I • q1Pauli 3)
  | ⟨7, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 + I • q1Pauli 1 - I • q1Pauli 2 - I • q1Pauli 3)
  | ⟨8, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 - I • q1Pauli 1 + I • q1Pauli 2 + I • q1Pauli 3)
  | ⟨9, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 - I • q1Pauli 1 + I • q1Pauli 2 - I • q1Pauli 3)
  | ⟨10, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 - I • q1Pauli 1 - I • q1Pauli 2 + I • q1Pauli 3)
  | ⟨11, _⟩ => (1 / 2 : ℂ) • (q1Pauli 0 - I • q1Pauli 1 - I • q1Pauli 2 - I • q1Pauli 3)

private def tetraPerm : Fin 12 → Fin 4 → Fin 4
  | ⟨0, _⟩, k => k
  | ⟨1, _⟩, k => k
  | ⟨2, _⟩, k => k
  | ⟨3, _⟩, k => k
  | ⟨4, _⟩, k => match k with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | ⟨5, _⟩, k => match k with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  | ⟨6, _⟩, k => match k with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  | ⟨7, _⟩, k => match k with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | ⟨8, _⟩, k => match k with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  | ⟨9, _⟩, k => match k with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | ⟨10, _⟩, k => match k with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | ⟨11, _⟩, k => match k with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1

private def tetraSign : Fin 12 → Fin 4 → ℤ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, k => match k with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  | ⟨2, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1
  | ⟨3, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
  | ⟨4, _⟩, _ => 1
  | ⟨5, _⟩, k => match k with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  | ⟨6, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
  | ⟨7, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
  | ⟨8, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1
  | ⟨9, _⟩, k => match k with | 0 => 1 | 1 => 1 | 2 => -1 | 3 => -1
  | ⟨10, _⟩, k => match k with | 0 => 1 | 1 => -1 | 2 => 1 | 3 => -1
  | ⟨11, _⟩, _ => 1

private noncomputable def tetraOct (s₁ s₂ s₃ : ℝ) :
    Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  (1 / 2 : ℂ) • (q1Pauli 0 + ((s₁ : ℂ) * I) • q1Pauli 1 +
    ((s₂ : ℂ) * I) • q1Pauli 2 + ((s₃ : ℂ) * I) • q1Pauli 3)

private theorem q1_sum_bool (f : (Fin 1 → Bool) → ℂ) :
    (∑ z : Fin 1 → Bool, f z) = f (fun _ => false) + f (fun _ => true) := by
  let e : Bool ≃ (Fin 1 → Bool) :=
    { toFun := fun b _ => b, invFun := fun v => v 0, left_inv := fun _ => rfl,
      right_inv := fun v => funext fun i => by rw [Fin.eq_zero i] }
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_bool, add_comm]; rfl

private theorem q1_false_ne_true : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) :=
  fun h => by have := congrFun h 0; simp at this

private theorem tetraOct_unitary (s₁ s₂ s₃ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hs₃ : s₃ ^ 2 = 1) :
    tetraOct s₁ s₂ s₃ ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext y x
  have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
  have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
  rw [hy, hx]
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, q1_sum_bool]
  generalize y 0 = yb, x 0 = xb
  cases yb <;> cases xb <;> apply Complex.ext <;>
    simp [tetraOct, q1Pauli, pauliString_apply, pauliOp_zero, pauliOp_one, pauliOp_two,
      pauliOp_three, pauliX_apply, pauliY_apply, pauliZ_apply, q1_false_ne_true,
      q1_false_ne_true.symm] <;>
    ring_nf <;> linarith [hs₁, hs₂, hs₃]

private theorem tetraOct_conj (s₁ s₂ s₃ : ℝ) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    (hs₃ : s₃ ^ 2 = 1) :
    tetraOct s₁ s₂ s₃ * q1Pauli 0 * (tetraOct s₁ s₂ s₃)ᴴ = q1Pauli 0 ∧
    tetraOct s₁ s₂ s₃ * q1Pauli 1 * (tetraOct s₁ s₂ s₃)ᴴ =
      (((s₁ * s₂ - s₃) / 2 : ℝ) : ℂ) • q1Pauli 2 +
        (((s₁ * s₃ + s₂) / 2 : ℝ) : ℂ) • q1Pauli 3 ∧
    tetraOct s₁ s₂ s₃ * q1Pauli 2 * (tetraOct s₁ s₂ s₃)ᴴ =
      (((s₂ * s₃ - s₁) / 2 : ℝ) : ℂ) • q1Pauli 3 +
        (((s₂ * s₁ + s₃) / 2 : ℝ) : ℂ) • q1Pauli 1 ∧
    tetraOct s₁ s₂ s₃ * q1Pauli 3 * (tetraOct s₁ s₂ s₃)ᴴ =
      (((s₃ * s₁ - s₂) / 2 : ℝ) : ℂ) • q1Pauli 1 +
        (((s₃ * s₂ + s₁) / 2 : ℝ) : ℂ) • q1Pauli 2 := by
  have hcase : ∀ (k : Fin 4) (rhs : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      (∀ yb xb : Bool,
        (tetraOct s₁ s₂ s₃ * q1Pauli k * (tetraOct s₁ s₂ s₃)ᴴ) (fun _ => yb) (fun _ => xb) =
          rhs (fun _ => yb) (fun _ => xb)) →
      tetraOct s₁ s₂ s₃ * q1Pauli k * (tetraOct s₁ s₂ s₃)ᴴ = rhs := by
    intro k rhs h; ext y x
    have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
    have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
    rw [hy, hx]; exact h (y 0) (x 0)
  refine ⟨hcase 0 _ fun yb xb => ?_, hcase 1 _ fun yb xb => ?_,
    hcase 2 _ fun yb xb => ?_, hcase 3 _ fun yb xb => ?_⟩ <;>
  · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, q1_sum_bool]
    cases yb <;> cases xb <;> apply Complex.ext <;>
      simp [tetraOct, q1Pauli, pauliString_apply, pauliOp_zero, pauliOp_one, pauliOp_two,
        pauliOp_three, pauliX_apply, pauliY_apply, pauliZ_apply] <;>
      ring_nf <;> linarith [hs₁, hs₂, hs₃]

private theorem tetraMatrix_eq_oct :
    tetraMatrix 4 = tetraOct 1 1 1 ∧ tetraMatrix 5 = tetraOct 1 1 (-1) ∧
    tetraMatrix 6 = tetraOct 1 (-1) 1 ∧ tetraMatrix 7 = tetraOct 1 (-1) (-1) ∧
    tetraMatrix 8 = tetraOct (-1) 1 1 ∧ tetraMatrix 9 = tetraOct (-1) 1 (-1) ∧
    tetraMatrix 10 = tetraOct (-1) (-1) 1 ∧ tetraMatrix 11 = tetraOct (-1) (-1) (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [tetraMatrix, tetraOct, sub_eq_add_neg, neg_smul]

private theorem tetraMatrix_mem_unitaryGroup (g : Fin 12) :
    tetraMatrix g ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := by
  rcases tetraMatrix_eq_oct with ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hq : ∀ k : Fin 4, q1Pauli k ∈ Matrix.unitaryGroup (Fin 1 → Bool) ℂ := fun k => by
    rw [Matrix.mem_unitaryGroup_iff']
    ext y x
    have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
    have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
    rw [hy, hx]
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, q1_sum_bool]
    generalize y 0 = yb, x 0 = xb
    fin_cases k <;> cases yb <;> cases xb <;> apply Complex.ext <;>
      simp [q1Pauli, pauliString_apply, pauliOp_zero, pauliOp_one, pauliOp_two,
        pauliOp_three, pauliX_apply, pauliY_apply, pauliZ_apply, q1_false_ne_true,
        q1_false_ne_true.symm]
  fin_cases g
  · exact hq 0
  · exact hq 1
  · exact hq 2
  · exact hq 3
  · change tetraMatrix 4 ∈ _; rw [h4]; exact tetraOct_unitary 1 1 1 h1 h1 h1
  · change tetraMatrix 5 ∈ _; rw [h5]; exact tetraOct_unitary 1 1 (-1) h1 h1 hm1
  · change tetraMatrix 6 ∈ _; rw [h6]; exact tetraOct_unitary 1 (-1) 1 h1 hm1 h1
  · change tetraMatrix 7 ∈ _; rw [h7]; exact tetraOct_unitary 1 (-1) (-1) h1 hm1 hm1
  · change tetraMatrix 8 ∈ _; rw [h8]; exact tetraOct_unitary (-1) 1 1 hm1 h1 h1
  · change tetraMatrix 9 ∈ _; rw [h9]; exact tetraOct_unitary (-1) 1 (-1) hm1 h1 hm1
  · change tetraMatrix 10 ∈ _; rw [h10]; exact tetraOct_unitary (-1) (-1) 1 hm1 hm1 h1
  · change tetraMatrix 11 ∈ _; rw [h11]; exact tetraOct_unitary (-1) (-1) (-1) hm1 hm1 hm1

private theorem tetraMatrix_conj_pauli (g : Fin 12) (k : Fin 4) :
    tetraMatrix g * q1Pauli k * (tetraMatrix g)ᴴ =
      ((tetraSign g k : ℤ) : ℂ) • q1Pauli (tetraPerm g k) := by
  rcases tetraMatrix_eq_oct with ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩
  have h1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hm1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hpauli : ∀ a : Fin 4, ∀ k : Fin 4,
      tetraMatrix ⟨a.1, by omega⟩ * q1Pauli k * (tetraMatrix ⟨a.1, by omega⟩)ᴴ =
        ((tetraSign ⟨a.1, by omega⟩ k : ℤ) : ℂ) • q1Pauli (tetraPerm ⟨a.1, by omega⟩ k) := by
    intro a k; ext y x
    have hy : y = fun _ => y 0 := funext fun i => by rw [Fin.eq_zero i]
    have hx : x = fun _ => x 0 := funext fun i => by rw [Fin.eq_zero i]
    rw [hy, hx]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
      q1_sum_bool]
    generalize y 0 = yb, x 0 = xb
    fin_cases a <;> fin_cases k <;> cases yb <;> cases xb <;> apply Complex.ext <;>
      simp [tetraMatrix, tetraPerm, tetraSign, q1Pauli, pauliString_apply, pauliOp_zero,
        pauliOp_one, pauliOp_two, pauliOp_three, pauliX_apply, pauliY_apply, pauliZ_apply]
  have hR : ∀ (a b : ℝ) (c : ℤ) (P Q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      a = 0 → b = (c : ℝ) → (a : ℂ) • P + (b : ℂ) • Q = ((c : ℤ) : ℂ) • Q := by
    rintro _ _ _ _ _ rfl rfl; simp
  have hL : ∀ (a b : ℝ) (c : ℤ) (P Q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      b = 0 → a = (c : ℝ) → (a : ℂ) • P + (b : ℂ) • Q = ((c : ℤ) : ℂ) • P := by
    rintro _ _ _ _ _ rfl rfl; simp
  fin_cases g
  · exact hpauli 0 k
  · exact hpauli 1 k
  · exact hpauli 2 k
  · exact hpauli 3 k
  · change tetraMatrix 4 * q1Pauli k * (tetraMatrix 4)ᴴ =
      ((tetraSign 4 k : ℤ) : ℂ) • q1Pauli (tetraPerm 4 k)
    rw [h4]; rcases tetraOct_conj 1 1 1 h1 h1 h1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 5 * q1Pauli k * (tetraMatrix 5)ᴴ =
      ((tetraSign 5 k : ℤ) : ℂ) • q1Pauli (tetraPerm 5 k)
    rw [h5]; rcases tetraOct_conj 1 1 (-1) h1 h1 hm1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 6 * q1Pauli k * (tetraMatrix 6)ᴴ =
      ((tetraSign 6 k : ℤ) : ℂ) • q1Pauli (tetraPerm 6 k)
    rw [h6]; rcases tetraOct_conj 1 (-1) 1 h1 hm1 h1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 7 * q1Pauli k * (tetraMatrix 7)ᴴ =
      ((tetraSign 7 k : ℤ) : ℂ) • q1Pauli (tetraPerm 7 k)
    rw [h7]; rcases tetraOct_conj 1 (-1) (-1) h1 hm1 hm1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 8 * q1Pauli k * (tetraMatrix 8)ᴴ =
      ((tetraSign 8 k : ℤ) : ℂ) • q1Pauli (tetraPerm 8 k)
    rw [h8]; rcases tetraOct_conj (-1) 1 1 hm1 h1 h1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hL _ _ (-1) _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 9 * q1Pauli k * (tetraMatrix 9)ᴴ =
      ((tetraSign 9 k : ℤ) : ℂ) • q1Pauli (tetraPerm 9 k)
    rw [h9]; rcases tetraOct_conj (-1) 1 (-1) hm1 h1 hm1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 10 * q1Pauli k * (tetraMatrix 10)ᴴ =
      ((tetraSign 10 k : ℤ) : ℂ) • q1Pauli (tetraPerm 10 k)
    rw [h10]; rcases tetraOct_conj (-1) (-1) 1 hm1 hm1 h1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hR _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hR _ _ (-1) _ _ (by norm_num) (by norm_num)
  · change tetraMatrix 11 * q1Pauli k * (tetraMatrix 11)ᴴ =
      ((tetraSign 11 k : ℤ) : ℂ) • q1Pauli (tetraPerm 11 k)
    rw [h11]; rcases tetraOct_conj (-1) (-1) (-1) hm1 hm1 hm1 with ⟨c0, c1, c2, c3⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simpa [tetraPerm, tetraSign] using c0
    · rw [c1]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c2]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)
    · rw [c3]; simp only [tetraPerm, tetraSign]; exact hL _ _ 1 _ _ (by norm_num) (by norm_num)

private theorem tetra_1design_int :
    ∀ k j : Fin 4,
      (∑ g : Fin 12, if tetraPerm g k = j then tetraSign g k else 0) =
        if k = 0 ∧ j = 0 then 12 else 0 := by
  decide

private theorem tetra_2design_int :
    ∀ a b c d : Fin 4,
      (∑ g : Fin 12,
          (if tetraPerm g b = a then tetraSign g b else 0) *
          (if tetraPerm g d = c then tetraSign g d else 0)) =
        (if a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 then 12 else 0) +
        (if a = c ∧ b = d ∧ b ≠ 0 then 4 else 0) -
        (if a = 0 ∧ c = 0 ∧ b = d ∧ b ≠ 0 then 4 else 0) := by
  decide

/-- Uniform 12-element 1-qubit tetrahedral unitary ensemble (`A₄ ⊂ PSU(2)`). -/
noncomputable def tetraEnsemble : UnitaryEnsemble 1 where
  Index := Fin 12
  weight := fun _ => 1 / 12
  unitary := fun g => ⟨tetraMatrix g, tetraMatrix_mem_unitaryGroup g⟩
  weight_nonneg := fun _ => by norm_num
  sum_weight := by simp

private theorem sum4_prod (f g : Fin 4 → Fin 4 → ℂ) :
    (∑ a : Fin 4, ∑ c : Fin 4, f a c) * (∑ b : Fin 4, ∑ d : Fin 4, g b d) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4, f a c * g b d := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  conv_lhs =>
    arg 2; ext c
    rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]

/-- **Joint Non-Vacuity Witness for Theorem 1 (`IsUnitaryTwoDesign`)**:
the 12-element 1-qubit tetrahedral ensemble `tetraEnsemble` is a genuine unitary `2`-design on
`U(2)` (`1 ≤ 1`, `IsUnitaryOneDesign`, and exact Haar Weingarten second-moment identity). -/
theorem tetraEnsemble_isUnitaryTwoDesign : IsUnitaryTwoDesign tetraEnsemble := by
  have htr_q1 : ∀ a b : Fin 4, (q1Pauli a * q1Pauli b).trace = if a = b then 2 else 0 := by
    intro a b
    have h := trace_pauliString_mul (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)
    simp only [q1Pauli]
    rw [h]
    have hiff : (fun _ : Fin 1 => a) = (fun _ : Fin 1 => b) ↔ a = b :=
      ⟨fun h => congrFun h 0, fun h => by subst h; rfl⟩
    simp [hiff]
  have hq0_eq : q1Pauli 0 = 1 := by
    ext y x; simp [q1Pauli, pauliString_apply, Matrix.one_apply]
    by_cases h : y = x
    · subst h; simp
    · have hne : y 0 ≠ x 0 := fun h0 => h (funext fun i => by rw [Fin.eq_zero i]; exact h0)
      simp [h, hne]
  have htr_single : ∀ a : Fin 4, (q1Pauli a).trace = if a = 0 then 2 else 0 := fun a => by
    simpa [hq0_eq] using htr_q1 a 0
  have hdecomp : ∀ M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
      M = ∑ k : Fin 4, pauliCoord M (fun _ => k) • q1Pauli k := by
    intro M
    conv_lhs => rw [matrix_eq_sum_pauliCoord M]
    let e : Fin 4 ≃ (Fin 1 → Fin 4) :=
      { toFun := fun k _ => k, invFun := fun p => p 0, left_inv := fun _ => rfl,
        right_inv := fun p => funext fun i => by rw [Fin.eq_zero i] }
    rw [← Fintype.sum_equiv e _ _ fun _ => rfl]; rfl
  rw [isUnitaryTwoDesign_iff]
  refine ⟨le_rfl, ?_, ?_⟩
  · -- Unitary 1-design!
    rw [isUnitaryOneDesign_iff]
    intro A
    change (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) • (tetraMatrix g * A * (tetraMatrix g)ᴴ)) = _
    conv_lhs => rw [hdecomp A]
    conv_rhs => rw [hdecomp A]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
      Finset.smul_sum, smul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, htr_single]
    rw [Finset.sum_comm]
    have h1_term : ∀ k : Fin 4,
        (∑ g : Fin 12,
          (((1 / 12 : ℝ) : ℂ) * pauliCoord A (fun _ => k)) •
            (tetraMatrix g * q1Pauli k * (tetraMatrix g)ᴴ)) =
        if k = 0 then pauliCoord A (fun _ => 0) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        else 0 := by
      intro k
      simp_rw [tetraMatrix_conj_pauli, smul_smul]
      have hre : (∑ g : Fin 12,
          (((1 / 12 : ℝ) : ℂ) * pauliCoord A (fun _ => k) * (tetraSign g k : ℂ)) •
            q1Pauli (tetraPerm g k)) =
          ∑ j : Fin 4,
            (((1 / 12 : ℝ) : ℂ) * pauliCoord A (fun _ => k) *
              ((∑ g : Fin 12, if tetraPerm g k = j then tetraSign g k else 0 : ℤ) : ℂ)) •
              q1Pauli j := by
        simp_rw [Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.mul_sum, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.sum_eq_single (tetraPerm g k)]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hre]
      simp_rw [tetra_1design_int]
      by_cases hk : k = 0
      · subst hk
        rw [Finset.sum_eq_single 0]
        · simp only [and_self, ↓reduceIte, Int.cast_ofNat]
          rw [hq0_eq]; congr 1; push_cast; ring
        · intro j _ hj; simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hk, false_and, ↓reduceIte, Int.cast_zero, mul_zero, zero_smul,
        Finset.sum_const_zero]
    simp_rw [h1_term]
    rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp only [↓reduceIte, pow_one, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- Unitary 2-design!
    intro A B C D
    change (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) *
      (A * tetraMatrix g * B * (tetraMatrix g)ᴴ).trace *
      (C * tetraMatrix g * D * (tetraMatrix g)ᴴ).trace) = _
    have hbasis : ∀ a b c d : Fin 4,
        (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) *
            (q1Pauli a * tetraMatrix g * q1Pauli b * (tetraMatrix g)ᴴ).trace *
            (q1Pauli c * tetraMatrix g * q1Pauli d * (tetraMatrix g)ᴴ).trace) =
          (((4 : ℂ) ^ 1 - 1)⁻¹) *
            ((q1Pauli a).trace * (q1Pauli c).trace * (q1Pauli b).trace * (q1Pauli d).trace +
              (q1Pauli a * q1Pauli c).trace * (q1Pauli b * q1Pauli d).trace -
              ((2 : ℂ) ^ 1)⁻¹ * (q1Pauli a).trace * (q1Pauli c).trace *
                (q1Pauli b * q1Pauli d).trace -
              ((2 : ℂ) ^ 1)⁻¹ * (q1Pauli a * q1Pauli c).trace *
                (q1Pauli b).trace * (q1Pauli d).trace) := by
      intro a b c d
      have hterm : ∀ u v : Fin 4, ∀ g : Fin 12,
          (q1Pauli u * tetraMatrix g * q1Pauli v * (tetraMatrix g)ᴴ).trace =
            2 * ((if tetraPerm g v = u then tetraSign g v else 0 : ℤ) : ℂ) := by
        intro u v g
        rw [show q1Pauli u * tetraMatrix g * q1Pauli v * (tetraMatrix g)ᴴ =
          q1Pauli u * (tetraMatrix g * q1Pauli v * (tetraMatrix g)ᴴ) by
            simp only [Matrix.mul_assoc]]
        rw [tetraMatrix_conj_pauli, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, htr_q1]
        by_cases h : tetraPerm g v = u
        · rw [h]; simp; ring
        · simp [h, Ne.symm h]
      simp_rw [hterm a b, hterm c d]
      have hsum_lhs : (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) *
          (2 * ((if tetraPerm g b = a then tetraSign g b else 0 : ℤ) : ℂ)) *
          (2 * ((if tetraPerm g d = c then tetraSign g d else 0 : ℤ) : ℂ))) =
        ((1 / 3 : ℂ) *
          ((∑ g : Fin 12,
            (if tetraPerm g b = a then tetraSign g b else 0) *
            (if tetraPerm g d = c then tetraSign g d else 0) : ℤ) : ℂ)) := by
        rw [Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by push_cast; ring
      rw [hsum_lhs, tetra_2design_int, htr_single, htr_single, htr_single, htr_single,
        htr_q1, htr_q1]
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, and_self, and_false,
          false_and, true_and, and_true, ↓reduceIte];
         push_cast; norm_num)
    let cA := fun a : Fin 4 => pauliCoord A (fun _ => a)
    let cB := fun b : Fin 4 => pauliCoord B (fun _ => b)
    let cC := fun c : Fin 4 => pauliCoord C (fun _ => c)
    let cD := fun d : Fin 4 => pauliCoord D (fun _ => d)
    have htr1 : ∀ M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
        M.trace = ∑ k : Fin 4, pauliCoord M (fun _ => k) * (q1Pauli k).trace := fun M => by
      conv_lhs => rw [hdecomp M]
      simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    have htr2 : ∀ M N : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ,
        (M * N).trace = ∑ a : Fin 4, ∑ b : Fin 4,
          pauliCoord M (fun _ => a) * pauliCoord N (fun _ => b) *
            (q1Pauli a * q1Pauli b).trace := fun M N => by
      conv_lhs => rw [hdecomp M, hdecomp N]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have htr_conj : ∀ (M N : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (g : Fin 12),
        (M * tetraMatrix g * N * (tetraMatrix g)ᴴ).trace =
          ∑ a : Fin 4, ∑ b : Fin 4,
            pauliCoord M (fun _ => a) * pauliCoord N (fun _ => b) *
              (q1Pauli a * tetraMatrix g * q1Pauli b * (tetraMatrix g)ᴴ).trace := fun M N g => by
      conv_lhs => rw [hdecomp M, hdecomp N]
      simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, mul_assoc]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hLHS : (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) *
          (A * tetraMatrix g * B * (tetraMatrix g)ᴴ).trace *
          (C * tetraMatrix g * D * (tetraMatrix g)ᴴ).trace) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          cA a * cB b * cC c * cD d *
            (∑ g : Fin 12, ((1 / 12 : ℝ) : ℂ) *
              (q1Pauli a * tetraMatrix g * q1Pauli b * (tetraMatrix g)ᴴ).trace *
              (q1Pauli c * tetraMatrix g * q1Pauli d * (tetraMatrix g)ᴴ).trace) := by
      have hstep : ∀ g : Fin 12,
          ((1 / 12 : ℝ) : ℂ) * (A * tetraMatrix g * B * (tetraMatrix g)ᴴ).trace *
            (C * tetraMatrix g * D * (tetraMatrix g)ᴴ).trace =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            cA a * cB b * cC c * cD d *
              (((1 / 12 : ℝ) : ℂ) *
                (q1Pauli a * tetraMatrix g * q1Pauli b * (tetraMatrix g)ᴴ).trace *
                (q1Pauli c * tetraMatrix g * q1Pauli d * (tetraMatrix g)ᴴ).trace) := by
        intro g
        rw [htr_conj A B g, htr_conj C D g, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by dsimp only [cA, cB, cC, cD]; ring
      simp_rw [hstep]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
    have hRHS : ((((4 : ℂ) ^ 1 - 1)⁻¹) *
          (A.trace * C.trace * B.trace * D.trace +
            (A * C).trace * (B * D).trace -
            ((2 : ℂ) ^ 1)⁻¹ * A.trace * C.trace * (B * D).trace -
            ((2 : ℂ) ^ 1)⁻¹ * (A * C).trace * B.trace * D.trace)) =
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
          cA a * cB b * cC c * cD d *
            ((((4 : ℂ) ^ 1 - 1)⁻¹) *
              ((q1Pauli a).trace * (q1Pauli c).trace * (q1Pauli b).trace * (q1Pauli d).trace +
                (q1Pauli a * q1Pauli c).trace * (q1Pauli b * q1Pauli d).trace -
                ((2 : ℂ) ^ 1)⁻¹ * (q1Pauli a).trace * (q1Pauli c).trace *
                  (q1Pauli b * q1Pauli d).trace -
                ((2 : ℂ) ^ 1)⁻¹ * (q1Pauli a * q1Pauli c).trace *
                  (q1Pauli b).trace * (q1Pauli d).trace)) := by
      have hAC1 : A.trace * C.trace =
          ∑ a : Fin 4, ∑ c : Fin 4, cA a * cC c * ((q1Pauli a).trace * (q1Pauli c).trace) := by
        rw [htr1 A, htr1 C, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => by dsimp only [cA, cC]; ring
      have hBD1 : B.trace * D.trace =
          ∑ b : Fin 4, ∑ d : Fin 4, cB b * cD d * ((q1Pauli b).trace * (q1Pauli d).trace) := by
        rw [htr1 B, htr1 D, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by dsimp only [cB, cD]; ring
      have ht1 : A.trace * C.trace * B.trace * D.trace =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (cA a * cC c * ((q1Pauli a).trace * (q1Pauli c).trace)) *
            (cB b * cD d * ((q1Pauli b).trace * (q1Pauli d).trace)) := by
        rw [mul_assoc (A.trace * C.trace), hAC1, hBD1, sum4_prod]
      have ht2 : (A * C).trace * (B * D).trace =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            (cA a * cC c * (q1Pauli a * q1Pauli c).trace) *
            (cB b * cD d * (q1Pauli b * q1Pauli d).trace) := by
        rw [htr2 A C, htr2 B D, sum4_prod]
      have ht3 : ((2 : ℂ) ^ 1)⁻¹ * A.trace * C.trace * (B * D).trace =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ((2 : ℂ) ^ 1)⁻¹ * ((cA a * cC c * ((q1Pauli a).trace * (q1Pauli c).trace)) *
            (cB b * cD d * (q1Pauli b * q1Pauli d).trace)) := by
        rw [show ((2 : ℂ) ^ 1)⁻¹ * A.trace * C.trace * (B * D).trace =
          ((2 : ℂ) ^ 1)⁻¹ * ((A.trace * C.trace) * (B * D).trace) by ring,
          hAC1, htr2 B D, sum4_prod]
        simp_rw [Finset.mul_sum]; rfl
      have ht4 : ((2 : ℂ) ^ 1)⁻¹ * (A * C).trace * B.trace * D.trace =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            ((2 : ℂ) ^ 1)⁻¹ * ((cA a * cC c * (q1Pauli a * q1Pauli c).trace) *
            (cB b * cD d * ((q1Pauli b).trace * (q1Pauli d).trace))) := by
        rw [show ((2 : ℂ) ^ 1)⁻¹ * (A * C).trace * B.trace * D.trace =
          ((2 : ℂ) ^ 1)⁻¹ * ((A * C).trace * (B.trace * D.trace)) by ring,
          htr2 A C, hBD1, sum4_prod]
        simp_rw [Finset.mul_sum]; rfl
      rw [ht1, ht2, ht3, ht4]
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hLHS, hRHS]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [hbasis]

/-- Concrete non-degenerate 1-input, 1-output, 1-parameter graph-like ZX-diagram:
3 Z-spiders (`0` = input, `1` = parameterized spider `θ₀`, `2` = output) joined by Hadamard edges
`{0, 1}` and `{1, 2}`. -/
abbrev witnessParamGraphLikeZX : ParamGraphLikeZX 1 1 1 where
  base :=
    { Vertex := Fin 3
      adj := fun u v => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
      adj_symm := fun u v h => by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl,
        rfl⟩ <;> simp
      adj_loopless := fun v h => by fin_cases v <;> simp at h
      phase := fun _ => 0
      boundary :=
        { toFun := fun s => match s with | Sum.inl _ => 0 | Sum.inr _ => 2
          inj' := fun a b h => by
            cases a with
            | inl i =>
              cases b with
              | inl j => congr 1; exact Fin.ext (by omega)
              | inr j => simp at h
            | inr i =>
              cases b with
              | inl j => simp at h
              | inr j => congr 1; exact Fin.ext (by omega) } }
  paramVertex :=
    { toFun := fun _ => 1
      inj' := fun a b _ => Fin.ext (by omega) }

/-- **Joint Non-Vacuity Witness for Definition 1 and Theorems 2–4**:
`witnessParamGraphLikeZX` is graph-like (`IsGraphLike`), has a strictly non-constant parameterized
semantics (`eval (fun _ => 0) ≠ eval (fun _ => Real.pi)`), and satisfies Theorem 3 (zero average
gradient). -/
theorem witnessParamGraphLikeZX_nondegenerate :
    witnessParamGraphLikeZX.base.toZXDiagram.IsGraphLike ∧
    witnessParamGraphLikeZX.eval (fun _ => 0) ≠ witnessParamGraphLikeZX.eval (fun _ => Real.pi) ∧
    (∀ (c : ℂ) (ρ H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      uniformExpect 1 (fun θ =>
        (deriv (fun s => costExpectation ρ H (c • witnessParamGraphLikeZX.eval
          (Function.update θ 0 s))) (θ 0)).re) = 0) := by
  refine ⟨witnessParamGraphLikeZX.base.toZXDiagram_isGraphLike, ?_,
    fun c ρ H => expectation_partialDeriv_paramGraphLike_eq_zero witnessParamGraphLikeZX c ρ H 0⟩
  intro heq
  have h00 := congrFun (congrFun heq (fun _ => false)) (fun _ => false)
  have hsub : ∀ θ : ℝ,
      witnessParamGraphLikeZX.eval (fun _ => θ) (fun _ => false) (fun _ => false) =
        (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    intro θ
    rw [ParamGraphLikeZX.eval_apply]
    let b0 : Fin 3 → Bool := fun _ => false
    let b1 : Fin 3 → Bool := fun v => if v = 1 then true else false
    have hb01 : b0 ≠ b1 := fun h => by have := congrFun h 1; simp [b0, b1] at this
    let f := Fintype.equivFin (Fin 3)
    let e01 : Fin 3 × Fin 3 := if f 0 < f 1 then (0, 1) else (1, 0)
    let e12 : Fin 3 × Fin 3 := if f 1 < f 2 then (1, 2) else (2, 1)
    have hf01 : f 0 ≠ f 1 := fun h => by
      have := f.injective h; exact absurd this (by decide)
    have hf12 : f 1 ≠ f 2 := fun h => by
      have := f.injective h; exact absurd this (by decide)
    have he_ne : e01 ≠ e12 := by
      dsimp only [e01, e12]; split_ifs <;> decide
    have hedge : witnessParamGraphLikeZX.base.edgeSet =
        ({e01, e12} : Finset (Fin 3 × Fin 3)) := by
      ext ⟨u, v⟩
      rw [GraphLikeZX.mem_edgeSet, Finset.mem_insert, Finset.mem_singleton]
      dsimp only [e01, e12, witnessParamGraphLikeZX]
      rcases lt_or_gt_of_ne hf01 with h01 | h01 <;> rcases lt_or_gt_of_ne hf12 with h12 | h12
      · have h10 : ¬(f 1 < f 0) := not_lt.mpr (le_of_lt h01)
        have h21 : ¬(f 2 < f 1) := not_lt.mpr (le_of_lt h12)
        fin_cases u <;> fin_cases v <;> simp [f, h01, h10, h12, h21]
      · have h10 : ¬(f 1 < f 0) := not_lt.mpr (le_of_lt h01)
        have h21 : ¬(f 1 < f 2) := not_lt.mpr (le_of_lt h12)
        fin_cases u <;> fin_cases v <;> simp [f, h01, h10, h12, h21]
      · have h10 : ¬(f 0 < f 1) := not_lt.mpr (le_of_lt h01)
        have h21 : ¬(f 2 < f 1) := not_lt.mpr (le_of_lt h12)
        fin_cases u <;> fin_cases v <;> simp [f, h01, h10, h12, h21]
      · have h10 : ¬(f 0 < f 1) := not_lt.mpr (le_of_lt h01)
        have h21 : ¬(f 1 < f 2) := not_lt.mpr (le_of_lt h12)
        fin_cases u <;> fin_cases v <;> simp [f, h01, h10, h12, h21]
    have hhad_symm : ∀ a b : Bool, Gate.hadamardMatrix a b = Gate.hadamardMatrix b a := by
      intro a b; cases a <;> cases b <;> simp [Gate.hadamardMatrix]
    have hprod_edge : ∀ b : Fin 3 → Bool,
        (∏ e ∈ witnessParamGraphLikeZX.base.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2)) =
          Gate.hadamardMatrix (b 0) (b 1) * Gate.hadamardMatrix (b 1) (b 2) := by
      intro b
      rw [hedge, Finset.prod_pair he_ne]
      have h1 : Gate.hadamardMatrix (b e01.1) (b e01.2) = Gate.hadamardMatrix (b 0) (b 1) := by
        dsimp only [e01]; split_ifs
        · rfl
        · exact hhad_symm (b 1) (b 0)
      have h2 : Gate.hadamardMatrix (b e12.1) (b e12.2) = Gate.hadamardMatrix (b 1) (b 2) := by
        dsimp only [e12]; split_ifs
        · rfl
        · exact hhad_symm (b 2) (b 1)
      rw [h1, h2]
    have hhff : Gate.hadamardMatrix false false = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [Gate.hadamardMatrix]
    have hhft : Gate.hadamardMatrix false true = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [Gate.hadamardMatrix]
    have hhtf : Gate.hadamardMatrix true false = (Real.sqrt 2 : ℂ)⁻¹ := by
      simp [Gate.hadamardMatrix]
    have hsq2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      have : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      field_simp; rw [← this]; ring
    have hterm : ∀ b : Fin 3 → Bool,
        (if (∀ i : Fin 1, b (witnessParamGraphLikeZX.base.boundary (Sum.inl i)) = false) ∧
            (∀ o : Fin 1, b (witnessParamGraphLikeZX.base.boundary (Sum.inr o)) = false) then
          (∏ v : Fin 3,
            if b v then Complex.exp (Complex.I *
              ((if h : ∃ j : Fin 1, witnessParamGraphLikeZX.paramVertex j = v then
                  θ
                else witnessParamGraphLikeZX.base.phase v) : ℂ)) else 1) *
          (∏ e ∈ witnessParamGraphLikeZX.base.edgeSet, Gate.hadamardMatrix (b e.1) (b e.2))
         else 0) =
        if b = b0 then (1 / 2 : ℂ)
        else if b = b1 then (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
        else 0 := by
      intro b
      rw [hprod_edge b]
      by_cases hb : b = b0
      · subst hb
        simp only [Fin.prod_univ_three, b0, hhff, hsq2, Bool.false_eq_true, ↓reduceIte,
          forall_const, and_self, one_mul]
      · by_cases hb1' : b = b1
        · subst hb1'
          simp only [hb, Fin.prod_univ_three, b1, Fin.reduceEq, Bool.false_eq_true, ↓reduceIte,
            one_mul, mul_one, hhft, hhtf, hsq2]
          split_ifs with hok hex
          · ring
          · exact absurd ⟨(0 : Fin 1), rfl⟩ hex
          · exact absurd ⟨fun _ => rfl, fun _ => rfl⟩ hok
        · have hnok : ¬((∀ i : Fin 1, b (witnessParamGraphLikeZX.base.boundary (Sum.inl i)) =
                false) ∧
              (∀ o : Fin 1, b (witnessParamGraphLikeZX.base.boundary (Sum.inr o)) = false)) := by
            rintro ⟨h0, h2⟩
            have hb0' : b 0 = false := h0 0
            have hb2' : b 2 = false := h2 0
            cases h1 : b 1
            · exact hb (funext fun v => by fin_cases v <;> simp [b0, hb0', h1, hb2'])
            · exact hb1' (funext fun v => by fin_cases v <;> simp [b1, hb0', h1, hb2'])
          simp only [iff_false_intro hnok, iff_false_intro hb, iff_false_intro hb1', ↓reduceIte]
    trans (∑ b : Fin 3 → Bool,
      if b = b0 then (1 / 2 : ℂ)
      else if b = b1 then (1 / 2 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
      else 0)
    · exact Finset.sum_congr rfl fun b _ => hterm b
    rw [Finset.sum_eq_add b0 b1 hb01]
    · simp [hb01.symm]
    · rintro b _ ⟨hb0', hb1'⟩; simp [hb0', hb1']
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsub 0, hsub Real.pi] at h00
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I] at h00
  norm_num at h00

end Papers.arxiv_2102_01828

end
