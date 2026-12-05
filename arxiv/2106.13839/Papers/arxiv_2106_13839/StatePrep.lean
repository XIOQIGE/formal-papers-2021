module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Defs
public import Papers.arxiv_2106_13839.TwoLevelDecomp
public import Papers.arxiv_2106_13839.Gates
public import Papers.arxiv_2106_13839.Universality

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-particle state preparation and the `H₃⁺` molecular circuit

This module formalizes Section 4 ("State preparation") and the opening remark of Section 5
(`main.tex:378-437`) of Arrazola et al., *Universal quantum circuits for quantum chemistry*
(`arXiv:2106.13839`):

1. **Lexicographical ordering of fixed-weight basis strings** (`lexWeightKList`,
   `length_lexWeightKList`, `lexWeightKList_three_two`): explicit lexicographical enumeration
   `|x₁⟩, ..., |x_d⟩` of all `n`-bit strings of Hamming weight `k` (`d = n.choose k`), verifying
   the concrete `n = 3, k = 2` ordering `[011, 101, 110]` (`main.tex:385`).
2. **Real-entry `2 × 2` state-preparation unitary** (`statePrepUnitary2`,
   `statePrepUnitary2_paper_formula`): explicit `2 × 2` unitary with real `(0, 0)` entry
   `√(1 - |c|²)`, matching `main.tex:404-407`.
3. **Iterative `(d - 1)`-gate fixed-particle state preparation**
   (`statePrep_multiControlledExcitation`, `statePrep_controlledSingleExcitation`): constructs a
   circuit of exactly `d - 1` multi-controlled excitation gates preparing any normalized
   `ψ ∈ ℋ_k` from `|x₁⟩` (`main.tex:386-408`), together with its corollary over
   `controlledSingleExcitationGateSet` using dual-rail ancillas.
4. **Six-qubit `H₃⁺` minimal-basis ground-state circuit** (`h3PlusCircuit`,
   `h3PlusCircuit_prepares`, `h3Plus_uncontrolled_last_gate_amplitude`): explicit 3-gate circuit
   (two uncontrolled double excitations and one controlled single excitation) preparing
   `c₁|110000⟩ + c₂|001100⟩ + c₃|000011⟩ + c₄|100100⟩` from `|110000⟩` (`main.tex:412-424`), and
   proof that dropping the control on the final single-excitation gate produces a nonzero amplitude
   on `|011000⟩` whenever `c₂ ≠ 0` and `c₄ ≠ 0` (`main.tex:435-437`).

## Main definitions

* `Papers.arxiv_2106_13839.lexWeightKList`: lexicographical list of `n`-bit weight-`k` strings.
* `Papers.arxiv_2106_13839.statePrepUnitary2`: real-`a` `2 × 2` state-preparation unitary
  (`main.tex:404-407`).
* `Papers.arxiv_2106_13839.h3Ket110000`, `Papers.arxiv_2106_13839.h3Ket001100`,
  `Papers.arxiv_2106_13839.h3Ket000011`, `Papers.arxiv_2106_13839.h3Ket100100`,
  `Papers.arxiv_2106_13839.h3Ket011000`: six-qubit `H₃⁺` computational basis strings.
* `Papers.arxiv_2106_13839.h3PlusCircuit`: the 3-gate `H₃⁺` preparation circuit
  (`main.tex:418-424`, Fig. 8).

## Main results

* `Papers.arxiv_2106_13839.length_lexWeightKList`, `Papers.arxiv_2106_13839.mem_lexWeightKList`,
  `Papers.arxiv_2106_13839.lexWeightKList_three_two`.
* `Papers.arxiv_2106_13839.statePrep_multiControlledExcitation`: exact `(n.choose k - 1)`-gate
  preparation of any normalized `ψ ∈ ℋ_k` from `|x₁⟩`.
* `Papers.arxiv_2106_13839.statePrep_controlledSingleExcitation`: ancilla-assisted preparation
  over `controlledSingleExcitationGateSet`.
* `Papers.arxiv_2106_13839.h3PlusCircuit_prepares`,
  `Papers.arxiv_2106_13839.h3Plus_uncontrolled_last_gate_amplitude`.

## References

* J. M. Arrazola, O. Di Matteo, N. Quesada, S. Jahangiri, A. Delgado, and N. Killoran,
  *Universal quantum circuits for quantum chemistry*, Quantum **6**, 742 (2022),
  `arXiv:2106.13839`, Sections 4–5.
-/

public section

namespace Papers.arxiv_2106_13839

open scoped BigOperators
open Cslib.Quantum Finset Matrix

/-! ### Lexicographical ordering of weight-`k` bit strings (`main.tex:385`) -/

/-- Lexicographical enumeration of all `n`-bit strings of Hamming weight `k` (`false < true`,
comparing from index `0` to `n - 1`; `main.tex:385`). -/
def lexWeightKList : (n k : ℕ) → List (Fin n → Bool)
  | 0, 0 => [Fin.elim0]
  | 0, _ + 1 => []
  | n + 1, 0 => (lexWeightKList n 0).map (Fin.cons false)
  | n + 1, k + 1 =>
      (lexWeightKList n (k + 1)).map (Fin.cons false) ++
      (lexWeightKList n k).map (Fin.cons true)

/-- Strict lexicographical comparison on `Fin n → Bool` (`false < true`, big-endian from `0`). -/
def LexLt {n : ℕ} (x y : Fin n → Bool) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → x j = y j) ∧ x i = false ∧ y i = true

/-- Helper: Hamming weight of `Fin.cons b x`. -/
private theorem hammingWeight_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    hammingWeight (Fin.cons b x) = (if b then 1 else 0) + hammingWeight x := by
  rw [hammingWeight_eq_card, hammingWeight_eq_card, Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_succ]
  cases b <;> simp

/-- A bit string `x : Fin n → Bool` belongs to `lexWeightKList n k` iff `hammingWeight x = k`. -/
theorem mem_lexWeightKList {n k : ℕ} {x : Fin n → Bool} :
    x ∈ lexWeightKList n k ↔ hammingWeight x = k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hx
      simp [lexWeightKList, hammingWeight_eq_card]
    | succ k =>
      have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst hx
      simp [lexWeightKList, hammingWeight_eq_card]
  | succ n ih =>
    have hx_eq : x = Fin.cons (x 0) (fun i : Fin n ↦ x i.succ) := by
      funext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    cases k with
    | zero =>
      simp only [lexWeightKList, List.mem_map]
      constructor
      · rintro ⟨t, ht, rfl⟩
        rw [hammingWeight_cons, ih.mp ht]; rfl
      · intro hw
        rw [hx_eq, hammingWeight_cons] at hw
        cases h0 : x 0
        · refine ⟨fun i ↦ x i.succ, ih.mpr (by simpa [h0] using hw), ?_⟩
          rw [← h0]; exact hx_eq.symm
        · simp [h0] at hw
    | succ k =>
      simp only [lexWeightKList, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · rw [hammingWeight_cons, ih.mp ht]; simp
        · rw [hammingWeight_cons, ih.mp ht]; simp [add_comm]
      · intro hw
        rw [hx_eq, hammingWeight_cons] at hw
        cases h0 : x 0
        · left
          refine ⟨fun i ↦ x i.succ, ih.mpr (by simpa [h0] using hw), ?_⟩
          rw [← h0]; exact hx_eq.symm
        · right
          refine ⟨fun i ↦ x i.succ, ih.mpr (by simp [h0] at hw; omega), ?_⟩
          rw [← h0]; exact hx_eq.symm

/-- `lexWeightKList n k` has no duplicate strings. -/
theorem nodup_lexWeightKList (n k : ℕ) : (lexWeightKList n k).Nodup := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [lexWeightKList]
  | succ n ih =>
    have hinj (b : Bool) :
        Function.Injective (fun x : Fin n → Bool ↦ Fin.cons (α := fun _ ↦ Bool) b x) := by
      intro x y h
      funext i
      simpa using congrFun h i.succ
    cases k with
    | zero =>
      exact (ih 0).map (hinj false)
    | succ k =>
      rw [lexWeightKList, List.nodup_append]
      refine ⟨(ih (k + 1)).map (hinj false), (ih k).map (hinj true), ?_⟩
      intro x hx y hy heq
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      have h0 := congrFun heq 0
      simp at h0

/-- The length of `lexWeightKList n k` equals `n.choose k` (`main.tex:382-385`). -/
theorem length_lexWeightKList (n k : ℕ) : (lexWeightKList n k).length = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [lexWeightKList]
  | succ n ih =>
    cases k with
    | zero =>
      simp [lexWeightKList, ih 0]
    | succ k =>
      simp [lexWeightKList, ih (k + 1), ih k, Nat.choose_succ_succ, add_comm]

/-- `lexWeightKList n k` is strictly sorted in lexicographical order `LexLt`. -/
theorem pairwise_lexLt_lexWeightKList (n k : ℕ) : (lexWeightKList n k).Pairwise LexLt := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [lexWeightKList]
  | succ n ih =>
    have hstep (b : Bool) (m : ℕ) :
        ((lexWeightKList n m).map (Fin.cons (α := fun _ ↦ Bool) b)).Pairwise LexLt := by
      rw [List.pairwise_map]
      refine (ih m).imp fun h ↦ ?_
      obtain ⟨i, hprev, hxi, hyi⟩ := h
      refine ⟨i.succ, fun j hj ↦ ?_, by simpa using hxi, by simpa using hyi⟩
      revert hj
      refine Fin.cases (fun _ ↦ rfl) (fun j' hj ↦ hprev j' (Fin.succ_lt_succ_iff.mp hj)) j
    cases k with
    | zero => exact hstep false 0
    | succ k =>
      rw [lexWeightKList, List.pairwise_append]
      refine ⟨hstep false (k + 1), hstep true k, ?_⟩
      intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), rfl, rfl⟩

/-- Concrete paper example (`main.tex:385`): for `n = 3, k = 2`, the lexicographical ordering is
`|x₁⟩ = |011⟩`, `|x₂⟩ = |101⟩`, `|x₃⟩ = |110⟩`. -/
theorem lexWeightKList_three_two :
    lexWeightKList 3 2 =
      [![false, true, true], ![true, false, true], ![true, true, false]] := by
  have h0 : Fin.cons (α := fun _ ↦ Bool) false
      (Fin.cons (α := fun _ ↦ Bool) true
        (Fin.cons (α := fun _ ↦ Bool) true Fin.elim0)) = ![false, true, true] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h1 : Fin.cons (α := fun _ ↦ Bool) true
      (Fin.cons (α := fun _ ↦ Bool) false
        (Fin.cons (α := fun _ ↦ Bool) true Fin.elim0)) = ![true, false, true] :=
    funext fun i ↦ by fin_cases i <;> rfl
  have h2 : Fin.cons (α := fun _ ↦ Bool) true
      (Fin.cons (α := fun _ ↦ Bool) true
        (Fin.cons (α := fun _ ↦ Bool) false Fin.elim0)) = ![true, true, false] :=
    funext fun i ↦ by fin_cases i <;> rfl
  simp only [lexWeightKList, List.map_cons, List.map_nil, List.nil_append, List.cons_append]
  rw [h0, h1, h2]

/-! ### Elementary `2 × 2` state-preparation unitaries (`main.tex:403-407`) -/

/-- A `2 × 2` unitary matrix whose first column is `(a, b)ᵀ` for any `a, b : ℂ` with
`‖a‖² + ‖b‖² = 1`: `[[a, -star b], [b, star a]]`. -/
noncomputable def colUnitary2 (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun p q ↦
    match p, q with
    | false, false => a
    | false, true => -star b
    | true, false => b
    | true, true => star a, by
    have h1 : a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 := by
      have hc : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.mul_conj'] at hc
      simpa [mul_comm] using hc
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    cases p <;> cases q <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
    · linear_combination h1
    · ring
    · ring
    · linear_combination h1⟩

/-- Entries of `colUnitary2 a b h`. -/
theorem colUnitary2_apply (a b : ℂ) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (p q : Bool) :
    (colUnitary2 a b h : Matrix Bool Bool ℂ) p q =
      match p, q with
      | false, false => a
      | false, true => -star b
      | true, false => b
      | true, true => star a := by
  rfl

/-- Explicit real-`a` `2 × 2` state-preparation unitary (`main.tex:404-407`): for any `c : ℂ` with
`‖c‖ ≤ 1`, `[[√(1 - ‖c‖²), star c], [c, -√(1 - ‖c‖²)]]` is unitary with real `(0, 0)` entry
`√(1 - ‖c‖²)` and maps `(1, 0)ᵀ` to `(√(1 - ‖c‖²), c)ᵀ`. -/
noncomputable def statePrepUnitary2 (c : ℂ) (hc : ‖c‖ ≤ 1) : unitaryGroup Bool ℂ :=
  let r : ℝ := Real.sqrt (1 - ‖c‖ ^ 2)
  ⟨Matrix.of fun p q ↦
    match p, q with
    | false, false => (r : ℂ)
    | false, true => star c
    | true, false => c
    | true, true => -(r : ℂ), by
    have hnn : 0 ≤ 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
    have hr2 : (r : ℂ) * (r : ℂ) + c * (starRingEnd ℂ) c = 1 := by
      have hreal : r * r + ‖c‖ ^ 2 = 1 := by rw [Real.mul_self_sqrt hnn]; ring
      have hc' : ((r * r + ‖c‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [hreal]; simp
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj'] at hc'
      simpa [mul_comm] using hc'
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    cases p <;> cases q <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, map_neg, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
    · linear_combination hr2
    · ring
    · ring
    · linear_combination hr2⟩

/-- Entries of `statePrepUnitary2 c hc`. -/
theorem statePrepUnitary2_apply (c : ℂ) (hc : ‖c‖ ≤ 1) (p q : Bool) :
    (statePrepUnitary2 c hc : Matrix Bool Bool ℂ) p q =
      match p, q with
      | false, false => (Real.sqrt (1 - ‖c‖ ^ 2) : ℂ)
      | false, true => star c
      | true, false => c
      | true, true => -(Real.sqrt (1 - ‖c‖ ^ 2) : ℂ) := by
  rfl

/-- Verification of the explicit real-`a` unitary formula of `main.tex:404-407`: for `‖c‖ < 1`,
setting `a = √(1 - ‖c‖²)`, `c' = star c`, `d = -√(1 - ‖c'‖²)`, and
`b* = c' √(1 - ‖c'‖²) / a` matches `statePrepUnitary2 c (le_of_lt hc)`. -/
theorem statePrepUnitary2_paper_formula (c : ℂ) (hc : ‖c‖ < 1) :
    let U := (statePrepUnitary2 c (le_of_lt hc) : Matrix Bool Bool ℂ)
    let a := U false false
    let c' := U false true
    let b := U true false
    let d := U true true
    a = (Real.sqrt (1 - ‖c'‖ ^ 2) : ℂ) ∧
    d = -(Real.sqrt (1 - ‖c'‖ ^ 2) : ℂ) ∧
    star b = c' * (Real.sqrt (1 - ‖c'‖ ^ 2) : ℂ) / a := by
  have hnorm : ‖star c‖ = ‖c‖ := by simp
  have hpos : 0 < 1 - ‖c‖ ^ 2 := by nlinarith [norm_nonneg c]
  have hr_ne : (Real.sqrt (1 - ‖c‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr hpos))
  refine ⟨by simp [statePrepUnitary2_apply], by simp [statePrepUnitary2_apply], ?_⟩
  simp only [statePrepUnitary2_apply, hnorm]
  rw [mul_div_cancel_right₀ _ hr_ne]

/-! ### Iterative `(d - 1)`-gate fixed-particle state preparation (`main.tex:386-408`) -/

/-- Auxiliary iterative step for Section 4 (`main.tex:391-403`): given a reference state `x₁` and a
list `l` of distinct weight-`k` strings not containing `x₁`, prepares `r • |x₁⟩ + ∑_{y ∈ l} c y |y⟩`
from `|x₁⟩` using exactly `l.length` multi-controlled excitation gates, where `r ≥ 0` satisfies
`r² + ∑_{y ∈ l} ‖c y‖² = 1`. -/
private theorem statePrep_prefix_aux {n k : ℕ} (x₁ : Fin n → Bool) (hx₁ : hammingWeight x₁ = k)
    (c : (Fin n → Bool) → ℂ) :
    ∀ (l : List (Fin n → Bool)),
      l.Nodup →
      x₁ ∉ l →
      (∀ y ∈ l, hammingWeight y = k) →
      (∑ y ∈ l.toFinset, ‖c y‖ ^ 2) ≤ 1 →
      ∃ C : Circuit n,
        C.length = l.length ∧
        C.IsOver multiControlledExcitationGateSet ∧
        Circuit.eval C (ket x₁) =
          (Real.sqrt (1 - ∑ y ∈ l.toFinset, ‖c y‖ ^ 2) : ℂ) • ket x₁ +
            ∑ y ∈ l.toFinset, c y • ket y := by
  intro l
  induction l with
  | nil =>
    intro _ _ _ _
    refine ⟨[], rfl, by intro g hg; simp at hg, ?_⟩
    simp [Circuit.eval]
  | cons y l ih =>
    intro hnodup hx₁_not hw hsum_le
    rw [List.nodup_cons] at hnodup
    obtain ⟨hy_not_l, hl_nodup⟩ := hnodup
    have hx₁_ne_y : x₁ ≠ y := fun h ↦ hx₁_not (by simp [h])
    have hx₁_not_l : x₁ ∉ l := fun h ↦ hx₁_not (List.mem_cons_of_mem _ h)
    have hwy : hammingWeight y = k := hw y (List.mem_cons_self ..)
    have hwl : ∀ z ∈ l, hammingWeight z = k := fun z hz ↦ hw z (List.mem_cons_of_mem _ hz)
    have hfinset : (y :: l).toFinset = insert y l.toFinset := List.toFinset_cons
    have hy_not_fs : y ∉ l.toFinset := by simpa using hy_not_l
    have hsum_eq : ∑ z ∈ (y :: l).toFinset, ‖c z‖ ^ 2 =
        ‖c y‖ ^ 2 + ∑ z ∈ l.toFinset, ‖c z‖ ^ 2 := by
      rw [hfinset, Finset.sum_insert hy_not_fs]
    have hsum_l_le : ∑ z ∈ l.toFinset, ‖c z‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖c y‖, hsum_eq, hsum_le]
    obtain ⟨C_l, hlen_l, hov_l, heval_l⟩ := ih hl_nodup hx₁_not_l hwl hsum_l_le
    let r_prev : ℝ := Real.sqrt (1 - ∑ z ∈ l.toFinset, ‖c z‖ ^ 2)
    let r_next : ℝ := Real.sqrt (1 - ∑ z ∈ (y :: l).toFinset, ‖c z‖ ^ 2)
    have hr_prev_nn : 0 ≤ r_prev := Real.sqrt_nonneg _
    have hr_prev_sq : r_prev ^ 2 = 1 - ∑ z ∈ l.toFinset, ‖c z‖ ^ 2 :=
      Real.sq_sqrt (by linarith)
    have hU_exists : ∃ U : unitaryGroup Bool ℂ,
        (r_prev : ℂ) * U.1 false false = (r_next : ℂ) ∧
        (r_prev : ℂ) * U.1 true false = c y := by
      by_cases hr0 : r_prev = 0
      · have hcy0 : c y = 0 := by
          have h1 : ‖c y‖ ^ 2 ≤ r_prev ^ 2 := by linarith [hsum_eq, hsum_le, hr_prev_sq]
          rw [hr0] at h1
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖c y‖]))
        have hrn0 : r_next = 0 := by
          have h0 : 1 - ∑ z ∈ (y :: l).toFinset, ‖c z‖ ^ 2 = 0 := by
            rw [hsum_eq, hcy0, norm_zero, zero_pow two_ne_zero, zero_add]
            have : r_prev ^ 2 = 0 := by rw [hr0]; ring
            linarith
          change Real.sqrt (1 - ∑ z ∈ (y :: l).toFinset, ‖c z‖ ^ 2) = 0
          rw [h0, Real.sqrt_zero]
        exact ⟨1, by simp [hr0, hrn0], by simp [hr0, hcy0]⟩
      · have hr_pos : 0 < r_prev := lt_of_le_of_ne hr_prev_nn (Ne.symm hr0)
        have hcy_le : ‖c y‖ ≤ r_prev := by
          have hsq : ‖c y‖ ^ 2 ≤ r_prev ^ 2 := by linarith [hsum_eq, hsum_le, hr_prev_sq]
          nlinarith [norm_nonneg (c y)]
        let c' : ℂ := c y / (r_prev : ℂ)
        have hc'_le : ‖c'‖ ≤ 1 := by
          simp only [c', norm_div, Complex.norm_real, Real.norm_of_nonneg hr_prev_nn]
          exact (div_le_one hr_pos).mpr hcy_le
        refine ⟨statePrepUnitary2 c' hc'_le, ?_, ?_⟩
        · simp only [statePrepUnitary2_apply]
          have hnorm_c' : ‖c'‖ ^ 2 = ‖c y‖ ^ 2 / r_prev ^ 2 := by
            simp only [c', norm_div, Complex.norm_real, Real.norm_of_nonneg hr_prev_nn, div_pow]
          have hnn_in : 0 ≤ 1 - ‖c'‖ ^ 2 := by nlinarith [norm_nonneg c', hc'_le]
          have hr_sq_ne : r_prev ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hr_pos)
          have hlhs : (r_prev * Real.sqrt (1 - ‖c'‖ ^ 2)) ^ 2 =
              1 - ∑ z ∈ (y :: l).toFinset, ‖c z‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hnn_in, hnorm_c', mul_sub, mul_one,
              mul_div_cancel₀ _ hr_sq_ne, hr_prev_sq, hsum_eq]
            ring
          have h1 : r_prev * Real.sqrt (1 - ‖c'‖ ^ 2) = r_next :=
            ((Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity)).mpr hlhs.symm).symm
          exact_mod_cast h1
        · simp only [statePrepUnitary2_apply, c']
          exact mul_div_cancel₀ (c y) (Complex.ofReal_ne_zero.mpr hr0)
    obtain ⟨U, hU00, hU10⟩ := hU_exists
    obtain ⟨m, ℓ, hℓ, ctrlVals, A, _, _, hplace⟩ :=
      twoLevelUnitary_eq_place_multiControlledExcitation hx₁_ne_y (hx₁.trans hwy.symm) U
    let g : PlacedGate n := ⟨m + 2 * ℓ, multiControlledExcitationGate m ℓ hℓ ctrlVals U, A⟩
    refine ⟨C_l ++ [g], by simp [hlen_l], circuit_isOver_append hov_l ?_, ?_⟩
    · intro g' hg'
      have heq : g' = g := List.mem_singleton.mp hg'
      subst heq
      exact mem_multiControlledExcitationGateSet.mpr ⟨m, ℓ, hℓ, ctrlVals, U, rfl⟩
    · have heval_app : Circuit.eval (C_l ++ [g]) (ket x₁) =
          unitaryEquiv (twoLevelUnitary x₁ y hx₁_ne_y U) (Circuit.eval C_l (ket x₁)) := by
        rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        change unitaryEquiv g.matrix (Circuit.eval C_l (ket x₁)) = _
        rw [show g.matrix = twoLevelUnitary x₁ y hx₁_ne_y U from hplace]
      rw [heval_app, heval_l, map_add, map_smul, map_sum,
        twoLevelUnitary_eval_ket_left x₁ y hx₁_ne_y U, smul_add, smul_smul, smul_smul,
        hU00, hU10]
      have hsum_unchanged :
          ∑ z ∈ l.toFinset, unitaryEquiv (twoLevelUnitary x₁ y hx₁_ne_y U) (c z • ket z) =
          ∑ z ∈ l.toFinset, c z • ket z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzl : z ∈ l := List.mem_toFinset.mp hz
        have hzx₁ : z ≠ x₁ := fun h ↦ hx₁_not_l (h ▸ hzl)
        have hzy : z ≠ y := fun h ↦ hy_not_l (h ▸ hzl)
        rw [map_smul, twoLevelUnitary_eval_ket_other x₁ y hx₁_ne_y U hzx₁ hzy]
      rw [hsum_unchanged, add_assoc]
      congr 1
      rw [hfinset, Finset.sum_insert hy_not_fs]

/-- **Section 4 fixed-particle state preparation (`main.tex:386-408`)**: for `1 ≤ k ≤ n - 1`,
letting `x₁` be the first string in the lexicographical ordering `lexWeightKList n k`, any
normalized `k`-particle state `ψ ∈ particleSubspace n k` (`‖ψ‖ = 1`) is prepared exactly from
`|x₁⟩` by a circuit of `n.choose k - 1` multi-controlled excitation gates. -/
theorem statePrep_multiControlledExcitation {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (ψ : Qubits n) (hψ_mem : ψ ∈ particleSubspace n k) (hψ_norm : ‖ψ‖ = 1) :
    let xs := lexWeightKList n k
    have hpos : 0 < xs.length := by
      rw [length_lexWeightKList]
      exact Nat.choose_pos (by omega)
    let x₁ : Fin n → Bool := xs[0]
    ∃ C : Circuit n,
      C.length = n.choose k - 1 ∧
      C.IsOver multiControlledExcitationGateSet ∧
      Circuit.eval C (ket x₁) = ψ := by
  intro xs hpos x₁
  have hlen_ge2 : 2 ≤ xs.length := by
    rw [length_lexWeightKList, ← card_hammingWeight_eq]
    have hcard : 2 ≤ Fintype.card {x : Fin n → Bool // hammingWeight x = k} := by
      rw [card_hammingWeight_eq]
      have h1 : 1 < n := by omega
      have h2 : n.choose 1 = n := Nat.choose_one_right n
      -- Wait: `xs.toFinset.card = xs.length`, and `two_le` follows from `x₁` and `x₂`.
      have hsub : ({fun i : Fin n ↦ decide (i.val < k),
          fun i : Fin n ↦ decide (i.val < k - 1 ∨ i.val = k)} : Finset (Fin n → Bool)) ⊆
          xs.toFinset := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rw [List.mem_toFinset, mem_lexWeightKList]
        rcases hz with rfl | rfl
        · rw [hammingWeight_eq_card]
          have hbij : #{i : Fin n | decide (i.val < k) = true} = (univ : Finset (Fin k)).card := by
            refine Finset.card_bij (fun i hi ↦ ⟨i.val, by simpa using (mem_filter.mp hi).2⟩)
              ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro _ _ _ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j _; exact ⟨⟨j.val, by omega⟩, by simp [j.isLt], Fin.ext rfl⟩
          simpa using hbij
        · rw [hammingWeight_eq_card]
          have hbij : #{i : Fin n | decide (i.val < k - 1 ∨ i.val = k) = true} =
              (univ : Finset (Fin k)).card := by
            refine Finset.card_bij
              (fun i _ ↦ if hlt : i.val < k - 1 then ⟨i.val, by omega⟩ else ⟨k - 1, by omega⟩)
              ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro i₁ hi₁ i₂ hi₂ h
              have h1 : i₁.val < k - 1 ∨ i₁.val = k := by simpa using (mem_filter.mp hi₁).2
              have h2 : i₂.val < k - 1 ∨ i₂.val = k := by simpa using (mem_filter.mp hi₂).2
              split_ifs at h with hlt1 hlt2 hlt2
              · exact Fin.ext (by simpa using congrArg Fin.val h)
              · have := congrArg Fin.val h; simp at this; omega
              · have := congrArg Fin.val h; simp at this; omega
              · exact Fin.ext ((h1.resolve_left hlt1).trans (h2.resolve_left hlt2).symm)
            · intro j _
              by_cases hj : j.val < k - 1
              · exact ⟨⟨j.val, by omega⟩, by simp [hj], by simp [hj]⟩
              · have hjeq : j.val = k - 1 := by omega
                have hnot : ¬ (k < k - 1) := by omega
                exact ⟨⟨k, by omega⟩, by simp, by simp [hnot, Fin.ext_iff, hjeq]⟩
          simpa using hbij
      have hne : (fun i : Fin n ↦ decide (i.val < k)) ≠
          (fun i : Fin n ↦ decide (i.val < k - 1 ∨ i.val = k)) := by
        intro h
        have := congrFun h ⟨k, by omega⟩
        simp at this
      have hc := Finset.card_le_card hsub
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup (nodup_lexWeightKList n k),
        length_lexWeightKList] at hc
      exact hc
    exact hcard
  -- Decompose `xs = x₁ :: (mid ++ [xLast])`.
  cases hxs_eq : xs with
  | nil => simp [hxs_eq] at hpos
  | cons x0 tail =>
    have hx₁_eq : x₁ = x0 := by simp [x₁, hxs_eq]
    have htail_ne : tail ≠ [] := by
      intro ht; rw [hxs_eq, ht] at hlen_ge2; simp at hlen_ge2
    have hsplit_tail : tail = tail.dropLast ++ [tail.getLast htail_ne] :=
      (List.dropLast_append_getLast htail_ne).symm
    let mid : List (Fin n → Bool) := tail.dropLast
    let xLast : Fin n → Bool := tail.getLast htail_ne
    have hnodup : (x0 :: (mid ++ [xLast])).Nodup := by
      rw [← hsplit_tail, ← hxs_eq]; exact nodup_lexWeightKList n k
    rw [List.nodup_cons] at hnodup
    obtain ⟨hx0_not_tail, htail_nodup⟩ := hnodup
    rw [List.nodup_append] at htail_nodup
    obtain ⟨hmid_nodup, _, hmid_disj⟩ := htail_nodup
    have hx0_not_mid : x0 ∉ mid := fun h ↦ hx0_not_tail (List.mem_append_left _ h)
    have hx0_ne_last : x0 ≠ xLast := fun h ↦ hx0_not_tail (by simp [h])
    have hxLast_not_mid : xLast ∉ mid :=
      fun h ↦ hmid_disj xLast h xLast (List.mem_singleton_self _) rfl
    have hmem_all : ∀ z : Fin n → Bool, z ∈ x0 :: (mid ++ [xLast]) ↔ hammingWeight z = k := by
      intro z
      rw [← hsplit_tail, ← hxs_eq]
      exact mem_lexWeightKList
    have hwx0 : hammingWeight x0 = k := (hmem_all x0).mp (List.mem_cons_self ..)
    have hwxLast : hammingWeight xLast = k := (hmem_all xLast).mp (by simp)
    have hwmid : ∀ z ∈ mid, hammingWeight z = k :=
      fun z hz ↦ (hmem_all z).mp (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
    -- Total norm sum over `x0 :: (mid ++ [xLast])` equals `1`.
    have hψ_zero : ∀ z : Fin n → Bool, hammingWeight z ≠ k → ψ.ofLp z = 0 :=
      mem_particleSubspace_iff.mp hψ_mem
    have hnorm_tot :
        ‖ψ.ofLp x0‖ ^ 2 + ‖ψ.ofLp xLast‖ ^ 2 + ∑ z ∈ mid.toFinset, ‖ψ.ofLp z‖ ^ 2 = 1 := by
      have hsq : ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, hψ_norm, one_pow]
      have hsub : ∑ z ∈ (x0 :: (mid ++ [xLast])).toFinset, ‖ψ.ofLp z‖ ^ 2 =
          ∑ z : Fin n → Bool, ‖ψ.ofLp z‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
        have hne : hammingWeight z ≠ k := fun hw ↦ hz (List.mem_toFinset.mpr ((hmem_all z).mpr hw))
        simp [hψ_zero z hne]
      rw [← hsq, ← hsub]
      have hto : (x0 :: (mid ++ [xLast])).toFinset = insert x0 (insert xLast mid.toFinset) := by
        ext z; simp
      rw [hto, Finset.sum_insert (by simp [hx0_ne_last, hx0_not_mid]),
        Finset.sum_insert (by simpa using hxLast_not_mid)]
      ring
    have hsum_mid_le : ∑ z ∈ mid.toFinset, ‖ψ.ofLp z‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖ψ.ofLp x0‖, sq_nonneg ‖ψ.ofLp xLast‖, hnorm_tot]
    obtain ⟨C_mid, hlen_mid, hov_mid, heval_mid⟩ :=
      statePrep_prefix_aux x0 hwx0 ψ.ofLp mid hmid_nodup hx0_not_mid hwmid hsum_mid_le
    let r_mid : ℝ := Real.sqrt (1 - ∑ z ∈ mid.toFinset, ‖ψ.ofLp z‖ ^ 2)
    have hr_mid_nn : 0 ≤ r_mid := Real.sqrt_nonneg _
    have hr_mid_sq : r_mid ^ 2 = ‖ψ.ofLp x0‖ ^ 2 + ‖ψ.ofLp xLast‖ ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linarith
    have hUlast_exists : ∃ U : unitaryGroup Bool ℂ,
        (r_mid : ℂ) * U.1 false false = ψ.ofLp x0 ∧
        (r_mid : ℂ) * U.1 true false = ψ.ofLp xLast := by
      by_cases hr0 : r_mid = 0
      · have hx0_0 : ψ.ofLp x0 = 0 := by
          have : ‖ψ.ofLp x0‖ ^ 2 = 0 := by
            nlinarith [sq_nonneg ‖ψ.ofLp x0‖, sq_nonneg ‖ψ.ofLp xLast‖, hr_mid_sq, hr0]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        have hxl_0 : ψ.ofLp xLast = 0 := by
          have : ‖ψ.ofLp xLast‖ ^ 2 = 0 := by
            nlinarith [sq_nonneg ‖ψ.ofLp x0‖, sq_nonneg ‖ψ.ofLp xLast‖, hr_mid_sq, hr0]
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
        exact ⟨1, by simp [hr0, hx0_0], by simp [hr0, hxl_0]⟩
      · have hr_pos : 0 < r_mid := lt_of_le_of_ne hr_mid_nn (Ne.symm hr0)
        have hr_ne : (r_mid : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0
        let a' : ℂ := ψ.ofLp x0 / (r_mid : ℂ)
        let b' : ℂ := ψ.ofLp xLast / (r_mid : ℂ)
        have hab : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1 := by
          simp only [a', b', norm_div, Complex.norm_real, Real.norm_of_nonneg hr_mid_nn, div_pow]
          rw [← add_div, ← hr_mid_sq, div_self (pow_ne_zero 2 (ne_of_gt hr_pos))]
        refine ⟨colUnitary2 a' b' hab, ?_, ?_⟩
        · simp only [colUnitary2_apply, a']; exact mul_div_cancel₀ _ hr_ne
        · simp only [colUnitary2_apply, b']; exact mul_div_cancel₀ _ hr_ne
    obtain ⟨Ulast, hU00, hU10⟩ := hUlast_exists
    obtain ⟨m, ℓ, hℓ, ctrlVals, A, _, _, hplace⟩ :=
      twoLevelUnitary_eq_place_multiControlledExcitation hx0_ne_last (hwx0.trans hwxLast.symm) Ulast
    let gLast : PlacedGate n := ⟨m + 2 * ℓ, multiControlledExcitationGate m ℓ hℓ ctrlVals Ulast, A⟩
    have hlen_final : (C_mid ++ [gLast]).length = n.choose k - 1 := by
      have hlen_xs : xs.length = n.choose k := length_lexWeightKList n k
      have h1 : xs.length = mid.length + 2 := by
        rw [hxs_eq, hsplit_tail]
        simp [mid]
      simp only [List.length_append, List.length_singleton, hlen_mid]
      omega
    refine ⟨C_mid ++ [gLast], hlen_final, circuit_isOver_append hov_mid ?_, ?_⟩
    · intro g hg
      have heq : g = gLast := List.mem_singleton.mp hg
      subst heq
      exact mem_multiControlledExcitationGateSet.mpr ⟨m, ℓ, hℓ, ctrlVals, Ulast, rfl⟩
    · rw [hx₁_eq]
      have heval_app : Circuit.eval (C_mid ++ [gLast]) (ket x0) =
          unitaryEquiv (twoLevelUnitary x0 xLast hx0_ne_last Ulast)
            (Circuit.eval C_mid (ket x0)) := by
        rw [Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
        change unitaryEquiv gLast.matrix (Circuit.eval C_mid (ket x0)) = _
        rw [show gLast.matrix = twoLevelUnitary x0 xLast hx0_ne_last Ulast from hplace]
      rw [heval_app, heval_mid, map_add, map_smul, map_sum,
        twoLevelUnitary_eval_ket_left x0 xLast hx0_ne_last Ulast, smul_add, smul_smul, smul_smul,
        hU00, hU10]
      have hsum_unchanged :
          ∑ z ∈ mid.toFinset,
            unitaryEquiv (twoLevelUnitary x0 xLast hx0_ne_last Ulast) (ψ.ofLp z • ket z) =
          ∑ z ∈ mid.toFinset, ψ.ofLp z • ket z := by
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzm : z ∈ mid := List.mem_toFinset.mp hz
        have hzx0 : z ≠ x0 := fun h ↦ hx0_not_mid (h ▸ hzm)
        have hzxl : z ≠ xLast := fun h ↦ hxLast_not_mid (h ▸ hzm)
        rw [map_smul, twoLevelUnitary_eval_ket_other x0 xLast hx0_ne_last Ulast hzx0 hzxl]
      rw [hsum_unchanged]
      -- Assemble `ψ = ∑ z, ψ.ofLp z • ket z`.
      conv_rhs => rw [← sum_smul_ket ψ]
      have hsub : ∑ z ∈ (x0 :: (mid ++ [xLast])).toFinset, ψ.ofLp z • ket z =
          ∑ z : Fin n → Bool, ψ.ofLp z • ket z := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
        have hne : hammingWeight z ≠ k := fun hw ↦ hz (List.mem_toFinset.mpr ((hmem_all z).mpr hw))
        simp [hψ_zero z hne]
      rw [← hsub]
      have hto : (x0 :: (mid ++ [xLast])).toFinset = insert x0 (insert xLast mid.toFinset) := by
        ext z; simp
      rw [hto, Finset.sum_insert (by simp [hx0_ne_last, hx0_not_mid]),
        Finset.sum_insert (by simpa using hxLast_not_mid)]
      abel

/-- **Corollary — Fixed-particle state preparation over controlled single-excitation gates**
(Section 4, `main.tex:380-408`): for `1 ≤ k ≤ n - 1`, any normalized `k`-particle state
`ψ ∈ ℋ_k` is prepared from `|x₁⟩ ⊗ |01⟩^{⊗ a}` by a circuit over `controlledSingleExcitationGateSet`
returning all dual-rail ancillas cleanly to `|01⟩^{⊗ a}`. -/
theorem statePrep_controlledSingleExcitation {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k + 1 ≤ n)
    (ψ : Qubits n) (hψ_mem : ψ ∈ particleSubspace n k) (hψ_norm : ‖ψ‖ = 1) :
    let xs := lexWeightKList n k
    have hpos : 0 < xs.length := by
      rw [length_lexWeightKList]
      exact Nat.choose_pos (by omega)
    let x₁ : Fin n → Bool := xs[0]
    let a : ℕ := max (n - 2) 1
    ∃ C : Circuit (n + 2 * a),
      C.IsOver controlledSingleExcitationGateSet ∧
      Circuit.eval C (embedWithAncilla (dualRailZero a) (ket x₁)) =
        embedWithAncilla (dualRailZero a) ψ := by
  intro xs hpos x₁ a
  obtain ⟨C₀, _, hC₀_ov, hC₀_eval⟩ :=
    statePrep_multiControlledExcitation hk1 hkn ψ hψ_mem hψ_norm
  have hpc : IsParticleConserving (Circuit.matrix C₀) := by
    refine isParticleConserving_circuit C₀ fun g hg ↦ ?_
    obtain ⟨m, ℓ, hℓ, ctrlVals, U, hgeq⟩ := mem_multiControlledExcitationGateSet.mp (hC₀_ov g hg)
    cases g with
    | mk ar gate wires =>
      simp only [Sigma.mk.injEq] at hgeq
      obtain ⟨rfl, hgate⟩ := hgeq
      have hgate' : gate = multiControlledExcitationGate m ℓ hℓ ctrlVals U := eq_of_heq hgate
      rw [hgate', multiControlledExcitationGate_eq]
      exact isParticleConserving_multiControlledGate ctrlVals
        (isParticleConserving_excitationGate ℓ hℓ U)
  let V : unitaryGroup {x : Fin n → Bool // hammingWeight x = k} ℂ :=
    restrictSector (Circuit.matrix C₀) hpc k
  obtain ⟨C, hCov, hCimpl⟩ := controlledSingleExcitation_universal_fixedParticle hk1 hkn V
  refine ⟨C, hCov, ?_⟩
  rw [hCimpl.apply (ket x₁)]
  congr 1
  have hx₁_w : hammingWeight x₁ = k := (mem_lexWeightKList).mp (List.getElem_mem hpos)
  rw [← hC₀_eval]
  ext y
  change (unitaryEquiv (liftSector V) (ket x₁)).ofLp y = (Circuit.eval C₀ (ket x₁)).ofLp y
  simp only [Circuit.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [liftSector_apply]
  by_cases hy : hammingWeight y = k
  · simp [hy, hx₁_w, V, restrictSector_apply]
  · simp only [hy, ↓reduceDIte]
    have hne : y ≠ x₁ := fun h ↦ hy (h ▸ hx₁_w)
    rw [ite_eq_right hne]
    exact ((isParticleConserving_iff_entries _).mp hpc y x₁ (by rw [hx₁_w]; exact hy)).symm

/-! ### Concrete six-qubit `H₃⁺` state preparation circuit (`main.tex:412-437`, Fig. 8) -/

/-- Basis state `|110000⟩` in the six-qubit `H₃⁺` minimal-basis subspace (`main.tex:414`). -/
@[expose] def h3Ket110000 : Fin 6 → Bool := ![true, true, false, false, false, false]

/-- Basis state `|001100⟩` in the six-qubit `H₃⁺` minimal-basis subspace (`main.tex:414`). -/
@[expose] def h3Ket001100 : Fin 6 → Bool := ![false, false, true, true, false, false]

/-- Basis state `|000011⟩` in the six-qubit `H₃⁺` minimal-basis subspace (`main.tex:414`). -/
@[expose] def h3Ket000011 : Fin 6 → Bool := ![false, false, false, false, true, true]

/-- Basis state `|100100⟩` in the six-qubit `H₃⁺` minimal-basis subspace (`main.tex:414, 418`). -/
@[expose] def h3Ket100100 : Fin 6 → Bool := ![true, false, false, true, false, false]

/-- Basis state `|011000⟩` generated if the control on the final single-excitation gate is dropped
(`main.tex:435-437`). -/
@[expose] def h3Ket011000 : Fin 6 → Bool := ![false, true, true, false, false, false]

private def h3Emb1234 : Fin 4 ↪ Fin 6 :=
  ⟨![0, 1, 2, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

private def h3Emb3456 : Fin 4 ↪ Fin 6 :=
  ⟨![2, 3, 4, 5], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

private def h3EmbCtrl013 : Fin 3 ↪ Fin 6 :=
  ⟨![0, 1, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

private def h3EmbUnc13 : Fin 2 ↪ Fin 6 :=
  ⟨![1, 3], by intro i j h; fin_cases i <;> fin_cases j <;> simp at h ⊢⟩

/-- Helper constructing a `2 × 2` unitary whose second (`true`) column is `(u, v)ᵀ` for
`‖u‖² + ‖v‖² = 1`: `[[star v, u], [-star u, v]]`. -/
private noncomputable def col2Unitary2 (u v : ℂ) (h : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    unitaryGroup Bool ℂ :=
  ⟨Matrix.of fun p q ↦
    match p, q with
    | false, false => star v
    | false, true => u
    | true, false => -star u
    | true, true => v, by
    have h1 : u * (starRingEnd ℂ) u + v * (starRingEnd ℂ) v = 1 := by
      have hc : ((‖u‖ ^ 2 + ‖v‖ ^ 2 : ℝ) : ℂ) = 1 := by rw [h]; simp
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow,
        ← Complex.mul_conj', ← Complex.mul_conj'] at hc
      simpa [mul_comm] using hc
    rw [Matrix.mem_unitaryGroup_iff]
    ext p q
    cases p <;> cases q <;>
      simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        Complex.star_def, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
    · linear_combination h1
    · ring
    · ring
    · linear_combination h1⟩

/-- Helper producing the `2 × 2` unitary `U` mapping `r • |true⟩ ↦ u • |false⟩ + v • |true⟩`
where `r = √(‖u‖² + ‖v‖²)`. -/
private noncomputable def splitPairUnitary2 (u v : ℂ) : unitaryGroup Bool ℂ :=
  let r : ℝ := Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2)
  if hr : r = 0 then 1
  else
    col2Unitary2 (u / (r : ℂ)) (v / (r : ℂ)) (by
      have hpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hsq : r ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := Real.sq_sqrt (by positivity)
      simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hpos), div_pow]
      rw [← add_div, ← hsq, div_self (pow_ne_zero 2 (ne_of_gt hpos))])

private theorem splitPairUnitary2_mul_false_true (u v : ℂ) :
    (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ) * (splitPairUnitary2 u v).1 false true = u := by
  unfold splitPairUnitary2
  dsimp only
  split_ifs with hr
  · have hu : u = 0 := by
      have hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 0 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 by positivity)
        rw [hr, zero_pow two_ne_zero] at this
        exact this.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]))
    rw [hr, hu]
    simp
  · change (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ) * (u / (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ)) = u
    exact mul_div_cancel₀ u (Complex.ofReal_ne_zero.mpr hr)

private theorem splitPairUnitary2_mul_true_true (u v : ℂ) :
    (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ) * (splitPairUnitary2 u v).1 true true = v := by
  unfold splitPairUnitary2
  dsimp only
  split_ifs with hr
  · have hv : v = 0 := by
      have hsq : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 0 := by
        have := Real.sq_sqrt (show (0 : ℝ) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 by positivity)
        rw [hr, zero_pow two_ne_zero] at this
        exact this.symm
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]))
    rw [hr, hv]
    simp
  · change (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ) * (v / (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ)) = v
    exact mul_div_cancel₀ v (Complex.ofReal_ne_zero.mpr hr)

private theorem splitPairUnitary2_true_false (u v : ℂ) (hu : u ≠ 0) :
    (splitPairUnitary2 u v).1 true false ≠ 0 := by
  unfold splitPairUnitary2
  dsimp only
  have hr : Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) ≠ 0 := by
    intro h
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 by positivity)
    rw [h, zero_pow two_ne_zero] at hsq
    have : ‖u‖ = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖])
    exact hu (norm_eq_zero.mp this)
  rw [dite_eq_right hr]
  change -star (u / (Real.sqrt (‖u‖ ^ 2 + ‖v‖ ^ 2) : ℂ)) ≠ 0
  simp [hu, hr]

/-- **Explicit 3-gate six-qubit `H₃⁺` state preparation circuit** (`main.tex:412-424`, Fig. 8):
1. Uncontrolled double excitation on qubits `(0, 1, 2, 3)` (1-indexed: `1, 2, 3, 4`).
2. Uncontrolled double excitation on qubits `(2, 3, 4, 5)` (1-indexed: `3, 4, 5, 6`).
3. Single excitation on qubits `(1, 3)` (1-indexed: `2, 4`) controlled on qubit `0` (`|1⟩`). -/
noncomputable def h3PlusCircuit (c₁ c₂ c₃ c₄ : ℂ) : Circuit 6 :=
  let a₁ : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2)
  let b₁ : ℝ := Real.sqrt (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2)
  let U₁ : unitaryGroup Bool ℂ := splitPairUnitary2 (b₁ : ℂ) (a₁ : ℂ)
  let U₂ : unitaryGroup Bool ℂ := splitPairUnitary2 c₃ c₂
  let U₃ : unitaryGroup Bool ℂ := splitPairUnitary2 c₄ c₁
  [ ⟨4, doubleExcitationGate U₁, h3Emb1234⟩,
    ⟨4, doubleExcitationGate U₂, h3Emb3456⟩,
    ⟨3, controlledSingleExcitationGate true U₃, h3EmbCtrl013⟩ ]

/-- The variant of `h3PlusCircuit` obtained by dropping the control on qubit `0` from the final
single-excitation gate (`main.tex:435-437`). -/
noncomputable def h3PlusCircuitUncontrolled (c₁ c₂ c₃ c₄ : ℂ) : Circuit 6 :=
  let a₁ : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2)
  let b₁ : ℝ := Real.sqrt (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2)
  let U₁ : unitaryGroup Bool ℂ := splitPairUnitary2 (b₁ : ℂ) (a₁ : ℂ)
  let U₂ : unitaryGroup Bool ℂ := splitPairUnitary2 c₃ c₂
  let U₃ : unitaryGroup Bool ℂ := splitPairUnitary2 c₄ c₁
  [ ⟨4, doubleExcitationGate U₁, h3Emb1234⟩,
    ⟨4, doubleExcitationGate U₂, h3Emb3456⟩,
    ⟨2, singleExcitationGate U₃, h3EmbUnc13⟩ ]

private theorem eval_place_ket_eq_sum {k n : ℕ} (A : Fin k ↪ Fin n) (G : Gate k)
    (x : Fin n → Bool) (y : Fin n → Bool) :
    (unitaryEquiv (place A G) (ket x)).ofLp y = (place A G : Matrix _ _ ℂ) y x := by
  simp [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply]

private theorem place_doubleExcitation_ket_1100 {n : ℕ} (A : Fin 4 ↪ Fin n)
    (U : unitaryGroup Bool ℂ) (x y : Fin n → Bool)
    (hx : x ∘ A = ket1l0l 2) (hy : y ∘ A = ket0l1l 2)
    (hoff : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → y j = x j) :
    unitaryEquiv (place A (doubleExcitationGate U)) (ket x) =
      U.1 true true • ket x + U.1 false true • ket y := by
  have hxy : x ≠ y := fun h ↦
    ket0l1l_ne_ket1l0l (ℓ := 2) (by omega) (by rw [← hy, ← hx, h])
  have h01 : ket1l0l 2 ≠ ket0l1l 2 := (ket0l1l_ne_ket1l0l (ℓ := 2) (by omega)).symm
  have huniq (z : Fin n → Bool)
      (hz_off : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → z j = x j) :
      (z ∘ A = ket1l0l 2 → z = x) ∧ (z ∘ A = ket0l1l 2 → z = y) := by
    refine ⟨fun hza ↦ funext fun j ↦ ?_, fun hza ↦ funext fun j ↦ ?_⟩
    · by_cases hm : ∃ i : Fin 4, A i = j
      · obtain ⟨i, rfl⟩ := hm; exact congrFun (hza.trans hx.symm) i
      · exact hz_off j hm
    · by_cases hm : ∃ i : Fin 4, A i = j
      · obtain ⟨i, rfl⟩ := hm; exact congrFun (hza.trans hy.symm) i
      · exact (hz_off j hm).trans (hoff j hm).symm
  ext z
  rw [eval_place_ket_eq_sum, place_apply, doubleExcitationGate_apply, twoLevelUnitary_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  rw [hx]
  by_cases hzx : z = x
  · subst hzx
    have hself : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → z j = z j := fun _ _ ↦ rfl
    rw [ite_eq_left hself, hx, ite_eq_right h01, ite_eq_left rfl, ite_eq_right h01, ite_eq_left rfl,
      ite_eq_left rfl, ite_eq_right hxy]
    ring
  · by_cases hzy : z = y
    · subst hzy
      rw [ite_eq_left hoff, hy, ite_eq_left rfl, ite_eq_right h01, ite_eq_left rfl,
        ite_eq_right hzx, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hzx, ite_eq_right hzy, mul_zero, mul_zero, add_zero]
      by_cases hz_off : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → z j = x j
      · rw [ite_eq_left hz_off]
        have hnot01 : z ∘ A ≠ ket0l1l 2 := fun h ↦ hzy ((huniq z hz_off).2 h)
        have hnot10 : z ∘ A ≠ ket1l0l 2 := fun h ↦ hzx ((huniq z hz_off).1 h)
        rw [ite_eq_right hnot01, ite_eq_right hnot10, ite_eq_right hnot10]
      · rw [ite_eq_right hz_off]

private theorem place_doubleExcitation_ket_fix {n : ℕ} (A : Fin 4 ↪ Fin n)
    (U : unitaryGroup Bool ℂ) (x : Fin n → Bool)
    (h01 : x ∘ A ≠ ket0l1l 2) (h10 : x ∘ A ≠ ket1l0l 2) :
    unitaryEquiv (place A (doubleExcitationGate U)) (ket x) = ket x := by
  ext z
  rw [eval_place_ket_eq_sum, place_apply, doubleExcitationGate_apply, twoLevelUnitary_apply,
    ket_apply]
  by_cases hzx : z = x
  · subst hzx
    have hself : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → z j = z j := fun _ _ ↦ rfl
    rw [ite_eq_left hself, ite_eq_right h01, ite_eq_right h10, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hzx]
    by_cases hz_off : ∀ j : Fin n, (¬∃ i : Fin 4, A i = j) → z j = x j
    · rw [ite_eq_left hz_off]
      have hne_comp : z ∘ A ≠ x ∘ A := fun h ↦ hzx (funext fun j ↦ by
        by_cases hm : ∃ i : Fin 4, A i = j
        · obtain ⟨i, rfl⟩ := hm; exact congrFun h i
        · exact hz_off j hm)
      by_cases hz01 : z ∘ A = ket0l1l 2
      · rw [ite_eq_left hz01, ite_eq_right h01, ite_eq_right h10]
      · rw [ite_eq_right hz01]
        by_cases hz10 : z ∘ A = ket1l0l 2
        · rw [ite_eq_left hz10, ite_eq_right h01, ite_eq_right h10]
        · rw [ite_eq_right hz10, ite_eq_right hne_comp]
    · rw [ite_eq_right hz_off]

private theorem place_controlledSingleExcitation_ket_fix {n : ℕ} (A : Fin 3 ↪ Fin n)
    (b : Bool) (U : unitaryGroup Bool ℂ) (x : Fin n → Bool) (hctrl : x (A 0) ≠ b) :
    unitaryEquiv (place A (controlledSingleExcitationGate b U)) (ket x) = ket x := by
  have hneq_c : (fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i)) ≠ fun _ ↦ b := by
    intro h
    exact hctrl (congrFun h 0)
  ext z
  rw [eval_place_ket_eq_sum, place_apply, controlledSingleExcitationGate_eq,
    multiControlledGate_apply, ket_apply]
  by_cases hzx : z = x
  · subst hzx
    have hself : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → z j = z j := fun _ _ ↦ rfl
    rw [ite_eq_left hself, ite_eq_left rfl, ite_eq_right hneq_c, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right hzx]
    by_cases hz_off : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → z j = x j
    · rw [ite_eq_left hz_off]
      by_cases hzc : (fun i : Fin 1 ↦ (z ∘ A) (Fin.castAdd 2 i)) =
          fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i)
      · rw [ite_eq_left hzc, ite_eq_right hneq_c]
        have hne_t : (fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) ≠
            fun j : Fin 2 ↦ (x ∘ A) (Fin.natAdd 1 j) := by
          intro ht
          apply hzx
          funext w
          by_cases hm : ∃ i : Fin 3, A i = w
          · obtain ⟨i, rfl⟩ := hm
            fin_cases i
            · exact congrFun hzc 0
            · exact congrFun ht 0
            · exact congrFun ht 1
          · exact hz_off w hm
        rw [ite_eq_right hne_t]
      · rw [ite_eq_right hzc]
    · rw [ite_eq_right hz_off]

private theorem place_controlledSingleExcitation_ket_10 {n : ℕ} (A : Fin 3 ↪ Fin n)
    (b : Bool) (U : unitaryGroup Bool ℂ) (x y : Fin n → Bool)
    (hxc : x (A 0) = b) (hyc : y (A 0) = b)
    (hxt : (fun j : Fin 2 ↦ x (A (Fin.natAdd 1 j))) = ket10)
    (hyt : (fun j : Fin 2 ↦ y (A (Fin.natAdd 1 j))) = ket01)
    (hoff : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → y j = x j) :
    unitaryEquiv (place A (controlledSingleExcitationGate b U)) (ket x) =
      U.1 true true • ket x + U.1 false true • ket y := by
  have hxy : x ≠ y := fun h ↦ ket01_ne_ket10 (by rw [← hyt, ← hxt, h])
  have hxc' : (fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i)) = fun _ ↦ b :=
    funext fun i ↦ by fin_cases i; exact hxc
  have hyc' : (fun i : Fin 1 ↦ (y ∘ A) (Fin.castAdd 2 i)) = fun _ ↦ b :=
    funext fun i ↦ by fin_cases i; exact hyc
  have huniq (z : Fin n → Bool)
      (hz_off : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → z j = x j)
      (hzc : (fun i : Fin 1 ↦ (z ∘ A) (Fin.castAdd 2 i)) =
        fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i)) :
      ((fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) = ket10 → z = x) ∧
      ((fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) = ket01 → z = y) := by
    refine ⟨fun hzt ↦ funext fun w ↦ ?_, fun hzt ↦ funext fun w ↦ ?_⟩
    · by_cases hm : ∃ i : Fin 3, A i = w
      · obtain ⟨i, rfl⟩ := hm
        fin_cases i
        · exact congrFun hzc 0
        · exact congrFun (hzt.trans hxt.symm) 0
        · exact congrFun (hzt.trans hxt.symm) 1
      · exact hz_off w hm
    · by_cases hm : ∃ i : Fin 3, A i = w
      · obtain ⟨i, rfl⟩ := hm
        fin_cases i
        · exact (congrFun hzc 0).trans (hxc.trans hyc.symm)
        · exact congrFun (hzt.trans hyt.symm) 0
        · exact congrFun (hzt.trans hyt.symm) 1
      · exact (hz_off w hm).trans (hoff w hm).symm
  ext z
  rw [eval_place_ket_eq_sum, place_apply, controlledSingleExcitationGate_eq,
    multiControlledGate_apply]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  by_cases hzx : z = x
  · subst hzx
    have hself : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → z j = z j := fun _ _ ↦ rfl
    rw [ite_eq_left hself, ite_eq_left rfl, ite_eq_left hxc', singleExcitationGate_apply,
      twoLevelUnitary_apply, show (fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) = ket10 from hxt,
      ite_eq_right ket01_ne_ket10.symm, ite_eq_left rfl, ite_eq_right ket01_ne_ket10.symm,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hxy]
    ring
  · by_cases hzy : z = y
    · subst hzy
      have hcy : (fun i : Fin 1 ↦ (z ∘ A) (Fin.castAdd 2 i)) =
          fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i) := hyc'.trans hxc'.symm
      rw [ite_eq_left hoff, ite_eq_left hcy, ite_eq_left hxc', singleExcitationGate_apply,
        twoLevelUnitary_apply, show (fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) = ket01 from hyt,
        show (fun j : Fin 2 ↦ (x ∘ A) (Fin.natAdd 1 j)) = ket10 from hxt,
        ite_eq_left rfl, ite_eq_right ket01_ne_ket10.symm, ite_eq_left rfl,
        ite_eq_right hzx, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hzx, ite_eq_right hzy, mul_zero, mul_zero, add_zero]
      by_cases hz_off : ∀ j : Fin n, (¬∃ i : Fin 3, A i = j) → z j = x j
      · rw [ite_eq_left hz_off]
        by_cases hzc : (fun i : Fin 1 ↦ (z ∘ A) (Fin.castAdd 2 i)) =
            fun i : Fin 1 ↦ (x ∘ A) (Fin.castAdd 2 i)
        · rw [ite_eq_left hzc, ite_eq_left hxc', singleExcitationGate_apply, twoLevelUnitary_apply,
            show (fun j : Fin 2 ↦ (x ∘ A) (Fin.natAdd 1 j)) = ket10 from hxt]
          have hnot01 : (fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) ≠ ket01 :=
            fun h ↦ hzy ((huniq z hz_off hzc).2 h)
          have hnot10 : (fun j : Fin 2 ↦ (z ∘ A) (Fin.natAdd 1 j)) ≠ ket10 :=
            fun h ↦ hzx ((huniq z hz_off hzc).1 h)
          rw [ite_eq_right hnot01, ite_eq_right hnot10, ite_eq_right hnot10]
        · rw [ite_eq_right hzc]
      · rw [ite_eq_right hz_off]

/-- Action of the first two double-excitation gates of `h3PlusCircuit` on `|110000⟩`. -/
private theorem h3Plus_after_two_gates (c₁ c₂ c₃ c₄ : ℂ)
    (hnorm : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + ‖c₄‖ ^ 2 = 1) :
    let a₁ : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2)
    let b₁ : ℝ := Real.sqrt (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2)
    let U₁ : unitaryGroup Bool ℂ := splitPairUnitary2 (b₁ : ℂ) (a₁ : ℂ)
    let U₂ : unitaryGroup Bool ℂ := splitPairUnitary2 c₃ c₂
    Circuit.eval
      ([⟨4, doubleExcitationGate U₁, h3Emb1234⟩,
        ⟨4, doubleExcitationGate U₂, h3Emb3456⟩] : Circuit 6)
      (ket h3Ket110000) =
      (a₁ : ℂ) • ket h3Ket110000 + c₂ • ket h3Ket001100 + c₃ • ket h3Ket000011 := by
  intro a₁ b₁ U₁ U₂
  have hab_norm : Real.sqrt (‖(b₁ : ℂ)‖ ^ 2 + ‖(a₁ : ℂ)‖ ^ 2) = 1 := by
    have ha_nn : 0 ≤ a₁ := Real.sqrt_nonneg _
    have hb_nn : 0 ≤ b₁ := Real.sqrt_nonneg _
    have ha2 : a₁ ^ 2 = ‖c₁‖ ^ 2 + ‖c₄‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hb2 : b₁ ^ 2 = ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 := Real.sq_sqrt (by positivity)
    rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb_nn, Real.norm_of_nonneg ha_nn,
      ha2, hb2]
    have hsum : ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2) = 1 := by linarith
    rw [hsum, Real.sqrt_one]
  have hU1_01 : U₁.1 false true = (b₁ : ℂ) := by
    have h := splitPairUnitary2_mul_false_true (b₁ : ℂ) (a₁ : ℂ)
    rwa [hab_norm, Complex.ofReal_one, one_mul] at h
  have hU1_11 : U₁.1 true true = (a₁ : ℂ) := by
    have h := splitPairUnitary2_mul_true_true (b₁ : ℂ) (a₁ : ℂ)
    rwa [hab_norm, Complex.ofReal_one, one_mul] at h
  have hU2_01 : (b₁ : ℂ) * U₂.1 false true = c₃ := by
    have h := splitPairUnitary2_mul_false_true c₃ c₂
    simpa [b₁, add_comm] using h
  have hU2_11 : (b₁ : ℂ) * U₂.1 true true = c₂ := by
    have h := splitPairUnitary2_mul_true_true c₃ c₂
    simpa [b₁, add_comm] using h
  have hstep1 : unitaryEquiv (place h3Emb1234 (doubleExcitationGate U₁)) (ket h3Ket110000) =
      (a₁ : ℂ) • ket h3Ket110000 + (b₁ : ℂ) • ket h3Ket001100 := by
    rw [place_doubleExcitation_ket_1100 h3Emb1234 U₁ h3Ket110000 h3Ket001100
      (funext fun i ↦ by rw [Function.comp_apply, ket1l0l_apply]; fin_cases i <;> rfl)
      (funext fun i ↦ by rw [Function.comp_apply, ket0l1l_apply]; fin_cases i <;> rfl)
      (by decide), hU1_11, hU1_01]
  have hstep2a : unitaryEquiv (place h3Emb3456 (doubleExcitationGate U₂)) (ket h3Ket110000) =
      ket h3Ket110000 :=
    place_doubleExcitation_ket_fix h3Emb3456 U₂ h3Ket110000
      (fun h ↦ by
        have h2 := congrFun h 2
        rw [Function.comp_apply, ket0l1l_apply] at h2
        exact absurd h2 (by decide))
      (fun h ↦ by
        have h0 := congrFun h 0
        rw [Function.comp_apply, ket1l0l_apply] at h0
        exact absurd h0 (by decide))
  have hstep2b : unitaryEquiv (place h3Emb3456 (doubleExcitationGate U₂)) (ket h3Ket001100) =
      U₂.1 true true • ket h3Ket001100 + U₂.1 false true • ket h3Ket000011 :=
    place_doubleExcitation_ket_1100 h3Emb3456 U₂ h3Ket001100 h3Ket000011
      (funext fun i ↦ by rw [Function.comp_apply, ket1l0l_apply]; fin_cases i <;> rfl)
      (funext fun i ↦ by rw [Function.comp_apply, ket0l1l_apply]; fin_cases i <;> rfl)
      (by decide)
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil]
  change unitaryEquiv (place h3Emb3456 (doubleExcitationGate U₂))
    (unitaryEquiv (place h3Emb1234 (doubleExcitationGate U₁)) (ket h3Ket110000)) = _
  rw [hstep1, map_add, map_smul, map_smul, hstep2a, hstep2b, smul_add, smul_smul,
    smul_smul, hU2_11, hU2_01, add_assoc]

/-- **Verification of the `H₃⁺` state preparation circuit (`main.tex:412-424`, Fig. 8)**:
for any normalized `(c₁, c₂, c₃, c₄)`, `h3PlusCircuit c₁ c₂ c₃ c₄` maps `|110000⟩` exactly to
`c₁|110000⟩ + c₂|001100⟩ + c₃|000011⟩ + c₄|100100⟩`. -/
theorem h3PlusCircuit_prepares (c₁ c₂ c₃ c₄ : ℂ)
    (hnorm : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + ‖c₄‖ ^ 2 = 1) :
    Circuit.eval (h3PlusCircuit c₁ c₂ c₃ c₄) (ket h3Ket110000) =
      c₁ • ket h3Ket110000 + c₂ • ket h3Ket001100 +
      c₃ • ket h3Ket000011 + c₄ • ket h3Ket100100 := by
  let a₁ : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2)
  let b₁ : ℝ := Real.sqrt (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2)
  let U₁ : unitaryGroup Bool ℂ := splitPairUnitary2 (b₁ : ℂ) (a₁ : ℂ)
  let U₂ : unitaryGroup Bool ℂ := splitPairUnitary2 c₃ c₂
  let U₃ : unitaryGroup Bool ℂ := splitPairUnitary2 c₄ c₁
  have heval : Circuit.eval (h3PlusCircuit c₁ c₂ c₃ c₄) (ket h3Ket110000) =
      unitaryEquiv (place h3EmbCtrl013 (controlledSingleExcitationGate true U₃))
        (Circuit.eval
          ([⟨4, doubleExcitationGate U₁, h3Emb1234⟩,
            ⟨4, doubleExcitationGate U₂, h3Emb3456⟩] : Circuit 6)
          (ket h3Ket110000)) := by
    simp only [h3PlusCircuit, Circuit.eval_cons, Circuit.eval_nil]
    rfl
  rw [heval, h3Plus_after_two_gates c₁ c₂ c₃ c₄ hnorm]
  have hU3_01 : (a₁ : ℂ) * U₃.1 false true = c₄ := by
    have h := splitPairUnitary2_mul_false_true c₄ c₁
    simpa [a₁, add_comm] using h
  have hU3_11 : (a₁ : ℂ) * U₃.1 true true = c₁ := by
    have h := splitPairUnitary2_mul_true_true c₄ c₁
    simpa [a₁, add_comm] using h
  have hstep3a :
      unitaryEquiv (place h3EmbCtrl013 (controlledSingleExcitationGate true U₃))
        (ket h3Ket110000) =
        U₃.1 true true • ket h3Ket110000 + U₃.1 false true • ket h3Ket100100 :=
    place_controlledSingleExcitation_ket_10 h3EmbCtrl013 true U₃ h3Ket110000 h3Ket100100
      rfl rfl (by decide) (by decide) (by decide)
  rw [map_add, map_add, map_smul, map_smul, map_smul, hstep3a,
    place_controlledSingleExcitation_ket_fix h3EmbCtrl013 true U₃ h3Ket001100 (by decide),
    place_controlledSingleExcitation_ket_fix h3EmbCtrl013 true U₃ h3Ket000011 (by decide),
    smul_add, smul_smul, smul_smul, hU3_11, hU3_01]
  abel

/-- **Dropping the control on the final single-excitation gate (`main.tex:435-437`)**: in the
six-qubit `H₃⁺` circuit, replacing the controlled single excitation on `(0; 1, 3)` by an
uncontrolled single excitation on `(1, 3)` produces a nonzero amplitude on `|011000⟩` whenever
`c₂ ≠ 0` and `c₄ ≠ 0`. -/
theorem h3Plus_uncontrolled_last_gate_amplitude (c₁ c₂ c₃ c₄ : ℂ)
    (hnorm : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 + ‖c₄‖ ^ 2 = 1)
    (hc₂ : c₂ ≠ 0) (hc₄ : c₄ ≠ 0) :
    (Circuit.eval (h3PlusCircuitUncontrolled c₁ c₂ c₃ c₄) (ket h3Ket110000)).ofLp h3Ket011000 ≠
      0 := by
  let a₁ : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₄‖ ^ 2)
  let b₁ : ℝ := Real.sqrt (‖c₂‖ ^ 2 + ‖c₃‖ ^ 2)
  let U₁ : unitaryGroup Bool ℂ := splitPairUnitary2 (b₁ : ℂ) (a₁ : ℂ)
  let U₂ : unitaryGroup Bool ℂ := splitPairUnitary2 c₃ c₂
  let U₃ : unitaryGroup Bool ℂ := splitPairUnitary2 c₄ c₁
  have heval : Circuit.eval (h3PlusCircuitUncontrolled c₁ c₂ c₃ c₄) (ket h3Ket110000) =
      unitaryEquiv (place h3EmbUnc13 (singleExcitationGate U₃))
        (Circuit.eval
          ([⟨4, doubleExcitationGate U₁, h3Emb1234⟩,
            ⟨4, doubleExcitationGate U₂, h3Emb3456⟩] : Circuit 6)
          (ket h3Ket110000)) := by
    simp only [h3PlusCircuitUncontrolled, Circuit.eval_cons, Circuit.eval_nil]
    rfl
  rw [heval, h3Plus_after_two_gates c₁ c₂ c₃ c₄ hnorm, map_add, map_add, map_smul, map_smul,
    map_smul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eval_place_ket_eq_sum, place_apply]
  have hoff1 : ¬ (∀ j : Fin 6, (¬∃ i : Fin 2, h3EmbUnc13 i = j) →
      h3Ket011000 j = h3Ket110000 j) := by decide
  have hoff2 : ∀ j : Fin 6, (¬∃ i : Fin 2, h3EmbUnc13 i = j) →
      h3Ket011000 j = h3Ket001100 j := by decide
  have hoff3 : ¬ (∀ j : Fin 6, (¬∃ i : Fin 2, h3EmbUnc13 i = j) →
      h3Ket011000 j = h3Ket000011 j) := by decide
  have hy_comp : h3Ket011000 ∘ h3EmbUnc13 = ket10 := by decide
  have hx_comp : h3Ket001100 ∘ h3EmbUnc13 = ket01 := by decide
  rw [ite_eq_right hoff1, ite_eq_left hoff2, ite_eq_right hoff3, hy_comp, hx_comp,
    singleExcitationGate_apply, twoLevelUnitary_apply, ite_eq_right ket01_ne_ket10.symm,
    ite_eq_left rfl, ite_eq_left rfl]
  simp only [mul_zero, zero_add, add_zero]
  exact mul_ne_zero hc₂ (splitPairUnitary2_true_false c₄ c₁ hc₄)

end Papers.arxiv_2106_13839
