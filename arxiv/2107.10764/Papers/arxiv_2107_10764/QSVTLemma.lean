module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_10764.QSVTLCU
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Parity Complex and Real QSVT (Lemma 3, `\label{QSVT}`)

This module proves **Lemma 3 (`\label{QSVT}`, `main.tex:140-147`)** for arbitrary-parity complex
polynomials (`a + 3` block-encoding ancillas, `≤ d` direct `U`/`U†` calls, `≤ 1` `ctrl-U` call,
`O((a + 1)(d + 1))` elementary 1- and 2-qubit gates), together with:

1. Reusable QSVT phase-schedule extractors (`exists_qsvt_complex_schedule`,
   `exists_qsvt_real_schedule`) used both for Lemma 3 and for controlled QSVT over `Gtilde`,
   `Gtilde'` in Theorem 4 (`NTCA.lean`).
2. The real-valued `a + 2`-ancilla specialization (`lemma_qsvt_real`, `main.tex:148-149`).
3. The Case-1 counterexample (`lemma_qsvt_counterexample_without_norm_bound`) showing that Lemma 3
   requires the contraction hypothesis `‖A‖ ≤ α` (`‖A / α‖ ≤ 1`).

## Main results

* `Papers.«arxiv-2107.10764».lemma_qsvt`: Lemma 3 (`\label{QSVT}`, `main.tex:140-147`).
* `Papers.«arxiv-2107.10764».lemma_qsvt_real`: real-valued `a + 2`-ancilla variant (`|P| ≤ 1/2`).
* `Papers.«arxiv-2107.10764».lemma_qsvt_counterexample_without_norm_bound`: disproof without
  `‖A‖ ≤ α`.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset Polynomial
open scoped Matrix.Norms.L2Operator

/-! ### Reusable Phase-Schedule Extractors for Complex and Real Arbitrary-Parity QSVT -/

private theorem poly_add_polyConj_eq {R : ℂ[X]} {Q : ℝ[X]}
    (hRQ : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (R.eval (x : ℂ) + star (R.eval (x : ℂ))) / 2 = Complex.ofReal (Q.eval x)) :
    R + polyConj R = C 2 * polyOfReal Q := by
  have heq_on : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      (R + polyConj R - C 2 * polyOfReal Q).eval (x : ℂ) = 0 := by
    intro x hx
    have h1 := hRQ x hx
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      polyConj_eval_ofReal, polyOfReal_eval]
    linear_combination 2 * h1
  have hzero : R + polyConj R - C 2 * polyOfReal Q = 0 := by
    by_contra hne
    have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    have hsub : (fun x : ℝ ↦ (x : ℂ)) '' Set.Icc (-1 : ℝ) 1 ⊆
        ((R + polyConj R - C 2 * polyOfReal Q).roots.toFinset : Set ℂ) := by
      rintro z ⟨x, hx, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot]
      exact heq_on x hx
    exact (hinf.image (Complex.ofReal_injective.injOn)) ((Finset.finite_toSet _).subset hsub)
  exact sub_eq_zero.mp hzero

private theorem isBlockEncoding_star_of_hermitian {a n : ℕ} {α ε : ℝ} {U : Gate (a + n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hA : A.IsHermitian)
    (hU : IsBlockEncoding α a ε U A) :
    IsBlockEncoding α a ε (star U) A := by
  obtain ⟨hα, hε, hbe⟩ := isBlockEncoding_iff.mp hU
  rw [isBlockEncoding_iff]
  refine ⟨hα, hε, ?_⟩
  rw [Matrix.l2_opNorm_toEuclideanCLM] at hbe ⊢
  have hconj : A - (α : ℂ) • blockExtract a n ((star U : Gate (a + n)) : Matrix _ _ ℂ) =
      (A - (α : ℂ) • blockExtract a n (U : Matrix _ _ ℂ))ᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, hA.eq, blockExtract_conjTranspose]
    rfl
  rw [hconj, Matrix.l2_opNorm_conjTranspose]
  exact hbe

private theorem qspEval_cast_sgn {d₁ d₂ : ℕ} (heq : d₁ = d₂) (Φ : Fin (d₁ + 1) → ℝ)
    (isNeg : Bool) (x : ℝ) :
    qspEval (fun i : Fin (d₂ + 1) ↦ (if isNeg then (-1 : ℝ) else 1) * Φ (i.cast (by omega)))
      x 0 0 =
      if isNeg then qspEval (fun i ↦ -Φ i) x 0 0 else qspEval Φ x 0 0 := by
  subst heq
  cases isNeg <;> simp

/-- **Complex QSVT LCU Phase Schedule (`d = m + 1 ≥ 1`)**:
Given any complex polynomial `P ∈ ℂ[X]` of degree `≤ m + 1` with `‖P(x)‖ ≤ 1 / 4` on `[-1, 1]`,
extracts a shared-`U` 3-LCU-qubit phase schedule `(bigBit, φ_last, Ψ_loop)` such that for ANY
Hermitian contraction `A` (`‖A‖ ≤ α`) with `(α, a, ε)`-block-encoding `U`, the composed LCU gate
block-encodes `P(A / α)` to error `4 * (m + 1) * √(ε / α)` (exact when `ε = 0`). -/
theorem exists_qsvt_complex_schedule {m : ℕ} (P : ℂ[X]) (hdeg : P.natDegree ≤ m + 1)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1 / 4) :
    ∃ (bigBit : Bool) (φ_last : (Fin 3 → Bool) → ℝ)
      (Ψ_loop : (Fin 3 → Bool) → Fin (m + 1) → ℝ),
      ∀ {a n : ℕ} {α ε : ℝ} (U : Gate (a + n))
        (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        A.IsHermitian → ‖A‖ ≤ α → IsBlockEncoding α a ε U A →
        let w : (Fin 3 → Bool) → ℂ := fun p ↦ if p 0 then Complex.I else 1
        let hw : ∀ p, ‖w p‖ = 1 := fun p ↦ by simp only [w]; split_ifs <;> simp
        let V : (Fin 3 → Bool) → Gate (a + n) := fun p ↦
          qsvtDefParityGate a n (star U) (Ψ_loop p) *
          (if p 1 = bigBit then U else 1) *
          projPhaseGate a n (φ_last p)
        ‖Polynomial.aeval ((α⁻¹ : ℂ) • A) P -
          blockExtract (a + 3) n
            ((lcuHadamardGate a 3 n * selectGate a 3 n V * lcuWeightGate a 3 n w hw *
              lcuHadamardGate a 3 n : Gate (a + 3 + n)) : Matrix _ _ ℂ)‖ ≤
          4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
  set Qre_e : ℝ[X] := C 4 * polyEvenPart (polyRe P)
  set Qre_o : ℝ[X] := C 4 * polyOddPart (polyRe P)
  set Qim_e : ℝ[X] := C 4 * polyEvenPart (polyIm P)
  set Qim_o : ℝ[X] := C 4 * polyOddPart (polyIm P)
  have hbd_re : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(polyRe P).eval x| ≤ 1 / 4 := fun x hx ↦ by
    rw [polyRe_eval]; exact (Complex.abs_re_le_norm _).trans (hbd x hx)
  have hbd_im : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(polyIm P).eval x| ≤ 1 / 4 := fun x hx ↦ by
    rw [polyIm_eval]; exact (Complex.abs_im_le_norm _).trans (hbd x hx)
  have hbd_4 : ∀ (R : ℝ[X]), (∀ x ∈ Set.Icc (-1 : ℝ) 1, |R.eval x| ≤ 1 / 4) →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C 4 * polyEvenPart R).eval x| ≤ 1) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, |(C 4 * polyOddPart R).eval x| ≤ 1) := fun R hR ↦ by
    constructor <;> intro x hx
    · have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_polyEvenPart]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have htri := (abs_add_le (R.eval x) (R.eval (-x))).trans (add_le_add (hR x hx) (hR (-x) hnx))
      linarith
    · have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_polyOddPart]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have htri := (abs_sub (R.eval x) (R.eval (-x))).trans (add_le_add (hR x hx) (hR (-x) hnx))
      linarith
  have hre_deg : (polyRe P).natDegree ≤ m + 1 := (polyRe_natDegree_le P).trans hdeg
  have him_deg : (polyIm P).natDegree ≤ m + 1 := (polyIm_natDegree_le P).trans hdeg
  set d_e : ℕ := if (m + 1) % 2 = 0 then m + 1 else m
  set d_o : ℕ := if (m + 1) % 2 = 1 then m + 1 else m
  have hQre_e_deg : Qre_e.natDegree ≤ d_e :=
    (Polynomial.natDegree_C_mul_le 4 _).trans
      (by simpa [d_e] using natDegree_polyEvenPart_le hre_deg)
  have hQim_e_deg : Qim_e.natDegree ≤ d_e :=
    (Polynomial.natDegree_C_mul_le 4 _).trans
      (by simpa [d_e] using natDegree_polyEvenPart_le him_deg)
  have hQre_o_deg : Qre_o.natDegree ≤ d_o :=
    (Polynomial.natDegree_C_mul_le 4 _).trans
      (by simpa [d_o] using natDegree_polyOddPart_le hre_deg)
  have hQim_o_deg : Qim_o.natDegree ≤ d_o :=
    (Polynomial.natDegree_C_mul_le 4 _).trans
      (by simpa [d_o] using natDegree_polyOddPart_le him_deg)
  have hQre_e_par : HasParity d_e Qre_e :=
    hasParity_of_mod_eq (by dsimp only [d_e]; split_ifs <;> omega)
      (hasParity_C_mul 4 (hasParity_polyEvenPart _))
  have hQim_e_par : HasParity d_e Qim_e :=
    hasParity_of_mod_eq (by dsimp only [d_e]; split_ifs <;> omega)
      (hasParity_C_mul 4 (hasParity_polyEvenPart _))
  have hQre_o_par : HasParity d_o Qre_o :=
    hasParity_of_mod_eq (by dsimp only [d_o]; split_ifs <;> omega)
      (hasParity_C_mul 4 (hasParity_polyOddPart _))
  have hQim_o_par : HasParity d_o Qim_o :=
    hasParity_of_mod_eq (by dsimp only [d_o]; split_ifs <;> omega)
      (hasParity_C_mul 4 (hasParity_polyOddPart _))
  obtain ⟨Φ_re_e, R_re_e, _, _, _, hΦ_re_e, hΦ_re_e_neg, hsum_re_e⟩ :=
    exists_qsp_phases_of_real_poly d_e Qre_e hQre_e_deg hQre_e_par (hbd_4 _ hbd_re).1
  obtain ⟨Φ_im_e, R_im_e, _, _, _, hΦ_im_e, hΦ_im_e_neg, hsum_im_e⟩ :=
    exists_qsp_phases_of_real_poly d_e Qim_e hQim_e_deg hQim_e_par (hbd_4 _ hbd_im).1
  obtain ⟨Φ_re_o, R_re_o, _, _, _, hΦ_re_o, hΦ_re_o_neg, hsum_re_o⟩ :=
    exists_qsp_phases_of_real_poly d_o Qre_o hQre_o_deg hQre_o_par (hbd_4 _ hbd_re).2
  obtain ⟨Φ_im_o, R_im_o, _, _, _, hΦ_im_o, hΦ_im_o_neg, hsum_im_o⟩ :=
    exists_qsp_phases_of_real_poly d_o Qim_o hQim_o_deg hQim_o_par (hbd_4 _ hbd_im).2
  let bigBit : Bool := decide ((m + 1) % 2 = 1)
  have hde_eq : d_e = if bigBit = false then m + 1 else m := by
    dsimp only [d_e, bigBit]; by_cases h : (m + 1) % 2 = 0 <;> simp [h]
  have hdo_eq : d_o = if bigBit = true then m + 1 else m := by
    dsimp only [d_o, bigBit]; by_cases h : (m + 1) % 2 = 1 <;> simp [h]
  let Ψ_big : Bool → Bool → Fin (m + 2) → ℝ := fun isIm isNeg i ↦
    let sgn : ℝ := if isNeg then -1 else 1
    if h : bigBit = true then
      sgn * (if isIm then Φ_im_o else Φ_re_o) (i.cast (by rw [hdo_eq]; simp [h]))
    else
      sgn * (if isIm then Φ_im_e else Φ_re_e) (i.cast (by rw [hde_eq]; simp [h]))
  let Ψ_small : Bool → Bool → Fin (m + 1) → ℝ := fun isIm isNeg i ↦
    let sgn : ℝ := if isNeg then -1 else 1
    if h : bigBit = true then
      sgn * (if isIm then Φ_im_e else Φ_re_e) (i.cast (by rw [hde_eq]; simp [h]))
    else
      sgn * (if isIm then Φ_im_o else Φ_re_o) (i.cast (by rw [hdo_eq]; simp [h]))
  let φ_last : (Fin 3 → Bool) → ℝ := fun p ↦
    if p 1 = bigBit then Ψ_big (p 0) (p 2) (Fin.last (m + 1)) else 0
  let Ψ_loop : (Fin 3 → Bool) → Fin (m + 1) → ℝ := fun p i ↦
    if p 1 = bigBit then Ψ_big (p 0) (p 2) i.castSucc else Ψ_small (p 0) (p 2) i
  refine ⟨bigBit, φ_last, Ψ_loop, ?_⟩
  intro a n α ε U A hA hAnorm hU w hw V
  have hUstar : IsBlockEncoding α a ε (star U) A := isBlockEncoding_star_of_hermitian hA hU
  have hV_eq : ∀ p : Fin 3 → Bool,
      V p = if p 1 = bigBit then qsvtDefParityGate a n U (Ψ_big (p 0) (p 2))
            else qsvtDefParityGate a n (star U) (Ψ_small (p 0) (p 2)) := by
    intro p
    by_cases hp : p 1 = bigBit
    · simp only [V, Ψ_loop, φ_last, hp, ↓reduceIte]
      exact (qsvtDefParityGate_eq_star_mul a n U (Ψ_big (p 0) (p 2))).symm
    · simp only [V, Ψ_loop, φ_last, hp, ↓reduceIte, projPhaseGate_zero, mul_one]
  let R_branch : (Fin 3 → Bool) → ℂ[X] := fun p ↦
    let R := match p 0, p 1 with
      | false, false => R_re_e
      | false, true  => R_re_o
      | true,  false => R_im_e
      | true,  true  => R_im_o
    if p 2 then polyConj R else R
  have hbranch_err : ∀ p : Fin 3 → Bool,
      ‖blockExtract a n (V p : Matrix _ _ ℂ) -
        Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p)‖ ≤
        4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
    intro p
    rw [hV_eq p]
    by_cases hp : p 1 = bigBit
    · simp only [hp, ↓reduceIte]
      refine qsvt_defParity_robust U A hA hAnorm hU (Ψ_big (p 0) (p 2)) (R_branch p) ?_
      intro x hx
      by_cases hbb : bigBit = true
      · have hp1 : p 1 = true := hp.trans hbb
        have hdo : d_o = m + 1 := by rw [hdo_eq, hbb]; simp
        cases hp0 : p 0 <;> cases hp2 : p 2
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, hΦ_re_o x hx] using
            qspEval_cast_sgn hdo Φ_re_o false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal, hΦ_re_o_neg x hx] using
            qspEval_cast_sgn hdo Φ_re_o true x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, hΦ_im_o x hx] using
            qspEval_cast_sgn hdo Φ_im_o false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal, hΦ_im_o_neg x hx] using
            qspEval_cast_sgn hdo Φ_im_o true x
      · have hbbf : bigBit = false := Bool.eq_false_iff.mpr hbb
        have hp1 : p 1 = false := hp.trans hbbf
        have hde : d_e = m + 1 := by rw [hde_eq, hbbf]; simp
        cases hp0 : p 0 <;> cases hp2 : p 2
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, hΦ_re_e x hx] using
            qspEval_cast_sgn hde Φ_re_e false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal, hΦ_re_e_neg x hx] using
            qspEval_cast_sgn hde Φ_re_e true x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, hΦ_im_e x hx] using
            qspEval_cast_sgn hde Φ_im_e false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal, hΦ_im_e_neg x hx] using
            qspEval_cast_sgn hde Φ_im_e true x
    · simp only [hp, ↓reduceIte]
      refine (qsvt_defParity_robust (star U) A hA hAnorm hUstar (Ψ_small (p 0) (p 2))
        (R_branch p) ?_).trans ?_
      · intro x hx
        by_cases hbb : bigBit = true
        · have hp1 : p 1 = false := by cases h' : p 1 <;> simp_all
          have hde : d_e = m := by rw [hde_eq, hbb]; simp
          cases hp0 : p 0 <;> cases hp2 : p 2
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, hΦ_re_e x hx] using
              qspEval_cast_sgn hde Φ_re_e false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal,
              hΦ_re_e_neg x hx] using qspEval_cast_sgn hde Φ_re_e true x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, hΦ_im_e x hx] using
              qspEval_cast_sgn hde Φ_im_e false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal,
              hΦ_im_e_neg x hx] using qspEval_cast_sgn hde Φ_im_e true x
        · have hbbf : bigBit = false := Bool.eq_false_iff.mpr hbb
          have hp1 : p 1 = true := by cases h' : p 1 <;> simp_all
          have hdo : d_o = m := by rw [hdo_eq, hbbf]; simp
          cases hp0 : p 0 <;> cases hp2 : p 2
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, hΦ_re_o x hx] using
              qspEval_cast_sgn hdo Φ_re_o false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal,
              hΦ_re_o_neg x hx] using qspEval_cast_sgn hdo Φ_re_o true x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, hΦ_im_o x hx] using
              qspEval_cast_sgn hdo Φ_im_o false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hp2, polyConj_eval_ofReal,
              hΦ_im_o_neg x hx] using qspEval_cast_sgn hdo Φ_im_o true x
      · have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hsq : 0 ≤ Real.sqrt (ε / α) := Real.sqrt_nonneg _
        nlinarith
  have hP_sum : Polynomial.aeval ((α⁻¹ : ℂ) • A) P =
      ((2 ^ 3 : ℂ)⁻¹) • ∑ p : Fin 3 → Bool,
        w p • Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) := by
    have h1 := poly_add_polyConj_eq (Q := Qre_e) (fun x hx ↦ by
      rw [← hΦ_re_e_neg x hx, ← hΦ_re_e x hx]; exact hsum_re_e x hx)
    have h2 := poly_add_polyConj_eq (Q := Qim_e) (fun x hx ↦ by
      rw [← hΦ_im_e_neg x hx, ← hΦ_im_e x hx]; exact hsum_im_e x hx)
    have h3 := poly_add_polyConj_eq (Q := Qre_o) (fun x hx ↦ by
      rw [← hΦ_re_o_neg x hx, ← hΦ_re_o x hx]; exact hsum_re_o x hx)
    have h4 := poly_add_polyConj_eq (Q := Qim_o) (fun x hx ↦ by
      rw [← hΦ_im_o_neg x hx, ← hΦ_im_o x hx]; exact hsum_im_o x hx)
    have hP_id : C (8 : ℂ) * P =
        (R_re_e + polyConj R_re_e) + (R_re_o + polyConj R_re_o) +
        C Complex.I * (R_im_e + polyConj R_im_e) + C Complex.I * (R_im_o + polyConj R_im_o) := by
      rw [h1, h2, h3, h4]
      have hre_split : polyOfReal Qre_e + polyOfReal Qre_o = C 4 * polyOfReal (polyRe P) := by
        simp only [Qre_e, Qre_o, ← polyOfReal_add, ← mul_add, polyEvenPart_add_polyOddPart,
          polyOfReal_mul, polyOfReal_C]
        norm_num
      have him_split : polyOfReal Qim_e + polyOfReal Qim_o = C 4 * polyOfReal (polyIm P) := by
        simp only [Qim_e, Qim_o, ← polyOfReal_add, ← mul_add, polyEvenPart_add_polyOddPart,
          polyOfReal_mul, polyOfReal_C]
        norm_num
      have hsumP := polyOfReal_polyRe_add_I_polyIm P
      have hC8 : C (2 : ℂ) * C 4 = C 8 := by rw [← map_mul]; norm_num
      linear_combination -C (2 : ℂ) * hre_split - C (2 : ℂ) * C Complex.I * him_split -
        C (8 : ℂ) * hsumP - polyOfReal (polyRe P) * hC8 -
        C Complex.I * polyOfReal (polyIm P) * hC8
    have hae := congrArg (Polynomial.aeval ((α⁻¹ : ℂ) • A)) hP_id
    simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] at hae
    have h8 : ((2 ^ 3 : ℂ)⁻¹) • ((8 : ℂ) • Polynomial.aeval ((α⁻¹ : ℂ) • A) P) =
        Polynomial.aeval ((α⁻¹ : ℂ) • A) P := by
      rw [smul_smul]; norm_num
    rw [← h8, hae]
    congr 1
    let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun p ↦ (p 0, p 1, p 2),
        invFun := fun t i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2,
        left_inv := fun p ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [← e3.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e3, Equiv.coe_fn_symm_mk, w, R_branch, Bool.false_eq_true, ↓reduceIte, one_smul]
    simp only [smul_add, add_assoc]
    abel
  rw [blockExtract_lcuGate, hP_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm8 : ‖((2 ^ 3 : ℂ)⁻¹)‖ = (8 : ℝ)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]; norm_num
  calc ‖((2 ^ 3 : ℂ)⁻¹) • ∑ p : Fin 3 → Bool,
          (w p • Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            w p • blockExtract a n (V p : Matrix _ _ ℂ))‖
      = (8 : ℝ)⁻¹ * ‖∑ p : Fin 3 → Bool,
          w p • (Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            blockExtract a n (V p : Matrix _ _ ℂ))‖ := by
          rw [norm_smul, hnorm8]; congr 2
          exact Finset.sum_congr rfl fun p _ ↦ (smul_sub _ _ _).symm
    _ ≤ (8 : ℝ)⁻¹ * ∑ p : Fin 3 → Bool,
          ‖w p • (Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            blockExtract a n (V p : Matrix _ _ ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (8 : ℝ)⁻¹ * ∑ _p : Fin 3 → Bool, (4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
          rw [norm_smul, hw p, one_mul, norm_sub_rev]
          exact hbranch_err p
    _ = 4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-- **Real QSVT LCU Phase Schedule (`d = m + 1 ≥ 1`)**:
For any real polynomial `P ∈ ℝ[X]` of degree `≤ m + 1` with `|P(x)| ≤ 1 / 2` on `[-1, 1]`,
extracts a shared-`U` 2-LCU-qubit phase schedule `(bigBit, φ_last, Ψ_loop)` achieving
`a + 2` block-encoding ancillas and error `4 * (m + 1) * √(ε / α)` (exact when `ε = 0`). -/
theorem exists_qsvt_real_schedule {m : ℕ} (P : ℝ[X]) (hdeg : P.natDegree ≤ m + 1)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) :
    ∃ (bigBit : Bool) (φ_last : (Fin 2 → Bool) → ℝ)
      (Ψ_loop : (Fin 2 → Bool) → Fin (m + 1) → ℝ),
      ∀ {a n : ℕ} {α ε : ℝ} (U : Gate (a + n))
        (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
        A.IsHermitian → ‖A‖ ≤ α → IsBlockEncoding α a ε U A →
        let w : (Fin 2 → Bool) → ℂ := fun _ ↦ 1
        let hw : ∀ p, ‖w p‖ = 1 := fun _ ↦ by simp [w]
        let V : (Fin 2 → Bool) → Gate (a + n) := fun p ↦
          qsvtDefParityGate a n (star U) (Ψ_loop p) *
          (if p 0 = bigBit then U else 1) *
          projPhaseGate a n (φ_last p)
        ‖Polynomial.aeval ((α⁻¹ : ℂ) • A) (polyOfReal P) -
          blockExtract (a + 2) n
            ((lcuHadamardGate a 2 n * selectGate a 2 n V * lcuWeightGate a 2 n w hw *
              lcuHadamardGate a 2 n : Gate (a + 2 + n)) : Matrix _ _ ℂ)‖ ≤
          4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
  set Qe : ℝ[X] := C 2 * polyEvenPart P
  set Qo : ℝ[X] := C 2 * polyOddPart P
  have hbd_e : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qe.eval x| ≤ 1 := fun x hx ↦ by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Qe, Polynomial.eval_mul, Polynomial.eval_C, eval_polyEvenPart]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri := (abs_add_le (P.eval x) (P.eval (-x))).trans (add_le_add (hbd x hx) (hbd (-x) hnx))
    linarith
  have hbd_o : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qo.eval x| ≤ 1 := fun x hx ↦ by
    have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    simp only [Qo, Polynomial.eval_mul, Polynomial.eval_C, eval_polyOddPart]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have htri := (abs_sub (P.eval x) (P.eval (-x))).trans (add_le_add (hbd x hx) (hbd (-x) hnx))
    linarith
  set d_e : ℕ := if (m + 1) % 2 = 0 then m + 1 else m
  set d_o : ℕ := if (m + 1) % 2 = 1 then m + 1 else m
  have hQe_deg : Qe.natDegree ≤ d_e :=
    (Polynomial.natDegree_C_mul_le 2 _).trans (by simpa [d_e] using natDegree_polyEvenPart_le hdeg)
  have hQo_deg : Qo.natDegree ≤ d_o :=
    (Polynomial.natDegree_C_mul_le 2 _).trans (by simpa [d_o] using natDegree_polyOddPart_le hdeg)
  have hQe_par : HasParity d_e Qe :=
    hasParity_of_mod_eq (by dsimp only [d_e]; split_ifs <;> omega)
      (hasParity_C_mul 2 (hasParity_polyEvenPart P))
  have hQo_par : HasParity d_o Qo :=
    hasParity_of_mod_eq (by dsimp only [d_o]; split_ifs <;> omega)
      (hasParity_C_mul 2 (hasParity_polyOddPart P))
  obtain ⟨Φ_e, R_e, _, _, _, hΦ_e, hΦ_e_neg, hsum_e⟩ :=
    exists_qsp_phases_of_real_poly d_e Qe hQe_deg hQe_par hbd_e
  obtain ⟨Φ_o, R_o, _, _, _, hΦ_o, hΦ_o_neg, hsum_o⟩ :=
    exists_qsp_phases_of_real_poly d_o Qo hQo_deg hQo_par hbd_o
  let bigBit : Bool := decide ((m + 1) % 2 = 1)
  have hde_eq : d_e = if bigBit = false then m + 1 else m := by
    dsimp only [d_e, bigBit]; by_cases h : (m + 1) % 2 = 0 <;> simp [h]
  have hdo_eq : d_o = if bigBit = true then m + 1 else m := by
    dsimp only [d_o, bigBit]; by_cases h : (m + 1) % 2 = 1 <;> simp [h]
  let Ψ_big : Bool → Fin (m + 2) → ℝ := fun isNeg i ↦
    let sgn : ℝ := if isNeg then -1 else 1
    if h : bigBit = true then sgn * Φ_o (i.cast (by rw [hdo_eq]; simp [h]))
    else sgn * Φ_e (i.cast (by rw [hde_eq]; simp [h]))
  let Ψ_small : Bool → Fin (m + 1) → ℝ := fun isNeg i ↦
    let sgn : ℝ := if isNeg then -1 else 1
    if h : bigBit = true then sgn * Φ_e (i.cast (by rw [hde_eq]; simp [h]))
    else sgn * Φ_o (i.cast (by rw [hdo_eq]; simp [h]))
  let φ_last : (Fin 2 → Bool) → ℝ := fun p ↦
    if p 0 = bigBit then Ψ_big (p 1) (Fin.last (m + 1)) else 0
  let Ψ_loop : (Fin 2 → Bool) → Fin (m + 1) → ℝ := fun p i ↦
    if p 0 = bigBit then Ψ_big (p 1) i.castSucc else Ψ_small (p 1) i
  refine ⟨bigBit, φ_last, Ψ_loop, ?_⟩
  intro a n α ε U A hA hAnorm hU w hw V
  have hUstar : IsBlockEncoding α a ε (star U) A := isBlockEncoding_star_of_hermitian hA hU
  have hV_eq : ∀ p : Fin 2 → Bool,
      V p = if p 0 = bigBit then qsvtDefParityGate a n U (Ψ_big (p 1))
            else qsvtDefParityGate a n (star U) (Ψ_small (p 1)) := by
    intro p
    by_cases hp : p 0 = bigBit
    · simp only [V, Ψ_loop, φ_last, hp, ↓reduceIte]
      exact (qsvtDefParityGate_eq_star_mul a n U (Ψ_big (p 1))).symm
    · simp only [V, Ψ_loop, φ_last, hp, ↓reduceIte, projPhaseGate_zero, mul_one]
  let R_branch : (Fin 2 → Bool) → ℂ[X] := fun p ↦
    let R := if p 0 then R_o else R_e
    if p 1 then polyConj R else R
  have hbranch_err : ∀ p : Fin 2 → Bool,
      ‖blockExtract a n (V p : Matrix _ _ ℂ) -
        Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p)‖ ≤
        4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
    intro p
    rw [hV_eq p]
    by_cases hp : p 0 = bigBit
    · simp only [hp, ↓reduceIte]
      refine qsvt_defParity_robust U A hA hAnorm hU (Ψ_big (p 1)) (R_branch p) ?_
      intro x hx
      by_cases hbb : bigBit = true
      · have hp0 : p 0 = true := hp.trans hbb
        have hdo : d_o = m + 1 := by rw [hdo_eq, hbb]; simp
        cases hp1 : p 1
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hΦ_o x hx] using
            qspEval_cast_sgn hdo Φ_o false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, polyConj_eval_ofReal, hΦ_o_neg x hx] using
            qspEval_cast_sgn hdo Φ_o true x
      · have hbbf : bigBit = false := Bool.eq_false_iff.mpr hbb
        have hp0 : p 0 = false := hp.trans hbbf
        have hde : d_e = m + 1 := by rw [hde_eq, hbbf]; simp
        cases hp1 : p 1
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, hΦ_e x hx] using
            qspEval_cast_sgn hde Φ_e false x
        · simpa [Ψ_big, R_branch, hbb, hp0, hp1, polyConj_eval_ofReal, hΦ_e_neg x hx] using
            qspEval_cast_sgn hde Φ_e true x
    · simp only [hp, ↓reduceIte]
      refine (qsvt_defParity_robust (star U) A hA hAnorm hUstar (Ψ_small (p 1))
        (R_branch p) ?_).trans ?_
      · intro x hx
        by_cases hbb : bigBit = true
        · have hp0 : p 0 = false := by cases h' : p 0 <;> simp_all
          have hde : d_e = m := by rw [hde_eq, hbb]; simp
          cases hp1 : p 1
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hΦ_e x hx] using
              qspEval_cast_sgn hde Φ_e false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, polyConj_eval_ofReal, hΦ_e_neg x hx] using
              qspEval_cast_sgn hde Φ_e true x
        · have hbbf : bigBit = false := Bool.eq_false_iff.mpr hbb
          have hp0 : p 0 = true := by cases h' : p 0 <;> simp_all
          have hdo : d_o = m := by rw [hdo_eq, hbbf]; simp
          cases hp1 : p 1
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, hΦ_o x hx] using
              qspEval_cast_sgn hdo Φ_o false x
          · simpa [Ψ_small, R_branch, hbb, hp0, hp1, polyConj_eval_ofReal, hΦ_o_neg x hx] using
              qspEval_cast_sgn hdo Φ_o true x
      · have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
        have hsq : 0 ≤ Real.sqrt (ε / α) := Real.sqrt_nonneg _
        nlinarith
  have hP_sum : Polynomial.aeval ((α⁻¹ : ℂ) • A) (polyOfReal P) =
      ((2 ^ 2 : ℂ)⁻¹) • ∑ p : Fin 2 → Bool,
        w p • Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) := by
    have h1 := poly_add_polyConj_eq (Q := Qe) (fun x hx ↦ by
      rw [← hΦ_e_neg x hx, ← hΦ_e x hx]; exact hsum_e x hx)
    have h2 := poly_add_polyConj_eq (Q := Qo) (fun x hx ↦ by
      rw [← hΦ_o_neg x hx, ← hΦ_o x hx]; exact hsum_o x hx)
    have h4P : C (4 : ℂ) * polyOfReal P = (R_e + polyConj R_e) + (R_o + polyConj R_o) := by
      rw [h1, h2]
      have hsp : polyOfReal Qe + polyOfReal Qo = C 2 * polyOfReal P := by
        simp only [Qe, Qo, ← polyOfReal_add, ← mul_add, polyEvenPart_add_polyOddPart,
          polyOfReal_mul, polyOfReal_C]
        norm_num
      have hC4 : C (2 : ℂ) * C 2 = C 4 := by rw [← map_mul]; norm_num
      linear_combination -C (2 : ℂ) * hsp - polyOfReal P * hC4
    have hae := congrArg (Polynomial.aeval ((α⁻¹ : ℂ) • A)) h4P
    simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] at hae
    have h4 : ((2 ^ 2 : ℂ)⁻¹) • ((4 : ℂ) • Polynomial.aeval ((α⁻¹ : ℂ) • A) (polyOfReal P)) =
        Polynomial.aeval ((α⁻¹ : ℂ) • A) (polyOfReal P) := by
      rw [smul_smul]; norm_num
    rw [← h4, hae]
    congr 1
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun p ↦ (p 0, p 1),
        invFun := fun t i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2,
        left_inv := fun p ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e2.symm.sum_comp]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e2, Equiv.coe_fn_symm_mk, w, R_branch, Bool.false_eq_true, ↓reduceIte, one_smul]
    abel
  rw [blockExtract_lcuGate, hP_sum, ← smul_sub, ← Finset.sum_sub_distrib]
  have hnorm4 : ‖((2 ^ 2 : ℂ)⁻¹)‖ = (4 : ℝ)⁻¹ := by
    rw [norm_inv, norm_pow, Complex.norm_ofNat]; norm_num
  calc ‖((2 ^ 2 : ℂ)⁻¹) • ∑ p : Fin 2 → Bool,
          (w p • Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            w p • blockExtract a n (V p : Matrix _ _ ℂ))‖
      = (4 : ℝ)⁻¹ * ‖∑ p : Fin 2 → Bool,
          w p • (Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            blockExtract a n (V p : Matrix _ _ ℂ))‖ := by
          rw [norm_smul, hnorm4]; congr 2
          exact Finset.sum_congr rfl fun p _ ↦ (smul_sub _ _ _).symm
    _ ≤ (4 : ℝ)⁻¹ * ∑ p : Fin 2 → Bool,
          ‖w p • (Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_branch p) -
            blockExtract a n (V p : Matrix _ _ ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (4 : ℝ)⁻¹ * ∑ _p : Fin 2 → Bool, (4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (by positivity)
          rw [norm_smul, hw p, one_mul, norm_sub_rev]
          exact hbranch_err p
    _ = 4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt (ε / α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring

/-! ### Lemma 3 (`\label{QSVT}`, `main.tex:140-147`) and Real Specialization -/

/-- **Lemma 3 (`\label{QSVT}`, `main.tex:140-147`)**:
Arbitrary-parity complex polynomial eigenvalue transformation via QSVT.
Given an `(α, a, ε)`-block-encoding `U` of a Hermitian `n`-qubit operator `A` satisfying the
contraction hypothesis `‖A‖ ≤ α` (see `lemma_qsvt_counterexample_without_norm_bound`), any
complex polynomial `P ∈ ℂ[X]` of degree `≤ d` with `‖P(x)‖ ≤ 1 / 4` on `[-1, 1]`, and any
`δ ≥ 0`, there exists a unitary `Utilde` on `(a + 3) + n` qubits and an explicit oracle circuit
`C` cleanly implementing `Utilde` with `a + 4` clean work ancillas such that:
1. `Utilde` is a `(1, a + 3, 4 d √(ε / α) + 2^n δ)`-block-encoding of `P(A / α)` (exact when
   `ε = 0` and `δ = 0`);
2. `C` uses at most `d` direct calls to `U`/`U†`, at most `1` call to `ctrl-U`, and at most
   `8 * (d + 1) * (34 * a + 210) + 10` elementary 1- and 2-qubit gates. -/
theorem lemma_qsvt {a n d : ℕ} {α ε δ : ℝ} (U : Gate (a + n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A.IsHermitian)
    (hAnorm : ‖A‖ ≤ α) (hU : IsBlockEncoding α a ε U A)
    (P : ℂ[X]) (hdeg : P.natDegree ≤ d)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1 / 4) (hδ : 0 ≤ δ) :
    ∃ (Utilde : Gate (a + 3 + n))
      (C : OracleCircuit (a + n) ((a + 3 + n) + (3 + a + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C) Utilde ∧
      IsBlockEncoding 1 (a + 3)
        (4 * (d : ℝ) * Real.sqrt (ε / α) + (2 ^ n : ℝ) * δ) Utilde
        (Polynomial.aeval ((α⁻¹ : ℂ) • A) P) ∧
      OracleCircuit.oracleCount C ≤ d ∧
      OracleCircuit.ctrlOracleCount C ≤ 1 ∧
      OracleCircuit.elemCount C ≤ 8 * (d + 1) * (34 * a + 210) + 10 := by
  set w : (Fin 3 → Bool) → ℂ := fun p ↦ if p 0 then Complex.I else 1
  have hw : ∀ p, ‖w p‖ = 1 := fun p ↦ by simp only [w]; split_ifs <;> simp
  have hS_eq : place (wire1 (lcuWire a 3 n 0)) gateS = lcuWeightGate a 3 n w hw := by
    apply Subtype.ext
    have hket : ∀ x : Fin (a + 3 + n) → Bool,
        unitaryEquiv (place (wire1 (lcuWire a 3 n 0)) gateS) (ket x) =
        unitaryEquiv (lcuWeightGate a 3 n w hw) (ket x) := fun x ↦ by
      rw [eval_place_gateS_ket]
      ext y
      simp only [unitaryEquiv_apply, mulVec, dotProduct, lcuWeightGate_apply, ket_apply,
        lcuSplitEquiv_fst, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
    ext y x
    have h := congrFun (congrArg WithLp.ofLp (hket x)) y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hlcuH_impl : ImplementsWithAncillas (s := 3 + a + 1)
      (OracleCircuit.toCircuit U
        (OracleCircuit.mapWires (Fin.castAddEmb (3 + a + 1)) (lcuHadamardCircuit a 3 n)))
      (lcuHadamardGate a 3 n) := by
    have h0 : ImplementsWithAncillas (s := 0)
        (OracleCircuit.toCircuit U (lcuHadamardCircuit a 3 n)) (lcuHadamardGate a 3 n) :=
      implementsWithAncillas_zero (matrix_lcuHadamardCircuit U a 3 n)
    have hpad := h0.padAncillas (Nat.zero_le (3 + a + 1))
    have hemb : Fin.castLEEmb (Nat.add_le_add_left (Nat.zero_le (3 + a + 1)) (a + 3 + n)) =
        Fin.castAddEmb (3 + a + 1) := by ext i; rfl
    simpa only [OracleCircuit.toCircuit_mapWires, hemb] using hpad
  have hlcuS_impl : ImplementsWithAncillas (s := 3 + a + 1)
      (OracleCircuit.toCircuit U [elemGate1 gateS (Fin.castAdd (3 + a + 1) (lcuWire a 3 n 0))])
      (lcuWeightGate a 3 n w hw) := by
    rw [← hS_eq]
    refine implementsWithAncillas_of_ket fun x ↦ ?_
    simp only [OracleCircuit.toCircuit_cons, OracleCircuit.toCircuit_nil, toPlacedGate_elemGate1,
      Circuit.eval_cons, Circuit.eval_nil, PlacedGate.eval, PlacedGate.matrix, eval_place_gateS_ket]
    have hbit : rightZeroAncEmbed (a + 3 + n) (3 + a + 1) x
        (Fin.castAdd (3 + a + 1) (lcuWire a 3 n 0)) = x (lcuWire a 3 n 0) := by
      simp
    rw [hbit]
    cases x (lcuWire a 3 n 0)
    · simp [rightZeroAncState_ket]
    · simp only [↓reduceIte, ← rightZeroAncIsometry_apply]
      rw [map_smul, rightZeroAncIsometry_apply, rightZeroAncState_ket]
  cases d with
  | zero =>
    set Qre_e : ℝ[X] := C 4 * polyEvenPart (polyRe P)
    set Qim_e : ℝ[X] := C 4 * polyEvenPart (polyIm P)
    have hre_deg : (polyRe P).natDegree ≤ 0 := (polyRe_natDegree_le P).trans hdeg
    have him_deg : (polyIm P).natDegree ≤ 0 := (polyIm_natDegree_le P).trans hdeg
    have hbd_re : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qre_e.eval x| ≤ 1 := fun x hx ↦ by
      have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Qre_e, Polynomial.eval_mul, Polynomial.eval_C, eval_polyEvenPart, polyRe_eval]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := (Complex.abs_re_le_norm _).trans (hbd x hx)
      have h2 := (Complex.abs_re_le_norm _).trans (hbd (-x) hnx)
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      linarith
    have hbd_im : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qim_e.eval x| ≤ 1 := fun x hx ↦ by
      have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Qim_e, Polynomial.eval_mul, Polynomial.eval_C, eval_polyEvenPart, polyIm_eval]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 := (Complex.abs_im_le_norm _).trans (hbd x hx)
      have h2 := (Complex.abs_im_le_norm _).trans (hbd (-x) hnx)
      have htri := (abs_add_le _ _).trans (add_le_add h1 h2)
      linarith
    have hQre_deg : Qre_e.natDegree ≤ 0 :=
      (Polynomial.natDegree_C_mul_le 4 _).trans (by simpa using natDegree_polyEvenPart_le hre_deg)
    have hQim_deg : Qim_e.natDegree ≤ 0 :=
      (Polynomial.natDegree_C_mul_le 4 _).trans (by simpa using natDegree_polyEvenPart_le him_deg)
    obtain ⟨Φ_re, R_re, _, _, _, hΦ_re, hΦ_re_neg, hsum_re⟩ :=
      exists_qsp_phases_of_real_poly 0 Qre_e hQre_deg
        (hasParity_C_mul 4 (hasParity_polyEvenPart _)) hbd_re
    obtain ⟨Φ_im, R_im, _, _, _, hΦ_im, hΦ_im_neg, hsum_im⟩ :=
      exists_qsp_phases_of_real_poly 0 Qim_e hQim_deg
        (hasParity_C_mul 4 (hasParity_polyEvenPart _)) hbd_im
    let φ0 : (Fin 3 → Bool) → ℝ := fun p ↦
      match p 0, p 1, p 2 with
      | false, false, false => Φ_re 0
      | false, false, true  => -(Φ_re 0)
      | false, true,  false => 0
      | false, true,  true  => Real.pi
      | true,  false, false => Φ_im 0
      | true,  false, true  => -(Φ_im 0)
      | true,  true,  false => 0
      | true,  true,  true  => Real.pi
    let V0 : (Fin 3 → Bool) → Gate (a + n) := fun p ↦ projPhaseGate a n (φ0 p)
    let Utilde : Gate (a + 3 + n) :=
      lcuHadamardGate a 3 n * selectGate a 3 n V0 * lcuWeightGate a 3 n w hw *
        lcuHadamardGate a 3 n
    let C : OracleCircuit (a + n) ((a + 3 + n) + (3 + a + 1)) :=
      OracleCircuit.mapWires (Fin.castAddEmb (3 + a + 1)) (lcuHadamardCircuit a 3 n) ++
      [elemGate1 gateS (Fin.castAdd (3 + a + 1) (lcuWire a 3 n 0))] ++
      selectProjPhaseCircuit a 3 n φ0 ++
      OracleCircuit.mapWires (Fin.castAddEmb (3 + a + 1)) (lcuHadamardCircuit a 3 n)
    refine ⟨Utilde, C, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [C, Utilde, OracleCircuit.toCircuit_append]
      simpa only [mul_assoc] using ((hlcuH_impl.append hlcuS_impl).append
        (implements_selectProjPhaseCircuit U a 3 n φ0)).append hlcuH_impl
    · rw [isBlockEncoding_iff]
      refine ⟨zero_lt_one, by positivity, ?_⟩
      rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul]
      have hzero_err : blockExtract (a + 3) n (Utilde : Matrix _ _ ℂ) =
          Polynomial.aeval ((α⁻¹ : ℂ) • A) P := by
        rw [blockExtract_lcuGate]
        have h_pi : blockExtract a n (projPhaseGate a n Real.pi : Matrix _ _ ℂ) = -1 := by
          ext y x
          simp only [blockExtract_apply, projPhaseGate_apply, Matrix.neg_apply, Matrix.one_apply,
            (zeroAncEmbed_injective a n).eq_iff, splitBitsEquiv_zeroAncEmbed, ↓reduceIte]
          split_ifs
          · rw [mul_comm, Complex.exp_pi_mul_I]
          · simp
        have hR0 : ∀ (Φ : Fin 1 → ℝ) (R : ℂ[X]),
            (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval Φ x 0 0 = R.eval (x : ℂ)) →
            blockExtract a n (projPhaseGate a n (Φ 0) : Matrix _ _ ℂ) =
              Polynomial.aeval ((α⁻¹ : ℂ) • A) R := by
          intro Φ R hR
          have h := qsvt_defParity_robust (d := 0) U A hA hAnorm hU Φ R hR
          simp only [qsvtDefParityGate_zero, Nat.cast_zero, mul_zero, zero_mul] at h
          exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
        have hre1 := hR0 Φ_re R_re hΦ_re
        have hre2 := hR0 (fun i ↦ -Φ_re i) (polyConj R_re)
          (fun x hx ↦ by rw [polyConj_eval_ofReal]; exact hΦ_re_neg x hx)
        have him1 := hR0 Φ_im R_im hΦ_im
        have him2 := hR0 (fun i ↦ -Φ_im i) (polyConj R_im)
          (fun x hx ↦ by rw [polyConj_eval_ofReal]; exact hΦ_im_neg x hx)
        have h1 := poly_add_polyConj_eq (Q := Qre_e) (fun x hx ↦ by
          rw [← hΦ_re_neg x hx, ← hΦ_re x hx]; exact hsum_re x hx)
        have h2 := poly_add_polyConj_eq (Q := Qim_e) (fun x hx ↦ by
          rw [← hΦ_im_neg x hx, ← hΦ_im x hx]; exact hsum_im x hx)
        have hP_id : Polynomial.C (8 : ℂ) * P =
            (R_re + polyConj R_re) + Polynomial.C Complex.I * (R_im + polyConj R_im) := by
          rw [h1, h2]
          have he_re : polyEvenPart (polyRe P) = polyRe P := by
            have := polyEvenPart_add_polyOddPart (polyRe P)
            rw [polyOddPart_eq_zero_of_deg_zero hre_deg, add_zero] at this; exact this
          have he_im : polyEvenPart (polyIm P) = polyIm P := by
            have := polyEvenPart_add_polyOddPart (polyIm P)
            rw [polyOddPart_eq_zero_of_deg_zero him_deg, add_zero] at this; exact this
          simp only [Qre_e, Qim_e, he_re, he_im, polyOfReal_mul, polyOfReal_C]
          have hsumP := polyOfReal_polyRe_add_I_polyIm P
          have h4c : (Complex.ofReal 4 : ℂ) = 4 := by norm_num
          have hC8 : Polynomial.C (2 : ℂ) * Polynomial.C 4 = Polynomial.C 8 := by
            rw [← map_mul]; norm_num
          rw [h4c]
          linear_combination -Polynomial.C (8 : ℂ) * hsumP - polyOfReal (polyRe P) * hC8 -
            Polynomial.C Complex.I * polyOfReal (polyIm P) * hC8
        have hae := congrArg (Polynomial.aeval ((α⁻¹ : ℂ) • A)) hP_id
        simp only [map_add, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul] at hae
        have h8 : ((2 ^ 3 : ℂ)⁻¹) • ((8 : ℂ) • Polynomial.aeval ((α⁻¹ : ℂ) • A) P) =
            Polynomial.aeval ((α⁻¹ : ℂ) • A) P := by rw [smul_smul]; norm_num
        rw [← h8, hae]
        congr 1
        let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
          { toFun := fun p ↦ (p 0, p 1, p 2),
            invFun := fun t i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2.1 | ⟨2, _⟩ => t.2.2,
            left_inv := fun p ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _, _⟩ ↦ rfl }
        rw [← e3.symm.sum_comp]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [e3, Equiv.coe_fn_symm_mk, V0, φ0, w, Bool.false_eq_true, ↓reduceIte, one_smul,
          hre1, hre2, him1, him2, projPhaseGate_zero, OneMemClass.coe_one, blockExtract_one, h_pi,
          smul_add, smul_neg]
        abel
      rw [hzero_err, sub_self, norm_zero]
      positivity
    · simp [C, oracleCount_selectProjPhaseCircuit]
    · simp [C, ctrlOracleCount_selectProjPhaseCircuit]
    · simp only [C, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
        elemCount_cons_elemGate1, OracleCircuit.elemCount_nil, elemCount_lcuHadamardCircuit]
      have hs := elemCount_selectProjPhaseCircuit (k := a + n) a 3 n φ0
      omega
  | succ m =>
    obtain ⟨bigBit, φ_last, Ψ_loop, hsched⟩ := exists_qsvt_complex_schedule P hdeg hbd
    let V : (Fin 3 → Bool) → Gate (a + n) := fun p ↦
      qsvtDefParityGate a n (star U) (Ψ_loop p) *
      (if p 1 = bigBit then U else 1) *
      projPhaseGate a n (φ_last p)
    let Utilde : Gate (a + 3 + n) :=
      lcuHadamardGate a 3 n * selectGate a 3 n V * lcuWeightGate a 3 n w hw *
        lcuHadamardGate a 3 n
    let C : OracleCircuit (a + n) ((a + 3 + n) + (3 + a + 1)) :=
      OracleCircuit.mapWires (Fin.castAddEmb (3 + a + 1)) (lcuHadamardCircuit a 3 n) ++
      [elemGate1 gateS (Fin.castAdd (3 + a + 1) (lcuWire a 3 n 0))] ++
      selectProjPhaseCircuit a 3 n φ_last ++
      sharedCtrlUStep a 3 n 1 bigBit ++
      qsvtSharedLoop a 3 n m Ψ_loop ++
      OracleCircuit.mapWires (Fin.castAddEmb (3 + a + 1)) (lcuHadamardCircuit a 3 n)
    refine ⟨Utilde, C, ?_, ?_, ?_, ?_, ?_⟩
    · have hmid_sel :
          selectGate a 3 n (fun p ↦ qsvtDefParityGate a n (star U) (Ψ_loop p)) *
          selectGate a 3 n (fun p ↦ if p 1 = bigBit then U else 1) *
          selectGate a 3 n (fun p ↦ projPhaseGate a n (φ_last p)) =
          selectGate a 3 n V := by
        rw [selectGate_mul, selectGate_mul]
      have hsel_impl : ImplementsWithAncillas
          (OracleCircuit.toCircuit U
            (selectProjPhaseCircuit a 3 n φ_last ++ sharedCtrlUStep a 3 n 1 bigBit ++
              qsvtSharedLoop a 3 n m Ψ_loop))
          (selectGate a 3 n V) := by
        simp only [OracleCircuit.toCircuit_append]
        rw [← hmid_sel]
        simpa only [mul_assoc] using ((implements_selectProjPhaseCircuit U a 3 n φ_last).append
          (implements_sharedCtrlUStep a 3 n U 1 bigBit)).append
          (implements_qsvtSharedLoop a 3 n U m Ψ_loop)
      simp only [C, Utilde, OracleCircuit.toCircuit_append, List.append_assoc] at hsel_impl ⊢
      have h12 := hlcuH_impl.append hlcuS_impl
      have h123 := h12.append hsel_impl
      have h1234 := h123.append hlcuH_impl
      simpa [List.append_assoc, mul_assoc] using h1234
    · rw [isBlockEncoding_iff]
      refine ⟨zero_lt_one, by positivity, ?_⟩
      rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul]
      have herr := hsched U A hA hAnorm hU
      dsimp only at herr
      exact herr.trans (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)) hδ])
    · simp only [C, OracleCircuit.oracleCount_append, OracleCircuit.oracleCount_mapWires,
        oracleCount_cons_elemGate1, OracleCircuit.oracleCount_nil,
        oracleCount_selectProjPhaseCircuit, oracleCount_qsvtSharedLoop,
        oracleCount_lcuHadamardCircuit, oracleCount_sharedCtrlUStep]
      omega
    · simp only [C, OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
        ctrlOracleCount_cons_elemGate1, OracleCircuit.ctrlOracleCount_nil,
        ctrlOracleCount_selectProjPhaseCircuit, ctrlOracleCount_qsvtSharedLoop,
        ctrlOracleCount_lcuHadamardCircuit, ctrlOracleCount_sharedCtrlUStep]
      omega
    · simp only [C, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
        elemCount_cons_elemGate1, OracleCircuit.elemCount_nil, elemCount_lcuHadamardCircuit]
      have hsc := elemCount_sharedCtrlUStep a 3 n 1 bigBit
      have h1 := elemCount_selectProjPhaseCircuit (k := a + n) a 3 n φ_last
      have h2 := elemCount_qsvtSharedLoop a 3 n m Ψ_loop
      have hmul : (m + 1) * (2 ^ 3 * (68 * 3 + 34 * a + 6)) =
          8 * (m + 1) * (34 * a + 210) := by ring
      have h1' : 2 ^ 3 * (68 * 3 + 34 * a + 6) = 8 * (34 * a + 210) := by ring
      have hstep : 8 * (m + 1 + 1) * (34 * a + 210) =
          8 * (m + 1) * (34 * a + 210) + 8 * (34 * a + 210) := by ring
      omega

/-- **Real-valued `a + 2`-ancilla QSVT (`main.tex:148-149`, GSLW19 Theorem 56)**:
for any real polynomial `P : ℝ[X]` of degree `≤ d` satisfying `|P(x)| ≤ 1 / 2` on `[-1, 1]`,
only `a + 2` block-encoding ancillas are needed (saving one LCU ancilla qubit, used in
Eq. `\label{eq:real-ntca}`). -/
theorem lemma_qsvt_real {a n d : ℕ} {α ε δ : ℝ} (U : Gate (a + n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (hA : A.IsHermitian)
    (hAnorm : ‖A‖ ≤ α) (hU : IsBlockEncoding α a ε U A)
    (P : ℝ[X]) (hdeg : P.natDegree ≤ d)
    (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1 / 2) (hδ : 0 ≤ δ) :
    ∃ (Utilde : Gate (a + 2 + n))
      (C : OracleCircuit (a + n) ((a + 2 + n) + (2 + a + 1))),
      ImplementsWithAncillas (OracleCircuit.toCircuit U C) Utilde ∧
      IsBlockEncoding 1 (a + 2)
        (4 * (d : ℝ) * Real.sqrt (ε / α) + (2 ^ n : ℝ) * δ) Utilde
        (Polynomial.aeval ((α⁻¹ : ℂ) • A) (polyOfReal P)) ∧
      OracleCircuit.oracleCount C ≤ d ∧
      OracleCircuit.ctrlOracleCount C ≤ 1 ∧
      OracleCircuit.elemCount C ≤ 4 * (d + 1) * (34 * a + 142) + 8 := by
  set w : (Fin 2 → Bool) → ℂ := fun _ ↦ 1
  have hw : ∀ p, ‖w p‖ = 1 := fun _ ↦ by simp [w]
  have hw_one : lcuWeightGate a 2 n w hw = 1 := by
    apply Subtype.ext; ext y x
    simp [lcuWeightGate_apply, w, OneMemClass.coe_one, Matrix.one_apply]
  have hlcuH_impl : ImplementsWithAncillas (s := 2 + a + 1)
      (OracleCircuit.toCircuit U
        (OracleCircuit.mapWires (Fin.castAddEmb (2 + a + 1)) (lcuHadamardCircuit a 2 n)))
      (lcuHadamardGate a 2 n) := by
    have h0 : ImplementsWithAncillas (s := 0)
        (OracleCircuit.toCircuit U (lcuHadamardCircuit a 2 n)) (lcuHadamardGate a 2 n) :=
      implementsWithAncillas_zero (matrix_lcuHadamardCircuit U a 2 n)
    have hpad := h0.padAncillas (Nat.zero_le (2 + a + 1))
    have hemb : Fin.castLEEmb (Nat.add_le_add_left (Nat.zero_le (2 + a + 1)) (a + 2 + n)) =
        Fin.castAddEmb (2 + a + 1) := by ext i; rfl
    simpa only [OracleCircuit.toCircuit_mapWires, hemb] using hpad
  cases d with
  | zero =>
    set Qe : ℝ[X] := C 2 * polyEvenPart P
    have hbd_e : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |Qe.eval x| ≤ 1 := fun x hx ↦ by
      have hnx : -x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      simp only [Qe, Polynomial.eval_mul, Polynomial.eval_C, eval_polyEvenPart]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_div,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have htri :=
        (abs_add_le (P.eval x) (P.eval (-x))).trans (add_le_add (hbd x hx) (hbd (-x) hnx))
      linarith
    have hQe_deg : Qe.natDegree ≤ 0 :=
      (Polynomial.natDegree_C_mul_le 2 _).trans (by simpa using natDegree_polyEvenPart_le hdeg)
    obtain ⟨Φ_e, R_e, _, _, _, hΦ_e, hΦ_e_neg, hsum_e⟩ :=
      exists_qsp_phases_of_real_poly 0 Qe hQe_deg
        (hasParity_C_mul 2 (hasParity_polyEvenPart P)) hbd_e
    let φ0 : (Fin 2 → Bool) → ℝ := fun p ↦
      match p 0, p 1 with
      | false, false => Φ_e 0
      | false, true  => -(Φ_e 0)
      | true,  false => 0
      | true,  true  => Real.pi
    let V0 : (Fin 2 → Bool) → Gate (a + n) := fun p ↦ projPhaseGate a n (φ0 p)
    let Utilde : Gate (a + 2 + n) :=
      lcuHadamardGate a 2 n * selectGate a 2 n V0 * lcuWeightGate a 2 n w hw *
        lcuHadamardGate a 2 n
    let C : OracleCircuit (a + n) ((a + 2 + n) + (2 + a + 1)) :=
      OracleCircuit.mapWires (Fin.castAddEmb (2 + a + 1)) (lcuHadamardCircuit a 2 n) ++
      selectProjPhaseCircuit a 2 n φ0 ++
      OracleCircuit.mapWires (Fin.castAddEmb (2 + a + 1)) (lcuHadamardCircuit a 2 n)
    refine ⟨Utilde, C, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [C, Utilde, hw_one, mul_one, OracleCircuit.toCircuit_append]
      simpa only [mul_assoc] using
        (hlcuH_impl.append (implements_selectProjPhaseCircuit U a 2 n φ0)).append hlcuH_impl
    · rw [isBlockEncoding_iff]
      refine ⟨zero_lt_one, by positivity, ?_⟩
      rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul, blockExtract_lcuGate]
      have h_pi : blockExtract a n (projPhaseGate a n Real.pi : Matrix _ _ ℂ) = -1 := by
        ext y x
        simp only [blockExtract_apply, projPhaseGate_apply, Matrix.neg_apply, Matrix.one_apply,
          (zeroAncEmbed_injective a n).eq_iff, splitBitsEquiv_zeroAncEmbed, ↓reduceIte]
        split_ifs
        · rw [mul_comm, Complex.exp_pi_mul_I]
        · simp
      have hR0 : ∀ (Φ : Fin 1 → ℝ) (R : ℂ[X]),
          (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval Φ x 0 0 = R.eval (x : ℂ)) →
          blockExtract a n (projPhaseGate a n (Φ 0) : Matrix _ _ ℂ) =
            Polynomial.aeval ((α⁻¹ : ℂ) • A) R := by
        intro Φ R hR
        have h := qsvt_defParity_robust (d := 0) U A hA hAnorm hU Φ R hR
        simp only [qsvtDefParityGate_zero, Nat.cast_zero, mul_zero, zero_mul] at h
        exact sub_eq_zero.mp (norm_le_zero_iff.mp h)
      have he1 := hR0 Φ_e R_e hΦ_e
      have he2 := hR0 (fun i ↦ -Φ_e i) (polyConj R_e)
        (fun x hx ↦ by rw [polyConj_eval_ofReal]; exact hΦ_e_neg x hx)
      have hpe : R_e + polyConj R_e = Polynomial.C 4 * polyOfReal P := by
        have h1 := poly_add_polyConj_eq (Q := Qe) (fun x hx ↦ by
          rw [← hΦ_e_neg x hx, ← hΦ_e x hx]; exact hsum_e x hx)
        have hP_e : polyEvenPart P = P := by
          have := polyEvenPart_add_polyOddPart P
          rw [polyOddPart_eq_zero_of_deg_zero hdeg, add_zero] at this; exact this
        rw [h1]
        simp only [Qe, hP_e, polyOfReal_mul, polyOfReal_C]
        rw [← mul_assoc, ← map_mul]; norm_num
      have hsum2 : ∑ p : Fin 2 → Bool, w p • blockExtract a n (V0 p : Matrix _ _ ℂ) =
          Polynomial.aeval ((α⁻¹ : ℂ) • A) (R_e + polyConj R_e) := by
        let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
          { toFun := fun p ↦ (p 0, p 1),
            invFun := fun t i ↦ match i with | ⟨0, _⟩ => t.1 | ⟨1, _⟩ => t.2,
            left_inv := fun p ↦ by ext i; fin_cases i <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [← e2.symm.sum_comp]
        simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
        simp only [e2, Equiv.coe_fn_symm_mk, w, V0, φ0, one_smul, map_add, he1, he2,
          projPhaseGate_zero, OneMemClass.coe_one, blockExtract_one, h_pi]
        abel
      rw [hsum2, hpe, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
        one_mul, smul_smul]
      have h4 : ((2 ^ 2 : ℂ)⁻¹) * (4 : ℂ) = 1 := by norm_num
      rw [h4, one_smul, sub_self, norm_zero]
      positivity
    · simp [C, oracleCount_selectProjPhaseCircuit]
    · simp [C, ctrlOracleCount_selectProjPhaseCircuit]
    · simp only [C, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
        elemCount_lcuHadamardCircuit]
      have hs := elemCount_selectProjPhaseCircuit (k := a + n) a 2 n φ0
      omega
  | succ m =>
    obtain ⟨bigBit, φ_last, Ψ_loop, hsched⟩ := exists_qsvt_real_schedule P hdeg hbd
    let V : (Fin 2 → Bool) → Gate (a + n) := fun p ↦
      qsvtDefParityGate a n (star U) (Ψ_loop p) *
      (if p 0 = bigBit then U else 1) *
      projPhaseGate a n (φ_last p)
    let Utilde : Gate (a + 2 + n) :=
      lcuHadamardGate a 2 n * selectGate a 2 n V * lcuWeightGate a 2 n w hw *
        lcuHadamardGate a 2 n
    let C : OracleCircuit (a + n) ((a + 2 + n) + (2 + a + 1)) :=
      OracleCircuit.mapWires (Fin.castAddEmb (2 + a + 1)) (lcuHadamardCircuit a 2 n) ++
      selectProjPhaseCircuit a 2 n φ_last ++
      sharedCtrlUStep a 2 n 0 bigBit ++
      qsvtSharedLoop a 2 n m Ψ_loop ++
      OracleCircuit.mapWires (Fin.castAddEmb (2 + a + 1)) (lcuHadamardCircuit a 2 n)
    refine ⟨Utilde, C, ?_, ?_, ?_, ?_, ?_⟩
    · have hmid_sel :
          selectGate a 2 n (fun p ↦ qsvtDefParityGate a n (star U) (Ψ_loop p)) *
          selectGate a 2 n (fun p ↦ if p 0 = bigBit then U else 1) *
          selectGate a 2 n (fun p ↦ projPhaseGate a n (φ_last p)) =
          selectGate a 2 n V := by
        rw [selectGate_mul, selectGate_mul]
      have hsel_impl : ImplementsWithAncillas
          (OracleCircuit.toCircuit U
            (selectProjPhaseCircuit a 2 n φ_last ++ sharedCtrlUStep a 2 n 0 bigBit ++
              qsvtSharedLoop a 2 n m Ψ_loop))
          (selectGate a 2 n V) := by
        simp only [OracleCircuit.toCircuit_append]
        rw [← hmid_sel]
        simpa only [mul_assoc] using ((implements_selectProjPhaseCircuit U a 2 n φ_last).append
          (implements_sharedCtrlUStep a 2 n U 0 bigBit)).append
          (implements_qsvtSharedLoop a 2 n U m Ψ_loop)
      simp only [C, Utilde, hw_one, mul_one, OracleCircuit.toCircuit_append,
        List.append_assoc] at hsel_impl ⊢
      have h12 := hlcuH_impl.append hsel_impl
      have h123 := h12.append hlcuH_impl
      simpa [List.append_assoc, mul_assoc] using h123
    · rw [isBlockEncoding_iff]
      refine ⟨zero_lt_one, by positivity, ?_⟩
      rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul]
      have herr := hsched U A hA hAnorm hU
      dsimp only at herr
      exact herr.trans (by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)) hδ])
    · simp only [C, OracleCircuit.oracleCount_append, OracleCircuit.oracleCount_mapWires,
        oracleCount_selectProjPhaseCircuit, oracleCount_qsvtSharedLoop,
        oracleCount_lcuHadamardCircuit, oracleCount_sharedCtrlUStep]
      omega
    · simp only [C, OracleCircuit.ctrlOracleCount_append, OracleCircuit.ctrlOracleCount_mapWires,
        ctrlOracleCount_selectProjPhaseCircuit, ctrlOracleCount_qsvtSharedLoop,
        ctrlOracleCount_lcuHadamardCircuit, ctrlOracleCount_sharedCtrlUStep]
      omega
    · simp only [C, OracleCircuit.elemCount_append, OracleCircuit.elemCount_mapWires,
        elemCount_lcuHadamardCircuit]
      have hsc := elemCount_sharedCtrlUStep a 2 n 0 bigBit
      have h1 := elemCount_selectProjPhaseCircuit (k := a + n) a 2 n φ_last
      have h2 := elemCount_qsvtSharedLoop a 2 n m Ψ_loop
      have hmul : (m + 1) * (2 ^ 2 * (68 * 2 + 34 * a + 6)) =
          4 * (m + 1) * (34 * a + 142) := by ring
      have h1' : 2 ^ 2 * (68 * 2 + 34 * a + 6) = 4 * (34 * a + 142) := by ring
      have hstep : 4 * (m + 1 + 1) * (34 * a + 142) =
          4 * (m + 1) * (34 * a + 142) + 4 * (34 * a + 142) := by ring
      omega

/-! ### Case-1 Counterexample for Lemma 3 without `‖A‖ ≤ α` (`main.tex:140-147`) -/

/-- **Formalization Note (Case-1 disproof for Lemma 3, `main.tex:140-147`)**:
Without the contraction hypothesis `‖A‖ ≤ α` (`‖A / α‖ ≤ 1`), the literal statement of Lemma 3 in
`arXiv:2107.10764` is false. Concretely, for `n = 1`, `a = 0`, `U = I`, `α = 1`, `ε = 1`,
`A = 2 I` (Hermitian, `(1, 0, 1)`-block-encoded by `I`), `d = 8`, `P(x) = (1/4) x^8`
(`|P(x)| ≤ 1/4` on `[-1, 1]`), and `δ = 0`, we have `P(A / α) = 64 I`, so no unitary `Utilde`
on `0 + 3 + 1` qubits can be a `(1, 3, 4 * 8 * √(1 / 1) + 2 * 0)`-block-encoding of `P(A / α)`. -/
theorem lemma_qsvt_counterexample_without_norm_bound :
    let A : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := (2 : ℂ) • 1
    let P : ℂ[X] := C (1 / 4 : ℂ) * X ^ 8
    A.IsHermitian ∧
    IsBlockEncoding 1 0 1 (1 : Gate (0 + 1)) A ∧
    P.natDegree ≤ 8 ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ‖P.eval (x : ℂ)‖ ≤ 1 / 4) ∧
    ¬∃ Utilde : Gate (0 + 3 + 1),
      IsBlockEncoding 1 (0 + 3) (4 * (8 : ℝ) * Real.sqrt (1 / 1) + (2 ^ 1 : ℝ) * 0) Utilde
        (Polynomial.aeval (((1 : ℝ)⁻¹ : ℂ) • A) P) := by
  intro A P
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold A Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  · rw [isBlockEncoding_iff]
    refine ⟨zero_lt_one, zero_le_one, ?_⟩
    rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul]
    have hsub : A - blockExtract 0 1 ((1 : Gate (0 + 1)) : Matrix _ _ ℂ) = 1 := by
      simp only [A, OneMemClass.coe_one, blockExtract_one]
      ext y x
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      split_ifs <;> ring
    rw [hsub, ← Matrix.l2_opNorm_toEuclideanCLM]
    exact l2OpNorm_gate_le_one (1 : Gate 1)
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simp
  · intro x hx
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hx1 : |x| ≤ 1 := abs_le.mpr hx
    have hpow : |x| ^ 8 ≤ 1 := pow_le_one₀ (abs_nonneg x) hx1
    have hnorm4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hnorm4]
    linarith
  · rintro ⟨Utilde, hbe⟩
    obtain ⟨_, _, hnorm⟩ := isBlockEncoding_iff.mp hbe
    rw [Matrix.l2_opNorm_toEuclideanCLM, Complex.ofReal_one, one_smul] at hnorm
    have haeval : Polynomial.aeval ((1 : ℂ)⁻¹ • A) P = (64 : ℂ) • 1 := by
      simp only [P, A, inv_one, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_pow, one_pow, one_mul, mul_smul_comm, mul_one,
        smul_smul]
      norm_num
    rw [haeval] at hnorm
    have h64 : ‖(64 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ = 64 := by
      rw [norm_smul, Complex.norm_ofNat]
      have h1 : ‖(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ = 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]; simp
      rw [h1, mul_one]
    have hU1 : ‖blockExtract (0 + 3) 1 (Utilde : Matrix _ _ ℂ)‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM]
      exact l2OpNorm_blockExtract_gate_le_one (0 + 3) 1 Utilde
    have htri : ‖(64 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)‖ -
        ‖blockExtract (0 + 3) 1 (Utilde : Matrix _ _ ℂ)‖ ≤
        ‖(64 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) -
          blockExtract (0 + 3) 1 (Utilde : Matrix _ _ ℂ)‖ := norm_sub_norm_le _ _
    have hrhs : 4 * (8 : ℝ) * Real.sqrt (1 / 1) + (2 ^ 1 : ℝ) * 0 = 32 := by norm_num
    linarith

end Papers.arxiv_2107_10764
