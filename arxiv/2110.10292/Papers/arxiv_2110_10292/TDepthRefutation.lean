module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vlad Gheorghiu, Michele Mosca, Priyanka
   Mukhopadhyay, "T-count and T-depth of any multi-qubit unitary", arXiv:2110.10292,
   https://arxiv.org/abs/2110.10292, DOI: https://doi.org/10.1038/s41534-022-00651-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2110_10292.Algorithm
public import Papers.arxiv_2110_10292.Clifford
public import Papers.arxiv_2110_10292.CliffordStructure
public import Papers.arxiv_2110_10292.Pauli
public import Papers.arxiv_2110_10292.TCount
public import Papers.arxiv_2110_10292.TDepth

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symbolic Pigeonhole Refutation of Fact A.3 / Theorem A.1 at $n = 7$ and Witnesses

This module proves the irreparable Case-2 refutation at $n = 7$ for Appendix A.4 (`main.tex`
L943–975) of Gheorghiu, Mosca, and Mukhopadhyay, *"T-count and T-depth of any multi-qubit
unitary"* (`arXiv:2110.10292`), together with non-degenerate multi-qubit witnesses:

* For every invertible binary matrix $A \in \mathrm{SL}_n(\mathbb{F}_2)$, the T-depth-1 diagonal
  unitary $U_A = C_A^{-1} T^{\otimes n} C_A \in \mathbb{V}_n^{\mathrm{full}}$ satisfies
  third-difference coset injectivity modulo $U(1) \cdot \mathcal{C}_n$:
  $U_B^\dagger U_A \in U(1) \cdot \mathcal{C}_n \implies \mathrm{rowSet}(A) = \mathrm{rowSet}(B)$
  (`diagBasisUnitary_coset_inj`).
* Counting $|\mathrm{SL}_n(\mathbb{F}_2)| = \prod_{k=0}^{n-1} (2^n - 2^k)$ (`card_sl_zmod2`) yields
  at least $|\mathrm{SL}_7(\mathbb{F}_2)| / 7! = 32{,}509{,}919{,}232 > 501{,}645{,}312 =
  2 \cdot 7 \cdot 12^7$ distinct $U(1)\cdot\mathcal{C}_7$-cosets of T-depth-1 unitaries.
* Consequently:
  1. `not_exists_tDepthOne_generating_set_card_le`: no finite set $V \subset \mathcal{U}_7$ of
     size $\le 2 \cdot 7 \cdot 12^7$ generates $\mathbb{V}_7^{\mathrm{full}}$ modulo
     $U(1) \cdot \mathcal{C}_7$.
  2. `fact_Vn_fullTDepthOneSet_false`: Fact A.3 fails on
     $\mathbb{V}_7^{\mathrm{full}}$.
  3. `claim_dense_constructiveVn_false`: Theorem A.1 fails on
     Definition A.1's $\mathbb{V}_7^{\mathrm{constr}}$ under every choice of Clifford table.
* `witness_two_qubit_exact_tCount_tDepth_one`: non-degenerate 2-qubit joint-hypothesis witness
  $W_2 = T_{(0)} \mathrm{CNOT}_{(0,1)}$.

## Main definitions

* `Papers.arxiv_2110_10292.rowSet`: unordered set of rows of $A \in \mathrm{SL}_n(\mathbb{F}_2)$.
* `Papers.arxiv_2110_10292.diagBasisUnitary`: T-depth-1 diagonal unitary
  $U_A = C_A^{-1} T^{\otimes n} C_A$.

## Main results

* `Papers.arxiv_2110_10292.diagBasisUnitary_coset_inj`: coset injectivity modulo
  $U(1) \cdot \mathcal{C}_n$.
* `Papers.arxiv_2110_10292.card_sl_zmod2`: $|\mathrm{SL}_n(\mathbb{F}_2)| =
  \prod_{k < n} (2^n - 2^k)$.
* `Papers.arxiv_2110_10292.not_exists_tDepthOne_generating_set_card_le`,
  `Papers.arxiv_2110_10292.fact_Vn_fullTDepthOneSet_false`,
  `Papers.arxiv_2110_10292.claim_dense_constructiveVn_false`: Case-2 refutations at $n = 7$.
* `Papers.arxiv_2110_10292.witness_two_qubit_exact_tCount_tDepth_one`: 2-qubit witness.
-/

public section

namespace Papers.arxiv_2110_10292

open Matrix Finset Cslib.Quantum

/-- Unordered set of rows of an invertible binary matrix $A \in \mathrm{SL}_n(\mathbb{F}_2)$. -/
def rowSet {n : ℕ} (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    Finset (Fin n → ZMod 2) :=
  univ.image fun i : Fin n ↦ A.1 i

/-- T-depth-1 diagonal unitary $U_A = C_A^{-1} T^{\otimes n} C_A$ associated to
$A \in \mathrm{SL}_n(\mathbb{F}_2)$. -/
noncomputable def diagBasisUnitary {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) : Gate n :=
  (linearPermGate A)⁻¹ * parallelTLayer (fun _ ↦ TGateChoice.t) * linearPermGate A

theorem diagBasisUnitary_mem_fullTDepthOneSet {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
    diagBasisUnitary A ∈ fullTDepthOneSet n := by
  rw [mem_fullTDepthOneSet_iff]
  refine ⟨(linearPermGate A)⁻¹, fun _ ↦ TGateChoice.t,
    (cliffordGroup n).inv_mem (linearPermGate_mem_cliffordGroup A),
    ⟨⟨0, by omega⟩, TGateChoice.noConfusion⟩, ?_⟩
  simp [diagBasisUnitary]

private lemma diagBasisUnitary_apply {n : ℕ}
    (A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) (y x : Fin n → Bool) :
    (diagBasisUnitary A).val y x =
      if y = x then tPhase ^ (∑ i : Fin n, (A.1 i ⬝ᵥ bitVecEquiv n x).val) else 0 := by
  let AM : Matrix (Fin n) (Fin n) (ZMod 2) := A.1
  have hlin_apply : ∀ u v : Fin n → Bool, (linearPermGate A).val u v =
      if u = (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n v) then 1 else 0 := fun u v ↦ by
    rw [linearPermGate_apply]
    have hiff : bitVecEquiv n u = AM *ᵥ bitVecEquiv n v ↔
        u = (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n v) :=
      (Equiv.eq_symm_apply (bitVecEquiv n)).symm
    rw [if_congr hiff rfl rfl]
  have hinv_apply : ∀ u v : Fin n → Bool, ((linearPermGate A)⁻¹).val u v =
      if v = (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n u) then 1 else 0 := fun u v ↦ by
    have hinv : ((linearPermGate A)⁻¹).val = (linearPermGate A).valᴴ := by
      simp [star_eq_conjTranspose]
    rw [hinv, conjTranspose_apply, hlin_apply]
    split_ifs <;> simp
  let ay : Fin n → Bool := (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n y)
  let ax : Fin n → Bool := (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n x)
  rw [diagBasisUnitary]
  simp only [Submonoid.coe_mul, Matrix.mul_apply, hinv_apply, parallelTLayer_apply, hlin_apply]
  rw [Finset.sum_eq_single ax
    (fun v _ hv ↦ by
      have hv' : v ≠ (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n x) := hv
      simp only [hv', ↓reduceIte, mul_zero])
    (by simp)]
  rw [Finset.sum_eq_single ay
    (fun u _ hu ↦ by
      have hu' : u ≠ (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n y) := hu
      simp only [hu', ↓reduceIte, zero_mul])
    (by simp)]
  have hay_eq_self : ay = (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n y) := rfl
  have hax_eq_self : ax = (bitVecEquiv n).symm (AM *ᵥ bitVecEquiv n x) := rfl
  rw [← hay_eq_self, ← hax_eq_self]
  simp only [↓reduceIte, one_mul, mul_one]
  have hay_eq_ax : (ay = ax) ↔ y = x := by
    constructor
    · intro h
      have h1 : AM *ᵥ bitVecEquiv n y = AM *ᵥ bitVecEquiv n x :=
        (bitVecEquiv n).symm.injective h
      have h2 := congrArg ((A⁻¹).1 *ᵥ ·) h1
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h2
      have hmul : (A⁻¹).1 * AM = 1 := by
        have hinv : ((A⁻¹ * A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
            Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by
          rw [inv_mul_cancel]; rfl
        exact hinv
      rw [hmul, Matrix.one_mulVec, Matrix.one_mulVec] at h2
      exact (bitVecEquiv n).injective h2
    · intro h; subst h; rfl
  by_cases h : y = x
  · subst h
    simp only [↓reduceIte, hay_eq_ax.mpr rfl]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hbi : bitVecEquiv n ax i = AM i ⬝ᵥ bitVecEquiv n y := by
      change (bitVecEquiv n ((bitVecEquiv n).symm _)) i = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [← hbi, bitVecEquiv_apply]
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    cases ax i <;> simp [hv1]
  · have hne : ay ≠ ax := fun heq ↦ h (hay_eq_ax.mp heq)
    simp [h, hne]

private lemma tPhase_zpow_eq_one_iff (k : ℤ) : tPhase ^ k = 1 ↔ (8 : ℤ) ∣ k := by
  have hexp : tPhase ^ k = Complex.exp ((((k : ℝ) * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    rw [tPhase_eq, ← Complex.exp_int_mul]
    congr 1; push_cast; ring
  rw [hexp, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    have him := congrArg Complex.im hm
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero, Complex.intCast_re,
      Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    have hreal : (k : ℝ) = (8 * m : ℤ) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      push_cast
      have hmul : (k : ℝ) * Real.pi = (8 * (m : ℝ)) * Real.pi := by linarith
      exact mul_right_cancel₀ hpi hmul
    exact ⟨m, by exact_mod_cast hreal⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast; ring

private lemma tPhase_ne_zero : tPhase ≠ 0 := by
  rw [tPhase_eq]; exact Complex.exp_ne_zero _

private lemma star_tPhase_eq_inv : star tPhase = tPhase⁻¹ :=
  (inv_eq_of_mul_eq_one_right tPhase_mul_star).symm

private lemma neg_one_pow_zmod2_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  have hadd : ∀ a b : ZMod 2, (a + b).val = if a = b then 0 else 1 := by decide
  have hz2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;>
    simp [hadd, hv0, hv1]

private lemma pauliMat_entry_zmod2 {n : ℕ} (P : PauliLabel n) :
    ∃ (a c : Fin n → ZMod 2) (γ : ℂ), γ ≠ 0 ∧
      ∀ u v : Fin n → Bool,
        pauliMat P u v =
          if bitVecEquiv n u = bitVecEquiv n v + a then
            γ * (-1 : ℂ) ^ (c ⬝ᵥ bitVecEquiv n v).val
          else 0 := by
  let a : Fin n → ZMod 2 := fun i ↦ match P i with
    | .I => 0 | .Z => 0 | .X => 1 | .Y => 1
  let c : Fin n → ZMod 2 := fun i ↦ match P i with
    | .I => 0 | .X => 0 | .Z => 1 | .Y => 1
  let γi : Fin n → ℂ := fun i ↦ match P i with
    | .Y => Complex.I | _ => 1
  refine ⟨a, c, ∏ i : Fin n, γi i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by
      cases hP : P i <;> simp [γi, hP]
  · intro u v
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hfactor : ∀ i : Fin n,
        (P i).toMatrix (u i) (v i) =
          if bitVecEquiv n u i = bitVecEquiv n v i + a i then
            γi i * (-1 : ℂ) ^ (c i * bitVecEquiv n v i).val
          else 0 := fun i ↦ by
      cases hP : P i <;> cases hu : u i <;> cases hv : v i <;>
        simp [hP, hu, hv, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliY_apply,
          Cslib.Quantum.pauliZ_apply, a, c, γi, bitVecEquiv_apply, h11, hv0, hv1]
    rw [pauliMat_apply]
    have hprod_eq : (∏ i : Fin n, (P i).toMatrix (u i) (v i)) =
        ∏ i : Fin n, (if bitVecEquiv n u i = bitVecEquiv n v i + a i then
          γi i * (-1 : ℂ) ^ (c i * bitVecEquiv n v i).val else 0) :=
      Finset.prod_congr rfl fun i _ ↦ hfactor i
    rw [hprod_eq]
    by_cases h : bitVecEquiv n u = bitVecEquiv n v + a
    · simp only [h, ↓reduceIte, Pi.add_apply]
      calc ∏ i : Fin n, (γi i * (-1 : ℂ) ^ (c i * bitVecEquiv n v i).val)
          = (∏ i : Fin n, γi i) * ∏ i : Fin n, (-1 : ℂ) ^ (c i * bitVecEquiv n v i).val :=
            Finset.prod_mul_distrib
        _ = (∏ i : Fin n, γi i) * (-1 : ℂ) ^ (c ⬝ᵥ bitVecEquiv n v).val := by
            congr 1
            rw [dotProduct]
            suffices ∀ S : Finset (Fin n),
                ∏ i ∈ S, (-1 : ℂ) ^ (c i * bitVecEquiv n v i).val =
                  (-1 : ℂ) ^ (∑ i ∈ S, c i * bitVecEquiv n v i).val from this univ
            intro S
            induction S using Finset.induction_on with
            | empty => simp
            | @insert j s hj ih =>
              rw [Finset.prod_insert hj, Finset.sum_insert hj, neg_one_pow_zmod2_add, ih]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, bitVecEquiv n u i ≠ bitVecEquiv n v i + a i := by
        by_contra hall; push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])

private lemma delta3_zmod2_val (a b c : ZMod 2) :
    (((a + b + c).val : ℤ) - (a + b).val - (a + c).val - (b + c).val +
      a.val + b.val + c.val - (0 : ZMod 2).val) =
      4 * ((a * b * c).val : ℤ) := by
  revert a b c; decide

/-- Third-difference coset injectivity: if `diagBasisUnitary A` and `diagBasisUnitary B` lie in
the same $U(1) \cdot \mathcal{C}_n$-coset, then $A$ and $B$ have the exact same unordered set of
rows (`rowSet A = rowSet B`). -/
theorem diagBasisUnitary_coset_inj {n : ℕ}
    {A B : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)}
    (hcoset : ∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
      ((diagBasisUnitary B)⁻¹ * diagBasisUnitary A).val =
        Complex.exp (Complex.I * φ) • C.val) :
    rowSet A = rowSet B := by
  let D : Gate n := (diagBasisUnitary B)⁻¹ * diagBasisUnitary A
  let f : (Fin n → ZMod 2) → ℤ := fun v ↦
    (∑ i : Fin n, ((A.1 i ⬝ᵥ v).val : ℤ)) - (∑ i : Fin n, ((B.1 i ⬝ᵥ v).val : ℤ))
  have hD_apply : ∀ u v : Fin n → Bool,
      D.val u v = if u = v then tPhase ^ f (bitVecEquiv n v) else 0 := fun u v ↦ by
    have hBinv : ((diagBasisUnitary B)⁻¹).val = (diagBasisUnitary B).valᴴ := by
      simp [star_eq_conjTranspose]
    simp only [D, Submonoid.coe_mul, Matrix.mul_apply, hBinv, conjTranspose_apply,
      diagBasisUnitary_apply]
    rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [hwu]) (by simp)]
    by_cases h : u = v
    · subst h; simp only [↓reduceIte, star_pow, star_tPhase_eq_inv, inv_pow]
      rw [← zpow_natCast tPhase, ← zpow_natCast tPhase, ← _root_.zpow_neg,
        ← zpow_add₀ tPhase_ne_zero]
      congr 1
      dsimp only [f]; push_cast; ring
    · simp [h]
  have hnorm : ∀ P : PauliLabel n, ∃ (b : Bool) (P' : PauliLabel n),
      D.val * pauliMat P * D.valᴴ = (if b then (-1 : ℂ) else 1) • pauliMat P' :=
    (mem_u1_mul_cliffordGroup_iff_normalizes_pauli D).mp hcoset
  have hdiv8 : ∀ x y z : Fin n → ZMod 2,
      (8 : ℤ) ∣ (f (x + y + z) - f (x + y) - f (x + z) - f (y + z) +
        f x + f y + f z - f 0) := by
    intro x y z
    let xP : PauliLabel n := fun i ↦ if y i = 1 then .X else .I
    have hxP_apply : ∀ u v : Fin n → Bool,
        pauliMat xP u v = if bitVecEquiv n u = bitVecEquiv n v + y then 1 else 0 := fun u v ↦ by
      rw [pauliMat_apply]
      have hz2 : ∀ w : ZMod 2, w = 0 ∨ w = 1 := by decide
      have h11 : (1 + 1 : ZMod 2) = 0 := by decide
      have hcoord : ∀ i : Fin n,
          (xP i).toMatrix (u i) (v i) =
            if bitVecEquiv n u i = bitVecEquiv n v i + y i then 1 else 0 := fun i ↦ by
        dsimp only [xP]
        rcases hz2 (y i) with h0 | h1
        · cases hu : u i <;> cases hv : v i <;> simp [h0, hu, hv, bitVecEquiv_apply]
        · cases hu : u i <;> cases hv : v i <;>
            simp [h1, hu, hv, Cslib.Quantum.pauliX_apply, bitVecEquiv_apply, h11]
      have hprod : (∏ i : Fin n, (xP i).toMatrix (u i) (v i)) =
          ∏ i : Fin n, (if bitVecEquiv n u i = bitVecEquiv n v i + y i then (1 : ℂ) else 0) :=
        Finset.prod_congr rfl fun i _ ↦ hcoord i
      rw [hprod]
      by_cases h : bitVecEquiv n u = bitVecEquiv n v + y
      · simp only [h, ↓reduceIte]
        exact Finset.prod_eq_one fun i _ ↦ by simp
      · simp only [h, ↓reduceIte]
        have hex : ∃ i : Fin n, bitVecEquiv n u i ≠ bitVecEquiv n v i + y i := by
          by_contra hall; push Not at hall; exact h (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    obtain ⟨b, P', hP'⟩ := hnorm xP
    obtain ⟨a, c, γ, hγ, hP'ent⟩ := pauliMat_entry_zmod2 P'
    have hval : ∀ v : Fin n → ZMod 2,
        tPhase ^ (f (v + y) - f v) =
          (if b then (-1 : ℂ) else 1) *
            (if v + y = v + a then γ * (-1 : ℂ) ^ (c ⬝ᵥ v).val else 0) := fun v ↦ by
      let vb := (bitVecEquiv n).symm v
      let ub := (bitVecEquiv n).symm (v + y)
      have hent := congrFun₂ hP' ub vb
      have hLHS : (D.val * pauliMat xP * D.valᴴ) ub vb = tPhase ^ (f (v + y) - f v) := by
        simp only [Matrix.mul_apply, conjTranspose_apply, hD_apply]
        rw [Finset.sum_eq_single vb (fun w _ hw ↦ by simp [hw.symm]) (by simp)]
        rw [Finset.sum_eq_single ub (fun w _ hw ↦ by simp [hw.symm]) (by simp)]
        simp only [↓reduceIte, hxP_apply, ub, vb, Equiv.apply_symm_apply, mul_one]
        rw [star_zpow₀, star_tPhase_eq_inv, _root_.inv_zpow', ← zpow_add₀ tPhase_ne_zero,
          ← sub_eq_add_neg]
      rw [hLHS, Matrix.smul_apply, smul_eq_mul, hP'ent] at hent
      simpa [ub, vb, Equiv.apply_symm_apply] using hent
    have ha_eq_y : a = y := by
      have h0 := hval 0
      by_contra hne
      have hne' : (0 : Fin n → ZMod 2) + y ≠ 0 + a := by simpa using Ne.symm hne
      simp only [hne', ↓reduceIte, mul_zero] at h0
      exact zpow_ne_zero _ tPhase_ne_zero h0
    have hval' : ∀ v : Fin n → ZMod 2,
        tPhase ^ (f (v + y) - f v) =
          ((if b then (-1 : ℂ) else 1) * γ) * (-1 : ℂ) ^ (c ⬝ᵥ v).val := fun v ↦ by
      have hv := hval v
      rw [ha_eq_y] at hv
      simp only [↓reduceIte] at hv
      rw [hv]; ring
    have hratio : ∀ v : Fin n → ZMod 2,
        tPhase ^ ((f (v + z + y) - f (v + z)) - (f (v + y) - f v)) =
          (-1 : ℂ) ^ (c ⬝ᵥ z).val := fun v ↦ by
      have h1 := hval' (v + z)
      have h2 := hval' v
      have hdiv : tPhase ^ (f (v + z + y) - f (v + z)) / tPhase ^ (f (v + y) - f v) =
          (-1 : ℂ) ^ (c ⬝ᵥ z).val := by
        rw [h1, h2, dotProduct_add, neg_one_pow_zmod2_add]
        have hnv : (-1 : ℂ) ^ (c ⬝ᵥ v).val ≠ 0 := pow_ne_zero _ (by norm_num)
        cases b <;> (simp only [Bool.false_eq_true, ↓reduceIte]; field_simp [hγ, hnv])
      rwa [← zpow_sub₀ tPhase_ne_zero] at hdiv
    have heq := (hratio x).trans (hratio 0).symm
    have h1 : tPhase ^ (((f (x + z + y) - f (x + z)) - (f (x + y) - f x)) -
        ((f (0 + z + y) - f (0 + z)) - (f (0 + y) - f 0))) = 1 := by
      rw [zpow_sub₀ tPhase_ne_zero, heq, div_self (zpow_ne_zero _ tPhase_ne_zero)]
    have hidx : (((f (x + z + y) - f (x + z)) - (f (x + y) - f x)) -
        ((f (0 + z + y) - f (0 + z)) - (f (0 + y) - f 0))) =
        f (x + y + z) - f (x + y) - f (x + z) - f (y + z) + f x + f y + f z - f 0 := by
      have hxyz : x + z + y = x + y + z := by abel
      have hyz : (0 : Fin n → ZMod 2) + z + y = y + z := by abel
      rw [hxyz, hyz, zero_add, zero_add]
      ring
    rw [hidx] at h1
    exact (tPhase_zpow_eq_one_iff _).mp h1
  have hcubic : ∀ x y z : Fin n → ZMod 2,
      (∑ i : Fin n, (A.1 i ⬝ᵥ x) * (A.1 i ⬝ᵥ y) * (A.1 i ⬝ᵥ z)) =
      (∑ i : Fin n, (B.1 i ⬝ᵥ x) * (B.1 i ⬝ᵥ y) * (B.1 i ⬝ᵥ z)) := by
    intro x y z
    have hlin : ∀ M : Matrix (Fin n) (Fin n) (ZMod 2),
        let g : (Fin n → ZMod 2) → ℤ := fun v ↦ ∑ i : Fin n, ((M i ⬝ᵥ v).val : ℤ)
        g (x + y + z) - g (x + y) - g (x + z) - g (y + z) + g x + g y + g z - g 0 =
          4 * ∑ i : Fin n, (((M i ⬝ᵥ x) * (M i ⬝ᵥ y) * (M i ⬝ᵥ z)).val : ℤ) := by
      intro M g
      dsimp only [g]
      rw [Finset.mul_sum]
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [dotProduct_add, dotProduct_zero]
      exact delta3_zmod2_val (M i ⬝ᵥ x) (M i ⬝ᵥ y) (M i ⬝ᵥ z)
    have hfd : f (x + y + z) - f (x + y) - f (x + z) - f (y + z) +
        f x + f y + f z - f 0 =
        4 * ((∑ i : Fin n, (((A.1 i ⬝ᵥ x) * (A.1 i ⬝ᵥ y) * (A.1 i ⬝ᵥ z)).val : ℤ)) -
             (∑ i : Fin n, (((B.1 i ⬝ᵥ x) * (B.1 i ⬝ᵥ y) * (B.1 i ⬝ᵥ z)).val : ℤ))) := by
      have hA := hlin A.1
      have hB := hlin B.1
      dsimp only [f]
      linarith
    have h8 := hdiv8 x y z
    rw [hfd] at h8
    obtain ⟨m, hm⟩ := h8
    have h2 : (2 : ℤ) ∣ ((∑ i : Fin n, (((A.1 i ⬝ᵥ x) * (A.1 i ⬝ᵥ y) *
          (A.1 i ⬝ᵥ z)).val : ℤ)) -
        (∑ i : Fin n, (((B.1 i ⬝ᵥ x) * (B.1 i ⬝ᵥ y) * (B.1 i ⬝ᵥ z)).val : ℤ))) :=
      ⟨m, by linarith⟩
    have hcast0 : ((((∑ i : Fin n, (((A.1 i ⬝ᵥ x) * (A.1 i ⬝ᵥ y) *
          (A.1 i ⬝ᵥ z)).val : ℤ)) -
        (∑ i : Fin n, (((B.1 i ⬝ᵥ x) * (B.1 i ⬝ᵥ y) *
          (B.1 i ⬝ᵥ z)).val : ℤ))) : ℤ) : ZMod 2) = 0 := by
      obtain ⟨r, hr⟩ := h2
      rw [hr]; push_cast
      have h20 : (2 : ZMod 2) = 0 := by decide
      rw [h20, zero_mul]
    simp only [Int.cast_sub, Int.cast_sum, Int.cast_natCast, ZMod.natCast_zmod_val] at hcast0
    exact sub_eq_zero.mp hcast0
  have hsub : rowSet A ⊆ rowSet B := by
    intro w hw
    rw [rowSet, Finset.mem_image] at hw
    obtain ⟨k, _, rfl⟩ := hw
    let Ainv : Matrix (Fin n) (Fin n) (ZMod 2) := (A⁻¹).1
    let Binv : Matrix (Fin n) (Fin n) (ZMod 2) := (B⁻¹).1
    have hAAinv : A.1 * Ainv = 1 := by
      have h : ((A * A⁻¹ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
          Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by rw [mul_inv_cancel]; rfl
      exact h
    have hBBinv : B.1 * Binv = 1 := by
      have h : ((B * B⁻¹ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
          Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by rw [mul_inv_cancel]; rfl
      exact h
    have hBinvB : Binv * B.1 = 1 := by
      have h : ((B⁻¹ * B : Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) :
          Matrix (Fin n) (Fin n) (ZMod 2)) = 1 := by rw [inv_mul_cancel]; rfl
      exact h
    let ek : Fin n → ZMod 2 := fun r ↦ Ainv r k
    let fcol : Fin n → (Fin n → ZMod 2) := fun j r ↦ Binv r j
    have hA_ek : ∀ i : Fin n, A.1 i ⬝ᵥ ek = if i = k then 1 else 0 := fun i ↦ by
      have := congrFun₂ hAAinv i k
      simpa [Matrix.mul_apply, dotProduct, ek, Matrix.one_apply] using this
    have hB_fcol : ∀ i j : Fin n, B.1 i ⬝ᵥ fcol j = if i = j then 1 else 0 := fun i j ↦ by
      have := congrFun₂ hBBinv i j
      simpa [Matrix.mul_apply, dotProduct, fcol, Matrix.one_apply] using this
    have hprod_zero : ∀ j l : Fin n, j ≠ l →
        (A.1 k ⬝ᵥ fcol j) * (A.1 k ⬝ᵥ fcol l) = 0 := by
      intro j l hjl
      have h := hcubic ek (fcol j) (fcol l)
      have hLHS : (∑ i : Fin n, (A.1 i ⬝ᵥ ek) * (A.1 i ⬝ᵥ fcol j) * (A.1 i ⬝ᵥ fcol l)) =
          (A.1 k ⬝ᵥ fcol j) * (A.1 k ⬝ᵥ fcol l) := by
        rw [Finset.sum_eq_single k]
        · simp [hA_ek k]
        · intro i _ hik; simp [hA_ek i, hik]
        · intro hmem; exact (hmem (mem_univ _)).elim
      have hRHS : (∑ i : Fin n, (B.1 i ⬝ᵥ ek) * (B.1 i ⬝ᵥ fcol j) * (B.1 i ⬝ᵥ fcol l)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hB_fcol i j, hB_fcol i l]
        by_cases hij : i = j
        · subst hij; simp [hjl]
        · simp [hij]
      rw [hLHS, hRHS] at h
      exact h
    have hex_j : ∃ j : Fin n, A.1 k ⬝ᵥ fcol j ≠ 0 := by
      by_contra hall; push Not at hall
      have hrow0 : ∀ j : Fin n, (A.1 * Binv) k j = 0 := fun j ↦ by
        simpa [Matrix.mul_apply, dotProduct, fcol] using hall j
      have hdet0 : (A.1 * Binv).det = 0 := Matrix.det_eq_zero_of_row_eq_zero k hrow0
      have hdet1 : (A.1 * Binv).det = 1 := by simpa [Binv] using (A * B⁻¹).2
      rw [hdet0] at hdet1
      exact zero_ne_one hdet1
    obtain ⟨j, hjne⟩ := hex_j
    have hj1 : A.1 k ⬝ᵥ fcol j = 1 := by
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this _ hjne
    have hrest0 : ∀ l : Fin n, l ≠ j → A.1 k ⬝ᵥ fcol l = 0 := by
      intro l hlj
      have hp := hprod_zero j l hlj.symm
      rw [hj1, one_mul] at hp
      exact hp
    have hrow_eq : A.1 k = B.1 j := by
      funext r
      have hmul : (A.1 * Binv * B.1) k r = A.1 k r := by
        rw [Matrix.mul_assoc, hBinvB, Matrix.mul_one]
      rw [← hmul, Matrix.mul_apply]
      rw [Finset.sum_eq_single j]
      · have hkj : (A.1 * Binv) k j = 1 := by
          simpa [Matrix.mul_apply, dotProduct, fcol] using hj1
        rw [hkj, one_mul]
      · intro l _ hlj
        have hkl : (A.1 * Binv) k l = 0 := by
          simpa [Matrix.mul_apply, dotProduct, fcol] using hrest0 l hlj
        rw [hkl, zero_mul]
      · intro hmem; exact (hmem (mem_univ _)).elim
    rw [hrow_eq, rowSet]
    exact Finset.mem_image_of_mem _ (mem_univ j)
  have hrow_inj : ∀ M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
      Function.Injective (fun i : Fin n ↦ M.1 i) := by
    intro M i j hij
    by_contra hne
    have hdet0 : M.1.det = 0 := Matrix.det_zero_of_row_eq hne hij
    rw [M.2] at hdet0
    exact one_ne_zero hdet0
  have hcardA : (rowSet A).card = n := by
    rw [rowSet, Finset.card_image_of_injective _ (hrow_inj A), Finset.card_univ, Fintype.card_fin]
  have hcardB : (rowSet B).card = n := by
    rw [rowSet, Finset.card_image_of_injective _ (hrow_inj B), Finset.card_univ, Fintype.card_fin]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

/-- Exact order of $\mathrm{SL}_n(\mathbb{F}_2) = \mathrm{GL}_n(\mathbb{F}_2)$:
$|\mathrm{SL}_n(\mathbb{F}_2)| = \prod_{k=0}^{n-1} (2^n - 2^k)$. -/
theorem card_sl_zmod2 (n : ℕ) :
    Fintype.card (Matrix.SpecialLinearGroup (Fin n) (ZMod 2)) =
      ∏ k : Fin n, (2 ^ n - 2 ^ k.1) := by
  classical
  have hli_card : ∀ k : ℕ,
      Fintype.card {f : Fin k → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} =
        ∏ j : Fin k, (2 ^ n - 2 ^ j.1) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      let _ : Unique {f : Fin 0 → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} :=
        { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
          uniq := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
      exact Fintype.card_unique
    | succ m ih =>
      let S := Σ g : {f : Fin m → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f},
        {v : Fin n → ZMod 2 // v ∉ Submodule.span (ZMod 2) (Set.range g.1)}
      let eqv : {f : Fin (m + 1) → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} ≃ S :=
        { toFun := fun ⟨f, hf⟩ ↦
            have hsnoc : Fin.snoc (Fin.init f) (f (Fin.last m)) = f := Fin.snoc_init_self f
            have hpair := linearIndependent_finSnoc.mp (hsnoc.symm ▸ hf)
            ⟨⟨Fin.init f, hpair.1⟩, ⟨f (Fin.last m), hpair.2⟩⟩
          invFun := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ ↦
            ⟨Fin.snoc g v, linearIndependent_finSnoc.mpr ⟨hg, hv⟩⟩
          left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (Fin.snoc_init_self f)
          right_inv := fun ⟨⟨g, hg⟩, ⟨v, hv⟩⟩ ↦ by
            have hinit : Fin.init (Fin.snoc g v : Fin (m + 1) → (Fin n → ZMod 2)) = g := by
              funext i; simp [Fin.init, Fin.snoc]
            refine Sigma.ext_iff.mpr ⟨Subtype.ext hinit, ?_⟩
            exact (Subtype.heq_iff_coe_eq fun x ↦ by dsimp only; rw [hinit]).mpr (by
              change (Fin.snoc g v : Fin (m + 1) → (Fin n → ZMod 2)) (Fin.last m) = v
              simp [Fin.snoc]) }
      have hfiber : ∀ g : {f : Fin m → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f},
          Fintype.card {v : Fin n → ZMod 2 // v ∉ Submodule.span (ZMod 2) (Set.range g.1)} =
            2 ^ n - 2 ^ m := by
        intro ⟨g, hg⟩
        rw [Fintype.card_subtype_compl, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        congr 1
        let lin : (Fin m →₀ ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) :=
          Finsupp.linearCombination (ZMod 2) g
        have hlin_inj : Function.Injective lin := hg
        let e1 : (Fin m → ZMod 2) ≃ (Fin m →₀ ZMod 2) :=
          (Finsupp.linearEquivFunOnFinite (ZMod 2) (ZMod 2) (Fin m)).symm.toEquiv
        let e2 : (Fin m →₀ ZMod 2) ≃ LinearMap.range lin :=
          (LinearEquiv.ofInjective lin hlin_inj).toEquiv
        let e3 : LinearMap.range lin ≃ Submodule.span (ZMod 2) (Set.range g) :=
          Equiv.subtypeEquivRight fun x ↦ by
            simp [lin, Finsupp.range_linearCombination]
        let e : (Fin m → ZMod 2) ≃ Submodule.span (ZMod 2) (Set.range g) :=
          (e1.trans e2).trans e3
        rw [← Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [Fintype.card_congr eqv, Fintype.card_sigma]
      simp only [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih,
        Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last]
  let eqvSL : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) ≃
      {f : Fin n → (Fin n → ZMod 2) // LinearIndependent (ZMod 2) f} :=
    { toFun := fun A ↦
        ⟨A.1, Matrix.linearIndependent_rows_of_det_ne_zero (by rw [A.2]; exact one_ne_zero)⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨Matrix.of f, by
          let M : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of f
          have hunit : IsUnit M := (Matrix.linearIndependent_row_iff_isUnit (A := M)).mp hf
          have hne : M.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det M).mp hunit).ne_zero
          have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
          exact h1 _ hne⟩
      left_inv := fun A ↦ Subtype.ext rfl
      right_inv := fun f ↦ Subtype.ext rfl }
  rw [Fintype.card_congr eqvSL, hli_card n]

/-- Lower bound on the number of distinct unordered $\mathbb{F}_2$-bases (row sets of
$\mathrm{SL}_n(\mathbb{F}_2)$): $|\{\mathrm{rowSet}(A)\}| \cdot n! \ge
|\mathrm{SL}_n(\mathbb{F}_2)| = \prod_{k < n} (2^n - 2^k)$. -/
theorem card_rowSet_image_mul_factorial_ge (n : ℕ) :
    (∏ k : Fin n, (2 ^ n - 2 ^ k.1)) ≤
      ((univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).image rowSet).card *
        Nat.factorial n := by
  classical
  rw [← card_sl_zmod2 n, ← Finset.card_univ]
  have hpart : (univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).card =
      ∑ S ∈ univ.image rowSet,
        ((univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).filter
          (fun A ↦ rowSet A = S)).card := by
    rw [Finset.card_eq_sum_card_image rowSet univ]
  rw [hpart]
  have hfiber_le : ∀ S ∈ (univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).image rowSet,
      ((univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).filter
        (fun A ↦ rowSet A = S)).card ≤ Nat.factorial n := by
    intro S hS
    rw [Finset.mem_image] at hS
    obtain ⟨A₀, _, rfl⟩ := hS
    have hrow_inj : ∀ M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
        Function.Injective (fun i : Fin n ↦ M.1 i) := by
      intro M i j hij
      by_contra hne
      have hdet0 : M.1.det = 0 := Matrix.det_zero_of_row_eq hne hij
      rw [M.2] at hdet0
      exact one_ne_zero hdet0
    have hperm : ∀ A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2),
        rowSet A = rowSet A₀ →
        ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, A.1 i = A₀.1 (σ i) := by
      intro A hEq
      have hex : ∀ i : Fin n, ∃ j : Fin n, A.1 i = A₀.1 j := by
        intro i
        have hmem : A.1 i ∈ rowSet A₀ := by
          rw [← hEq, rowSet]; exact Finset.mem_image_of_mem _ (mem_univ i)
        rw [rowSet, Finset.mem_image] at hmem
        obtain ⟨j, _, hj⟩ := hmem
        exact ⟨j, hj.symm⟩
      choose f hf using hex
      have hfinj : Function.Injective f := fun i₁ i₂ h ↦ by
        apply hrow_inj A
        dsimp only
        rw [hf i₁, hf i₂, h]
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj), hf⟩
    let fib := (univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).filter
      (fun A ↦ rowSet A = rowSet A₀)
    have htoPerm : ∀ A : fib, ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, A.1.1 i = A₀.1 (σ i) :=
      fun A ↦ hperm A.1 (Finset.mem_filter.mp A.2).2
    choose toPerm htoPerm_spec using htoPerm
    have hinj : Function.Injective toPerm := by
      intro A₁ A₂ hEq
      apply Subtype.ext; apply Subtype.ext
      ext i j
      have h1 := htoPerm_spec A₁ i
      have h2 := htoPerm_spec A₂ i
      rw [hEq] at h1
      exact congrFun (h1.trans h2.symm) j
    have hcard := Fintype.card_le_of_injective toPerm hinj
    rwa [Fintype.card_coe, Fintype.card_perm, Fintype.card_fin] at hcard
  calc ∑ S ∈ univ.image rowSet,
          ((univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).filter
            (fun A ↦ rowSet A = S)).card
      ≤ ∑ _S ∈ univ.image rowSet, Nat.factorial n := Finset.sum_le_sum hfiber_le
    _ = (univ.image rowSet).card * Nat.factorial n := by rw [Finset.sum_const, smul_eq_mul]

/-- General pigeonhole lower bound: for every $n \ge 1$, any finite set $V \subset \mathcal{U}_n$
covering $\mathbb{V}_n^{\mathrm{full}}$ modulo $U(1) \cdot \mathcal{C}_n$ satisfies
$|V| \cdot n! \ge |\mathrm{SL}_n(\mathbb{F}_2)| = \prod_{k=0}^{n-1} (2^n - 2^k)$. -/
theorem card_tDepthOne_generating_set_mul_factorial_ge {n : ℕ} (hn : 1 ≤ n)
    {V : Finset (Gate n)}
    (hcover : ∀ U ∈ fullTDepthOneSet n, ∃ v ∈ V, ∃ (φ : ℝ) (C : Gate n),
      C ∈ cliffordGroup n ∧ U.val = Complex.exp (Complex.I * φ) • (v * C).val) :
    (∏ k : Fin n, (2 ^ n - 2 ^ k.1)) ≤ V.card * Nat.factorial n := by
  classical
  let Im := (univ : Finset (Matrix.SpecialLinearGroup (Fin n) (ZMod 2))).image rowSet
  have hrep : ∀ S : Im, ∃ A : Matrix.SpecialLinearGroup (Fin n) (ZMod 2), rowSet A = S.1 :=
    fun S ↦ by
      obtain ⟨A, _, hA⟩ := Finset.mem_image.mp S.2
      exact ⟨A, hA⟩
  choose rep hrep_spec using hrep
  have hv_ex : ∀ S : Im, ∃ v : V, ∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
      (diagBasisUnitary (rep S)).val = Complex.exp (Complex.I * φ) • (v.1 * C).val := by
    intro S
    obtain ⟨v, hv, φ, C, hC, hEq⟩ :=
      hcover _ (diagBasisUnitary_mem_fullTDepthOneSet hn (rep S))
    exact ⟨⟨v, hv⟩, φ, C, hC, hEq⟩
  choose pick hpick using hv_ex
  have hpick_inj : Function.Injective pick := by
    intro S₁ S₂ hEq
    obtain ⟨φ₁, C₁, hC₁, hU₁⟩ := hpick S₁
    obtain ⟨φ₂, C₂, hC₂, hU₂⟩ := hpick S₂
    rw [hEq] at hU₁
    have hU₁' : diagBasisUnitary (rep S₁) = phaseGate φ₁ * ((pick S₂).1 * C₁) :=
      Subtype.ext (by rw [hU₁]; simp)
    have hU₂' : diagBasisUnitary (rep S₂) = phaseGate φ₂ * ((pick S₂).1 * C₂) :=
      Subtype.ext (by rw [hU₂]; simp)
    have hcoset : ∃ (φ : ℝ) (C : Gate n), C ∈ cliffordGroup n ∧
        ((diagBasisUnitary (rep S₂))⁻¹ * diagBasisUnitary (rep S₁)).val =
          Complex.exp (Complex.I * φ) • C.val := by
      refine ⟨φ₁ - φ₂, C₂⁻¹ * C₁,
        (cliffordGroup n).mul_mem ((cliffordGroup n).inv_mem hC₂) hC₁, ?_⟩
      have hphase_inv : (phaseGate (n := n) φ₂)⁻¹ = phaseGate (-φ₂) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← phaseGate_add, add_neg_cancel, phaseGate_zero]
      have hprod : (diagBasisUnitary (rep S₂))⁻¹ * diagBasisUnitary (rep S₁) =
          phaseGate (φ₁ - φ₂) * (C₂⁻¹ * C₁) := by
        rw [hU₁', hU₂', _root_.mul_inv_rev, _root_.mul_inv_rev, hphase_inv]
        calc C₂⁻¹ * (pick S₂).1⁻¹ * phaseGate (-φ₂) * (phaseGate φ₁ * ((pick S₂).1 * C₁))
            = (phaseGate (-φ₂) * phaseGate φ₁) * (C₂⁻¹ * ((pick S₂).1⁻¹ * (pick S₂).1) * C₁) := by
                have h1 : C₂⁻¹ * (pick S₂).1⁻¹ * phaseGate (-φ₂) =
                    phaseGate (-φ₂) * (C₂⁻¹ * (pick S₂).1⁻¹) :=
                  (phaseGate_mul_comm (-φ₂) _).symm
                rw [h1, mul_assoc (phaseGate (-φ₂)), ← mul_assoc (C₂⁻¹ * (pick S₂).1⁻¹),
                  ← phaseGate_mul_comm φ₁ (C₂⁻¹ * (pick S₂).1⁻¹)]
                simp only [mul_assoc]
          _ = phaseGate (φ₁ - φ₂) * (C₂⁻¹ * C₁) := by
                rw [← phaseGate_add, neg_add_eq_sub, inv_mul_cancel, mul_one]
      rw [hprod]
      simp
    have hrowEq : rowSet (rep S₁) = rowSet (rep S₂) := diagBasisUnitary_coset_inj hcoset
    rw [hrep_spec S₁, hrep_spec S₂] at hrowEq
    exact Subtype.ext hrowEq
  have hIm_le_V : Im.card ≤ V.card := by
    have := Fintype.card_le_of_injective pick hpick_inj
    simpa [Fintype.card_coe] using this
  have hge : (∏ k : Fin n, (2 ^ n - 2 ^ k.1)) ≤ Im.card * Nat.factorial n :=
    card_rowSet_image_mul_factorial_ge n
  exact hge.trans (Nat.mul_le_mul_right (Nat.factorial n) hIm_le_V)

/-- **Irreparable Case-2 Refutation at $n = 7$**: no finite set $V \subset \mathcal{U}_7$ of
cardinality $\le 2 \cdot 7 \cdot 12^7 = 501{,}645{,}312$ can generate all T-depth-1 unitaries
$\mathbb{V}_7^{\mathrm{full}}$ modulo $U(1) \cdot \mathcal{C}_7$, because the diagonal family
$\{U_A : A \in \mathrm{SL}_7(\mathbb{F}_2)\}$ alone occupies
$|\mathrm{SL}_7(\mathbb{F}_2)| / 7! = 32{,}509{,}919{,}232$ distinct $U(1) \cdot \mathcal{C}_7$
cosets. -/
theorem not_exists_tDepthOne_generating_set_card_le :
    ¬∃ V : Finset (Gate 7), V.card ≤ 2 * 7 * 12 ^ 7 ∧
      ∀ U ∈ fullTDepthOneSet 7, ∃ v ∈ V, ∃ (φ : ℝ) (C : Gate 7),
        C ∈ cliffordGroup 7 ∧ U.val = Complex.exp (Complex.I * φ) • (v * C).val := by
  rintro ⟨V, hVcard, hcover⟩
  have hge := card_tDepthOne_generating_set_mul_factorial_ge (n := 7) (by norm_num) hcover
  have hprod7 : ∏ k : Fin 7, (2 ^ 7 - 2 ^ k.1) = 163849992929280 := by decide
  have hfac7 : Nat.factorial 7 = 5040 := by decide
  have hle : V.card * Nat.factorial 7 ≤ (2 * 7 * 12 ^ 7) * 5040 := by
    rw [hfac7]
    exact Nat.mul_le_mul_right 5040 hVcard
  rw [hprod7] at hge
  omega

/-- **Refutation of Fact A.3 (`\label{fact:Vn}`, `main.tex` L970–975)** on the full T-depth-1 set
$\mathbb{V}_7^{\mathrm{full}}$ (`main.tex` L775):
$|\mathbb{V}_7^{\mathrm{full}}| > 2 \cdot 7 \cdot 12^7$. -/
theorem fact_Vn_fullTDepthOneSet_false :
    ¬ (fullTDepthOneSet 7).ncard ≤ 2 * 7 * 12 ^ 7 := by
  intro hle
  apply not_exists_tDepthOne_generating_set_card_le
  let hfin := finite_fullTDepthOneSet 7
  refine ⟨hfin.toFinset, ?_, fun U hU ↦
    ⟨U, hfin.mem_toFinset.mpr hU, 0, 1, (cliffordGroup 7).one_mem, by simp⟩⟩
  rwa [Set.ncard_eq_toFinset_card _ hfin] at hle

/-- **Refutation of Theorem A.1 (`\label{claim:dense}`, `main.tex` L965–968)** on Definition A.1's
constructive set $\mathbb{V}_7^{\mathrm{constr}}$ (`main.tex` L943–962): for EVERY choice of
Clifford lookup table `cliffChoice` (including any valid one from `exists_validCliffordChoice 7`),
there exists a T-depth-1 unitary $U \in \mathbb{V}_7^{\mathrm{full}}$ with $\mathcal{T}_d(U) = 1$
that cannot be written as $e^{i\phi} V C_0$ with $V \in \mathbb{V}_7^{\mathrm{constr}}$ and
$C_0 \in \mathcal{C}_7$. -/
theorem claim_dense_constructiveVn_false
    (cliffChoice : Bool → PauliLabel 7 → Fin 7 → Gate 7) :
    ∃ U ∈ fullTDepthOneSet 7, tDepth U = 1 ∧
      ¬∃ v ∈ constructiveVn 7 cliffChoice, ∃ (φ : ℝ) (C : Gate 7),
        C ∈ cliffordGroup 7 ∧ U.val = Complex.exp (Complex.I * φ) • (v * C).val := by
  obtain ⟨hfin, hcard⟩ := fact_Vn_constructiveVn 7 cliffChoice
  by_contra hall
  push Not at hall
  apply not_exists_tDepthOne_generating_set_card_le
  refine ⟨hfin.toFinset, ?_, fun U hU ↦ ?_⟩
  · rwa [Set.ncard_eq_toFinset_card _ hfin] at hcard
  · obtain ⟨v, hv, φ, C, hC, hEq⟩ := hall U hU (tDepth_eq_one_of_mem_fullTDepthOneSet hU)
    exact ⟨v, hfin.mem_toFinset.mpr hv, φ, C, hC, hEq⟩

/-! ### Non-degenerate multi-qubit ($n = 2$) joint-hypothesis witnesses -/

/-- Non-degenerate 2-qubit witness ($W_2 = T_{(0)} \mathrm{CNOT}_{(0,1)}$): verifies that
`IsExactlyImplementable`, `tCount = 1`, `tDepth = 1`, `algoDecide`, `algoDecideTDepth`,
`thm_decompose`, and `thm_claim_dense_fullTDepthOneSet` are jointly inhabited on an entangling
non-Clifford 2-qubit unitary. -/
theorem witness_two_qubit_exact_tCount_tDepth_one :
    let W₂ : Gate 2 := placedT 0 * placedCNOT 0 1 (by decide)
    IsExactlyImplementable W₂ ∧
      (¬∃ (φ : ℝ) (C : Gate 2), C ∈ cliffordGroup 2 ∧
        W₂.val = Complex.exp (Complex.I * φ) • C.val) ∧
      tCount W₂ = 1 ∧
      tDepth W₂ = 1 ∧
      algoDecide W₂ 1 0 ∧
      algoDecideTDepth W₂ 1 0 := by
  intro W₂
  have hnotC : ¬∃ (φ : ℝ) (C : Gate 2), C ∈ cliffordGroup 2 ∧
      W₂.val = Complex.exp (Complex.I * φ) • C.val := by
    rintro ⟨φ, C, hC, hEq⟩
    have hT : placedT (0 : Fin 2) =
        parallelTLayer (Function.update (fun _ : Fin 2 ↦ TGateChoice.id) 0 TGateChoice.t) := by
      simpa using (parallelTLayer_single (0 : Fin 2) TGateChoice.t).symm
    apply parallelTLayer_not_mem_u1_clifford (n := 2)
      (cfg := Function.update (fun _ : Fin 2 ↦ TGateChoice.id) 0 TGateChoice.t)
      ⟨0, by simp⟩
    refine ⟨φ, C * (placedCNOT 0 1 (by decide))⁻¹,
      (cliffordGroup 2).mul_mem hC
        ((cliffordGroup 2).inv_mem (placedCNOT_mem_cliffordGroup 0 1 (by decide))), ?_⟩
    have hW : W₂ = phaseGate φ * C := Subtype.ext (by simp [hEq])
    have hT_eq : placedT (0 : Fin 2) = phaseGate φ * (C * (placedCNOT 0 1 (by decide))⁻¹) := by
      calc placedT (0 : Fin 2)
          = W₂ * (placedCNOT 0 1 (by decide))⁻¹ := by simp [W₂, mul_assoc]
        _ = (phaseGate φ * C) * (placedCNOT 0 1 (by decide))⁻¹ := by rw [hW]
        _ = phaseGate φ * (C * (placedCNOT 0 1 (by decide))⁻¹) := by simp only [mul_assoc]
    rw [← hT, hT_eq]; simp
  have hImpl_and_tLe : IsExactlyImplementable W₂ ∧ tCount W₂ ≤ 1 := by
    have hW₂_eq : W₂ = phaseGate 0 * ([singleZ (0 : Fin 2)].map pauliRot).prod *
        placedCNOT 0 1 (by decide) := by
      simp [W₂, phaseGate_zero, pauliRot_singleZ]
    rw [hW₂_eq]
    simpa using isExactlyImplementable_of_pauliRot_prod 0 [singleZ (0 : Fin 2)]
      (fun P hP ↦ by simp only [List.mem_singleton] at hP; subst hP; exact singleZ_ne_pauliId 0)
      (placedCNOT_mem_cliffordGroup 0 1 (by decide))
  have htCount1 : tCount W₂ = 1 := by
    have hne0 : tCount W₂ ≠ 0 := by
      intro h0
      obtain ⟨φ, C₀, Ps, _, hC₀, hlen, _, _, _, hEq⟩ := thm_decompose hImpl_and_tLe.1
      rw [h0] at hlen
      have hnil : Ps = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      apply hnotC
      exact ⟨φ, C₀, hC₀, by simp [hEq]⟩
    omega
  have htDepth1 : tDepth W₂ = 1 := by
    have hdep1 : HasTDepthLe W₂ 1 := by
      rw [hasTDepthLe_iff]
      refine ⟨0, 1, [(Function.update (fun _ : Fin 2 ↦ TGateChoice.id) 0 TGateChoice.t,
          placedCNOT 0 1 (by decide))],
        (cliffordGroup 2).one_mem, rfl,
        fun p hp ↦ by
          simp only [List.mem_singleton] at hp; subst hp
          exact placedCNOT_mem_cliffordGroup 0 1 (by decide),
        by
          have hT := parallelTLayer_single (0 : Fin 2) TGateChoice.t
          simp [W₂, phaseGate_zero, hT]⟩
    have hle1 : tDepth W₂ ≤ 1 := tDepth_le_of_hasTDepthLe hdep1
    have hne0 : tDepth W₂ ≠ 0 := by
      intro h0
      obtain ⟨φ, C, hC, hEq⟩ := (tDepth_eq_zero_iff hImpl_and_tLe.1).mp h0
      exact hnotC ⟨φ, C, hC, by simp [hEq]⟩
    omega
  refine ⟨hImpl_and_tLe.1, hnotC, htCount1, htDepth1, ?_, ?_⟩
  · rw [← htCount1]
    exact algoDecide_complete le_rfl (by norm_num) hImpl_and_tLe.1 (by simp)
  · rw [← htDepth1]
    exact algoDecideTDepth_complete le_rfl (by norm_num) hImpl_and_tLe.1 (by simp)

end Papers.arxiv_2110_10292
