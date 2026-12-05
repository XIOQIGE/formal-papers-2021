module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arinta Auza, Troy Lee, "On the query
   complexity of connectivity with global queries", arXiv:2109.02115,
   https://arxiv.org/abs/2109.02115. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02115.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Learning over $\mathbb{Z}_K$ (Lemma 10 of Auza–Lee)

Unconditional proof (under standard Lean axioms) of Lemma 10 (`lem:exactqalgo`, citing
[LSZ21, Lemma 9]) from Section 5.2 of Arinta Auza and Troy Lee, *On the query complexity of
connectivity with global queries* (`arXiv:2109.02115`), directly on `Cslib.Quantum.runValue`
with `Cslib.Quantum.addStep`.

## Main definitions

* `Papers.arxiv_2109_02115.subsetSumOracle`: modular subset-sum oracle
  $S \mapsto \sum_{i \in S} x_i \pmod K$.
* `Papers.arxiv_2109_02115.charQ`, `fourierKet`, `shiftFourier`, `liftShiftFourier`,
  `liftInvQft`, `ctrlXorQuery`, `bvInitState`: modular additive characters, Fourier eigenstates,
  and Bernstein–Vazirani circuit primitives on `Cslib.Quantum.ValueState`.

## Main results

* `Papers.arxiv_2109_02115.lem_exactqalgo`: Lemma 10 (`lem:exactqalgo`), exact learning of
  $x \in \mathbb{Z}_K^n$ in $\lceil \log_2 K \rceil$ quantum modular subset-sum queries.

## References

* Arinta Auza, Troy Lee, *On the query complexity of connectivity with global queries*,
  `arXiv:2109.02115` (2021), Section 5.2.
* T. Lee, M. Santha, S. Zhang, *Quantum algorithms for graph problems with cut queries*,
  SODA 2021, Lemma 9.
-/

public section

namespace Papers.arxiv_2109_02115

open Finset Cslib.Quantum
open scoped ENNReal

/-- Modular subset-sum oracle for Lemma 10 (`lem:exactqalgo`): maps $S \in \{0, 1\}^n$ to
$\sum_{i \in S} x_i \bmod K$. -/
def subsetSumOracle {n K : ℕ} (x : Fin n → ZMod K) : (Fin n → Bool) → ZMod K :=
  fun S => ∑ i : Fin n, if S i = true then x i else 0

/-! ### Additive characters on `ZMod Q`, Fourier eigenstates, and inverse QFT -/

/-- Additive character $\chi_Q(t) = e^{2 \pi i t / Q}$ on `ZMod Q`. -/
noncomputable def charQ (Q : ℕ) (t : ZMod Q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (t.val : ℂ) / (Q : ℂ))

private theorem charQ_natCast (Q : ℕ) [NeZero Q] (m : ℕ) :
    charQ Q (m : ZMod Q) = Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (Q : ℂ)) := by
  have hQne : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne Q)
  have hmod : (m : ZMod Q).val = m % Q := ZMod.val_natCast Q m
  have hdiv : m = Q * (m / Q) + (m : ZMod Q).val := by
    rw [hmod]
    exact (Nat.div_add_mod m Q).symm
  have hcast : (m : ℂ) = (Q : ℂ) * ((m / Q : ℕ) : ℂ) + (((m : ZMod Q).val : ℕ) : ℂ) := by
    exact_mod_cast hdiv
  rw [charQ, hcast]
  have hsplit : 2 * ↑Real.pi * Complex.I *
        ((Q : ℂ) * ((m / Q : ℕ) : ℂ) + (((m : ZMod Q).val : ℕ) : ℂ)) / (Q : ℂ) =
      (((m / Q : ℕ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) +
        2 * ↑Real.pi * Complex.I * (((m : ZMod Q).val : ℕ) : ℂ) / (Q : ℂ) := by
    rw [Int.cast_natCast]
    field_simp
  rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]

theorem charQ_zero (Q : ℕ) [NeZero Q] : charQ Q 0 = 1 := by
  simpa using charQ_natCast Q 0

theorem charQ_add (Q : ℕ) [NeZero Q] (a b : ZMod Q) :
    charQ Q (a + b) = charQ Q a * charQ Q b := by
  have ha : ((a.val : ℕ) : ZMod Q) = a := ZMod.natCast_zmod_val a
  have hb : ((b.val : ℕ) : ZMod Q) = b := ZMod.natCast_zmod_val b
  conv_lhs => rw [← ha, ← hb, ← Nat.cast_add, charQ_natCast]
  rw [charQ, charQ, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem charQ_neg (Q : ℕ) [NeZero Q] (a : ZMod Q) :
    charQ Q (-a) = (charQ Q a)⁻¹ := by
  have h1 : charQ Q (-a) * charQ Q a = 1 := by
    rw [← charQ_add, neg_add_cancel, charQ_zero]
  exact eq_inv_of_mul_eq_one_left h1

private theorem charQ_sub (Q : ℕ) [NeZero Q] (a b : ZMod Q) :
    charQ Q (a - b) = charQ Q a * (charQ Q b)⁻¹ := by
  rw [sub_eq_add_neg, charQ_add, charQ_neg]

private theorem norm_charQ (Q : ℕ) (a : ZMod Q) : ‖charQ Q a‖ = 1 := by
  rw [charQ]
  have heq : 2 * ↑Real.pi * Complex.I * (a.val : ℂ) / (Q : ℂ) =
      ((2 * Real.pi * (a.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem charQ_star (Q : ℕ) [NeZero Q] (a : ZMod Q) :
    starRingEnd ℂ (charQ Q a) = charQ Q (-a) := by
  rw [charQ_neg]
  have hnorm : ‖charQ Q a‖ = 1 := norm_charQ Q a
  have hmul : starRingEnd ℂ (charQ Q a) * charQ Q a = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  exact eq_inv_of_mul_eq_one_left hmul

theorem charQ_sum {ι : Type*} (Q : ℕ) [NeZero Q] (s : Finset ι) (f : ι → ZMod Q) :
    charQ Q (∑ i ∈ s, f i) = ∏ i ∈ s, charQ Q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [charQ_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, charQ_add, ih]

theorem charQ_double (K : ℕ) [NeZero K] (m : ℕ) :
    charQ (2 * K) ((2 * m : ℕ) : ZMod (2 * K)) = charQ K (m : ZMod K) := by
  have : NeZero (2 * K) := ⟨Nat.mul_ne_zero (by omega) (NeZero.ne K)⟩
  rw [charQ_natCast, charQ_natCast]
  congr 1
  have hKne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne K)
  push_cast
  field_simp

private theorem sum_charQ_mul (Q : ℕ) [NeZero Q] (b : ZMod Q) :
    ∑ a : ZMod Q, charQ Q (a * b) = if b = 0 then (Q : ℂ) else 0 := by
  split_ifs with hb
  · subst hb
    simp [charQ_zero, ZMod.card]
  · have hval_pos : 0 < b.val := Nat.pos_of_ne_zero fun h0 => hb ((ZMod.val_eq_zero b).mp h0)
    have hval_lt : b.val < Q := ZMod.val_lt b
    have hne1 : charQ Q b ≠ 1 := by
      intro h1
      rw [charQ] at h1
      have hre : ((2 * Real.pi * (b.val : ℝ) / (Q : ℝ) : ℝ) : ℂ) * Complex.I =
          2 * ↑Real.pi * Complex.I * (b.val : ℂ) / (Q : ℂ) := by
        push_cast; ring
      rw [← hre] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have hk_eq : (b.val : ℝ) / (Q : ℝ) = (k : ℝ) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne'
        have h2 : ((2 * Real.pi * ((b.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) =
            ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) := by
          have hk' : ((2 * Real.pi * ((b.val : ℝ) / (Q : ℝ)) : ℝ) : ℂ) * Complex.I =
              ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I := by
            push_cast at hk ⊢
            linear_combination hk
          exact mul_right_cancel₀ hI hk'
        have h3 : 2 * Real.pi * ((b.val : ℝ) / (Q : ℝ)) = 2 * Real.pi * (k : ℝ) := by
          exact_mod_cast h2
        exact mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos).ne' h3
      have hbpos : (0 : ℝ) < (b.val : ℝ) := by exact_mod_cast hval_pos
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have hgt0 : (0 : ℝ) < (k : ℝ) := by rw [← hk_eq]; positivity
      have hlt1 : (k : ℝ) < 1 := by
        rw [← hk_eq, div_lt_one hQpos]
        exact_mod_cast hval_lt
      have hk1 : (1 : ℤ) ≤ k := Int.cast_pos.mp hgt0
      have hk0 : k < 1 := by exact_mod_cast hlt1
      omega
    have hshift : charQ Q b * (∑ a : ZMod Q, charQ Q (a * b)) =
        ∑ a : ZMod Q, charQ Q (a * b) := by
      rw [Finset.mul_sum]
      calc ∑ a : ZMod Q, charQ Q b * charQ Q (a * b)
          = ∑ a : ZMod Q, charQ Q ((a + 1) * b) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [add_mul, one_mul, charQ_add, mul_comm]
        _ = ∑ a : ZMod Q, charQ Q (a * b) :=
              Fintype.sum_equiv (Equiv.addRight (1 : ZMod Q)) _ _ (fun _ => rfl)
    have hmul0 : (charQ Q b - 1) * (∑ a : ZMod Q, charQ Q (a * b)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

theorem sum_charQ_dot {n K : ℕ} [NeZero K] (d : Fin n → ZMod K) :
    ∑ a : Fin n → ZMod K, charQ K (∑ i : Fin n, a i * d i) =
      if d = 0 then ((K : ℂ) ^ n) else 0 := by
  have hprod : (∑ a : Fin n → ZMod K, charQ K (∑ i : Fin n, a i * d i)) =
      ∏ i : Fin n, ∑ c : ZMod K, charQ K (c * d i) := by
    simp_rw [charQ_sum]
    exact (Fintype.prod_sum fun (i : Fin n) (c : ZMod K) => charQ K (c * d i)).symm
  rw [hprod]
  simp_rw [sum_charQ_mul]
  by_cases hd : d = 0
  · subst hd; simp
  · simp only [hd, ↓reduceIte]
    have hex : ∃ i : Fin n, d i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hd (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Fourier eigenstate $|\chi_c\rangle = Q^{-1/2} \sum_{b \in \mathbb{Z}_Q} \chi_Q(-c b) |b\rangle$
of `Cslib.Quantum.addStep`. -/
noncomputable def fourierKet (Q : ℕ) (c : ZMod Q) :
    EuclideanSpace ℂ (ZMod Q) :=
  WithLp.toLp 2 fun b => (((Real.sqrt (Q : ℝ) : ℝ) : ℂ)⁻¹) * charQ Q (-(c * b))

theorem norm_fourierKet (Q : ℕ) [NeZero Q] (c : ZMod Q) :
    ‖fourierKet Q c‖ = 1 := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hsq : ‖fourierKet Q c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [fourierKet, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_charQ, mul_one, inv_pow,
      Real.sq_sqrt hQpos.le, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    exact mul_inv_cancel₀ hQpos.ne'
  nlinarith [norm_nonneg (fourierKet Q c)]

theorem addStep_fourierKet (Q : ℕ) [NeZero Q] (a c : ZMod Q) :
    Cslib.Quantum.addStep a (fourierKet Q c) = charQ Q (c * a) • fourierKet Q c := by
  ext b
  simp only [Cslib.Quantum.addStep_apply, fourierKet, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  have h1 : -(c * (b - a)) = c * a + -(c * b) := by ring
  rw [h1, charQ_add]
  ring

/-- Diagonal Fourier-mode shift unitary on `ZMod Q`: maps `fourierKet Q c` to
`fourierKet Q (c + d)`. -/
noncomputable def shiftFourier (Q : ℕ) [NeZero Q] (d : ZMod Q) :
    EuclideanSpace ℂ (ZMod Q) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod Q) where
  toFun φ := WithLp.toLp 2 fun b => charQ Q (-(d * b)) * φ.ofLp b
  invFun φ := WithLp.toLp 2 fun b => charQ Q (d * b) * φ.ofLp b
  map_add' φ₁ φ₂ := by ext b; simp [mul_add]
  map_smul' r φ := by ext b; simp; ring
  left_inv φ := by
    ext b
    simp only [← mul_assoc, ← charQ_add, add_neg_cancel, charQ_zero, one_mul]
  right_inv φ := by
    ext b
    simp only [← mul_assoc, ← charQ_add, neg_add_cancel, charQ_zero, one_mul]
  norm_map' φ := by
    have hsq : ‖(WithLp.toLp 2 fun b => charQ Q (-(d * b)) * φ.ofLp b :
        EuclideanSpace ℂ (ZMod Q))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [norm_mul, norm_charQ, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem shiftFourier_apply (Q : ℕ) [NeZero Q] (d : ZMod Q)
    (φ : EuclideanSpace ℂ (ZMod Q)) (b : ZMod Q) :
    (shiftFourier Q d φ).ofLp b = charQ Q (-(d * b)) * φ.ofLp b := by
  rfl

theorem shiftFourier_fourierKet (Q : ℕ) [NeZero Q] (d c : ZMod Q) :
    shiftFourier Q d (fourierKet Q c) = fourierKet Q (c + d) := by
  ext b
  rw [shiftFourier_apply]
  simp only [fourierKet]
  have h1 : -((c + d) * b) = -(d * b) + -(c * b) := by ring
  rw [h1, charQ_add]
  ring

/-- Inverse $n$-fold Quantum Fourier Transform $\mathrm{QFT}_K^{\dagger \otimes n}$ on
$\mathbb{C}^{\mathbb{Z}_K^n}$. -/
private noncomputable def invQftPow (K : ℕ) [NeZero K] (n : ℕ) :
    EuclideanSpace ℂ (Fin n → ZMod K) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n → ZMod K) where
  toFun φ := WithLp.toLp 2 fun y =>
    (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
      ∑ a : Fin n → ZMod K, charQ K (-(∑ i : Fin n, a i * y i)) * φ.ofLp a
  invFun φ := WithLp.toLp 2 fun a =>
    (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
      ∑ y : Fin n → ZMod K, charQ K (∑ i : Fin n, a i * y i) * φ.ofLp y
  map_add' φ₁ φ₂ := by
    ext y
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r φ := by
    ext y
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  left_inv φ := by
    ext a
    have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
      positivity
    have hsq_c : (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((K : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hKnpos.le]
      push_cast; rfl
    have hKne : ((K : ℂ) ^ n) ≠ 0 := by
      exact pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne K))
    calc (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
          ∑ y : Fin n → ZMod K, charQ K (∑ i, a i * y i) *
            ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ a' : Fin n → ZMod K, charQ K (-(∑ i, a' i * y i)) * φ.ofLp a')
        = ((K : ℂ) ^ n)⁻¹ * ∑ a' : Fin n → ZMod K,
            (∑ y : Fin n → ZMod K, charQ K (∑ i, y i * (a i - a' i))) * φ.ofLp a' := by
          rw [← hsq_c, mul_assoc]
          congr 1
          have hpull : ∀ y : Fin n → ZMod K,
              charQ K (∑ i, a i * y i) * ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                ∑ a' : Fin n → ZMod K, charQ K (-(∑ i, a' i * y i)) * φ.ofLp a') =
              (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                ∑ a' : Fin n → ZMod K,
                  charQ K (∑ i, y i * (a i - a' i)) * φ.ofLp a' := by
            intro y
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun a' _ => ?_
            have hsub : ∑ i : Fin n, y i * (a i - a' i) =
                (∑ i, a i * y i) + -(∑ i, a' i * y i) := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsub, charQ_add]; ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a' _ => (Finset.sum_mul _ _ _).symm
      _ = ((K : ℂ) ^ n)⁻¹ * ∑ a' : Fin n → ZMod K,
            (if a - a' = 0 then (K : ℂ) ^ n else 0) * φ.ofLp a' := by
          congr 1
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [sum_charQ_dot (fun i => a i - a' i)]
          rfl
      _ = φ.ofLp a := by
          rw [Finset.sum_eq_single a]
          · simp [inv_mul_cancel_left₀ hKne]
          · intro a' _ hne
            have hnz : a - a' ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
            simp [hnz]
          · intro h; exact False.elim (h (Finset.mem_univ a))
  right_inv φ := by
    ext y
    have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
      positivity
    have hsq_c : (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((K : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hKnpos.le]
      push_cast; rfl
    have hKne : ((K : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne K))
    calc (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
          ∑ a : Fin n → ZMod K, charQ K (-(∑ i, a i * y i)) *
            ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ y' : Fin n → ZMod K, charQ K (∑ i, a i * y' i) * φ.ofLp y')
        = ((K : ℂ) ^ n)⁻¹ * ∑ y' : Fin n → ZMod K,
            (∑ a : Fin n → ZMod K, charQ K (∑ i, a i * (y' i - y i))) * φ.ofLp y' := by
          rw [← hsq_c, mul_assoc]
          congr 1
          have hpull : ∀ a : Fin n → ZMod K,
              charQ K (-(∑ i, a i * y i)) * ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                ∑ y' : Fin n → ZMod K, charQ K (∑ i, a i * y' i) * φ.ofLp y') =
              (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                ∑ y' : Fin n → ZMod K,
                  charQ K (∑ i, a i * (y' i - y i)) * φ.ofLp y' := by
            intro a
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun y' _ => ?_
            have hsub : ∑ i : Fin n, a i * (y' i - y i) =
                -(∑ i, a i * y i) + ∑ i, a i * y' i := by
              rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsub, charQ_add]; ring
          simp_rw [hpull, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => (Finset.sum_mul _ _ _).symm
      _ = ((K : ℂ) ^ n)⁻¹ * ∑ y' : Fin n → ZMod K,
            (if y' - y = 0 then (K : ℂ) ^ n else 0) * φ.ofLp y' := by
          congr 1
          refine Finset.sum_congr rfl fun y' _ => ?_
          rw [sum_charQ_dot (fun i => y' i - y i)]
          rfl
      _ = φ.ofLp y := by
          rw [Finset.sum_eq_single y]
          · simp [inv_mul_cancel_left₀ hKne]
          · intro y' _ hne
            have hnz : y' - y ≠ 0 := sub_ne_zero.mpr hne
            simp [hnz]
          · intro h; exact False.elim (h (Finset.mem_univ y))
  norm_map' φ := by
    have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
      positivity
    have hKne : ((K : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne K))
    have hC : ((∑ y : Fin n → ZMod K,
          ‖(((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            ∑ a : Fin n → ZMod K, charQ K (-(∑ i, a i * y i)) * φ.ofLp a‖ ^ 2 : ℝ) : ℂ) =
        ((∑ a : Fin n → ZMod K, ‖φ.ofLp a‖ ^ 2 : ℝ) : ℂ) := by
      have hnormsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * starRingEnd ℂ z := fun z => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      push_cast
      simp_rw [hnormsq]
      have hinv_conj : starRingEnd ℂ (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) =
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) := by
        simp [Complex.conj_ofReal]
      have hsq_c : (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((K : ℂ) ^ n)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hKnpos.le]
        push_cast; rfl
      calc ∑ y : Fin n → ZMod K,
            ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ a, charQ K (-(∑ i, a i * y i)) * φ.ofLp a) *
            starRingEnd ℂ ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ a', charQ K (-(∑ i, a' i * y i)) * φ.ofLp a')
          = ((K : ℂ) ^ n)⁻¹ * ∑ a, ∑ a',
              (∑ y : Fin n → ZMod K, charQ K (∑ i, y i * (a' i - a i))) *
                (φ.ofLp a * starRingEnd ℂ (φ.ofLp a')) := by
            simp_rw [map_mul, hinv_conj, map_sum, map_mul, charQ_star, neg_neg]
            have hstep : ∀ y : Fin n → ZMod K,
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
                  ∑ a, charQ K (-(∑ i, a i * y i)) * φ.ofLp a) *
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹ *
                  ∑ a', charQ K (∑ i, a' i * y i) * starRingEnd ℂ (φ.ofLp a')) =
                ((K : ℂ) ^ n)⁻¹ * ∑ a, ∑ a',
                  charQ K (∑ i, y i * (a' i - a i)) * (φ.ofLp a * starRingEnd ℂ (φ.ofLp a')) := by
              intro y
              rw [show ∀ u v t : ℂ, (u * v) * (u * t) = (u * u) * (v * t) by intros; ring,
                hsq_c]
              congr 1
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a' _ => ?_
              have hsub : ∑ i : Fin n, y i * (a' i - a i) =
                  -(∑ i, a i * y i) + ∑ i, a' i * y i := by
                rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => by ring
              rw [hsub, charQ_add]; ring
            simp_rw [hstep, ← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a' _ => ?_
            rw [Finset.sum_mul]
        _ = ((K : ℂ) ^ n)⁻¹ * ∑ a, ∑ a',
              (if a' - a = 0 then (K : ℂ) ^ n else 0) * (φ.ofLp a * starRingEnd ℂ (φ.ofLp a')) := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
            rw [sum_charQ_dot (fun i => a' i - a i)]
            rfl
        _ = ∑ a, φ.ofLp a * starRingEnd ℂ (φ.ofLp a) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp [inv_mul_cancel_left₀ hKne]
            · intro a' _ hne
              have hnz : a' - a ≠ 0 := sub_ne_zero.mpr hne
              simp [hnz]
            · intro h; exact False.elim (h (Finset.mem_univ a))
    have hR : (∑ y : Fin n → ZMod K,
          ‖(((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            ∑ a : Fin n → ZMod K, charQ K (-(∑ i, a i * y i)) * φ.ofLp a‖ ^ 2) =
        ∑ a : Fin n → ZMod K, ‖φ.ofLp a‖ ^ 2 := by
      exact_mod_cast hC
    have hsq : ‖(WithLp.toLp 2 fun y =>
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            ∑ a : Fin n → ZMod K, charQ K (-(∑ i, a i * y i)) * φ.ofLp a :
          EuclideanSpace ℂ (Fin n → ZMod K))‖ ^ 2 = ‖φ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact hR
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### ValueState circuit building blocks and binary decomposition -/

/-- Controlled XOR into the query register `(S, b, a) ↦ (S ⊕ f a, b, a)`. -/
noncomputable def ctrlXorQuery {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (f : W → (Fin n → Bool)) :
    ValueState (Fin n → Bool) V W ≃ₗᵢ[ℂ] ValueState (Fin n → Bool) V W where
  toFun ψ := WithLp.toLp 2 fun ⟨S, b, a⟩ => ψ.ofLp (fun i => xor (S i) (f a i), b, a)
  invFun ψ := WithLp.toLp 2 fun ⟨S, b, a⟩ => ψ.ofLp (fun i => xor (S i) (f a i), b, a)
  map_add' ψ₁ ψ₂ := by ext ⟨S, b, a⟩; rfl
  map_smul' r ψ := by ext ⟨S, b, a⟩; rfl
  left_inv ψ := by
    ext ⟨S, b, a⟩
    have hx : (fun i => xor (xor (S i) (f a i)) (f a i)) = S := by
      funext i; cases S i <;> cases f a i <;> rfl
    exact congrArg (fun S' => ψ.ofLp (S', b, a)) hx
  right_inv ψ := by
    ext ⟨S, b, a⟩
    have hx : (fun i => xor (xor (S i) (f a i)) (f a i)) = S := by
      funext i; cases S i <;> cases f a i <;> rfl
    exact congrArg (fun S' => ψ.ofLp (S', b, a)) hx
  norm_map' ψ := by
    let e : ((Fin n → Bool) × V × W) ≃ ((Fin n → Bool) × V × W) :=
      { toFun := fun ⟨S, b, a⟩ => (fun i => xor (S i) (f a i), b, a)
        invFun := fun ⟨S, b, a⟩ => (fun i => xor (S i) (f a i), b, a)
        left_inv := fun ⟨S, b, a⟩ => by
          refine Prod.ext (funext fun i => ?_) rfl
          dsimp only; cases S i <;> cases f a i <;> rfl
        right_inv := fun ⟨S, b, a⟩ => by
          refine Prod.ext (funext fun i => ?_) rfl
          dsimp only; cases S i <;> cases f a i <;> rfl }
    have hsq : ‖(WithLp.toLp 2 fun ⟨S, b, a⟩ => ψ.ofLp (fun i => xor (S i) (f a i), b, a) :
        ValueState (Fin n → Bool) V W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv e _ _ (fun ⟨_, _, _⟩ => rfl)
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem ctrlXorQuery_apply {n : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    (f : W → (Fin n → Bool)) (ψ : ValueState (Fin n → Bool) V W)
    (S : Fin n → Bool) (b : V) (a : W) :
    (ctrlXorQuery f ψ).ofLp (S, b, a) = ψ.ofLp (fun i => xor (S i) (f a i), b, a) := by
  rfl

/-- Lift `shiftFourier Q d` onto the value register of `ValueState ι (ZMod Q) W`. -/
noncomputable def liftShiftFourier {ι W : Type*} [Fintype ι] [Fintype W]
    (Q : ℕ) [NeZero Q] (d : ZMod Q) :
    ValueState ι (ZMod Q) W ≃ₗᵢ[ℂ] ValueState ι (ZMod Q) W where
  toFun ψ := WithLp.toLp 2 fun ⟨i, b, w⟩ => charQ Q (-(d * b)) * ψ.ofLp (i, b, w)
  invFun ψ := WithLp.toLp 2 fun ⟨i, b, w⟩ => charQ Q (d * b) * ψ.ofLp (i, b, w)
  map_add' ψ₁ ψ₂ := by ext ⟨i, b, w⟩; simp [mul_add]
  map_smul' r ψ := by ext ⟨i, b, w⟩; simp; ring
  left_inv ψ := by
    ext ⟨i, b, w⟩
    simp only [← mul_assoc, ← charQ_add, add_neg_cancel, charQ_zero, one_mul]
  right_inv ψ := by
    ext ⟨i, b, w⟩
    simp only [← mul_assoc, ← charQ_add, neg_add_cancel, charQ_zero, one_mul]
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨i, b, w⟩ => charQ Q (-(d * b)) * ψ.ofLp (i, b, w) :
        ValueState ι (ZMod Q) W)‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun ⟨i, b, w⟩ _ => ?_
      rw [norm_mul, norm_charQ, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem liftShiftFourier_apply {ι W : Type*} [Fintype ι] [Fintype W]
    (Q : ℕ) [NeZero Q] (d : ZMod Q) (ψ : ValueState ι (ZMod Q) W) (i : ι) (b : ZMod Q) (w : W) :
    (liftShiftFourier Q d ψ).ofLp (i, b, w) = charQ Q (-(d * b)) * ψ.ofLp (i, b, w) := by
  rfl

/-- Lift `invQftPow K n` onto the workspace register of
`ValueState ι V (Fin n → ZMod K)`. -/
noncomputable def liftInvQft {ι V : Type*} [Fintype ι] [Fintype V]
    (K : ℕ) [NeZero K] (n : ℕ) :
    ValueState ι V (Fin n → ZMod K) ≃ₗᵢ[ℂ] ValueState ι V (Fin n → ZMod K) where
  toFun ψ := WithLp.toLp 2 fun ⟨i, v, y⟩ =>
    (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
      ∑ a : Fin n → ZMod K, charQ K (-(∑ j : Fin n, a j * y j)) * ψ.ofLp (i, v, a)
  invFun ψ := WithLp.toLp 2 fun ⟨i, v, a⟩ =>
    (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
      ∑ y : Fin n → ZMod K, charQ K (∑ j : Fin n, a j * y j) * ψ.ofLp (i, v, y)
  map_add' ψ₁ ψ₂ := by
    ext ⟨i, v, y⟩
    simp only [WithLp.ofLp_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r ψ := by
    ext ⟨i, v, y⟩
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  left_inv ψ := by
    ext ⟨i, v, a⟩
    exact congrArg (fun φ : EuclideanSpace ℂ (Fin n → ZMod K) => φ.ofLp a)
      ((invQftPow K n).left_inv (WithLp.toLp 2 fun a' => ψ.ofLp (i, v, a')))
  right_inv ψ := by
    ext ⟨i, v, y⟩
    exact congrArg (fun φ : EuclideanSpace ℂ (Fin n → ZMod K) => φ.ofLp y)
      ((invQftPow K n).right_inv (WithLp.toLp 2 fun y' => ψ.ofLp (i, v, y')))
  norm_map' ψ := by
    have hsq : ‖(WithLp.toLp 2 fun ⟨i, v, y⟩ =>
          (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            ∑ a : Fin n → ZMod K, charQ K (-(∑ j : Fin n, a j * y j)) * ψ.ofLp (i, v, a) :
          ValueState ι V (Fin n → ZMod K))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      let φ : EuclideanSpace ℂ (Fin n → ZMod K) := WithLp.toLp 2 fun a => ψ.ofLp (i, v, a)
      have hslice : ‖invQftPow K n φ‖ ^ 2 = ‖φ‖ ^ 2 := by
        rw [(invQftPow K n).norm_map]
      simpa [EuclideanSpace.norm_sq_eq, φ, invQftPow] using hslice
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem liftInvQft_apply {ι V : Type*} [Fintype ι] [Fintype V]
    (K : ℕ) [NeZero K] (n : ℕ) (ψ : ValueState ι V (Fin n → ZMod K))
    (i : ι) (v : V) (y : Fin n → ZMod K) :
    (liftInvQft K n ψ).ofLp (i, v, y) =
      (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
        ∑ a : Fin n → ZMod K, charQ K (-(∑ j : Fin n, a j * y j)) * ψ.ofLp (i, v, a) := by
  rfl

/-- Binary bit-plane query set $S_r(a) = \{i : \mathrm{bit}_r(a_i) = 1\}$. -/
def bitSet {n K : ℕ} (r : ℕ) (a : Fin n → ZMod K) : Fin n → Bool :=
  fun i => (a i).val.testBit r

private theorem nat_binary_decomp :
    ∀ (m u : ℕ), u < 2 ^ m →
      ∑ r ∈ Finset.range m, 2 ^ r * (if u.testBit r = true then 1 else 0) = u := by
  intro m
  induction m with
  | zero => intro u hu; simp at hu ⊢; omega
  | succ m ih =>
    intro u hu
    rw [Finset.sum_range_succ']
    have hdiv_lt : u / 2 < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      omega
    have hshift : ∑ r ∈ Finset.range m,
          2 ^ (r + 1) * (if u.testBit (r + 1) = true then 1 else 0) =
        2 * ∑ r ∈ Finset.range m, 2 ^ r * (if (u / 2).testBit r = true then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.testBit_succ, pow_succ]
      ring
    rw [hshift, ih (u / 2) hdiv_lt, pow_zero, one_mul, Nat.testBit_zero]
    have hmod : (if decide (u % 2 = 1) = true then 1 else 0) = u % 2 := by
      rcases Nat.mod_two_eq_zero_or_one u with h | h <;> simp [h]
    rw [hmod]
    omega

private theorem zmod_binary_decomp {K : ℕ} [NeZero K] (a : ZMod K) :
    ∑ r ∈ Finset.range (Nat.clog 2 K),
      ((2 ^ r : ℕ) : ZMod K) * (if a.val.testBit r = true then (1 : ZMod K) else 0) = a := by
  have hlt : a.val < 2 ^ Nat.clog 2 K :=
    lt_of_lt_of_le (ZMod.val_lt a) (Nat.le_pow_clog (by norm_num) K)
  have hnat := nat_binary_decomp (Nat.clog 2 K) a.val hlt
  have hcast := congrArg (Nat.cast (R := ZMod K)) hnat
  rw [ZMod.natCast_zmod_val] at hcast
  conv_rhs => rw [← hcast]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs <;> simp

theorem binary_dot_decomp {n K : ℕ} [NeZero K] (a x : Fin n → ZMod K) :
    ∑ r ∈ Finset.range (Nat.clog 2 K),
      ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a) =
      ∑ i : Fin n, a i * x i := by
  simp only [subsetSumOracle, bitSet, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc ∑ r ∈ Finset.range (Nat.clog 2 K),
        ((2 ^ r : ℕ) : ZMod K) * (if (a i).val.testBit r = true then x i else 0)
      = (∑ r ∈ Finset.range (Nat.clog 2 K),
          ((2 ^ r : ℕ) : ZMod K) * (if (a i).val.testBit r = true then (1 : ZMod K) else 0)) *
          x i := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
    _ = a i * x i := by rw [zmod_binary_decomp]

/-- Initial normalized state $|\mathbf{0}\rangle \otimes |\chi_0\rangle \otimes |+_{K^n}\rangle$
on `ValueState (Fin n → Bool) (ZMod Q) (Fin n → ZMod K)`. -/
noncomputable def bvInitState (n K Q : ℕ) :
    ValueState (Fin n → Bool) (ZMod Q) (Fin n → ZMod K) :=
  WithLp.toLp 2 fun ⟨S, b, _⟩ =>
    if S = (fun _ => false) then
      (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) * (fourierKet Q 0).ofLp b
    else 0

theorem norm_bvInitState (n K Q : ℕ) [NeZero K] [NeZero Q] :
    ‖bvInitState n K Q‖ = 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by positivity
  have hsq : ‖bvInitState n K Q‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (fun _ : Fin n => false)]
    · simp only [bvInitState, ↓reduceIte, Fintype.sum_prod_type, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        inv_pow, Real.sq_sqrt hKnpos.le]
      have hfk : ∑ b : ZMod Q, ((K : ℝ) ^ n)⁻¹ * ‖(fourierKet Q 0).ofLp b‖ ^ 2 =
          ((K : ℝ) ^ n)⁻¹ := by
        rw [← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, norm_fourierKet, one_pow, mul_one]
      rw [Finset.sum_comm]
      have : ∑ x : Fin n → ZMod K, ∑ b : ZMod Q,
            ((K : ℝ) ^ n)⁻¹ * ‖(fourierKet Q 0).ofLp b‖ ^ 2 =
          ∑ x : Fin n → ZMod K, ((K : ℝ) ^ n)⁻¹ := by
        refine Finset.sum_congr rfl fun _ _ => hfk
      rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ hKnpos.ne'
    · intro S _ hS
      simp [bvInitState, hS]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  nlinarith [norm_nonneg (bvInitState n K Q)]

theorem subsetSumOracle_apply {n K : ℕ} (x : Fin n → ZMod K) (S : Fin n → Bool) :
    subsetSumOracle x S = ∑ i : Fin n, if S i = true then x i else 0 := by
  rfl

theorem bvInitState_apply (n K Q : ℕ)
    (S : Fin n → Bool) (b : ZMod Q) (a : Fin n → ZMod K) :
    (bvInitState n K Q).ofLp (S, b, a) =
      if S = (fun _ => false) then
        (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) * (fourierKet Q 0).ofLp b
      else 0 := by
  rfl

/-! ### Lemma 10 (`lem:exactqalgo`, [LSZ21, Lemma 9]) -/

/-- Circuit unitaries for Lemma 10 (`lem:exactqalgo`) using `Nat.clog 2 K` exact queries. -/
private noncomputable def exactQAlgoU (n K : ℕ) [NeZero K] :
    ℕ → ValueState (Fin n → Bool) (ZMod K) (Fin n → ZMod K) →ₗᵢ[ℂ]
      ValueState (Fin n → Bool) (ZMod K) (Fin n → ZMod K) :=
  let m := Nat.clog 2 K
  fun t =>
    if m = 0 then LinearIsometry.id
    else if t = 0 then
      ((liftShiftFourier K 1).trans (ctrlXorQuery (bitSet 0))).toLinearIsometry
    else if t < m then
      let prevMode : ZMod K := ((2 ^ (t - 1) : ℕ) : ZMod K)
      let nextMode : ZMod K := ((2 ^ t : ℕ) : ZMod K)
      (((ctrlXorQuery (bitSet (t - 1))).trans
        (ctrlXorQuery (bitSet t))).trans
        (liftShiftFourier K (nextMode - prevMode))).toLinearIsometry
    else if t = m then
      let prevMode : ZMod K := ((2 ^ (m - 1) : ℕ) : ZMod K)
      (((ctrlXorQuery (bitSet (m - 1))).trans
        (liftShiftFourier K (-prevMode))).trans
        (liftInvQft K n)).toLinearIsometry
    else LinearIsometry.id

private theorem exactQAlgo_invariant {n K : ℕ} [NeZero K] (hm : 0 < Nat.clog 2 K)
    (x : Fin n → ZMod K) :
    ∀ t < Nat.clog 2 K,
      runValue Cslib.Quantum.addStep (exactQAlgoU n K) (bvInitState n K K) (subsetSumOracle x) t =
        WithLp.toLp 2 fun ⟨S, b, a⟩ =>
          if S = bitSet t a then
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              charQ K (∑ r ∈ Finset.range t, ((2 ^ r : ℕ) : ZMod K) *
                subsetSumOracle x (bitSet r a)) *
              (fourierKet K ((2 ^ t : ℕ) : ZMod K)).ofLp b
          else 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    have hm0 : Nat.clog 2 K ≠ 0 := Nat.ne_of_gt hm
    ext ⟨S, b, a⟩
    simp only [runValue, exactQAlgoU, hm0, ↓reduceIte, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.trans_apply, ctrlXorQuery_apply, liftShiftFourier_apply,
      bvInitState_apply, Finset.range_zero, Finset.sum_empty, charQ_zero, mul_one, pow_zero,
      Nat.cast_one]
    have hxor : (fun i => xor (S i) (bitSet 0 a i)) = (fun _ => false) ↔ S = bitSet 0 a := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        cases hSi : S i <;> cases hbi : bitSet 0 a i <;> simp_all
      · intro h; subst h; funext i; cases bitSet 0 a i <;> rfl
    by_cases hS : S = bitSet 0 a
    · have h1 : (fun i => xor (S i) (bitSet 0 a i)) = (fun _ => false) := hxor.mpr hS
      rw [h1]
      simp only [hS, ↓reduceIte]
      have hfk : charQ K (-(1 * b)) * (fourierKet K 0).ofLp b =
          (fourierKet K 1).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod K) => φ.ofLp b)
          (shiftFourier_fourierKet K 1 0)
        simpa [shiftFourier_apply] using this
      rw [← hfk]; ring
    · have h1 : (fun i => xor (S i) (bitSet 0 a i)) ≠ (fun _ => false) :=
        fun h => hS (hxor.mp h)
      simp only [hS, h1, ↓reduceIte, mul_zero]
  | succ t ih =>
    intro hlt
    have hm0 : Nat.clog 2 K ≠ 0 := Nat.ne_of_gt hm
    have ht_lt : t < Nat.clog 2 K := Nat.lt_of_succ_lt hlt
    rw [runValue, ih ht_lt]
    ext ⟨S, b, a⟩
    have hts : t + 1 ≠ 0 := Nat.succ_ne_zero t
    simp only [exactQAlgoU, hm0, hts, hlt, ↓reduceIte, Nat.add_sub_cancel,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
      liftShiftFourier_apply, ctrlXorQuery_apply, valueOracle_apply, addStep_apply]
    have hxor : (fun i => xor (xor (S i) (bitSet (t + 1) a i)) (bitSet t a i)) = bitSet t a ↔
        S = bitSet (t + 1) a := by
      constructor
      · intro h; funext i
        have hi := congrFun h i
        cases hSi : S i <;> cases hb1 : bitSet (t + 1) a i <;>
          cases hb0 : bitSet t a i <;> simp_all
      · intro h; subst h; funext i
        cases bitSet (t + 1) a i <;> cases bitSet t a i <;> rfl
    by_cases hS : S = bitSet (t + 1) a
    · have harg : (fun i => xor (xor (S i) (bitSet (t + 1) a i)) (bitSet t a i)) = bitSet t a :=
        hxor.mpr hS
      rw [harg]
      simp only [hS, ↓reduceIte]
      have hadd : (fourierKet K ((2 ^ t : ℕ) : ZMod K)).ofLp
            (b - subsetSumOracle x (bitSet t a)) =
          charQ K (((2 ^ t : ℕ) : ZMod K) * subsetSumOracle x (bitSet t a)) *
            (fourierKet K ((2 ^ t : ℕ) : ZMod K)).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod K) => φ.ofLp b)
          (addStep_fourierKet K (subsetSumOracle x (bitSet t a)) ((2 ^ t : ℕ) : ZMod K))
        simpa using this
      have hshift : charQ K (-((((2 ^ (t + 1) : ℕ) : ZMod K) - ((2 ^ t : ℕ) : ZMod K)) * b)) *
            (fourierKet K ((2 ^ t : ℕ) : ZMod K)).ofLp b =
          (fourierKet K ((2 ^ (t + 1) : ℕ) : ZMod K)).ofLp b := by
        have := congrArg (fun φ : EuclideanSpace ℂ (ZMod K) => φ.ofLp b)
          (shiftFourier_fourierKet K (((2 ^ (t + 1) : ℕ) : ZMod K) - ((2 ^ t : ℕ) : ZMod K))
            ((2 ^ t : ℕ) : ZMod K))
        simpa [shiftFourier_apply, add_sub_cancel] using this
      rw [hadd, Finset.sum_range_succ, charQ_add, ← hshift]
      ring
    · have harg : (fun i => xor (xor (S i) (bitSet (t + 1) a i)) (bitSet t a i)) ≠ bitSet t a :=
        fun h => hS (hxor.mp h)
      simp only [hS, harg, ↓reduceIte, mul_zero]

/-- **Lemma 10 (`lem:exactqalgo`, `main.tex:577-579`, [LSZ21, Lemma 9])**:
For any $n \in \mathbb{N}$ and $K \ge 1$, there exists a quantum value-query algorithm on
`Cslib.Quantum.runValue Cslib.Quantum.addStep` making exactly $\lceil \log_2 K \rceil$ queries
to the modular subset-sum oracle $S \mapsto \sum_{i \in S} x_i \bmod K$ that learns every
$x \in \{0, \dots, K - 1\}^n$ with probability $1$ (zero error). -/
theorem lem_exactqalgo (n K : ℕ) [NeZero K] :
    ∃ (U : ℕ → ValueState (Fin n → Bool) (ZMod K) (Fin n → ZMod K) →ₗᵢ[ℂ]
        ValueState (Fin n → Bool) (ZMod K) (Fin n → ZMod K))
      (ψ₀ : ValueState (Fin n → Bool) (ZMod K) (Fin n → ZMod K))
      (_ : ‖ψ₀‖ = 1),
      ∀ x : Fin n → ZMod K,
        measureProb (runValue Cslib.Quantum.addStep U ψ₀ (subsetSumOracle x) (Nat.clog 2 K))
          (Finset.univ.filter fun p => p.2.2 = x) = 1 := by
  refine ⟨exactQAlgoU n K, bvInitState n K K, norm_bvInitState n K K, fun x => ?_⟩
  set m := Nat.clog 2 K with hm_def
  by_cases hm0 : m = 0
  · have hK1 : K = 1 := by
      have hle := Nat.le_pow_clog (by norm_num : 1 < 2) K
      have hpos : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
      rw [← hm_def, hm0, pow_zero] at hle
      omega
    have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × ZMod K × (Fin n → ZMod K) =>
        p.2.2 = x) = Finset.univ := by
      ext ⟨S, b, a⟩
      simp only [mem_filter, mem_univ, true_and, iff_true]
      funext i
      exact ZMod.val_injective K (by have := ZMod.val_lt (a i); have := ZMod.val_lt (x i); omega)
    rw [hfilt, measureProb_univ, norm_runValue, norm_bvInitState, one_pow]
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    have hfinal : runValue Cslib.Quantum.addStep (exactQAlgoU n K) (bvInitState n K K)
          (subsetSumOracle x) m =
        WithLp.toLp 2 fun ⟨S, b, y⟩ =>
          if S = (fun _ => false) ∧ y = x then (fourierKet K 0).ofLp b else 0 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, runValue]
      rw [exactQAlgo_invariant hm x (m - 1) (by omega)]
      ext ⟨S, b, y⟩
      have hmne : ¬ m < m := Nat.lt_irrefl m
      rw [← hm_eq]
      simp only [exactQAlgoU, ← hm_def, hm0, hmne, ↓reduceIte,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply,
        liftInvQft_apply, liftShiftFourier_apply, ctrlXorQuery_apply,
        valueOracle_apply, addStep_apply]
      by_cases hS : S = (fun _ => false)
      · subst hS
        have hxor_id : ∀ a : Fin n → ZMod K,
            (fun i => xor false (bitSet (m - 1) a i)) = bitSet (m - 1) a := fun a => by
          funext i; cases bitSet (m - 1) a i <;> rfl
        have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
        have hKnpos : (0 : ℝ) < (K : ℝ) ^ n := by positivity
        have hsq_c : (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) = ((K : ℂ) ^ n)⁻¹ := by
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hKnpos.le]
          push_cast; rfl
        have hKne : ((K : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne K))
        have hterm : ∀ a : Fin n → ZMod K,
            charQ K (-(∑ j, a j * y j)) *
              (charQ K (-(-((2 ^ (m - 1) : ℕ) : ZMod K) * b)) *
                (if (fun i => xor false (bitSet (m - 1) a i)) = bitSet (m - 1) a then
                  (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                    charQ K (∑ r ∈ Finset.range (m - 1),
                      ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) *
                    (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp
                      (b - subsetSumOracle x (fun i => xor false (bitSet (m - 1) a i)))
                else 0)) =
            (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              charQ K (∑ j, a j * (x j - y j)) * (fourierKet K 0).ofLp b := by
          intro a
          simp only [hxor_id a, ↓reduceIte]
          have hadd : (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp
                (b - subsetSumOracle x (bitSet (m - 1) a)) =
              charQ K (((2 ^ (m - 1) : ℕ) : ZMod K) * subsetSumOracle x (bitSet (m - 1) a)) *
                (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp b := by
            have := congrArg (fun φ : EuclideanSpace ℂ (ZMod K) => φ.ofLp b)
              (addStep_fourierKet K (subsetSumOracle x (bitSet (m - 1) a))
                ((2 ^ (m - 1) : ℕ) : ZMod K))
            simpa using this
          have hshift : charQ K (-(-((2 ^ (m - 1) : ℕ) : ZMod K) * b)) *
                (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp b =
              (fourierKet K 0).ofLp b := by
            have := congrArg (fun φ : EuclideanSpace ℂ (ZMod K) => φ.ofLp b)
              (shiftFourier_fourierKet K (-((2 ^ (m - 1) : ℕ) : ZMod K))
                ((2 ^ (m - 1) : ℕ) : ZMod K))
            simpa [shiftFourier_apply] using this
          have hsum_full : (∑ r ∈ Finset.range (m - 1),
                ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) +
                ((2 ^ (m - 1) : ℕ) : ZMod K) * subsetSumOracle x (bitSet (m - 1) a) =
              ∑ j : Fin n, a j * x j := by
            rw [← Finset.sum_range_succ, ← hm_eq]
            exact binary_dot_decomp a x
          have hphase : charQ K (-(∑ j, a j * y j)) *
              (charQ K (∑ r ∈ Finset.range (m - 1),
                ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) *
              charQ K (((2 ^ (m - 1) : ℕ) : ZMod K) * subsetSumOracle x (bitSet (m - 1) a))) =
              charQ K (∑ j, a j * (x j - y j)) := by
            rw [← charQ_add, hsum_full, ← charQ_add]
            congr 1
            rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hadd]
          calc charQ K (-(∑ j, a j * y j)) *
                (charQ K (-(-((2 ^ (m - 1) : ℕ) : ZMod K) * b)) *
                  ((((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                    charQ K (∑ r ∈ Finset.range (m - 1),
                      ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) *
                    (charQ K (((2 ^ (m - 1) : ℕ) : ZMod K) *
                      subsetSumOracle x (bitSet (m - 1) a)) *
                      (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp b)))
              = (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  (charQ K (-(∑ j, a j * y j)) *
                    (charQ K (∑ r ∈ Finset.range (m - 1),
                      ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) *
                    charQ K (((2 ^ (m - 1) : ℕ) : ZMod K) *
                      subsetSumOracle x (bitSet (m - 1) a)))) *
                  (charQ K (-(-((2 ^ (m - 1) : ℕ) : ZMod K) * b)) *
                    (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp b) := by ring
            _ = (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ K (∑ j, a j * (x j - y j)) * (fourierKet K 0).ofLp b := by
                rw [hphase, hshift]
        simp_rw [hterm]
        calc (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
              ∑ a : Fin n → ZMod K,
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ K (∑ j, a j * (x j - y j)) * (fourierKet K 0).ofLp b
            = ((K : ℂ) ^ n)⁻¹ *
                (∑ a : Fin n → ZMod K, charQ K (∑ j, a j * (x j - y j))) *
                (fourierKet K 0).ofLp b := by
              rw [← Finset.sum_mul, ← Finset.mul_sum, ← mul_assoc, ← mul_assoc, hsq_c]
          _ = ((K : ℂ) ^ n)⁻¹ * (if x - y = 0 then (K : ℂ) ^ n else 0) *
                (fourierKet K 0).ofLp b := by
              rw [sum_charQ_dot (fun j => x j - y j)]; rfl
          _ = if True ∧ y = x then (fourierKet K 0).ofLp b else 0 := by
              by_cases hyx : y = x
              · subst hyx; simp [inv_mul_cancel₀ hKne]
              · have hnz : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hyx)
                simp [hyx, hnz]
      · simp only [hS, false_and, ↓reduceIte]
        have hzero : ∀ a : Fin n → ZMod K,
            (fun i => xor (S i) (bitSet (m - 1) a i)) ≠ bitSet (m - 1) a := by
          intro a heq
          apply hS
          funext i
          have hi := congrFun heq i
          cases hSi : S i <;> cases hbi : bitSet (m - 1) a i <;> simp [hSi, hbi] at hi ⊢
        have hsum0 : ∑ a : Fin n → ZMod K, charQ K (-(∑ j, a j * y j)) *
            (charQ K (-(-((2 ^ (m - 1) : ℕ) : ZMod K) * b)) *
              (if (fun i => xor (S i) (bitSet (m - 1) a i)) = bitSet (m - 1) a then
                (((Real.sqrt ((K : ℝ) ^ n) : ℝ) : ℂ)⁻¹) *
                  charQ K (∑ r ∈ Finset.range (m - 1),
                    ((2 ^ r : ℕ) : ZMod K) * subsetSumOracle x (bitSet r a)) *
                  (fourierKet K ((2 ^ (m - 1) : ℕ) : ZMod K)).ofLp
                    (b - subsetSumOracle x (fun i => xor (S i) (bitSet (m - 1) a i)))
              else 0)) = 0 := by
          refine Finset.sum_eq_zero fun a _ => by simp [hzero a]
        rw [hsum0, mul_zero]
    rw [hfinal, measureProb]
    have hsum_eq : ∑ p ∈ Finset.univ.filter
          (fun p : (Fin n → Bool) × ZMod K × (Fin n → ZMod K) => p.2.2 = x),
          ‖if p.1 = (fun _ => false) ∧ p.2.2 = x then (fourierKet K 0).ofLp p.2.1 else 0‖ ^ 2 =
        ∑ b : ZMod K, ‖(fourierKet K 0).ofLp b‖ ^ 2 := by
      rw [Finset.sum_filter, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ : Fin n => false)]
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact False.elim (h (Finset.mem_univ x))
      · intro S _ hS
        refine Finset.sum_eq_zero fun p _ => by simp [hS]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [hsum_eq, ← EuclideanSpace.norm_sq_eq, norm_fourierKet, one_pow]


end Papers.arxiv_2109_02115
