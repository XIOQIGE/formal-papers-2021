module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander M. Romanov, "On the number of
   $q$-ary quasi-perfect codes with covering radius 2", arXiv:2111.00774 (v1),
   https://arxiv.org/abs/2111.00774. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00774.CosetTransversal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic

/-!
# Section 4 (Part 2): Lower Bound on Nonequivalent Quasi-Perfect Codes (Theorem 8 and Corollary 9)

This module formalizes Theorem 8 and Corollary 9 of Section 4 (*Lower bound*) of
Alexander M. Romanov, *"On the number of $q$-ary quasi-perfect codes with covering radius 2"*
(`arXiv:2111.00774v1`), together with concrete intended-domain non-vacuity witnesses over
`ZMod 3` ($q = 3$, $m = 2, 3$):

1. **Theorem 8 (``) and Corollary 9 (``)**:
   - `theorem_8` and `theorem_8_real`: for $q \ge 3$, $m \ge 2$, and $n = q^m$, there are more than
     $q^{q^{[m]_q - m} - n(m + 2)}$ pairwise nonequivalent $q$-ary quasi-perfect codes containing
     $\mathbf{0}$ with parameters $(n, q^{n - m - 1}, 3; 2)_q$.
   - `corollary_9`: for $q \ge 3$ and any $\varepsilon > 0$ ($c = \frac{1}{q} - \varepsilon$), for
     all sufficiently large $n = q^m$ ($m \ge 2$), there are more than $q^{q^{c n}}$ pairwise
     nonequivalent $q$-ary nonlinear quasi-perfect codes containing $\mathbf{0}$ with parameters
     $(n, q^{n - m - 1}, 3; 2)_q$.
2. **Intended-domain non-vacuity witnesses over `ZMod 3`**:
   - `nonvacuity_propositions_1_and_2_zmod3` ($q = 3, m = 2$).
   - `nonvacuity_proposition_3_zmod3` ($q = 3, m = 2$).
   - `nonvacuity_proposition_5_zmod3` ($q = 3, m = 2$).
   - `nonvacuity_theorem_6_zmod3` and `nonvacuity_theorem_6_zero_mem_zmod3` ($q = 3, m = 2$).
   - `nonvacuity_theorem_8_zmod3` ($q = 3, m = 3$).
-/

public section

noncomputable section

namespace Papers.arxiv_2111_00774

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators

variable (F : Type*) [Field F] [Fintype F]

/-! ### 1. Theorem 8 and Corollary 9 -/

/-- **Theorem 8** (``): let $q = |F| \ge 3$, $m \ge 2$, and $n = q^m$. Then there are
more than $q^{q^{[m]_q - m} - n(m + 2)}$ pairwise nonequivalent $q$-ary quasi-perfect codes
containing $\mathbf{0}$ with parameters $(n, q^{n - m - 1}, 3; 2)_q$. -/
theorem theorem_8 [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) :
    let q := Fintype.card F
    let n := q ^ m
    ∃ S : Finset (Set ((Fin m → F) → F)),
      (∀ C ∈ S, (0 : (Fin m → F) → F) ∈ C ∧ IsQuasiPerfectCode C ∧
        HasCodeParameters F C n (q ^ (n - m - 1)) 3 2) ∧
      (S : Set (Set ((Fin m → F) → F))).Pairwise (fun C₁ C₂ ↦ ¬AreEquivalentCodes F C₁ C₂) ∧
      q ^ (q ^ (QAnalogue.qInt q m - m) - n * (m + 2)) < #S := by
  classical
  dsimp only
  let q := Fintype.card F
  let n := q ^ m
  let P_i : Fin m → F := 0
  by_cases hexp_le : q ^ (QAnalogue.qInt q m - m) ≤ n * (m + 2)
  · have hsub0 : q ^ (QAnalogue.qInt q m - m) - n * (m + 2) = 0 := Nat.sub_eq_zero_of_le hexp_le
    rw [hsub0, pow_zero]
    obtain ⟨x₁, hx₁_rm, hx₁_not⟩ := exists_mem_rmCodimTwo_notMem_tripleSubspace F hq hm P_i
    let C₀ : Set ((Fin m → F) → F) := rmCodimTwo F m
    let C₁ : Set ((Fin m → F) → F) := singleSwitchedCode F m P_i x₁ 1
    have hnot_eq : ¬AreEquivalentCodes F C₀ C₁ :=
      not_areEquivalentCodes_of_isLinearCode_singleSwitchedCode F hq hm P_i
        hx₁_rm one_ne_zero (isLinearCode_coe F (rmCodimTwo F m))
    have hC₀_ne_C₁ : C₀ ≠ C₁ := fun h ↦ hnot_eq (h ▸ areEquivalentCodes_refl F C₀)
    refine ⟨{C₀, C₁}, ?_, ?_, ?_⟩
    · intro C hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl
      · exact ⟨Submodule.zero_mem _, proposition_2 F hq (by omega)⟩
      · obtain ⟨_, hqp, hpar⟩ := theorem_6 F hq hm P_i hx₁_rm one_ne_zero
        exact ⟨(zero_mem_singleSwitchedCode_iff F hx₁_rm one_ne_zero).mpr hx₁_not, hqp, hpar⟩
    · rw [Finset.coe_insert, Finset.coe_singleton]
      refine Set.Pairwise.insert (Set.pairwise_singleton _ _) fun y hy _ ↦ ?_
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact ⟨hnot_eq, fun h ↦ hnot_eq (areEquivalentCodes_symm h)⟩
    · rw [Finset.card_pair hC₀_ne_C₁]
      omega
  · push Not at hexp_le
    let X := Finset.univ.image
      (multiSwitchedCode F P_i (tripleCosetRep F m P_i) :
        (TripleCosetIndex F m P_i → F) → Set ((Fin m → F) → F))
    have hcard_X : #X = q ^ (q ^ (QAnalogue.qInt q m - m)) :=
      card_image_multiSwitchedCode F hq (by omega) P_i
    have hX_codes :
        ∀ C ∈ X, IsQuasiPerfectCode C ∧ HasCodeParameters F C n (q ^ (n - m - 1)) 3 2 := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨lam, _, rfl⟩
      exact theorem_7 F hq hm P_i (tripleCosetRep F m P_i)
        (card_tripleCosetIndex F hq (by omega) P_i)
        (tripleCosetRep_mem_rmCodimTwo F m P_i)
        (pairwise_disjoint_tripleCoset_tripleCosetRep F m P_i) lam
    have hX_ne : ∀ C ∈ X, C.Nonempty := by
      intro C hC
      have hcard := (hX_codes C hC).2.card_eq
      exact Set.nonempty_of_ncard_ne_zero (hcard ▸ (Nat.pow_pos (by omega : 0 < q)).ne')
    obtain ⟨S, hS_mem, hS_pair, hS_bound⟩ :=
      exists_pairwise_not_areEquivalentCodes_zero_mem_subset F X hX_ne
    refine ⟨S, ?_, hS_pair, ?_⟩
    · intro C' hC'
      obtain ⟨h0, C, hCX, hCEq⟩ := hS_mem C' hC'
      obtain ⟨hqp, hpar⟩ := hX_codes C hCX
      exact ⟨h0, hCEq.isQuasiPerfectCode_iff.mp hqp, hCEq.hasCodeParameters_iff.mp hpar⟩
    · let B := (q - 1) ^ n * n.factorial * q ^ n
      have hB_lt : B < q ^ (n * (m + 2)) := equivClassBound_lt_pow (by omega)
      have hmul_lt :
          q ^ (q ^ (QAnalogue.qInt q m - m) - n * (m + 2)) * B < #S * B := by
        calc
          q ^ (q ^ (QAnalogue.qInt q m - m) - n * (m + 2)) * B
            < q ^ (q ^ (QAnalogue.qInt q m - m) - n * (m + 2)) * q ^ (n * (m + 2)) :=
              Nat.mul_lt_mul_of_pos_left hB_lt (Nat.pow_pos (by omega))
          _ = q ^ (q ^ (QAnalogue.qInt q m - m)) := by
              rw [← pow_add, Nat.sub_add_cancel (le_of_lt hexp_le)]
          _ = #X := hcard_X.symm
          _ ≤ #S * B := hS_bound
      exact Nat.lt_of_mul_lt_mul_right hmul_lt

/-- Real-exponent formulation of **Theorem 8** (``), avoiding natural-number
subtraction in the outer exponent. -/
theorem theorem_8_real [DecidableEq F] {m : ℕ}
    (hq : 3 ≤ Fintype.card F) (hm : 2 ≤ m) :
    let q := Fintype.card F
    let n := q ^ m
    ∃ S : Finset (Set ((Fin m → F) → F)),
      (∀ C ∈ S, (0 : (Fin m → F) → F) ∈ C ∧ IsQuasiPerfectCode C ∧
        HasCodeParameters F C n (q ^ (n - m - 1)) 3 2) ∧
      (S : Set (Set ((Fin m → F) → F))).Pairwise (fun C₁ C₂ ↦ ¬AreEquivalentCodes F C₁ C₂) ∧
      (q : ℝ) ^ ((q : ℝ) ^ (QAnalogue.qInt q m - m) - (n : ℝ) * ((m : ℝ) + 2)) < (#S : ℝ) := by
  dsimp only
  let q := Fintype.card F
  let n := q ^ m
  obtain ⟨S, hS_codes, hS_pair, hS_lt⟩ := theorem_8 F hq hm
  refine ⟨S, hS_codes, hS_pair, ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
  have hexp_le :
      (q : ℝ) ^ (QAnalogue.qInt q m - m) - (n : ℝ) * ((m : ℝ) + 2) ≤
        ((q ^ (QAnalogue.qInt q m - m) - n * (m + 2) : ℕ) : ℝ) := by
    by_cases h : n * (m + 2) ≤ q ^ (QAnalogue.qInt q m - m)
    · rw [Nat.cast_sub h]
      push_cast
      exact le_refl _
    · push Not at h
      have hsub0 : q ^ (QAnalogue.qInt q m - m) - n * (m + 2) = 0 :=
        Nat.sub_eq_zero_of_le (le_of_lt h)
      rw [hsub0, Nat.cast_zero, sub_nonpos]
      exact_mod_cast le_of_lt h
  calc
    (q : ℝ) ^ ((q : ℝ) ^ (QAnalogue.qInt q m - m) - (n : ℝ) * ((m : ℝ) + 2))
      ≤ (q : ℝ) ^ (((q ^ (QAnalogue.qInt q m - m) - n * (m + 2) : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hq1 hexp_le
    _ = ((q ^ (q ^ (QAnalogue.qInt q m - m) - n * (m + 2)) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        norm_cast
    _ < (#S : ℝ) := by exact_mod_cast hS_lt

/-- For $m \ge 3$, $[m]_q \ge 1 + q + q^{m - 1}$. -/
private theorem add_add_pow_sub_one_le_qInt {q m : ℕ} (hm : 3 ≤ m) :
    1 + q + q ^ (m - 1) ≤ QAnalogue.qInt q m := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
  | succ k hk ih =>
    rw [QAnalogue.qInt_succ, Nat.add_sub_cancel]
    have : 1 + q ≤ QAnalogue.qInt q k := by omega
    omega

/-- For $q \ge 3$ and $m \ge 3$, $3 m \le q^{m - 1}$. -/
private theorem three_mul_le_pow_sub_one {q m : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) :
    3 * m ≤ q ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base =>
    calc
      3 * 3 = 3 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
  | succ k hk ih =>
    rw [Nat.add_sub_cancel]
    have hpow : q ^ k = q ^ (k - 1) * q := by
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
      rw [← pow_succ, hk1]
    rw [hpow]
    calc
      3 * (k + 1) ≤ 3 * k * 3 := by omega
      _ ≤ q ^ (k - 1) * q := Nat.mul_le_mul ih hq

/-- For $q \ge 3$ and $m \ge 3$, $2 m + 3 \le [m]_q - m - 1$. -/
private theorem two_mul_add_three_le_qInt_sub {q m : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) :
    2 * m + 3 ≤ QAnalogue.qInt q m - m - 1 := by
  have h1 := add_add_pow_sub_one_le_qInt (q := q) hm
  have h2 := three_mul_le_pow_sub_one hq hm
  omega

/-- For $q \ge 3$ and $m \ge 3$,
$q^{[m]_q - m - 1} + q^m (m + 2) + 1 \le q^{[m]_q - m}$. -/
private theorem pow_qInt_sub_add_le {q m : ℕ} (hq : 3 ≤ q) (hm : 3 ≤ m) :
    q ^ (QAnalogue.qInt q m - m - 1) + q ^ m * (m + 2) + 1 ≤
      q ^ (QAnalogue.qInt q m - m) := by
  have hsub_ge : 2 * m + 3 ≤ QAnalogue.qInt q m - m - 1 := two_mul_add_three_le_qInt_sub hq hm
  have hexp_succ : QAnalogue.qInt q m - m = (QAnalogue.qInt q m - m - 1) + 1 := by omega
  have hpow_ge : ∀ k : ℕ, k + 1 ≤ q ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      calc
        k + 1 + 1 ≤ (k + 1) * 3 := by omega
        _ ≤ q ^ k * q := Nat.mul_le_mul ih hq
  have hm3 : m + 3 ≤ q ^ (m + 3) := (by omega : m + 3 ≤ m + 3 + 1).trans (hpow_ge (m + 3))
  have hbound : q ^ m * (m + 2) + 1 ≤ q ^ (QAnalogue.qInt q m - m - 1) := by
    calc
      q ^ m * (m + 2) + 1 ≤ q ^ m * (m + 2) + q ^ m :=
        Nat.add_le_add_left (Nat.pow_pos (by omega)) _
      _ = q ^ m * (m + 3) := by ring
      _ ≤ q ^ m * q ^ (m + 3) := Nat.mul_le_mul_left _ hm3
      _ = q ^ (2 * m + 3) := by rw [← pow_add]; congr 1; omega
      _ ≤ q ^ (QAnalogue.qInt q m - m - 1) := Nat.pow_le_pow_right (by omega) hsub_ge
  rw [hexp_succ, pow_succ]
  calc
    q ^ (QAnalogue.qInt q m - m - 1) + q ^ m * (m + 2) + 1
      ≤ q ^ (QAnalogue.qInt q m - m - 1) * 3 := by omega
    _ ≤ q ^ (QAnalogue.qInt q m - m - 1) * q := Nat.mul_le_mul_left _ hq

/-- For $q \ge 3$ and every $m \in \mathbb{N}$, $m \cdot m \le q^m$. -/
private theorem mul_self_le_pow_of_three_le {q : ℕ} (hq : 3 ≤ q) (m : ℕ) :
    m * m ≤ q ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rcases k with _ | _ | k
    · simp; omega
    · calc
        2 * 2 ≤ 3 ^ 2 := by decide
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
    · rw [pow_succ]
      have hsq : (k + 1 + 1 + 1) * (k + 1 + 1 + 1) ≤ (k + 1 + 1) * (k + 1 + 1) * 3 := by
        nlinarith
      exact hsq.trans (Nat.mul_le_mul ih hq)

/-- **Corollary 9** (``): let $q = |F| \ge 3$ and $\varepsilon > 0$, and set
$c = \frac{1}{q} - \varepsilon$. Then for all sufficiently large $n = q^m$ ($m \ge 2$), there are
more than $q^{q^{c n}}$ pairwise nonequivalent $q$-ary nonlinear quasi-perfect codes containing
$\mathbf{0}$ with parameters $(n, q^{n - m - 1}, 3; 2)_q$. -/
theorem corollary_9 [DecidableEq F] {ε : ℝ} (hq : 3 ≤ Fintype.card F) (hε : 0 < ε) :
    let q := Fintype.card F
    let c : ℝ := 1 / (q : ℝ) - ε
    ∃ N₀ : ℕ, ∀ {m : ℕ}, 2 ≤ m → N₀ ≤ q ^ m →
      let n := q ^ m
      ∃ S : Finset (Set ((Fin m → F) → F)),
        (∀ C ∈ S, (0 : (Fin m → F) → F) ∈ C ∧ IsNonlinearCode F C ∧
          IsQuasiPerfectCode C ∧ HasCodeParameters F C n (q ^ (n - m - 1)) 3 2) ∧
        (S : Set (Set ((Fin m → F) → F))).Pairwise (fun C₁ C₂ ↦ ¬AreEquivalentCodes F C₁ C₂) ∧
        (q : ℝ) ^ ((q : ℝ) ^ (c * (n : ℝ))) < (#S : ℝ) := by
  classical
  dsimp only
  let q := Fintype.card F
  let c : ℝ := 1 / (q : ℝ) - ε
  let M₀ : ℕ := max 3 (Nat.ceil (1 / ε))
  refine ⟨q ^ M₀, ?_⟩
  intro m _ hN₀
  let n := q ^ m
  have hm_ge_M₀ : M₀ ≤ m :=
    (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hN₀
  have hm3 : 3 ≤ m := (le_max_left 3 _).trans hm_ge_M₀
  have hm_ceil : Nat.ceil (1 / ε) ≤ m := (le_max_right 3 _).trans hm_ge_M₀
  obtain ⟨X, hX_codes, hX_card⟩ :=
    exists_nonlinear_multiSwitchedCode_finset F hq (by omega) 0
  have hX_ne : ∀ C ∈ X, C.Nonempty := by
    intro C hC
    have hcard := (hX_codes C hC).2.2.2.card_eq
    exact Set.nonempty_of_ncard_ne_zero (hcard ▸ (Nat.pow_pos (by omega : 0 < q)).ne')
  obtain ⟨S, hS_mem, hS_pair, hS_bound⟩ :=
    exists_pairwise_not_areEquivalentCodes_zero_mem_subset F X hX_ne
  refine ⟨S, ?_, hS_pair, ?_⟩
  · intro C' hC'
    obtain ⟨h0, C, hCX, hCEq⟩ := hS_mem C' hC'
    obtain ⟨_, hnot_lin, hqp, hpar⟩ := hX_codes C hCX
    refine ⟨h0, ?_, hCEq.isQuasiPerfectCode_iff.mp hqp, hCEq.hasCodeParameters_iff.mp hpar⟩
    rw [isNonlinearCode_def]
    intro hlin'
    exact hnot_lin C' hlin' (areEquivalentCodes_symm hCEq)
  · let B := (q - 1) ^ n * n.factorial * q ^ n
    have hB_lt : B < q ^ (n * (m + 2)) := equivClassBound_lt_pow (by omega)
    have hexp_bound :
        q ^ (QAnalogue.qInt q m - m - 1) + n * (m + 2) ≤ q ^ (QAnalogue.qInt q m - m) - 1 := by
      have h := pow_qInt_sub_add_le (q := q) hq hm3
      dsimp only [n]
      omega
    have hmul_lt :
        q ^ (q ^ (QAnalogue.qInt q m - m - 1)) * B < #S * B := by
      calc
        q ^ (q ^ (QAnalogue.qInt q m - m - 1)) * B
          < q ^ (q ^ (QAnalogue.qInt q m - m - 1)) * q ^ (n * (m + 2)) :=
            Nat.mul_lt_mul_of_pos_left hB_lt (Nat.pow_pos (by omega))
        _ = q ^ (q ^ (QAnalogue.qInt q m - m - 1) + n * (m + 2)) := by rw [← pow_add]
        _ ≤ q ^ (q ^ (QAnalogue.qInt q m - m) - 1) :=
            Nat.pow_le_pow_right (by omega) hexp_bound
        _ ≤ #X := hX_card
        _ ≤ #S * B := hS_bound
    have hS_gt_nat : q ^ (q ^ (QAnalogue.qInt q m - m - 1)) < #S :=
      Nat.lt_of_mul_lt_mul_right hmul_lt
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hεn_ge_m : (m : ℝ) ≤ ε * (n : ℝ) := by
      have h1 : 1 / ε ≤ (m : ℝ) := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hm_ceil)
      have h2 : (m : ℝ) * (1 / ε) ≤ (m : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m)
      have h3 : (m : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
        have hsq := mul_self_le_pow_of_three_le (q := q) hq m
        exact_mod_cast hsq
      have h4 : (m : ℝ) / ε ≤ (n : ℝ) := by
        simpa [div_eq_mul_inv] using h2.trans h3
      have h5 := (div_le_iff₀ hε).mp h4
      linarith
    have hcn_le : c * (n : ℝ) ≤ ((QAnalogue.qInt q m - m - 1 : ℕ) : ℝ) := by
      have hnq : (1 / (q : ℝ)) * (n : ℝ) = ((q ^ (m - 1) : ℕ) : ℝ) := by
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
        have hn_eq : (n : ℝ) = (q : ℝ) * ((q ^ (m - 1) : ℕ) : ℝ) := by
          dsimp [n]
          rw [← hm1, pow_succ']
          push_cast
          rfl
        rw [hn_eq, one_div, inv_mul_cancel_left₀ (ne_of_gt hq_pos)]
      have hcn_eq : c * (n : ℝ) = ((q ^ (m - 1) : ℕ) : ℝ) - ε * (n : ℝ) := by
        dsimp [c]
        rw [sub_mul, hnq]
      have hsub_ge :
          ((q ^ (m - 1) : ℕ) : ℝ) - (m : ℝ) ≤ ((QAnalogue.qInt q m - m - 1 : ℕ) : ℝ) := by
        have h1 := add_add_pow_sub_one_le_qInt (q := q) hm3
        have h2 := three_mul_le_pow_sub_one (q := q) hq hm3
        have hnat : q ^ (m - 1) ≤ (QAnalogue.qInt q m - m - 1) + m := by omega
        have hreal :
            ((q ^ (m - 1) : ℕ) : ℝ) ≤ ((QAnalogue.qInt q m - m - 1 : ℕ) : ℝ) + (m : ℝ) := by
          exact_mod_cast hnat
        linarith
      rw [hcn_eq]
      linarith
    have hrpow1 :
        (q : ℝ) ^ (c * (n : ℝ)) ≤ ((q ^ (QAnalogue.qInt q m - m - 1) : ℕ) : ℝ) := by
      calc
        (q : ℝ) ^ (c * (n : ℝ))
          ≤ (q : ℝ) ^ (((QAnalogue.qInt q m - m - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 hcn_le
        _ = ((q ^ (QAnalogue.qInt q m - m - 1) : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]
            norm_cast
    calc
      (q : ℝ) ^ ((q : ℝ) ^ (c * (n : ℝ)))
        ≤ (q : ℝ) ^ (((q ^ (QAnalogue.qInt q m - m - 1) : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hq1 hrpow1
      _ = ((q ^ (q ^ (QAnalogue.qInt q m - m - 1)) : ℕ) : ℝ) := by
          rw [Real.rpow_natCast]
          norm_cast
      _ < (#S : ℝ) := by exact_mod_cast hS_gt_nat

/-! ### 2. Intended-Domain Non-Vacuity Witnesses over `ZMod 3` -/

private instance instFactPrimeThree : Fact (Nat.Prime 3) :=
  ⟨Nat.prime_three⟩

/-- Concrete non-vacuity witness for **Propositions 1 and 2**: over $F = \mathbb{F}_3$ (`ZMod 3`)
with $m = 2$ ($n = 9$), ${RM}_3(2, 2)$ (`rmCodimTwo (ZMod 3) 2`) is an even linear quasi-perfect
code of length $9$, dimension $6$, cardinality $3^6 = 729$, minimum distance $3$, and covering
radius $2$. -/
theorem nonvacuity_propositions_1_and_2_zmod3 :
    IsEvenCode (rmCodimTwo (ZMod 3) 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) ∧
      Module.finrank (ZMod 3) (rmCodimTwo (ZMod 3) 2) = 6 ∧
      IsQuasiPerfectCode (rmCodimTwo (ZMod 3) 2 : Set ((Fin 2 → ZMod 3) → ZMod 3)) ∧
      HasCodeParameters (ZMod 3) (rmCodimTwo (ZMod 3) 2 : Set ((Fin 2 → ZMod 3) → ZMod 3))
        9 729 3 2 := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : 3 ≤ Fintype.card (ZMod 3) := by rw [hcard]
  have hm : 1 ≤ (2 : ℕ) := by decide
  obtain ⟨hdim, _⟩ := proposition_1 (ZMod 3) hq hm
  obtain ⟨hqp, hpar⟩ := proposition_2 (ZMod 3) hq hm
  rw [hcard] at hdim hpar
  exact ⟨isEvenCode_rmCodimTwo (ZMod 3) 2, hdim, hqp, hpar⟩

/-- Concrete non-vacuity witness for **Proposition 3**: over $F = \mathbb{F}_3$ (`ZMod 3`) with
$m = 2$, the triple-spanned subspace $\mathcal{R}_0 \le {RM}_3(2, 2)$ at the origin has dimension
$3^2 - [2]_3 - 1 = 9 - 4 - 1 = 4$. -/
theorem nonvacuity_proposition_3_zmod3 :
    Module.finrank (ZMod 3) (tripleSubspace (ZMod 3) 2 0) = 4 := by
  rw [finrank_tripleSubspace, ZMod.card, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
  norm_num

/-- Concrete non-vacuity witness for **Proposition 5**: over $F = \mathbb{F}_3$ (`ZMod 3`) with
$m = 2$, the weight-$2$ word $\mathbf{x} = \mathbf{e}_{(1,0)} + 2\mathbf{e}_{(2,0)}$ belongs to
the subconstituent ${RM}_3^{(2)}(2, 2)$ with support $\{(1,0), (2,0)\}$ collinear with $(0,0)$,
yielding a triple $\mathbf{c} \in \mathcal{R}_0$ with $\mathrm{supp}(\mathbf{c}) =
\{(0,0), (1,0), (2,0)\}$ and $d(\mathbf{c}, \mathbf{x}) = 2$. -/
theorem nonvacuity_proposition_5_zmod3 :
    let P_i : Fin 2 → ZMod 3 := ![0, 0]
    let P_j : Fin 2 → ZMod 3 := ![1, 0]
    let P_k : Fin 2 → ZMod 3 := ![2, 0]
    let x : (Fin 2 → ZMod 3) → ZMod 3 :=
      (Pi.single P_j (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
        (2 : ZMod 3) • (Pi.single P_k (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3)
    x ∈ rmSubconstituent (ZMod 3) 2 2 ∧
      hammingNorm x = 2 ∧
      wordSupport x = {P_j, P_k} ∧
      P_i ≠ P_j ∧ P_i ≠ P_k ∧
      Collinear (ZMod 3) ({P_i, P_j, P_k} : Set (Fin 2 → ZMod 3)) ∧
      ∃ c ∈ tripleSubspace (ZMod 3) 2 P_i,
        IsTriple (ZMod 3) c ∧ wordSupport c = {P_i, P_j, P_k} ∧ hammingDist c x = 2 := by
  dsimp only
  let P_i : Fin 2 → ZMod 3 := ![0, 0]
  let P_j : Fin 2 → ZMod 3 := ![1, 0]
  let P_k : Fin 2 → ZMod 3 := ![2, 0]
  let x : (Fin 2 → ZMod 3) → ZMod 3 :=
    (Pi.single P_j (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
      (2 : ZMod 3) • (Pi.single P_k (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3)
  have hij : P_i ≠ P_j := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hik : P_i ≠ P_k := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hjk : P_j ≠ P_k := by
    intro h; have h0 := congrFun h 0; revert h0; decide
  have hx0 : ∑ P : Fin 2 → ZMod 3, x P = 0 := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, Fintype.sum_pi_single']
    decide
  have hxP : ∑ P : Fin 2 → ZMod 3, x P • P ≠ 0 := by
    simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
      Fintype.sum_single_smul, one_smul, sum_smul_piSingle_one]
    intro h0
    have := congrFun h0 0
    revert this
    decide
  have hx_sub : x ∈ rmSubconstituent (ZMod 3) 2 2 := by
    rw [mem_rmSubconstituent_iff]
    exact hammingDistInf_rmCodimTwo_eq_two_of_sum_eq_zero (ZMod 3) hx0 hxP
  have hsupp : wordSupport x = {P_j, P_k} := by
    ext P
    simp only [mem_wordSupport, Finset.mem_insert, Finset.mem_singleton]
    by_cases hPj : P = P_j
    · subst hPj; simp [x, hjk]
    · by_cases hPk : P = P_k
      · subst hPk
        have hxPk : x P_k = 2 := by simp [x, hjk.symm]
        simp only [hxPk, hPj, or_true, iff_true]
        decide
      · simp [x, hPj, hPk]
  have hwt : hammingNorm x = 2 := by
    rw [← card_wordSupport, hsupp, Finset.card_pair hjk]
  have hcoll : Collinear (ZMod 3) ({P_i, P_j, P_k} : Set (Fin 2 → ZMod 3)) := by
    rw [collinear_triple_iff_mem_affineSpan_pair (ZMod 3) hij, mem_affineSpan_pair_iff]
    refine ⟨2, ?_⟩
    ext r
    fin_cases r <;> decide
  exact ⟨hx_sub, hwt, hsupp, hij, hik, hcoll,
    proposition_5 (ZMod 3) hx_sub hwt hsupp hij hik hcoll⟩

/-- Concrete non-vacuity witness for **Theorem 6**: over $F = \mathbb{F}_3$ (`ZMod 3`) with
$m = 2$ ($n = 9$), switching the single coset $\mathcal{R}_0$ by $\mathbf{e}_0$ produces a ternary
nonlinear quasi-perfect code with parameters $(9, 729, 3; 2)_3$. -/
theorem nonvacuity_theorem_6_zmod3 :
    IsNonlinearCode (ZMod 3) (singleSwitchedCode (ZMod 3) 2 0 0 1) ∧
      IsQuasiPerfectCode (singleSwitchedCode (ZMod 3) 2 0 0 1) ∧
      HasCodeParameters (ZMod 3) (singleSwitchedCode (ZMod 3) 2 0 0 1) 9 729 3 2 := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : 3 ≤ Fintype.card (ZMod 3) := by rw [hcard]
  have hm : 2 ≤ (2 : ℕ) := by decide
  obtain ⟨hnl, hqp, hpar⟩ :=
    theorem_6 (ZMod 3) hq hm 0 (Submodule.zero_mem _) (one_ne_zero : (1 : ZMod 3) ≠ 0)
  rw [hcard] at hpar
  exact ⟨hnl, hqp, hpar⟩

/-- Concrete non-vacuity witness for **Theorem 6** satisfying the standing `0 ∈ C` convention:
over $F = \mathbb{F}_3$ (`ZMod 3`) with $m = 2$, choosing a coset $\mathcal{R}_0 + \mathbf{z}$
with $\mathbf{z} \in {RM}_3(2, 2) \setminus \mathcal{R}_0$ yields a ternary nonlinear
quasi-perfect code containing `0` with parameters $(9, 729, 3; 2)_3$. -/
theorem nonvacuity_theorem_6_zero_mem_zmod3 :
    let z : (Fin 2 → ZMod 3) → ZMod 3 :=
      (Pi.single (![0, 0] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
        (2 : ZMod 3) •
          (Pi.single (![1, 0] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
        (2 : ZMod 3) •
          (Pi.single (![0, 1] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
        (Pi.single (![1, 1] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3)
    (0 : (Fin 2 → ZMod 3) → ZMod 3) ∈ singleSwitchedCode (ZMod 3) 2 0 z 1 ∧
      IsNonlinearCode (ZMod 3) (singleSwitchedCode (ZMod 3) 2 0 z 1) ∧
      IsQuasiPerfectCode (singleSwitchedCode (ZMod 3) 2 0 z 1) ∧
      HasCodeParameters (ZMod 3) (singleSwitchedCode (ZMod 3) 2 0 z 1) 9 729 3 2 := by
  dsimp only
  let z : (Fin 2 → ZMod 3) → ZMod 3 :=
    (Pi.single (![0, 0] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
      (2 : ZMod 3) •
        (Pi.single (![1, 0] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
      (2 : ZMod 3) •
        (Pi.single (![0, 1] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3) +
      (Pi.single (![1, 1] : Fin 2 → ZMod 3) (1 : ZMod 3) : (Fin 2 → ZMod 3) → ZMod 3)
  have hz_rm : z ∈ rmCodimTwo (ZMod 3) 2 := by
    rw [mem_rmCodimTwo_iff]
    constructor
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Fintype.sum_pi_single']
      decide
    · simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib,
        Fintype.sum_single_smul, one_smul, sum_smul_piSingle_one]
      ext r
      fin_cases r <;> decide
  have hz_not : z ∉ tripleSubspace (ZMod 3) 2 0 := by
    intro hzR
    have hv : (![1, 1] : Fin 2 → ZMod 3) ≠ 0 := by
      intro h; have h0 := congrFun h 0; revert h0; decide
    have hsum := sum_line_mul_eq_zero_of_mem_tripleSubspace (ZMod 3) hzR hv
    have heq1 : (∑ t : ZMod 3, t * z (0 + t • ![1, 1])) = 1 := by
      rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      have hz00 : z (![0, 0]) = 1 := by simp [z]
      have hz11 : z (![1, 1]) = 1 := by
        have h01 : (![1, 1] : Fin 2 → ZMod 3) ≠ ![0, 0] := by decide
        have h10 : (![1, 1] : Fin 2 → ZMod 3) ≠ ![1, 0] := by decide
        have h01' : (![1, 1] : Fin 2 → ZMod 3) ≠ ![0, 1] := by decide
        simp [z, h01, h10, h01']
      have hz22 : z (![2, 2]) = 0 := by
        have h0 : (![2, 2] : Fin 2 → ZMod 3) ≠ ![0, 0] := by decide
        have h1 : (![2, 2] : Fin 2 → ZMod 3) ≠ ![1, 0] := by decide
        have h2 : (![2, 2] : Fin 2 → ZMod 3) ≠ ![0, 1] := by decide
        have h3 : (![2, 2] : Fin 2 → ZMod 3) ≠ ![1, 1] := by decide
        simp [z, h0, h1, h2, h3]
      have hs0 : (0 : Fin 2 → ZMod 3) + (0 : ZMod 3) • ![1, 1] = ![0, 0] := by decide
      have hs1 : (0 : Fin 2 → ZMod 3) + (1 : ZMod 3) • ![1, 1] = ![1, 1] := by decide
      have hs2 : (0 : Fin 2 → ZMod 3) + (2 : ZMod 3) • ![1, 1] = ![2, 2] := by decide
      rw [hs0, hs1, hs2, hz00, hz11, hz22]
      decide
    exact one_ne_zero (heq1.symm.trans hsum)
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : 3 ≤ Fintype.card (ZMod 3) := by rw [hcard]
  have hm : 2 ≤ (2 : ℕ) := by decide
  obtain ⟨hnl, hqp, hpar⟩ :=
    theorem_6 (ZMod 3) hq hm 0 hz_rm (one_ne_zero : (1 : ZMod 3) ≠ 0)
  rw [hcard] at hpar
  exact ⟨(zero_mem_singleSwitchedCode_iff (ZMod 3) hz_rm one_ne_zero).mpr hz_not, hnl, hqp, hpar⟩

/-- Concrete non-vacuity witness for **Theorem 8**: over $F = \mathbb{F}_3$ (`ZMod 3`) with
$m = 3$ ($n = 27$, $[3]_3 = 13$), there exist more than $3^{3^{10} - 135} = 3^{58914}$ pairwise
nonequivalent ternary quasi-perfect codes containing `0` with parameters $(27, 3^{23}, 3; 2)_3$. -/
theorem nonvacuity_theorem_8_zmod3 :
    ∃ S : Finset (Set ((Fin 3 → ZMod 3) → ZMod 3)),
      (∀ C ∈ S, (0 : (Fin 3 → ZMod 3) → ZMod 3) ∈ C ∧ IsQuasiPerfectCode C ∧
        HasCodeParameters (ZMod 3) C 27 (3 ^ 23) 3 2) ∧
      (S : Set (Set ((Fin 3 → ZMod 3) → ZMod 3))).Pairwise
        (fun C₁ C₂ ↦ ¬AreEquivalentCodes (ZMod 3) C₁ C₂) ∧
      3 ^ 58914 < #S := by
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hq : 3 ≤ Fintype.card (ZMod 3) := by rw [hcard]
  have hm : 2 ≤ (3 : ℕ) := by decide
  obtain ⟨S, hS_codes, hS_pair, hS_card⟩ := theorem_8 (ZMod 3) hq hm
  have hexp : 3 ^ (QAnalogue.qInt 3 3 - 3) - 3 ^ 3 * (3 + 2) = 58914 := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_one_right]
    norm_num
  have hn : (3 : ℕ) ^ 3 = 27 := by norm_num
  have hk : (3 : ℕ) ^ 3 - 3 - 1 = 23 := by norm_num
  rw [hcard] at hS_codes hS_card
  rw [hexp] at hS_card
  rw [hk, hn] at hS_codes
  exact ⟨S, hS_codes, hS_pair, hS_card⟩

end Papers.arxiv_2111_00774

end
