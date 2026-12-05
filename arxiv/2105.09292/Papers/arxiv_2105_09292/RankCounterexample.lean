module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianqi Feng, Jun Zhao, Liangyun Chen,
   "Conformal $(\si,\t)$-Derivations on Lie conformal superalgebras", arXiv:2105.09292,
   https://arxiv.org/abs/2105.09292. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_09292.Counterexamples
public import Papers.arxiv_2105_09292.Interiors
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Polynomial.Basic

/-!
# Rank Counterexamples for Example 3.2 and Corollary 4.5

Constructs compiling, genuine-carrier counterexamples on the centerless, rank-2 current Lie
conformal algebra `Cur(aff)` for Corollary 4.5 and Example 3.2, proving `Module.rank ℚ[X]
(CDer(Cur(aff))) = 3`.
-/

namespace Papers.arxiv_2105_09292

open scoped Polynomial
open LieConformalSuperalgebra Superalgebra
open LieSuperalgebra (LieConformalSuperalgebra)
open LieSuperalgebra.LieConformalSuperalgebra

public section

noncomputable section

private theorem curNProd_partial_right {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (n : ℕ) (a b : CurSpace ι) :
    curNProd c n a (curPartial b) =
      curPartial (curNProd c n a b) +
        if n = 0 then 0 else (n : ℚ) • curNProd c (n - 1) a b := by
  induction a using CurSpace.induction_linear with
  | zero => split_ifs <;> simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply, hx, hy]
    split_ifs with hn0 <;> simp [smul_add, add_assoc, add_left_comm]
  | single pi r =>
    induction b using CurSpace.induction_linear with
    | zero => split_ifs <;> simp
    | add x y hx hy =>
      simp only [map_add, hx, hy]
      split_ifs with hn0 <;> simp [smul_add, add_assoc, add_left_comm]
    | single qj s =>
      rcases pi with ⟨p', i⟩; rcases qj with ⟨q', j⟩
      suffices h : curNProd c n (curBasis p' i) (curPartial (curBasis q' j)) =
          curPartial (curNProd c n (curBasis p' i) (curBasis q' j)) +
            if n = 0 then 0 else (n : ℚ) • curNProd c (n - 1) (curBasis p' i) (curBasis q' j) by
        simp only [map_smul, LinearMap.smul_apply, h, smul_add]
        split_ifs with hn0
        · simp
        · congr 1; rw [smul_comm r (n : ℚ), smul_comm s (n : ℚ)]
      simp only [curPartial_curBasis, curNProd_curBasis, curBasisNProd_def]
      cases n with
      | zero =>
        simp only [↓reduceIte, add_zero]
        by_cases hp0 : p' = 0
        · subst hp0
          simp only [le_refl, Nat.zero_add, zero_le, and_self, ↓reduceIte, tsub_self,
            Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.factorial_zero,
            one_smul, map_sum, map_smul, curPartial_curBasis, Nat.sub_zero]
        · simp [hp0]
      | succ n' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        by_cases hp : p' ≤ n' + 1 ∧ n' + 1 ≤ p' + (q' + 1)
        · simp only [hp, and_self, ↓reduceIte]
          by_cases hpn : p' ≤ n'
          · by_cases hnpq : n' + 1 ≤ p' + q'
            · have h1 : p' ≤ n' + 1 ∧ n' + 1 ≤ p' + q' := ⟨hp.1, hnpq⟩
              have h2 : p' ≤ n' ∧ n' ≤ p' + q' := ⟨hpn, by omega⟩
              have hexp1 : p' + q' - (n' + 1) + 1 = p' + (q' + 1) - (n' + 1) := by omega
              have hexp2 : p' + q' - n' = p' + (q' + 1) - (n' + 1) := by omega
              simp only [h1, h2, and_self, ↓reduceIte, map_smul, map_sum, curPartial_curBasis,
                hexp1, hexp2, Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul, ← add_smul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              refine congrArg (fun a : ℚ ↦ a • curBasis (p' + (q' + 1) - (n' + 1)) k) ?_
              have hch : n' + 1 - p' = (n' - p') + 1 := by omega
              have hpas : ((q' + 1).choose (n' + 1 - p') : ℚ) =
                  (q'.choose (n' + 1 - p') : ℚ) + (q'.choose (n' - p') : ℚ) := by
                rw [hch, Nat.choose_succ_succ q' (n' - p'), Nat.cast_add, add_comm]
              rw [hpas, Nat.factorial_succ, Nat.cast_mul]; ring
            · have heq1 : n' + 1 - p' = q' + 1 := by omega
              have heq2 : n' - p' = q' := by omega
              have hexp : p' + q' - n' = p' + (q' + 1) - (n' + 1) := by omega
              split_ifs with ha hb
              · omega
              · omega
              · simp only [map_zero, zero_add, Finset.smul_sum, smul_smul, hexp,
                  heq1, heq2, Nat.choose_self, Nat.cast_one, mul_one]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                refine congrArg (fun a : ℚ ↦ a • curBasis (p' + (q' + 1) - (n' + 1)) k) ?_
                rw [Nat.factorial_succ, Nat.cast_mul]; ring
              · omega
          · have hpeq : p' = n' + 1 := by omega
            subst hpeq
            have h1 : n' + 1 ≤ n' + 1 + q' := by omega
            have h2 : ¬ (n' + 1 ≤ n' ∧ n' ≤ n' + 1 + q') := by omega
            simp only [h1, h2, true_and, ↓reduceIte, map_smul, map_sum, curPartial_curBasis,
              smul_zero, add_zero, Nat.sub_self, Nat.choose_zero_right,
              Nat.cast_one, mul_one, Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            exact congrArg (fun m ↦ _ • curBasis m k) (by omega)
        · have h1 : ¬ (p' ≤ n' + 1 ∧ n' + 1 ≤ p' + q') := fun h ↦ hp ⟨h.1, by omega⟩
          have h2 : ¬ (p' ≤ n' ∧ n' ≤ p' + q') := fun h ↦ hp ⟨by omega, by omega⟩
          simp only [hp, h1, h2, ↓reduceIte, map_zero, smul_zero, add_zero]

private def IsCurNProdDeriv {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (a b : CurSpace ι) : Prop :=
  ∀ m n : ℕ, d.nMap m (curNProd c n a b) =
    (∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k a) b) +
      curNProd c n a (d.nMap m b)

private theorem isCurNProdDeriv_partial_left {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (a b : CurSpace ι)
    (h : IsCurNProdDeriv c d a b) : IsCurNProdDeriv c d (curPartial a) b := by
  intro m n
  have hpa : ∀ k : ℕ, d.nMap k (curPartial a) =
      curPartial (d.nMap k a) + if k = 0 then 0 else (k : ℚ) • d.nMap (k - 1) a := fun k ↦ by
    have hc := d.partial_comm k a
    rw [curX_smul_eq, curX_smul_eq] at hc
    calc d.nMap k (curPartial a)
        = curPartial (d.nMap k a) - (curPartial (d.nMap k a) - d.nMap k (curPartial a)) := by
            abel
      _ = curPartial (d.nMap k a) + if k = 0 then 0 else (k : ℚ) • d.nMap (k - 1) a := by
            rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
  have hrhs_decomp : (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k (curPartial a)) b) =
      (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + n) (curPartial (d.nMap k a)) b) +
      ∑ k ∈ Finset.range m,
        ((m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) •
          curNProd c (m - (k + 1) + n) (d.nMap k a) b := by
    have hsplit : (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k (curPartial a)) b) =
        (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) • curNProd c (m - k + n) (curPartial (d.nMap k a)) b) +
        ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) •
          (if k = 0 then 0 else (k : ℚ) • curNProd c (m - k + n) (d.nMap (k - 1) a) b) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hpa k, map_add, LinearMap.add_apply, smul_add]; congr 1
      split_ifs <;> simp [map_smul, LinearMap.smul_apply]
    rw [hsplit]; congr 1; cases m with
    | zero => simp
    | succ m' =>
      rw [Finset.sum_range_succ' _ (m' + 1)]; simp only [↓reduceIte, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        smul_smul]
  rw [curNProd_partial_left c n a b, curNProd_partial_left c n a (d.nMap m b), hrhs_decomp]
  cases n with
  | zero =>
    simp only [↓reduceIte, map_zero, add_zero]; symm
    cases m with
    | zero => simp [curNProd_partial_left]
    | succ m' =>
      rw [Finset.sum_range_succ _ (m' + 1), Nat.sub_self, curNProd_partial_left c 0]
      simp only [↓reduceIte, smul_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_le : k ≤ m' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hne0 : m' + 1 - k ≠ 0 := by omega
      rw [curNProd_partial_left c (m' + 1 - k)]; simp only [hne0, ↓reduceIte]
      have hexp1 : m' + 1 - k - 1 = m' + 1 - (k + 1) := by omega
      have hch : ((m' + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
          ((m' + 1).choose k : ℚ) * ((m' + 1 - k : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_succ_right_eq (m' + 1) k
      rw [hexp1, hch, smul_neg, smul_smul, neg_add_eq_zero]
  | succ n' =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      map_neg, map_smul, h m n', smul_add, Finset.smul_sum]
    have hneg_sum : (∑ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) • curNProd c (m - k + (n' + 1)) (curPartial (d.nMap k a)) b) =
        (∑ k ∈ Finset.range (m + 1),
          -((n' + 1 : ℕ) : ℚ) • ((m.choose k : ℚ) • curNProd c (m - k + n') (d.nMap k a) b)) -
        ∑ k ∈ Finset.range m,
          ((m.choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ)) •
            curNProd c (m - (k + 1) + (n' + 1)) (d.nMap k a) b := by
      have hterm : ∀ k ∈ Finset.range (m + 1),
          (m.choose k : ℚ) • curNProd c (m - k + (n' + 1)) (curPartial (d.nMap k a)) b =
            (-((n' + 1 : ℕ) : ℚ) • ((m.choose k : ℚ) • curNProd c (m - k + n') (d.nMap k a) b)) -
            (if k < m then ((m.choose k : ℚ) * ((m - k : ℕ) : ℚ)) •
              curNProd c (m - k + n') (d.nMap k a) b else 0) := by
        intro k hk
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hne0 : m - k + (n' + 1) ≠ 0 := by omega
        rw [curNProd_partial_left c (m - k + (n' + 1))]; simp only [hne0, ↓reduceIte]
        have hexp : m - k + (n' + 1) - 1 = m - k + n' := by omega
        rw [hexp, smul_neg, smul_smul, ← neg_smul]
        by_cases hkm : k < m
        · simp only [hkm, ↓reduceIte, smul_smul, ← sub_smul]
          refine congrArg (fun s : ℚ ↦ s • curNProd c (m - k + n') (d.nMap k a) b) ?_
          rw [Nat.cast_add, Nat.cast_sub hk_le]; ring
        · have hkeq : k = m := by omega
          subst hkeq
          simp only [lt_irrefl, ↓reduceIte, sub_zero, Nat.sub_self, zero_add, Nat.choose_self,
            Nat.cast_one, one_mul, one_smul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]; congr 1
      cases m with
      | zero => simp
      | succ m' =>
        rw [Finset.sum_range_succ _ (m' + 1)]; simp only [lt_irrefl, ↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m' + 1 := Finset.mem_range.mp hk
        simp only [hkm, ↓reduceIte]
        have hexp : m' + 1 - k + n' = m' + 1 - (k + 1) + (n' + 1) := by omega
        have hch : ((m' + 1).choose (k + 1) : ℚ) * ((k + 1 : ℕ) : ℚ) =
            ((m' + 1).choose k : ℚ) * ((m' + 1 - k : ℕ) : ℚ) := by
          exact_mod_cast Nat.choose_succ_right_eq (m' + 1) k
        rw [hexp, hch]
    rw [hneg_sum]; simp only [neg_smul, Finset.sum_neg_distrib, sub_add_cancel]; abel

private theorem isCurNProdDeriv_partial_right {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (a b : CurSpace ι)
    (h : IsCurNProdDeriv c d a b) : IsCurNProdDeriv c d a (curPartial b) := by
  intro m n
  have hpb : ∀ k : ℕ, d.nMap k (curPartial b) =
      curPartial (d.nMap k b) + if k = 0 then 0 else (k : ℚ) • d.nMap (k - 1) b := fun k ↦ by
    have hc := d.partial_comm k b
    rw [curX_smul_eq, curX_smul_eq] at hc
    calc d.nMap k (curPartial b)
        = curPartial (d.nMap k b) - (curPartial (d.nMap k b) - d.nMap k (curPartial b)) := by
            abel
      _ = curPartial (d.nMap k b) + if k = 0 then 0 else (k : ℚ) • d.nMap (k - 1) b := by
            rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
  have hd_part : ∀ y : CurSpace ι, d.nMap m (curPartial y) =
      curPartial (d.nMap m y) + if m = 0 then 0 else (m : ℚ) • d.nMap (m - 1) y := fun y ↦ by
    have hc := d.partial_comm m y
    rw [curX_smul_eq, curX_smul_eq] at hc
    calc d.nMap m (curPartial y)
        = curPartial (d.nMap m y) - (curPartial (d.nMap m y) - d.nMap m (curPartial y)) := by
            abel
      _ = curPartial (d.nMap m y) + if m = 0 then 0 else (m : ℚ) • d.nMap (m - 1) y := by
            rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
  rw [curNProd_partial_right c n a b, map_add, hd_part, hpb m, map_add]
  rw [curNProd_partial_right c n a (d.nMap m b)]
  have hsum_split : (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k a) (curPartial b)) =
      curPartial (∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k a) b) +
      (if m = 0 then 0 else (m : ℚ) • ∑ k ∈ Finset.range m,
        ((m - 1).choose k : ℚ) • curNProd c (m - 1 - k + n) (d.nMap k a) b) +
      (if n = 0 then 0 else (n : ℚ) • ∑ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + (n - 1)) (d.nMap k a) b) := by
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k a) (curPartial b) =
          curPartial ((m.choose k : ℚ) • curNProd c (m - k + n) (d.nMap k a) b) +
          (if k < m then ((m.choose k : ℚ) * ((m - k : ℕ) : ℚ)) •
            curNProd c (m - 1 - k + n) (d.nMap k a) b else 0) +
          (if n = 0 then 0 else ((m.choose k : ℚ) * (n : ℚ)) •
            curNProd c (m - k + (n - 1)) (d.nMap k a) b) := by
      intro k hk
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [curNProd_partial_right c (m - k + n), smul_add, map_smul, add_assoc]; congr 1
      by_cases hkm : k < m <;> by_cases hn0 : n = 0
      · have hmk_ne : m - k ≠ 0 := by omega
        have hexp : m - k - 1 = m - 1 - k := by omega
        simp [hkm, hn0, hmk_ne, hexp, smul_smul]
      · have hmkn : m - k + n ≠ 0 := by omega
        have hexp1 : m - k + n - 1 = m - k + (n - 1) := by omega
        have hexp2 : m - 1 - k + n = m - k + (n - 1) := by omega
        simp only [hmkn, ↓reduceIte, hkm, hn0, hexp1, hexp2, smul_smul, ← add_smul]
        refine congrArg (fun s : ℚ ↦ s • curNProd c (m - k + (n - 1)) (d.nMap k a) b) ?_
        rw [Nat.cast_add, Nat.cast_sub hk_le]; ring
      · have hkeq : k = m := by omega
        subst hkeq; subst hn0; simp
      · have hkeq : k = m := by omega
        subst hkeq; simp [hn0, smul_smul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib, map_sum]
    congr 1
    · congr 1
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Finset.sum_range_succ _ (m' + 1), lt_irrefl, add_zero, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m' + 1 := Finset.mem_range.mp hk
        simp only [hkm, ↓reduceIte, smul_smul]
        refine congrArg (fun s : ℚ ↦ s • curNProd c (m' - k + n) (d.nMap k a) b) ?_
        have hch : (m' + 1) * m'.choose k = (m' + 1).choose k * (m' + 1 - k) := by
          have hm1 := Nat.choose_mul (n := m' + 1) (k := m' + 1 - k) (s := 1) (by omega)
          rw [Nat.choose_one_right, Nat.add_sub_cancel, Nat.choose_one_right,
            Nat.choose_symm (by omega : k ≤ m' + 1),
            show m' + 1 - k - 1 = m' - k from by omega,
            Nat.choose_symm (by omega : k ≤ m')] at hm1
          exact hm1.symm
        have hchq : ((m' + 1 : ℕ) : ℚ) * (m'.choose k : ℚ) =
            ((m' + 1).choose k : ℚ) * ((m' + 1 - k : ℕ) : ℚ) := by exact_mod_cast hch
        linarith [hchq]
    · split_ifs with hn0
      · simp
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_smul, mul_comm]
  rw [hsum_split, h m n, map_add]
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n' => simp [h 0 n', map_smul, smul_add]; abel
  | succ m' =>
    cases n with
    | zero => simp [h m' 0, map_smul, smul_add]; abel
    | succ n' => simp [h m' (n' + 1), h (m' + 1) n', map_smul, smul_add]; abel

private theorem cur_cder_of_basis_zero {ι : Type*} [Fintype ι] (c : ι → ι → ι → ℚ)
    (hc_skew : ∀ i j k, c i j k = -c j i k) (hc_jacobi : ∀ i j k l,
      ∑ r : ι, (c j k r * c i r l - c i k r * c j r l - c i j r * c r k l) = 0)
    (d : ConformalLinearMap ℚ (curGrading ι) (curGrading ι))
    (hd : ∀ i j : ι,
      let _ := curLieConformal c hc_skew hc_jacobi
      IsCurNProdDeriv c d (curBasis 0 i) (curBasis 0 j)) :
    let _ := curLieConformal c hc_skew hc_jacobi
    d ∈ cderSubmodule (curGrading ι) := by
  let _ := curLieConformal c hc_skew hc_jacobi
  have hbasis : ∀ (p q : ℕ) (i j : ι), IsCurNProdDeriv c d (curBasis p i) (curBasis q j) := by
    intro p; induction p with
    | zero =>
      intro q i j; induction q with
      | zero => exact hd i j
      | succ q ihq => rw [← curPartial_curBasis]; exact isCurNProdDeriv_partial_right c d _ _ ihq
    | succ p ihp =>
      intro q i j; rw [← curPartial_curBasis]
      exact isCurNProdDeriv_partial_left c d _ _ (ihp q i j)
  have hall : ∀ a b : CurSpace ι, IsCurNProdDeriv c d a b := by
    intro a b; induction a using CurSpace.induction_linear with
    | zero => intro m n; simp
    | add x y hx hy =>
      intro m n
      simp only [map_add, LinearMap.add_apply, hx m n, hy m n, smul_add, Finset.sum_add_distrib]
      abel
    | single pi r =>
      induction b using CurSpace.induction_linear with
      | zero => intro m n; simp
      | add x y hx hy =>
        intro m n
        simp only [map_add, hx m n, hy m n, smul_add, Finset.sum_add_distrib]
        abel
      | single qj s =>
        intro m n
        simp only [map_smul, LinearMap.smul_apply, hbasis pi.1 qj.1 pi.2 qj.2 m n, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1; ring
  refine Submodule.mem_sup_left ⟨cur_mem_chomGrading_zero d, fun i a b ha ↦ ?_⟩
  rcases eq_zero_or_eq_one i with rfl | rfl
  · ext ⟨m, n⟩ : 1
    simp only [Superalgebra.koszulSign_zero_left, one_smul, Finsupp.coe_add, Pi.add_apply,
      ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, map_smul,
      LinearMap.smul_apply, bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
      bracketRightVarPoly_apply, ← mul_smul]
    change ((m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹) • d.nMap m (curNProd c n a b) =
      (∑ k ∈ Finset.range (m + 1),
        ((k.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ * ((m - k).factorial : ℚ)⁻¹) •
          curNProd c (k + n) (d.nMap (m - k) a) b) +
      ((n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) • curNProd c n a (d.nMap m b)
    rw [hall a b m n, smul_add, Finset.smul_sum, ← Finset.sum_flip]; congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.sub_sub_self hk_le, smul_smul]
      refine congrArg (fun s : ℚ ↦ s • curNProd c (k + n) (d.nMap (m - k) a) b) ?_
      have hm_fac : (m.factorial : ℚ) =
          ((m - k).factorial : ℚ) * (k.factorial : ℚ) * (m.choose k : ℚ) := by
        exact_mod_cast (by
          have h1 := Nat.choose_mul_factorial_mul_factorial hk_le
          linarith : (m - k).factorial * k.factorial * m.choose k = m.factorial).symm
      have hne1 : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne3 : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
      have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [Nat.choose_symm hk_le, hm_fac]; field_simp [hne1, hne2, hne3, hn_ne]
    · rw [mul_comm ((m.factorial : ℚ)⁻¹)]
  · simp only [curGrading_one, Submodule.mem_bot] at ha; subst ha; ext ⟨m, n⟩; simp

private def curPartialLeftComp {ι : Type*}
    (f : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) :
    ConformalLinearMap ℚ (curGrading ι) (curGrading ι) where
  nMap n := curPartial.comp (f.nMap n)
  nMap_eventually_zero x := by
    obtain ⟨N, hN⟩ := f.nMap_eventually_zero x
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩
  partial_comm n x := by
    simp only [LinearMap.comp_apply, curX_smul_eq]
    have hp := f.partial_comm n x
    rw [curX_smul_eq, curX_smul_eq] at hp
    rw [← LinearMap.map_sub, hp]
    split_ifs <;> simp [map_neg, map_smul]

@[simp] private theorem curPartialLeftComp_nMap {ι : Type*}
    (f : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (n : ℕ) (x : CurSpace ι) :
    (curPartialLeftComp f).nMap n x = curPartial (f.nMap n x) := rfl

private def curFin2ToPoly : CurSpace (Fin 2) →ₗ[ℚ] (Fin 2 → ℚ[X]) :=
  CurSpace.lsum fun pj : ℕ × Fin 2 ↦
    LinearMap.toSpanSingleton ℚ (Fin 2 → ℚ[X]) fun i ↦ if i = pj.2 then Polynomial.X ^ pj.1 else 0

private theorem curFin2ToPoly_smul_curBasis (p : ℚ[X]) (j : Fin 2) :
    curFin2ToPoly (p • curBasis 0 j) = fun i ↦ if i = j then p else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_smul, map_add, hp, hq]
    ext i; simp only [Pi.add_apply]; split_ifs <;> simp
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
      algebraMap_smul ℚ[X] c, curX_pow_smul_curBasis, zero_add]
    simp only [curFin2ToPoly, map_smul, CurSpace.lsum_curBasis, LinearMap.toSpanSingleton_apply]
    ext i; simp only [Pi.smul_apply]; split_ifs
    · simp [Algebra.smul_def]
    · simp

private def curFin2Equiv : (Fin 2 → ℚ[X]) ≃ₗ[ℚ[X]] CurSpace (Fin 2) where
  toFun f := f 0 • curBasis 0 0 + f 1 • curBasis 0 1
  map_add' f g := by simp only [Pi.add_apply, add_smul]; abel
  map_smul' p f := by simp only [Pi.smul_apply, RingHom.id_apply, smul_add, smul_eq_mul, mul_smul]
  invFun := curFin2ToPoly
  left_inv f := by
    rw [map_add, curFin2ToPoly_smul_curBasis, curFin2ToPoly_smul_curBasis]
    ext i; fin_cases i <;> simp
  right_inv x := by
    induction x using CurSpace.induction_linear with
    | zero => simp
    | add a b ha hb =>
      simp only [map_add, Pi.add_apply, add_smul] at ha hb ⊢
      calc _ = (curFin2ToPoly a 0 • curBasis 0 0 + curFin2ToPoly a 1 • curBasis 0 1) +
              (curFin2ToPoly b 0 • curBasis 0 0 + curFin2ToPoly b 1 • curBasis 0 1) := by abel
        _ = a + b := by rw [ha, hb]
    | single pj r =>
      rcases pj with ⟨p, j⟩
      simp only [curFin2ToPoly, CurSpace.lsum_curBasis, map_smul, LinearMap.toSpanSingleton_apply,
        Pi.smul_apply, smul_ite, smul_zero]
      fin_cases j
      · simp only [Fin.isValue, Fin.zero_eta, ↓reduceIte, one_ne_zero, zero_smul, add_zero,
          one_smul]
        rw [smul_assoc, curX_pow_smul_curBasis, Nat.zero_add]
      · simp only [Fin.isValue, Fin.mk_one, zero_ne_one, ↓reduceIte, zero_smul, zero_add,
          one_smul]
        rw [smul_assoc, curX_pow_smul_curBasis, Nat.zero_add]

private theorem poly_smul_nMap_of_vanish {ι : Type*} (p : ℚ[X])
    (f : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (x : CurSpace ι)
    (hx : ∀ r : ℕ, 1 ≤ r → f.nMap r x = 0) (m : ℕ) :
    (p • f).nMap m x = ((-1 : ℚ) ^ m * (m.factorial : ℚ) * p.coeff m) • f.nMap 0 x := by
  induction m generalizing p with
  | zero =>
    have hp := Polynomial.X_mul_divX_add p
    conv_lhs =>
      rw [← hp, add_smul, mul_smul, ConformalLinearMap.add_nMap,
        ConformalLinearMap.partial_nMap, ← Polynomial.algebraMap_eq, algebraMap_smul ℚ[X],
        ConformalLinearMap.smul_nMap]
    simp
  | succ m' ih =>
    have hp := Polynomial.X_mul_divX_add p
    have hm1_ne : m' + 1 ≠ 0 := Nat.succ_ne_zero m'
    conv_lhs =>
      rw [← hp, add_smul, mul_smul, ConformalLinearMap.add_nMap,
        ConformalLinearMap.partial_nMap]
      simp only [hm1_ne, ↓reduceIte, Nat.add_sub_cancel]
      rw [← Polynomial.algebraMap_eq, algebraMap_smul ℚ[X],
        ConformalLinearMap.smul_nMap, hx (m' + 1) (by omega), smul_zero, add_zero]
    rw [ih p.divX, Polynomial.coeff_divX, smul_smul, ← neg_smul]
    refine congrArg (fun s : ℚ ↦ s • f.nMap 0 x) ?_
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

private def curAffD1 : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) :=
  curZeroModeMap (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 1 else 0)

private def curAffD2 : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) :=
  curPartialLeftComp (curZeroModeMap (fun i j : Fin 2 ↦ if i = j then 1 else 0)) -
    (Polynomial.X : ℚ[X]) • curZeroModeMap (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 1 else 0)

private def curAffD3 : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) :=
  curZeroModeMap (fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0)

private theorem curAffD_mem_cderSubmodule :
    let _ := curAff
    curAffD1 ∈ cderSubmodule (curGrading (Fin 2)) ∧
      curAffD2 ∈ cderSubmodule (curGrading (Fin 2)) ∧
      curAffD3 ∈ cderSubmodule (curGrading (Fin 2)) := by
  let _ := curAff
  let T1 : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let T3 : Fin 2 → Fin 2 → ℚ := fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  have hd1 : curAffD1 ∈ cderSubmodule (curGrading (Fin 2)) :=
    (curZeroModeMap_mem_cderSubmodule_iff T1).mpr
      ((curZeroModeMap_mem_cderAlphaBetaGamma affCoeff affCoeff_skew affCoeff_jacobi 1 1 1 T1).mpr
        fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_two, affCoeff_def, T1])
  have hd3 : curAffD3 ∈ cderSubmodule (curGrading (Fin 2)) :=
    (curZeroModeMap_mem_cderSubmodule_iff T3).mpr
      ((curZeroModeMap_mem_cderAlphaBetaGamma affCoeff affCoeff_skew affCoeff_jacobi 1 1 1 T3).mpr
        fun i j k ↦ by fin_cases i <;> fin_cases j <;> fin_cases k <;>
          norm_num [Fin.sum_univ_two, affCoeff_def, T3])
  have hd2_0 : ∀ i : Fin 2, curAffD2.nMap 0 (curBasis 0 i) = curBasis 1 i := fun i ↦ by
    simp only [curAffD2, ConformalLinearMap.sub_nMap, curPartialLeftComp_nMap,
      curZeroModeMap_nMap_zero_curBasis, ConformalLinearMap.partial_nMap, ↓reduceIte, sub_zero]
    fin_cases i <;> simp [curPartial_curBasis]
  have hd2_1 : ∀ i : Fin 2, curAffD2.nMap 1 (curBasis 0 i) =
      if i = 0 then curBasis 0 0 else 0 := fun i ↦ by
    simp only [curAffD2, ConformalLinearMap.sub_nMap, curPartialLeftComp_nMap,
      curZeroModeMap_nMap_succ_curBasis_zero, map_zero, ConformalLinearMap.partial_nMap,
      Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, zero_sub, neg_neg,
      curZeroModeMap_nMap_zero_curBasis]
    fin_cases i <;> simp
  have hd2_ge2 : ∀ (m : ℕ) (i : Fin 2), 2 ≤ m → curAffD2.nMap m (curBasis 0 i) = 0 := by
    intro m i hm; obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [curAffD2, ConformalLinearMap.sub_nMap, curPartialLeftComp_nMap,
      curZeroModeMap_nMap_succ_curBasis_zero, map_zero, ConformalLinearMap.partial_nMap,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
      show m' + 2 - 1 = (m' + 1) from rfl, smul_zero, neg_zero, sub_zero]
  have hd2 : curAffD2 ∈ cderSubmodule (curGrading (Fin 2)) := by
    refine cur_cder_of_basis_zero affCoeff affCoeff_skew affCoeff_jacobi curAffD2 fun i j m n ↦ ?_
    cases m with
    | zero =>
      cases n with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one, one_smul, zero_add, hd2_0]
        rw [curNProd_curBasis, curBasisNProd_zero_zero, map_sum]
        have h0_l : curNProd affCoeff 0 (curBasis 1 i) (curBasis 0 j) = 0 := by
          rw [curNProd_curBasis, curBasisNProd_def]; simp
        have h0_r : curNProd affCoeff 0 (curBasis 0 i) (curBasis 1 j) =
            ∑ k : Fin 2, affCoeff i j k • curBasis 1 k := by
          rw [curNProd_curBasis, curBasisNProd_def]; simp
        rw [h0_l, zero_add, h0_r]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [map_smul, hd2_0]
      | succ n' =>
        have h0 : curNProd affCoeff (n' + 1) (curBasis 0 i) (curBasis 0 j) = 0 := by
          rw [curNProd_curBasis, curBasisNProd_def]; simp
        simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, Nat.choose_zero_right,
          Nat.cast_one, one_smul, zero_add, h0, map_zero, hd2_0]
        cases n' with
        | zero =>
          simp only [zero_add, curNProd_curBasis, curBasisNProd_def, le_refl, zero_le, add_zero,
            and_self, ↓reduceIte, tsub_self, Nat.cast_one, mul_one, pow_one, Nat.factorial_one,
            pow_zero, Nat.choose_self]
          simp [neg_smul]; abel
        | succ n'' =>
          have h1 : curNProd affCoeff (n'' + 2) (curBasis 1 i) (curBasis 0 j) = 0 := by
            rw [curNProd_curBasis, curBasisNProd_def]; simp
          have h2 : curNProd affCoeff (n'' + 2) (curBasis 0 i) (curBasis 1 j) = 0 := by
            rw [curNProd_curBasis, curBasisNProd_def]; simp
          rw [h1, h2, add_zero]
    | succ m' =>
      cases m' with
      | zero =>
        cases n with
        | zero =>
          simp only [zero_add, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
            Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.sub_self,
            Nat.choose_self, hd2_0, hd2_1]
          have hlhs : curAffD2.nMap 1 (curNProd affCoeff 0 (curBasis 0 i) (curBasis 0 j)) = 0 := by
            rw [curNProd_curBasis, curBasisNProd_zero_zero, map_sum]
            apply Finset.sum_eq_zero; intro k _
            rw [map_smul, hd2_1 k]; fin_cases i <;> fin_cases j <;> fin_cases k <;>
              simp [affCoeff_def]
          rw [hlhs]; symm; fin_cases i <;> fin_cases j <;>
            simp [curNProd_curBasis, curBasisNProd_def, affCoeff_def]
        | succ n' =>
          have h0 : curNProd affCoeff (n' + 1) (curBasis 0 i) (curBasis 0 j) = 0 := by
            rw [curNProd_curBasis, curBasisNProd_def]; simp
          simp only [zero_add, h0, map_zero, Finset.sum_range_succ, Finset.range_one,
            Finset.sum_singleton, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_smul,
            Nat.sub_self, Nat.choose_self, hd2_0, hd2_1]
          have h1 : curNProd affCoeff (1 + (n' + 1)) (curBasis 1 i) (curBasis 0 j) = 0 := by
            rw [curNProd_curBasis, curBasisNProd_def]; simp
          have h2 : curNProd affCoeff (n' + 1) (if i = 0 then curBasis 0 0 else 0) (curBasis 0 j) =
              0 := by
            split_ifs <;> simp [curNProd_curBasis, curBasisNProd_def]
          have h3 : curNProd affCoeff (n' + 1) (curBasis 0 i) (if j = 0 then curBasis 0 0 else 0) =
              0 := by
            split_ifs <;> simp [curNProd_curBasis, curBasisNProd_def]
          rw [h1, h2, h3, add_zero, add_zero]
      | succ m'' =>
        have hlhs : curAffD2.nMap (m'' + 2)
            (curNProd affCoeff n (curBasis 0 i) (curBasis 0 j)) = 0 := by
          rw [curNProd_curBasis, curBasisNProd_def]
          split_ifs
          · simp only [map_smul, map_sum, Nat.zero_add, Nat.zero_sub,
              hd2_ge2 (m'' + 2) _ (by omega), smul_zero, Finset.sum_const_zero]
          · simp
        rw [hlhs, hd2_ge2 (m'' + 2) j (by omega), map_zero, add_zero]
        symm; apply Finset.sum_eq_zero; intro k hk
        have hk_le : k ≤ m'' + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        cases k with
        | zero =>
          rw [hd2_0, curNProd_curBasis, curBasisNProd_def]; split_ifs with hnot
          · omega
          · simp
        | succ k' =>
          cases k' with
          | zero =>
            rw [hd2_1]; split_ifs
            · rw [curNProd_curBasis, curBasisNProd_def]; split_ifs with hnot
              · omega
              · simp
            · simp
          | succ k'' =>
            rw [hd2_ge2 (k'' + 2) i (by omega), map_zero, LinearMap.zero_apply, smul_zero]
  exact ⟨hd1, hd2, hd3⟩

private theorem curAffD_linearIndependent :
    let _ := curAff
    have hmem := curAffD_mem_cderSubmodule
    LinearIndependent ℚ[X] (![⟨curAffD1, hmem.1⟩, ⟨curAffD2, hmem.2.1⟩,
      ⟨curAffD3, hmem.2.2⟩] : Fin 3 → cderSubmodule (curGrading (Fin 2))) := by
  let _ := curAff
  have hmem := curAffD_mem_cderSubmodule
  let v : Fin 3 → cderSubmodule (curGrading (Fin 2)) :=
    ![⟨curAffD1, hmem.1⟩, ⟨curAffD2, hmem.2.1⟩, ⟨curAffD3, hmem.2.2⟩]
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hg1 : g 0 • curAffD1 + g 1 • curAffD2 + g 2 • curAffD3 = 0 := by
    have hsub : ((∑ i : Fin 3, g i • v i : cderSubmodule (curGrading (Fin 2))) :
        ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2))) = 0 := by
      rw [hg]; rfl
    simpa [Fin.sum_univ_three, v, add_assoc] using hsub
  have hd1_e1 : ∀ r : ℕ, 1 ≤ r → curAffD1.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 1
  have hd2_e1 : ∀ r : ℕ, 1 ≤ r → curAffD2.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    cases r' with
    | zero => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_zero_curBasis]
    | succ r'' =>
      simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_succ_curBasis_zero,
        ConformalLinearMap.partial_nMap]
  have hd3_e1 : ∀ r : ℕ, 1 ≤ r → curAffD3.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 1
  have hd1_e0 : ∀ r : ℕ, 1 ≤ r → curAffD1.nMap r (curBasis 0 0) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 0
  have hd1_e1_0 : curAffD1.nMap 0 (curBasis 0 1) = 0 := by
    simp [curAffD1, curZeroModeMap_nMap_zero_curBasis]
  have hd2_e1_0 : curAffD2.nMap 0 (curBasis 0 1) = curBasis 1 1 := by
    simp [curAffD2, curZeroModeMap_nMap_zero_curBasis, curPartial_curBasis]
  have hd3_e1_0 : curAffD3.nMap 0 (curBasis 0 1) = curBasis 0 1 := by
    simp [curAffD3, curZeroModeMap_nMap_zero_curBasis]
  have hd1_e0_0 : curAffD1.nMap 0 (curBasis 0 0) = curBasis 0 1 := by
    simp [curAffD1, curZeroModeMap_nMap_zero_curBasis]
  have hg1_coeff : g 1 = 0 := by
    ext m; rw [Polynomial.coeff_zero]
    have h0 := DFunLike.congr_fun
      (congrArg (fun f : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) ↦
        f.nMap m (curBasis 0 1)) hg1) (1, 1)
    simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.zero_nMap, CurSpace.add_apply,
      CurSpace.zero_apply, poly_smul_nMap_of_vanish _ _ _ hd1_e1 m,
      poly_smul_nMap_of_vanish _ _ _ hd2_e1 m, poly_smul_nMap_of_vanish _ _ _ hd3_e1 m,
      hd1_e1_0, hd2_e1_0, hd3_e1_0, smul_zero, CurSpace.smul_apply, curBasis_apply] at h0
    norm_num at h0; exact h0.resolve_left (Nat.factorial_ne_zero m)
  have hg2_coeff : g 2 = 0 := by
    ext m; rw [Polynomial.coeff_zero]
    have h0 := DFunLike.congr_fun
      (congrArg (fun f : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) ↦
        f.nMap m (curBasis 0 1)) hg1) (0, 1)
    simp only [ConformalLinearMap.add_nMap, ConformalLinearMap.zero_nMap, CurSpace.add_apply,
      CurSpace.zero_apply, poly_smul_nMap_of_vanish _ _ _ hd1_e1 m,
      poly_smul_nMap_of_vanish _ _ _ hd3_e1 m, hd1_e1_0, hd3_e1_0, hg1_coeff,
      zero_smul, smul_zero, CurSpace.smul_apply, curBasis_apply] at h0
    norm_num at h0; exact h0.resolve_left (Nat.factorial_ne_zero m)
  have hg0_coeff : g 0 = 0 := by
    ext m; rw [Polynomial.coeff_zero]
    have h0 := DFunLike.congr_fun
      (congrArg (fun f : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) ↦
        f.nMap m (curBasis 0 0)) hg1) (0, 1)
    simp only [ConformalLinearMap.zero_nMap, CurSpace.zero_apply,
      poly_smul_nMap_of_vanish _ _ _ hd1_e0 m, hg1_coeff, hg2_coeff,
      zero_smul, add_zero, hd1_e0_0, CurSpace.smul_apply, curBasis_apply] at h0
    norm_num at h0; exact h0.resolve_left (Nat.factorial_ne_zero m)
  intro i; fin_cases i
  · exact hg0_coeff
  · exact hg1_coeff
  · exact hg2_coeff

/-- **Erratum 3 counterexample (Corollary 4.5)**: on the centerless, rank-2
current Lie conformal algebra `Cur(aff)` with `σ = 1` and `a₀ = e₀ + ∂ e₁`, every nonzero
`d ∈ CDer(Cur(aff))` satisfies `d_λ(a₀) ≠ 0`, yet
`Module.rank ℚ[X] (Cur(aff)) = 2 < 3 ≤ Module.rank ℚ[X] (CDer(Cur(aff)))`. -/
theorem cor_4_5_counterexample :
    let _ := curAff
    ∃ (σ : ConformalAut ℚ (curGrading (Fin 2))) (a₀ : CurSpace (Fin 2)),
      center (curGrading (Fin 2)) = ⊥ ∧
      (∀ d ∈ cderSigmaSubmodule (curGrading (Fin 2)) σ, d ≠ 0 → d.evalLambda a₀ ≠ 0) ∧
      Module.rank ℚ[X] (CurSpace (Fin 2)) = 2 ∧
      (3 : Cardinal) ≤ Module.rank ℚ[X] (cderSigmaSubmodule (curGrading (Fin 2)) σ) ∧
      Module.rank ℚ[X] (CurSpace (Fin 2)) <
        Module.rank ℚ[X] (cderSigmaSubmodule (curGrading (Fin 2)) σ) := by
  let _ := curAff
  let a₀ : CurSpace (Fin 2) := curBasis 0 0 + curBasis 1 1
  have ha₀_inj : ∀ d ∈ cderSigmaSubmodule (curGrading (Fin 2)) 1,
      d ≠ 0 → d.evalLambda a₀ ≠ 0 := by
    intro d hd hdne hev
    rw [cur_cderSigmaSubmodule_iff_at_zero] at hd
    have hn_zero : ∀ m : ℕ, d.nMap m a₀ = 0 := fun m ↦ by
      have hm := DFunLike.congr_fun hev m
      simp only [ConformalLinearMap.evalLambda_apply, Finsupp.coe_zero, Pi.zero_apply,
        smul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at hm
      exact hm
    have hsum_zero : ∀ m : ℕ, d.nMap m (curBasis 0 0) + d.nMap m (curBasis 1 1) = 0 := fun m ↦ by
      simpa [a₀, map_add] using hn_zero m
    have hprod_id : ∀ (m n : ℕ) (a b : CurSpace (Fin 2)),
        d.nMap m (curNProd affCoeff n a b) =
          (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℚ) • curNProd affCoeff (m - k + n) (d.nMap k a) b) +
            curNProd affCoeff n a (d.nMap m b) := by
      intro m n a b
      have h1 := DFunLike.congr_fun (hd.2 b (by rw [curGrading_zero]; trivial :
        a ∈ curGrading (Fin 2) 0)) (m, n)
      simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, map_smul,
        Superalgebra.koszulSign_zero_left, one_smul, Finsupp.coe_add, Pi.add_apply,
        bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
        ConformalAut.one_apply, bracketRightVarPoly_apply] at h1
      have h2 := congrArg (fun x : CurSpace (Fin 2) ↦
        ((m.factorial : ℚ) * (n.factorial : ℚ)) • x) h1
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hcancel1 : (m.factorial : ℚ) * (n.factorial : ℚ) *
          (m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ = 1 := by field_simp [hm_ne, hn_ne]
      rw [smul_smul, smul_smul, hcancel1, one_smul] at h2
      change d.nMap m (nProd (curGrading (Fin 2)) n a b) = _
      rw [h2, smul_add, Finset.smul_sum, ← Finset.sum_flip]; congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.sub_sub_self hk_le, LinearMap.smul_apply, smul_smul, smul_smul]
        refine congrArg (fun s : ℚ ↦ s • curNProd affCoeff (m - k + n) (d.nMap k a) b) ?_
        have hm_fac : (m.factorial : ℚ) =
            ((m - k).factorial : ℚ) * (k.factorial : ℚ) * (m.choose k : ℚ) := by
          exact_mod_cast (by
            have h' := Nat.choose_mul_factorial_mul_factorial hk_le
            linarith : (m - k).factorial * k.factorial * m.choose k = m.factorial).symm
        have hne1 : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
        rw [hm_fac]; field_simp [hne1, hne2, hne3, hn_ne]
      · have hcancel2 : (m.factorial : ℚ) * (n.factorial : ℚ) *
            (n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹ = 1 := by field_simp [hm_ne, hn_ne]
        rw [smul_smul, smul_smul, hcancel2, one_smul]; rfl
    have haff_zero_comp : ∀ (s p : ℕ) (x y : CurSpace (Fin 2)),
        (curNProd affCoeff s x y) (p, 0) = 0 := by
      intro s p x y
      conv_lhs => rw [← CurSpace.sum_single x]
      rw [map_sum, LinearMap.sum_apply, cur_finset_sum_apply]
      apply Finset.sum_eq_zero; intro pi _
      conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, cur_finset_sum_apply]
      apply Finset.sum_eq_zero; intro qj _
      simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, curBasisNProd_def]
      split_ifs
      · simp only [CurSpace.smul_apply, cur_finset_sum_apply, curBasis_apply]
        have h0 : ∀ k : Fin 2, affCoeff pi.2 qj.2 k *
            (if pi.1 + qj.1 - s = p ∧ k = 0 then (1 : ℚ) else 0) = 0 := fun k ↦ by
          rcases pi with ⟨p', i⟩; rcases qj with ⟨q', j⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [affCoeff_def]
        simp [h0]
      · simp
    have h1_p0 : ∀ (m p : ℕ), d.nMap m (curBasis 0 1) (p, 0) = 0 := by
      intro m p
      have hbr : curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 1) = curBasis 0 1 := by
        rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_two]
        simp [affCoeff_def]
      have hid := DFunLike.congr_fun (hprod_id m 0 (curBasis 0 0) (curBasis 0 1)) (p, 0)
      rw [hbr, CurSpace.add_apply, cur_finset_sum_apply, haff_zero_comp, add_zero] at hid
      rw [hid]; apply Finset.sum_eq_zero; intro k _
      rw [CurSpace.smul_apply, haff_zero_comp, mul_zero]
    have hpart_apply : ∀ (y : CurSpace (Fin 2)) (p : ℕ) (i : Fin 2),
        curPartial y (p, i) = if p = 0 then 0 else y (p - 1, i) := by
      intro y p i; conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, cur_finset_sum_apply]
      have hterm : ∀ qj ∈ y.support,
          curPartial (y qj • curBasis qj.1 qj.2) (p, i) =
            if qj = (p - 1, i) ∧ p ≠ 0 then y (p - 1, i) else 0 := by
        intro qj _
        rw [map_smul, curPartial_curBasis, CurSpace.smul_apply, curBasis_apply]
        by_cases hp0 : p = 0
        · subst hp0; simp
        · by_cases hqj : qj = (p - 1, i)
          · subst hqj; simp [hp0, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp0)]
          · have hne : ¬ (qj.1 + 1 = p ∧ qj.2 = i) := fun ⟨h1, h2⟩ ↦
              hqj (Prod.ext (by omega) h2)
            simp [hne, hqj]
      rw [Finset.sum_congr rfl hterm]; split_ifs with hp0
      · simp [hp0]
      · simp only [hp0, ne_eq, not_false_eq_true, and_true, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · exact (CurSpace.notMem_support_iff.mp hmem).symm
    have hd_part : ∀ (m : ℕ) (z : CurSpace (Fin 2)), d.nMap m (curPartial z) =
        curPartial (d.nMap m z) + if m = 0 then 0 else (m : ℚ) • d.nMap (m - 1) z := fun m z ↦ by
      have hc := d.partial_comm m z
      rw [curX_smul_eq, curX_smul_eq] at hc
      calc d.nMap m (curPartial z)
          = curPartial (d.nMap m z) - (curPartial (d.nMap m z) - d.nMap m (curPartial z)) := by
              abel
        _ = _ := by rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
    have h11_p0 : ∀ (m p : ℕ), d.nMap m (curBasis 1 1) (p, 0) = 0 := by
      intro m p; rw [← curPartial_curBasis 0 1, hd_part m (curBasis 0 1), CurSpace.add_apply,
        hpart_apply]
      split_ifs with hp0 hm0 <;> simp [h1_p0]
    have h0_p0 : ∀ (m p : ℕ), d.nMap m (curBasis 0 0) (p, 0) = 0 := by
      intro m p
      have h0 := DFunLike.congr_fun (hsum_zero m) (p, 0)
      rw [CurSpace.add_apply, h11_p0, add_zero] at h0; exact h0
    have hleft0 : ∀ (s k : ℕ),
        curNProd affCoeff s (d.nMap k (curBasis 0 0)) (curBasis 0 1) = 0 := by
      intro s k
      set y := d.nMap k (curBasis 0 0)
      conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, LinearMap.sum_apply]
      apply Finset.sum_eq_zero; intro rj _
      rw [map_smul, LinearMap.smul_apply, curNProd_curBasis]
      rcases rj with ⟨r, j⟩; fin_cases j
      · have hy0 : y (r, 0) = 0 := h0_p0 k r
        simp [hy0]
      · simp [curBasisNProd_def, affCoeff_def]
    have h01_nprod : ∀ (n : ℕ) (y : CurSpace (Fin 2)),
        (curNProd affCoeff n (curBasis 0 0) y) (0, 1) = (n.factorial : ℚ) * y (n, 1) := by
      intro n y
      conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, cur_finset_sum_apply]
      have hterm : ∀ su ∈ y.support,
          ((curNProd affCoeff n (curBasis 0 0)) (y su • curBasis su.1 su.2)) (0, 1) =
            if su.1 = n then ((n.factorial : ℚ) * affCoeff 0 su.2 1) * y (n, su.2) else 0 := by
        rintro ⟨s, u⟩ _
        rw [map_smul, curNProd_curBasis, curBasisNProd_def]
        by_cases hsn : s = n
        · subst hsn
          simp only [zero_le, Nat.zero_add, true_and, le_refl, ↓reduceIte, tsub_self,
            pow_zero, one_mul, CurSpace.smul_apply, curBasis_sum_apply, affCoeff_def]
          fin_cases u <;> simp [mul_comm]
        · split_ifs with hle
          · have hne : 0 + s - n ≠ 0 := by omega
            simp only [CurSpace.smul_apply, curBasis_sum_apply, hne, ↓reduceIte, mul_zero]
          · simp only [CurSpace.smul_apply, CurSpace.zero_apply, mul_zero]
      rw [Finset.sum_congr rfl hterm,
        cur_sum_slice y n (fun u ↦ (n.factorial : ℚ) * affCoeff 0 u 1), Fin.sum_univ_two]
      simp [affCoeff_def]
    have h1_pos1 : ∀ (m n : ℕ), 1 ≤ n → d.nMap m (curBasis 0 1) (n, 1) = 0 := by
      intro m n hn
      have h0 : curNProd affCoeff n (curBasis 0 0) (curBasis 0 1) = 0 := by
        rw [curNProd_curBasis, curBasisNProd_def]
        have hle : ¬ (n ≤ 0) := by omega
        simp [hle]
      have hid := DFunLike.congr_fun (hprod_id m n (curBasis 0 0) (curBasis 0 1)) (0, 1)
      rw [h0, map_zero, CurSpace.zero_apply, CurSpace.add_apply, cur_finset_sum_apply] at hid
      have hsum0 : (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℚ) • curNProd affCoeff (m - k + n) (d.nMap k (curBasis 0 0))
            (curBasis 0 1)) (0, 1)) = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [hleft0, smul_zero, CurSpace.zero_apply]
      rw [hsum0, zero_add, h01_nprod] at hid
      have hfac : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      exact (mul_eq_zero.mp hid.symm).resolve_left hfac
    have h0_11 : ∀ m : ℕ, d.nMap m (curBasis 0 0) (1, 1) = 0 := by
      intro m
      have h0 : curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 0) = 0 := by
        rw [curNProd_curBasis, curBasisNProd_zero_zero]; simp [affCoeff_def]
      have hid := DFunLike.congr_fun (hprod_id m 0 (curBasis 0 0) (curBasis 0 0)) (1, 1)
      rw [h0, map_zero, CurSpace.zero_apply, CurSpace.add_apply, cur_finset_sum_apply] at hid
      have hsum0 : (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℚ) • curNProd affCoeff (m - k + 0) (d.nMap k (curBasis 0 0))
            (curBasis 0 0)) (1, 1)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [CurSpace.smul_apply, curNProd_basis_zero_right]
        simp
      rw [hsum0, zero_add, curNProd_zero_basis_left, Fin.sum_univ_two] at hid
      simp only [affCoeff_def] at hid; norm_num at hid; exact hid.symm
    have h1_01 : ∀ m : ℕ, d.nMap m (curBasis 0 1) (0, 1) = 0 := by
      intro m
      have h0 := DFunLike.congr_fun (hsum_zero m) (1, 1)
      rw [CurSpace.add_apply, h0_11 m, zero_add, ← curPartial_curBasis 0 1,
        hd_part m (curBasis 0 1), CurSpace.add_apply, hpart_apply] at h0
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at h0
      split_ifs at h0 with hm0
      · simpa using h0
      · rw [CurSpace.smul_apply, h1_pos1 (m - 1) 1 (le_refl 1), mul_zero, add_zero] at h0
        exact h0
    have hz01 : ∀ m : ℕ, d.nMap m (curBasis 0 1) = 0 := fun m ↦ by
      ext ⟨p, i⟩; fin_cases i
      · exact h1_p0 m p
      · cases p with
        | zero => exact h1_01 m
        | succ p' => exact h1_pos1 m (p' + 1) (by omega)
    have hz11 : ∀ m : ℕ, d.nMap m (curBasis 1 1) = 0 := fun m ↦ by
      rw [← curPartial_curBasis 0 1, hd_part m (curBasis 0 1), hz01 m, map_zero, zero_add]
      split_ifs <;> simp [hz01]
    have hz00 : ∀ m : ℕ, d.nMap m (curBasis 0 0) = 0 := fun m ↦ by
      have h := hsum_zero m
      rw [hz11 m, add_zero] at h; exact h
    have hz_all : ∀ (q m : ℕ) (i : Fin 2), d.nMap m (curBasis q i) = 0 := by
      intro q; induction q with
      | zero =>
        intro m i; fin_cases i
        · exact hz00 m
        · exact hz01 m
      | succ q ihq =>
        intro m i; rw [← curPartial_curBasis q i, hd_part m (curBasis q i), ihq m i, map_zero,
          zero_add]
        split_ifs <;> simp [ihq]
    apply hdne; apply ConformalLinearMap.ext; intro m a
    rw [ConformalLinearMap.zero_nMap]
    induction a using CurSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single qi r =>
      rw [map_smul, hz_all qi.1 m qi.2, smul_zero]
  have hrank2 : Module.rank ℚ[X] (CurSpace (Fin 2)) = 2 := by
    rw [curFin2Equiv.symm.rank_eq, rank_fun', Fintype.card_fin]; norm_num
  have hmem := curAffD_mem_cderSubmodule
  have hd1_mem : curAffD1 ∈ cderSigmaSubmodule (curGrading (Fin 2)) 1 := by
    rw [cderSigmaSubmodule_one_eq_cder]; exact hmem.1
  have hd2_mem : curAffD2 ∈ cderSigmaSubmodule (curGrading (Fin 2)) 1 := by
    rw [cderSigmaSubmodule_one_eq_cder]; exact hmem.2.1
  have hd3_mem : curAffD3 ∈ cderSigmaSubmodule (curGrading (Fin 2)) 1 := by
    rw [cderSigmaSubmodule_one_eq_cder]; exact hmem.2.2
  let v : Fin 3 → cderSigmaSubmodule (curGrading (Fin 2)) 1 :=
    ![⟨curAffD1, hd1_mem⟩, ⟨curAffD2, hd2_mem⟩, ⟨curAffD3, hd3_mem⟩]
  have hv : LinearIndependent ℚ[X] v := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    apply (Fintype.linearIndependent_iff.mp curAffD_linearIndependent) g
    have hg0 : ((∑ i : Fin 3, g i • v i : cderSigmaSubmodule (curGrading (Fin 2)) 1) :
        ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2))) = 0 := by rw [hg]; rfl
    apply Subtype.ext; exact hg0
  have hrank3 : (3 : Cardinal) ≤ Module.rank ℚ[X] (cderSigmaSubmodule (curGrading (Fin 2)) 1) := by
    have hcard := hv.cardinal_le_rank
    simpa [Cardinal.mk_fintype, Fintype.card_fin] using hcard
  refine ⟨1, a₀, curAff_center_eq_bot, ha₀_inj, hrank2, hrank3, ?_⟩
  rw [hrank2]
  exact lt_of_lt_of_le (by norm_num) hrank3

private theorem poly_smul_nMap_coord_eq_zero {ι : Type*} (p : ℚ[X])
    (f : ConformalLinearMap ℚ (curGrading ι) (curGrading ι)) (x : CurSpace ι) (q : ℕ × ι)
    (hf : ∀ r : ℕ, f.nMap r x q = 0) (m : ℕ) : (p • f).nMap m x q = 0 := by
  induction p using Polynomial.induction_on' generalizing m with
  | add a b ha hb =>
    rw [add_smul, ConformalLinearMap.add_nMap, CurSpace.add_apply, ha m, hb m, add_zero]
  | monomial k c =>
    have hX : ∀ (k' m' : ℕ), ((Polynomial.X ^ k' : ℚ[X]) • f).nMap m' x q = 0 := by
      intro k'; induction k' with
      | zero => intro m'; simpa using hf m'
      | succ k' ih =>
        intro m'; rw [pow_succ', mul_smul, ConformalLinearMap.partial_nMap]
        split_ifs <;> simp [ih]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
      algebraMap_smul ℚ[X] c, ConformalLinearMap.smul_nMap, CurSpace.smul_apply, hX k m, mul_zero]

/-- The conformal derivation module `CDer(Cur(aff))` is spanned over `ℚ[X]` by
`{curAffD1, curAffD2, curAffD3}`. -/
private theorem curAff_cderSubmodule_eq_span :
    let _ := curAff
    have hmem := curAffD_mem_cderSubmodule
    (⊤ : Submodule ℚ[X] (cderSubmodule (curGrading (Fin 2)))) =
      Submodule.span ℚ[X] ({⟨curAffD1, hmem.1⟩, ⟨curAffD2, hmem.2.1⟩, ⟨curAffD3, hmem.2.2⟩} :
        Set (cderSubmodule (curGrading (Fin 2)))) := by
  let _ := curAff
  have hmem := curAffD_mem_cderSubmodule
  dsimp only; symm; rw [eq_top_iff]; rintro ⟨d, hd⟩ _
  obtain ⟨N₀, hN₀⟩ := d.nMap_eventually_zero (curBasis 0 0)
  obtain ⟨N₁, hN₁⟩ := d.nMap_eventually_zero (curBasis 0 1)
  let N := max N₀ N₁
  let p₀ : ℚ[X] := ∑ m ∈ Finset.range N, Polynomial.monomial m
    (((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹) * d.nMap m (curBasis 0 0) (0, 1))
  let p₁ : ℚ[X] := ∑ m ∈ Finset.range N, Polynomial.monomial m
    (((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹) * d.nMap m (curBasis 0 1) (1, 1))
  let p₂ : ℚ[X] := ∑ m ∈ Finset.range N, Polynomial.monomial m
    (((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹) * d.nMap m (curBasis 0 1) (0, 1))
  let d' : ConformalLinearMap ℚ (curGrading (Fin 2)) (curGrading (Fin 2)) :=
    d - (p₀ • curAffD1 + p₁ • curAffD2 + p₂ • curAffD3)
  have hd'_mem : d' ∈ cderSubmodule (curGrading (Fin 2)) :=
    (cderSubmodule (curGrading (Fin 2))).sub_mem hd
      ((cderSubmodule _).add_mem
        ((cderSubmodule _).add_mem
          ((cderSubmodule _).smul_mem _ hmem.1) ((cderSubmodule _).smul_mem _ hmem.2.1))
        ((cderSubmodule _).smul_mem _ hmem.2.2))
  have hd1_e1 : ∀ r : ℕ, 1 ≤ r → curAffD1.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 1
  have hd2_e1 : ∀ r : ℕ, 1 ≤ r → curAffD2.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    cases r' with
    | zero => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_zero_curBasis]
    | succ r'' =>
      simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_succ_curBasis_zero,
        ConformalLinearMap.partial_nMap]
  have hd3_e1 : ∀ r : ℕ, 1 ≤ r → curAffD3.nMap r (curBasis 0 1) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 1
  have hd1_e0 : ∀ r : ℕ, 1 ≤ r → curAffD1.nMap r (curBasis 0 0) = 0 := fun r hr ↦ by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact curZeroModeMap_nMap_succ_curBasis_zero _ r' 0
  have hd2_e0_01 : ∀ r : ℕ, curAffD2.nMap r (curBasis 0 0) (0, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_zero_curBasis,
        curPartial_curBasis, curBasis_apply]
    | succ r' =>
      cases r' with
      | zero => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_succ_curBasis_zero,
          ConformalLinearMap.partial_nMap, curZeroModeMap_nMap_zero_curBasis, curBasis_apply]
      | succ r'' => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_succ_curBasis_zero,
          ConformalLinearMap.partial_nMap]
  have hd3_e0_all : ∀ r : ℕ, curAffD3.nMap r (curBasis 0 0) (0, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD3, curZeroModeMap_nMap_zero_curBasis]
    | succ r' => simp [curAffD3, curZeroModeMap_nMap_succ_curBasis_zero]
  have hd1_e1_all : ∀ r : ℕ, curAffD1.nMap r (curBasis 0 1) (1, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD1, curZeroModeMap_nMap_zero_curBasis]
    | succ r' => simp [curAffD1, curZeroModeMap_nMap_succ_curBasis_zero]
  have hd3_e1_11 : ∀ r : ℕ, curAffD3.nMap r (curBasis 0 1) (1, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD3, curZeroModeMap_nMap_zero_curBasis, curBasis_apply]
    | succ r' => simp [curAffD3, curZeroModeMap_nMap_succ_curBasis_zero]
  have hd1_e1_01 : ∀ r : ℕ, curAffD1.nMap r (curBasis 0 1) (0, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD1, curZeroModeMap_nMap_zero_curBasis]
    | succ r' => simp [curAffD1, curZeroModeMap_nMap_succ_curBasis_zero]
  have hd2_e1_01 : ∀ r : ℕ, curAffD2.nMap r (curBasis 0 1) (0, 1) = 0 := fun r ↦ by
    cases r with
    | zero => simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_zero_curBasis,
        curPartial_curBasis, curBasis_apply]
    | succ r' => rw [hd2_e1 (r' + 1) (by omega), CurSpace.zero_apply]
  have hsum_coeff : ∀ (f : ℕ → ℚ) (m : ℕ),
      (∑ k ∈ Finset.range N, Polynomial.monomial k (f k)).coeff m =
        if m < N then f m else 0 := fun f m ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    split_ifs with hm
    · rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; simp [hkm]
      · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hm))
    · apply Finset.sum_eq_zero; intro k hk
      have hkn : k < N := Finset.mem_range.mp hk
      simp [show k ≠ m by omega]
  have hd'_00_01 : ∀ m : ℕ, d'.nMap m (curBasis 0 0) (0, 1) = 0 := fun m ↦ by
    simp only [d', ConformalLinearMap.sub_nMap, ConformalLinearMap.add_nMap,
      CurSpace.sub_apply, CurSpace.add_apply,
      poly_smul_nMap_of_vanish p₀ curAffD1 (curBasis 0 0) hd1_e0 m,
      poly_smul_nMap_coord_eq_zero p₁ curAffD2 (curBasis 0 0) (0, 1) hd2_e0_01 m,
      poly_smul_nMap_coord_eq_zero p₂ curAffD3 (curBasis 0 0) (0, 1) hd3_e0_all m,
      CurSpace.smul_apply]
    have hd1_0_0 : curAffD1.nMap 0 (curBasis 0 0) = curBasis 0 1 := by
      simp [curAffD1, curZeroModeMap_nMap_zero_curBasis]
    rw [hd1_0_0]
    have hc := hsum_coeff
      (fun k ↦ ((-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹) * d.nMap k (curBasis 0 0) (0, 1)) m
    dsimp only [p₀]; rw [hc]; split_ifs with hm
    · have hpow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [curBasis_apply, and_self, ↓reduceIte, mul_one]
      calc d.nMap m (curBasis 0 0) (0, 1) -
            ((-1 : ℚ) ^ m * (m.factorial : ℚ) *
              ((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹ * d.nMap m (curBasis 0 0) (0, 1)) + 0 + 0)
          = d.nMap m (curBasis 0 0) (0, 1) -
              (((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((m.factorial : ℚ) * (m.factorial : ℚ)⁻¹) *
                d.nMap m (curBasis 0 0) (0, 1)) := by ring
        _ = 0 := by rw [hpow, mul_inv_cancel₀ hm_ne]; ring
    · have hmN : N₀ ≤ m := le_trans (le_max_left N₀ N₁) (not_lt.mp hm)
      rw [hN₀ m hmN]; simp
  have hd'_01_11 : ∀ m : ℕ, d'.nMap m (curBasis 0 1) (1, 1) = 0 := fun m ↦ by
    simp only [d', ConformalLinearMap.sub_nMap, ConformalLinearMap.add_nMap,
      CurSpace.sub_apply, CurSpace.add_apply,
      poly_smul_nMap_coord_eq_zero p₀ curAffD1 (curBasis 0 1) (1, 1) hd1_e1_all m,
      poly_smul_nMap_of_vanish p₁ curAffD2 (curBasis 0 1) hd2_e1 m,
      poly_smul_nMap_coord_eq_zero p₂ curAffD3 (curBasis 0 1) (1, 1) hd3_e1_11 m,
      CurSpace.smul_apply]
    have hd2_0_1 : curAffD2.nMap 0 (curBasis 0 1) = curBasis 1 1 := by
      simp [curAffD2, curPartialLeftComp_nMap, curZeroModeMap_nMap_zero_curBasis,
        curPartial_curBasis]
    rw [hd2_0_1]
    have hc := hsum_coeff
      (fun k ↦ ((-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹) * d.nMap k (curBasis 0 1) (1, 1)) m
    dsimp only [p₁]; rw [hc]; split_ifs with hm
    · have hpow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [curBasis_apply, and_self, ↓reduceIte, mul_one]
      calc d.nMap m (curBasis 0 1) (1, 1) -
            (0 + (-1 : ℚ) ^ m * (m.factorial : ℚ) *
              ((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹ * d.nMap m (curBasis 0 1) (1, 1)) + 0)
          = d.nMap m (curBasis 0 1) (1, 1) -
              (((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((m.factorial : ℚ) * (m.factorial : ℚ)⁻¹) *
                d.nMap m (curBasis 0 1) (1, 1)) := by ring
        _ = 0 := by rw [hpow, mul_inv_cancel₀ hm_ne]; ring
    · have hmN : N₁ ≤ m := le_trans (le_max_right N₀ N₁) (not_lt.mp hm)
      rw [hN₁ m hmN]; simp
  have hd'_01_01 : ∀ m : ℕ, d'.nMap m (curBasis 0 1) (0, 1) = 0 := fun m ↦ by
    simp only [d', ConformalLinearMap.sub_nMap, ConformalLinearMap.add_nMap,
      CurSpace.sub_apply, CurSpace.add_apply,
      poly_smul_nMap_coord_eq_zero p₀ curAffD1 (curBasis 0 1) (0, 1) hd1_e1_01 m,
      poly_smul_nMap_coord_eq_zero p₁ curAffD2 (curBasis 0 1) (0, 1) hd2_e1_01 m,
      poly_smul_nMap_of_vanish p₂ curAffD3 (curBasis 0 1) hd3_e1 m,
      CurSpace.smul_apply]
    have hd3_0_1 : curAffD3.nMap 0 (curBasis 0 1) = curBasis 0 1 := by
      simp [curAffD3, curZeroModeMap_nMap_zero_curBasis]
    rw [hd3_0_1]
    have hc := hsum_coeff
      (fun k ↦ ((-1 : ℚ) ^ k * (k.factorial : ℚ)⁻¹) * d.nMap k (curBasis 0 1) (0, 1)) m
    dsimp only [p₂]; rw [hc]; split_ifs with hm
    · have hpow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [curBasis_apply, and_self, ↓reduceIte, mul_one]
      calc d.nMap m (curBasis 0 1) (0, 1) -
            (0 + 0 + (-1 : ℚ) ^ m * (m.factorial : ℚ) *
              ((-1 : ℚ) ^ m * (m.factorial : ℚ)⁻¹ * d.nMap m (curBasis 0 1) (0, 1)))
          = d.nMap m (curBasis 0 1) (0, 1) -
              (((-1 : ℚ) ^ m * (-1 : ℚ) ^ m) * ((m.factorial : ℚ) * (m.factorial : ℚ)⁻¹) *
                d.nMap m (curBasis 0 1) (0, 1)) := by ring
        _ = 0 := by rw [hpow, mul_inv_cancel₀ hm_ne]; ring
    · have hmN : N₁ ≤ m := le_trans (le_max_right N₀ N₁) (not_lt.mp hm)
      rw [hN₁ m hmN]; simp
  have hd'_zero : d' = 0 := by
    rw [← cderSigmaSubmodule_one_eq_cder (curGrading (Fin 2)),
      cur_cderSigmaSubmodule_iff_at_zero] at hd'_mem
    have hprod_id : ∀ (m n : ℕ) (a b : CurSpace (Fin 2)),
        d'.nMap m (curNProd affCoeff n a b) =
          (∑ k ∈ Finset.range (m + 1),
            (m.choose k : ℚ) • curNProd affCoeff (m - k + n) (d'.nMap k a) b) +
            curNProd affCoeff n a (d'.nMap m b) := by
      intro m n a b
      have h1 := DFunLike.congr_fun (hd'_mem.2 b (by rw [curGrading_zero]; trivial :
        a ∈ curGrading (Fin 2) 0)) (m, n)
      simp only [ConformalLinearMap.evalOnConfPolyRight_apply, lambdaBracket_apply, map_smul,
        Superalgebra.koszulSign_zero_left, one_smul, Finsupp.coe_add, Pi.add_apply,
        bracketRightPoly_apply, ConformalLinearMap.evalLambda_apply,
        ConformalAut.one_apply, bracketRightVarPoly_apply] at h1
      have h2 := congrArg (fun x : CurSpace (Fin 2) ↦
        ((m.factorial : ℚ) * (n.factorial : ℚ)) • x) h1
      have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hcancel1 : (m.factorial : ℚ) * (n.factorial : ℚ) *
          (m.factorial : ℚ)⁻¹ * (n.factorial : ℚ)⁻¹ = 1 := by field_simp [hm_ne, hn_ne]
      rw [smul_smul, smul_smul, hcancel1, one_smul] at h2
      change d'.nMap m (nProd (curGrading (Fin 2)) n a b) = _
      rw [h2, smul_add, Finset.smul_sum, ← Finset.sum_flip]; congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [Nat.sub_sub_self hk_le, LinearMap.smul_apply, smul_smul, smul_smul]
        refine congrArg (fun s : ℚ ↦ s • curNProd affCoeff (m - k + n) (d'.nMap k a) b) ?_
        have hm_fac : (m.factorial : ℚ) =
            ((m - k).factorial : ℚ) * (k.factorial : ℚ) * (m.choose k : ℚ) := by
          exact_mod_cast (by
            have h' := Nat.choose_mul_factorial_mul_factorial hk_le
            linarith : (m - k).factorial * k.factorial * m.choose k = m.factorial).symm
        have hne1 : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hne3 : (m.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le).ne'
        rw [hm_fac]; field_simp [hne1, hne2, hne3, hn_ne]
      · have hcancel2 : (m.factorial : ℚ) * (n.factorial : ℚ) *
            (n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹ = 1 := by field_simp [hm_ne, hn_ne]
        rw [smul_smul, smul_smul, hcancel2, one_smul]; rfl
    have haff_zero_comp : ∀ (s p : ℕ) (x y : CurSpace (Fin 2)),
        (curNProd affCoeff s x y) (p, 0) = 0 := by
      intro s p x y; conv_lhs => rw [← CurSpace.sum_single x]
      rw [map_sum, LinearMap.sum_apply, cur_finset_sum_apply]
      apply Finset.sum_eq_zero; intro pi _; conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, cur_finset_sum_apply]; apply Finset.sum_eq_zero; intro qj _
      simp only [map_smul, LinearMap.smul_apply, curNProd_curBasis, curBasisNProd_def]
      split_ifs
      · simp only [CurSpace.smul_apply, cur_finset_sum_apply, curBasis_apply]
        have h0 : ∀ k : Fin 2, affCoeff pi.2 qj.2 k *
            (if pi.1 + qj.1 - s = p ∧ k = 0 then (1 : ℚ) else 0) = 0 := fun k ↦ by
          rcases pi with ⟨p', i⟩; rcases qj with ⟨q', j⟩
          fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [affCoeff_def]
        simp [h0]
      · simp
    have h01_nprod_gen : ∀ (n p : ℕ) (y : CurSpace (Fin 2)),
        (curNProd affCoeff n (curBasis 0 0) y) (p, 1) =
          (n.factorial : ℚ) * ((p + n).choose n : ℚ) * y (p + n, 1) := by
      intro n p y; conv_lhs => rw [← CurSpace.sum_single y]
      rw [map_sum, cur_finset_sum_apply]
      have hterm : ∀ su ∈ y.support,
          ((curNProd affCoeff n (curBasis 0 0)) (y su • curBasis su.1 su.2)) (p, 1) =
            if su.1 = p + n then
              ((n.factorial : ℚ) * ((p + n).choose n : ℚ) * affCoeff 0 su.2 1) * y (p + n, su.2)
            else 0 := by
        rintro ⟨s, u⟩ _; rw [map_smul, curNProd_curBasis, curBasisNProd_def]
        by_cases hsn : s = p + n
        · subst hsn
          simp only [zero_le, Nat.zero_add, le_add_self, and_self, ↓reduceIte, tsub_zero,
            pow_zero, one_mul, Nat.add_sub_cancel, CurSpace.smul_apply, curBasis_sum_apply]
          fin_cases u <;> simp [affCoeff_def, mul_comm]
        · split_ifs with hle
          · have hne : 0 + s - n ≠ p := by omega
            simp only [CurSpace.smul_apply, curBasis_sum_apply, hne, ↓reduceIte, mul_zero]
          · simp only [CurSpace.smul_apply, CurSpace.zero_apply, mul_zero]
      rw [Finset.sum_congr rfl hterm,
        cur_sum_slice y (p + n) (fun u ↦ (n.factorial : ℚ) * ((p + n).choose n : ℚ) *
          affCoeff 0 u 1), Fin.sum_univ_two]
      simp [affCoeff_def]
    have h1_p0 : ∀ (m p : ℕ), d'.nMap m (curBasis 0 1) (p, 0) = 0 := fun m p ↦ by
      have hbr : curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 1) = curBasis 0 1 := by
        rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_two]; simp [affCoeff_def]
      have hid := DFunLike.congr_fun (hprod_id m 0 (curBasis 0 0) (curBasis 0 1)) (p, 0)
      rw [hbr, CurSpace.add_apply, cur_finset_sum_apply, haff_zero_comp, add_zero] at hid
      rw [hid]; apply Finset.sum_eq_zero; intro k _
      rw [CurSpace.smul_apply, haff_zero_comp, mul_zero]
    have h1_ge2 : ∀ (m q : ℕ), 2 ≤ q → d'.nMap m (curBasis 0 1) (q, 1) = 0 := by
      intro m q hq
      have h0 : curNProd affCoeff (q - 1) (curBasis 0 0) (curBasis 0 1) = 0 := by
        rw [curNProd_curBasis, curBasisNProd_def]
        have hle : ¬ (q - 1 ≤ 0) := by omega
        simp [hle]
      have hid := DFunLike.congr_fun (hprod_id m (q - 1) (curBasis 0 0) (curBasis 0 1)) (1, 1)
      rw [h0, map_zero, CurSpace.zero_apply, CurSpace.add_apply, cur_finset_sum_apply] at hid
      have hsum0 : (∑ k ∈ Finset.range (m + 1),
          ((m.choose k : ℚ) • curNProd affCoeff (m - k + (q - 1))
            (d'.nMap k (curBasis 0 0)) (curBasis 0 1)) (1, 1)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [CurSpace.smul_apply, curNProd_basis_zero_right]; simp
      rw [hsum0, zero_add, h01_nprod_gen, show 1 + (q - 1) = q by omega] at hid
      have hne1 : ((q - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hne2 : (q.choose (q - 1) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      exact (mul_eq_zero.mp hid.symm).resolve_left (mul_ne_zero hne1 hne2)
    have hz01 : ∀ m : ℕ, d'.nMap m (curBasis 0 1) = 0 := fun m ↦ by
      ext ⟨q, i⟩; fin_cases i
      · exact h1_p0 m q
      · rcases q with _ | _ | q'
        · exact hd'_01_01 m
        · exact hd'_01_11 m
        · exact h1_ge2 m (q' + 2) (by omega)
    have h0_p0 : ∀ (m r : ℕ), d'.nMap m (curBasis 0 0) (r, 0) = 0 := by
      intro m; induction m using Nat.strong_induction_on with
      | _ m ihm =>
        intro n
        have hlhs : d'.nMap m (curNProd affCoeff n (curBasis 0 0) (curBasis 0 1)) (0, 1) = 0 := by
          cases n with
          | zero =>
            have hbr : curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 1) = curBasis 0 1 := by
              rw [curNProd_curBasis, curBasisNProd_zero_zero, Fin.sum_univ_two]; simp [affCoeff_def]
            rw [hbr, hz01 m, CurSpace.zero_apply]
          | succ n' =>
            have h0 : curNProd affCoeff (n' + 1) (curBasis 0 0) (curBasis 0 1) = 0 := by
              rw [curNProd_curBasis, curBasisNProd_def]
              have hle : ¬ (n' + 1 ≤ 0) := by omega
              simp [hle]
            rw [h0, map_zero, CurSpace.zero_apply]
        have hid := DFunLike.congr_fun (hprod_id m n (curBasis 0 0) (curBasis 0 1)) (0, 1)
        rw [hlhs, hz01 m, map_zero, CurSpace.add_apply, CurSpace.zero_apply, add_zero,
          cur_finset_sum_apply] at hid
        have hid' : (∑ k ∈ Finset.range (m + 1),
            ((m.choose k : ℚ) • curNProd affCoeff (m - k + n)
              (d'.nMap k (curBasis 0 0)) (curBasis 0 1)) (0, 1)) = 0 := by
          simpa using hid.symm
        rw [Finset.sum_range_succ] at hid'
        have hlt : ∑ k ∈ Finset.range m, ((m.choose k : ℚ) • curNProd affCoeff (m - k + n)
            (d'.nMap k (curBasis 0 0)) (curBasis 0 1)) (0, 1) = 0 := by
          apply Finset.sum_eq_zero; intro k hk
          have hkm : k < m := Finset.mem_range.mp hk
          rw [CurSpace.smul_apply, curNProd_basis_zero_right]
          simp [affCoeff_def, ihm k hkm (m - k + n)]
        rw [hlt, zero_add, Nat.sub_self, Nat.choose_self, Nat.cast_one, one_smul, zero_add,
          curNProd_basis_zero_right, Fin.sum_univ_two] at hid'
        simp only [↓reduceIte, affCoeff_def] at hid'; norm_num at hid'
        exact hid'.resolve_left (Nat.factorial_ne_zero n)
    have h0_pos1 : ∀ (m q : ℕ), 1 ≤ q → d'.nMap m (curBasis 0 0) (q, 1) = 0 := by
      intro m q hq
      have h0 : curNProd affCoeff 0 (curBasis 0 0) (curBasis 0 0) = 0 := by
        rw [curNProd_curBasis, curBasisNProd_zero_zero]; simp [affCoeff_def]
      have hid := DFunLike.congr_fun (hprod_id m 0 (curBasis 0 0) (curBasis 0 0)) (q, 1)
      rw [h0, map_zero, CurSpace.zero_apply, CurSpace.add_apply, cur_finset_sum_apply] at hid
      have hsum0 : (∑ k ∈ Finset.range (m + 1), ((m.choose k : ℚ) • curNProd affCoeff (m - k + 0)
          (d'.nMap k (curBasis 0 0)) (curBasis 0 0)) (q, 1)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        rw [CurSpace.smul_apply, curNProd_basis_zero_right,
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc (by omega)), mul_zero]
      rw [hsum0, zero_add, curNProd_zero_basis_left, Fin.sum_univ_two] at hid
      simp only [affCoeff_def] at hid; norm_num at hid; exact hid.symm
    have hz00 : ∀ m : ℕ, d'.nMap m (curBasis 0 0) = 0 := fun m ↦ by
      ext ⟨q, i⟩; fin_cases i
      · exact h0_p0 m q
      · cases q with
        | zero => exact hd'_00_01 m
        | succ q' => exact h0_pos1 m (q' + 1) (by omega)
    have hz_all : ∀ (q m : ℕ) (i : Fin 2), d'.nMap m (curBasis q i) = 0 := by
      have hd_part : ∀ (m : ℕ) (z : CurSpace (Fin 2)), d'.nMap m (curPartial z) =
          curPartial (d'.nMap m z) + if m = 0 then 0 else (m : ℚ) • d'.nMap (m - 1) z := by
        intro m z; have hc := d'.partial_comm m z; rw [curX_smul_eq, curX_smul_eq] at hc
        calc d'.nMap m (curPartial z)
            = curPartial (d'.nMap m z) - (curPartial (d'.nMap m z) - d'.nMap m (curPartial z)) :=
                by abel
          _ = _ := by rw [hc]; split_ifs <;> simp [sub_neg_eq_add]
      intro q; induction q with
      | zero => intro m i; fin_cases i <;> first | exact hz00 m | exact hz01 m
      | succ q ihq =>
        intro m i; rw [← curPartial_curBasis q i, hd_part m (curBasis q i), ihq m i, map_zero,
          zero_add]
        split_ifs <;> simp [ihq]
    apply ConformalLinearMap.ext; intro m a; rw [ConformalLinearMap.zero_nMap]
    induction a using CurSpace.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single qi r => rw [map_smul, hz_all qi.1 m qi.2, smul_zero]
  have hd_eq : (⟨d, hd⟩ : cderSubmodule (curGrading (Fin 2))) =
      p₀ • ⟨curAffD1, hmem.1⟩ + p₁ • ⟨curAffD2, hmem.2.1⟩ + p₂ • ⟨curAffD3, hmem.2.2⟩ := by
    apply Subtype.ext; change d = p₀ • curAffD1 + p₁ • curAffD2 + p₂ • curAffD3
    exact sub_eq_zero.mp hd'_zero
  rw [hd_eq]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- The conformal derivation module `CDer(Cur(aff))` has exact `ℚ[X]`-module rank `3`
(finite rank `< ℵ₀`). -/
theorem curAff_cderSubmodule_rank :
    let _ := curAff; Module.rank ℚ[X] (cderSubmodule (curGrading (Fin 2))) = 3 := by
  let _ := curAff
  have hmem := curAffD_mem_cderSubmodule
  let v : Fin 3 → cderSubmodule (curGrading (Fin 2)) :=
    ![⟨curAffD1, hmem.1⟩, ⟨curAffD2, hmem.2.1⟩, ⟨curAffD3, hmem.2.2⟩]
  have hsp : (⊤ : Submodule ℚ[X] (cderSubmodule (curGrading (Fin 2)))) ≤
      Submodule.span ℚ[X] (Set.range v) := by
    rw [curAff_cderSubmodule_eq_span]; refine Submodule.span_mono ?_
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let b := Module.Basis.mk curAffD_linearIndependent hsp
  dsimp only; rw [b.equivFun.rank_eq, rank_fun', Fintype.card_fin]; norm_num

/-- **Erratum 6 counterexample (Example 3.2)**: on the finite centerless
current Lie conformal algebra `Cur(aff)` with the finite-order automorphism `σ = 1`
(`IsOfFinOrder σ`, `orderOf σ = 1`), for every `k : ℤ` all three submodules `CDer_{σ^k}^-`,
`CDer_{σ^k}^+`, and `CDer_{σ^k}^⋆` equal `CDer(Cur(aff))` and have nonzero finite `ℚ[X]`-rank `3`
(`< Cardinal.aleph0`). Consequently, for every `* ∈ {-, +, ★}`, the bilateral Hilbert series
`∑_{k ∈ ℤ} rank(CDer_{σ^k}^*(Cur(aff))) t^k` is neither in `ℤ[t]` nor in `ℤ[t, t⁻¹]`. -/
theorem example_3_2_counterexample :
    let _ := curAff
    ∃ σ : ConformalAut ℚ (curGrading (Fin 2)),
      IsOfFinOrder σ ∧ orderOf σ = 1 ∧
      (∀ k : ℤ,
        Module.rank ℚ[X] (cderSigmaMinusSubmodule (curGrading (Fin 2))
          (Subgroup.zpowers σ) (σ ^ k)) = 3 ∧
        Module.rank ℚ[X] (cderSigmaPlusSubmodule (curGrading (Fin 2)) (σ ^ k)) = 3 ∧
        Module.rank ℚ[X] (cderSigmaSubmodule (curGrading (Fin 2)) (σ ^ k)) = 3) ∧
      (¬ ∃ P : Polynomial ℤ, ∀ k : ℤ,
        (Polynomial.toLaurent P).coeff k = ((Module.rank ℚ[X] (cderSigmaMinusSubmodule
          (curGrading (Fin 2)) (Subgroup.zpowers σ) (σ ^ k))).toNat : ℤ)) ∧
      (¬ ∃ P : LaurentPolynomial ℤ, ∀ k : ℤ,
        P.coeff k = ((Module.rank ℚ[X] (cderSigmaMinusSubmodule
          (curGrading (Fin 2)) (Subgroup.zpowers σ) (σ ^ k))).toNat : ℤ)) ∧
      (¬ ∃ P : Polynomial ℤ, ∀ k : ℤ,
        (Polynomial.toLaurent P).coeff k = ((Module.rank ℚ[X]
          (cderSigmaPlusSubmodule (curGrading (Fin 2)) (σ ^ k))).toNat : ℤ)) ∧
      (¬ ∃ P : LaurentPolynomial ℤ, ∀ k : ℤ,
        P.coeff k = ((Module.rank ℚ[X]
          (cderSigmaPlusSubmodule (curGrading (Fin 2)) (σ ^ k))).toNat : ℤ)) ∧
      (¬ ∃ P : Polynomial ℤ, ∀ k : ℤ,
        (Polynomial.toLaurent P).coeff k = ((Module.rank ℚ[X]
          (cderSigmaSubmodule (curGrading (Fin 2)) (σ ^ k))).toNat : ℤ)) ∧
      (¬ ∃ P : LaurentPolynomial ℤ, ∀ k : ℤ,
        P.coeff k = ((Module.rank ℚ[X]
          (cderSigmaSubmodule (curGrading (Fin 2)) (σ ^ k))).toNat : ℤ)) := by
  let _ := curAff
  have hcomm1 : commutesWithAutSubmodule (curGrading (Fin 2)) (1 : ConformalAut ℚ _) = ⊤ := by
    ext d; change ConformalLinearMap.compAutLeft (curGrading (Fin 2)) 1 d =
      ConformalLinearMap.compAutRight (curGrading (Fin 2)) d 1 ↔ True
    exact ⟨fun _ ↦ trivial, fun _ ↦ by ext n a; rfl⟩
  have hminus1 : cderSigmaMinusSubmodule (curGrading (Fin 2))
      (Subgroup.zpowers (1 : ConformalAut ℚ _)) 1 = cderSubmodule (curGrading (Fin 2)) := by
    change cderSigmaSubmodule (curGrading (Fin 2)) 1 ⊓
      ⨅ τ : Subgroup.zpowers (1 : ConformalAut ℚ _),
        commutesWithAutSubmodule (curGrading (Fin 2)) τ.1 = cderSubmodule (curGrading (Fin 2))
    have hz : (⨅ τ : Subgroup.zpowers (1 : ConformalAut ℚ _),
        commutesWithAutSubmodule (curGrading (Fin 2)) τ.1) = ⊤ := by
      rw [eq_top_iff]; intro d _
      rw [Submodule.mem_iInf]; rintro ⟨τ, hτ⟩
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτ
      have hτ1 : τ = 1 := by rw [← hk, one_zpow]
      change d ∈ commutesWithAutSubmodule (curGrading (Fin 2)) τ
      rw [hτ1, hcomm1]; trivial
    rw [hz, inf_top_eq, cderSigmaSubmodule_one_eq_cder]
  have hplus1 : cderSigmaPlusSubmodule (curGrading (Fin 2)) (1 : ConformalAut ℚ _) =
      cderSubmodule (curGrading (Fin 2)) := by
    change cderSigmaSubmodule (curGrading (Fin 2)) 1 ⊓
      commutesWithAutSubmodule (curGrading (Fin 2)) 1 = cderSubmodule (curGrading (Fin 2))
    rw [hcomm1, inf_top_eq, cderSigmaSubmodule_one_eq_cder]
  have hstar1 : cderSigmaSubmodule (curGrading (Fin 2)) (1 : ConformalAut ℚ _) =
      cderSubmodule (curGrading (Fin 2)) := cderSigmaSubmodule_one_eq_cder _
  have hrk : ∀ k : ℤ,
      Module.rank ℚ[X] (cderSigmaMinusSubmodule (curGrading (Fin 2))
        (Subgroup.zpowers (1 : ConformalAut ℚ _)) ((1 : ConformalAut ℚ _) ^ k)) = 3 ∧
      Module.rank ℚ[X] (cderSigmaPlusSubmodule (curGrading (Fin 2))
        ((1 : ConformalAut ℚ _) ^ k)) = 3 ∧
      Module.rank ℚ[X] (cderSigmaSubmodule (curGrading (Fin 2))
        ((1 : ConformalAut ℚ _) ^ k)) = 3 := fun k ↦ by
    rw [one_zpow, hminus1, hplus1, hstar1, curAff_cderSubmodule_rank]; exact ⟨rfl, rfl, rfl⟩
  have hnoLaurent : ∀ (r : ℤ → ℤ), (∀ k : ℤ, r k = 3) →
      (¬ ∃ P : Polynomial ℤ, ∀ k : ℤ, (Polynomial.toLaurent P).coeff k = r k) ∧
      (¬ ∃ P : LaurentPolynomial ℤ, ∀ k : ℤ, P.coeff k = r k) := by
    intro r hr; constructor
    · rintro ⟨P, hP⟩
      have h1 := hP (-1); rw [hr (-1)] at h1
      have h0 : (Polynomial.toLaurent P).coeff (-1 : ℤ) = 0 := by
        rw [LaurentPolynomial.coeff_toLaurent, Finsupp.mapDomain_of_notMem_range]
        rintro ⟨n, hn⟩; simp at hn
      omega
    · rintro ⟨P, hP⟩
      let m₀ : ℕ := P.coeff.support.sup Int.natAbs
      let k₀ : ℤ := (m₀ : ℤ) + 1
      have hnot : k₀ ∉ P.coeff.support := fun hmem ↦ by
        have hle : k₀.natAbs ≤ m₀ := Finset.le_sup (f := Int.natAbs) hmem
        omega
      have h0 : P.coeff k₀ = 0 := Finsupp.notMem_support_iff.mp hnot
      have h1 := hP k₀; rw [h0, hr k₀] at h1; omega
  have hm := hnoLaurent (fun k : ℤ ↦ ((Module.rank ℚ[X] (cderSigmaMinusSubmodule
      (curGrading (Fin 2)) (Subgroup.zpowers (1 : ConformalAut ℚ _))
      ((1 : ConformalAut ℚ _) ^ k))).toNat : ℤ)) fun k ↦ by
    have h := (hrk k).1; rw [h]; norm_num
  have hp := hnoLaurent (fun k : ℤ ↦ ((Module.rank ℚ[X]
      (cderSigmaPlusSubmodule (curGrading (Fin 2)) ((1 : ConformalAut ℚ _) ^ k))).toNat : ℤ))
    fun k ↦ by
      have h := (hrk k).2.1; rw [h]; norm_num
  have hs := hnoLaurent (fun k : ℤ ↦ ((Module.rank ℚ[X]
      (cderSigmaSubmodule (curGrading (Fin 2)) ((1 : ConformalAut ℚ _) ^ k))).toNat : ℤ))
    fun k ↦ by
      have h := (hrk k).2.2; rw [h]; norm_num
  exact ⟨1, IsOfFinOrder.one, orderOf_one, hrk, hm.1, hm.2, hp.1, hp.2, hs.1, hs.2⟩

end

end

end Papers.arxiv_2105_09292
