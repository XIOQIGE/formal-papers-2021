module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Gordon, Kevin Shu, "On the
   computational equivalence of co-NP refutations of a matrix being a P-matrix",
   arXiv:2110.05644, https://arxiv.org/abs/2110.05644. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05644.MinorVector
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-positive minors to USO violations (`arXiv:2110.05644`, Section 4.1)

Formalizes Section 4.1 (`main.tex` lines 894–1005) of Spencer Gordon and Kevin Shu,
*"On the computational equivalence of co-NP refutations of a matrix being a P-matrix"*
(`arXiv:2110.05644`).

## Main results

* `ratBitSize`, `matrixBitSize`: binary bit-length of rational numbers and matrices (`main.tex`
  L982–984).
* `det_ratBitSize_le_two_mul`, `det_submatrix_abs_bounds`: Lemma 8 (Schrijver bit-length bound
  for rational determinants, `main.tex` L982–987).
* `nondegVec`, `complementaryMatrix_inv_mulVec_nondegVec_ne_zero`,
  `isNondegenerateVector_nondegVec`: explicit polynomial-bit-size non-degenerate vector
  `q_j = 2^{-4(j+1)σ}` (`main.tex` L989–1005).
* `exists_pv3_of_pv1`: Theorem 3 (`(PV1) → (PV3)`, `main.tex` L913–1005).
-/

public section

namespace Papers.arxiv_2110_05644

open Matrix

section SchrijverBitBounds

/-- Binary bit-length of a rational number `q`: sum of the binary lengths of `|q.num|` and
`q.den` (`main.tex` L983). -/
@[expose] def ratBitSize (q : ℚ) : ℕ :=
  q.num.natAbs.size + q.den.size

/-- Total binary bit-length of a rational matrix `X` (`main.tex` L983). -/
@[expose] def matrixBitSize {m k : ℕ} (X : Matrix (Fin m) (Fin k) ℚ) : ℕ :=
  ∑ i : Fin m, ∑ j : Fin k, ratBitSize (X i j)

private theorem rat_abs_eq_natAbs_div_den (r : ℚ) :
    |r| = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
  have hden : (0 : ℚ) ≤ (r.den : ℚ) := Nat.cast_nonneg _
  conv_lhs => rw [← Rat.num_div_den r]
  rw [abs_div, abs_of_nonneg hden]
  congr 1
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem abs_finset_prod_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.prod_insert hx, abs_mul, ih]

private theorem prod_le_prod_rat {ι : Type*} (s : Finset ι) (f g : ι → ℚ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hxle : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hxle hsle hs0 (hx0.trans hxle)

private theorem one_le_finset_prod_rat {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, (1 : ℚ) ≤ f i) : (1 : ℚ) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hx1 : (1 : ℚ) ≤ f x := hf x (Finset.mem_insert_self x s)
    have hs1 : (1 : ℚ) ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private theorem sum_le_prod_add_one {ι : Type*} (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∑ i ∈ s, a i ≤ ∏ i ∈ s, (a i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hprod1 : (1 : ℚ) ≤ ∏ i ∈ s, (a i + 1) :=
      one_le_finset_prod_rat s _ fun i hi ↦ by linarith [hs0 i hi]
    have hih := ih hs0
    nlinarith

/-- Leibniz bound: `|det X| ≤ ∏ i, ∑ j, |X i j|` over `ℚ`. -/
theorem abs_det_le_prod_row_abs_sum {k : ℕ} (X : Matrix (Fin k) (Fin k) ℚ) :
    |X.det| ≤ ∏ i : Fin k, ∑ j : Fin k, |X i j| := by
  rw [Matrix.det_apply]
  calc
    |∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, X (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin k), |Equiv.Perm.sign σ • ∏ i : Fin k, X (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |X (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℚ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, abs_finset_prod_rat]
    _ = ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |X i (σ⁻¹ i)| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [← Equiv.prod_comp σ (fun i ↦ |X i (σ⁻¹ i)|)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp
    _ ≤ ∑ f : Fin k → Fin k, ∏ i : Fin k, |X i (f i)| := by
        let emb : Equiv.Perm (Fin k) ↪ (Fin k → Fin k) :=
          ⟨fun σ ↦ ⇑(σ⁻¹), fun σ τ h ↦ inv_injective (Equiv.ext (congrFun h))⟩
        have hsum : ∑ σ : Equiv.Perm (Fin k), ∏ i : Fin k, |X i (σ⁻¹ i)| =
            ∑ f ∈ Finset.univ.map emb, ∏ i : Fin k, |X i (f i)| := by
          rw [Finset.sum_map]
          rfl
        rw [hsum]
        exact Finset.sum_le_univ_sum_of_nonneg fun f ↦
          Finset.prod_nonneg fun i _ ↦ abs_nonneg _
    _ = ∏ i : Fin k, ∑ j : Fin k, |X i j| := by
        rw [Fintype.prod_sum]

private theorem finset_prod_pos_nat {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact Nat.mul_pos (hf x (Finset.mem_insert_self x s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem prod_lt_prod_of_pos_fin {k : ℕ} (hk : 1 ≤ k) (f g : Fin k → ℕ)
    (hf : ∀ i, 0 < f i) (hlt : ∀ i, f i < g i) :
    ∏ i : Fin k, f i < ∏ i : Fin k, g i := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    rcases m with _ | m
    · simpa using hlt 0
    · exact Nat.mul_lt_mul_of_lt_of_lt (hlt 0)
        (ih (by omega) (fun i ↦ f i.succ) (fun i ↦ g i.succ)
          (fun i ↦ hf i.succ) (fun i ↦ hlt i.succ))

/-- Clearing all entry denominators makes `(∏ i, ∏ j, (X i j).den) * X.det` an integer, so
`X.det.den` divides `∏ i, ∏ j, (X i j).den` and `|X.det.num|` is bounded accordingly. -/
theorem det_num_den_bounds {k : ℕ} (X : Matrix (Fin k) (Fin k) ℚ) :
    let Q : ℕ := ∏ i : Fin k, ∏ j : Fin k, (X i j).den
    X.det.den ∣ Q ∧
      (X.det.num.natAbs : ℚ) ≤ ∏ i : Fin k, ∏ j : Fin k,
        (((X i j).num.natAbs + 1 : ℕ) * (X i j).den : ℚ) := by
  intro Q
  have hQ_pos : 0 < Q :=
    finset_prod_pos_nat _ _ fun i _ ↦ finset_prod_pos_nat _ _ fun j _ ↦ (X i j).pos
  have hint : ∃ N : ℤ, (Q : ℚ) * X.det = (N : ℚ) := by
    let Qrow : Fin k → ℕ := fun i ↦ ∏ j : Fin k, (X i j).den
    let Y : Matrix (Fin k) (Fin k) ℤ :=
      Matrix.of fun i j ↦ (X i j).num * ((Qrow i / (X i j).den : ℕ) : ℤ)
    refine ⟨Y.det, ?_⟩
    have hYcast : (Int.castRingHom ℚ).mapMatrix Y = Matrix.of fun i j ↦ (Qrow i : ℚ) * X i j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom, Y,
        Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
      have hdvd : (X i j).den ∣ Qrow i := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
      have hdiv : ((Qrow i / (X i j).den : ℕ) : ℚ) * ((X i j).den : ℚ) = (Qrow i : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hden_ne : ((X i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (X i j).den_nz
      calc
        ((X i j).num : ℚ) * ((Qrow i / (X i j).den : ℕ) : ℚ)
          = (((Qrow i / (X i j).den : ℕ) : ℚ) * ((X i j).den : ℚ)) *
              (((X i j).num : ℚ) / ((X i j).den : ℚ)) := by
            field_simp [hden_ne]
        _ = (Qrow i : ℚ) * X i j := by rw [hdiv, Rat.num_div_den]
    have hdetY : (Y.det : ℚ) = ((Int.castRingHom ℚ).mapMatrix Y).det :=
      RingHom.map_det (Int.castRingHom ℚ) Y
    have hdiag : (Matrix.of fun i j ↦ (Qrow i : ℚ) * X i j) =
        Matrix.diagonal (fun i ↦ (Qrow i : ℚ)) * X := by
      ext i j; simp [Matrix.diagonal_mul]
    rw [hdetY, hYcast, hdiag, Matrix.det_mul, Matrix.det_diagonal]
    have hQeq : (Q : ℚ) = ∏ i : Fin k, (Qrow i : ℚ) := by
      simp [Q, Qrow, Nat.cast_prod]
    rw [hQeq]
  obtain ⟨N, hN⟩ := hint
  have hdvd : X.det.den ∣ Q := by
    have h1 : (X.det.num : ℚ) * (Q : ℚ) = (N : ℚ) * (X.det.den : ℚ) := by
      have hden_ne : (X.det.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr X.det.den_nz
      calc
        (X.det.num : ℚ) * (Q : ℚ) = ((Q : ℚ) * ((X.det.num : ℚ) / (X.det.den : ℚ))) *
            (X.det.den : ℚ) := by field_simp [hden_ne]
        _ = ((Q : ℚ) * X.det) * (X.det.den : ℚ) := by rw [Rat.num_div_den]
        _ = (N : ℚ) * (X.det.den : ℚ) := by rw [hN]
    have h1z : X.det.num * (Q : ℤ) = N * (X.det.den : ℤ) := by exact_mod_cast h1
    have hcop : Nat.Coprime X.det.den X.det.num.natAbs := X.det.reduced.symm
    have hdvd_nat : X.det.den ∣ X.det.num.natAbs * Q := by
      have h1nat : X.det.num.natAbs * Q = N.natAbs * X.det.den := by
        have := congrArg Int.natAbs h1z
        simpa [Int.natAbs_mul] using this
      exact ⟨N.natAbs, by linarith⟩
    exact hcop.dvd_of_dvd_mul_left hdvd_nat
  refine ⟨hdvd, ?_⟩
  have hden_le : (X.det.den : ℚ) ≤ (Q : ℚ) := by
    exact_mod_cast Nat.le_of_dvd hQ_pos hdvd
  have hnum_le : (X.det.num.natAbs : ℚ) ≤ (Q : ℚ) * |X.det| := by
    have hden_pos : (0 : ℚ) < (X.det.den : ℚ) := Nat.cast_pos.mpr X.det.pos
    rw [rat_abs_eq_natAbs_div_den X.det]
    have h1 : (X.det.num.natAbs : ℚ) =
        (X.det.den : ℚ) * ((X.det.num.natAbs : ℚ) / (X.det.den : ℚ)) := by
      field_simp [ne_of_gt hden_pos]
    conv_lhs => rw [h1]
    exact mul_le_mul_of_nonneg_right hden_le (div_nonneg (Nat.cast_nonneg _) hden_pos.le)
  have hdet_le : |X.det| ≤ ∏ i : Fin k, ∏ j : Fin k, ((X i j).num.natAbs + 1 : ℚ) := by
    refine (abs_det_le_prod_row_abs_sum X).trans ?_
    refine prod_le_prod_rat Finset.univ _ _
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun i _ ↦ ?_
    have hrow : ∑ j : Fin k, |X i j| ≤ ∑ j : Fin k, ((X i j).num.natAbs : ℚ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [rat_abs_eq_natAbs_div_den]
      have h1 : (1 : ℚ) ≤ ((X i j).den : ℚ) := by exact_mod_cast (X i j).pos
      exact div_le_self (Nat.cast_nonneg _) h1
    exact hrow.trans (sum_le_prod_add_one Finset.univ (fun j ↦ ((X i j).num.natAbs : ℚ))
      (fun j _ ↦ Nat.cast_nonneg _))
  have hQ_cast : (Q : ℚ) = ∏ i : Fin k, ∏ j : Fin k, ((X i j).den : ℚ) := by
    simp [Q, Nat.cast_prod]
  calc
    (X.det.num.natAbs : ℚ) ≤ (Q : ℚ) * |X.det| := hnum_le
    _ ≤ (Q : ℚ) * ∏ i : Fin k, ∏ j : Fin k, ((X i j).num.natAbs + 1 : ℚ) :=
      mul_le_mul_of_nonneg_left hdet_le (Nat.cast_nonneg _)
    _ = ∏ i : Fin k, ∏ j : Fin k, (((X i j).num.natAbs + 1 : ℕ) * (X i j).den : ℚ) := by
      rw [hQ_cast, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      push_cast
      ring

/-- Strict power-of-two upper bounds on `|X.det.num|` and `X.det.den` in terms of
`matrixBitSize X` for `1 ≤ k`. -/
theorem det_num_den_lt_two_pow {k : ℕ} (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin k) ℚ) :
    X.det.num.natAbs < 2 ^ matrixBitSize X ∧ X.det.den < 2 ^ matrixBitSize X := by
  obtain ⟨hdvd, hnum_le⟩ := det_num_den_bounds X
  have hQ_pos : 0 < ∏ i : Fin k, ∏ j : Fin k, (X i j).den :=
    finset_prod_pos_nat _ _ fun i _ ↦ finset_prod_pos_nat _ _ fun j _ ↦ (X i j).pos
  have hden_le_Q : X.det.den ≤ ∏ i : Fin k, ∏ j : Fin k, (X i j).den :=
    Nat.le_of_dvd hQ_pos hdvd
  have hQ_lt : ∏ i : Fin k, ∏ j : Fin k, (X i j).den < 2 ^ matrixBitSize X := by
    have hpow : 2 ^ matrixBitSize X = ∏ i : Fin k, ∏ j : Fin k, 2 ^ ratBitSize (X i j) := by
      simp [matrixBitSize, Finset.prod_pow_eq_pow_sum]
    rw [hpow]
    refine prod_lt_prod_of_pos_fin hk _ _
      (fun i ↦ finset_prod_pos_nat _ _ fun j _ ↦ (X i j).pos) fun i ↦
      prod_lt_prod_of_pos_fin hk _ _ (fun j ↦ (X i j).pos) fun j ↦ ?_
    calc
      (X i j).den < 2 ^ (X i j).den.size := Nat.lt_size_self _
      _ ≤ 2 ^ ((X i j).num.natAbs.size + (X i j).den.size) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
  have hnum_lt : X.det.num.natAbs < 2 ^ matrixBitSize X := by
    have hnat : X.det.num.natAbs ≤ ∏ i : Fin k, ∏ j : Fin k,
        ((X i j).num.natAbs + 1) * (X i j).den := by
      exact_mod_cast hnum_le
    have hpow : 2 ^ matrixBitSize X = ∏ i : Fin k, ∏ j : Fin k,
        2 ^ (X i j).num.natAbs.size * 2 ^ (X i j).den.size := by
      calc
        2 ^ matrixBitSize X = ∏ i : Fin k, ∏ j : Fin k, 2 ^ ratBitSize (X i j) := by
          simp [matrixBitSize, Finset.prod_pow_eq_pow_sum]
        _ = ∏ i : Fin k, ∏ j : Fin k, 2 ^ (X i j).num.natAbs.size * 2 ^ (X i j).den.size := by
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
          rw [ratBitSize, pow_add]
    refine lt_of_le_of_lt hnat ?_
    rw [hpow]
    refine prod_lt_prod_of_pos_fin hk _ _
      (fun i ↦ finset_prod_pos_nat _ _ fun j _ ↦ Nat.mul_pos (Nat.succ_pos _) (X i j).pos) fun i ↦
      prod_lt_prod_of_pos_fin hk _ _ (fun j ↦ Nat.mul_pos (Nat.succ_pos _) (X i j).pos) fun j ↦ ?_
    have h1 : (X i j).num.natAbs + 1 ≤ 2 ^ (X i j).num.natAbs.size := Nat.lt_size_self _
    have h2 : (X i j).den < 2 ^ (X i j).den.size := Nat.lt_size_self _
    exact Nat.mul_lt_mul_of_le_of_lt h1 h2 (Nat.two_pow_pos _)
  exact ⟨hnum_lt, lt_of_le_of_lt hden_le_Q hQ_lt⟩

/-- **Lemma 8 (Schrijver determinant bit-length bound, `main.tex` L982–984)**: if a rational
`k × k` matrix `X` (`k ≥ 1`) has binary bit-length at most `σ`, then `det(X)` has binary
bit-length at most `2 σ`. -/
theorem det_ratBitSize_le_two_mul {k : ℕ} (hk : 1 ≤ k) (X : Matrix (Fin k) (Fin k) ℚ)
    {σ : ℕ} (hσ : matrixBitSize X ≤ σ) :
    ratBitSize X.det ≤ 2 * σ := by
  obtain ⟨hnum, hden⟩ := det_num_den_lt_two_pow hk X
  have h1 : X.det.num.natAbs.size ≤ matrixBitSize X := Nat.size_le.mpr hnum
  have h2 : X.det.den.size ≤ matrixBitSize X := Nat.size_le.mpr hden
  unfold ratBitSize
  omega

/-- Magnitude bounds on any submatrix determinant of `M : Matrix (Fin d) (Fin d) ℚ` (`main.tex`
L987): with `σ = max 1 (matrixBitSize M)`, every `k × k` submatrix `X = M.submatrix f g`
(for injective `f, g`) satisfies `|det X| < 2^σ`, and if `det X ≠ 0` then `2^{-σ} < |det X|`. -/
theorem det_submatrix_abs_bounds {d k : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    {f g : Fin k → Fin d} (hf : Function.Injective f) (hg : Function.Injective g) :
    let σ := max 1 (matrixBitSize M)
    |(M.submatrix f g).det| < (2 : ℚ) ^ σ ∧
      ((M.submatrix f g).det ≠ 0 → (2 : ℚ) ^ (-(σ : ℤ)) < |(M.submatrix f g).det|) := by
  intro σ
  have hσ_pos : 1 ≤ σ := le_max_left 1 _
  by_cases hk : k = 0
  · subst hk
    have hdet1 : (M.submatrix f g).det = 1 := Matrix.det_isEmpty
    rw [hdet1, abs_one]
    have h2 : (1 : ℚ) < (2 : ℚ) ^ σ := one_lt_pow₀ (by norm_num) (by omega)
    refine ⟨h2, fun _ ↦ ?_⟩
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ h2
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    have hbits_le : matrixBitSize (M.submatrix f g) ≤ σ := by
      refine le_trans ?_ (le_max_right 1 _)
      unfold matrixBitSize
      have hrow : ∀ i : Fin k, ∑ j : Fin k, ratBitSize (M (f i) (g j)) ≤
          ∑ j : Fin d, ratBitSize (M (f i) j) := by
        intro i
        let embG : Fin k ↪ Fin d := ⟨g, hg⟩
        have h1 : ∑ j : Fin k, ratBitSize (M (f i) (g j)) =
            ∑ j ∈ Finset.univ.map embG, ratBitSize (M (f i) j) := by
          rw [Finset.sum_map]; rfl
        rw [h1]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
      let embF : Fin k ↪ Fin d := ⟨f, hf⟩
      have h2 : ∑ i : Fin k, ∑ j : Fin d, ratBitSize (M (f i) j) =
          ∑ i ∈ Finset.univ.map embF, ∑ j : Fin d, ratBitSize (M i j) := by
        rw [Finset.sum_map]; rfl
      rw [h2]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    obtain ⟨hnum, hden⟩ := det_num_den_lt_two_pow hk1 (M.submatrix f g)
    have hnum_σ : (M.submatrix f g).det.num.natAbs < 2 ^ σ :=
      lt_of_lt_of_le hnum (Nat.pow_le_pow_right (by omega) hbits_le)
    have hden_σ : (M.submatrix f g).det.den < 2 ^ σ :=
      lt_of_lt_of_le hden (Nat.pow_le_pow_right (by omega) hbits_le)
    set r := (M.submatrix f g).det
    refine ⟨?_, fun hne ↦ ?_⟩
    · rw [rat_abs_eq_natAbs_div_den r]
      have h1 : (1 : ℚ) ≤ (r.den : ℚ) := by exact_mod_cast r.pos
      have h2 : (r.num.natAbs : ℚ) < (2 : ℚ) ^ σ := by exact_mod_cast hnum_σ
      exact lt_of_le_of_lt (div_le_self (Nat.cast_nonneg _) h1) h2
    · rw [rat_abs_eq_natAbs_div_den r, zpow_neg, zpow_natCast]
      have hnum_pos : (1 : ℚ) ≤ (r.num.natAbs : ℚ) := by
        have hnz : r.num ≠ 0 := Rat.num_ne_zero.mpr hne
        have hpos : 1 ≤ r.num.natAbs := Int.natAbs_pos.mpr hnz
        exact_mod_cast hpos
      have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
      have hden_lt : (r.den : ℚ) < (2 : ℚ) ^ σ := by exact_mod_cast hden_σ
      have hinv : ((2 : ℚ) ^ σ)⁻¹ < ((r.den : ℚ))⁻¹ :=
        inv_strictAnti₀ hden_pos hden_lt
      calc
        ((2 : ℚ) ^ σ)⁻¹ < ((r.den : ℚ))⁻¹ := hinv
        _ = 1 / (r.den : ℚ) := by rw [one_div]
        _ ≤ (r.num.natAbs : ℚ) / (r.den : ℚ) :=
          div_le_div_of_nonneg_right hnum_pos hden_pos.le

end SchrijverBitBounds

section NondegVectorAndPV1ToPV3

/-- Explicit polynomial-bit-size non-degenerate vector `q_j = 2^{-4(j+1)σ}` (`main.tex` L989). -/
@[expose] def nondegVec (d σ : ℕ) : Fin d → ℚ :=
  fun j ↦ (2 : ℚ) ^ (-(4 * (j.val + 1) * σ : ℤ))

theorem nondegVec_apply (d σ : ℕ) (j : Fin d) :
    nondegVec d σ j = (2 : ℚ) ^ (-(4 * (j.val + 1) * σ : ℤ)) := rfl

/-- Determinant expansion along column `i`:
`det(A.updateCol i q) = ∑ j, det(A.updateCol i (e_j)) * q j`. -/
theorem det_updateCol_eq_sum_single {d : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin d) (Fin d) R) (i : Fin d) (q : Fin d → R) :
    (A.updateCol i q).det = ∑ j : Fin d, (A.updateCol i (Pi.single j 1)).det * q j := by
  have hsum : ∀ s : Finset (Fin d),
      (A.updateCol i (∑ j ∈ s, q j • Pi.single j (1 : R))).det =
        ∑ j ∈ s, (A.updateCol i (Pi.single j 1)).det * q j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.det_eq_zero_of_column_eq_zero i fun r ↦ by simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
        Finset.sum_insert ha, ih, mul_comm]
  have hq : q = ∑ j ∈ Finset.univ, q j • Pi.single j (1 : R) := by
    ext r
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hq]
  exact hsum Finset.univ

/-- Updating column `i` of `𝒞(α, M)` with `e_i` equals `𝒞(α.erase i, M)`. -/
theorem complementaryMatrix_updateCol_single_self {d : ℕ} {R : Type*} [Ring R]
    (α : Finset (Fin d)) (M : Matrix (Fin d) (Fin d) R) (i : Fin d) :
    (complementaryMatrix α M).updateCol i (Pi.single i 1) =
      complementaryMatrix (α.erase i) M := by
  ext r c
  by_cases hci : c = i
  · subst hci
    simp [complementaryMatrix_apply, Pi.single_apply]
  · simp [complementaryMatrix_apply, hci]

/-- Every cofactor `det((𝒞(α, M)).updateCol i (e_j))` is either `0` or equals `± det(M_{γ, β})`
for some square submatrix `M.submatrix f g` of `M`. -/
theorem abs_det_complementaryMatrix_updateCol_single {d : ℕ} (α : Finset (Fin d))
    (M : Matrix (Fin d) (Fin d) ℚ) (i j : Fin d) :
    ((complementaryMatrix α M).updateCol i (Pi.single j 1)).det = 0 ∨
      ∃ (k : ℕ) (f g : Fin k → Fin d), Function.Injective f ∧ Function.Injective g ∧
        |((complementaryMatrix α M).updateCol i (Pi.single j 1)).det| =
          |(M.submatrix f g).det| := by
  set β : Finset (Fin d) := α.erase i
  by_cases hjβ : j ∈ β
  · right
    set γ : Finset (Fin d) := insert i (β.erase j)
    have hi_notMem_β : i ∉ β := Finset.notMem_erase i α
    have hi_notMem_erase : i ∉ β.erase j := fun h ↦ hi_notMem_β (Finset.mem_of_mem_erase h)
    have hcard : γ.card = β.card := by
      rw [Finset.card_insert_of_notMem hi_notMem_erase, Finset.card_erase_add_one hjβ]
    let eβ : Fin β.card ≃ ↥β := (Fintype.equivFinOfCardEq (Fintype.card_coe β)).symm
    let eγ : Fin β.card ≃ ↥γ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨β.card, fun r ↦ (eγ r).1, fun c ↦ (eβ c).1,
      fun a b h ↦ eγ.injective (Subtype.ext h), fun a b h ↦ eβ.injective (Subtype.ext h), ?_⟩
    have hj_notMem_γ : j ∉ γ := by
      simp only [γ, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h ↦ hi_notMem_β (h ▸ hjβ), fun h _ ↦ h rfl⟩
    let hcompl : ↥βᶜ ≃ ↥γᶜ :=
      { toFun := fun c ↦
          if hci : c.1 = i then ⟨j, Finset.mem_compl.mpr hj_notMem_γ⟩
          else ⟨c.1, Finset.mem_compl.mpr (by
            simp only [γ, Finset.mem_insert, Finset.mem_erase, not_or]
            exact ⟨hci, fun h ↦ (Finset.mem_compl.mp c.2) h.2⟩)⟩
        invFun := fun r ↦
          if hrj : r.1 = j then ⟨i, Finset.mem_compl.mpr hi_notMem_β⟩
          else ⟨r.1, Finset.mem_compl.mpr (by
            intro hrβ
            have hrγ : r.1 ∈ γ :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hrj, hrβ⟩)
            exact (Finset.mem_compl.mp r.2) hrγ)⟩
        left_inv := fun c ↦ by
          by_cases hci : c.1 = i
          · ext; simp [hci]
          · have hcj : c.1 ≠ j := fun h ↦ (Finset.mem_compl.mp c.2) (h ▸ hjβ)
            ext; simp [hci, hcj]
        right_inv := fun r ↦ by
          by_cases hrj : r.1 = j
          · ext; simp [hrj]
          · have hri : r.1 ≠ i := fun h ↦ (Finset.mem_compl.mp r.2) (h ▸ Finset.mem_insert_self _ _)
            ext; simp [hrj, hri] }
    let erow : Fin β.card ⊕ ↥βᶜ ≃ Fin d :=
      (Equiv.sumCongr eγ hcompl).trans
        ((Equiv.sumCongr (Equiv.refl ↥γ)
          (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl)).trans
          (Equiv.sumCompl (· ∈ γ)))
    let ecol : Fin β.card ⊕ ↥βᶜ ≃ Fin d :=
      (Equiv.sumCongr eβ (Equiv.refl ↥βᶜ)).trans
        ((Equiv.sumCongr (Equiv.refl ↥β)
          (Equiv.subtypeEquivRight fun x ↦ Finset.mem_compl)).trans
          (Equiv.sumCompl (· ∈ β)))
    let B := (complementaryMatrix α M).updateCol i (Pi.single j 1)
    have hsub : B.submatrix erow ecol =
        Matrix.fromBlocks (-M.submatrix (fun r ↦ (eγ r).1) (fun c ↦ (eβ c).1)) 0
          (Matrix.of fun (r : ↥βᶜ) (c : Fin β.card) ↦ -M (hcompl r).1 (eβ c).1) 1 := by
      ext r c
      cases r with
      | inl r =>
        cases c with
        | inl c =>
          have hcα : (eβ c).1 ∈ α := Finset.mem_of_mem_erase (eβ c).2
          have hci : (eβ c).1 ≠ i := (Finset.mem_erase.mp (eβ c).2).1
          simp [B, erow, ecol, hci, complementaryMatrix_apply, hcα]
        | inr c =>
          by_cases hci : c.1 = i
          · have hne : (eγ r).1 ≠ j := fun h ↦ hj_notMem_γ (h ▸ (eγ r).2)
            simp [B, erow, ecol, hci, hne]
          · have hc_not_α : c.1 ∉ α := fun hα ↦
              (Finset.mem_compl.mp c.2) (Finset.mem_erase.mpr ⟨hci, hα⟩)
            have hne : (eγ r).1 ≠ c.1 := by
              intro heq
              have hcγ : c.1 ∈ γ := heq ▸ (eγ r).2
              simp only [γ, Finset.mem_insert, Finset.mem_erase] at hcγ
              rcases hcγ with hci' | ⟨_, hcβ⟩
              · exact hci hci'
              · exact (Finset.mem_compl.mp c.2) hcβ
            simp [B, erow, ecol, hci, complementaryMatrix_apply, hc_not_α, hne]
      | inr r =>
        cases c with
        | inl c =>
          have hcα : (eβ c).1 ∈ α := Finset.mem_of_mem_erase (eβ c).2
          have hci : (eβ c).1 ≠ i := (Finset.mem_erase.mp (eβ c).2).1
          simp [B, erow, ecol, hci, complementaryMatrix_apply, hcα]
        | inr c =>
          by_cases hci : c.1 = i
          · by_cases hrc : r = c
            · have hc_val : (hcompl c).1 = j := by simp [hcompl, hci]
              simp [B, erow, ecol, hci, hrc, hc_val]
            · have hri : r.1 ≠ i := fun h ↦ hrc (Subtype.ext (h.trans hci.symm))
              have hr_val : (hcompl r).1 = r.1 := by simp [hcompl, hri]
              have hrj : r.1 ≠ j := fun h ↦ (Finset.mem_compl.mp r.2) (h ▸ hjβ)
              simp [B, erow, ecol, hci, hr_val, hrj, hrc]
          · have hc_not_α : c.1 ∉ α := fun hα ↦
              (Finset.mem_compl.mp c.2) (Finset.mem_erase.mpr ⟨hci, hα⟩)
            by_cases hrc : r = c
            · have hc_val : (hcompl c).1 = c.1 := by simp [hcompl, hci]
              simp [B, erow, ecol, hci, complementaryMatrix_apply, hc_not_α, hrc, hc_val]
            · have hne_val : (hcompl r).1 ≠ c.1 := by
                by_cases hri : r.1 = i
                · have hr_val : (hcompl r).1 = j := by simp [hcompl, hri]
                  rw [hr_val]
                  exact fun h ↦ (Finset.mem_compl.mp c.2) (h ▸ hjβ)
                · have hr_val : (hcompl r).1 = r.1 := by simp [hcompl, hri]
                  rw [hr_val]
                  exact fun h ↦ hrc (Subtype.ext h)
              simp [B, erow, ecol, hci, complementaryMatrix_apply, hc_not_α, hne_val, hrc]
    have hdet_sub : (B.submatrix erow ecol).det =
        (-1 : ℚ) ^ β.card * (M.submatrix (fun r ↦ (eγ r).1) (fun c ↦ (eβ c).1)).det := by
      rw [hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, Matrix.det_neg,
        Fintype.card_fin]
    have hdet_eq : |(B.submatrix erow ecol).det| = |B.det| := by
      let σ : Equiv.Perm (Fin d) := ecol.symm.trans erow
      have h1 : B.submatrix erow ecol = (B.submatrix σ id).submatrix ecol ecol := by
        ext r c; simp [σ]
      rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_permute, abs_mul]
      have hsign : |(Equiv.Perm.sign σ : ℚ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      rw [hsign, one_mul]
    rw [← hdet_eq, hdet_sub, abs_mul]
    have hpow : |(-1 : ℚ) ^ β.card| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hpow, one_mul]
  · by_cases hji : j = i
    · subst hji
      right
      rw [complementaryMatrix_updateCol_single_self, det_complementaryMatrix]
      let e : Fin β.card ≃ ↥β := (Fintype.equivFinOfCardEq (Fintype.card_coe β)).symm
      refine ⟨β.card, fun r ↦ (e r).1, fun c ↦ (e c).1,
        fun a b h ↦ e.injective (Subtype.ext h), fun a b h ↦ e.injective (Subtype.ext h), ?_⟩
      rw [abs_mul]
      have hpow : |(-1 : ℚ) ^ β.card| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
      rw [hpow, one_mul, Matrix.principalMinor_def]
      have hmat : M.submatrix (fun r ↦ (e r).1) (fun c ↦ (e c).1) =
          (M.submatrix (Subtype.val : ↥β → Fin d) Subtype.val).submatrix e e := rfl
      rw [hmat, Matrix.det_submatrix_equiv_self]
    · left
      have hj_not_α : j ∉ α := fun hα ↦ hjβ (Finset.mem_erase.mpr ⟨hji, hα⟩)
      apply Matrix.det_zero_of_column_eq hji
      intro r
      simp [complementaryMatrix_apply, hji, hj_not_α, Pi.single_apply]

/-- Geometric-tail lemma: for `σ ≥ 1`, `c : Fin d → ℚ` with `∃ i, c i ≠ 0` and
`∀ j, c j = 0 ∨ (2^{-σ} < |c j| ∧ |c j| < 2^σ)`, we have `∑ j, c j * nondegVec d σ j ≠ 0`
(`main.tex` L997–1004). -/
theorem sum_mul_nondegVec_ne_zero {d σ : ℕ} (hσ : 1 ≤ σ) (c : Fin d → ℚ)
    (hne : ∃ i : Fin d, c i ≠ 0)
    (hb : ∀ j : Fin d, c j = 0 ∨ ((2 : ℚ) ^ (-(σ : ℤ)) < |c j| ∧ |c j| < (2 : ℚ) ^ σ)) :
    ∑ j : Fin d, c j * nondegVec d σ j ≠ 0 := by
  classical
  let nz : Finset (Fin d) := Finset.univ.filter fun j ↦ c j ≠ 0
  have hnz_ne : nz.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let jstar : Fin d := nz.min' hnz_ne
  have hjstar_nz : c jstar ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem nz hnz_ne)).2
  have hjstar_min : ∀ j : Fin d, c j ≠ 0 → jstar ≤ j := fun j hj ↦
    Finset.min'_le nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hsplit : ∑ j : Fin d, c j * nondegVec d σ j =
      c jstar * nondegVec d σ jstar +
        ∑ j ∈ Finset.univ.filter (fun j ↦ jstar < j), c j * nondegVec d σ j := by
    have hzero_lt : ∀ j : Fin d, j < jstar → c j * nondegVec d σ j = 0 := by
      intro j hj
      by_contra h
      have hcj : c j ≠ 0 := left_ne_zero_of_mul h
      exact not_lt.mpr (hjstar_min j hcj) hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jstar)]
    congr 1
    symm
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · exact Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hj).2, Finset.mem_univ j⟩
    · have hne_j : j ≠ jstar := (Finset.mem_erase.mp hj).1
      have hnot_gt : ¬ jstar < j := by simpa using hnot
      exact hzero_lt j (lt_of_le_of_ne (not_lt.mp hnot_gt) hne_j)
  have hlead_pos : (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 1) * σ : ℤ)) <
      |c jstar * nondegVec d σ jstar| := by
    have hcb := (hb jstar).resolve_left hjstar_nz
    have hqpos : 0 < nondegVec d σ jstar := zpow_pos (by norm_num : (0 : ℚ) < 2) _
    rw [abs_mul, abs_of_pos hqpos]
    have hpow : (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 1) * σ : ℤ)) =
        (2 : ℚ) ^ (-(σ : ℤ)) * nondegVec d σ jstar := by
      unfold nondegVec
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      congr 1
      ring
    rw [hpow]
    exact mul_lt_mul_of_pos_right hcb.1 hqpos
  have htail_le : |∑ j ∈ Finset.univ.filter (fun j ↦ jstar < j), c j * nondegVec d σ j| ≤
      (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 1) * σ : ℤ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.univ.filter (fun j ↦ jstar < j),
        |c j * nondegVec d σ j| ≤
          (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 3) * σ : ℤ)) *
            ((1 / 2 : ℚ) ^ (j.val - (jstar.val + 1))) := by
      intro j hj
      have hj_gt : jstar.val + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
      have hqpos : 0 < nondegVec d σ j := zpow_pos (by norm_num : (0 : ℚ) < 2) _
      rw [abs_mul, abs_of_pos hqpos]
      have hcj_le : |c j| ≤ (2 : ℚ) ^ σ := by
        rcases hb j with h0 | ⟨_, hlt⟩
        · rw [h0, abs_zero]; positivity
        · exact hlt.le
      have hstep : |c j| * nondegVec d σ j ≤
          (2 : ℚ) ^ (σ : ℤ) * (2 : ℚ) ^ (-(4 * (j.val + 1) * σ : ℤ)) := by
        unfold nondegVec
        exact mul_le_mul_of_nonneg_right (by simpa using hcj_le)
          (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)
      refine hstep.trans ?_
      rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hhalf : ((1 / 2 : ℚ) ^ (j.val - (jstar.val + 1))) =
          (2 : ℚ) ^ (-((j.val - (jstar.val + 1) : ℕ) : ℤ)) := by
        rw [one_div, inv_pow, zpow_neg, zpow_natCast]
      rw [hhalf, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      refine zpow_le_zpow_right₀ (by norm_num) ?_
      have hsub : ((j.val - (jstar.val + 1) : ℕ) : ℤ) = (j.val : ℤ) - (jstar.val + 1 : ℤ) := by
        omega
      rw [hsub]
      have hσz : (1 : ℤ) ≤ (σ : ℤ) := by exact_mod_cast hσ
      have hdiff : (0 : ℤ) ≤ (j.val : ℤ) - (jstar.val + 1 : ℤ) := by omega
      nlinarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hgeom : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ jstar < j),
        (1 / 2 : ℚ) ^ (j.val - (jstar.val + 1)) ≤ 2 := by
      let f : Fin d → ℕ := fun j ↦ j.val - (jstar.val + 1)
      have hinj : Set.InjOn f ↑(Finset.univ.filter fun j : Fin d ↦ jstar < j) := by
        intro a ha b hb hab
        have ha' : jstar.val < a.val := (Finset.mem_filter.mp ha).2
        have hb' : jstar.val < b.val := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by dsimp [f] at hab; omega)
      have hsum_img : ∑ j ∈ Finset.univ.filter (fun j : Fin d ↦ jstar < j),
          (1 / 2 : ℚ) ^ f j = ∑ m ∈ (Finset.univ.filter fun j : Fin d ↦ jstar < j).image f,
            (1 / 2 : ℚ) ^ m := (Finset.sum_image hinj).symm
      rw [hsum_img]
      have hsub : (Finset.univ.filter fun j : Fin d ↦ jstar < j).image f ⊆ Finset.range d := by
        intro m hm
        rw [Finset.mem_image] at hm
        obtain ⟨j, _, rfl⟩ := hm
        exact Finset.mem_range.mpr (by dsimp [f]; omega)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans ?_
      have hgeom_sum :
          ∀ m : ℕ, ∑ k ∈ Finset.range m, (1 / 2 : ℚ) ^ k = 2 - 2 * (1 / 2 : ℚ) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ihm =>
          rw [Finset.sum_range_succ, ihm, pow_succ]
          ring
      rw [hgeom_sum d]
      have hnn : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ d := by positivity
      linarith
    calc
      (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 3) * σ : ℤ)) *
          ∑ j ∈ Finset.univ.filter (fun j ↦ jstar < j), (1 / 2 : ℚ) ^ (j.val - (jstar.val + 1))
        ≤ (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 3) * σ : ℤ)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom (zpow_nonneg (by norm_num : (0 : ℚ) ≤ 2) _)
      _ = (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 3) * σ : ℤ) + 1) := by
          rw [zpow_add_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
      _ ≤ (2 : ℚ) ^ (-((4 * (jstar.val + 1) + 1) * σ : ℤ)) := by
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          have hσz : (1 : ℤ) ≤ (σ : ℤ) := by exact_mod_cast hσ
          nlinarith
  intro hzero
  rw [hsplit] at hzero
  have heq : c jstar * nondegVec d σ jstar =
      -(∑ j ∈ Finset.univ.filter (fun j ↦ jstar < j), c j * nondegVec d σ j) :=
    eq_neg_of_add_eq_zero_left hzero
  have habs_eq : |c jstar * nondegVec d σ jstar| =
      |∑ j ∈ Finset.univ.filter (fun j ↦ jstar < j), c j * nondegVec d σ j| := by
    rw [heq, abs_neg]
  linarith

/-- For any rational matrix `M`, subset `α`, and index `i` such that `det(M|_α) ≠ 0` and
`det(M|_{α \ {i}}) ≠ 0`, the explicit vector `q = nondegVec d (max 1 (matrixBitSize M))`
satisfies `(𝒞(α, M)⁻¹ *ᵥ q)_i ≠ 0` (`main.tex` L989–1005). -/
theorem complementaryMatrix_inv_mulVec_nondegVec_ne_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℚ) (α : Finset (Fin d)) (i : Fin d)
    (hα : M.principalMinor α ≠ 0) (hαi : M.principalMinor (α.erase i) ≠ 0) :
    ((complementaryMatrix α M)⁻¹ *ᵥ nondegVec d (max 1 (matrixBitSize M))) i ≠ 0 := by
  have hCα : (complementaryMatrix α M).det ≠ 0 := by
    rw [det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hα
  rw [inv_mulVec_apply_eq_det_updateCol_div hCα, det_updateCol_eq_sum_single]
  refine div_ne_zero ?_ hCα
  refine sum_mul_nondegVec_ne_zero (le_max_left 1 _)
    (fun j ↦ ((complementaryMatrix α M).updateCol i (Pi.single j 1)).det) ?_ ?_
  · refine ⟨i, ?_⟩
    rw [complementaryMatrix_updateCol_single_self, det_complementaryMatrix]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hαi
  · intro j
    rcases abs_det_complementaryMatrix_updateCol_single α M i j with h0 | ⟨k, f, g, hf, hg, habs⟩
    · exact Or.inl h0
    · by_cases hcj : ((complementaryMatrix α M).updateCol i (Pi.single j 1)).det = 0
      · exact Or.inl hcj
      · right
        have hsub_ne : (M.submatrix f g).det ≠ 0 := by
          intro h0
          rw [h0, abs_zero] at habs
          exact hcj (abs_eq_zero.mp habs)
        obtain ⟨hlt, hgt⟩ := det_submatrix_abs_bounds M hf hg
        rw [habs]
        exact ⟨hgt hsub_ne, hlt⟩

/-- If `M : Matrix (Fin d) (Fin d) ℚ` is non-degenerate, then
`nondegVec d (max 1 (matrixBitSize M))` is globally non-degenerate for `M`
(`main.tex` L989–1005). -/
theorem isNondegenerateVector_nondegVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ)
    (hM : IsNondegenerateMatrix M) :
    IsNondegenerateVector M (nondegVec d (max 1 (matrixBitSize M))) :=
  fun α i ↦ complementaryMatrix_inv_mulVec_nondegVec_ne_zero M α i (hM α) (hM (α.erase i))

/-- **Theorem 3 (`(PV1) → (PV3)`, `main.tex` L913–1005)**: given a `(PV1)` witness `α` for a
rational matrix `M`, produces a valid `(PV3)` witness (either a singular `𝒞(α', M)` or
`(nondegVec d σ, α', α'.erase i)` satisfying the USO violation and non-degeneracy on `α' ∆ β`,
and global non-degeneracy whenever `M` is non-degenerate). -/
theorem exists_pv3_of_pv1 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℚ) {α : Finset (Fin d)}
    (hα : IsPV1 M α) :
    ∃ w, IsPV3 M w ∧
      (∀ q α' β', w = Sum.inr (q, α', β') →
        IsNondegenerateMatrix M → IsNondegenerateVector M q) := by
  obtain ⟨α', _, hcase⟩ := exists_minimal_nonpos_minor M hα
  rcases hcase with hzero | ⟨hlt, i, hi, hpos⟩
  · refine ⟨Sum.inl α', ?_, fun _ _ _ h _ ↦ nomatch h⟩
    rw [isPV3_inl_iff, det_complementaryMatrix, hzero, mul_zero]
  · set σ := max 1 (matrixBitSize M)
    set q := nondegVec d σ
    set β := α'.erase i
    have hsd : symmDiff α' {i} = β := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [β, Finset.mem_symmDiff, hi]
      · simp [β, Finset.mem_symmDiff, hji]
    have hsd_ab : symmDiff α' β = {i} := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [β, Finset.mem_symmDiff, hi]
      · simp [β, Finset.mem_symmDiff, hji]
    have hne : α' ≠ β := fun h ↦ by
      have hiβ : i ∈ β := h ▸ hi
      exact (Finset.notMem_erase i α') hiβ
    have hCα' : (complementaryMatrix α' M).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_lt hlt)
    have hCβ : (complementaryMatrix β M).det ≠ 0 := by
      rw [det_complementaryMatrix]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (ne_of_gt hpos)
    refine ⟨Sum.inr (q, α', β), ⟨hne, hCα', hCβ, ?_, ?_⟩, ?_⟩
    · intro j hj
      rw [hsd_ab, Finset.mem_singleton] at hj
      subst hj
      have hβ_erase : β.erase j = β := Finset.erase_eq_of_notMem (Finset.notMem_erase j α')
      exact ⟨complementaryMatrix_inv_mulVec_nondegVec_ne_zero M α' j (ne_of_lt hlt) (ne_of_gt hpos),
        complementaryMatrix_inv_mulVec_nondegVec_ne_zero M β j (ne_of_gt hpos)
          (hβ_erase.symm ▸ ne_of_gt hpos)⟩
    · intro j hj
      rw [hsd_ab, Finset.mem_singleton] at hj
      subst hj
      rw [← hsd]
      exact adjacent_outmap_eq_of_det_neg_pos hlt (hsd.symm ▸ hpos) q
    · intro q' _ _ heq hnd
      cases heq
      exact isNondegenerateVector_nondegVec M hnd

end NondegVectorAndPV1ToPV3

end Papers.arxiv_2110_05644
