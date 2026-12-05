module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Fadis, B. Hebri, S. Khelifa,
   "Identification of a reversible catenary system by the measure of one compartment",
   arXiv:2112.06268, https://arxiv.org/abs/2112.06268. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2112_06268.Identification

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Existence, Intended-Domain Witnesses, and Proof-Step Discrepancy

This module proves from scratch (under standard Lean axioms) the spectral and modal-existence
properties stated in Section 2.1 of `arXiv:2112.06268` for every physical positive open
reversible catenary compartmental matrix (`IsOpenPositiveCatenary`), establishes non-vacuity on
concrete intended-domain systems for all $n > 3$ (including $n = 4$ and $n = 5$), and provides a
compiling counterexample to a denominator typo in the proof of :

1. **Spectral existence for positive open catenary systems**
   (`open_positive_catenary_spectral_existence`): positive diagonal symmetrization turns $k$ into
   a real symmetric tridiagonal matrix $S = D k D^{-1}$ whose quadratic form satisfies an explicit
   negative sum-of-squares identity. Consequently, every positive open catenary matrix has $n$
   pairwise distinct strictly negative real eigenvalues and admits an exact modal ODE solution
   satisfying `(S1)`, `(2.1)`, and `(2.2)` for any primary bolus dose $a \in \mathbb{R}$.
2. **Concrete intended-domain family** (`standardCatenaryMatrix`,
   `isOpenPositiveCatenary_standardCatenaryMatrix`): uniform open positive reversible catenary
   matrices for arbitrary $n > 3$ and positive rates $f, b, e > 0$, witnessing joint
   satisfiability of all theorem hypotheses for both $n = 4$ and $n = 5$.
3. **Proof-step denominator counterexample** (`erratum_th1_proof_denom_counterexample`): on the
   concrete $n = 4$ positive open reversible catenary system `standardCatenaryMatrix 4 2 1 1`
   with $a = 1$, demonstrates that $\Delta_3^2 = 4 \ne 2 = a k_{12}$ and that omitting the final
   factor $k_{23}$ from the denominator of the displayed formula at line 524 of
   `main.tex` yields $2 \ne 1 = k_{32}$.

## Main declarations

* `Papers.arxiv_2112_06268.open_positive_catenary_spectral_existence`
* `Papers.arxiv_2112_06268.open_positive_catenary_identifiable`
* `Papers.arxiv_2112_06268.standardCatenaryMatrix`
* `Papers.arxiv_2112_06268.isOpenPositiveCatenary_standardCatenaryMatrix`
* `Papers.arxiv_2112_06268.erratum_th1_proof_denom_counterexample`

## Source correspondence

* Section 2.1 of `arXiv:2112.06268` (`main.tex`, lines 123–128):
  real, strictly negative, pairwise distinct eigenvalues and modal solution existence for open
  reversible catenary matrices (`open_positive_catenary_spectral_existence`).
* Section 3.2 of `arXiv:2112.06268` (`main.tex`, line 524):
  proof-step denominator counterexample (`erratum_th1_proof_denom_counterexample`).

## Formalization Notes

Documents and verifies on a genuine $n = 4$ positive open reversible catenary system that the
expanded denominator on line 524 of `main.tex` omits the final
factor $k_{j(j+1)}$; see `README.md#formalization-notes`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_06268

/-! ### 1. Positive Diagonal Symmetrization and Spectral Existence -/

private noncomputable def symWeightNat {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
    if hm : m + 1 < n then
      symWeightNat k m *
        Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩ / k ⟨m + 1, hm⟩ ⟨m, by omega⟩)
    else
      1

private lemma symWeightNat_pos {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) : ∀ m : ℕ, 0 < symWeightNat k m
  | 0 => zero_lt_one
  | m + 1 => by
    dsimp only [symWeightNat]
    split_ifs with hm
    · exact mul_pos (symWeightNat_pos h m)
        (Real.sqrt_pos.mpr (div_pos (h.forward_pos ⟨m, by omega⟩ hm)
          (h.backward_pos ⟨m, by omega⟩ hm)))
    · exact zero_lt_one

private lemma symWeightNat_step {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ)
    {m : ℕ} (hm : m + 1 < n) :
    symWeightNat k (m + 1) =
      symWeightNat k m *
        Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩ / k ⟨m + 1, hm⟩ ⟨m, by omega⟩) := by
  simp only [symWeightNat, hm, ↓reduceDIte]

private noncomputable def symMatrix {n : ℕ} (k : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ symWeightNat k i.val * k i j / symWeightNat k j.val

private lemma symMatrix_diag {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (i : Fin n) :
    symMatrix k i i = k i i := by
  have hd : symWeightNat k i.val ≠ 0 := (symWeightNat_pos h i.val).ne'
  simp only [symMatrix, Matrix.of_apply]
  field_simp [hd]

private lemma symMatrix_fwd {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) {m : ℕ} (hm : m + 1 < n) :
    symMatrix k ⟨m, by omega⟩ ⟨m + 1, hm⟩ =
      Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩ * k ⟨m + 1, hm⟩ ⟨m, by omega⟩) := by
  have hd : symWeightNat k m ≠ 0 := (symWeightNat_pos h m).ne'
  have hp : 0 < k ⟨m, by omega⟩ ⟨m + 1, hm⟩ := h.forward_pos ⟨m, by omega⟩ hm
  have hq : 0 < k ⟨m + 1, hm⟩ ⟨m, by omega⟩ := h.backward_pos ⟨m, by omega⟩ hm
  simp only [symMatrix, Matrix.of_apply, symWeightNat_step k hm]
  rw [Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
  have hsp : Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩) ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt (k ⟨m + 1, hm⟩ ⟨m, by omega⟩) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hsqp : Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩) ^ 2 = k ⟨m, by omega⟩ ⟨m + 1, hm⟩ :=
    Real.sq_sqrt hp.le
  field_simp [hd, hsp, hsq]
  linarith [hsqp]

private lemma symMatrix_bwd {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) {m : ℕ} (hm : m + 1 < n) :
    symMatrix k ⟨m + 1, hm⟩ ⟨m, by omega⟩ =
      Real.sqrt (k ⟨m, by omega⟩ ⟨m + 1, hm⟩ * k ⟨m + 1, hm⟩ ⟨m, by omega⟩) := by
  have hd : symWeightNat k m ≠ 0 := (symWeightNat_pos h m).ne'
  have hp : 0 < k ⟨m, by omega⟩ ⟨m + 1, hm⟩ := h.forward_pos ⟨m, by omega⟩ hm
  have hq : 0 < k ⟨m + 1, hm⟩ ⟨m, by omega⟩ := h.backward_pos ⟨m, by omega⟩ hm
  simp only [symMatrix, Matrix.of_apply, symWeightNat_step k hm]
  rw [Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
  have hsq : Real.sqrt (k ⟨m + 1, hm⟩ ⟨m, by omega⟩) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hsqq : Real.sqrt (k ⟨m + 1, hm⟩ ⟨m, by omega⟩) ^ 2 = k ⟨m + 1, hm⟩ ⟨m, by omega⟩ :=
    Real.sq_sqrt hq.le
  field_simp [hd, hsq]
  linarith [hsqq]

private lemma symMatrix_tridiag {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (i j : Fin n)
    (hij : 2 ≤ Int.natAbs ((i : ℤ) - j)) : symMatrix k i j = 0 := by
  simp only [symMatrix, Matrix.of_apply, h.tridiag i j hij, mul_zero, zero_div]

private lemma symMatrix_isHermitian {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) : (symMatrix k).IsHermitian := by
  ext ⟨iv, hiv⟩ ⟨jv, hjv⟩
  simp only [Matrix.conjTranspose_apply, star_trivial]
  by_cases hij : iv = jv
  · subst hij; rfl
  · by_cases hfwd : iv + 1 = jv
    · subst hfwd
      rw [symMatrix_bwd h hjv, symMatrix_fwd h hjv]
    · by_cases hbwd : jv + 1 = iv
      · subst hbwd
        rw [symMatrix_fwd h hiv, symMatrix_bwd h hiv]
      · have h2a : 2 ≤ Int.natAbs ((jv : ℤ) - (iv : ℤ)) := by omega
        have h2b : 2 ≤ Int.natAbs ((iv : ℤ) - (jv : ℤ)) := by omega
        rw [symMatrix_tridiag h ⟨jv, hjv⟩ ⟨iv, hiv⟩ h2a,
          symMatrix_tridiag h ⟨iv, hiv⟩ ⟨jv, hjv⟩ h2b]

private lemma symMatrix_symm {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (i j : Fin n) :
    symMatrix k i j = symMatrix k j i := by
  have h1 := congrFun (congrFun (symMatrix_isHermitian h).eq j) i
  simpa only [Matrix.conjTranspose_apply, star_trivial] using h1

private lemma symMatrix_mulVec_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (v : Fin n → ℝ) :
    (symMatrix k *ᵥ v) ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ =
      symMatrix k ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ *
          v ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ +
        symMatrix k ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ ⟨1, by have := h.three_lt; omega⟩ *
          v ⟨1, by have := h.three_lt; omega⟩ := by
  have hn := h.three_lt
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  change ∑ j : Fin n, symMatrix k i0 j * v j = symMatrix k i0 i0 * v i0 + symMatrix k i0 i1 * v i1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ i1⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1, symMatrix k i0 j * v j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
    have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h2 : 2 ≤ Int.natAbs ((i0 : ℤ) - (j : ℤ)) := by
      have h0v : j.val ≠ 0 := fun he ↦ hj0 (Fin.ext he)
      have h1v : j.val ≠ 1 := fun he ↦ hj1 (Fin.ext he)
      dsimp [i0]; omega
    rw [symMatrix_tridiag h i0 j h2, zero_mul]
  rw [hrest, add_zero]

private lemma symMatrix_mulVec_mid {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (i : Fin n) (hi0 : 0 < i.val) (hi1 : i.val + 1 < n)
    (v : Fin n → ℝ) :
    (symMatrix k *ᵥ v) i =
      symMatrix k i ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1, by omega⟩ +
        symMatrix k i i * v i +
        symMatrix k i ⟨i.val + 1, hi1⟩ * v ⟨i.val + 1, hi1⟩ := by
  let jm : Fin n := ⟨i.val - 1, by omega⟩
  let jp : Fin n := ⟨i.val + 1, hi1⟩
  have hm_ne : jm ≠ i := by simp [jm, Fin.ext_iff]; omega
  have hp_ne : jp ≠ i := by simp [jp, Fin.ext_iff]
  have hp_nem : jp ≠ jm := by simp [jp, jm, Fin.ext_iff]; omega
  change ∑ j : Fin n, symMatrix k i j * v j =
    symMatrix k i jm * v jm + symMatrix k i i * v i + symMatrix k i jp * v jp
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jm),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm_ne.symm, Finset.mem_univ i⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hp_ne, Finset.mem_erase.mpr ⟨hp_nem, Finset.mem_univ jp⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase jm).erase i).erase jp, symMatrix k i j * v j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjp : j ≠ jp := (Finset.mem_erase.mp hj).1
    have hji : j ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjm : j ≠ jm :=
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
    have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
      have hmv : j.val ≠ i.val - 1 := fun he ↦ hjm (Fin.ext he)
      have hiv : j.val ≠ i.val := fun he ↦ hji (Fin.ext he)
      have hpv : j.val ≠ i.val + 1 := fun he ↦ hjp (Fin.ext he)
      omega
    rw [symMatrix_tridiag h i j h2, zero_mul]
  rw [hrest, add_zero]; ring

private lemma symMatrix_mulVec_last {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (v : Fin n → ℝ) :
    (symMatrix k *ᵥ v) ⟨n - 1, by have := h.three_lt; omega⟩ =
      symMatrix k ⟨n - 1, by have := h.three_lt; omega⟩ ⟨n - 2, by have := h.three_lt; omega⟩ *
          v ⟨n - 2, by have := h.three_lt; omega⟩ +
        symMatrix k ⟨n - 1, by have := h.three_lt; omega⟩ ⟨n - 1, by have := h.three_lt; omega⟩ *
          v ⟨n - 1, by have := h.three_lt; omega⟩ := by
  have hn := h.three_lt
  let il : Fin n := ⟨n - 1, by omega⟩
  let im : Fin n := ⟨n - 2, by omega⟩
  have hml : im ≠ il := by simp [im, il, Fin.ext_iff]; omega
  change ∑ j : Fin n, symMatrix k il j * v j =
    symMatrix k il im * v im + symMatrix k il il * v il
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hml.symm, Finset.mem_univ il⟩)]
  have hrest : ∑ j ∈ (Finset.univ.erase im).erase il, symMatrix k il j * v j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjl : j ≠ il := (Finset.mem_erase.mp hj).1
    have hjm : j ≠ im := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have h2 : 2 ≤ Int.natAbs ((il : ℤ) - (j : ℤ)) := by
      have hlv : j.val ≠ n - 1 := fun he ↦ hjl (Fin.ext he)
      have hmv : j.val ≠ n - 2 := fun he ↦ hjm (Fin.ext he)
      have hj_lt : j.val < n := j.isLt
      dsimp [il]; omega
    rw [symMatrix_tridiag h il j h2, zero_mul]
  rw [hrest, add_zero]

private lemma sum_fin_if_lt_pred {n : ℕ} (hn : 1 ≤ n) (f : Fin (n - 1) → ℝ) :
    (∑ i : Fin n, if hi : i.val < n - 1 then f ⟨i.val, hi⟩ else 0) =
      ∑ m : Fin (n - 1), f m := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
      lt_self_iff_false, add_zero]
    rfl

private lemma sum_fin_if_pos {n : ℕ} (hn : 1 ≤ n) (f : Fin (n - 1) → ℝ) :
    (∑ i : Fin n, if hi : 0 < i.val then f ⟨i.val - 1, by omega⟩ else 0) =
      ∑ m : Fin (n - 1), f m := by
  cases n with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, Fin.val_succ, Nat.zero_lt_succ,
      Nat.add_sub_cancel, Fin.eta, zero_add]
    rfl

private lemma symMatrix_quad_form {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) (v : Fin n → ℝ) :
    v ⬝ᵥ (symMatrix k *ᵥ v) =
      -(k1e * v ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ ^ 2 +
        ∑ m : Fin (n - 1),
          (Real.sqrt (k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) * v ⟨m.val, by omega⟩ -
            Real.sqrt (k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) *
              v ⟨m.val + 1, by omega⟩) ^ 2) := by
  have hn := h.three_lt
  have hsq_expand :
      ∑ m : Fin (n - 1),
        (Real.sqrt (k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) * v ⟨m.val, by omega⟩ -
          Real.sqrt (k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) *
            v ⟨m.val + 1, by omega⟩) ^ 2 =
      (∑ m : Fin (n - 1), k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ * v ⟨m.val, by omega⟩ ^ 2) +
      (∑ m : Fin (n - 1),
        k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ ^ 2) -
      2 * ∑ m : Fin (n - 1),
        symMatrix k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ *
          v ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hp : 0 < k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ :=
      h.forward_pos ⟨m.val, by omega⟩ (by simp; omega)
    have hq : 0 < k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ :=
      h.backward_pos ⟨m.val, by omega⟩ (by simp; omega)
    rw [symMatrix_fwd h (by omega), Real.sqrt_mul hp.le]
    have hsp := Real.sq_sqrt hp.le
    have hsq := Real.sq_sqrt hq.le
    nlinarith [hsp, hsq]
  have hdiag_entry : ∀ i : Fin n, k i i * v i ^ 2 =
      -(if i.val = 0 then k1e * v ⟨0, by omega⟩ ^ 2 else 0) -
      (if hi : i.val < n - 1 then
        k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ ^ 2 else 0) -
      (if hi : 0 < i.val then
        k ⟨i.val, by omega⟩ ⟨i.val - 1, by omega⟩ * v ⟨i.val, by omega⟩ ^ 2 else 0) := by
    rintro ⟨iv, hiv⟩
    rcases Nat.eq_zero_or_pos iv with rfl | hipos
    · have hlt : (0 : ℕ) < n - 1 := by omega
      simp only [↓reduceIte, hlt, ↓reduceDIte, lt_self_iff_false, sub_zero]
      rw [h.diag_zero]
      ring
    · have hine0 : iv ≠ 0 := by omega
      by_cases hi1 : iv < n - 1
      · simp only [hine0, ↓reduceIte, hi1, hipos, ↓reduceDIte]
        rw [h.diag_mid ⟨iv, hiv⟩ (by simp; omega) (by simp; omega)]
        ring
      · have hiv_eq : iv = n - 1 := by omega
        subst hiv_eq
        have hne0 : n - 1 ≠ 0 := by omega
        have hpos : 0 < n - 1 := by omega
        have hnot : ¬ n - 1 < n - 1 := lt_irrefl _
        simp only [hne0, ↓reduceIte, hnot, hpos, ↓reduceDIte, sub_zero]
        have hprev : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hprev, h.diag_last]
        ring
  have hdiag_sum : ∑ i : Fin n, k i i * v i ^ 2 =
      -(k1e * v ⟨0, by omega⟩ ^ 2) -
      (∑ m : Fin (n - 1), k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ * v ⟨m.val, by omega⟩ ^ 2) -
      (∑ m : Fin (n - 1),
        k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ ^ 2) := by
    simp_rw [hdiag_entry, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    have h0sum : ∑ i : Fin n, (if i.val = 0 then k1e * v ⟨0, by omega⟩ ^ 2 else 0) =
        k1e * v ⟨0, by omega⟩ ^ 2 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp only [↓reduceIte]
      · intro i _ hine
        have hv : i.val ≠ 0 := fun he ↦ hine (Fin.ext he)
        simp only [hv, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    have h1sum := sum_fin_if_lt_pred (by omega : 1 ≤ n)
      (fun m : Fin (n - 1) ↦ k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ * v ⟨m.val, by omega⟩ ^ 2)
    have h2sum : (∑ i : Fin n, if hi : 0 < i.val then
        k ⟨i.val, by omega⟩ ⟨i.val - 1, by omega⟩ * v ⟨i.val, by omega⟩ ^ 2 else 0) =
        ∑ m : Fin (n - 1),
          k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ ^ 2 := by
      have h2' := sum_fin_if_pos (by omega : 1 ≤ n)
        (fun m : Fin (n - 1) ↦
          k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ ^ 2)
      refine Eq.trans ?_ h2'
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = ⟨i.val, i.isLt⟩ :=
          Fin.ext (by simp; omega)
        simp only [heq]
      · rfl
    rw [h0sum, h1sum, h2sum]
  have hrow_split : ∀ i : Fin n, v i * (symMatrix k *ᵥ v) i =
      k i i * v i ^ 2 +
      (if hi : i.val < n - 1 then
        symMatrix k ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ *
          v ⟨i.val, by omega⟩ * v ⟨i.val + 1, by omega⟩ else 0) +
      (if hi : 0 < i.val then
        symMatrix k ⟨i.val - 1, by omega⟩ ⟨i.val - 1 + 1, by omega⟩ *
          v ⟨i.val - 1, by omega⟩ * v ⟨i.val - 1 + 1, by omega⟩ else 0) := by
    rintro ⟨iv, hiv⟩
    rcases Nat.eq_zero_or_pos iv with rfl | hipos
    · have hlt : (0 : ℕ) < n - 1 := by omega
      simp only [hlt, ↓reduceDIte, lt_self_iff_false, add_zero]
      rw [symMatrix_mulVec_zero h v, symMatrix_diag h ⟨0, by omega⟩]
      ring
    · by_cases hi1 : iv < n - 1
      · simp only [hi1, hipos, ↓reduceDIte]
        rw [symMatrix_mulVec_mid h ⟨iv, hiv⟩ (by simp; omega) (by simp; omega) v,
          symMatrix_diag h ⟨iv, hiv⟩]
        have hi_eq : (⟨iv - 1 + 1, by omega⟩ : Fin n) = ⟨iv, hiv⟩ := Fin.ext (by simp; omega)
        rw [hi_eq, symMatrix_symm h ⟨iv, hiv⟩ ⟨iv - 1, by omega⟩]
        ring
      · have hiv_eq : iv = n - 1 := by omega
        subst hiv_eq
        have hnot : ¬ n - 1 < n - 1 := lt_irrefl _
        have hpos : 0 < n - 1 := by omega
        simp only [hnot, hpos, ↓reduceDIte, add_zero]
        rw [symMatrix_mulVec_last h v, symMatrix_diag h ⟨n - 1, by omega⟩]
        have hprev : (⟨n - 1 - 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext (by simp; omega)
        have hsucc : (⟨n - 1 - 1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by simp; omega)
        rw [hprev, hsucc, symMatrix_symm h ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩]
        ring
  have hlhs : v ⬝ᵥ (symMatrix k *ᵥ v) =
      (∑ i : Fin n, k i i * v i ^ 2) +
      2 * ∑ m : Fin (n - 1),
        symMatrix k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ *
          v ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩ := by
    change ∑ i : Fin n, v i * (symMatrix k *ᵥ v) i = _
    simp_rw [hrow_split, Finset.sum_add_distrib]
    have hf1 := sum_fin_if_lt_pred (by omega : 1 ≤ n)
      (fun m : Fin (n - 1) ↦ symMatrix k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ *
        v ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩)
    have hf2 := sum_fin_if_pos (by omega : 1 ≤ n)
      (fun m : Fin (n - 1) ↦ symMatrix k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩ *
        v ⟨m.val, by omega⟩ * v ⟨m.val + 1, by omega⟩)
    rw [hf1, hf2]
    ring
  rw [hlhs, hdiag_sum, hsq_expand]
  ring

private lemma symMatrix_neg_def {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ} {k1e : ℝ}
    (h : IsOpenPositiveCatenary k k1e) {v : Fin n → ℝ} (hv : v ≠ 0) :
    v ⬝ᵥ (symMatrix k *ᵥ v) < 0 := by
  have hn := h.three_lt
  rw [symMatrix_quad_form h v]
  rw [neg_lt_zero]
  have ht0 : 0 ≤ k1e * v ⟨0, by omega⟩ ^ 2 := mul_nonneg h.k1e_pos.le (sq_nonneg _)
  have htsum : 0 ≤ ∑ m : Fin (n - 1),
      (Real.sqrt (k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) * v ⟨m.val, by omega⟩ -
        Real.sqrt (k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) *
          v ⟨m.val + 1, by omega⟩) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  by_contra hle
  push Not at hle
  have h0eq : k1e * v ⟨0, by omega⟩ ^ 2 = 0 := by linarith
  have hsum_eq : ∑ m : Fin (n - 1),
      (Real.sqrt (k ⟨m.val, by omega⟩ ⟨m.val + 1, by omega⟩) * v ⟨m.val, by omega⟩ -
        Real.sqrt (k ⟨m.val + 1, by omega⟩ ⟨m.val, by omega⟩) *
          v ⟨m.val + 1, by omega⟩) ^ 2 = 0 := by linarith
  have hv0 : v ⟨0, by omega⟩ = 0 := by
    have hsq0 : v ⟨0, by omega⟩ ^ 2 = 0 := (mul_eq_zero.mp h0eq).resolve_left h.k1e_pos.ne'
    exact sq_eq_zero_iff.mp hsq0
  have hall_zero : ∀ m : ℕ, ∀ hm : m < n, v ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero => intro _; exact hv0
    | succ m' ih =>
      intro hm
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum_eq
        ⟨m', by omega⟩ (Finset.mem_univ _)
      have hdiff : Real.sqrt (k ⟨m', by omega⟩ ⟨m' + 1, hm⟩) * v ⟨m', by omega⟩ -
          Real.sqrt (k ⟨m' + 1, hm⟩ ⟨m', by omega⟩) * v ⟨m' + 1, hm⟩ = 0 :=
        sq_eq_zero_iff.mp hterm
      rw [ih (by omega), mul_zero, zero_sub, neg_eq_zero] at hdiff
      have hsq_pos : 0 < Real.sqrt (k ⟨m' + 1, hm⟩ ⟨m', by omega⟩) :=
        Real.sqrt_pos.mpr (h.backward_pos ⟨m', by omega⟩ hm)
      exact (mul_eq_zero.mp hdiff).resolve_left hsq_pos.ne'
  exact hv (funext fun j ↦ hall_zero j.val j.isLt)

private lemma symMatrix_eigenvector_eq_zero_of_zero {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ}
    {k1e : ℝ} (h : IsOpenPositiveCatenary k k1e) {v : Fin n → ℝ} {μ : ℝ}
    (heig : symMatrix k *ᵥ v = μ • v) (hv0 : v ⟨0, Nat.zero_lt_of_lt h.three_lt⟩ = 0) :
    v = 0 := by
  have hn := h.three_lt
  have hval : ∀ m : ℕ, ∀ hm : m < n, v ⟨m, hm⟩ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      match m with
      | 0 => exact hv0
      | 1 =>
        have h0 := congr_fun heig ⟨0, by omega⟩
        rw [symMatrix_mulVec_zero h v, Pi.smul_apply, smul_eq_mul, hv0, mul_zero, mul_zero,
          zero_add] at h0
        have hspos : 0 < symMatrix k ⟨0, by omega⟩ ⟨1, hm⟩ := by
          rw [symMatrix_fwd h hm]
          exact Real.sqrt_pos.mpr (mul_pos (h.forward_pos ⟨0, by omega⟩ hm)
            (h.backward_pos ⟨0, by omega⟩ hm))
        exact (mul_eq_zero.mp h0).resolve_left hspos.ne'
      | m' + 2 =>
        let jm : Fin n := ⟨m' + 1, by omega⟩
        have hmid := congr_fun heig jm
        rw [symMatrix_mulVec_mid h jm (by simp [jm]) (by simp [jm]; omega) v,
          Pi.smul_apply, smul_eq_mul] at hmid
        have hprev : (⟨jm.val - 1, by omega⟩ : Fin n) = ⟨m', by omega⟩ := by ext; simp [jm]
        have hnext : (⟨jm.val + 1, by simp [jm]; omega⟩ : Fin n) = ⟨m' + 2, hm⟩ := by
          ext; simp [jm]
        rw [hprev, hnext, ih m' (by omega) (by omega), ih (m' + 1) (by omega) (by omega),
          mul_zero, mul_zero, mul_zero, add_zero, zero_add] at hmid
        have hspos : 0 < symMatrix k jm ⟨m' + 2, hm⟩ := by
          rw [symMatrix_fwd h hm]
          exact Real.sqrt_pos.mpr (mul_pos (h.forward_pos jm hm) (h.backward_pos jm hm))
        exact (mul_eq_zero.mp hmid).resolve_left hspos.ne'
  exact funext fun j ↦ hval j.val j.isLt

/-- Spectral existence theorem for physical positive open reversible catenary systems:
every positive open catenary matrix $(k, k_{1e})$ (with $n > 3$, $k_{1e} > 0$,
$k_{i,i+1} > 0$, $k_{j+1,j} > 0$) has $n$ pairwise distinct strictly negative real eigenvalues
$\lambda_i < 0$, and for every primary bolus dose $a \in \mathbb{R}$ admits an elementary mass
matrix $\beta$ and modal trajectory $x(t) = \sum_i \beta_i e^{\lambda_i t}$ satisfying the
catenary ODE system, initial primary bolus injection, and modal algebraic equations. -/
theorem open_positive_catenary_spectral_existence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℝ}
    {k1e : ℝ} (h : IsOpenPositiveCatenary k k1e) (a : ℝ) :
    ∃ (lam : Fin n → ℝ) (β : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ → ℝ),
      Function.Injective lam ∧
      (∀ i : Fin n, lam i < 0) ∧
      IsModalRepresentation lam β x ∧
      IsCatenaryODESolution h.three_lt k x ∧
      HasPrimaryInjection (Nat.zero_lt_of_lt h.three_lt) a x ∧
      IsCatenaryModalSystem h.three_lt k lam β := by
  have hn := h.three_lt
  have hS : (symMatrix k).IsHermitian := symMatrix_isHermitian h
  let lam : Fin n → ℝ := hS.eigenvalues
  let v : Fin n → (Fin n → ℝ) := fun i ↦ ⇑(hS.eigenvectorBasis i)
  let β : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ a * v i ⟨0, by omega⟩ * symWeightNat k j.val * v i j
  let x : Fin n → ℝ → ℝ := fun j t ↦ ∑ i : Fin n, β i j * Real.exp (lam i * t)
  have hv_ne : ∀ i : Fin n, v i ≠ 0 := fun i h0 ↦ by
    have hnorm : ‖hS.eigenvectorBasis i‖ = 1 := hS.eigenvectorBasis.orthonormal.1 i
    have hzero : hS.eigenvectorBasis i = 0 := by
      ext j
      exact congr_fun h0 j
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  have hlam_neg : ∀ i : Fin n, lam i < 0 := by
    intro i
    have heq := hS.eigenvalues_eq i
    have hre : lam i = v i ⬝ᵥ (symMatrix k *ᵥ v i) := by
      simpa only [lam, v, RCLike.re_to_real, star_trivial] using heq
    rw [hre]
    exact symMatrix_neg_def h (hv_ne i)
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    by_contra hne
    let z : Fin n → ℝ := fun r ↦ v j ⟨0, by omega⟩ * v i r - v i ⟨0, by omega⟩ * v j r
    have hz0 : z ⟨0, by omega⟩ = 0 := by dsimp [z]; ring
    have hz_eig : symMatrix k *ᵥ z = lam i • z := by
      have hi_eig := hS.mulVec_eigenvectorBasis i
      have hj_eig := hS.mulVec_eigenvectorBasis j
      have hcomb : symMatrix k *ᵥ z =
          v j ⟨0, by omega⟩ • (symMatrix k *ᵥ v i) - v i ⟨0, by omega⟩ • (symMatrix k *ᵥ v j) := by
        ext r
        simp only [Matrix.mulVec, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z,
          mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun s _ ↦ by ring)
      have hij' : hS.eigenvalues i = hS.eigenvalues j := hij
      rw [hcomb, hi_eig, hj_eig, ← hij']
      ext r
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, z, lam]
      ring
    have hz_zero : z = 0 := symMatrix_eigenvector_eq_zero_of_zero h hz_eig hz0
    have hdot_ii : v i ⬝ᵥ v i = 1 := by
      have hi1 := hS.eigenvectorBasis.orthonormal.1 i
      have hinner := EuclideanSpace.inner_eq_star_dotProduct (hS.eigenvectorBasis i)
        (hS.eigenvectorBasis i)
      rw [real_inner_self_eq_norm_sq, hi1, one_pow] at hinner
      simpa only [v, star_trivial] using hinner.symm
    have hdot_ij : v i ⬝ᵥ v j = 0 := by
      have hij0 := hS.eigenvectorBasis.orthonormal.2 hne
      have hinner := EuclideanSpace.inner_eq_star_dotProduct (hS.eigenvectorBasis j)
        (hS.eigenvectorBasis i)
      rw [real_inner_comm, hij0] at hinner
      simpa only [v, star_trivial] using hinner.symm
    have hdot_iz : v i ⬝ᵥ z = v j ⟨0, by omega⟩ := by
      have hlin : v i ⬝ᵥ z =
          v j ⟨0, by omega⟩ * (v i ⬝ᵥ v i) - v i ⟨0, by omega⟩ * (v i ⬝ᵥ v j) := by
        simp only [dotProduct, z, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> (refine Finset.sum_congr rfl fun s _ ↦ by ring)
      rw [hlin, hdot_ii, hdot_ij, mul_one, mul_zero, sub_zero]
    have hvj0 : v j ⟨0, by omega⟩ = 0 := by
      rw [← hdot_iz, hz_zero, dotProduct_zero]
    exact hv_ne j (symMatrix_eigenvector_eq_zero_of_zero h (hS.mulVec_eigenvectorBasis j) hvj0)
  have hmod : IsModalRepresentation lam β x :=
    isModalRepresentation_iff.mpr fun _ _ _ ↦ rfl
  have hm : IsCatenaryModalSystem h.three_lt k lam β := by
    refine (isCatenaryModalSystem_iff_transpose_mulVec h.toIsReversibleCatenary.toIsCatenaryMatrix
      lam β).mpr fun i ↦ ?_
    ext r
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
      β, Matrix.of_apply]
    have hdr : symWeightNat k r.val ≠ 0 := (symWeightNat_pos h r.val).ne'
    have hsym_entry : ∀ j : Fin n, symMatrix k j r = symMatrix k r j := fun j ↦ by
      have h1 := congrFun (congrFun hS.eq r) j
      simpa only [Matrix.conjTranspose_apply, star_trivial] using h1
    have hstep : ∑ j : Fin n, k j r * (a * v i ⟨0, by omega⟩ * symWeightNat k j.val * v i j) =
        (a * v i ⟨0, by omega⟩ * symWeightNat k r.val) * (symMatrix k *ᵥ v i) r := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hsym_entry j]
      simp only [symMatrix, Matrix.of_apply]
      field_simp [hdr]
    rw [hstep, hS.mulVec_eigenvectorBasis i]
    simp only [Pi.smul_apply, smul_eq_mul, lam]
    ring
  have hode : IsCatenaryODESolution h.three_lt k x := isCatenaryODESolution_of_modal hmod hm
  have hinj : HasPrimaryInjection (Nat.zero_lt_of_lt h.three_lt) a x := by
    refine (hasPrimaryInjection_iff_sum_beta hmod).mpr ?_
    have hortho : ∀ j : Fin n, ∑ i : Fin n, v i ⟨0, by omega⟩ * v i j =
        if (⟨0, by omega⟩ : Fin n) = j then 1 else 0 := by
      intro j
      let U : Matrix (Fin n) (Fin n) ℝ := (hS.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
      have hmul : U * Uᵀ = 1 := by
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
          Unitary.coe_mul_star_self hS.eigenvectorUnitary
      have hentry := congrFun (congrFun hmul ⟨0, by omega⟩) j
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, U, hS.eigenvectorUnitary_apply, v,
        Matrix.one_apply] using hentry
    have hcol_sum : ∀ j : Fin n,
        ∑ i : Fin n, β i j =
          a * symWeightNat k j.val * (if (⟨0, by omega⟩ : Fin n) = j then 1 else 0) := by
      intro j
      rw [← hortho j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [β, Matrix.of_apply]
      ring
    refine ⟨?_, fun j hjpos ↦ ?_⟩
    · rw [hcol_sum ⟨0, by omega⟩]
      simp only [↓reduceIte, symWeightNat, mul_one]
    · rw [hcol_sum j]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ j := fun he ↦ by
        have hv0 := congrArg Fin.val he
        simp only at hv0
        omega
      simp only [hne, ↓reduceIte, mul_zero]
  exact ⟨lam, β, x, hlam_inj, hlam_neg, hmod, hode, hinj, hm⟩

/-- Physical positive open catenary identifiability corollary: any two positive open reversible
catenary systems whose modal ODE solutions (with strictly negative pairwise distinct eigenvalues
and nonzero first primary bolus) agree on the primary compartment for all $t \ge 0$ have
identical exchange matrices, environment outflow rates, initial bolus doses, and full
trajectories. -/
theorem open_positive_catenary_identifiable {n : ℕ}
    {k₁ k₂ : Matrix (Fin n) (Fin n) ℝ} {k1e₁ k1e₂ : ℝ}
    (h₁ : IsOpenPositiveCatenary k₁ k1e₁) (h₂ : IsOpenPositiveCatenary k₂ k1e₂)
    {lam₁ lam₂ : Fin n → ℝ} {β₁ β₂ : Matrix (Fin n) (Fin n) ℝ}
    {x₁ x₂ : Fin n → ℝ → ℝ} {a₁ a₂ : ℝ}
    (hlam₁ : Function.Injective lam₁) (hlam₂ : Function.Injective lam₂)
    (hlam₁_neg : ∀ i : Fin n, lam₁ i < 0)
    (ha₁ : a₁ ≠ 0)
    (hmod₁ : IsModalRepresentation lam₁ β₁ x₁) (hmod₂ : IsModalRepresentation lam₂ β₂ x₂)
    (hode₁ : IsCatenaryODESolution h₁.three_lt k₁ x₁)
    (hode₂ : IsCatenaryODESolution h₂.three_lt k₂ x₂)
    (hinj₁ : HasPrimaryInjection (Nat.zero_lt_of_lt h₁.three_lt) a₁ x₁)
    (hinj₂ : HasPrimaryInjection (Nat.zero_lt_of_lt h₂.three_lt) a₂ x₂)
    (hmeas : ∀ t : ℝ, 0 ≤ t →
      x₁ ⟨0, Nat.zero_lt_of_lt h₁.three_lt⟩ t = x₂ ⟨0, Nat.zero_lt_of_lt h₂.three_lt⟩ t) :
    k₁ = k₂ ∧ k1e₁ = k1e₂ ∧ a₁ = a₂ ∧
    (∀ j : Fin n, ∀ t : ℝ, 0 ≤ t → x₁ j t = x₂ j t) := by
  have hres := reversible_catenary_identifiable_from_primary_measure
    h₁.toIsReversibleCatenary h₂.toIsReversibleCatenary hlam₁ hlam₂
    (fun i ↦ (hlam₁_neg i).ne) ha₁ hmod₁ hmod₂ hode₁ hode₂ hinj₁ hinj₂ hmeas
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1⟩

/-! ### 2. Concrete Intended-Domain Family and Proof-Step Counterexample -/

/-- Uniform $n$-compartment open catenary matrix with forward rate `f`, backward rate `b`, and
environment outflow rate `e`. -/
def standardCatenaryMatrix (n : ℕ) (f b e : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      if i.val = 0 then -(f + e)
      else if i.val + 1 < n then -(b + f)
      else -b
    else if i.val + 1 = j.val then f
    else if j.val + 1 = i.val then b
    else 0

/-- Entrywise evaluation of `standardCatenaryMatrix`. -/
@[simp]
theorem standardCatenaryMatrix_apply (n : ℕ) (f b e : ℝ) (i j : Fin n) :
    standardCatenaryMatrix n f b e i j =
      if i = j then
        if i.val = 0 then -(f + e)
        else if i.val + 1 < n then -(b + f)
        else -b
      else if i.val + 1 = j.val then f
      else if j.val + 1 = i.val then b
      else 0 := by
  rfl

/-- For every $n > 3$ and strictly positive rates $f, b, e > 0$, `standardCatenaryMatrix n f b e`
is a physical positive open reversible catenary matrix with outflow rate `e`. -/
theorem isOpenPositiveCatenary_standardCatenaryMatrix {n : ℕ} (hn : 3 < n)
    {f b e : ℝ} (hf : 0 < f) (hb : 0 < b) (he : 0 < e) :
    IsOpenPositiveCatenary (standardCatenaryMatrix n f b e) e where
  three_lt := hn
  tridiag i j h2 := by
    have hne : i ≠ j := fun h ↦ by subst h; simp at h2
    have hnf : i.val + 1 ≠ j.val := by omega
    have hnb : j.val + 1 ≠ i.val := by omega
    simp only [standardCatenaryMatrix_apply, hne, hnf, hnb, ↓reduceIte]
  k1e_pos := he
  forward_pos i hi := by
    have hne : i ≠ ⟨i.val + 1, hi⟩ := by simp [Fin.ext_iff]
    simp only [standardCatenaryMatrix_apply, hne, ↓reduceIte, hf]
  backward_pos j hj := by
    have hne : (⟨j.val + 1, hj⟩ : Fin n) ≠ j := by simp [Fin.ext_iff]
    have hnf : (⟨j.val + 1, hj⟩ : Fin n).val + 1 ≠ j.val := by simp; omega
    simp only [standardCatenaryMatrix_apply, hne, hnf, ↓reduceIte, hb]
  diag_zero := by
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [standardCatenaryMatrix_apply, ↓reduceIte, hne]
  diag_mid j hj0 hj1 := by
    have hjne0 : j.val ≠ 0 := by omega
    have hne_prev : j ≠ ⟨j.val - 1, by omega⟩ := by simp [Fin.ext_iff]; omega
    have hnf_prev : j.val + 1 ≠ (⟨j.val - 1, by omega⟩ : Fin n).val := by simp; omega
    have hnb_prev : (⟨j.val - 1, by omega⟩ : Fin n).val + 1 = j.val := by simp; omega
    have hne_next : j ≠ ⟨j.val + 1, hj1⟩ := by simp [Fin.ext_iff]
    simp only [standardCatenaryMatrix_apply, ↓reduceIte, hjne0, hj1, hne_prev, hnf_prev,
      hnb_prev, hne_next]
  diag_last := by
    have hne0 : n - 1 ≠ 0 := by omega
    have hnot : ¬ n - 1 + 1 < n := by omega
    have hne_prev : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨n - 2, by omega⟩ := by
      simp [Fin.ext_iff]; omega
    have hnf_prev : (⟨n - 1, by omega⟩ : Fin n).val + 1 ≠ (⟨n - 2, by omega⟩ : Fin n).val := by
      simp; omega
    have hnb_prev : (⟨n - 2, by omega⟩ : Fin n).val + 1 = (⟨n - 1, by omega⟩ : Fin n).val := by
      simp; omega
    simp only [standardCatenaryMatrix_apply, ↓reduceIte, hne0, hnot, hne_prev, hnf_prev,
      hnb_prev]

/-- Compiling counterexample to the denominator formula displayed at line 524 of the source proof:
on the genuine $4$-compartment positive open reversible catenary system with forward rate $2$,
backward rate $1$, environment outflow $1$, and primary bolus $a = 1$, there exists a modal ODE
solution `(lam, β, x)` satisfying every standing assumption of the paper (distinct strictly
negative eigenvalues, reversible positive open catenary matrix, ODE solution, primary injection,
and modal equations) for which at $j = 2$ (0-based index `1`):
1. $\Delta_3^2 = a k_{12} k_{23} = 4 \ne 2 = a k_{12}$;
2. Dividing $\Delta_2^3 - k_{12} \Delta_1^2 - k_{22} \Delta_2^2$ by $a k_{12}$ yields $2 \ne 1 =
   k_{32}$, whereas dividing by the full product $\Delta_3^2 = a k_{12} k_{23} = 4$ yields
   $1 = k_{32}$. -/
theorem erratum_th1_proof_denom_counterexample :
    let k := standardCatenaryMatrix 4 2 1 1
    IsOpenPositiveCatenary k 1 ∧
    ∃ (lam : Fin 4 → ℝ) (β : Matrix (Fin 4) (Fin 4) ℝ) (x : Fin 4 → ℝ → ℝ),
      Function.Injective lam ∧
      (∀ i : Fin 4, lam i < 0) ∧
      IsModalRepresentation lam β x ∧
      IsCatenaryODESolution (by omega) k x ∧
      HasPrimaryInjection (by omega) 1 x ∧
      IsCatenaryModalSystem (by omega) k lam β ∧
      delta lam β ⟨2, by omega⟩ 2 = 4 ∧
      (1 : ℝ) * k ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 ∧
      delta lam β ⟨2, by omega⟩ 2 ≠ (1 : ℝ) * k ⟨0, by omega⟩ ⟨1, by omega⟩ ∧
      (delta lam β ⟨1, by omega⟩ 3 -
          k ⟨0, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨0, by omega⟩ 2 -
          k ⟨1, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨1, by omega⟩ 2) /
        ((1 : ℝ) * k ⟨0, by omega⟩ ⟨1, by omega⟩) = 2 ∧
      k ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 ∧
      (delta lam β ⟨1, by omega⟩ 3 -
          k ⟨0, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨0, by omega⟩ 2 -
          k ⟨1, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨1, by omega⟩ 2) /
        delta lam β ⟨2, by omega⟩ 2 = k ⟨2, by omega⟩ ⟨1, by omega⟩ := by
  dsimp only
  have hpos : IsOpenPositiveCatenary (standardCatenaryMatrix 4 2 1 1) 1 :=
    isOpenPositiveCatenary_standardCatenaryMatrix (by omega) (by norm_num) (by norm_num)
      (by norm_num)
  refine ⟨hpos, ?_⟩
  rcases open_positive_catenary_spectral_existence hpos 1 with
    ⟨lam, β, x, hlam_inj, hlam_neg, hmod, hode, hinj, hm⟩
  have ⟨h0, hj0⟩ := (hasPrimaryInjection_iff_sum_beta hmod).mp hinj
  have hk01 : standardCatenaryMatrix 4 2 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ = 2 := by
    simp [standardCatenaryMatrix_apply]
  have hk12 : standardCatenaryMatrix 4 2 1 1 ⟨1, by omega⟩ ⟨2, by omega⟩ = 2 := by
    simp [standardCatenaryMatrix_apply]
  have hk21 : standardCatenaryMatrix 4 2 1 1 ⟨2, by omega⟩ ⟨1, by omega⟩ = 1 := by
    simp [standardCatenaryMatrix_apply]
  have hd32 : delta lam β ⟨2, by omega⟩ 2 = 4 := by
    have hprod := delta_diag_eq_prod hm h0 hj0 2 (by omega) (by omega)
    rw [Fin.prod_univ_two] at hprod
    simp only [Fin.val_zero, zero_add, Fin.val_one] at hprod
    rw [hk01, hk12] at hprod
    linarith
  have hback := backward_mid_eq_div hpos.toIsReversibleCatenary.toIsCatenaryMatrix
    one_ne_zero hm h0 hj0 ⟨1, by omega⟩ (by simp) (by simp)
  have hnum : delta lam β ⟨1, by omega⟩ 3 -
      standardCatenaryMatrix 4 2 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨0, by omega⟩ 2 -
      standardCatenaryMatrix 4 2 1 1 ⟨1, by omega⟩ ⟨1, by omega⟩ * delta lam β ⟨1, by omega⟩ 2 =
      4 := by
    have hback' : standardCatenaryMatrix 4 2 1 1 ⟨2, by omega⟩ ⟨1, by omega⟩ =
        (delta lam β ⟨1, by omega⟩ 3 -
          standardCatenaryMatrix 4 2 1 1 ⟨0, by omega⟩ ⟨1, by omega⟩ *
            delta lam β ⟨0, by omega⟩ 2 -
          standardCatenaryMatrix 4 2 1 1 ⟨1, by omega⟩ ⟨1, by omega⟩ *
            delta lam β ⟨1, by omega⟩ 2) /
        delta lam β ⟨2, by omega⟩ 2 := hback
    rw [hk21, hd32] at hback'
    linarith
  refine ⟨lam, β, x, hlam_inj, hlam_neg, hmod, hode, hinj, hm, hd32, ?_, ?_, ?_, hk21, ?_⟩
  · rw [hk01]; norm_num
  · rw [hd32, hk01]; norm_num
  · rw [hnum, hk01]; norm_num
  · rw [hnum, hd32, hk21]; norm_num

end Papers.arxiv_2112_06268
