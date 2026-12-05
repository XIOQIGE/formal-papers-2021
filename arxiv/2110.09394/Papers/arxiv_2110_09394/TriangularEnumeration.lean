module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Papers.arxiv_2110_09394.ExclusionCluster
public import Papers.arxiv_2110_09394.ExclusionClusterDefs
public import Papers.arxiv_2110_09394.ExclusionClusterDet
public import Papers.arxiv_2110_09394.ExclusionTraceBridge
public import Papers.arxiv_2110_09394.HofstadterMatrix
public import Papers.arxiv_2110_09394.ModularDeformation
public import Papers.arxiv_2110_09394.PalindromicSymmetry
public import Papers.arxiv_2110_09394.TriangularWalks

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Chiral Triangular Lattice Spectral Function, `3`-Exclusion Enumeration, and Folding

Formalization of the spectral, determinantal, `3`-composition enumeration, and palindromic
mirror-folding results for chiral triangular lattice walks from Ouvry--Polychronakos,
*Signed area enumeration for lattice walks* (`arXiv:2110.09394v3`,
`OuvryPolychronakos.tex:594-647`), proved under standard Lean axioms:

* **Spectral parameters and `` (`OuvryPolychronakos.tex:603-610`)**:
  `triSpectralParamF`, `triSpectralParamG`, `triSpectralFn`, `triSpectralParamF_eq_two_sin`, and
  `triSpectralFn_eq_complex`.
* **Triangular secular matrix (`OuvryPolychronakos.tex:617-628`)**:
  `periodicBandedSecularMatrix_tri_apply`, `periodicBandedSecularMatrix_tri_bottomLeft_zero`, and
  `det_openBandedSecularMatrix_tri` (noting that `OuvryPolychronakos.tex:617-626` retains
  `g(k) = 1` in the wrap entries `-z`, so the vanishing bottom-left entry at
  `OuvryPolychronakos.tex:629` alone does not yield an open matrix since `g = 3` requires
  `f(q) = g(q) = g(q - 1) = 0`, cf. `umklapp_counterexample_three_six` in `ModularDeformation`).
* **Algebraic `3`-composition enumeration (`OuvryPolychronakos.tex:633-635`) and `3n = 3, 6`**:
  `laurentQC`, `laurentI`, `triLaurentF`, `triLaurentSpectral`,
  `constTerm_triangularHopping_pow_eq_clusterCoeffB_sub`,
  `constTerm_triangularHopping_pow_eq_sum_gCompositions`,
  `triangularAreaCount_eq_sum_gCompositions`, and exact area counts at lengths `3` and `6`.
* **Palindromic mirror folding (`OuvryPolychronakos.tex:633-635, 646`)**: `triSpectralFn_pred`,
  `triSpectralFn_self`, `triSpectralFn_symm`, and `clusterCoeffB_tri_eq_folded`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2110_09394

/-! ### 1. Spectral Parameters (``) and Triangular Matrix
(`OuvryPolychronakos.tex:603-629`) -/

/-- Triangular spectral parameter `f(k) = -i (Q^k - Q^{-k})` (`OuvryPolychronakos.tex:604`). -/
noncomputable def triSpectralParamF (p : ℤ) (q k : ℕ) : ℂ :=
  -Complex.I * (((hofstadterQ p q ^ k : ℂˣ) : ℂ) - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ))

theorem triSpectralParamF_def (p : ℤ) (q k : ℕ) :
    triSpectralParamF p q k =
      -Complex.I *
        (((hofstadterQ p q ^ k : ℂˣ) : ℂ) - ((hofstadterQ p q ^ (-(k : ℤ)) : ℂˣ) : ℂ)) := by rfl

/-- Constant spectral parameter `g(k) = 1` (`OuvryPolychronakos.tex:604`). -/
def triSpectralParamG (_ : ℕ) : ℂ := 1

theorem triSpectralParamG_def : triSpectralParamG = fun _ ↦ (1 : ℂ) := by rfl

@[simp] theorem triSpectralParamG_apply (k : ℕ) : triSpectralParamG k = 1 := by rfl

/-- Real triangular spectral function `s_k = 4 sin(2πpk/q) sin(2πp(k+1)/q)`
(``, `OuvryPolychronakos.tex:608-609`). -/
noncomputable def triSpectralFn (p : ℤ) (q k : ℕ) : ℝ :=
  4 * Real.sin (2 * Real.pi * p * k / q) * Real.sin (2 * Real.pi * p * (k + 1) / q)

theorem triSpectralFn_def (p : ℤ) (q k : ℕ) :
    triSpectralFn p q k =
      4 * Real.sin (2 * Real.pi * p * k / q) * Real.sin (2 * Real.pi * p * (k + 1) / q) := by rfl

/-- Sine evaluation `triSpectralParamF p q k = 2 sin(2πpk/q)`. -/
theorem triSpectralParamF_eq_two_sin (p : ℤ) (q k : ℕ) :
    triSpectralParamF p q k = 2 * (Real.sin (2 * Real.pi * p * k / q) : ℂ) := by
  rw [triSpectralParamF_def, hofstadterQ_pow, hofstadterQ_zpow, Complex.ofReal_sin, Complex.sin]
  set θ : ℂ := ((2 * Real.pi * (p : ℝ) * (k : ℝ) / (q : ℝ) : ℝ) : ℂ)
  have h1 : 2 * Real.pi * Complex.I * (k : ℂ) * (p : ℂ) / (q : ℂ) = θ * Complex.I := by
    dsimp [θ]; push_cast; ring
  have h2 : 2 * Real.pi * Complex.I * ((-(k : ℕ) : ℤ) : ℂ) * (p : ℂ) / (q : ℂ) =
      -(θ * Complex.I) := by
    dsimp [θ]; push_cast; ring
  rw [h1, h2, neg_mul]
  field_simp
  ring

/-- Vanishing boundary spectral parameter `triSpectralParamF p q q = 0`
(`OuvryPolychronakos.tex:625, 629`). -/
@[simp] theorem triSpectralParamF_self (p : ℤ) (q : ℕ) : triSpectralParamF p q q = 0 := by
  by_cases hq : q = 0
  · subst hq; simp [triSpectralParamF_def]
  · rw [triSpectralParamF_eq_two_sin]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have harg : 2 * Real.pi * (p : ℝ) * (q : ℝ) / (q : ℝ) = (2 * p : ℤ) * Real.pi := by
      push_cast; field_simp
    rw [harg, Real.sin_int_mul_pi, Complex.ofReal_zero, mul_zero]

/-- **Triangular spectral function identity (``, `OuvryPolychronakos.tex:608-609`)**:
`g(k) f(k) f(k + 1) = 4 sin(2πpk/q) sin(2πp(k+1)/q)`. -/
theorem triSpectralFn_eq_complex (p : ℤ) (q k : ℕ) :
    triSpectralParamG k * triSpectralParamF p q k * triSpectralParamF p q (k + 1) =
      (triSpectralFn p q k : ℂ) := by
  rw [triSpectralParamG_apply, one_mul, triSpectralParamF_eq_two_sin, triSpectralParamF_eq_two_sin,
    triSpectralFn_def]; push_cast; ring

/-- Entrywise specialization of the `g = 3` periodic secular matrix
(`OuvryPolychronakos.tex:617-628`) for `4 ≤ q`, exhibiting the vanishing bottom-left entry at
`(q - 1, 0)` (`OuvryPolychronakos.tex:629`) while retaining `-z` in the wrap entries at
`(0, q - 2)` and `(1, q - 1)` because `g(k) = 1`. -/
theorem periodicBandedSecularMatrix_tri_apply (p : ℤ) {q : ℕ} (hq : 4 ≤ q) (z : ℂ)
    (i j : Fin q) :
    periodicBandedSecularMatrix 3 (triSpectralParamF p q) (fun _ ↦ (1 : ℂ)) q z i j =
      if i = j then 1
      else if i.val + 1 = j.val then -(triSpectralParamF p q (i.val + 1) * z)
      else if i.val = q - 1 ∧ j.val = 0 then 0
      else if i.val = j.val + 2 then -z
      else if i.val = 0 ∧ j.val = q - 2 then -z
      else if i.val = 1 ∧ j.val = q - 1 then -z
      else 0 := by
  rw [periodicBandedSecularMatrix_three_apply _ _ hq z i j, triSpectralParamF_self]
  simp only [zero_mul, neg_zero, one_mul]

/-- The bottom-left entry `(q - 1, 0)` of the triangular secular matrix vanishes
(`OuvryPolychronakos.tex:625, 629`), though `OuvryPolychronakos.tex:617-626` retains `g(k) = 1`
in the wrap entries `-z` (reducing to an open matrix for `g = 3` requires
`f(q) = g(q) = g(q - 1) = 0`, cf. `umklapp_counterexample_three_six` in `ModularDeformation`). -/
theorem periodicBandedSecularMatrix_tri_bottomLeft_zero (p : ℤ) {q : ℕ} (hq : 4 ≤ q) (z : ℂ) :
    periodicBandedSecularMatrix 3 (triSpectralParamF p q) (fun _ ↦ (1 : ℂ)) q z
      ⟨q - 1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  rw [periodicBandedSecularMatrix_tri_apply p hq z]
  have hne : (⟨q - 1, by omega⟩ : Fin q) ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [hne]

/-- Open `g = 3` banded secular determinant expressed in terms of `kreftZ 3` and
`triSpectralFn` (`OuvryPolychronakos.tex:617-629`). Because `OuvryPolychronakos.tex:617-626`
retains `g(k) = 1` in the wrap entries `-z`, `OuvryPolychronakos.tex:629`'s vanishing
bottom-left entry (`f(q) = 0`) alone does not reduce the periodic matrix to the open matrix, as
`g = 3` requires `f(q) = g(q) = g(q - 1) = 0` (`umklapp_counterexample_three_six` in
`ModularDeformation`). -/
theorem det_openBandedSecularMatrix_tri (p : ℤ) (q : ℕ) (z : ℂ) :
    (openBandedSecularMatrix 3 (triSpectralParamF p q) (fun _ ↦ (1 : ℂ)) q z).det =
      ∑ n ∈ Finset.range (q / 3 + 1),
        (-1 : ℂ) ^ n * kreftZ 3 (fun k ↦ (triSpectralFn p q k : ℂ)) (q - 2) n * z ^ (3 * n) := by
  rw [det_openBandedSecularMatrix (by omega : 2 ≤ 3), show q + 1 - 3 = q - 2 by omega]
  have hs : (fun k ↦ (1 : ℂ) * ∏ r ∈ Finset.range (3 - 1), triSpectralParamF p q (k + r)) =
      fun k ↦ (triSpectralFn p q k : ℂ) := funext fun k ↦ by
    rw [show 3 - 1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_one, add_zero]
    simpa [triSpectralParamG_apply, mul_assoc] using triSpectralFn_eq_complex p q k
  rw [hs]

/-! ### 2. Algebraic `g = 3` Enumeration (`OuvryPolychronakos.tex:633-635`) and `3n = 3, 6` -/

/-- The indeterminate unit `Q = T 1` in `LaurentPolynomial ℂ`. -/
noncomputable def laurentQC : (LaurentPolynomial ℂ)ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

@[simp] theorem laurentQC_val : (laurentQC : LaurentPolynomial ℂ) = LaurentPolynomial.T 1 := by rfl

@[simp] theorem laurentQC_inv_val :
    ((laurentQC⁻¹ : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) =
      LaurentPolynomial.T (-1) := by rfl

@[simp] theorem laurentQC_zpow (A : ℤ) :
    ((laurentQC ^ A : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) = LaurentPolynomial.T A := by
  rcases A with k | k
  · rw [Int.ofNat_eq_natCast]
    change ((laurentQC ^ (k : ℕ) : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) = _
    rw [Units.val_pow_eq_pow_val, laurentQC_val, LaurentPolynomial.T_pow, mul_one]
  · rw [Int.negSucc_eq]
    change ((laurentQC ^ (-((k + 1 : ℕ) : ℤ)) : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ) = _
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, laurentQC_inv_val,
      LaurentPolynomial.T_pow, mul_neg_one]
    simp [Nat.cast_add]

/-- The imaginary unit `i = C Complex.I` in `LaurentPolynomial ℂ`. -/
noncomputable def laurentI : LaurentPolynomial ℂ := LaurentPolynomial.C Complex.I

theorem laurentI_sq : laurentI ^ 2 = -1 := by
  rw [laurentI, ← map_pow, Complex.I_sq, map_neg, map_one]

/-- The Laurent exclusion symbol `F(u) = i(-u + u⁻¹)` over `LaurentPolynomial ℂ`. -/
noncomputable def triLaurentF : LaurentPolynomial (LaurentPolynomial ℂ) :=
  laurentI • (-LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))

theorem triLaurentF_def :
    triLaurentF = laurentI • (-LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) := by rfl

/-- The symbolic `g = 3` triangular spectral function `s_k(u) = F(Q^k u) F(Q^(k+1) u)`. -/
noncomputable def triLaurentSpectral (k : ℕ) : LaurentPolynomial (LaurentPolynomial ℂ) :=
  laurentScaleQ laurentQC (k : ℤ) triLaurentF *
    laurentScaleQ laurentQC ((k + 1 : ℕ) : ℤ) triLaurentF

theorem triLaurentSpectral_def (k : ℕ) :
    triLaurentSpectral k =
      laurentScaleQ laurentQC (k : ℤ) triLaurentF *
        laurentScaleQ laurentQC ((k + 1 : ℕ) : ℤ) triLaurentF := by rfl

private theorem laurent_coeff_sum_tri {R ι : Type*} [CommRing R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (d : ℤ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  rw [AddMonoidAlgebra.coeff_sum]
  simp

private theorem triLaurentSpectral_shift (k₀ r : ℕ) :
    triLaurentSpectral (k₀ + r) = laurentScaleQ laurentQC (k₀ : ℤ) (triLaurentSpectral r) := by
  rw [triLaurentSpectral_def, triLaurentSpectral_def, map_mul, laurentScaleQ_add,
    laurentScaleQ_add, show ((k₀ + r : ℕ) : ℤ) = (k₀ : ℤ) + (r : ℤ) by push_cast; ring,
    show ((k₀ + r + 1 : ℕ) : ℤ) = (k₀ : ℤ) + ((r + 1 : ℕ) : ℤ) by push_cast; ring]

private theorem length_le_two_mul_sub_one_aux :
    ∀ k (L : List ℕ), L.length ≤ k → L ≠ [] → L.head? ≠ some 0 → L.getLast? ≠ some 0 →
      (∀ i, i + 2 ≤ L.length → L.getD i 0 ≠ 0 ∨ L.getD (i + 1) 0 ≠ 0) →
      L.length + 1 ≤ 2 * L.sum
  | 0, L, hlen, hne, _, _, _ => by
    cases L with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp at hlen
  | k + 1, L, hlen, hne, hhead, hlast, hwin => by
    cases L with
    | nil => exact (hne rfl).elim
    | cons a t =>
      have ha : 1 ≤ a := by simp only [List.head?_cons, ne_eq, Option.some.injEq] at hhead; omega
      cases t with
      | nil => simp; omega
      | cons b rest =>
        by_cases hb : b = 0
        · subst hb
          cases rest with
          | nil => simp [List.getLast?_cons_cons] at hlast
          | cons c rest' =>
            have hc : c ≠ 0 := by
              have h1 := hwin 1 (by simp)
              simpa only [List.getD_cons_succ, List.getD_cons_zero, ne_eq, not_true_eq_false,
                false_or] using h1
            have ih := length_le_two_mul_sub_one_aux k (c :: rest') (by simp at hlen ⊢; omega)
              (by simp) (by simp [hc]) (by simpa [List.getLast?_cons_cons] using hlast)
              (fun i hi ↦ by
                have h2 := hwin (i + 2) (by simp at hi ⊢; omega)
                simpa only [show i + 2 + 1 = (i + 1) + 2 by omega, List.getD_cons_succ] using h2)
            simp only [List.length_cons, List.sum_cons, zero_add] at ih ⊢; omega
        · have ih := length_le_two_mul_sub_one_aux k (b :: rest) (by simp at hlen ⊢; omega)
            (by simp) (by simp [hb]) (by simpa [List.getLast?_cons_cons] using hlast)
            (fun i hi ↦ by
              have h1 := hwin (i + 1) (by simp at hi ⊢; omega)
              simpa only [List.getD_cons_succ] using h1)
          simp only [List.length_cons, List.sum_cons] at ih ⊢; omega

private theorem length_le_two_mul_sub_one_of_isGComposition {n : ℕ} {l : List ℕ}
    (hl : IsGComposition 3 n l) : l.length + 1 ≤ 2 * n := by
  obtain ⟨hne, hhead, hlast, hsum, hwin⟩ := (IsGComposition_def 3 n l).mp hl
  rw [← hsum]
  refine length_le_two_mul_sub_one_aux l.length l le_rfl hne hhead hlast fun i hi ↦ ?_
  obtain ⟨r, hr, hrne⟩ := hwin i (by simpa using hi)
  have hr2 : r = 0 ∨ r = 1 := by omega
  rcases hr2 with rfl | rfl
  · left; simpa using hrne
  · right; exact hrne

private theorem coeff_constTerm_triangularHopping_pow (m : ℕ) (A : ℤ) :
    (QuantumTorus.constTerm laurentQC (triangularHopping laurentQC laurentI ^ (3 * m))).coeff A =
      (triangularAreaCount (3 * m) A : ℂ) := by
  rw [triangularHopping_pow_constTerm laurentQC laurentI laurentI_sq m, laurent_coeff_sum_tri]
  have hterm : ∀ k : ℤ,
      ((triangularAreaCount (3 * m) k : LaurentPolynomial ℂ) *
          ((laurentQC ^ k : (LaurentPolynomial ℂ)ˣ) : LaurentPolynomial ℂ)).coeff A =
        if k = A then (triangularAreaCount (3 * m) k : ℂ) else 0 := fun k ↦ by
    rw [laurentQC_zpow, LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.T_apply]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' _ A]
  by_cases hA : A ∈ Finset.Icc (-(((3 * m : ℕ) : ℤ) ^ 2)) (((3 * m : ℕ) : ℤ) ^ 2)
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hA).elim)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hA h).elim),
      triangularAreaCount_eq_zero_of_not_mem_Icc hA, Nat.cast_zero]

/-- Direct `g = 3` exclusion cluster-coefficient bridge (`OuvryPolychronakos.tex:633-635`):
for `n ≥ 1`, `constTerm ((triangularHopping laurentQC laurentI)^(3n))` equals
`3n [u^0](b_3(2n+1,n) - b_3(2n,n))`. -/
theorem constTerm_triangularHopping_pow_eq_clusterCoeffB_sub {n : ℕ} (hn : 1 ≤ n) :
    QuantumTorus.constTerm laurentQC (triangularHopping laurentQC laurentI ^ (3 * n)) =
      ((3 * n : ℕ) : LaurentPolynomial ℂ) *
        (clusterCoeffB 3 triLaurentSpectral (2 * n + 1) n -
          clusterCoeffB 3 triLaurentSpectral (2 * n) n).coeff 0 := by
  rw [triangularHopping_eq_exclusion]
  have h := constTerm_quantumExclusionHamiltonian_pow_eq_clusterCoeffB_sub laurentQC
    (g := 3) (n := n) (M := 2 * n) (by omega) hn (by omega) triLaurentF 1
  dsimp only at h
  have hs : (fun k : ℕ ↦
        laurentScaleQ laurentQC (k : ℤ) (1 : LaurentPolynomial (LaurentPolynomial ℂ)) *
          ∏ r ∈ Finset.range (3 - 1), laurentScaleQ laurentQC ((k + r : ℕ) : ℤ) triLaurentF) =
      triLaurentSpectral := funext fun k ↦ by
    rw [map_one, one_mul, show 3 - 1 = 2 from rfl, Finset.prod_range_succ, Finset.prod_range_one,
      add_zero, triLaurentSpectral_def]
  rw [hs] at h; exact h

/-- **Triangular `3`-composition enumeration formula (`OuvryPolychronakos.tex:633-635`)**:
eliminating `M = 2n` via `laurentScaleQ`, the generating Laurent polynomial of closed triangular
walk areas equals `3n * ∑_{l ∈ gCompositions 3 n} c_3(l) * [u^0] ∏_{r < |l|} s_r(u)^{l_r}`. -/
theorem constTerm_triangularHopping_pow_eq_sum_gCompositions {n : ℕ} (hn : 1 ≤ n) :
    QuantumTorus.constTerm laurentQC (triangularHopping laurentQC laurentI ^ (3 * n)) =
      ((3 * n : ℕ) : LaurentPolynomial ℂ) *
        ∑ l ∈ gCompositions 3 n,
          algebraMap ℚ (LaurentPolynomial ℂ) (clusterCoeffC 3 l) *
            (∏ r ∈ Finset.range l.length, triLaurentSpectral r ^ (l.getD r 0)).coeff 0 := by
  rw [constTerm_triangularHopping_pow_eq_clusterCoeffB_sub hn,
    clusterCoeffB_eq (by omega) triLaurentSpectral (2 * n + 1) hn,
    clusterCoeffB_eq (by omega) triLaurentSpectral (2 * n) hn,
    ← Finset.sum_sub_distrib]
  have hterm : ∀ l ∈ gCompositions 3 n,
      (algebraMap ℚ (LaurentPolynomial (LaurentPolynomial ℂ)) (clusterCoeffC 3 l) *
          ∑ k ∈ Finset.Icc 1 (2 * n + 1 + 1 - l.length),
            ∏ r ∈ Finset.range l.length, triLaurentSpectral (k + r) ^ (l.getD r 0)) -
        (algebraMap ℚ (LaurentPolynomial (LaurentPolynomial ℂ)) (clusterCoeffC 3 l) *
          ∑ k ∈ Finset.Icc 1 (2 * n + 1 - l.length),
            ∏ r ∈ Finset.range l.length, triLaurentSpectral (k + r) ^ (l.getD r 0)) =
        LaurentPolynomial.C (algebraMap ℚ (LaurentPolynomial ℂ) (clusterCoeffC 3 l)) *
          laurentScaleQ laurentQC ((2 * n + 2 - l.length : ℕ) : ℤ)
            (∏ r ∈ Finset.range l.length, triLaurentSpectral r ^ (l.getD r 0)) := by
    intro l hl
    have hlen := length_le_two_mul_sub_one_of_isGComposition
      ((mem_gCompositions_iff (by omega) hn).mp hl)
    have hIcc : Finset.Icc 1 (2 * n + 1 + 1 - l.length) =
        insert (2 * n + 2 - l.length) (Finset.Icc 1 (2 * n + 1 - l.length)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [← mul_sub, hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
      add_sub_cancel_right]
    have hshift :
        ∏ r ∈ Finset.range l.length,
            triLaurentSpectral ((2 * n + 2 - l.length) + r) ^ (l.getD r 0) =
          laurentScaleQ laurentQC ((2 * n + 2 - l.length : ℕ) : ℤ)
            (∏ r ∈ Finset.range l.length, triLaurentSpectral r ^ (l.getD r 0)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun r _ ↦ by rw [map_pow, triLaurentSpectral_shift]
    rw [hshift, LaurentPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  rw [Finset.sum_congr rfl hterm, laurent_coeff_sum_tri]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [LaurentPolynomial.coeff_C_mul, coeff_zero_laurentScaleQ]

/-- Coefficient extraction for closed triangular walk signed-area counts via `gCompositions 3 n`
(`OuvryPolychronakos.tex:633-635`). -/
theorem triangularAreaCount_eq_sum_gCompositions {n : ℕ} (hn : 1 ≤ n) (A : ℤ) :
    (triangularAreaCount (3 * n) A : ℂ) =
      ((3 * n : ℕ) : ℂ) *
        ∑ l ∈ gCompositions 3 n,
          (clusterCoeffC 3 l : ℂ) *
            ((∏ r ∈ Finset.range l.length,
              triLaurentSpectral r ^ (l.getD r 0)).coeff 0).coeff A := by
  rw [← coeff_constTerm_triangularHopping_pow n A,
    constTerm_triangularHopping_pow_eq_sum_gCompositions hn,
    ← map_natCast LaurentPolynomial.C, LaurentPolynomial.coeff_C_mul, laurent_coeff_sum_tri]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hrat : algebraMap ℚ (LaurentPolynomial ℂ) (clusterCoeffC 3 l) =
      LaurentPolynomial.C (clusterCoeffC 3 l : ℂ) := by
    rw [LaurentPolynomial.C_eq_algebraMap,
      IsScalarTower.algebraMap_apply ℚ ℂ (LaurentPolynomial ℂ)]
    rfl
  rw [hrat, LaurentPolynomial.coeff_C_mul]

/-! ### 3. Explicit Evaluations at `3n = 3` and `3n = 6` -/

private theorem triLaurentSpectral_eq_three_terms (r : ℕ) :
    triLaurentSpectral r =
      LaurentPolynomial.C (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) -
        LaurentPolynomial.C (LaurentPolynomial.T ((2 * r + 1 : ℕ) : ℤ)) * LaurentPolynomial.T 2 -
        LaurentPolynomial.C (LaurentPolynomial.T (-((2 * r + 1 : ℕ) : ℤ))) *
          LaurentPolynomial.T (-2) := by
  rw [triLaurentSpectral_def, triLaurentF_def, map_smul, map_smul, map_add, map_add, map_neg,
    map_neg, laurentScaleQ_T, laurentScaleQ_T, laurentScaleQ_T, laurentScaleQ_T]
  simp only [laurentQC_zpow, smul_mul_smul_comm, mul_one, mul_neg_one]
  have hi : laurentI * laurentI = -1 := by rw [← sq, laurentI_sq]
  rw [hi, neg_smul, one_smul]
  simp only [add_mul, mul_add, neg_mul, mul_neg]
  have hmul : ∀ a b c d : ℤ,
      (LaurentPolynomial.C (LaurentPolynomial.T a : LaurentPolynomial ℂ) *
          (LaurentPolynomial.T b : LaurentPolynomial (LaurentPolynomial ℂ))) *
        (LaurentPolynomial.C (LaurentPolynomial.T c : LaurentPolynomial ℂ) *
          LaurentPolynomial.T d) =
        LaurentPolynomial.C (LaurentPolynomial.T (a + c)) * LaurentPolynomial.T (b + d) := by
    intro a b c d
    rw [mul_mul_mul_comm, ← map_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  simp only [hmul, map_add]
  rw [show (r : ℤ) + ((r + 1 : ℕ) : ℤ) = ((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
    show (r : ℤ) + -((r + 1 : ℕ) : ℤ) = -1 by push_cast; ring,
    show -(r : ℤ) + ((r + 1 : ℕ) : ℤ) = 1 by push_cast; ring,
    show -(r : ℤ) + -((r + 1 : ℕ) : ℤ) = -((2 * r + 1 : ℕ) : ℤ) by push_cast; ring,
    show (1 : ℤ) + 1 = 2 by norm_num, show (1 : ℤ) + (-1) = 0 by norm_num,
    show (-1 : ℤ) + 1 = 0 by norm_num, show (-1 : ℤ) + (-1) = -2 by norm_num,
    LaurentPolynomial.T_zero, mul_one]
  ring

private theorem coeff_zero_C_laurent {S : Type*} [CommRing S] (c : S) :
    (LaurentPolynomial.C c).coeff 0 = c := by
  rw [← mul_one (LaurentPolynomial.C c), LaurentPolynomial.coeff_C_mul, LaurentPolynomial.coeff_one]
  simp

private theorem coeff_zero_triLaurentSpectral (r : ℕ) :
    (triLaurentSpectral r).coeff 0 = LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) := by
  rw [triLaurentSpectral_eq_three_terms]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
    LaurentPolynomial.coeff_C_mul, coeff_zero_C_laurent, LaurentPolynomial.T_apply]
  norm_num

private theorem coeff_zero_triLaurentSpectral_mul (r s : ℕ) :
    (triLaurentSpectral r * triLaurentSpectral s).coeff 0 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 +
        LaurentPolynomial.T (((2 * r + 1 : ℕ) : ℤ) - ((2 * s + 1 : ℕ) : ℤ)) +
        LaurentPolynomial.T (((2 * s + 1 : ℕ) : ℤ) - ((2 * r + 1 : ℕ) : ℤ)) := by
  rw [triLaurentSpectral_eq_three_terms r, triLaurentSpectral_eq_three_terms s]
  set P : LaurentPolynomial ℂ := LaurentPolynomial.T (1 : ℤ) + LaurentPolynomial.T (-1)
  set a : ℤ := ((2 * r + 1 : ℕ) : ℤ)
  set b : ℤ := ((2 * s + 1 : ℕ) : ℤ)
  have hexp :
      (LaurentPolynomial.C P - LaurentPolynomial.C (LaurentPolynomial.T a) * LaurentPolynomial.T 2 -
          LaurentPolynomial.C (LaurentPolynomial.T (-a)) * LaurentPolynomial.T (-2)) *
        (LaurentPolynomial.C P -
          LaurentPolynomial.C (LaurentPolynomial.T b) * LaurentPolynomial.T 2 -
          LaurentPolynomial.C (LaurentPolynomial.T (-b)) * LaurentPolynomial.T (-2)) =
        LaurentPolynomial.C (P ^ 2 + LaurentPolynomial.T (a - b) + LaurentPolynomial.T (b - a)) +
        LaurentPolynomial.C (-(P * LaurentPolynomial.T b) - LaurentPolynomial.T a * P) *
          LaurentPolynomial.T 2 +
        LaurentPolynomial.C (-(P * LaurentPolynomial.T (-b)) - LaurentPolynomial.T (-a) * P) *
          LaurentPolynomial.T (-2) +
        LaurentPolynomial.C (LaurentPolynomial.T (a + b)) * LaurentPolynomial.T 4 +
        LaurentPolynomial.C (LaurentPolynomial.T (-a + -b)) * LaurentPolynomial.T (-4) := by
    simp only [sub_mul, mul_sub, map_add, map_sub, map_neg, map_mul, map_pow]
    have hTT : ∀ (c₁ c₂ : LaurentPolynomial ℂ) (d₁ d₂ : ℤ),
        (LaurentPolynomial.C c₁ * LaurentPolynomial.T d₁) *
          (LaurentPolynomial.C c₂ * LaurentPolynomial.T d₂) =
          LaurentPolynomial.C c₁ * LaurentPolynomial.C c₂ * LaurentPolynomial.T (d₁ + d₂) := by
      intro c₁ c₂ d₁ d₂; rw [mul_mul_mul_comm, ← LaurentPolynomial.T_add]
    have hTc : ∀ u v : ℤ,
        LaurentPolynomial.C (LaurentPolynomial.T u : LaurentPolynomial ℂ) *
          LaurentPolynomial.C (LaurentPolynomial.T v) =
          LaurentPolynomial.C (LaurentPolynomial.T (u + v)) := fun u v ↦ by
      rw [← map_mul, ← LaurentPolynomial.T_add]
    simp only [hTT, hTc, show (2 : ℤ) + 2 = 4 by norm_num, show (2 : ℤ) + (-2) = 0 by norm_num,
      show (-2 : ℤ) + 2 = 0 by norm_num, show (-2 : ℤ) + (-2) = -4 by norm_num,
      LaurentPolynomial.T_zero, mul_one, show a + -b = a - b by ring,
      show -a + b = b - a by ring]
    ring
  rw [hexp]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    LaurentPolynomial.coeff_C_mul, coeff_zero_C_laurent, LaurentPolynomial.T_apply]
  norm_num

private theorem gCompositions_three_one : gCompositions 3 1 = {[1]} := by
  rw [gCompositions_of_pos 3 (by omega), Combinatorics.posCompositions_one,
    Finset.singleton_biUnion, insertGaps_singleton]

private theorem gCompositions_three_two : gCompositions 3 2 = {[2], [1, 1], [1, 0, 1]} := by
  rw [gCompositions_of_pos 3 (by omega), Combinatorics.posCompositions_two, Finset.biUnion_insert,
    Finset.singleton_biUnion, insertGaps_singleton, insertGaps_cons_cons, insertGaps_singleton]
  have hr : Finset.range (3 - 1) = {0, 1} := by decide
  rw [hr, Finset.biUnion_insert, Finset.singleton_biUnion]
  simp only [Finset.image_singleton, List.replicate_zero, List.replicate_one, List.nil_append,
    List.cons_append]
  ext l; simp [or_comm, or_assoc]

private theorem triangularAreaCount_three_eq (A : ℤ) :
    (triangularAreaCount 3 A : ℂ) = (if A = 1 then 3 else 0) + (if A = -1 then 3 else 0) := by
  rw [show (3 : ℕ) = 3 * 1 from rfl, ← coeff_constTerm_triangularHopping_pow 1 A,
    constTerm_triangularHopping_pow_eq_sum_gCompositions le_rfl, gCompositions_three_one,
    Finset.sum_singleton, clusterCoeffC_single (by omega) le_rfl]
  simp only [List.length_singleton, Finset.range_one, Finset.prod_singleton, List.getD_cons_zero,
    pow_one, Nat.cast_one, inv_one, map_one, one_mul, coeff_zero_triLaurentSpectral, mul_one]
  rw [mul_add, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_natCast_mul,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  simp only [Nat.cast_ofNat, eq_comm (a := (1 : ℤ)), eq_comm (a := (-1 : ℤ))]
  split_ifs <;> simp

/-- Among the `6` closed 3-step chiral triangular walks, `3` have signed area `1`. -/
theorem triangularAreaCount_three_one : triangularAreaCount 3 1 = 3 := by
  have h := triangularAreaCount_three_eq 1; norm_num at h; exact Nat.cast_injective h

/-- Among the `6` closed 3-step chiral triangular walks, `3` have signed area `-1`. -/
theorem triangularAreaCount_three_neg_one : triangularAreaCount 3 (-1) = 3 := by
  have h := triangularAreaCount_three_eq (-1); norm_num at h; exact Nat.cast_injective h

/-- No closed 3-step chiral triangular walk has signed area outside `{1, -1}`. -/
theorem triangularAreaCount_three_eq_zero_of_not_mem {A : ℤ} (hA : A ∉ ({1, -1} : Finset ℤ)) :
    triangularAreaCount 3 A = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
  have h := triangularAreaCount_three_eq A
  simp only [hA.1, hA.2, ↓reduceIte, add_zero] at h
  exact Nat.cast_eq_zero.mp h

private theorem constTerm_triangularHopping_pow_six_laurent :
    QuantumTorus.constTerm laurentQC (triangularHopping laurentQC laurentI ^ 6) =
      36 + 21 * LaurentPolynomial.T 2 + 21 * LaurentPolynomial.T (-2) +
        6 * LaurentPolynomial.T 4 + 6 * LaurentPolynomial.T (-4) := by
  have h := constTerm_triangularHopping_pow_eq_sum_gCompositions (n := 2) (by omega)
  rw [show 3 * 2 = 6 from rfl, gCompositions_three_two, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at h
  have hc2 : clusterCoeffC 3 [2] = (2 : ℚ)⁻¹ := clusterCoeffC_single (by omega) (by omega)
  have hc11 : clusterCoeffC 3 [1, 1] = 1 := by
    rw [clusterCoeffC_def]; norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
  have hc101 : clusterCoeffC 3 [1, 0, 1] = 1 := by
    rw [clusterCoeffC_def]; norm_num [Finset.sum_range_succ, Finset.prod_range_succ]
  have hp0 : (∏ r ∈ Finset.range [2].length, triLaurentSpectral r ^ ([2].getD r 0)).coeff 0 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 + 2 := by
    simp only [List.length_singleton, Finset.range_one, Finset.prod_singleton, List.getD_cons_zero,
      sq, coeff_zero_triLaurentSpectral_mul, sub_self, LaurentPolynomial.T_zero]; ring
  have hp1 : (∏ r ∈ Finset.range [1, 1].length, triLaurentSpectral r ^ ([1, 1].getD r 0)).coeff 0 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 +
        LaurentPolynomial.T (-2) + LaurentPolynomial.T 2 := by
    simp only [List.length_cons, List.length_nil, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, List.getD_cons_zero, List.getD_cons_succ, pow_one,
      coeff_zero_triLaurentSpectral_mul]; norm_num
  have hp2 : (∏ r ∈ Finset.range [1, 0, 1].length,
      triLaurentSpectral r ^ ([1, 0, 1].getD r 0)).coeff 0 =
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ 2 +
        LaurentPolynomial.T (-4) + LaurentPolynomial.T 4 := by
    simp only [List.length_cons, List.length_nil, Finset.prod_range_succ, Finset.prod_range_zero,
      one_mul, List.getD_cons_zero, List.getD_cons_succ, pow_one, pow_zero, mul_one,
      coeff_zero_triLaurentSpectral_mul]; norm_num
  have hsq : (LaurentPolynomial.T (1 : ℤ) + LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ^ 2 =
      LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) := by
    rw [add_sq, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, mul_assoc,
      ← LaurentPolynomial.T_add]; norm_num
  have hhalf : (6 : LaurentPolynomial ℂ) * algebraMap ℚ (LaurentPolynomial ℂ) (2 : ℚ)⁻¹ = 3 := by
    have hmap : algebraMap ℚ (LaurentPolynomial ℂ) (2 : ℚ)⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ (LaurentPolynomial ℂ)) 2, ← map_mul,
        inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one]
    calc (6 : LaurentPolynomial ℂ) * algebraMap ℚ (LaurentPolynomial ℂ) (2 : ℚ)⁻¹
        = 3 * (algebraMap ℚ (LaurentPolynomial ℂ) (2 : ℚ)⁻¹ * 2) := by ring
      _ = 3 := by rw [hmap, mul_one]
  rw [hc2, hc11, hc101, hp0, hp1, hp2, hsq, map_one, one_mul, one_mul] at h
  rw [h]; push_cast
  linear_combination (LaurentPolynomial.T 2 + 2 + LaurentPolynomial.T (-2) + 2) * hhalf

private theorem triangularAreaCount_six_eq (A : ℤ) :
    (triangularAreaCount 6 A : ℂ) =
      (if A = 0 then 36 else 0) + (if A = 2 then 21 else 0) + (if A = -2 then 21 else 0) +
        (if A = 4 then 6 else 0) + (if A = -4 then 6 else 0) := by
  rw [show (6 : ℕ) = 3 * 2 from rfl, ← coeff_constTerm_triangularHopping_pow 2 A,
    show 3 * 2 = 6 from rfl, constTerm_triangularHopping_pow_six_laurent,
    AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
    AddMonoidAlgebra.coeff_add]
  simp only [Finsupp.coe_add, Pi.add_apply]
  rw [show (36 : LaurentPolynomial ℂ) = ((36 : ℕ) : LaurentPolynomial ℂ) * 1 by norm_num,
    show (21 : LaurentPolynomial ℂ) * LaurentPolynomial.T 2 =
      ((21 : ℕ) : LaurentPolynomial ℂ) * LaurentPolynomial.T 2 by norm_num,
    show (21 : LaurentPolynomial ℂ) * LaurentPolynomial.T (-2) =
      ((21 : ℕ) : LaurentPolynomial ℂ) * LaurentPolynomial.T (-2) by norm_num,
    show (6 : LaurentPolynomial ℂ) * LaurentPolynomial.T 4 =
      ((6 : ℕ) : LaurentPolynomial ℂ) * LaurentPolynomial.T 4 by norm_num,
    show (6 : LaurentPolynomial ℂ) * LaurentPolynomial.T (-4) =
      ((6 : ℕ) : LaurentPolynomial ℂ) * LaurentPolynomial.T (-4) by norm_num,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_natCast_mul,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_natCast_mul,
    LaurentPolynomial.coeff_natCast_mul, LaurentPolynomial.coeff_one,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply,
    LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  simp only [Nat.cast_ofNat, eq_comm (a := (2 : ℤ)), eq_comm (a := (-2 : ℤ)),
    eq_comm (a := (4 : ℤ)), eq_comm (a := (-4 : ℤ))]
  split_ifs <;> simp

/-- Among the `90` closed 6-step chiral triangular walks, `36` have signed area `0`. -/
theorem triangularAreaCount_six_zero : triangularAreaCount 6 0 = 36 := by
  have h := triangularAreaCount_six_eq 0; norm_num at h; exact Nat.cast_injective h

/-- Among the `90` closed 6-step chiral triangular walks, `21` have signed area `2`. -/
theorem triangularAreaCount_six_two : triangularAreaCount 6 2 = 21 := by
  have h := triangularAreaCount_six_eq 2; norm_num at h; exact Nat.cast_injective h

/-- Among the `90` closed 6-step chiral triangular walks, `21` have signed area `-2`. -/
theorem triangularAreaCount_six_neg_two : triangularAreaCount 6 (-2) = 21 := by
  have h := triangularAreaCount_six_eq (-2); norm_num at h; exact Nat.cast_injective h

/-- Among the `90` closed 6-step chiral triangular walks, `6` have signed area `4`. -/
theorem triangularAreaCount_six_four : triangularAreaCount 6 4 = 6 := by
  have h := triangularAreaCount_six_eq 4; norm_num at h; exact Nat.cast_injective h

/-- Among the `90` closed 6-step chiral triangular walks, `6` have signed area `-4`. -/
theorem triangularAreaCount_six_neg_four : triangularAreaCount 6 (-4) = 6 := by
  have h := triangularAreaCount_six_eq (-4); norm_num at h; exact Nat.cast_injective h

/-- No closed 6-step chiral triangular walk has signed area outside `{0, 2, -2, 4, -4}`. -/
theorem triangularAreaCount_six_eq_zero_of_not_mem {A : ℤ}
    (hA : A ∉ ({0, 2, -2, 4, -4} : Finset ℤ)) : triangularAreaCount 6 A = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hA
  have h := triangularAreaCount_six_eq A
  simp only [hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ↓reduceIte, add_zero] at h
  exact Nat.cast_eq_zero.mp h

/-! ### 4. Palindromic Symmetry (`M = q - 2`, `2 ≤ q`; `OuvryPolychronakos.tex:646`) -/

/-- Boundary vanishing `triSpectralFn p q (q - 1) = 0` for `1 ≤ q`. -/
theorem triSpectralFn_pred (p : ℤ) {q : ℕ} (hq : 1 ≤ q) : triSpectralFn p q (q - 1) = 0 := by
  rw [triSpectralFn_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : 2 * Real.pi * (p : ℝ) * (((q - 1 : ℕ) : ℝ) + 1) / (q : ℝ) =
      (2 * p : ℤ) * Real.pi := by
    rw [Nat.cast_sub hq, Nat.cast_one]; push_cast; field_simp; ring
  rw [harg, Real.sin_int_mul_pi, mul_zero]

/-- Boundary vanishing `triSpectralFn p q q = 0` for all `q : ℕ`. -/
theorem triSpectralFn_self (p : ℤ) (q : ℕ) : triSpectralFn p q q = 0 := by
  rw [triSpectralFn_def]
  by_cases hq : q = 0
  · subst hq; simp
  · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have harg : 2 * Real.pi * (p : ℝ) * (q : ℝ) / (q : ℝ) = (2 * p : ℤ) * Real.pi := by
      push_cast; field_simp
    rw [harg, Real.sin_int_mul_pi, mul_zero, zero_mul]

/-- Palindromic reflection symmetry `s_{q - 1 - k} = s_k` for `2 ≤ q` and `1 ≤ k ≤ q - 2`. -/
theorem triSpectralFn_symm (p : ℤ) {q k : ℕ} (hq : 2 ≤ q) (hk : k ∈ Finset.Icc 1 (q - 2)) :
    triSpectralFn p q (q - 1 - k) = triSpectralFn p q k := by
  rw [Finset.mem_Icc] at hk; rw [triSpectralFn_def, triSpectralFn_def]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : 2 * Real.pi * (p : ℝ) * ((q - 1 - k : ℕ) : ℝ) / (q : ℝ) =
      (2 * p : ℤ) * Real.pi - 2 * Real.pi * (p : ℝ) * ((k : ℝ) + 1) / (q : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; push_cast; field_simp; ring
  have h2 : 2 * Real.pi * (p : ℝ) * (((q - 1 - k : ℕ) : ℝ) + 1) / (q : ℝ) =
      (2 * p : ℤ) * Real.pi - 2 * Real.pi * (p : ℝ) * (k : ℝ) / (q : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; push_cast; field_simp; ring
  have hsin_sub : ∀ x : ℝ, Real.sin ((2 * p : ℤ) * Real.pi - x) = -Real.sin x := fun x ↦ by
    rw [Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub,
      show ((2 * p : ℤ) : ℝ) * Real.pi = (p : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_int_mul_two_pi, one_mul]
  rw [h1, h2, hsin_sub, hsin_sub]; ring

/-- **Palindromic cluster-coefficient folding for the chiral triangular lattice
(`OuvryPolychronakos.tex:633-635, 646`)**: for `2 ≤ q` and `1 ≤ n`,
`clusterCoeffB 3 (triSpectralFn p q) q n` folds into palindromic `3`-compositions weighted once
plus canonical mirror representatives (`l < l.reverse`) weighted twice (reflecting the lattice
symmetry remark at `OuvryPolychronakos.tex:646`). -/
theorem clusterCoeffB_tri_eq_folded (p : ℤ) {q n : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n) :
    clusterCoeffB 3 (triSpectralFn p q) q n =
      (∑ l ∈ (gCompositions 3 n).filter (fun l ↦ l.reverse = l),
          algebraMap ℚ ℝ (clusterCoeffC 3 l) *
            ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
              ∏ r ∈ Finset.range l.length, triSpectralFn p q (k + r) ^ (l.getD r 0)) +
        2 *
          ∑ l ∈ (gCompositions 3 n).filter (fun l ↦ l < l.reverse),
            algebraMap ℚ ℝ (clusterCoeffC 3 l) *
              ∑ k ∈ Finset.Icc 1 (q + 1 - l.length),
                ∏ r ∈ Finset.range l.length, triSpectralFn p q (k + r) ^ (l.getD r 0) := by
  refine clusterCoeffB_eq_folded_of_palindromic (by omega) (triSpectralFn p q)
    (M := q - 2) (by omega) ?_ ?_ hn
  · intro k hk; rw [Finset.mem_Icc] at hk
    rcases (show k = q - 1 ∨ k = q by omega) with rfl | rfl
    · exact triSpectralFn_pred p (by omega)
    · exact triSpectralFn_self p _
  · intro k hk
    rw [show q - 2 + 1 - k = q - 1 - k by omega]
    exact triSpectralFn_symm p hq hk

end Papers.arxiv_2110_09394
