module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Uday Kiran, "An Algebraic Approach to
   q-Partial Fractions and Sylvester Denumerants", arXiv:2104.10989,
   https://arxiv.org/abs/2104.10989, DOI: https://doi.org/10.1007/s11139-022-00595-z. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_10989.SylvesterWaves

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reciprocity Theorems for Generalized Fourier-Dedekind Sums

Formalizes the algebraic reciprocity framework for rational generating functions (`F^o(x) = -F(1/x)`
and `G^o(x) = -G(1/x)`), the higher-order finite-difference identity
`(\ref{higher_order_reciprocity})`, the general Reciprocity Theorem for equal multiplicities
`r_1 = \cdots = r_k = r` (Section 1.1 lines 263--268 and Section 7.3 lines 1454--1496), and the
`r = 1` Reciprocity Theorem (`Theorem \ref{k_dim_recip_thm}`, lines 1127--1151).

## Main declarations

- **Polynomial basis & finite-difference polynomial `poly'`**: `exists_choosePoly_expansion`,
  `polyPrime`, `polyPrime_def`, `polyPrime_r_one`.
- **Higher-order finite-difference identity (`(\ref{higher_order_reciprocity})`)**:
  `higher_order_reciprocity_coeff`.
- **General Reciprocity Theorem (`Section 1.1 & 7.3`)**: `general_reciprocity_zero`,
  `general_reciprocity_pos`.
- **`r = 1` Reciprocity Theorem (`Theorem \ref{k_dim_recip_thm}`)**:
  `k_dim_reciprocity_zero`, `k_dim_reciprocity_pos`.

## Source correspondence (`main.tex`)

- Section 6 (`Theorem \ref{k_dim_recip_thm}`, lines 1093--1151): `k_dim_reciprocity_zero`,
  `k_dim_reciprocity_pos`.
- Section 1.1 & Section 7.3 (`(\ref{higher_order_reciprocity})`, `(\ref{poly_W1})`,
  `(\ref{b_minus_t})`, and Reciprocity Theorem, lines 263--268, 1430--1496):
  `polyPrime`, `higher_order_reciprocity_coeff`, `general_reciprocity_zero`,
  `general_reciprocity_pos`.
-/

public section

namespace Papers.arxiv_2104_10989

open Complex Polynomial
open scoped BigOperators Polynomial PowerSeries

/-! ### Polynomial basis and forward/backward generating series helpers -/

/-- Every polynomial `P : ℚ[X]` with `P.degree < d` is a `ℚ`-linear combination of
`choosePoly 0, ..., choosePoly (d - 1)`. -/
theorem exists_choosePoly_expansion (d : ℕ) (P : ℚ[X]) (hP : P.degree < (d : WithBot ℕ)) :
    ∃ γ : Fin d → ℚ, P = ∑ l : Fin d, Polynomial.C (γ l) * choosePoly l.1 := by
  induction d generalizing P with
  | zero =>
    have hP0 : P = 0 := by
      by_contra hne
      exact not_le_of_gt hP (Polynomial.zero_le_degree_iff.mpr hne)
    exact ⟨Fin.elim0, by simp [hP0]⟩
  | succ d ih =>
    let c : ℚ := P.coeff d * (d.factorial : ℚ)
    let P' : ℚ[X] := P - Polynomial.C c * choosePoly d
    have hP'_deg : P'.degree < (d : WithBot ℕ) := by
      by_cases h0 : P' = 0
      · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe d
      · rw [Polynomial.degree_eq_natDegree h0]
        refine WithBot.coe_lt_coe.mpr (lt_of_le_of_ne ?_ ?_)
        · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · by_cases hP0 : P = 0
            · simp [hP0]
            · rw [Polynomial.degree_eq_natDegree hP0] at hP
              have hP_lt : P.natDegree < d + 1 := WithBot.coe_lt_coe.mp (by exact_mod_cast hP)
              exact Nat.lt_succ_iff.mp hP_lt
          · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_choosePoly d).le
        · intro heq
          have heq' : P'.natDegree = d := by exact_mod_cast heq
          have hlc : P'.coeff d ≠ 0 := by
            rw [← heq', Polynomial.coeff_natDegree]
            exact Polynomial.leadingCoeff_ne_zero.mpr h0
          have hzero : P'.coeff d = 0 := by
            dsimp only [P', c]
            rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_choosePoly_self d]
            have hfac : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
            field_simp [hfac]; ring
          exact hlc hzero
    obtain ⟨γ', hγ'⟩ := ih P' hP'_deg
    refine ⟨Fin.snoc γ' c, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
    rw [← hγ']
    dsimp only [P']; ring

private lemma one_sub_X_pow_mul_mk_ratChoose (l : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (l + 1) *
      PowerSeries.mk (fun t : ℕ ↦ (ratChoose ((t : ℚ) + (l : ℚ)) l : ℂ)) = 1 := by
  have hmk : PowerSeries.mk (fun t : ℕ ↦ (ratChoose ((t : ℚ) + (l : ℚ)) l : ℂ)) =
      ((1 - PowerSeries.X : PowerSeries ℂ) ^ (l + 1))⁻¹ := by
    ext t
    have hc := coeff_inv_one_sub_X_pow_pow (K := ℂ) (b := 1) (l := l + 1) (by omega) (by omega) t
    simp only [pow_one, one_dvd, ↓reduceIte, Nat.div_one, Nat.add_sub_cancel] at hc
    rw [PowerSeries.coeff_mk, hc, ratChoose_add_natCast, Nat.choose_symm_add]
    simp
  rw [hmk]
  exact PowerSeries.mul_inv_cancel _ (by
    rw [map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow]
    exact one_ne_zero)

private lemma one_sub_X_pow_mul_mk_ratChoose_neg (l : ℕ) :
    (1 - PowerSeries.X : PowerSeries ℂ) ^ (l + 1) *
      PowerSeries.mk (fun t : ℕ ↦ if t = 0 then (0 : ℂ) else
        (ratChoose (-(t : ℚ) + (l : ℚ)) l : ℂ)) =
      PowerSeries.C ((-1 : ℂ) ^ l) * PowerSeries.X ^ (l + 1) := by
  have hmk : PowerSeries.mk (fun t : ℕ ↦ if t = 0 then (0 : ℂ) else
      (ratChoose (-(t : ℚ) + (l : ℚ)) l : ℂ)) =
      PowerSeries.C ((-1 : ℂ) ^ l) * PowerSeries.X ^ (l + 1) *
        PowerSeries.mk (fun u : ℕ ↦ (ratChoose ((u : ℚ) + (l : ℚ)) l : ℂ)) := by
    ext t
    rw [PowerSeries.coeff_mk, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    by_cases ht0 : t = 0
    · subst ht0
      have hnot : ¬(l + 1 ≤ 0) := by omega
      simp [hnot]
    · rw [ite_eq_right ht0]
      have hneg := ratChoose_neg_identity (t : ℚ) (l : ℚ) l
      have hrat : ratChoose (-(t : ℚ) + (l : ℚ)) l =
          (-1 : ℚ) ^ l * ratChoose ((t - 1 : ℕ) : ℚ) l := by
        have h1 : (-1 : ℚ) ^ l * ((-1 : ℚ) ^ l * ratChoose (-(t : ℚ) + (l : ℚ)) l) =
            (-1 : ℚ) ^ l * ratChoose ((t : ℚ) + (l : ℚ) - 1 - (l : ℚ)) l :=
          congrArg ((-1 : ℚ) ^ l * ·) hneg
        rw [← mul_assoc, ← mul_pow, show (-1 : ℚ) * (-1) = 1 by norm_num, one_pow, one_mul,
          show (t : ℚ) + (l : ℚ) - 1 - (l : ℚ) = ((t - 1 : ℕ) : ℚ) by
            rw [Nat.cast_sub (by omega), Nat.cast_one]; ring] at h1
        exact h1
      by_cases hle : l + 1 ≤ t
      · rw [ite_eq_left hle, hrat, ratChoose_natCast, PowerSeries.coeff_mk, ratChoose_add_natCast,
          Nat.choose_symm_add, show t - (l + 1) + l = t - 1 by omega]
        push_cast; ring
      · rw [ite_eq_right hle, hrat, ratChoose_natCast]
        have hch0 : (t - 1).choose l = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hch0]; simp
  rw [hmk, mul_left_comm, one_sub_X_pow_mul_mk_ratChoose, mul_one]

private lemma one_sub_X_pow_mul_mk_periodic {b : ℕ} (_hb : 1 ≤ b) (R : ℂ[X])
    (hdeg : R.degree < (b : WithBot ℕ)) :
    (1 - PowerSeries.X ^ b : PowerSeries ℂ) *
      PowerSeries.mk (fun t : ℕ ↦ R.coeff (t % b)) = (R : PowerSeries ℂ) := by
  ext t
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    Polynomial.coeff_coe]
  split_ifs with hle
  · rw [PowerSeries.coeff_mk, show (t - b) % b = t % b by
      conv_rhs => rw [show t = t - b + b by omega, Nat.add_mod_right], sub_self]
    exact (Polynomial.coeff_eq_zero_of_degree_lt
      (hdeg.trans_le (WithBot.coe_le_coe.mpr hle))).symm
  · push Not at hle
    rw [sub_zero, Nat.mod_eq_of_lt hle]

private noncomputable def revPoly (D : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (D + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ (D - i)

private lemma coeff_revPoly {D : ℕ} (P : ℂ[X]) {t : ℕ} (ht : t ≤ D) :
    (revPoly D P).coeff t = P.coeff (D - t) := by
  dsimp only [revPoly]
  have hsum : (∑ i ∈ Finset.range (D + 1),
      Polynomial.C (P.coeff i) * Polynomial.X ^ (D - i)).coeff t =
      ∑ i ∈ Finset.range (D + 1), (Polynomial.C (P.coeff i) * Polynomial.X ^ (D - i)).coeff t :=
    map_sum (Polynomial.lcoeff ℂ t) _ _
  rw [hsum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (D - t)]
  · rw [ite_eq_left (by omega)]
  · intro i hi hne; rw [Finset.mem_range] at hi; rw [ite_eq_right (by omega)]
  · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

private lemma coeff_revPoly_of_gt {D : ℕ} (P : ℂ[X]) {t : ℕ} (ht : D < t) :
    (revPoly D P).coeff t = 0 := by
  dsimp only [revPoly]
  have hsum : (∑ i ∈ Finset.range (D + 1),
      Polynomial.C (P.coeff i) * Polynomial.X ^ (D - i)).coeff t =
      ∑ i ∈ Finset.range (D + 1), (Polynomial.C (P.coeff i) * Polynomial.X ^ (D - i)).coeff t :=
    map_sum (Polynomial.lcoeff ℂ t) _ _
  rw [hsum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma one_sub_X_pow_mul_mk_periodic_neg {b : ℕ} (hb : 1 ≤ b) (R : ℂ[X])
    (hdeg : R.degree < (b : WithBot ℕ)) :
    (1 - PowerSeries.X ^ b : PowerSeries ℂ) *
      PowerSeries.mk (fun t : ℕ ↦ if t = 0 then (0 : ℂ) else
        R.coeff (((-(t : ℤ)) % (b : ℤ)).toNat)) = (revPoly b R : PowerSeries ℂ) := by
  have hbZ : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr hb
  ext t
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
    Polynomial.coeff_coe]
  by_cases ht0 : t = 0
  · subst ht0
    have hnot : ¬(b ≤ 0) := by omega
    rw [ite_eq_left rfl, ite_eq_right hnot, sub_zero, coeff_revPoly _ (Nat.zero_le b), Nat.sub_zero]
    exact (Polynomial.coeff_eq_zero_of_degree_lt hdeg).symm
  · rw [ite_eq_right ht0]
    by_cases htb : t ≤ b
    · by_cases hlt : t < b
      · have hnot : ¬(b ≤ t) := by omega
        rw [ite_eq_right hnot, sub_zero, coeff_revPoly _ htb]
        congr 1
        have hmod : (-(t : ℤ)) % (b : ℤ) = ((b - t : ℕ) : ℤ) := by
          have h1 : (-(t : ℤ)) = ((b - t : ℕ) : ℤ) + (-1 : ℤ) * (b : ℤ) := by
            rw [Nat.cast_sub htb]; ring
          rw [h1, Int.add_mul_emod_self_right,
            Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (by omega))]
        rw [hmod, Int.toNat_natCast]
      · have hteq : t = b := by omega
        subst hteq
        rw [ite_eq_left le_rfl, PowerSeries.coeff_mk, Nat.sub_self, ite_eq_left rfl, sub_zero,
          coeff_revPoly _ le_rfl, Nat.sub_self]
        congr 1
        simp [Int.neg_emod_self]
    · push Not at htb
      have hge : b ≤ t := by omega
      have hne : t - b ≠ 0 := by omega
      rw [ite_eq_left hge, PowerSeries.coeff_mk, ite_eq_right hne, coeff_revPoly_of_gt _ htb]
      have hmod : (-(t : ℤ)) % (b : ℤ) = (-((t - b : ℕ) : ℤ)) % (b : ℤ) := by
        have h1 : (-(t : ℤ)) = (-((t - b : ℕ) : ℤ)) + (-1 : ℤ) * (b : ℤ) := by
          rw [Nat.cast_sub hge]; ring
        rw [h1, Int.add_mul_emod_self_right]
      rw [hmod, sub_self]

private lemma aeval_inv_eq_revPoly {D : ℕ} (P : ℂ[X]) (hP : P.degree ≤ (D : WithBot ℕ)) :
    (RatFunc.X : RatFunc ℂ) ^ D * Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) P =
      algebraMap ℂ[X] (RatFunc ℂ) (revPoly D P) := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  have hP_sum : P = ∑ i ∈ Finset.range (D + 1), Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
    ext n
    have hsc : (∑ i ∈ Finset.range (D + 1),
        Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff n =
        ∑ i ∈ Finset.range (D + 1), (Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff n :=
      map_sum (Polynomial.lcoeff ℂ n) _ _
    rw [hsc]
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · rfl
    · have hgt : D < n := by rw [Finset.mem_range] at hn; omega
      exact Polynomial.coeff_eq_zero_of_degree_lt (hP.trans_lt (WithBot.coe_lt_coe.mpr hgt))
  conv_lhs => rw [hP_sum]
  dsimp only [revPoly]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hiD : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, RatFunc.algebraMap_X]
  rw [mul_left_comm, inv_pow,
    show (RatFunc.X : RatFunc ℂ) ^ D = RatFunc.X ^ (D - i) * RatFunc.X ^ i by
      rw [← pow_add, Nat.sub_add_cancel hiD],
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero i hX), mul_one]
  rfl

private lemma aeval_inv_one_sub_X_pow (b : ℕ) :
    (RatFunc.X : RatFunc ℂ) ^ b *
      Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ b : ℂ[X]) =
      -(algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ b)) := by
  have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
  simp only [map_sub, map_one, map_pow, Polynomial.aeval_X, RatFunc.algebraMap_X, inv_pow]
  rw [mul_sub, mul_one, mul_inv_cancel₀ (pow_ne_zero b hX)]; ring

private lemma aeval_inv_one_sub_X :
    (RatFunc.X : RatFunc ℂ) *
      Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) =
      -(algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X)) := by
  simpa using aeval_inv_one_sub_X_pow 1

private lemma degree_one_sub_X_pow_C {b : ℕ} (hb : 1 ≤ b) :
    (1 - Polynomial.X ^ b : ℂ[X]).degree = (b : WithBot ℕ) := by
  rw [sub_eq_add_neg, add_comm, Polynomial.degree_add_eq_left_of_degree_lt (by
    rw [Polynomial.degree_neg, Polynomial.degree_X_pow, Polynomial.degree_one]
    exact WithBot.coe_lt_coe.mpr hb), Polynomial.degree_neg, Polynomial.degree_X_pow]

private lemma degree_one_sub_X_C : (1 - Polynomial.X : ℂ[X]).degree = (1 : WithBot ℕ) := by
  simpa using degree_one_sub_X_pow_C (b := 1) le_rfl

private lemma coe_ps_sum_C {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ((∑ i ∈ s, f i : ℂ[X]) : PowerSeries ℂ) = ∑ i ∈ s, (f i : PowerSeries ℂ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) f s

private lemma coe_ps_prod_C {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ((∏ i ∈ s, f i : ℂ[X]) : PowerSeries ℂ) = ∏ i ∈ s, (f i : PowerSeries ℂ) :=
  map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) f s

private lemma constantCoeff_denom_eq_one {R : Type*} [CommRing R] {k : ℕ}
    (n : Fin k → ℕ) (m r : ℕ) (hn : ∀ j, n j ≠ 0) :
    PowerSeries.constantCoeff
      ((1 - PowerSeries.X : PowerSeries R) ^ m *
        ∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries R) ^ r) = 1 := by
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.constantCoeff_X, sub_zero, one_pow,
    one_mul, map_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp [map_pow, map_sub, map_one, hn j]

/-! ### Section 7.3: Higher-Order Finite-Difference Identity & General Reciprocity Theorem -/

/-- **Eq. `(\ref{poly_W1})` (`main.tex`, line 1460)**: the `(r - 1)`-st backward finite difference
of the polynomial wave `W_1(t)` with step `N = ∏ n_j`,
`poly'(t) = ∑_{q=0}^{r-1} C(r - 1, q) (-1)^q W_1(t - q N)`. -/
noncomputable def polyPrime {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X]) (t : ℚ) : ℚ :=
  ∑ q ∈ Finset.range r,
    (((r - 1).choose q : ℚ) * (-1 : ℚ) ^ q) *
      qpfPolyWave n (fun _ ↦ r) m p (t - ((q * ∏ j, n j : ℕ) : ℚ))

/-- Unfolding identity for `polyPrime`. -/
theorem polyPrime_def {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X]) (t : ℚ) :
    polyPrime n m r p t = ∑ q ∈ Finset.range r,
      (((r - 1).choose q : ℚ) * (-1 : ℚ) ^ q) *
        qpfPolyWave n (fun _ ↦ r) m p (t - ((q * ∏ j, n j : ℕ) : ℚ)) := by rfl

/-- For `r = 1`, `polyPrime n m 1 p t` reduces to `qpfPolyWave n (fun _ ↦ 1) m p t`. -/
theorem polyPrime_r_one {k : ℕ} (n : Fin k → ℕ) (m : ℕ) (p : ℚ[X]) (t : ℚ) :
    polyPrime n m 1 p t = qpfPolyWave n (fun _ ↦ 1) m p t := by
  simp [polyPrime_def]

/-- Polynomial `polyPrimePoly` whose evaluation at `t : ℚ` equals `polyPrime n m r p t`, of
degree strictly less than `m + r * k`. -/
private noncomputable def polyPrimePoly {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X]) : ℚ[X] :=
  ∑ q ∈ Finset.range r,
    Polynomial.C (((r - 1).choose q : ℚ) * (-1 : ℚ) ^ q) *
      ∑ j ∈ Finset.range (m + r * k),
        Polynomial.C (qpfCoeff n (fun _ ↦ r) p j) *
          (choosePoly (m + r * k - j - 1)).comp
            (Polynomial.X - Polynomial.C ((q * ∏ l, n l : ℕ) : ℚ))

private lemma eval_polyPrimePoly {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X]) (t : ℚ) :
    (polyPrimePoly n m r p).eval t = polyPrime n m r p t := by
  have hsumr : ∑ _l : Fin k, r = r * k := by
    simp [Finset.sum_const, smul_eq_mul, mul_comm]
  dsimp only [polyPrimePoly]
  rw [polyPrime_def, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, qpfPolyWave_def, hsumr,
    ← Polynomial.coe_evalRingHom, map_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, eval_choosePoly]

private lemma degree_polyPrimePoly_lt {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X])
    (_hpos : 0 < m + r * k) :
    (polyPrimePoly n m r p).degree < ((m + r * k : ℕ) : WithBot ℕ) := by
  dsimp only [polyPrimePoly]
  refine (Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun q _ ↦ ?_)
  have hcmul : ∀ (a : ℚ) (f : ℚ[X]), (Polynomial.C a * f).degree ≤ f.degree := fun a f ↦ by
    by_cases ha : a = 0
    · simp [ha]
    · rw [Polynomial.degree_mul, Polynomial.degree_C ha, zero_add]
  refine (hcmul _ _).trans_lt ((Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun j hj ↦ ?_))
  have hjlt : j < m + r * k := Finset.mem_range.mp hj
  refine (hcmul _ _).trans_lt ?_
  set f : ℚ[X] := (choosePoly (m + r * k - j - 1)).comp
    (Polynomial.X - Polynomial.C ((q * ∏ l, n l : ℕ) : ℚ))
  by_cases hf0 : f = 0
  · rw [hf0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hf0]
    have hdeg_lin : (Polynomial.X - Polynomial.C ((q * ∏ l, n l : ℕ) : ℚ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le ?_)
      simp only [Polynomial.natDegree_C, Nat.zero_le]
    have hcomp : f.natDegree ≤ (m + r * k - j - 1) * 1 :=
      (Polynomial.natDegree_comp_le).trans
        (Nat.mul_le_mul (natDegree_choosePoly _).le hdeg_lin)
    exact_mod_cast (show f.natDegree < m + r * k by omega)

/-- Core rational generating-function identity for `G(X) = p(X) (1 - X^N)^{r-1} / D(X)`:
`b(t) = poly'(t) + N^{r-1} ∑_j S_{-t}^{(m, r, p)}(A_j; n_j)` holds for ALL `t : ℕ`, AND
`0 = poly'(-t) + N^{r-1} ∑_j S_t^{(m, r, p)}(A_j; n_j)` holds for ALL `1 ≤ t < λ`. -/
private theorem general_reciprocity_core {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : 1 ≤ r)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hlam : p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + r * ∑ j, n j : ℕ) : WithBot ℕ)) :
    (∀ t : ℕ,
      (PowerSeries.coeff t
        (((p.map (algebraMap ℚ ℂ) *
            (1 - Polynomial.X ^ (∏ j, n j)) ^ (r - 1) : ℂ[X]) : PowerSeries ℂ) *
          (((1 - PowerSeries.X : PowerSeries ℂ) ^ m *
            ∏ j : Fin k, (1 - PowerSeries.X ^ n j) ^ r)⁻¹))) =
        (polyPrime n m r p (t : ℚ) : ℂ) +
          ((∏ j, n j : ℂ) ^ (r - 1)) *
            ∑ j : Fin k, genFDS m r p (-(t : ℤ)) (eraseFin j n) (n j)) ∧
    (∀ t : ℕ, 1 ≤ t →
      ((t : ℕ) : WithBot ℕ) + p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
        ((m + r * ∑ j, n j : ℕ) : WithBot ℕ) →
      (polyPrime n m r p (-(t : ℚ)) : ℂ) +
        ((∏ j, n j : ℂ) ^ (r - 1)) *
          ∑ j : Fin k, genFDS m r p (t : ℤ) (eraseFin j n) (n j) = 0) := by
  set N : ℕ := ∏ j : Fin k, n j
  set M : ℕ := m + r * ∑ j : Fin k, n j
  set d : ℕ := m + r * k
  have hNpos : 1 ≤ N := Finset.one_le_prod fun j _ ↦ by have := hn j; omega
  have hsum_r : ∑ _j : Fin k, r = r * k := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_rn : ∑ j : Fin k, r * n j = r * ∑ j : Fin k, n j := by rw [← Finset.mul_sum]
  have hdeg_p : p.degree < ((m + ∑ j : Fin k, r * n j : ℕ) : WithBot ℕ) := by
    rw [hsum_rn]
    exact lt_of_le_of_lt (le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (Nat.zero_le _))) hlam
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hm0 : m = 0 := by omega
    have hk0 : k = 0 := by
      have : r * k = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have hM0 : M = 0 := by
      dsimp only [M]; rw [hm0, zero_add]
      have : ∑ j : Fin k, n j = 0 := by subst hk0; simp
      rw [this, mul_zero]
    have hp0 : p = 0 := by
      by_contra hne
      have hge := Polynomial.zero_le_degree_iff.mpr hne
      have hge' : (0 : WithBot ℕ) ≤ p.degree + (((r - 1) * N : ℕ) : WithBot ℕ) :=
        add_nonneg hge (WithBot.coe_nonneg.mpr (Nat.zero_le _))
      rw [hM0] at hlam
      exact not_lt_of_ge hge' hlam
    subst hp0; subst hm0; subst hk0
    refine ⟨fun t ↦ by simp [polyPrime_def, qpfPolyWave_def, Polynomial.map_zero],
      fun t _ _ ↦ by simp [polyPrime_def, qpfPolyWave_def]⟩
  · -- Expand `polyPrimePoly` in the `choosePoly` basis
    obtain ⟨γ, hγ⟩ := exists_choosePoly_expansion d (polyPrimePoly n m r p)
      (degree_polyPrimePoly_lt n m r p hdpos)
    have hpolyPrime_eq : ∀ x : ℚ,
        polyPrime n m r p x = ∑ l : Fin d, γ l * ratChoose (x + (l.1 : ℚ)) l.1 := fun x ↦ by
      rw [← eval_polyPrimePoly, hγ, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by
        rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, eval_choosePoly]
    -- Define the periodic numerators R_j of degree < n j
    let R : Fin k → ℂ[X] := fun j ↦
      ∑ u ∈ Finset.range (n j),
        Polynomial.C (((N : ℂ) ^ (r - 1)) * genFDS m r p (-(u : ℤ)) (eraseFin j n) (n j)) *
          Polynomial.X ^ u
    have hR_deg : ∀ j : Fin k, (R j).degree < (n j : WithBot ℕ) := fun j ↦ by
      dsimp only [R]
      refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr fun u hu ↦ ?_)
      have hult : u < n j := Finset.mem_range.mp hu
      by_cases hc : ((N : ℂ) ^ (r - 1)) * genFDS m r p (-(u : ℤ)) (eraseFin j n) (n j) = 0
      · simp [hc]
      · rw [Polynomial.degree_mul, Polynomial.degree_C hc, zero_add, Polynomial.degree_X_pow]
        exact WithBot.coe_lt_coe.mpr hult
    have hR_coeff : ∀ (j : Fin k) (u : ℕ), u < n j →
        (R j).coeff u = ((N : ℂ) ^ (r - 1)) * genFDS m r p (-(u : ℤ)) (eraseFin j n) (n j) := by
      intro j u hu
      dsimp only [R]
      have hsc : (∑ v ∈ Finset.range (n j),
          Polynomial.C (((N : ℂ) ^ (r - 1)) * genFDS m r p (-(v : ℤ)) (eraseFin j n) (n j)) *
            Polynomial.X ^ v).coeff u =
          ∑ v ∈ Finset.range (n j),
            (Polynomial.C (((N : ℂ) ^ (r - 1)) * genFDS m r p (-(v : ℤ)) (eraseFin j n) (n j)) *
              Polynomial.X ^ v).coeff u :=
        map_sum (Polynomial.lcoeff ℂ u) _ _
      rw [hsc]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr hu)]
    have hR_mod : ∀ (j : Fin k) (t : ℤ),
        (R j).coeff ((t % (n j : ℤ)).toNat) =
          ((N : ℂ) ^ (r - 1)) * genFDS m r p (-t) (eraseFin j n) (n j) := by
      intro j t
      have hnj1 : 1 ≤ n j := by have := hn j; omega
      have hnjZ : (0 : ℤ) < (n j : ℤ) := Int.natCast_pos.mpr hnj1
      have hlt : (t % (n j : ℤ)).toNat < n j :=
        Int.ofNat_lt.mp ((Int.toNat_of_nonneg (Int.emod_nonneg t (Int.ne_of_gt hnjZ))).symm ▸
          Int.emod_lt_of_pos t hnjZ)
      rw [hR_coeff j _ hlt]
      congr 1
      have hcast : ((t % (n j : ℤ)).toNat : ℤ) = t % (n j : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg t (Int.ne_of_gt hnjZ))
      rw [hcast]
      have hsub : -t = -(t % (n j : ℤ)) + (-(t / (n j : ℤ))) * (n j : ℤ) := by
        linarith [Int.emod_add_mul_ediv t (n j : ℤ)]
      rw [hsub]
      have hper := genFDS_sub_mul_period m r p (-(t % (n j : ℤ))) (t / (n j : ℤ)) (n j : ℤ)
        (eraseFin j n) hnj1 (dvd_refl _)
      simpa [sub_eq_add_neg, neg_mul] using hper.symm
    -- Denominator polynomial D and its factorizations
    let D : ℂ[X] := (1 - Polynomial.X) ^ m * ∏ j : Fin k, (1 - Polynomial.X ^ n j) ^ r
    let D_ps : PowerSeries ℂ :=
      (1 - PowerSeries.X) ^ m * ∏ j : Fin k, (1 - PowerSeries.X ^ n j) ^ r
    have hD_ps : (D : PowerSeries ℂ) = D_ps := by
      simp only [D, D_ps, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, coe_ps_prod_C]
    have hD_deg : D.degree = (M : WithBot ℕ) := by
      dsimp only [D, M]
      rw [Polynomial.degree_mul, Polynomial.degree_pow, degree_one_sub_X_C,
        Polynomial.degree_prod]
      have hsum_deg : ∑ j : Fin k, ((1 - Polynomial.X ^ n j : ℂ[X]) ^ r).degree =
          ((r * ∑ j : Fin k, n j : ℕ) : WithBot ℕ) := by
        rw [Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Polynomial.degree_pow, degree_one_sub_X_pow_C (by have := hn j; omega), nsmul_eq_mul]
        rfl
      rw [hsum_deg, nsmul_eq_mul, mul_one, ← Nat.cast_add]
    have hD_const : PowerSeries.constantCoeff D_ps = 1 :=
      constantCoeff_denom_eq_one n m r fun j ↦ by have := hn j; omega
    have hD_unit : IsUnit D_ps :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD_const]; exact isUnit_one)
    have hD_inv : D_ps * D_ps⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel D_ps (by rw [hD_const]; exact one_ne_zero)
    -- Factor D = (1 - X)^d * U_base and D = (1 - X^{n_j}) * V_j
    let U_base : ℂ[X] := ∏ j : Fin k, (psiPoly ℂ (n j)) ^ r
    have hD_Ubase : D = (1 - Polynomial.X) ^ d * U_base := by
      dsimp only [D, U_base, d]
      have hfac : ∀ j : Fin k, (1 - Polynomial.X ^ n j : ℂ[X]) ^ r =
          (1 - Polynomial.X) ^ r * psiPoly ℂ (n j) ^ r := fun j ↦ by
        rw [← one_sub_X_mul_psiPoly (R := ℂ) (n j), mul_pow]
      simp_rw [hfac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← pow_mul, ← mul_assoc, ← pow_add]
    let U : Fin d → ℂ[X] := fun l ↦ (1 - Polynomial.X) ^ (d - (l.1 + 1)) * U_base
    have hD_U : ∀ l : Fin d, D = (1 - Polynomial.X) ^ (l.1 + 1) * U l := fun l ↦ by
      dsimp only [U]
      rw [hD_Ubase, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by have := l.2; omega)]
    let V : Fin k → ℂ[X] := fun j ↦
      (1 - Polynomial.X) ^ m * (1 - Polynomial.X ^ n j) ^ (r - 1) *
        ∏ l ∈ Finset.univ.erase j, (1 - Polynomial.X ^ n l) ^ r
    have hD_V : ∀ j : Fin k, D = (1 - Polynomial.X ^ n j) * V j := fun j ↦ by
      dsimp only [D, V]
      rw [← Finset.mul_prod_erase Finset.univ (fun l ↦ (1 - Polynomial.X ^ n l : ℂ[X]) ^ r)
        (Finset.mem_univ j), show (1 - Polynomial.X ^ n j : ℂ[X]) ^ r =
        (1 - Polynomial.X ^ n j) * (1 - Polynomial.X ^ n j) ^ (r - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hr]]
      ring
    -- Define the two power series S_L and S_R
    let G_num : ℂ[X] := p.map (algebraMap ℚ ℂ) * (1 - Polynomial.X ^ N) ^ (r - 1)
    let S_L : PowerSeries ℂ := (G_num : PowerSeries ℂ) * D_ps⁻¹
    let S_R : PowerSeries ℂ :=
      PowerSeries.mk (fun t : ℕ ↦ (polyPrime n m r p (t : ℚ) : ℂ) +
        ((N : ℂ) ^ (r - 1)) * ∑ j : Fin k, genFDS m r p (-(t : ℤ)) (eraseFin j n) (n j))
    -- Show D_ps * S_R is a polynomial RHS_poly of degree < M
    let RHS_poly : ℂ[X] :=
      (∑ l : Fin d, Polynomial.C (γ l : ℂ) * U l) + ∑ j : Fin k, R j * V j
    have hD_SR : D_ps * S_R = (RHS_poly : PowerSeries ℂ) := by
      have hSR_split : S_R =
          (∑ l : Fin d, PowerSeries.C (γ l : ℂ) *
            PowerSeries.mk (fun t : ℕ ↦ (ratChoose ((t : ℚ) + (l.1 : ℚ)) l.1 : ℂ))) +
          ∑ j : Fin k, PowerSeries.mk (fun t : ℕ ↦ (R j).coeff (t % n j)) := by
        ext t
        rw [PowerSeries.coeff_mk, map_add, map_sum, map_sum]
        simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        rw [hpolyPrime_eq (t : ℚ), Rat.cast_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun l _ ↦ by rw [Rat.cast_mul]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmod_nat : (((t : ℤ) % (n j : ℤ)).toNat) = t % n j := by
            rw [← Int.natCast_emod, Int.toNat_natCast]
          rw [← hmod_nat, hR_mod j (t : ℤ)]
      rw [hSR_split, mul_add, Finset.mul_sum, Finset.mul_sum]
      dsimp only [RHS_poly]
      rw [Polynomial.coe_add, coe_ps_sum_C, coe_ps_sum_C]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hDU_ps : D_ps = (1 - PowerSeries.X) ^ (l.1 + 1) * (U l : PowerSeries ℂ) := by
          rw [← hD_ps, hD_U l, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_X]
        rw [hDU_ps]
        conv_rhs => rw [Polynomial.coe_mul, Polynomial.coe_C]
        calc ((1 - PowerSeries.X) ^ (l.1 + 1) * (U l : PowerSeries ℂ)) *
              (PowerSeries.C (γ l : ℂ) *
                PowerSeries.mk (fun t : ℕ ↦ (ratChoose ((t : ℚ) + (l.1 : ℚ)) l.1 : ℂ)))
            = PowerSeries.C (γ l : ℂ) * (U l : PowerSeries ℂ) *
                ((1 - PowerSeries.X) ^ (l.1 + 1) *
                  PowerSeries.mk (fun t : ℕ ↦ (ratChoose ((t : ℚ) + (l.1 : ℚ)) l.1 : ℂ))) := by
              ring
          _ = PowerSeries.C (γ l : ℂ) * (U l : PowerSeries ℂ) := by
              rw [one_sub_X_pow_mul_mk_ratChoose, mul_one]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hDV_ps : D_ps = (1 - PowerSeries.X ^ n j) * (V j : PowerSeries ℂ) := by
          rw [← hD_ps, hD_V j, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
            Polynomial.coe_pow, Polynomial.coe_X]
        rw [hDV_ps]
        conv_rhs => rw [Polynomial.coe_mul]
        calc ((1 - PowerSeries.X ^ n j) * (V j : PowerSeries ℂ)) *
              PowerSeries.mk (fun t : ℕ ↦ (R j).coeff (t % n j))
            = ((1 - PowerSeries.X ^ n j) *
                PowerSeries.mk (fun t : ℕ ↦ (R j).coeff (t % n j))) * (V j : PowerSeries ℂ) := by
              ring
          _ = (R j : PowerSeries ℂ) * (V j : PowerSeries ℂ) := by
              rw [one_sub_X_pow_mul_mk_periodic (by have := hn j; omega) (R j) (hR_deg j)]
    -- Check that S_L and S_R agree for all t ≥ (r - 1) * N
    have hcoeff_ge : ∀ t : ℕ, (r - 1) * N ≤ t →
        PowerSeries.coeff t S_L = PowerSeries.coeff t S_R := by
      intro t ht
      have hSL_eq : S_L = ((1 - PowerSeries.X ^ N : PowerSeries ℂ) ^ (r - 1)) *
          ((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹) := by
        dsimp only [S_L, G_num]
        rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
          Polynomial.coe_pow, Polynomial.coe_X]; ring
      have hF_coeff : ∀ u : ℕ,
          PowerSeries.coeff u ((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹) =
            (ratGenCoeff n (fun _ ↦ r) m p u : ℂ) := fun u ↦ by
        have hrat_eq : ((ratGenSeries n (fun _ ↦ r) m p).map (algebraMap ℚ ℂ)) =
            (p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹ := by
          apply hD_unit.mul_left_cancel
          have hmul_Q : (1 - PowerSeries.X : PowerSeries ℚ) ^ m *
              (∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) *
              ratGenSeries n (fun _ ↦ r) m p = (p : PowerSeries ℚ) := by
            rw [ratGenSeries_def, mul_comm, mul_assoc]
            have hconst : PowerSeries.constantCoeff
                ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
                  ∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) = 1 :=
              constantCoeff_denom_eq_one n m r fun j ↦ by have := hn j; omega
            rw [PowerSeries.inv_mul_cancel _ (by rw [hconst]; exact one_ne_zero), mul_one]
          have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hmul_Q
          have hp_map : PowerSeries.map (algebraMap ℚ ℂ) (p : PowerSeries ℚ) =
              (p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) := by
            ext c; simp
          have hD_map : PowerSeries.map (algebraMap ℚ ℂ)
              ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
                ∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) = D_ps := by
            simp only [D_ps, map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.map_X]
          rw [map_mul, hD_map, hp_map] at hmap
          rw [hmap, mul_left_comm, hD_inv, mul_one]
        rw [← hrat_eq, PowerSeries.coeff_map, ratGenCoeff_def]; rfl
      have hbinom : (1 - PowerSeries.X ^ N : PowerSeries ℂ) ^ (r - 1) =
          ∑ q ∈ Finset.range r,
            PowerSeries.C (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) *
              PowerSeries.X ^ (q * N) := by
        rw [sub_eq_add_neg, add_comm, add_pow, show r = (r - 1) + 1 by omega]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm N q]
        simp only [map_mul, map_natCast, map_pow, map_neg, map_one]
        ring
      rw [hSL_eq, hbinom, Finset.sum_mul, map_sum]
      have hSL_sum : ∑ q ∈ Finset.range r,
            PowerSeries.coeff t
              (PowerSeries.C (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) * PowerSeries.X ^ (q * N) *
                ((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹)) =
          ∑ q ∈ Finset.range r,
            (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) *
              (ratGenCoeff n (fun _ ↦ r) m p (t - q * N) : ℂ) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqle : q * N ≤ t := by
          have hqlt : q < r := Finset.mem_range.mp hq
          exact (Nat.mul_le_mul_right N (by omega : q ≤ r - 1)).trans ht
        rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hqle,
          hF_coeff]
      rw [hSL_sum]
      have hr1 : ∀ j : Fin k, 1 ≤ (fun _ : Fin k ↦ r) j := fun _ ↦ hr
      simp_rw [ratGenCoeff_eq_wave_decomp n (fun _ ↦ r) m p hn hr1 hcop hdeg_p, Rat.cast_add,
        Rat.cast_sum, mul_add, Finset.sum_add_distrib]
      rw [PowerSeries.coeff_mk]
      congr 1
      · rw [polyPrime_def, Rat.cast_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqle : q * N ≤ t := by
          have hqlt : q < r := Finset.mem_range.mp hq
          exact (Nat.mul_le_mul_right N (by omega : q ≤ r - 1)).trans ht
        rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
          Nat.cast_sub hqle]
      · simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        obtain ⟨α, hper, hdecomp, htop⟩ := sylvesterWave_quasiPoly n (fun _ ↦ r) m p j hn hr1 hcop
        have hper_N : ∀ (s : Fin r) (u : ℤ) (q : ℕ),
            α s (u - ((q * N : ℕ) : ℤ)) = α s u := by
          intro s u q
          have hdvd : (n j : ℤ) ∣ (q * N : ℕ) :=
            Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right
              (Finset.dvd_prod_of_mem n (Finset.mem_univ j)) q)
          obtain ⟨c, hc⟩ := hdvd
          have hmul : ∀ m0 : ℤ, ∀ v : ℤ, α s (v + m0 * (n j : ℤ)) = α s v := by
            intro m0
            induction m0 using Int.induction_on with
            | zero => intro v; simp
            | succ a ih =>
              intro v
              rw [show v + ((a : ℤ) + 1) * (n j : ℤ) = (v + (a : ℤ) * (n j : ℤ)) + (n j : ℤ) by
                ring, hper, ih]
            | pred a ih =>
              intro v
              rw [← hper s (v + (-(a : ℤ) - 1) * (n j : ℤ)),
                show v + (-(a : ℤ) - 1) * (n j : ℤ) + (n j : ℤ) = v + (-(a : ℤ)) * (n j : ℤ) by
                  ring, ih]
          rw [show u - ((q * N : ℕ) : ℤ) = u + (-c) * (n j : ℤ) by linarith [hc], hmul]
        have hterm_q : ∀ q ∈ Finset.range r,
            (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) *
              (sylvesterWave n (fun _ ↦ r) m p j (t - q * N) : ℂ) =
            ∑ s : Fin r, α s (t : ℤ) *
              (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q *
                ((t : ℂ) - (q : ℂ) * (N : ℂ)) ^ (s : ℕ)) := by
          intro q hq
          have hqle : q * N ≤ t := by
            have hqlt : q < r := Finset.mem_range.mp hq
            exact (Nat.mul_le_mul_right N (by omega : q ≤ r - 1)).trans ht
          rw [hdecomp (t - q * N), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Int.ofNat_sub hqle, hper_N s (t : ℤ) q, Nat.cast_sub hqle, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hterm_q, Finset.sum_comm]
        let top : Fin r := ⟨r - 1, by omega⟩
        rw [Finset.sum_eq_single top]
        · rw [← Finset.mul_sum, htop (t : ℤ), waveLeadingCoeff_eq_genFDS]
          have hbin := sum_choose_neg_one_pow_mul_sub_pow_eq_factorial
            (R := ℂ) (r := r) (s := r - 1) hr rfl (t : ℂ) (N : ℂ)
          rw [hbin]
          have hfac : ((r - 1).factorial : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hfac]
        · intro s _ hsne
          rw [← Finset.mul_sum]
          have hslt : (s : ℕ) < r - 1 := by
            have h1 := s.2
            have h2 : s.1 ≠ r - 1 := fun h ↦ hsne (Fin.ext h)
            omega
          have hbin := sum_choose_neg_one_pow_mul_sub_pow_eq_zero (R := ℂ) (r := r) (s := s.1)
            hr hslt (t : ℂ) (N : ℂ)
          rw [hbin, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ top) hnot
    -- Therefore S_L - S_R is a polynomial E, and D * E = G_num - RHS_poly has degree < M = deg D,
    -- hence E = 0, giving the exact polynomial identity G_num = RHS_poly!
    let E : ℂ[X] := ∑ t ∈ Finset.range ((r - 1) * N),
      Polynomial.C (PowerSeries.coeff t (S_L - S_R)) * Polynomial.X ^ t
    have hE_ps : (E : PowerSeries ℂ) = S_L - S_R := by
      ext t
      rw [Polynomial.coeff_coe]
      have hsc : E.coeff t = ∑ u ∈ Finset.range ((r - 1) * N),
          (Polynomial.C (PowerSeries.coeff u (S_L - S_R)) * Polynomial.X ^ u).coeff t :=
        map_sum (Polynomial.lcoeff ℂ t) _ _
      rw [hsc]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      split_ifs with ht
      · rfl
      · have hge : (r - 1) * N ≤ t := by rw [Finset.mem_range] at ht; omega
        rw [map_sub, hcoeff_ge t hge, sub_self]
    have hDE : D * E = G_num - RHS_poly := by
      apply Polynomial.coe_injective
      rw [Polynomial.coe_mul, hD_ps, hE_ps, mul_sub, hD_SR, Polynomial.coe_sub]
      congr 1
      dsimp only [S_L]
      rw [← mul_assoc, mul_comm D_ps, mul_assoc, hD_inv, mul_one]
    have hGnum_deg : G_num.degree < (M : WithBot ℕ) := by
      dsimp only [G_num]
      have h1 : (p.map (algebraMap ℚ ℂ)).degree ≤ p.degree := Polynomial.degree_map_le
      have h2 : ((1 - Polynomial.X ^ N : ℂ[X]) ^ (r - 1)).degree =
          (((r - 1) * N : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_pow, degree_one_sub_X_pow_C hNpos, nsmul_eq_mul]; rfl
      exact (Polynomial.degree_mul_le _ _).trans_lt
        ((add_le_add h1 h2.le).trans_lt hlam)
    have hRHS_deg : RHS_poly.degree < (M : WithBot ℕ) := by
      dsimp only [RHS_poly]
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe M)).mpr fun l _ ↦ ?_)
        have hU_deg : (U l).degree < (M : WithBot ℕ) := by
          have hDU := congrArg Polynomial.degree (hD_U l)
          rw [hD_deg, Polynomial.degree_mul, Polynomial.degree_pow,
            degree_one_sub_X_C, nsmul_eq_mul, mul_one] at hDU
          by_cases hU0 : U l = 0
          · rw [hU0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe M
          · rw [Polynomial.degree_eq_natDegree hU0] at hDU ⊢
            have heq : M = l.1 + 1 + (U l).natDegree := by exact_mod_cast hDU
            exact_mod_cast (show (U l).natDegree < M by omega)
        by_cases hc : (γ l : ℂ) = 0
        · simp [hc]
        · rw [Polynomial.degree_mul, Polynomial.degree_C hc, zero_add]; exact hU_deg
      · refine (Polynomial.degree_sum_le _ _).trans_lt
          ((Finset.sup_lt_iff (WithBot.bot_lt_coe M)).mpr fun j _ ↦ ?_)
        have hV_deg : (V j).degree = ((M - n j : ℕ) : WithBot ℕ) := by
          have hDV := congrArg Polynomial.degree (hD_V j)
          rw [hD_deg, Polynomial.degree_mul, degree_one_sub_X_pow_C (by have := hn j; omega)] at hDV
          by_cases hV0 : V j = 0
          · rw [hV0, Polynomial.degree_zero, WithBot.add_bot] at hDV
            exact absurd hDV WithBot.coe_ne_bot
          · rw [Polynomial.degree_eq_natDegree hV0] at hDV ⊢
            have heq : M = n j + (V j).natDegree := by exact_mod_cast hDV
            exact_mod_cast (show (V j).natDegree = M - n j by omega)
        have hnjle : n j ≤ M := by
          have hle1 : n j ≤ ∑ l : Fin k, n l :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          have hle2 : ∑ l : Fin k, n l ≤ r * ∑ l : Fin k, n l := Nat.le_mul_of_pos_left _ hr
          dsimp only [M]; omega
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        rw [hV_deg]
        refine (WithBot.add_lt_add_right WithBot.coe_ne_bot (hR_deg j)).trans_eq ?_
        change ((n j + (M - n j) : ℕ) : WithBot ℕ) = (M : WithBot ℕ)
        rw [Nat.add_sub_of_le hnjle]
    have hE0 : E = 0 := by
      by_contra hEne
      have hdeg_DE : (D * E).degree = (M : WithBot ℕ) + E.degree := by
        rw [Polynomial.degree_mul, hD_deg]
      have hdeg_lt : (D * E).degree < (M : WithBot ℕ) := by
        rw [hDE]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hGnum_deg hRHS_deg)
      rw [hdeg_DE] at hdeg_lt
      exact not_le_of_gt hdeg_lt (le_add_of_nonneg_right (Polynomial.zero_le_degree_iff.mpr hEne))
    have hSL_eq_SR : S_L = S_R := sub_eq_zero.mp (by rw [← hE_ps, hE0, Polynomial.coe_zero])
    have hpoly_id : G_num = RHS_poly := sub_eq_zero.mp (by rw [← hDE, hE0, mul_zero])
    -- Part 1: exact identity for all t : ℕ!
    refine ⟨fun t ↦ by
      simpa [S_L, S_R, G_num, D_ps, N] using congrArg (PowerSeries.coeff t) hSL_eq_SR, ?_⟩
    -- Part 2: apply revPoly M to `G_num = RHS_poly` via `aeval_inv_eq_revPoly`!
    intro t ht1 htlam
    have hX : (RatFunc.X : RatFunc ℂ) ≠ 0 := RatFunc.X_ne_zero
    have hD_rf_ne : algebraMap ℂ[X] (RatFunc ℂ) D ≠ 0 := by
      apply RatFunc.algebraMap_ne_zero
      intro h0; rw [h0, Polynomial.degree_zero] at hD_deg; exact WithBot.bot_ne_coe hD_deg
    have hrev_D : (RatFunc.X : RatFunc ℂ) ^ M *
        Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) D =
        (-1 : RatFunc ℂ) ^ d * algebraMap ℂ[X] (RatFunc ℂ) D := by
      dsimp only [D, M, d]
      rw [pow_add, map_mul, map_pow, map_prod, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
      have h1 : (RatFunc.X : RatFunc ℂ) ^ m *
          Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ m =
          (-1 : RatFunc ℂ) ^ m * algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ m) := by
        rw [← mul_pow, aeval_inv_one_sub_X, neg_eq_neg_one_mul, mul_pow, map_pow]
      have h2 : (∏ j : Fin k, (RatFunc.X : RatFunc ℂ) ^ (r * n j)) *
          (∏ j : Fin k,
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) ((1 - Polynomial.X ^ n j : ℂ[X]) ^ r)) =
          (-1 : RatFunc ℂ) ^ (r * k) *
            algebraMap ℂ[X] (RatFunc ℂ) (∏ j : Fin k, (1 - Polynomial.X ^ n j) ^ r) := by
        rw [← Finset.prod_mul_distrib, map_prod]
        have hterm : ∀ j : Fin k, (RatFunc.X : RatFunc ℂ) ^ (r * n j) *
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) ((1 - Polynomial.X ^ n j : ℂ[X]) ^ r) =
            (-1 : RatFunc ℂ) ^ r * algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X ^ n j) ^ r) := by
          intro j
          rw [mul_comm r (n j), pow_mul, map_pow, ← mul_pow, aeval_inv_one_sub_X_pow,
            neg_eq_neg_one_mul, mul_pow, map_pow]
        simp_rw [hterm]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]
      calc (RatFunc.X : RatFunc ℂ) ^ m *
            (∏ j : Fin k, (RatFunc.X : RatFunc ℂ) ^ (r * n j)) *
            (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ m *
              ∏ j : Fin k,
                Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) ((1 - Polynomial.X ^ n j : ℂ[X]) ^ r))
          = ((RatFunc.X : RatFunc ℂ) ^ m *
              Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ m) *
            ((∏ j : Fin k, (RatFunc.X : RatFunc ℂ) ^ (r * n j)) *
              ∏ j : Fin k,
                Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹)
                  ((1 - Polynomial.X ^ n j : ℂ[X]) ^ r)) := by ring
        _ = ((-1 : RatFunc ℂ) ^ m * algebraMap ℂ[X] (RatFunc ℂ) ((1 - Polynomial.X) ^ m)) *
            ((-1 : RatFunc ℂ) ^ (r * k) *
              algebraMap ℂ[X] (RatFunc ℂ) (∏ j : Fin k, (1 - Polynomial.X ^ n j) ^ r)) := by
            rw [h1, h2]
        _ = (-1 : RatFunc ℂ) ^ (m + r * k) *
            algebraMap ℂ[X] (RatFunc ℂ)
              ((1 - Polynomial.X) ^ m * ∏ j : Fin k, (1 - Polynomial.X ^ n j) ^ r) := by
            rw [pow_add, map_mul]; ring
    -- Build the reversed polynomial identity in `ℂ[X]` via `RatFunc.algebraMap_injective`
    have hrev_poly : Polynomial.C ((-1 : ℂ) ^ (d + 1)) * revPoly M G_num =
        (∑ l : Fin d, Polynomial.C ((γ l : ℂ) * (-1 : ℂ) ^ l.1) * Polynomial.X ^ (l.1 + 1) * U l) +
          ∑ j : Fin k, revPoly (n j) (R j) * V j := by
      apply RatFunc.algebraMap_injective ℂ
      have hmap_id := congrArg (fun q : ℂ[X] ↦
        (-1 : RatFunc ℂ) ^ (d + 1) * ((RatFunc.X : RatFunc ℂ) ^ M *
          Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) q)) hpoly_id
      rw [aeval_inv_eq_revPoly G_num hGnum_deg.le] at hmap_id
      have hLHS : algebraMap ℂ[X] (RatFunc ℂ)
            (Polynomial.C ((-1 : ℂ) ^ (d + 1)) * revPoly M G_num) =
          (-1 : RatFunc ℂ) ^ (d + 1) * algebraMap ℂ[X] (RatFunc ℂ) (revPoly M G_num) := by
        simp [map_mul, map_pow]
      rw [hLHS, hmap_id]
      dsimp only [RHS_poly]
      simp only [map_add, map_sum, Finset.mul_sum, mul_add]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have h1X_ne : (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) : RatFunc ℂ) ≠ 0 := by
          apply RatFunc.algebraMap_ne_zero; intro h0
          have hc := congrArg (Polynomial.eval (0 : ℂ)) h0; simp at hc
        have haeval_1X_ne :
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ≠ 0 := by
          intro h0; have h := aeval_inv_one_sub_X; rw [h0, mul_zero] at h
          exact h1X_ne (neg_eq_zero.mp h.symm)
        have hDU_aeval : Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) D =
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1) *
              Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l) := by
          rw [hD_U l, map_mul, map_pow]
        have hU_aeval : (RatFunc.X : RatFunc ℂ) ^ M *
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l) =
            (-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
              algebraMap ℂ[X] (RatFunc ℂ) (U l) := by
          apply mul_left_cancel₀ (pow_ne_zero (l.1 + 1) haeval_1X_ne)
          calc Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1) *
                ((RatFunc.X : RatFunc ℂ) ^ M *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l))
              = (RatFunc.X : RatFunc ℂ) ^ M *
                  (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^
                      (l.1 + 1) *
                    Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l)) := by ring
            _ = (RatFunc.X : RatFunc ℂ) ^ M *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) D := by rw [← hDU_aeval]
            _ = (-1 : RatFunc ℂ) ^ d * algebraMap ℂ[X] (RatFunc ℂ) D := hrev_D
            _ = (-1 : RatFunc ℂ) ^ d *
                  (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) ^ (l.1 + 1) *
                    algebraMap ℂ[X] (RatFunc ℂ) (U l)) := by rw [hD_U l, map_mul, map_pow]
            _ = Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1) *
                  ((-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
                    algebraMap ℂ[X] (RatFunc ℂ) (U l)) := by
              have hpow : (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹)
                    (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1) =
                  (-1 : RatFunc ℂ) ^ (l.1 + 1) *
                    algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) ^ (l.1 + 1) := by
                rw [← mul_pow, aeval_inv_one_sub_X, neg_eq_neg_one_mul, mul_pow]
              have hsign_d : (-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (-1 : RatFunc ℂ) ^ (l.1 + 1) =
                  (-1 : RatFunc ℂ) ^ d := by
                rw [← pow_add, show d + l.1 + 1 + (l.1 + 1) = d + 2 * (l.1 + 1) by omega,
                  pow_add, pow_mul, show (-1 : RatFunc ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
              calc (-1 : RatFunc ℂ) ^ d *
                    (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) ^ (l.1 + 1) *
                      algebraMap ℂ[X] (RatFunc ℂ) (U l))
                  = ((-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (-1 : RatFunc ℂ) ^ (l.1 + 1)) *
                      (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) ^ (l.1 + 1) *
                        algebraMap ℂ[X] (RatFunc ℂ) (U l)) := by rw [hsign_d]
                _ = (-1 : RatFunc ℂ) ^ (d + l.1 + 1) *
                      ((-1 : RatFunc ℂ) ^ (l.1 + 1) *
                        algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X) ^ (l.1 + 1)) *
                      algebraMap ℂ[X] (RatFunc ℂ) (U l) := by ring
                _ = (-1 : RatFunc ℂ) ^ (d + l.1 + 1) *
                      ((RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
                        Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹)
                          (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1)) *
                      algebraMap ℂ[X] (RatFunc ℂ) (U l) := by rw [← hpow]
                _ = Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹)
                      (1 - Polynomial.X : ℂ[X]) ^ (l.1 + 1) *
                    ((-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
                      algebraMap ℂ[X] (RatFunc ℂ) (U l)) := by ring
        have hneg_sq : (-1 : RatFunc ℂ) ^ (d + 1) * (-1 : RatFunc ℂ) ^ (d + l.1 + 1) =
            (-1 : RatFunc ℂ) ^ l.1 := by
          rw [← pow_add, show d + 1 + (d + l.1 + 1) = 2 * (d + 1) + l.1 by omega, pow_add,
            pow_mul, show (-1 : RatFunc ℂ) ^ 2 = 1 by norm_num, one_pow, one_mul]
        conv_lhs => rw [map_mul, Polynomial.aeval_C]
        conv_rhs => rw [map_mul, map_mul, map_pow, RatFunc.algebraMap_X]
        calc (-1 : RatFunc ℂ) ^ (d + 1) *
              ((RatFunc.X : RatFunc ℂ) ^ M *
                (algebraMap ℂ (RatFunc ℂ) (γ l : ℂ) *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l)))
            = (-1 : RatFunc ℂ) ^ (d + 1) * algebraMap ℂ (RatFunc ℂ) (γ l : ℂ) *
                ((RatFunc.X : RatFunc ℂ) ^ M *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (U l)) := by ring
          _ = (-1 : RatFunc ℂ) ^ (d + 1) * algebraMap ℂ (RatFunc ℂ) (γ l : ℂ) *
                ((-1 : RatFunc ℂ) ^ (d + l.1 + 1) * (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) *
                  algebraMap ℂ[X] (RatFunc ℂ) (U l)) := by rw [hU_aeval]
          _ = algebraMap ℂ (RatFunc ℂ) (γ l : ℂ) *
                ((-1 : RatFunc ℂ) ^ (d + 1) * (-1 : RatFunc ℂ) ^ (d + l.1 + 1)) *
                (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) * algebraMap ℂ[X] (RatFunc ℂ) (U l) := by ring
          _ = algebraMap ℂ (RatFunc ℂ) (γ l : ℂ) * (-1 : RatFunc ℂ) ^ l.1 *
                (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) * algebraMap ℂ[X] (RatFunc ℂ) (U l) := by
              rw [hneg_sq]
          _ = algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C ((γ l : ℂ) * (-1 : ℂ) ^ l.1)) *
                (RatFunc.X : RatFunc ℂ) ^ (l.1 + 1) * algebraMap ℂ[X] (RatFunc ℂ) (U l) := by
              simp [RatFunc.algebraMap_C, map_mul, map_pow]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have h1Xnj_ne :
            (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ n j) : RatFunc ℂ) ≠ 0 := by
          apply RatFunc.algebraMap_ne_zero; intro h0
          have hdeg := degree_one_sub_X_pow_C (b := n j) (by have := hn j; omega)
          rw [h0, Polynomial.degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
        have haeval_1Xnj_ne :
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X]) ≠ 0 := by
          intro h0; have h := aeval_inv_one_sub_X_pow (n j); rw [h0, mul_zero] at h
          exact h1Xnj_ne (neg_eq_zero.mp h.symm)
        have hDV_aeval : Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) D =
            Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X]) *
              Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (V j) := by
          rw [hD_V j, map_mul]
        have hRV : (-1 : RatFunc ℂ) ^ (d + 1) * ((RatFunc.X : RatFunc ℂ) ^ M *
              (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (R j) *
                Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (V j))) =
            algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
              algebraMap ℂ[X] (RatFunc ℂ) (V j) := by
          apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (n j) hX) haeval_1Xnj_ne)
          have h1 : (RatFunc.X : RatFunc ℂ) ^ n j *
              Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X]) =
              -(algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ n j)) :=
            aeval_inv_one_sub_X_pow (n j)
          calc ((RatFunc.X : RatFunc ℂ) ^ n j *
                Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X])) *
                ((-1 : RatFunc ℂ) ^ (d + 1) * ((RatFunc.X : RatFunc ℂ) ^ M *
                  (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (R j) *
                    Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (V j))))
              = (-1 : RatFunc ℂ) ^ (d + 1) *
                  ((RatFunc.X : RatFunc ℂ) ^ n j *
                    Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (R j)) *
                  ((RatFunc.X : RatFunc ℂ) ^ M *
                    (Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X]) *
                      Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (V j))) := by ring
            _ = (-1 : RatFunc ℂ) ^ (d + 1) *
                  algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                  ((RatFunc.X : RatFunc ℂ) ^ M *
                    Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) D) := by
                rw [aeval_inv_eq_revPoly (R j) (hR_deg j).le, ← hDV_aeval]
            _ = (-1 : RatFunc ℂ) ^ (d + 1) *
                  algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                  ((-1 : RatFunc ℂ) ^ d * algebraMap ℂ[X] (RatFunc ℂ) D) := by rw [hrev_D]
            _ = (-(algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ n j))) *
                  (algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                    algebraMap ℂ[X] (RatFunc ℂ) (V j)) := by
                rw [hD_V j, map_mul]
                have hsign : (-1 : RatFunc ℂ) ^ (d + 1) * (-1 : RatFunc ℂ) ^ d = -1 := by
                  rw [← pow_add, show d + 1 + d = 2 * d + 1 by omega, pow_succ, pow_mul]
                  norm_num
                calc (-1 : RatFunc ℂ) ^ (d + 1) *
                      algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                      ((-1 : RatFunc ℂ) ^ d *
                        (algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ n j) *
                          algebraMap ℂ[X] (RatFunc ℂ) (V j)))
                    = ((-1 : RatFunc ℂ) ^ (d + 1) * (-1 : RatFunc ℂ) ^ d) *
                        algebraMap ℂ[X] (RatFunc ℂ) (1 - Polynomial.X ^ n j) *
                        (algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                          algebraMap ℂ[X] (RatFunc ℂ) (V j)) := by ring
                  _ = _ := by rw [hsign]; ring
            _ = ((RatFunc.X : RatFunc ℂ) ^ n j *
                  Polynomial.aeval ((RatFunc.X : RatFunc ℂ)⁻¹) (1 - Polynomial.X ^ n j : ℂ[X])) *
                  (algebraMap ℂ[X] (RatFunc ℂ) (revPoly (n j) (R j)) *
                    algebraMap ℂ[X] (RatFunc ℂ) (V j)) := by rw [h1]
        conv_lhs => rw [map_mul]
        conv_rhs => rw [map_mul]
        exact hRV
    -- Cast `hrev_poly` to `PowerSeries ℂ` and compare with the backward series `S_back`!
    let S_back : PowerSeries ℂ :=
      PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
        (polyPrime n m r p (-(u : ℚ)) : ℂ) +
          ((N : ℂ) ^ (r - 1)) * ∑ j : Fin k, genFDS m r p (u : ℤ) (eraseFin j n) (n j))
    have hD_Sback : D_ps * S_back =
        ((Polynomial.C ((-1 : ℂ) ^ (d + 1)) * revPoly M G_num : ℂ[X]) : PowerSeries ℂ) := by
      rw [hrev_poly, Polynomial.coe_add, coe_ps_sum_C, coe_ps_sum_C]
      have hSback_split : S_back =
          (∑ l : Fin d, PowerSeries.C (γ l : ℂ) *
            PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
              (ratChoose (-(u : ℚ) + (l.1 : ℚ)) l.1 : ℂ))) +
          ∑ j : Fin k, PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
            (R j).coeff (((-(u : ℤ)) % (n j : ℤ)).toNat)) := by
        ext u
        rw [PowerSeries.coeff_mk, map_add, map_sum, map_sum]
        simp_rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
        by_cases hu0 : u = 0
        · simp [hu0]
        · simp only [ite_eq_right hu0, hpolyPrime_eq (-(u : ℚ)), Rat.cast_sum, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun l _ ↦ by rw [Rat.cast_mul]
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hR_mod j (-(u : ℤ)), neg_neg]
      rw [hSback_split, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hDU_ps : D_ps = (1 - PowerSeries.X) ^ (l.1 + 1) * (U l : PowerSeries ℂ) := by
          rw [← hD_ps, hD_U l, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
            Polynomial.coe_one, Polynomial.coe_X]
        rw [hDU_ps]
        conv_rhs =>
          rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
            Polynomial.coe_X]
        calc ((1 - PowerSeries.X) ^ (l.1 + 1) * (U l : PowerSeries ℂ)) *
              (PowerSeries.C (γ l : ℂ) *
                PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
                  (ratChoose (-(u : ℚ) + (l.1 : ℚ)) l.1 : ℂ)))
            = PowerSeries.C (γ l : ℂ) *
                ((1 - PowerSeries.X) ^ (l.1 + 1) *
                  PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
                    (ratChoose (-(u : ℚ) + (l.1 : ℚ)) l.1 : ℂ))) *
                (U l : PowerSeries ℂ) := by ring
          _ = PowerSeries.C (γ l : ℂ) *
                (PowerSeries.C ((-1 : ℂ) ^ l.1) * PowerSeries.X ^ (l.1 + 1)) *
                (U l : PowerSeries ℂ) := by rw [one_sub_X_pow_mul_mk_ratChoose_neg]
          _ = PowerSeries.C ((γ l : ℂ) * (-1 : ℂ) ^ l.1) * PowerSeries.X ^ (l.1 + 1) *
                (U l : PowerSeries ℂ) := by rw [map_mul]; ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hDV_ps : D_ps = (1 - PowerSeries.X ^ n j) * (V j : PowerSeries ℂ) := by
          rw [← hD_ps, hD_V j, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
            Polynomial.coe_pow, Polynomial.coe_X]
        rw [hDV_ps]
        conv_rhs => rw [Polynomial.coe_mul]
        calc ((1 - PowerSeries.X ^ n j) * (V j : PowerSeries ℂ)) *
              PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
                (R j).coeff (((-(u : ℤ)) % (n j : ℤ)).toNat))
            = ((1 - PowerSeries.X ^ n j) *
                PowerSeries.mk (fun u : ℕ ↦ if u = 0 then (0 : ℂ) else
                  (R j).coeff (((-(u : ℤ)) % (n j : ℤ)).toNat))) *
                (V j : PowerSeries ℂ) := by ring
          _ = (revPoly (n j) (R j) : PowerSeries ℂ) * (V j : PowerSeries ℂ) := by
              rw [one_sub_X_pow_mul_mk_periodic_neg (by have := hn j; omega) (R j) (hR_deg j)]
    have hSback_eq : S_back =
        ((Polynomial.C ((-1 : ℂ) ^ (d + 1)) * revPoly M G_num : ℂ[X]) : PowerSeries ℂ) *
          D_ps⁻¹ := by
      apply hD_unit.mul_left_cancel
      rw [hD_Sback, ← mul_assoc, mul_comm D_ps, mul_assoc, hD_inv, mul_one]
    have hcoeff_t := congrArg (PowerSeries.coeff t) hSback_eq
    have htne0 : t ≠ 0 := by omega
    rw [PowerSeries.coeff_mk, ite_eq_right htne0, PowerSeries.coeff_mul] at hcoeff_t
    have hNcast : (N : ℂ) = ∏ j : Fin k, (n j : ℂ) := by simp [N]
    rw [← hNcast, hcoeff_t]
    refine Finset.sum_eq_zero fun uv huv ↦ ?_
    rw [Finset.mem_antidiagonal] at huv
    rw [Polynomial.coeff_coe, Polynomial.coeff_C_mul]
    have huv1_le : uv.1 ≤ t := by omega
    by_cases hp0 : p = 0
    · have hG0 : G_num = 0 := by simp [G_num, hp0]
      have hrev0 : (revPoly M G_num).coeff uv.1 = 0 := by
        dsimp only [revPoly]; simp [hG0]
      rw [hrev0, mul_zero, zero_mul]
    · have hGdeg_le : G_num.degree ≤ ((p.natDegree + (r - 1) * N : ℕ) : WithBot ℕ) := by
        dsimp only [G_num]
        have h1 : (p.map (algebraMap ℚ ℂ)).degree ≤ (p.natDegree : WithBot ℕ) :=
          Polynomial.degree_map_le.trans (Polynomial.degree_le_natDegree)
        have h2 : ((1 - Polynomial.X ^ N : ℂ[X]) ^ (r - 1)).degree =
            (((r - 1) * N : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_pow, degree_one_sub_X_pow_C hNpos, nsmul_eq_mul]; rfl
        rw [Nat.cast_add]
        exact (Polynomial.degree_mul_le _ _).trans (add_le_add h1 h2.le)
      rw [Polynomial.degree_eq_natDegree hp0, ← Nat.cast_add, ← Nat.cast_add] at htlam
      have hlt_nat : t + p.natDegree + (r - 1) * N < M := WithBot.coe_lt_coe.mp htlam
      have huv1_leM : uv.1 ≤ M := by omega
      rw [coeff_revPoly G_num huv1_leM,
        Polynomial.coeff_eq_zero_of_degree_lt
          (hGdeg_le.trans_lt (Nat.cast_lt.mpr (by omega))),
        mul_zero, zero_mul]

/-- **Eq. `(\ref{higher_order_reciprocity})` (`main.tex`, line 1456)**: for pairwise coprime
`n_1, ..., n_k ≥ 2`, `r ≥ 1`, `N = ∏ n_j`, and `λ > 0`, the `(r - 1)`-st finite difference
`b(t) = ∑_{q=0}^{r-1} C(r - 1, q) (-1)^q a(t - q N)` equals
`poly'(t) + N^{r-1} ∑_j S_{-t}^{(m, r, p)}(A_j; n_j)` for all `t ≥ (r - 1) N`. -/
theorem higher_order_reciprocity_coeff {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : 1 ≤ r)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hlam : p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + r * ∑ j, n j : ℕ) : WithBot ℕ))
    (t : ℕ) (ht : (r - 1) * ∏ j, n j ≤ t) :
    (∑ q ∈ Finset.range r,
      (((r - 1).choose q : ℚ) * (-1 : ℚ) ^ q) *
        ratGenCoeff n (fun _ ↦ r) m p (t - q * ∏ j, n j) : ℂ) =
      (polyPrime n m r p (t : ℚ) : ℂ) +
        ((∏ j, n j : ℂ) ^ (r - 1)) *
          ∑ j : Fin k, genFDS m r p (-(t : ℤ)) (eraseFin j n) (n j) := by
  set N : ℕ := ∏ j : Fin k, n j
  have hcore := (general_reciprocity_core n m r p hn hr hcop hlam).1 t
  rw [← hcore]
  set D_ps : PowerSeries ℂ :=
    (1 - PowerSeries.X) ^ m * ∏ j : Fin k, (1 - PowerSeries.X ^ n j) ^ r
  have hD_const : PowerSeries.constantCoeff D_ps = 1 :=
    constantCoeff_denom_eq_one n m r fun j ↦ by have := hn j; omega
  have hD_unit : IsUnit D_ps :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hD_const]; exact isUnit_one)
  have hD_inv : D_ps * D_ps⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel D_ps (by rw [hD_const]; exact one_ne_zero)
  have hF_coeff : ∀ u : ℕ,
      PowerSeries.coeff u ((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹) =
        (ratGenCoeff n (fun _ ↦ r) m p u : ℂ) := fun u ↦ by
    have hrat_eq : ((ratGenSeries n (fun _ ↦ r) m p).map (algebraMap ℚ ℂ)) =
        (p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹ := by
      apply hD_unit.mul_left_cancel
      have hmul_Q : (1 - PowerSeries.X : PowerSeries ℚ) ^ m *
          (∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) *
          ratGenSeries n (fun _ ↦ r) m p = (p : PowerSeries ℚ) := by
        rw [ratGenSeries_def, mul_comm, mul_assoc]
        have hconst : PowerSeries.constantCoeff
            ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
              ∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) = 1 :=
          constantCoeff_denom_eq_one n m r fun j ↦ by have := hn j; omega
        rw [PowerSeries.inv_mul_cancel _ (by rw [hconst]; exact one_ne_zero), mul_one]
      have hmap := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hmul_Q
      have hp_map : PowerSeries.map (algebraMap ℚ ℂ) (p : PowerSeries ℚ) =
          (p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) := by ext c; simp
      have hD_map : PowerSeries.map (algebraMap ℚ ℂ)
          ((1 - PowerSeries.X : PowerSeries ℚ) ^ m *
            ∏ j : Fin k, (1 - PowerSeries.X ^ n j : PowerSeries ℚ) ^ r) = D_ps := by
        simp only [D_ps, map_mul, map_pow, map_sub, map_one, map_prod, PowerSeries.map_X]
      rw [map_mul, hD_map, hp_map] at hmap
      rw [hmap, mul_left_comm, hD_inv, mul_one]
    rw [← hrat_eq, PowerSeries.coeff_map, ratGenCoeff_def]; rfl
  have hbinom : (1 - PowerSeries.X ^ N : PowerSeries ℂ) ^ (r - 1) =
      ∑ q ∈ Finset.range r,
        PowerSeries.C (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) * PowerSeries.X ^ (q * N) := by
    rw [sub_eq_add_neg, add_comm, add_pow, show r = (r - 1) + 1 by omega]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [one_pow, mul_one, neg_pow, ← pow_mul, mul_comm N q]
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one]; ring
  have hrew : ((p.map (algebraMap ℚ ℂ) * (1 - Polynomial.X ^ N) ^ (r - 1) : ℂ[X]) : PowerSeries ℂ) *
      D_ps⁻¹ =
      (∑ q ∈ Finset.range r,
        PowerSeries.C (((r - 1).choose q : ℂ) * (-1 : ℂ) ^ q) * PowerSeries.X ^ (q * N)) *
        ((p.map (algebraMap ℚ ℂ) : PowerSeries ℂ) * D_ps⁻¹) := by
    rw [← hbinom, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]; ring
  rw [hrew, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqle : q * N ≤ t :=
    (Nat.mul_le_mul_right N (by have := Finset.mem_range.mp hq; omega : q ≤ r - 1)).trans ht
  conv_rhs =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hqle,
      hF_coeff]
  push_cast; rfl

/-- **General Reciprocity Theorem (`main.tex`, Section 1.1 lines 263--268 & Section 7.3
lines 1487--1496), `t = 0` case**:
`∑_j S_0^{(m, r, p)}(n_1, ..., \hat{n_j}, ..., n_k; n_j) = (p(0) - poly'(0)) / N^{r - 1}`. -/
theorem general_reciprocity_zero {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : 1 ≤ r)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hlam : p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + r * ∑ j, n j : ℕ) : WithBot ℕ)) :
    ∑ j : Fin k, genFDS m r p 0 (eraseFin j n) (n j) =
      (((p.eval 0 - polyPrime n m r p 0 : ℚ) : ℂ)) / ((∏ j, n j : ℂ) ^ (r - 1)) := by
  set N : ℕ := ∏ j : Fin k, n j
  have hNpos : 1 ≤ N := Finset.one_le_prod fun j _ ↦ by have := hn j; omega
  have hNcast : (N : ℂ) = ∏ j : Fin k, (n j : ℂ) := by simp [N]
  have hNne : ((∏ j : Fin k, (n j : ℂ)) ^ (r - 1)) ≠ 0 := by
    rw [← hNcast]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hcore := (general_reciprocity_core n m r p hn hr hcop hlam).1 0
  have h0_lhs : PowerSeries.coeff 0
      (((p.map (algebraMap ℚ ℂ) * (1 - Polynomial.X ^ N) ^ (r - 1) : ℂ[X]) : PowerSeries ℂ) *
        (((1 - PowerSeries.X : PowerSeries ℂ) ^ m *
          ∏ j : Fin k, (1 - PowerSeries.X ^ n j) ^ r)⁻¹)) = ((p.eval 0 : ℚ) : ℂ) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_inv]
    have hD0 : PowerSeries.constantCoeff
        ((1 - PowerSeries.X : PowerSeries ℂ) ^ m *
          ∏ j : Fin k, (1 - PowerSeries.X ^ n j) ^ r) = 1 :=
      constantCoeff_denom_eq_one n m r fun j ↦ by have := hn j; omega
    rw [hD0, inv_one, mul_one, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, map_mul, map_pow, map_sub,
      map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero, one_pow,
      mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, ← map_zero (algebraMap ℚ ℂ), Polynomial.eval_map_apply]
    rfl
  rw [h0_lhs, Nat.cast_zero, Nat.cast_zero, neg_zero] at hcore
  rw [eq_div_iff hNne, Rat.cast_sub]
  linear_combination -hcore

/-- **General Reciprocity Theorem (`main.tex`, Section 1.1 lines 263--268 & Section 7.3
lines 1487--1496), `1 ≤ t < λ` case**:
`∑_j S_t^{(m, r, p)}(n_1, ..., \hat{n_j}, ..., n_k; n_j) = -poly'(-t) / N^{r - 1}`. -/
theorem general_reciprocity_pos {k : ℕ} (n : Fin k → ℕ) (m r : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hr : 1 ≤ r)
    (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hlam : p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + r * ∑ j, n j : ℕ) : WithBot ℕ))
    {t : ℕ} (ht1 : 1 ≤ t)
    (htlam : (t : WithBot ℕ) + p.degree + (((r - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + r * ∑ j, n j : ℕ) : WithBot ℕ)) :
    ∑ j : Fin k, genFDS m r p (t : ℤ) (eraseFin j n) (n j) =
      -((polyPrime n m r p (-(t : ℚ)) : ℚ) : ℂ) / ((∏ j, n j : ℂ) ^ (r - 1)) := by
  set N : ℕ := ∏ j : Fin k, n j
  have hNpos : 1 ≤ N := Finset.one_le_prod fun j _ ↦ by have := hn j; omega
  have hNcast : (N : ℂ) = ∏ j : Fin k, (n j : ℂ) := by simp [N]
  have hNne : ((∏ j : Fin k, (n j : ℂ)) ^ (r - 1)) ≠ 0 := by
    rw [← hNcast]; exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  have hcore := (general_reciprocity_core n m r p hn hr hcop hlam).2 t ht1 htlam
  rw [eq_div_iff hNne]
  linear_combination hcore

/-! ### Section 6: `r = 1` Reciprocity Theorem (`Theorem \ref{k_dim_recip_thm}`) -/

/-- **Theorem `\ref{k_dim_recip_thm}` (`main.tex`, lines 1127--1137), `t = 0` case**:
for pairwise coprime `n_1, ..., n_k ≥ 2`, `m : ℕ`, and `deg p < m + ∑ n_j`,
`∑_j S_0^{(m, 1, p)}(n_1, ..., \hat{n_j}, ..., n_k; n_j) = p(0) - poly(0)`. -/
theorem k_dim_reciprocity_zero {k : ℕ} (n : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    (hdeg : p.degree < ((m + ∑ j, n j : ℕ) : WithBot ℕ)) :
    ∑ j : Fin k, genFDS m 1 p 0 (eraseFin j n) (n j) =
      ((p.eval 0 - qpfPolyWave n (fun _ ↦ 1) m p 0 : ℚ) : ℂ) := by
  have hlam : p.degree + (((1 - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + 1 * ∑ j, n j : ℕ) : WithBot ℕ) := by
    simpa using hdeg
  have h := general_reciprocity_zero n m 1 p hn le_rfl hcop hlam
  simpa [polyPrime_r_one] using h

/-- **Theorem `\ref{k_dim_recip_thm}` (`main.tex`, lines 1127--1137), `1 ≤ t < s + m - d` case**:
for pairwise coprime `n_1, ..., n_k ≥ 2`, `m : ℕ`, and `t + deg p < m + ∑ n_j`,
`∑_j S_t^{(m, 1, p)}(n_1, ..., \hat{n_j}, ..., n_k; n_j) = -poly(-t)`. -/
theorem k_dim_reciprocity_pos {k : ℕ} (n : Fin k → ℕ) (m : ℕ) (p : ℚ[X])
    (hn : ∀ j, 2 ≤ n j) (hcop : Pairwise fun i j ↦ Nat.Coprime (n i) (n j))
    {t : ℕ} (ht1 : 1 ≤ t)
    (htdeg : (t : WithBot ℕ) + p.degree < ((m + ∑ j, n j : ℕ) : WithBot ℕ)) :
    ∑ j : Fin k, genFDS m 1 p (t : ℤ) (eraseFin j n) (n j) =
      -((qpfPolyWave n (fun _ ↦ 1) m p (-(t : ℚ)) : ℚ) : ℂ) := by
  have hlam : p.degree + (((1 - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + 1 * ∑ j, n j : ℕ) : WithBot ℕ) := by
    simp only [Nat.sub_self, zero_mul, Nat.cast_zero, add_zero, one_mul]
    exact lt_of_le_of_lt (le_add_of_nonneg_left (WithBot.coe_nonneg.mpr (Nat.zero_le _))) htdeg
  have htlam : (t : WithBot ℕ) + p.degree + (((1 - 1) * ∏ j, n j : ℕ) : WithBot ℕ) <
      ((m + 1 * ∑ j, n j : ℕ) : WithBot ℕ) := by
    simpa using htdeg
  have h := general_reciprocity_pos n m 1 p hn le_rfl hcop hlam ht1 htlam
  simpa [polyPrime_r_one] using h

end Papers.arxiv_2104_10989
