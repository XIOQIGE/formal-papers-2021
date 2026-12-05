module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwok-Kun Kwong, "A unified approach to
   higher order discrete and smooth isoperimetric inequalities", arXiv:2111.13352,
   https://arxiv.org/abs/2111.13352, DOI: https://doi.org/10.1112/mtk.12238. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13352.PolygonalForms

/-!
# Higher-Order Discrete Geometric Isoperimetric Inequalities

Formalization of the arbitrary-order discrete geometric isoperimetric inequalities from Section 5
of `arXiv:2111.13352v2` (*A unified approach to higher order discrete and smooth isoperimetric
inequalities*), building on `Papers.«arxiv-2111.13352».PolygonalForms`: arbitrary-order
geometric isoperimetric bounds with repaired even-`m` sign and sharp `4 * m < k` rigidity,
explicit $m = 1, 2, 3$ inequalities and stability bounds, and `k = 6, 9` witnesses.

## Main declarations

* `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_eq_iff`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.abs_coeffS_zero_eq_prod`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_even_upper`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_odd_lower`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_perimeter_even`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_perimeter_even_eq_iff`.
* `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_m1`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_m2`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_chakerian_stability_m2`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_isoperimetric_m3`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.discrete_higher_stability_m3`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.witnessNineStrict`,
  `Papers.«arxiv-2111.13352».DiscreteFourier.witnessNineMulti`.

## Source correspondence

* `main.tex` (`arXiv:2111.13352v2`, Section 5):
  - Theorem 4 (`\label{thm discrete higher}`), Remark 1, Corollary 2, and Remark 2:
    `discrete_higher_isoperimetric`, `discrete_higher_isoperimetric_eq_iff`,
    `abs_coeffS_zero_eq_prod`, `discrete_higher_isoperimetric_even_upper`,
    `discrete_higher_isoperimetric_odd_lower`, `discrete_higher_perimeter_even`,
    `discrete_higher_perimeter_even_eq_iff`, `discrete_higher_isoperimetric_m1`,
    `discrete_higher_isoperimetric_m2`, `discrete_chakerian_stability_m2`,
    `discrete_higher_isoperimetric_m3`, `discrete_higher_stability_m3`.
  - Lean repairs the `-` sign to `+` before `|S_{m,0}|⁻¹ ∑ ...` for even `m` in Remark 1 and
    Corollary 2, adds the sharp anti-aliasing condition `4 * m < k` in
    `discrete_higher_perimeter_even_eq_iff`, and makes `1 ≤ m` (`2 ≤ m`) explicit (see
    `GeometricErrata.lean` and `README.md#formalization-notes`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2111_13352.DiscreteFourier

section HigherOrderGeometric

private lemma discrete_higher_isoperimetric_eq_wirtinger_S {k m : ℕ} (z : Fin k → ℂ) :
    2 * coeffS k m 0 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
      coeffS k m 0 * finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (iterCycDiff l (polygonalCurvature z +
          (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) =
    coeffS k m 0 * (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (cycShiftRight (iterCycDiff (l + 2) z) +
          (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff l z) := by
  simp_rw [iterCycDiff_polygonalCurvature_add]; rw [polygonal_wirtinger_identity z]; ring

/-- Higher-order discrete geometric isoperimetric inequality (`1 ≤ m`, `1 ≤ k`, zero-sum $z$). -/
theorem discrete_higher_isoperimetric {k m : ℕ} (hm1 : 1 ≤ m) (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    0 ≤ 2 * coeffS k m 0 * Real.cos (Real.pi / k) ^ 2 *
          (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
        coeffS k m 0 * finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature z +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) := by
  rw [discrete_higher_isoperimetric_eq_wirtinger_S]; exact discrete_wirtinger_S hm1 hk hz

/-- Equality characterization for `discrete_higher_isoperimetric`: equality holds iff
`fourierCoeff k z ν = 0` for all `ν : Fin k` with `m < ν.1 < k - m`. -/
theorem discrete_higher_isoperimetric_eq_iff {k m : ℕ} (hm1 : 1 ≤ m) (hk : 1 ≤ k)
    {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * coeffS k m 0 * Real.cos (Real.pi / k) ^ 2 *
          (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
        coeffS k m 0 * finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature z +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) = 0 ↔
      ∀ ν : Fin k, m < ν.1 → ν.1 < k - m → fourierCoeff k z ν = 0 := by
  rw [discrete_higher_isoperimetric_eq_wirtinger_S]; exact discrete_wirtinger_S_eq_iff hm1 hk hz

/-- Explicit positive product formula for $|S_{m,0}|$ when `1 ≤ m ≤ k / 2`. -/
theorem abs_coeffS_zero_eq_prod {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k / 2) :
    |coeffS k m 0| = 4 ^ (m - 1) *
      ∏ j ∈ Finset.Icc 2 m, (Real.sin (j * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) := by
  rw [coeffS_zero_eq_prod hm1, abs_mul, abs_of_nonneg (by positivity), Finset.abs_prod]
  congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
  obtain ⟨hj2, hjm⟩ := Finset.mem_Icc.mp hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h1_pos : 0 < Real.pi / k := div_pos Real.pi_pos hk_pos
  have hj_le : (j : ℝ) ≤ (k : ℝ) / 2 :=
    (by exact_mod_cast hjm.trans hmk : (j : ℝ) ≤ (k / 2 : ℕ)).trans
      ((le_div_iff₀ two_pos).mpr (by exact_mod_cast Nat.div_mul_le_self k 2))
  have hj_pi2 : (j : ℝ) * Real.pi / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk_pos two_pos]; nlinarith [Real.pi_pos]
  have hlt : Real.pi / k < (j : ℝ) * Real.pi / k := by
    have hj1 : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    rw [div_lt_div_iff_of_pos_right hk_pos]; nlinarith [Real.pi_pos]
  have hs1 : 0 < Real.sin (Real.pi / k) :=
    Real.sin_pos_of_pos_of_lt_pi h1_pos (by linarith [Real.pi_pos])
  have hslt := Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
    ⟨by linarith, hj_pi2⟩ hlt
  rw [abs_of_neg (by nlinarith : Real.sin (Real.pi / k) ^ 2 - Real.sin (j * Real.pi / k) ^ 2 < 0),
    neg_sub]

/-- Even-order upper bound for the discrete isoperimetric deficit (repaired `+` sign before
$|S_{m,0}|^{-1} \sum \dots$ for even `2 ≤ m ≤ k / 2`). -/
theorem discrete_higher_isoperimetric_even_upper {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k / 2)
    (heven : Even m) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) ≤
      finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        |coeffS k m 0|⁻¹ *
          ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature z +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) := by
  have hneg : coeffS k m 0 < 0 := coeffS_zero_neg_of_even hm2 hmk heven
  have hmain := discrete_higher_isoperimetric (k := k) (m := m) (by omega) (by omega) hz
  rw [abs_of_neg hneg]
  have h2 := (le_inv_mul_iff₀ (show 0 < -coeffS k m 0 by linarith)).mpr (by linarith :
    (-coeffS k m 0) * (2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
      finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z)) ≤
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (iterCycDiff l (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)))
  linarith

/-- Odd-order lower bound for the discrete isoperimetric deficit for odd `1 ≤ m ≤ k / 2`. -/
theorem discrete_higher_isoperimetric_odd_lower {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m ≤ k / 2)
    (hodd : Odd m) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) -
      |coeffS k m 0|⁻¹ *
        ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature z +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) ≤
      2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) := by
  have hpos : 0 < coeffS k m 0 := coeffS_zero_pos_of_odd hm1 hmk hodd
  have hmain := discrete_higher_isoperimetric (k := k) (m := m) hm1 (by omega) hz
  rw [abs_of_pos hpos]
  have h2 := (le_inv_mul_iff₀ hpos).mpr (by linarith :
    coeffS k m 0 * (finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) -
      2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z)) ≤
      ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
        finL2Sq (iterCycDiff l (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)))
  linarith

/-- Even-order perimeter isoperimetric upper bound (repaired `+` sign before
$k |S_{m,0}|^{-1} \sum \dots$ for even `2 ≤ m ≤ k / 2`). -/
theorem discrete_higher_perimeter_even {k m : ℕ} (hm2 : 2 ≤ m) (hmk : m ≤ k / 2)
    (heven : Even m) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalPerimeter z ^ 2 -
          4 * (k : ℝ) * Real.tan (Real.pi / k) * polygonalSignedArea z) ≤
      (k : ℝ) * finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        (k : ℝ) * |coeffS k m 0|⁻¹ *
          ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature z +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) := by
  have hup := discrete_higher_isoperimetric_even_upper hm2 hmk heven hz
  have hcs := polygonalPerimeter_sq_le z
  have hnn : 0 ≤ 2 * Real.cos (Real.pi / k) ^ 2 := by positivity
  have h2 := mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg k)
  nlinarith

private lemma band_exp_and_autocorr {k m : ℕ} (hmk : 4 * m < k) {w : Fin k → ℂ} {r : ℝ}
    (hw0 : fourierCoeff k w ⟨0, by omega⟩ = 0)
    (hw : ∀ ν : Fin k, m < ν.1 → ν.1 < k - m → fourierCoeff k w ν = 0)
    (hconst : ∀ j : Fin k, w j * star (w j) = (r : ℂ)) (a : ℤ → ℂ)
    (hapos : ∀ p : ℤ, ∀ hp : 1 ≤ p ∧ p ≤ m, a p = fourierCoeff k w ⟨p.natAbs, by omega⟩)
    (haneg : ∀ p : ℤ, ∀ hp : -(m : ℤ) ≤ p ∧ p ≤ -1,
      a p = fourierCoeff k w ⟨k - p.natAbs, by omega⟩) :
    ∀ n : ℤ, n ≠ 0 → ∑ p ∈ (Finset.Icc (-(m : ℤ)) m).erase 0,
      (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) = 0 := by
  have hk1 : 1 ≤ k := by omega
  have : NeZero k := ⟨by omega⟩
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set S : Finset ℤ := (Finset.Icc (-(m : ℤ)) m).erase 0
  let e : ℤ → Fin k → ℂ := fun p j ↦ ZMod.stdAddChar ((p : ZMod k) * ZMod.finEquiv k j)
  have he_mul : ∀ p q j, e p j * e q j = e (p + q) j := fun p q j ↦ by
    simp only [e, Int.cast_add, add_mul, AddChar.map_add_eq_mul]
  have he_star : ∀ p j, star (e p j) = e (-p) j := fun p j ↦ by
    simp only [e, ZMod.stdAddChar_apply, Int.cast_neg, neg_mul, AddChar.map_neg_eq_inv,
      Circle.coe_inv_eq_conj, Complex.star_def]
  have he_sum : ∀ d : ℤ, d ≠ 0 → |d| < (k : ℤ) → ∑ j : Fin k, e d j = 0 := fun d hd0 hdk ↦ by
    have hdz : (d : ZMod k) ≠ 0 := fun h0 ↦ by
      obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d k).mp h0
      have hq1 : 1 ≤ |q| := Int.one_le_abs fun h ↦ hd0 (by simp [h])
      rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ k)] at hdk; nlinarith
    have hsum : ∑ j : Fin k, e d j = ∑ x : ZMod k, ZMod.stdAddChar ((d : ZMod k) * x) :=
      Fintype.sum_equiv (ZMod.finEquiv k).toEquiv _ _ fun _ ↦ rfl
    rw [hsum]; simpa only [AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar k hdz)
  have he_reg : ∀ (n : ℕ) (j : Fin k), regularKgon k n j = e (n : ℤ) j := fun n j ↦ by
    have hfe : ZMod.finEquiv k j = (j.1 : ZMod k) := by
      rw [← ZMod.natCast_zmod_val (ZMod.finEquiv k j)]
      cases k with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
    rw [regularKgon_apply, omega_eq_stdAddChar, Nat.cast_mul]; simp only [e, Int.cast_natCast, hfe]
  have hw_exp : ∀ j : Fin k, w j = ∑ p ∈ S, a p * e p j := fun j ↦ by
    have hf := congr_fun (fourier_expansion hk1 w) j; rw [Finset.sum_apply] at hf; rw [hf]
    let f : ℤ → Fin k := fun p ↦ (ZMod.finEquiv k).symm (p : ZMod k)
    have hf_val : ∀ p ∈ S, (0 ≤ p → (f p).1 = p.natAbs) ∧ (p < 0 → (f p).1 = k - p.natAbs) := by
      intro p hp; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hp
      have hfe_val : ∀ x : Fin k, (ZMod.finEquiv k x).val = x.1 := fun x ↦ by
        cases k with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
      have hval : (f p).1 = (p : ZMod k).val := by
        rw [← hfe_val (f p)]; simp only [f, RingEquiv.apply_symm_apply]
      refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
      · have hpz : (p : ZMod k) = (p.natAbs : ZMod k) := by
          have : (p.natAbs : ℤ) = p := Int.natAbs_of_nonneg h0
          rw [← Int.cast_natCast, this]
        rw [hval, hpz, ZMod.val_natCast_of_lt (by omega)]
      · have hpz : (p : ZMod k) = ((k - p.natAbs : ℕ) : ZMod k) := by
          have : (p.natAbs : ℤ) = -p := Int.ofNat_natAbs_of_nonpos h0.le
          rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, ← Int.cast_natCast, this,
            Int.cast_neg, neg_neg]
        rw [hval, hpz, ZMod.val_natCast_of_lt (by omega)]
    classical
    let T : Finset (Fin k) := Finset.univ.filter fun ν ↦ (1 ≤ ν.1 ∧ ν.1 ≤ m) ∨ k - m ≤ ν.1
    have hT : ∑ ν : Fin k, (fourierCoeff k w ν • regularKgon k ν.1) j =
        ∑ ν ∈ T, (fourierCoeff k w ν • regularKgon k ν.1) j := by
      refine (Finset.sum_subset (Finset.subset_univ T) fun ν _ hnot ↦ ?_).symm
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_and, not_le] at hnot
      have hfw : fourierCoeff k w ν = 0 := by
        by_cases h0 : ν.1 = 0
        · rw [show ν = ⟨0, hk1⟩ from Fin.ext h0, hw0]
        · exact hw ν (by omega) (by omega)
      rw [hfw, zero_smul, Pi.zero_apply]
    rw [hT]; refine (Finset.sum_nbij f ?_ ?_ ?_ ?_).symm
    · intro p hp; have hv := hf_val p hp; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hp
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_ge p 0 with h0 | h0
      · rw [hv.2 h0]; exact Or.inr (by omega)
      · rw [hv.1 h0]; exact Or.inl ⟨by omega, by omega⟩
    · intro p1 hp1 p2 hp2 he
      have hv1 := hf_val p1 hp1; have hv2 := hf_val p2 hp2
      simp only [Finset.mem_coe, S, Finset.mem_erase, Finset.mem_Icc] at hp1 hp2
      have hv := congrArg Fin.val he
      rcases lt_or_ge p1 0 with h1 | h1 <;> rcases lt_or_ge p2 0 with h2 | h2
      · rw [hv1.2 h1, hv2.2 h2] at hv; omega
      · rw [hv1.2 h1, hv2.1 h2] at hv; omega
      · rw [hv1.1 h1, hv2.2 h2] at hv; omega
      · rw [hv1.1 h1, hv2.1 h2] at hv; omega
    · intro ν hν; simp only [Finset.mem_coe, T, Finset.mem_filter, Finset.mem_univ, true_and] at hν
      rcases hν with ⟨h1, h2⟩ | h2
      · have hm : (ν.1 : ℤ) ∈ S := by simp only [S, Finset.mem_erase, Finset.mem_Icc]; omega
        exact ⟨(ν.1 : ℤ), hm, Fin.ext (by rw [(hf_val _ hm).1 (by omega)]; simp)⟩
      · have := ν.isLt
        have hm : -((k - ν.1 : ℕ) : ℤ) ∈ S := by
          simp only [S, Finset.mem_erase, Finset.mem_Icc]; omega
        exact ⟨-((k - ν.1 : ℕ) : ℤ), hm, Fin.ext (by
          rw [(hf_val _ hm).2 (by omega), Int.natAbs_neg, Int.natAbs_natCast]; omega)⟩
    · intro p hp; have hv := hf_val p hp; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hp
      rw [Pi.smul_apply, smul_eq_mul, he_reg]
      have hfe_eq : (((f p).1 : ℤ) : ZMod k) = (p : ZMod k) := by
        rw [Int.cast_natCast]; have h1 : ((f p).1 : ZMod k) = ZMod.finEquiv k (f p) := by
          rw [← ZMod.natCast_zmod_val (ZMod.finEquiv k (f p))]
          cases k with | zero => exact absurd rfl (NeZero.ne 0) | succ _ => rfl
        rw [h1]; simp only [f, RingEquiv.apply_symm_apply]
      have he_eq : e ((f p).1 : ℤ) j = e p j := by simp only [e, hfe_eq]
      rw [he_eq]; congr 1
      rcases lt_or_ge p 0 with h0 | h0
      · rw [haneg p ⟨by omega, by omega⟩,
          show f p = ⟨k - p.natAbs, by omega⟩ from Fin.ext (hv.2 h0)]
      · rw [hapos p ⟨by omega, by omega⟩, show f p = ⟨p.natAbs, by omega⟩ from Fin.ext (hv.1 h0)]
  intro n hn
  by_cases hn_le : |n| ≤ (2 * m : ℤ)
  · have hlhs : ∑ j : Fin k, (w j * star (w j)) * e (-n) j = 0 := by
      simp_rw [hconst, ← Finset.mul_sum]
      rw [he_sum (-n) (neg_ne_zero.mpr hn) (by rw [abs_neg]; omega), mul_zero]
    have hexp_pt : ∀ j : Fin k, (w j * star (w j)) * e (-n) j =
        ∑ p ∈ S, ∑ q ∈ S, (a p * star (a q)) * e (p - q - n) j := fun j ↦ by
      rw [hw_exp j, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [star_mul, he_star]
      calc a p * e p j * (e (-q) j * star (a q)) * e (-n) j
          = (a p * star (a q)) * (e p j * e (-q) j * e (-n) j) := by ring
        _ = (a p * star (a q)) * e (p - q - n) j := by
          rw [he_mul, he_mul, show p + -q + -n = p - q - n by ring]
    have hrhs : ∑ j : Fin k, (w j * star (w j)) * e (-n) j = (k : ℂ) * ∑ p ∈ S,
        (if p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) then a p * star (a (p - n)) else 0) := by
      simp_rw [hexp_pt]; rw [Finset.sum_comm]
      have hswap : ∑ p ∈ S, ∑ j : Fin k, ∑ q ∈ S, (a p * star (a q)) * e (p - q - n) j =
          ∑ p ∈ S, ∑ q ∈ S, (a p * star (a q)) * ∑ j : Fin k, e (p - q - n) j :=
        Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      simp only [S, Finset.mem_erase, Finset.mem_Icc] at hp
      by_cases hmem : p - n ∈ S
      · have hcond : p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ) := by
          simp only [S, Finset.mem_erase, Finset.mem_Icc] at hmem; exact ⟨hmem.1, abs_le.mpr hmem.2⟩
        rw [ite_eq_left hcond, Finset.sum_eq_single (p - n)]
        · have he0 : ∀ j : Fin k, e (p - (p - n) - n) j = 1 := fun j ↦ by
            simp only [e, sub_sub_cancel, sub_self, Int.cast_zero, zero_mul,
              ZMod.stdAddChar_apply, AddChar.map_zero_eq_one, Circle.coe_one]
          simp_rw [he0]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one]; ring
        · intro q hq hqne; simp only [S, Finset.mem_erase, Finset.mem_Icc] at hq
          have := abs_le.mp hn_le; rw [he_sum _ (by omega) (by rw [abs_lt]; omega), mul_zero]
        · intro h; exact absurd hmem h
      · have hnot : ¬ (p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ)) := fun hc ↦ hmem (by
          simp only [S, Finset.mem_erase, Finset.mem_Icc]; exact ⟨hc.1, abs_le.mp hc.2⟩)
        rw [ite_eq_right hnot, mul_zero]; refine Finset.sum_eq_zero fun q hq ↦ ?_
        simp only [S, Finset.mem_erase, Finset.mem_Icc] at hq
        have hd0 : p - q - n ≠ 0 := fun h0 ↦ hmem (by
          rw [show p - n = q by omega]; simp only [S, Finset.mem_erase, Finset.mem_Icc]; exact hq)
        have := abs_le.mp hn_le; rw [he_sum _ hd0 (by rw [abs_lt]; omega), mul_zero]
    rw [hrhs] at hlhs; exact (mul_eq_zero.mp hlhs).resolve_left hkC
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    simp only [S, Finset.mem_erase, Finset.mem_Icc] at hp
    have hnot : ¬ (p - n ≠ 0 ∧ |p - n| ≤ (m : ℤ)) := fun hc ↦ by
      have := abs_le.mp hc.2
      rcases le_or_gt 0 n with h | h
      · rw [abs_of_nonneg h] at hn_le; omega
      · rw [abs_of_neg h] at hn_le; omega
    rw [ite_eq_right hnot]

/-- Equality characterization for `discrete_higher_perimeter_even` under the sharp anti-aliasing
hypothesis `4 * m < k`: equality holds iff $z = \zeta R_\nu$ for some $0 < \nu \le m$ or
$k - m \le \nu < k$. -/
theorem discrete_higher_perimeter_even_eq_iff {k m : ℕ} (hm2 : 2 ≤ m) (hmk : 4 * m < k)
    (heven : Even m) {z : Fin k → ℂ} (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalPerimeter z ^ 2 -
          4 * (k : ℝ) * Real.tan (Real.pi / k) * polygonalSignedArea z) =
      (k : ℝ) * finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        (k : ℝ) * |coeffS k m 0|⁻¹ *
          ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature z +
              (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) ↔
      ∃ (ν : Fin k) (ζ : ℂ), 0 < ν.1 ∧ (ν.1 ≤ m ∨ k - m ≤ ν.1) ∧
        z = ζ • regularKgon k ν := by
  have hmk2 : m ≤ k / 2 := by omega
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hcos : 0 < Real.cos (Real.pi / k) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hk_pos],
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
        (by exact_mod_cast (by omega : 3 ≤ k) : (3 : ℝ) ≤ k)).trans_lt
        (by linarith [Real.pi_pos])⟩
  have h2c_pos : 0 < 2 * Real.cos (Real.pi / k) ^ 2 := by positivity
  have hneg_s0 : coeffS k m 0 < 0 := coeffS_zero_neg_of_even hm2 hmk2 heven
  have habs_s0 : 0 < |coeffS k m 0| := abs_pos.mpr hneg_s0.ne
  constructor
  · intro heq
    have hup := discrete_higher_isoperimetric_even_upper hm2 hmk2 heven hz
    have hcs := polygonalPerimeter_sq_le z
    have hcs_eq : polygonalPerimeter z ^ 2 = (k : ℝ) * polygonalSumSqSides z := by nlinarith
    have hup_eq : 2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) =
        finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        |coeffS k m 0|⁻¹ * ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature z +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) := by nlinarith
    have hmul := congrArg (|coeffS k m 0| * ·) hup_eq
    rw [mul_add, mul_inv_cancel_left₀ habs_s0.ne', abs_of_neg hneg_s0] at hmul
    have hvan := (discrete_higher_isoperimetric_eq_iff (k := k) (m := m) (by omega) hk1 hz).mp
      (by linarith)
    have hequil := (polygonalPerimeter_sq_eq_iff z).mp hcs_eq
    set w : Fin k → ℂ := cycDiff z
    let a : ℤ → ℂ := fun p ↦
      if hp1 : 1 ≤ p ∧ p ≤ m then fourierCoeff k w ⟨p.natAbs, by omega⟩
      else if hp2 : -(m : ℤ) ≤ p ∧ p ≤ -1 then fourierCoeff k w ⟨k - p.natAbs, by omega⟩
      else 0
    have hsub := autocorrelation_eq_zero_at_most_one_nonzero m a (band_exp_and_autocorr (w := w) hmk
      (by rw [fourierCoeff_cycDiff, omega_zero, sub_self, zero_mul])
      (fun ν h1 h2 ↦ by rw [fourierCoeff_cycDiff, hvan ν h1 h2, mul_zero])
      (fun j ↦ by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hequil j ⟨0, hk1⟩])
      a (fun p hp ↦ by dsimp only [a]; exact dite_eq_left hp)
      (fun p hp ↦ by dsimp only [a]; rw [dite_eq_right (by omega), dite_eq_left hp]))
    have hkill : ∀ ν : Fin k, (∀ p : ℤ, p ≠ 0 → |p| ≤ (m : ℤ) → a p ≠ 0 →
        (0 < p → ν.1 ≠ p.natAbs) ∧ (p < 0 → ν.1 ≠ k - p.natAbs)) → fourierCoeff k z ν = 0 := by
      intro ν hν
      by_cases h0 : ν.1 = 0
      · rw [show ν = ⟨0, hk1⟩ from Fin.ext h0, (sum_eq_zero_iff_fourierCoeff_zero hk1 z).mp hz]
      · have hne1 : omega k ν.1 - 1 ≠ 0 := sub_ne_zero.mpr (by
          rw [← omega_zero k]
          exact omega_ne_omega_of_ne (ν := ν) (μ := ⟨0, hk1⟩) (fun e ↦ h0 (congrArg Fin.val e)))
        have hfw : fourierCoeff k w ν = 0 := by
          by_cases h1 : ν.1 ≤ m
          · have ha0 : a (ν.1 : ℤ) = 0 := by
              by_contra hne
              exact (hν (ν.1 : ℤ) (by omega) (abs_le.mpr ⟨by omega, by omega⟩) hne).1 (by omega)
                (by simp)
            dsimp only [a] at ha0; rw [dite_eq_left ⟨by omega, by omega⟩] at ha0
            rwa [show (⟨(ν.1 : ℤ).natAbs, _⟩ : Fin k) = ν from Fin.ext (by simp)] at ha0
          · by_cases h2 : k - m ≤ ν.1
            · have := ν.isLt
              have ha0 : a (-((k - ν.1 : ℕ) : ℤ)) = 0 := by
                by_contra hne
                exact (hν (-((k - ν.1 : ℕ) : ℤ)) (by omega) (abs_le.mpr ⟨by omega, by omega⟩) hne).2
                  (by omega) (by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega)
              dsimp only [a] at ha0
              rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩] at ha0
              rwa [show (⟨k - (-((k - ν.1 : ℕ) : ℤ)).natAbs, _⟩ : Fin k) = ν from
                Fin.ext (by simp only [Int.natAbs_neg, Int.natAbs_natCast]; omega)] at ha0
            · rw [fourierCoeff_cycDiff, hvan ν (by omega) (by omega), mul_zero]
        rw [fourierCoeff_cycDiff] at hfw; exact (mul_eq_zero.mp hfw).resolve_left hne1
    by_cases hempty : {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ a p ≠ 0} = ∅
    · refine ⟨⟨1, by omega⟩, 0, by simp, Or.inl (by simp; omega), ?_⟩
      rw [zero_smul]; conv_lhs => rw [fourier_expansion hk1 z]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [hkill ν fun p hp1 hp2 hp3 ↦ by
        exfalso; have hm' : p ∈ {p : ℤ | p ≠ 0 ∧ |p| ≤ (m : ℤ) ∧ a p ≠ 0} := ⟨hp1, hp2, hp3⟩
        rw [hempty] at hm'; exact hm', zero_smul]
    · obtain ⟨p₀, hp₀⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      simp only [Set.mem_ofPred_eq] at hp₀
      have hp₀_abs := abs_le.mp hp₀.2.1
      set ν₀ : Fin k := if hpos : 0 < p₀ then ⟨p₀.natAbs, by omega⟩ else ⟨k - p₀.natAbs, by omega⟩
      have hν₀_range : 0 < ν₀.1 ∧ (ν₀.1 ≤ m ∨ k - m ≤ ν₀.1) := by
        dsimp only [ν₀]; split_ifs with hpos
        · change 0 < p₀.natAbs ∧ (p₀.natAbs ≤ m ∨ k - m ≤ p₀.natAbs)
          exact ⟨by omega, Or.inl (by omega)⟩
        · change 0 < k - p₀.natAbs ∧ (k - p₀.natAbs ≤ m ∨ k - m ≤ k - p₀.natAbs)
          exact ⟨by omega, Or.inr (by omega)⟩
      refine ⟨ν₀, fourierCoeff k z ν₀, hν₀_range.1, hν₀_range.2, ?_⟩
      conv_lhs => rw [fourier_expansion hk1 z]
      rw [Finset.sum_eq_single ν₀]
      · intro ν _ hν_ne
        rw [hkill ν fun p hp1 hp2 hp3 ↦ ?_, zero_smul]
        have hp_eq : p = p₀ := hsub ⟨hp1, hp2, hp3⟩ hp₀; subst hp_eq
        refine ⟨fun hpos he ↦ hν_ne ?_, fun hneg he ↦ hν_ne ?_⟩
        · dsimp only [ν₀]; rw [dite_eq_left hpos]; exact Fin.ext he
        · dsimp only [ν₀]; rw [dite_eq_right (by omega)]; exact Fin.ext he
      · intro h; exact absurd (Finset.mem_univ ν₀) h
  · rintro ⟨ν, ζ, _, hν_range, rfl⟩
    have hpt : ∀ t : Fin k, ‖cycDiff (ζ • regularKgon k ν) t‖ = ‖ζ * (omega k ν.1 - 1)‖ :=
      fun t ↦ by
        rw [cycDiff_smul, cycDiff_regularKgon, smul_smul, Pi.smul_apply, smul_eq_mul,
          norm_mul, regularKgon_apply, norm_omega, mul_one]
    have hcs_eq := (polygonalPerimeter_sq_eq_iff _).mpr fun i j ↦ by rw [hpt i, hpt j]
    have hhigh0 := (discrete_higher_isoperimetric_eq_iff (m := m) (by omega) hk1 hz).mpr fun μ h1
        h2 ↦ by
      rw [fourierCoeff_smul, fourierCoeff_regularKgon hk1 ν μ,
        ite_eq_right (fun e ↦ by subst e; omega), mul_zero]
    rw [hcs_eq, abs_of_neg hneg_s0]
    have hc0 : -(coeffS k m 0) ≠ 0 := by linarith
    have hdiv : 2 * Real.cos (Real.pi / k) ^ 2 * (polygonalSumSqSides (ζ • regularKgon k ν) -
          4 * Real.tan (Real.pi / k) * polygonalSignedArea (ζ • regularKgon k ν)) -
        finL2Sq (polygonalTangent (ζ • regularKgon k ν) - (2 * Complex.I * Real.sin (Real.pi / k) *
          Complex.exp (Complex.I * Real.pi / k)) • (ζ • regularKgon k ν)) =
        (-(coeffS k m 0))⁻¹ * ∑ l ∈ Finset.range (m - 1), coeffS k m (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature (ζ • regularKgon k ν) +
            (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • (ζ • regularKgon k ν))) := by
      apply mul_left_cancel₀ hc0; rw [mul_inv_cancel_left₀ hc0]; linarith
    linear_combination (k : ℝ) * hdiv
end HigherOrderGeometric
/-! ### Section 5: Explicit Low-Order Inequalities and Stability (`m = 1, 2, 3`) -/
section ExplicitLowOrder
private lemma coeffS_two_zero (k : ℕ) :
    coeffS k 2 0 = -4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) := by
  rw [coeffS_zero_eq_prod (by decide : 1 ≤ 2)]
  simp only [Nat.reduceSub, pow_one, Finset.Icc_self, Finset.prod_singleton, Nat.cast_ofNat]; ring
private lemma coeffS_two_one (k : ℕ) : coeffS k 2 1 = 1 := by
  rw [coeffS_succ_succ (k := k) (m := 1) le_rfl 0, coeffS_zero_eq_prod le_rfl,
    coeffS_eq_zero_of_le le_rfl le_rfl]; simp

private lemma coeffS_three_vals (k : ℕ) :
    coeffS k 3 0 = 2 * (2 * Real.cos (5 * Real.pi / k) ^ 2 -
        Real.cos (6 * Real.pi / k) - Real.cos (8 * Real.pi / k)) ∧
      coeffS k 3 1 = -4 * (1 + 2 * Real.cos (2 * Real.pi / k)) * Real.sin (2 * Real.pi / k) ^ 2 ∧
      coeffS k 3 2 = 1 := by
  set x : ℝ := Real.pi / k
  have h2s : ∀ y : ℝ, 2 * Real.sin y ^ 2 = 1 - Real.cos (2 * y) := fun y ↦ by
    linarith [Real.cos_two_mul' y, Real.sin_sq_add_cos_sq y]
  have hcc : ∀ a b : ℝ, 2 * Real.cos a * Real.cos b = Real.cos (a + b) + Real.cos (a - b) :=
    fun a b ↦ by rw [Real.cos_add, Real.cos_sub]; ring
  have ha := h2s x
  have hb := h2s (2 * x); rw [show 2 * (2 * x) = 4 * x by ring] at hb
  have hc := h2s (3 * x); rw [show 2 * (3 * x) = 6 * x by ring] at hc
  have hp1 := hcc (6 * x) (4 * x); rw [show 6 * x + 4 * x = 10 * x by ring,
    show 6 * x - 4 * x = 2 * x by ring] at hp1
  have hp2 := hcc (6 * x) (2 * x); rw [show 6 * x + 2 * x = 8 * x by ring,
    show 6 * x - 2 * x = 4 * x by ring] at hp2
  have hp3 := hcc (4 * x) (2 * x); rw [show 4 * x + 2 * x = 6 * x by ring,
    show 4 * x - 2 * x = 2 * x by ring] at hp3
  have hc4 := Real.cos_two_mul (2 * x); rw [show 2 * (2 * x) = 4 * x by ring] at hc4
  have hc10 := Real.cos_two_mul (5 * x); rw [show 2 * (5 * x) = 10 * x by ring] at hc10
  refine ⟨?_, ?_, by rw [coeffS_succ_succ (k := k) (m := 2) (by decide) 1, coeffS_two_one,
      coeffS_eq_zero_of_le (by decide : 1 ≤ 2) le_rfl]; ring⟩
  · rw [coeffS_zero_eq_prod (by decide : 1 ≤ 3), show Finset.Icc (2 : ℕ) 3 = {2, 3} by decide,
      Finset.prod_pair (by decide : (2 : ℕ) ≠ 3)]; simp only [Nat.reduceSub, Nat.cast_ofNat]
    rw [show (2 : ℝ) * Real.pi / k = 2 * x by dsimp [x]; ring,
      show (3 : ℝ) * Real.pi / k = 3 * x by dsimp [x]; ring,
      show (5 : ℝ) * Real.pi / k = 5 * x by dsimp [x]; ring,
      show (6 : ℝ) * Real.pi / k = 6 * x by dsimp [x]; ring,
      show (8 : ℝ) * Real.pi / k = 8 * x by dsimp [x]; ring]
    have hmul : 16 * (Real.sin x ^ 2 - Real.sin (2 * x) ^ 2) *
        (Real.sin x ^ 2 - Real.sin (3 * x) ^ 2) =
        4 * (Real.cos (4 * x) - Real.cos (2 * x)) * (Real.cos (6 * x) - Real.cos (2 * x)) := by
      linear_combination (8 * (Real.sin x ^ 2 - Real.sin (3 * x) ^ 2)) * (ha - hb) +
        (4 * (Real.cos (4 * x) - Real.cos (2 * x))) * (ha - hc)
    linarith
  · rw [coeffS_succ_succ (k := k) (m := 2) (by decide) 0, coeffS_two_zero, coeffS_two_one,
      show (((2 + 1 : ℕ) : ℝ) * Real.pi / k) = 3 * x by dsimp [x]; ring,
      show (2 : ℝ) * Real.pi / k = 2 * x by dsimp [x]; ring]
    linear_combination 2 * ha - 2 * hc + 4 * Real.cos (2 * x) * hb - 2 * hp3

/-- Explicit `m = 1` specialization of `discrete_higher_isoperimetric` (`1 ≤ k`, zero-sum $z$). -/
theorem discrete_higher_isoperimetric_m1 {k : ℕ} (hk : 1 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) ≤
      2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) := by
  have h := discrete_higher_isoperimetric (k := k) (m := 1) le_rfl hk hz
  have hs0 : coeffS k 1 0 = 1 := by rw [coeffS_zero_eq_prod le_rfl]; simp
  rw [hs0, Nat.sub_self, Finset.range_zero, Finset.sum_empty] at h; linarith

/-- Explicit `m = 2` specialization of `discrete_higher_isoperimetric` (`4 ≤ k`, zero-sum $z$). -/
theorem discrete_higher_isoperimetric_m2 {k : ℕ} (hk : 4 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    8 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
        Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) ≤
      4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
          finL2Sq (polygonalTangent z -
            (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
        finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) := by
  have h := discrete_higher_isoperimetric (k := k) (m := 2) (by decide) (by omega) hz
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, zero_add, iterCycDiff_zero,
    coeffS_two_zero, coeffS_two_one, one_mul] at h; linarith

/-- Stability rearrangement (`m = 2`, `4 ≤ k`) bounding the deficit of the `m = 1` discrete
Chakerian isoperimetric inequality. -/
theorem discrete_chakerian_stability_m2 {k : ℕ} (hk : 4 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    2 * Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
      finL2Sq (polygonalTangent z -
        (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) ≤
      (4 * Real.sin (2 * Real.pi / k) ^ 2)⁻¹ *
        (4 * Real.sin (Real.pi / k) ^ 2 *
          (2 * Real.cos (Real.pi / k) ^ 2 *
              (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) -
            finL2Sq (polygonalTangent z - (2 * Complex.I * Real.sin (Real.pi / k) *
              Complex.exp (Complex.I * Real.pi / k)) • z)) +
          finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have h2_le : 2 * Real.pi / k ≤ Real.pi / 2 := by
    rw [div_le_div_iff₀ hk_pos two_pos]
    have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith [Real.pi_pos]
  have hsin2 : 0 < Real.sin (2 * Real.pi / k) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos two_pos Real.pi_pos) hk_pos)
      (by linarith [Real.pi_pos])
  rw [le_inv_mul_iff₀ (by positivity : 0 < 4 * Real.sin (2 * Real.pi / k) ^ 2)]
  linarith [discrete_higher_isoperimetric_m2 hk hz]

/-- Explicit `m = 3` specialization of `discrete_higher_isoperimetric` (`6 ≤ k`, zero-sum $z$). -/
theorem discrete_higher_isoperimetric_m3 {k : ℕ} (hk : 6 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    2 * (2 * Real.cos (5 * Real.pi / k) ^ 2 -
          Real.cos (6 * Real.pi / k) - Real.cos (8 * Real.pi / k)) *
        finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
      4 * (1 + 2 * Real.cos (2 * Real.pi / k)) * Real.sin (2 * Real.pi / k) ^ 2 *
        finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) -
      finL2Sq (cycDiff (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z)) ≤
      4 * Real.cos (Real.pi / k) ^ 2 *
        (2 * Real.cos (5 * Real.pi / k) ^ 2 -
          Real.cos (6 * Real.pi / k) - Real.cos (8 * Real.pi / k)) *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) := by
  have h := discrete_higher_isoperimetric (k := k) (m := 3) (by decide) (by omega) hz
  obtain ⟨h0, h1, h2⟩ := coeffS_three_vals k
  rw [show (3 : ℕ) - 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, zero_add,
    iterCycDiff_zero, iterCycDiff_succ, iterCycDiff_zero, h0, h1, h2, one_mul] at h; linarith

/-- Stability rearrangement (`m = 3`, `6 ≤ k`) bounding the deficit of the `m = 2` inequality. -/
theorem discrete_higher_stability_m3 {k : ℕ} (hk : 6 ≤ k) {z : Fin k → ℂ}
    (hz : ∑ j : Fin k, z j = 0) :
    4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
        finL2Sq (polygonalTangent z -
          (2 * Complex.I * Real.sin (Real.pi / k) * Complex.exp (Complex.I * Real.pi / k)) • z) +
      finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) -
      8 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
        Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) ≤
      (4 * Real.sin (3 * Real.pi / k) ^ 2)⁻¹ *
        (-16 * (1 + 2 * Real.cos (2 * Real.pi / k)) * Real.sin (Real.pi / k) ^ 4 *
            (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) -
          4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
            finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) +
          finL2Sq (cycDiff (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z))) := by
  have h := discrete_wirtinger_S_stab (k := k) (m := 2) (by decide) (by omega) hz
  rw [show (2 : ℕ) - 1 = 1 from rfl, Finset.sum_range_one, Finset.sum_range_succ,
    Finset.sum_range_one, zero_add, coeffS_two_zero, coeffS_two_one, one_mul, one_mul] at h
  have h0_eq : cycShiftRight (iterCycDiff (0 + 2) z) +
      (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff 0 z =
      polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z := by
    rw [zero_add, iterCycDiff_zero]; rfl
  have h1_eq : cycShiftRight (iterCycDiff (1 + 2) z) +
      (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • iterCycDiff 1 z =
      cycDiff (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) := by
    rw [← iterCycDiff_polygonalCurvature_add 1 z, iterCycDiff_succ, iterCycDiff_zero]
  have htrig : 4 * Real.sin (Real.pi / k) ^ 2 *
      (-4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2)) =
      -16 * (1 + 2 * Real.cos (2 * Real.pi / k)) * Real.sin (Real.pi / k) ^ 4 := by
    rw [show 2 * Real.pi / k = 2 * (Real.pi / k) by ring, Real.sin_two_mul, Real.cos_two_mul]; ring
  rw [h0_eq, h1_eq, show (((2 + 1 : ℕ) : ℝ) * Real.pi / k) = 3 * Real.pi / k by push_cast; ring,
    htrig] at h
  have hl : -4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
      (finL2Sq (cycDiff z) - 4 * Real.sin (Real.pi / k) ^ 2 * finL2Sq z) +
      finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) =
      4 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
        finL2Sq (polygonalTangent z - (2 * Complex.I * Real.sin (Real.pi / k) *
          Complex.exp (Complex.I * Real.pi / k)) • z) +
      finL2Sq (polygonalCurvature z + (4 * Real.sin (Real.pi / k) ^ 2 : ℂ) • z) -
      8 * (Real.sin (2 * Real.pi / k) ^ 2 - Real.sin (Real.pi / k) ^ 2) *
        Real.cos (Real.pi / k) ^ 2 *
        (polygonalSumSqSides z - 4 * Real.tan (Real.pi / k) * polygonalSignedArea z) := by
    rw [polygonal_wirtinger_identity z]; ring
  rw [hl] at h; convert h using 2; ring
end ExplicitLowOrder
/-! ### Section 6: Intended-Domain Strict and Equality Witnesses (`k = 6` and `k = 9`) -/
section GeometricWitnesses
/-- Strict inequality in `discrete_higher_isoperimetric` at `k = 6, m = 2` on
`witnessSixStrict`. -/
theorem discrete_higher_isoperimetric_witnessSixStrict_strict :
    0 < 2 * coeffS 6 2 0 * Real.cos (Real.pi / 6) ^ 2 *
          (polygonalSumSqSides witnessSixStrict -
            4 * Real.tan (Real.pi / 6) * polygonalSignedArea witnessSixStrict) -
        coeffS 6 2 0 * finL2Sq (polygonalTangent witnessSixStrict -
          (2 * Complex.I * Real.sin (Real.pi / 6) * Complex.exp (Complex.I * Real.pi / 6)) •
            witnessSixStrict) +
        ∑ l ∈ Finset.range (2 - 1), coeffS 6 2 (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature witnessSixStrict +
            (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • witnessSixStrict)) := by
  have heq := discrete_higher_isoperimetric_eq_wirtinger_S (k := 6) (m := 2) witnessSixStrict
  simp only [Nat.cast_ofNat] at heq; rw [heq]; exact discrete_wirtinger_S_witnessSixStrict_strict
/-- Exact equality in `discrete_higher_isoperimetric` at `k = 6, m = 2` on `witnessSixEq`. -/
theorem discrete_higher_isoperimetric_witnessSixEq_eq :
    2 * coeffS 6 2 0 * Real.cos (Real.pi / 6) ^ 2 *
          (polygonalSumSqSides witnessSixEq -
            4 * Real.tan (Real.pi / 6) * polygonalSignedArea witnessSixEq) -
        coeffS 6 2 0 * finL2Sq (polygonalTangent witnessSixEq -
          (2 * Complex.I * Real.sin (Real.pi / 6) * Complex.exp (Complex.I * Real.pi / 6)) •
            witnessSixEq) +
        ∑ l ∈ Finset.range (2 - 1), coeffS 6 2 (l + 1) *
          finL2Sq (iterCycDiff l (polygonalCurvature witnessSixEq +
            (4 * Real.sin (Real.pi / 6) ^ 2 : ℂ) • witnessSixEq)) = 0 := by
  have heq := discrete_higher_isoperimetric_eq_wirtinger_S (k := 6) (m := 2) witnessSixEq
  simp only [Nat.cast_ofNat] at heq; rw [heq]; exact discrete_wirtinger_S_witnessSixEq_eq_zero
/-- Strict inequality witness `regularKgon 9 3` for `discrete_higher_perimeter_even` at
`k = 9, m = 2` (satisfying `4 * 2 < 9`). -/
noncomputable def witnessNineStrict : Fin 9 → ℂ := regularKgon 9 3
/-- Definitional unfolding of `DiscreteFourier.witnessNineStrict`. -/
theorem witnessNineStrict_def : witnessNineStrict = regularKgon 9 3 := rfl
@[simp, grind =]
theorem witnessNineStrict_apply (j : Fin 9) : witnessNineStrict j = omega 9 (3 * j.1) := rfl
/-- `witnessNineStrict` has zero sum over `Fin 9`. -/
theorem sum_witnessNineStrict : ∑ j : Fin 9, witnessNineStrict j = 0 := by
  rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 9), witnessNineStrict_def,
    fourierCoeff_regularKgon_nat (by decide)]; norm_num
/-- Strict inequality in `discrete_higher_perimeter_even` at `k = 9, m = 2` on
`witnessNineStrict`. -/
theorem discrete_higher_perimeter_even_witnessNineStrict_strict : 2 * Real.cos (Real.pi / 9) ^ 2 *
        (polygonalPerimeter witnessNineStrict ^ 2 -
          4 * (9 : ℝ) * Real.tan (Real.pi / 9) * polygonalSignedArea witnessNineStrict) <
      (9 : ℝ) * finL2Sq (polygonalTangent witnessNineStrict -
          (2 * Complex.I * Real.sin (Real.pi / 9) * Complex.exp (Complex.I * Real.pi / 9)) •
            witnessNineStrict) +
        (9 : ℝ) * |coeffS 9 2 0|⁻¹ *
          ∑ l ∈ Finset.range (2 - 1), coeffS 9 2 (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature witnessNineStrict +
              (4 * Real.sin (Real.pi / 9) ^ 2 : ℂ) • witnessNineStrict)) := by
  have hle := discrete_higher_perimeter_even (k := 9) (m := 2) (by decide) (by decide)
    ⟨1, rfl⟩ sum_witnessNineStrict
  have heq := discrete_higher_perimeter_even_eq_iff (k := 9) (m := 2) (by decide) (by decide)
    ⟨1, rfl⟩ sum_witnessNineStrict
  simp only [Nat.cast_ofNat] at hle heq
  refine lt_of_le_of_ne hle (heq.not.mpr fun ⟨ν, ζ, _, hν_range, hz⟩ ↦ ?_)
  have hfc := congrArg (fun w ↦ fourierCoeff 9 w (3 : Fin 9)) hz
  have hne : ν ≠ (3 : Fin 9) := fun e ↦ by subst e; omega
  rw [witnessNineStrict_def, fourierCoeff_smul, fourierCoeff_regularKgon_nat (by decide),
    fourierCoeff_regularKgon (by decide : 1 ≤ 9) ν (3 : Fin 9), ite_eq_right hne, mul_zero] at hfc
  norm_num at hfc
/-- Multi-mode non-equilateral witness `regularKgon 9 1 + regularKgon 9 2` on `Fin 9 → ℂ`. -/
noncomputable def witnessNineMulti : Fin 9 → ℂ := regularKgon 9 1 + regularKgon 9 2
/-- Definitional unfolding of `DiscreteFourier.witnessNineMulti`. -/
theorem witnessNineMulti_def : witnessNineMulti = regularKgon 9 1 + regularKgon 9 2 := rfl
@[simp, grind =]
theorem witnessNineMulti_apply (j : Fin 9) :
    witnessNineMulti j = omega 9 (1 * j.1) + omega 9 (2 * j.1) := rfl
/-- `witnessNineMulti` has zero sum over `Fin 9`. -/
theorem sum_witnessNineMulti : ∑ j : Fin 9, witnessNineMulti j = 0 := by
  rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 9), witnessNineMulti_def, fourierCoeff_add,
    fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide)]; norm_num
/-- Exact equality in `discrete_higher_perimeter_even` at `k = 9, m = 2` on `regularKgon 9 2`
(`4 * 2 < 9`). -/
theorem discrete_higher_perimeter_even_regularNineTwo_eq : 2 * Real.cos (Real.pi / 9) ^ 2 *
        (polygonalPerimeter (regularKgon 9 2) ^ 2 -
          4 * (9 : ℝ) * Real.tan (Real.pi / 9) * polygonalSignedArea (regularKgon 9 2)) =
      (9 : ℝ) * finL2Sq (polygonalTangent (regularKgon 9 2) -
          (2 * Complex.I * Real.sin (Real.pi / 9) * Complex.exp (Complex.I * Real.pi / 9)) •
            regularKgon 9 2) +
        (9 : ℝ) * |coeffS 9 2 0|⁻¹ *
          ∑ l ∈ Finset.range (2 - 1), coeffS 9 2 (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature (regularKgon 9 2) +
              (4 * Real.sin (Real.pi / 9) ^ 2 : ℂ) • regularKgon 9 2)) := by
  have hsum : ∑ j : Fin 9, regularKgon 9 2 j = 0 := by
    rw [sum_eq_zero_iff_fourierCoeff_zero (by decide : 1 ≤ 9),
      fourierCoeff_regularKgon_nat (by decide)]; norm_num
  have heq := discrete_higher_perimeter_even_eq_iff (k := 9) (m := 2) (by decide) (by decide)
    ⟨1, rfl⟩ hsum
  simp only [Nat.cast_ofNat] at heq
  exact heq.mpr ⟨(2 : Fin 9), 1, by decide, Or.inl (by decide), by simp⟩
/-- `witnessNineMulti` attains strict inequality in `discrete_higher_perimeter_even` at
`k = 9, m = 2`. -/
theorem discrete_higher_perimeter_even_witnessNineMulti_strict : 2 * Real.cos (Real.pi / 9) ^ 2 *
        (polygonalPerimeter witnessNineMulti ^ 2 -
          4 * (9 : ℝ) * Real.tan (Real.pi / 9) * polygonalSignedArea witnessNineMulti) <
      (9 : ℝ) * finL2Sq (polygonalTangent witnessNineMulti -
          (2 * Complex.I * Real.sin (Real.pi / 9) * Complex.exp (Complex.I * Real.pi / 9)) •
            witnessNineMulti) +
        (9 : ℝ) * |coeffS 9 2 0|⁻¹ *
          ∑ l ∈ Finset.range (2 - 1), coeffS 9 2 (l + 1) *
            finL2Sq (iterCycDiff l (polygonalCurvature witnessNineMulti +
              (4 * Real.sin (Real.pi / 9) ^ 2 : ℂ) • witnessNineMulti)) := by
  have hle := discrete_higher_perimeter_even (k := 9) (m := 2) (by decide) (by decide)
    ⟨1, rfl⟩ sum_witnessNineMulti
  have heq := discrete_higher_perimeter_even_eq_iff (k := 9) (m := 2) (by decide) (by decide)
    ⟨1, rfl⟩ sum_witnessNineMulti
  simp only [Nat.cast_ofNat] at hle heq
  refine lt_of_le_of_ne hle (heq.not.mpr fun ⟨ν, ζ, _, _, hz⟩ ↦ ?_)
  by_cases hν1 : ν = (1 : Fin 9)
  · subst hν1; have h := congrArg (fun w ↦ fourierCoeff 9 w (2 : Fin 9)) hz
    rw [witnessNineMulti_def, fourierCoeff_add, fourierCoeff_smul,
      fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon (by decide : 1 ≤ 9) (1 : Fin 9) (2 : Fin 9)] at h; norm_num at h
  · have h := congrArg (fun w ↦ fourierCoeff 9 w (1 : Fin 9)) hz
    rw [witnessNineMulti_def, fourierCoeff_add, fourierCoeff_smul,
      fourierCoeff_regularKgon_nat (by decide), fourierCoeff_regularKgon_nat (by decide),
      fourierCoeff_regularKgon (by decide : 1 ≤ 9) ν (1 : Fin 9), ite_eq_right hν1] at h
    norm_num at h
end GeometricWitnesses

end Papers.arxiv_2111_13352.DiscreteFourier
