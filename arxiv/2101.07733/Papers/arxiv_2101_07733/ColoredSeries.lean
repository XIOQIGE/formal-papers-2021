module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Papers.arxiv_2101_07733.ColoredPoly
public import Papers.arxiv_2101_07733.Defs

import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Colored Superdiagonal Compositions: Generating Functions and Enumeration

Formalization of the generating functions $C_m(x)$ and $C(x)$, double-sum enumeration formulas for
$c(n)$, and initial values from Section 3 of *Palindromic and Colored Superdiagonal Compositions*
by Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez (`arXiv:2101.07733v1`).

## Main declarations

- `Papers.arxiv_2101_07733.coloredSuperdiagPartsSeries`,
  `Papers.arxiv_2101_07733.coloredSuperdiagSeries`,
  `Papers.arxiv_2101_07733.coloredSuperdiagPartsSeries_eq`,
  `Papers.arxiv_2101_07733.coloredSuperdiagSeries_eq_tsum`: generating functions $C_m(x)$ and
  $C(x)$ in `PowerSeries ℤ` with product topology.
- `Papers.arxiv_2101_07733.summable_coloredSuperdiagCount_double`,
  `Papers.arxiv_2101_07733.coloredSuperdiagCount_eq_sum_range_double`,
  `Papers.arxiv_2101_07733.coloredSuperdiagCount_eq_tsum_double`,
  `Papers.arxiv_2101_07733.coloredSuperdiagCount_eq_tsum_subsetChoose`: double-sum formulas for
  $c(n)$.
- `Papers.arxiv_2101_07733.coloredSuperdiagCount_first_11`: verification of $c(0), \dots,
  c(10)$.

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 3 (Theorem 3.2, lines 266--278): `coloredSuperdiagPartsSeries`,
  `coloredSuperdiagSeries`, `tsum_ite_le_mul_X_pow_eq`, `coloredSuperdiagPartsSeries_eq_prod`,
  `coloredSuperdiagPartsSeries_eq`, `summable_coloredSuperdiagSeries_rhs`,
  `hasSum_coloredSuperdiagSeries_monomials`, `hasSum_coloredSuperdiagSeries`,
  `coloredSuperdiagSeries_eq_tsum`.
- Section 3 (lines 281--289): `summable_coloredSuperdiagCount_double`,
  `coloredSuperdiagCount_eq_sum_range_double`, `coloredSuperdiagCount_eq_tsum_double`,
  `summable_coloredSuperdiagCount_subsetChoose`, `coloredSuperdiagCount_eq_tsum_subsetChoose`,
  `coloredSuperdiagCount_first_11`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_07733

/-! ### 1. Generating Functions $C_m(x)$, $C(x)$, and Series Factorization -/

/-- Formal generating series $C_m(x) = \sum_{n \ge 0} c(n, m) x^n$ for colored superdiagonal
compositions with exactly $m$ parts. -/
@[expose] def coloredSuperdiagPartsSeries (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (coloredSuperdiagPartsCount n m : ℤ)

/-- Definitional unfolding of `coloredSuperdiagPartsSeries`. -/
theorem coloredSuperdiagPartsSeries_def (m : ℕ) :
    coloredSuperdiagPartsSeries m = PowerSeries.mk fun n ↦ (coloredSuperdiagPartsCount n m : ℤ) :=
  rfl

/-- Coefficient extraction for `coloredSuperdiagPartsSeries`. -/
@[simp]
theorem coeff_coloredSuperdiagPartsSeries (m n : ℕ) :
    PowerSeries.coeff n (coloredSuperdiagPartsSeries m) = (coloredSuperdiagPartsCount n m : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Formal generating series $C(x) = \sum_{n \ge 0} c(n) x^n$ for all colored superdiagonal
compositions. -/
@[expose] def coloredSuperdiagSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (coloredSuperdiagCount n : ℤ)

/-- Definitional unfolding of `coloredSuperdiagSeries`. -/
theorem coloredSuperdiagSeries_def :
    coloredSuperdiagSeries = PowerSeries.mk fun n ↦ (coloredSuperdiagCount n : ℤ) :=
  rfl

/-- Coefficient extraction for `coloredSuperdiagSeries`. -/
@[simp]
theorem coeff_coloredSuperdiagSeries (n : ℕ) :
    PowerSeries.coeff n coloredSuperdiagSeries = (coloredSuperdiagCount n : ℤ) :=
  PowerSeries.coeff_mk n _

private lemma isUnit_one_sub_X_pow_two_mul (m : ℕ) :
    IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * m)) := by
  have hinv : ((PowerSeries.invOneSubPow ℤ (2 * m))⁻¹ : (PowerSeries ℤ)ˣ).val =
      (1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * m) := by
    change (PowerSeries.invOneSubPow ℤ (2 * m)).inv = _
    exact PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ (2 * m)
  rw [← hinv]
  exact Units.isUnit _

private lemma inverse_one_sub_X_pow_eq (d : ℕ) :
    Ring.inverse ((1 - PowerSeries.X : PowerSeries ℤ) ^ d) =
      (PowerSeries.invOneSubPow ℤ d).val := by
  let u : (PowerSeries ℤ)ˣ := (PowerSeries.invOneSubPow ℤ d)⁻¹
  have hu : (u : PowerSeries ℤ) = (1 - PowerSeries.X : PowerSeries ℤ) ^ d := by
    change (PowerSeries.invOneSubPow ℤ d).inv = _
    exact PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ d
  rw [← hu, Ring.inverse_unit]
  rfl

private lemma invOneSubPow_two_pow (m : ℕ) :
    PowerSeries.invOneSubPow ℤ 2 ^ m = PowerSeries.invOneSubPow ℤ (2 * m) := by
  induction m with
  | zero => simp [PowerSeries.invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, mul_add, mul_one, PowerSeries.invOneSubPow_add]

section GeneratingFunction

open scoped PowerSeries.WithPiTopology

private def tailLinearSeries (l : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun i ↦ if l ≤ i then (i : ℤ) else 0

private lemma hasSum_ite_le_mul_X_pow_clean (l : ℕ) :
    HasSum (fun i : ℕ ↦ if l ≤ i then (i : PowerSeries ℤ) * PowerSeries.X ^ i else 0)
      (tailLinearSeries l) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  have hcast : ∀ n : ℕ, (n : PowerSeries ℤ) = PowerSeries.C (n : ℤ) := fun n ↦
    (map_natCast (PowerSeries.C : ℤ →+* PowerSeries ℤ) n).symm
  have hval :
      PowerSeries.coeff d (if l ≤ d then (d : PowerSeries ℤ) * PowerSeries.X ^ d else 0) =
        PowerSeries.coeff d (tailLinearSeries l) := by
    rw [tailLinearSeries, PowerSeries.coeff_mk]
    split_ifs
    · rw [hcast, PowerSeries.coeff_C_mul_X_pow, ite_eq_left rfl]
    · simp
  rw [← hval]
  refine hasSum_single d fun i hi ↦ ?_
  split_ifs
  · rw [hcast, PowerSeries.coeff_C_mul_X_pow, ite_eq_right hi.symm]
  · simp

/-- Rational evaluation $\sum_{i \ge l} i X^i = \frac{l - (l - 1) X}{(1 - X)^2} X^l$ for
$l \ge 1$ in `PowerSeries.WithPiTopology`. -/
theorem tsum_ite_le_mul_X_pow_eq {l : ℕ} (hl : 1 ≤ l) :
    (∑' i : ℕ, if l ≤ i then (i : PowerSeries ℤ) * PowerSeries.X ^ i else 0) =
      (((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X : Polynomial ℤ) :
          PowerSeries ℤ) *
        PowerSeries.X ^ l * Ring.inverse ((1 - PowerSeries.X) ^ 2) := by
  rw [(hasSum_ite_le_mul_X_pow_clean l).tsum_eq]
  have hunit : IsUnit ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2) := by
    simpa using isUnit_one_sub_X_pow_two_mul 1
  rw [Ring.eq_mul_inverse_iff_mul_eq _ _ _ hunit]
  ext n
  have hstep1 : ∀ m : ℕ, PowerSeries.coeff m (tailLinearSeries l * (1 - PowerSeries.X)) =
      if m < l then 0 else if m = l then (l : ℤ) else 1 := by
    intro m; rcases m with _ | m
    · simp [tailLinearSeries, show ¬ l ≤ 0 by omega, show 0 < l by omega]
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, tailLinearSeries,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      split_ifs <;> omega
  have hcoeff_lhs : PowerSeries.coeff n (tailLinearSeries l * (1 - PowerSeries.X) ^ 2) =
      if n = l then (l : ℤ) else if n = l + 1 then -((l - 1 : ℕ) : ℤ) else 0 := by
    rw [sq, ← mul_assoc]; rcases n with _ | n
    · have h0 : PowerSeries.coeff 0 (tailLinearSeries l * (1 - PowerSeries.X)) = 0 := by
        rw [hstep1 0, ite_eq_left (by omega)]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, PowerSeries.constantCoeff_one,
        PowerSeries.constantCoeff_X, sub_zero, mul_one, ← PowerSeries.coeff_zero_eq_constantCoeff,
        h0, ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X, hstep1 (n + 1), hstep1 n]
      split_ifs <;> omega
  have hcoeff_rhs : PowerSeries.coeff n
      ((((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X : Polynomial ℤ) :
          PowerSeries ℤ) * PowerSeries.X ^ l) =
      if n = l then (l : ℤ) else if n = l + 1 then -((l - 1 : ℕ) : ℤ) else 0 := by
    have hpoly_coeff : ∀ m : ℕ,
        (((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X : Polynomial ℤ) :
            PowerSeries ℤ).coeff m =
          if m = 0 then (l : ℤ) else if m = 1 then -((l - 1 : ℕ) : ℤ) else 0 := by
      intro m
      rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_natCast_ite,
        show ((l - 1 : ℕ) : Polynomial ℤ) = Polynomial.C ((l - 1 : ℕ) : ℤ) by rfl,
        Polynomial.coeff_C_mul]
      rcases m with _ | _ | m <;> simp [Polynomial.coeff_X]
    rw [mul_comm, PowerSeries.coeff_X_pow_mul']
    split_ifs with hln hnl hnl1
    · rw [hpoly_coeff, hnl, Nat.sub_self, ite_eq_left rfl]
    · rw [hpoly_coeff, hnl1, show l + 1 - l = 1 by omega]; simp
    · rw [hpoly_coeff]; split_ifs <;> omega
    all_goals omega
  exact hcoeff_lhs.trans hcoeff_rhs.symm

@[to_additive sum_Icc_one_eq_sum_fin]
private lemma prod_Icc_one_eq_prod_fin {M : Type*} [CommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∏ l ∈ Finset.Icc 1 m, f l = ∏ i : Fin m, f ((i : ℕ) + 1) :=
  Finset.prod_bij (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl; omega⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a ha b hb h ↦ by rw [Finset.mem_Icc] at ha hb; have := Fin.mk.inj h; omega)
    (fun i _ ↦ ⟨(i : ℕ) + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ext; simp⟩)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl; dsimp; rw [Nat.sub_add_cancel hl.1])

/-- Product factorization of the $m$-part colored superdiagonal generating series $C_m(x)$. -/
theorem coloredSuperdiagPartsSeries_eq_prod (m : ℕ) :
    coloredSuperdiagPartsSeries m =
      ∏ l ∈ Finset.Icc 1 m,
        ∑' i : ℕ, if l ≤ i then (i : PowerSeries ℤ) * PowerSeries.X ^ i else 0 := by
  have htsum :
      (∏ l ∈ Finset.Icc 1 m,
          ∑' i : ℕ, if l ≤ i then (i : PowerSeries ℤ) * PowerSeries.X ^ i else 0) =
        ∏ l ∈ Finset.Icc 1 m, tailLinearSeries l :=
    Finset.prod_congr rfl fun l _ ↦ (hasSum_ite_le_mul_X_pow_clean l).tsum_eq
  rw [htsum]; ext n
  rw [coeff_coloredSuperdiagPartsSeries, coloredSuperdiagPartsCount_eq_sum_blocks_prod,
    PowerSeries.coeff_prod]
  let S := {f ∈ Finset.finsuppAntidiag (Finset.Icc 1 m) n | ∀ l ∈ Finset.Icc 1 m, l ≤ f l}
  have hzero :
      ∑ f ∈ Finset.finsuppAntidiag (Finset.Icc 1 m) n,
          ∏ l ∈ Finset.Icc 1 m, PowerSeries.coeff (f l) (tailLinearSeries l) =
        ((∑ f ∈ S, ∏ l ∈ Finset.Icc 1 m, f l : ℕ) : ℤ) := by
    rw [← Finset.sum_filter_of_ne (p := fun f ↦ ∀ l ∈ Finset.Icc 1 m, l ≤ f l)]
    · push_cast
      refine Finset.sum_congr rfl fun f hf ↦ Finset.prod_congr rfl fun l hl ↦ ?_
      rw [tailLinearSeries, PowerSeries.coeff_mk, ite_eq_left ((Finset.mem_filter.mp hf).2 l hl)]
    · intro f _ hne; contrapose! hne; refine Finset.prod_eq_zero_iff.mpr ?_
      rcases hne with ⟨l, hl, hlt⟩; exact ⟨l, hl, by simp [tailLinearSeries, hlt]⟩
  rw [hzero]; congr 1
  let toFinsupp (c : Composition n) : ℕ →₀ ℕ :=
    Finsupp.onFinset (Finset.Icc 1 m)
      (fun l ↦ if 1 ≤ l ∧ l ≤ m then c.blocks[l - 1]?.getD 0 else 0)
      (fun l hl ↦ by rw [Finset.mem_Icc]; by_contra hnot; simp [hnot] at hl)
  have hget {c : Composition n} (hc : c.length = m) (i : Fin m) :
      c.blocks[(i : ℕ)]?.getD 0 = c.blocksFun ⟨i, by omega⟩ := by
    have hi : (i : ℕ) < c.blocks.length := by rw [c.blocks_length, hc]; exact i.2
    simp [hi, Composition.blocksFun]
  refine Finset.sum_bij' (fun c _ ↦ toFinsupp c)
    (fun f hf ↦ {
      blocks := List.ofFn fun i : Fin m ↦ f ((i : ℕ) + 1)
      blocks_pos := fun {x} hx ↦ by
        rw [List.mem_ofFn] at hx; rcases hx with ⟨i, rfl⟩
        have := (Finset.mem_filter.mp hf).2 ((i : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        omega
      blocks_sum := by
        rw [List.sum_ofFn, ← sum_Icc_one_eq_sum_fin]
        exact (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp hf).1).1 })
    ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, Finsupp.support_onFinset_subset⟩, ?_⟩
    · rw [sum_Icc_one_eq_sum_fin]
      calc
        ∑ i : Fin m, toFinsupp c ((i : ℕ) + 1)
            = ∑ i : Fin m, c.blocksFun ⟨i, by rw [hc.2]; exact i.2⟩ :=
          Finset.sum_congr rfl fun i _ ↦ by
            simp only [toFinsupp, Finsupp.onFinset_apply, Nat.add_sub_cancel]
            rw [ite_eq_left ⟨by omega, by omega⟩, hget hc.2 i]
        _ = ∑ i : Fin c.length, c.blocksFun i :=
          Fintype.sum_equiv (finCongr hc.2).symm _ _ fun _ ↦ rfl
        _ = n := c.sum_blocksFun
    · intro l hl; rw [Finset.mem_Icc] at hl
      simp only [toFinsupp, Finsupp.onFinset_apply, ite_eq_left hl]
      have hidx : l - 1 < c.length := by rw [hc.2]; omega
      rw [hget hc.2 ⟨l - 1, by omega⟩]
      have hsup : (l - 1) + 1 ≤ c.blocksFun ⟨l - 1, hidx⟩ :=
        isSuperdiagonal_iff.mp hc.1 ⟨l - 1, hidx⟩
      rw [Nat.sub_add_cancel hl.1] at hsup; exact hsup
  · intro f hf; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, by simp [Composition.length]⟩
    rw [isSuperdiagonal_iff]; intro i
    have hi : (i : ℕ) < m := by simpa [Composition.length] using i.2
    have hge := (Finset.mem_filter.mp hf).2 ((i : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    simpa [Composition.blocksFun] using hge
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    ext1; refine List.ext_getElem (by simp [hc.2]) fun i hi₁ hi₂ ↦ ?_
    simp only [List.length_ofFn] at hi₁
    simp only [List.getElem_ofFn, toFinsupp, Finsupp.onFinset_apply, Nat.add_sub_cancel,
      ite_eq_left (⟨by omega, by omega⟩ : 1 ≤ i + 1 ∧ i + 1 ≤ m)]
    simp [hi₂]
  · intro f hf; ext l; simp only [toFinsupp, Finsupp.onFinset_apply]
    split_ifs with hl
    · simp only [List.getElem?_ofFn]
      rw [dite_eq_left (by omega : l - 1 < m), Option.getD_some, Nat.sub_add_cancel hl.1]
    · have hnot : l ∉ Finset.Icc 1 m := by simpa [Finset.mem_Icc] using hl
      have hsupp := (Finset.mem_finsuppAntidiag.mp (Finset.mem_filter.mp hf).1).2
      exact (Finsupp.notMem_support_iff.mp fun hmem ↦ hnot (hsupp hmem)).symm
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    rw [← c.ofFn_blocksFun, List.prod_ofFn, prod_Icc_one_eq_prod_fin]; symm
    calc
      ∏ i : Fin m, toFinsupp c ((i : ℕ) + 1)
          = ∏ i : Fin m, c.blocksFun ⟨i, by rw [hc.2]; exact i.2⟩ :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp only [toFinsupp, Finsupp.onFinset_apply, Nat.add_sub_cancel,
            ite_eq_left (⟨by omega, by omega⟩ : 1 ≤ (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ m), hget hc.2 i]
      _ = ∏ i : Fin c.length, c.blocksFun i :=
        Fintype.prod_equiv (finCongr hc.2).symm _ _ fun _ ↦ rfl

private lemma sum_Icc_one_eq_choose_two (m : ℕ) :
    ∑ l ∈ Finset.Icc 1 m, l = (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Nat.choose_succ_succ (m + 1) 1,
      Nat.choose_one_right, add_comm]

/-- Closed rational form
$C_m(x) = \frac{x^{\binom{m+1}{2}}}{(1 - x)^{2m}} Q_m(x)$ for $m \in \mathbb{N}$ (with
$(1 - x)^{2m}$ a unit in `PowerSeries ℤ`). -/
theorem coloredSuperdiagPartsSeries_eq (m : ℕ) :
    coloredSuperdiagPartsSeries m =
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
        Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
        (coloredSuperdiagPoly m : PowerSeries ℤ) := by
  rw [coloredSuperdiagPartsSeries_eq_prod]
  have hcongr :
      (∏ l ∈ Finset.Icc 1 m,
          ∑' i : ℕ, if l ≤ i then (i : PowerSeries ℤ) * PowerSeries.X ^ i else 0) =
        ∏ l ∈ Finset.Icc 1 m,
          ((((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X : Polynomial ℤ) :
              PowerSeries ℤ) *
            PowerSeries.X ^ l * Ring.inverse ((1 - PowerSeries.X) ^ 2)) :=
    Finset.prod_congr rfl fun l hl ↦ tsum_ite_le_mul_X_pow_eq (Finset.mem_Icc.mp hl).1
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hpoly :
      (∏ l ∈ Finset.Icc 1 m,
          (((l : Polynomial ℤ) - ((l - 1 : ℕ) : Polynomial ℤ) * Polynomial.X : Polynomial ℤ) :
            PowerSeries ℤ)) =
        (coloredSuperdiagPoly m : PowerSeries ℤ) := by
    rw [coloredSuperdiagPoly_def, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_prod Polynomial.coeToPowerSeries.ringHom]; rfl
  have hx : (∏ l ∈ Finset.Icc 1 m, (PowerSeries.X : PowerSeries ℤ) ^ l) =
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 := by
    rw [Finset.prod_pow_eq_pow_sum, sum_Icc_one_eq_choose_two]
  have hinv : (∏ _l ∈ Finset.Icc 1 m, Ring.inverse ((1 - PowerSeries.X : PowerSeries ℤ) ^ 2)) =
      Ring.inverse ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * m)) := by
    rw [Finset.prod_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
      inverse_one_sub_X_pow_eq 2, inverse_one_sub_X_pow_eq (2 * m),
      ← Units.val_pow_eq_pow_val, invOneSubPow_two_pow]
  rw [hpoly, hx, hinv]; ring

private lemma le_choose_succ_two (m : ℕ) : m ≤ (m + 1).choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right]
    omega

private lemma hasSum_coloredSuperdiagPartsSeries :
    HasSum coloredSuperdiagPartsSeries coloredSuperdiagSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d
  have hcongr :
      (fun m ↦ PowerSeries.coeff d (coloredSuperdiagPartsSeries m)) =
        fun m ↦ (coloredSuperdiagPartsCount d m : ℤ) :=
    funext fun m ↦ coeff_coloredSuperdiagPartsSeries m d
  rw [hcongr, coeff_coloredSuperdiagSeries, coloredSuperdiagCount_eq_sum_range]
  push_cast
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hm
  have hlt : d < (m + 1).choose 2 := lt_of_lt_of_le hm (le_choose_succ_two m)
  rw [coloredSuperdiagPartsCount_eq_zero_of_lt hlt, Nat.cast_zero]

private lemma hasSum_coloredSuperdiagSeries_rhs :
    HasSum (fun m : ℕ ↦
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
        Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
        (coloredSuperdiagPoly m : PowerSeries ℤ)) coloredSuperdiagSeries := by
  have heq :
      (fun m : ℕ ↦
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
          Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
          (coloredSuperdiagPoly m : PowerSeries ℤ)) =
        coloredSuperdiagPartsSeries :=
    funext fun m ↦ (coloredSuperdiagPartsSeries_eq m).symm
  rw [heq]
  exact hasSum_coloredSuperdiagPartsSeries

/-- Summability of the generating series terms
$m \mapsto \frac{x^{\binom{m+1}{2}}}{(1 - x)^{2m}} Q_m(x)$ in `PowerSeries.WithPiTopology`. -/
theorem summable_coloredSuperdiagSeries_rhs :
    Summable fun m : ℕ ↦
      (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
        Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
        (coloredSuperdiagPoly m : PowerSeries ℤ) :=
  hasSum_coloredSuperdiagSeries_rhs.summable

/-- Monomial expansion $\sum_{n \ge 0} c(n) X^n = C(x)$ as a `HasSum` witness in
`PowerSeries.WithPiTopology`. -/
theorem hasSum_coloredSuperdiagSeries_monomials :
    HasSum (fun n : ℕ ↦ (coloredSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n)
      coloredSuperdiagSeries := by
  have heq :
      (fun n : ℕ ↦ (coloredSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n) =
        (fun d : ℕ ↦ PowerSeries.monomial d (PowerSeries.coeff d coloredSuperdiagSeries)) := by
    ext n
    rw [coeff_coloredSuperdiagSeries, ← map_natCast (PowerSeries.C : ℤ →+* PowerSeries ℤ),
      PowerSeries.monomial_eq_C_mul_X_pow]
  rw [heq]
  exact PowerSeries.hasSum_of_monomials_self coloredSuperdiagSeries

/-- Monomial expansion $\sum_{n \ge 0} c(n) X^n = C(x)$ in `PowerSeries.WithPiTopology`. -/
theorem hasSum_coloredSuperdiagSeries :
    ∑' n : ℕ, (coloredSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n =
      coloredSuperdiagSeries :=
  hasSum_coloredSuperdiagSeries_monomials.tsum_eq

/-- Generating function for the number of colored superdiagonal compositions (with all
denominators $(1 - x)^{2m}$ units in `PowerSeries ℤ`):
$C(x) = \sum_{m \ge 0} \frac{x^{\binom{m+1}{2}}}{(1 - x)^{2m}} Q_m(x)$ in
`PowerSeries.WithPiTopology`. -/
theorem coloredSuperdiagSeries_eq_tsum :
    coloredSuperdiagSeries =
      ∑' m : ℕ,
        (PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
          Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
          (coloredSuperdiagPoly m : PowerSeries ℤ) :=
  hasSum_coloredSuperdiagSeries_rhs.tsum_eq.symm

end GeneratingFunction

/-! ### 2. Combinatorial Closed Formula and Initial Values -/

private lemma coeff_inverse_one_sub_X_pow_two_mul (m l : ℕ) :
    PowerSeries.coeff l (Ring.inverse ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) =
      Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l := by
  rw [inverse_one_sub_X_pow_eq]
  rcases m with _ | m
  · simp only [mul_zero, PowerSeries.invOneSubPow_zero, Units.val_one, PowerSeries.coeff_one,
      Nat.cast_zero, zero_add]
    rcases l with _ | l
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
        Nat.cast_one, add_sub_cancel_right]
      rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self l), Nat.cast_zero]
  · have hpos : 0 < 2 * (m + 1) := by omega
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ (2 * (m + 1)) hpos,
      PowerSeries.coeff_mk]
    have hsymm : (2 * (m + 1) - 1 + l).choose (2 * (m + 1) - 1) =
        (2 * (m + 1) - 1 + l).choose l := Nat.choose_symm_add
    have hcast : ((2 * (m + 1) - 1 + l : ℕ) : ℤ) = 2 * ((m + 1 : ℕ) : ℤ) + (l : ℤ) - 1 := by
      omega
    rw [hsymm, ← Ring.choose_natCast (R := ℤ), hcast]

private lemma coeff_coloredSuperdiag_term (n m : ℕ) :
    PowerSeries.coeff n
        ((PowerSeries.X : PowerSeries ℤ) ^ (m + 1).choose 2 *
          Ring.inverse ((1 - PowerSeries.X) ^ (2 * m)) *
          (coloredSuperdiagPoly m : PowerSeries ℤ)) =
      ∑ l ∈ Finset.range (n + 1),
        Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
          coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) := by
  rw [mul_assoc, PowerSeries.coeff_X_pow_mul']
  split_ifs with hcn
  · set r : ℕ := n - (m + 1).choose 2
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      coloredSuperdiagPoly_eq_sum]
    have hcongr :
        (∑ l ∈ Finset.range (r + 1),
          PowerSeries.coeff l (Ring.inverse ((1 - PowerSeries.X : PowerSeries ℤ) ^ (2 * m))) *
            PowerSeries.coeff (r - l)
              ((∑ k ∈ Finset.range (m + 1),
                Polynomial.C (coloredSuperdiagPolyCoeff m (k : ℤ)) *
                  Polynomial.X ^ k : Polynomial ℤ) : PowerSeries ℤ)) =
          ∑ l ∈ Finset.range (r + 1),
            Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
              coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlr : l ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
      rw [coeff_inverse_one_sub_X_pow_two_mul, Polynomial.coeff_coe, Polynomial.finsetSum_coeff]
      have hr_eq : ((r - l : ℕ) : ℤ) = (n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ) := by omega
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hrlt
      · rw [hr_eq]
      · rw [← hr_eq, coloredSuperdiagPolyCoeff_of_gt (by omega)]
    rw [hcongr]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ ?_
    rw [Finset.mem_range, not_lt] at hl
    rw [coloredSuperdiagPolyCoeff_of_neg m (by omega), mul_zero]
  · exact (Finset.sum_eq_zero fun l _ ↦ by
      rw [coloredSuperdiagPolyCoeff_of_neg m (by omega), mul_zero]).symm

private lemma coloredSuperdiagPolyCoeff_eq_zero_of_not_mem {n m l : ℕ}
    (hp : (m, l) ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1)) :
    coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) = 0 := by
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hp
  have := le_choose_succ_two m
  exact coloredSuperdiagPolyCoeff_of_neg m (by omega)

private lemma coloredSuperdiagCount_double_support (n : ℕ) :
    ∀ p : ℕ × ℕ, p ∉ Finset.range (n + 1) ×ˢ Finset.range (n + 1) →
      Ring.choose (2 * (p.1 : ℤ) + (p.2 : ℤ) - 1) p.2 *
        coloredSuperdiagPolyCoeff p.1 ((n : ℤ) - ((p.1 + 1).choose 2 : ℤ) - (p.2 : ℤ)) = 0 := by
  rintro ⟨m, l⟩ hp; rw [coloredSuperdiagPolyCoeff_eq_zero_of_not_mem hp, mul_zero]

/-- Summability of the double-sum formula for $c(n)$ over `ℕ × ℕ`. -/
theorem summable_coloredSuperdiagCount_double (n : ℕ) :
    Summable fun p : ℕ × ℕ ↦
      Ring.choose (2 * (p.1 : ℤ) + (p.2 : ℤ) - 1) p.2 *
        coloredSuperdiagPolyCoeff p.1 ((n : ℤ) - ((p.1 + 1).choose 2 : ℤ) - (p.2 : ℤ)) :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1))
    (coloredSuperdiagCount_double_support n)

/-- Finite double-sum combinatorial formula for the number of colored superdiagonal compositions of
`n`:
$c(n) = \sum_{m=0}^n \sum_{\ell=0}^n \binom{2m+\ell-1}{\ell} T(m, n - \binom{m+1}{2} - \ell)$. -/
theorem coloredSuperdiagCount_eq_sum_range_double (n : ℕ) :
    (coloredSuperdiagCount n : ℤ) =
      ∑ m ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
        Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
          coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) := by
  open scoped PowerSeries.WithPiTopology in
  have hcoeff := congrArg (PowerSeries.coeff n) coloredSuperdiagSeries_eq_tsum
  rw [coeff_coloredSuperdiagSeries,
    summable_coloredSuperdiagSeries_rhs.map_tsum _
      (PowerSeries.WithPiTopology.continuous_coeff ℤ n),
    show (∑' m : ℕ, PowerSeries.coeff n _) = ∑' m : ℕ, ∑ l ∈ Finset.range (n + 1),
      Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
        coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) from
      by congr 1; ext m; exact coeff_coloredSuperdiag_term n m] at hcoeff
  rw [hcoeff]
  refine tsum_eq_sum fun m hm ↦ Finset.sum_eq_zero fun l _ ↦ ?_
  exact coloredSuperdiagCount_double_support n (m, l) fun hmem ↦ hm (Finset.mem_product.mp hmem).1

/-- Unconditional double-series combinatorial formula for $c(n)$ for all $n \in \mathbb{N}$:
$c(n) = \sum_{m, \ell \ge 0} \binom{2m+\ell-1}{\ell} T(m, n - \binom{m+1}{2} - \ell)$. -/
theorem coloredSuperdiagCount_eq_tsum_double (n : ℕ) :
    (coloredSuperdiagCount n : ℤ) =
      ∑' p : ℕ × ℕ,
        Ring.choose (2 * (p.1 : ℤ) + (p.2 : ℤ) - 1) p.2 *
          coloredSuperdiagPolyCoeff p.1 ((n : ℤ) - ((p.1 + 1).choose 2 : ℤ) - (p.2 : ℤ)) := by
  rw [coloredSuperdiagCount_eq_sum_range_double, ← Finset.sum_product']
  exact (tsum_eq_sum (coloredSuperdiagCount_double_support n)).symm

/-- Summability of the `subsetChoose` double-sum formula for $c(n)$ over `ℕ × ℕ`. -/
theorem summable_coloredSuperdiagCount_subsetChoose (n : ℕ) :
    Summable fun p : ℕ × ℕ ↦
      (subsetChoose (2 * (p.1 : ℤ) + (p.2 : ℤ) - 1) p.2 : ℤ) *
        coloredSuperdiagPolyCoeff p.1 ((n : ℤ) - ((p.1 + 1).choose 2 : ℤ) - (p.2 : ℤ)) :=
  summable_of_ne_finset_zero (s := Finset.range (n + 1) ×ˢ Finset.range (n + 1)) fun ⟨m, l⟩ hp ↦
    by rw [coloredSuperdiagPolyCoeff_eq_zero_of_not_mem hp, mul_zero]

/-- Positive-integer `subsetChoose` form of the combinatorial formula for $c(n)$ ($1 \le n$):
$c(n) = \sum_{m, \ell \ge 0} \binom{2m+\ell-1}{\ell} T(m, n - \binom{m+1}{2} - \ell)$. -/
theorem coloredSuperdiagCount_eq_tsum_subsetChoose {n : ℕ} (hn : 1 ≤ n) :
    (coloredSuperdiagCount n : ℤ) =
      ∑' p : ℕ × ℕ,
        (subsetChoose (2 * (p.1 : ℤ) + (p.2 : ℤ) - 1) p.2 : ℤ) *
          coloredSuperdiagPolyCoeff p.1 ((n : ℤ) - ((p.1 + 1).choose 2 : ℤ) - (p.2 : ℤ)) := by
  rw [coloredSuperdiagCount_eq_tsum_double]; congr 1; ext ⟨m, l⟩; dsimp
  rcases m with _ | m
  · by_cases hln : l = n
    · subst hln; rw [natCast_subsetChoose_eq_ringChoose (by omega)]
    · have hz : coloredSuperdiagPolyCoeff 0 ((n : ℤ) - ((0 + 1).choose 2 : ℤ) - (l : ℤ)) = 0 := by
        rcases lt_or_gt_of_ne hln with hlt | hgt
        · exact coloredSuperdiagPolyCoeff_of_gt (by simp; omega)
        · exact coloredSuperdiagPolyCoeff_of_neg 0 (by simp; omega)
      rw [hz, mul_zero, mul_zero]
  · rw [natCast_subsetChoose_eq_ringChoose
      (by omega : 0 ≤ 2 * ((m + 1 : ℕ) : ℤ) + (l : ℤ) - 1)]

private lemma coloredSuperdiagCount_eq_sum_range_five {n : ℕ} (hn : n ≤ 10) :
    (coloredSuperdiagCount n : ℤ) =
      ∑ m ∈ Finset.range 5, ∑ l ∈ Finset.range 11,
        Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
          coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) := by
  rw [coloredSuperdiagCount_eq_sum_range_double]
  have hinner (m : ℕ) :
      (∑ l ∈ Finset.range (n + 1),
          Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
            coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ))) =
        ∑ l ∈ Finset.range 11,
          Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
            coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) :=
    Finset.sum_subset (Finset.range_mono (by omega)) fun l _ hl ↦ by
      rw [Finset.mem_range, not_lt] at hl
      rw [coloredSuperdiagPolyCoeff_of_neg m (by omega), mul_zero]
  simp_rw [hinner]
  have hbound : ∀ {k : ℕ}, min (n + 1) 5 ≤ k → k ≤ 11 →
      (∑ m ∈ Finset.range k, ∑ l ∈ Finset.range 11,
          Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
            coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ))) =
        ∑ m ∈ Finset.range 11, ∑ l ∈ Finset.range 11,
          Ring.choose (2 * (m : ℤ) + (l : ℤ) - 1) l *
            coloredSuperdiagPolyCoeff m ((n : ℤ) - ((m + 1).choose 2 : ℤ) - (l : ℤ)) := by
    intro k hlo hhi
    refine Finset.sum_subset (Finset.range_mono hhi) fun m _ hm ↦ Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Finset.mem_range, not_lt] at hm
    by_cases hm5 : 5 ≤ m
    · have hch : 15 ≤ (m + 1).choose 2 :=
        le_trans (by decide : 15 ≤ (5 + 1).choose 2) (Nat.choose_le_choose 2 (Nat.succ_le_succ hm5))
      rw [coloredSuperdiagPolyCoeff_of_neg m (by omega), mul_zero]
    · have hmn : n + 1 ≤ m := by have hmin : min (n + 1) 5 ≤ m := hlo.trans hm; omega
      have := le_choose_succ_two m; rw [coloredSuperdiagPolyCoeff_of_neg m (by omega), mul_zero]
  exact (hbound (min_le_left _ _) (by omega)).trans (hbound (min_le_right _ _) (by omega)).symm

/-- Verification of the first eleven values of $c(n)$ ($0 \le n \le 10$):
`1, 1, 2, 5, 11, 21, 42, 86, 171, 322, 596`. -/
theorem coloredSuperdiagCount_first_11 :
    List.ofFn (fun i : Fin 11 ↦ coloredSuperdiagCount i) =
      [1, 1, 2, 5, 11, 21, 42, 86, 171, 322, 596] := by
  have hval (i : Fin 11) :
      (coloredSuperdiagCount i : ℤ) =
        (([1, 1, 2, 5, 11, 21, 42, 86, 171, 322, 596] : List ℕ)[i] : ℤ) := by
    rw [coloredSuperdiagCount_eq_sum_range_five (by omega)]; revert i; decide
  refine List.ext_getElem (by simp) fun j hj₁ hj₂ ↦ ?_
  simp only [List.length_ofFn] at hj₁
  have hv := hval ⟨j, hj₁⟩; dsimp at hv; simp only [List.getElem_ofFn]
  exact Nat.cast_injective hv

end Papers.arxiv_2101_07733
