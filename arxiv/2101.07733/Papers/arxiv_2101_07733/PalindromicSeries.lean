module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jazmín Mantilla, Wilson Olaya-León, and José L. Ramírez, "Palindromic and Colored Superdiagonal
Compositions", arXiv:2101.07733 (v1), https://arxiv.org/abs/2101.07733. Original paper copyright
(c) 2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.Topology.Instances.Int
public import Papers.arxiv_2101_07733.Defs

import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Papers.arxiv_2101_07733.PalindromicCount

/-!
# Palindromic Superdiagonal Compositions: Generating Functions and Table Benchmarks

Formalization of the bivariate generating function $S(x, y)$, univariate specialization $S(x, 1)$,
table entries, and worked $n = 10$ witness from Sections 1--2 of *Palindromic and Colored
Superdiagonal Compositions* (`arXiv:2101.07733v1`, Jazmín Mantilla, Wilson Olaya-León,
José L. Ramírez).

## Main declarations

- `Papers.arxiv_2101_07733.palindromicSuperdiagBivarSeries`,
  `Papers.arxiv_2101_07733.coeff_palindromicSuperdiagBivarSeries`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagBivarSeries_eq_tsum`: bivariate generating
  function $S(x, y)$ in `MvPowerSeries (Fin 2) ℤ`.
- `Papers.arxiv_2101_07733.palindromicSuperdiagSeries`,
  `Papers.arxiv_2101_07733.hasSum_palindromicSuperdiagSeries`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagSeries_eq_tsum`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagSeries_eq_tsum_ySlice`,
  `Papers.arxiv_2101_07733.tendsto_eval₂_truncTotal_palindromicSuperdiagBivarSeries`: univariate
  specialization $S(x, 1)$ in `PowerSeries ℤ` and bridges from $S(x, y)$.
- `Papers.arxiv_2101_07733.palindromicSuperdiagCount_ten`,
  `Papers.arxiv_2101_07733.palindromicSuperdiag_ten_eq`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagExample_ten_343`,
  `Papers.arxiv_2101_07733.palindromicSuperdiagCount_first_29`, and
  `Papers.arxiv_2101_07733.palindromicSuperdiagPartsCount_table1` (all Table 1 entries).

## Source correspondence

Source file: `PalindromicSuperDiagonal.tex` (`arXiv:2101.07733v1`):

- Section 1 (line 97): `palindromicSuperdiagCount_ten`, `palindromicSuperdiag_ten_eq`,
  `palindromicSuperdiagExample_ten_343`.
- Section 2 (Theorem 2.1, lines 133--154): `palindromicSuperdiagBivarSeries`, `_def`,
  `summable_palindromicSuperdiagBivarSeries_term`, `coeff_palindromicSuperdiagBivarSeries`,
  `summable_palindromicSuperdiagBivarSeries_rhs`, `palindromicSuperdiagBivarSeries_eq_tsum`.
- Section 2 (Table 1, lines 163--190): `palindromicSuperdiagSeries`, `_def`,
  `coeff_palindromicSuperdiagSeries`, `summable_palindromicSuperdiagCount_mul_X_pow`,
  `hasSum_palindromicSuperdiagSeries`, `tsum_palindromicSuperdiagCount_mul_X_pow`,
  `summable_palindromicSuperdiagSeries_rhs`, `palindromicSuperdiagSeries_eq_tsum`,
  `coeff_palindromicSuperdiagSeries_eq_sum_bivar`, `_eq_tsum_bivar`,
  `palindromicSuperdiagSeries_eq_tsum_ySlice`, `hasSum_palindromicSuperdiagSeries_comp`,
  `tendsto_eval₂_truncTotal_palindromicSuperdiagBivarSeries`, `palindromicSuperdiagCount_first_29`,
  `palindromicSuperdiagPartsCount_table1`, `palindromicSuperdiagPartsCount_10_3`, `_14_4`, `_21_5`,
  `_26_5`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2101_07733

private lemma two_mul_choose_two_add (k : ℕ) : 2 * k.choose 2 + k = k ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.choose_succ_succ, Nat.choose_one_right]; linarith

private lemma two_mul_shiftEven_add (k : ℕ) :
    2 * ((k + 1).choose 2 + 2 * k.choose 2 + k) = 3 * k ^ 2 + k := by
  have h1 := two_mul_choose_two_add k; have h2 := two_mul_choose_two_add (k + 1); linarith

private lemma hasSum_ite_card {α β : Type*} (P : α → Prop) [DecidablePred P] [Fintype β]
    (e : {x : α // P x} ≃ β) (k : ℕ) (hk : Fintype.card β = k) :
    HasSum (fun x : α ↦ if P x then (1 : ℤ) else 0) (k : ℤ) := by
  have hft : Fintype {x : α | P x} := Fintype.ofEquiv _ e.symm
  have hcard : Fintype.card {x : α // P x} = k := by rw [← hk]; exact Fintype.card_congr e
  have hf : HasSum (fun _ : {x : α // P x} ↦ (1 : ℤ)) (k : ℤ) := by
    simpa [hcard] using hasSum_fintype (fun _ : {x : α // P x} ↦ (1 : ℤ))
  refine (hasSum_subtype_iff_of_support_subset (s := {x : α | P x})
    (fun x hx ↦ by simpa using hx)).mp ?_
  rw [show ((fun x : α ↦ if P x then (1 : ℤ) else 0) ∘ Subtype.val) =
    fun _ : {x : α | P x} ↦ (1 : ℤ) from funext fun x ↦ ite_eq_left x.2]; exact hf

private lemma sum_range_add_choose (m N : ℕ) :
    ∑ t ∈ Finset.range (N + 1), (m + t).choose m = (m + N + 1).choose (m + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, show m + (N + 1) = m + N + 1 by omega, add_comm,
      ← Nat.choose_succ_succ (m + N + 1) m]

private noncomputable def evenTermPS (m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (3 * m ^ 2 + m) *
    Ring.inverse ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m)

private noncomputable def oddTermPS (m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (3 * m ^ 2 + 4 * m + 1) *
    Ring.inverse ((1 - (PowerSeries.X : PowerSeries ℤ)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m)

private lemma inv_one_sub_X_sq_pow (m : ℕ) : (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m *
    ((PowerSeries.invOneSubPow ℤ m).val).expand 2 (by decide) = 1 := by
  have h1 : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ m * (PowerSeries.invOneSubPow ℤ m).val = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; exact (PowerSeries.invOneSubPow ℤ m).inv_val
  have h2 := congrArg (PowerSeries.expand (R := ℤ) 2 (by decide)) h1
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.expand_X] at h2; exact h2

private lemma ringInverse_one_sub_X_sq_pow (m : ℕ) :
    Ring.inverse ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m) =
      ((PowerSeries.invOneSubPow ℤ m).val).expand 2 (by decide) :=
  Ring.inverse_unit ⟨_, _, inv_one_sub_X_sq_pow m, by rw [mul_comm]; exact inv_one_sub_X_sq_pow m⟩

private lemma ringInverse_one_sub_X_mul_one_sub_X_sq_pow (m : ℕ) :
    Ring.inverse ((1 - (PowerSeries.X : PowerSeries ℤ)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m) = (PowerSeries.invOneSubPow ℤ 1).val *
      ((PowerSeries.invOneSubPow ℤ m).val).expand 2 (by decide) := by
  have h1 : (1 - (PowerSeries.X : PowerSeries ℤ)) * (PowerSeries.invOneSubPow ℤ 1).val = 1 := by
    rw [← pow_one (1 - (PowerSeries.X : PowerSeries ℤ)),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]; exact (PowerSeries.invOneSubPow ℤ 1).inv_val
  have hprod : ((1 - (PowerSeries.X : PowerSeries ℤ)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m) * ((PowerSeries.invOneSubPow ℤ 1).val *
        ((PowerSeries.invOneSubPow ℤ m).val).expand 2 (by decide)) = 1 := by
    rw [mul_mul_mul_comm, h1, inv_one_sub_X_sq_pow m, one_mul]
  exact Ring.inverse_unit ⟨_, _, hprod, by rw [mul_comm]; exact hprod⟩

private lemma even_three_sq_add (m : ℕ) : Even (3 * m ^ 2 + m) := by
  rw [show 3 * m ^ 2 + m = 2 * (m ^ 2) + m * (m + 1) by ring]
  exact (even_two_mul _).add (Nat.even_mul_succ_self m)

private lemma coeff_evenTermPS (m n : ℕ) :
    PowerSeries.coeff n (evenTermPS m) = (palindromicSuperdiagPartsCount n (2 * m) : ℤ) := by
  rw [evenTermPS, ringInverse_one_sub_X_sq_pow, PowerSeries.coeff_X_pow_mul']
  rcases m with _ | m
  · simp only [Nat.mul_zero, Nat.add_zero, PowerSeries.invOneSubPow_zero, Units.val_one, map_one,
      PowerSeries.coeff_one]; rcases n with _ | n <;> simp
  · split_ifs with hn
    · rw [PowerSeries.coeff_expand]; split_ifs with h2
      · obtain ⟨r, hr⟩ := h2; rw [hr, Nat.mul_div_cancel_left _ (by decide),
          PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
        obtain ⟨s, hs⟩ := even_three_sq_add (m + 1); have h2a := two_mul_shiftEven_add (m + 1)
        rw [show n = 2 * (s + r) by omega,
          palindromicSuperdiagPartsCount_two_mul_eq_choose (by omega : 1 ≤ m + 1) (by omega)]
        have hca := two_mul_choose_two_add (m + 1); have hcb := two_mul_choose_two_add (m + 1 + 1)
        have hle3 : (m + 1 + 1).choose 2 + 2 * (m + 1).choose 2 + 1 ≤ s + r := by
          zify at hca hcb ⊢; nlinarith
        congr 2; zify [show (m + 1 + 1).choose 2 ≤ s + r by omega,
          show 2 * (m + 1).choose 2 ≤ s + r - (m + 1 + 1).choose 2 by omega,
          show 1 ≤ s + r - (m + 1 + 1).choose 2 - 2 * (m + 1).choose 2 by omega] at hca hcb ⊢
        linarith
      · obtain ⟨s, hs⟩ := even_three_sq_add (m + 1)
        rw [show n = 2 * ((n - 1) / 2) + 1 by omega, palindromicSuperdiagPartsCount_odd_two_mul]
        rfl
    · rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [show q + q = 2 * q by omega,
          palindromicSuperdiagPartsCount_two_mul_eq_zero_of_lt (by omega)]; rfl
      · rw [palindromicSuperdiagPartsCount_odd_two_mul]; rfl

private lemma sum_range_even_choose (m N : ℕ) :
    (∑ x ∈ Finset.range N, if 2 ∣ x then (((m + x / 2).choose m : ℕ) : ℤ) else 0) =
      ∑ t ∈ Finset.range ((N + 1) / 2), (((m + t).choose m : ℕ) : ℤ) := by
  induction N with | zero => simp | succ N ih =>
    rw [Finset.sum_range_succ, ih]; rcases Nat.even_or_odd N with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [ite_eq_left ⟨r, by omega⟩, show (r + r + 1) / 2 = r by omega,
        show (r + r + 1 + 1) / 2 = r + 1 by omega, Finset.sum_range_succ,
        show (r + r) / 2 = r by omega]
    · rw [ite_eq_right (by omega : ¬ 2 ∣ (2 * r + 1)), add_zero,
        show (2 * r + 1 + 1) / 2 = (2 * r + 1 + 1 + 1) / 2 by omega]

private lemma coeff_oddTermPS (m n : ℕ) :
    PowerSeries.coeff n (oddTermPS m) = (palindromicSuperdiagPartsCount n (2 * m + 1) : ℤ) := by
  rw [oddTermPS, ringInverse_one_sub_X_mul_one_sub_X_sq_pow, PowerSeries.coeff_X_pow_mul']
  have h1 : (PowerSeries.invOneSubPow ℤ 1).val = PowerSeries.mk 1 := by
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]; ext d; simp
  rw [h1, mul_comm (PowerSeries.mk (1 : ℕ → ℤ)), show 2 * m + 1 = 2 * (m + 1) - 1 by omega]
  split_ifs with hn
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      PowerSeries.coeff a (((PowerSeries.invOneSubPow ℤ m).val).expand 2 (by decide)) *
        PowerSeries.coeff b (PowerSeries.mk (1 : ℕ → ℤ)))]
    simp only [PowerSeries.coeff_mk, Pi.one_apply, mul_one, PowerSeries.coeff_expand]
    rcases m with _ | m
    · rw [show n - (3 * 0 ^ 2 + 4 * 0 + 1) = n - 1 by omega]
      have hsum : (∑ x ∈ Finset.range (n - 1 + 1), if 2 ∣ x then
          PowerSeries.coeff (x / 2) (PowerSeries.invOneSubPow ℤ 0).val else 0) = 1 := by
        rw [Finset.sum_eq_single 0]
        · simp [PowerSeries.invOneSubPow_zero]
        · intro x _ hx; split_ifs with h2
          · obtain ⟨r, hr⟩ := h2; simp [PowerSeries.invOneSubPow_zero, hr, show r ≠ 0 by omega]
          · rfl
        · intro h0; simp at h0
      simp only [Nat.zero_add, Nat.mul_zero, Nat.mul_one] at hn ⊢
      rw [hsum, palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose (le_refl 1) (by omega)]
      simp
    · set j := n - (3 * (m + 1) ^ 2 + 4 * (m + 1) + 1) with hj_def
      have heven_pair : ∀ x, (if 2 ∣ x then PowerSeries.coeff (x / 2)
          (PowerSeries.invOneSubPow ℤ (m + 1)).val else 0) =
          if 2 ∣ x then (((m + x / 2).choose m : ℕ) : ℤ) else 0 := fun x ↦ by
        split_ifs with h2 <;> simp [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]
      simp_rw [heven_pair]; rw [sum_range_even_choose, show (j + 1 + 1) / 2 = j / 2 + 1 by omega]
      norm_cast; have hge : 3 * (m + 1 + 1) ^ 2 ≤ n + 2 * (m + 1 + 1) := by zify at hn ⊢; nlinarith
      rw [sum_range_add_choose m (j / 2),
        palindromicSuperdiagPartsCount_two_mul_sub_one_eq_choose (by omega : 1 ≤ m + 1 + 1) hge]
      have hdiff : n + 2 * (m + 1 + 1) - 3 * (m + 1 + 1) ^ 2 = j := by
        rw [hj_def]; zify [hn, hge]; ring
      rw [hdiff]; congr 1; clear hn hge hdiff; omega
  · have hlt : n + 2 * (m + 1) < 3 * (m + 1) ^ 2 := by zify at hn ⊢; linarith
    rw [palindromicSuperdiagPartsCount_two_mul_sub_one_eq_zero_of_lt (Nat.succ_pos m) hlt]; rfl

/-! ### 1. Bivariate Generating Function $S(x, y)$ -/

section Bivariate

open scoped MvPowerSeries.WithPiTopology

private noncomputable abbrev bivarTermPS (m : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (3 * m ^ 2 + m) *
      Ring.inverse ((1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
      (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m) +
    (MvPowerSeries.X (0 : Fin 2)) ^ (3 * m ^ 2 + 4 * m + 1) *
      Ring.inverse
        ((1 - MvPowerSeries.X (0 : Fin 2)) * (1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
      (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m + 1)

/-- Bivariate generating function $S(x, y) = \sum_{\sigma \in \mathcal{S}_{\mathsf{Pal}}}
x^{|\sigma|} y^{\rho(\sigma)}$ for palindromic superdiagonal compositions, realized in
`MvPowerSeries (Fin 2) ℤ` with variable `0` tracking weight and variable `1` tracking number of
parts. -/
@[expose] noncomputable def palindromicSuperdiagBivarSeries : MvPowerSeries (Fin 2) ℤ :=
  ∑' σ : PalindromicSuperdiagComp,
    (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ σ.weight *
      (MvPowerSeries.X (1 : Fin 2)) ^ σ.numParts

/-- Definitional unfolding of `palindromicSuperdiagBivarSeries`. -/
theorem palindromicSuperdiagBivarSeries_def :
    palindromicSuperdiagBivarSeries = ∑' σ : PalindromicSuperdiagComp,
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ σ.weight *
        (MvPowerSeries.X (1 : Fin 2)) ^ σ.numParts := rfl

private lemma coeff_X0_pow_mul_X1_pow (d : Fin 2 →₀ ℕ) (n k : ℕ) :
    MvPowerSeries.coeff d ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ n *
      (MvPowerSeries.X (1 : Fin 2)) ^ k) = if n = d 0 ∧ k = d 1 then 1 else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq, MvPowerSeries.monomial_mul_monomial,
    one_mul, MvPowerSeries.coeff_monomial]
  have heq : d = Finsupp.single 0 n + Finsupp.single 1 k ↔ n = d 0 ∧ k = d 1 := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]; simp [eq_comm]
  simp only [heq]

/-- Summability of the defining family of monomials in `palindromicSuperdiagBivarSeries`. -/
theorem summable_palindromicSuperdiagBivarSeries_term :
    Summable fun σ : PalindromicSuperdiagComp ↦
      (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ σ.weight *
        (MvPowerSeries.X (1 : Fin 2)) ^ σ.numParts := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d; simp_rw [coeff_X0_pow_mul_X1_pow]
  have hfin_type : Finite {σ : PalindromicSuperdiagComp | σ.weight = d 0 ∧ σ.numParts = d 1} :=
    Finite.of_equiv _ (PalindromicSuperdiagComp.fiberEquiv (d 0) (d 1)).symm
  refine summable_of_hasFiniteSupport ((Set.toFinite
    {σ : PalindromicSuperdiagComp | σ.weight = d 0 ∧ σ.numParts = d 1}).subset fun σ hσ ↦ by
      simpa using hσ)

/-- The `(n, k)` coefficient of `palindromicSuperdiagBivarSeries` is
`palindromicSuperdiagPartsCount n k`. -/
@[simp]
theorem coeff_palindromicSuperdiagBivarSeries (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d palindromicSuperdiagBivarSeries =
      (palindromicSuperdiagPartsCount (d 0) (d 1) : ℤ) := by
  have hsum := MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
    summable_palindromicSuperdiagBivarSeries_term.hasSum d
  change HasSum _ (MvPowerSeries.coeff d palindromicSuperdiagBivarSeries) at hsum
  simp_rw [coeff_X0_pow_mul_X1_pow] at hsum
  have hcard : Fintype.card {c : Composition (d 0) // IsPalindromicSuperdiagonal c ∧
      c.length = d 1} = palindromicSuperdiagPartsCount (d 0) (d 1) := by
    rw [Fintype.card_subtype, palindromicSuperdiagPartsCount_def]
  exact hsum.unique (hasSum_ite_card (fun σ : PalindromicSuperdiagComp ↦
    σ.weight = d 0 ∧ σ.numParts = d 1) (PalindromicSuperdiagComp.fiberEquiv (d 0) (d 1)) _ hcard)

private lemma coeff_toMvPowerSeries_zero_mul_X1_pow (f : PowerSeries ℤ) (k : ℕ) (d : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff d (f.toMvPowerSeries (0 : Fin 2) * (MvPowerSeries.X (1 : Fin 2)) ^ k) =
      if d 1 = k then PowerSeries.coeff (d 0) f else 0 := by
  classical
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_mul_monomial]; split_ifs with hle h1 h1
  · rw [show d - Finsupp.single 1 k = Finsupp.single 0 (d 0) by ext i; fin_cases i <;> simp [h1],
      mul_one, PowerSeries.toMvPowerSeries_apply]
    let e : Unit ↪ Fin 2 := ⟨fun _ ↦ (0 : Fin 2), fun _ _ _ ↦ rfl⟩
    rw [show Finsupp.single (0 : Fin 2) (d 0) = Finsupp.embDomain e (Finsupp.single () (d 0)) by
      rw [Finsupp.embDomain_single]; rfl]
    exact MvPowerSeries.coeff_embDomain_rename e f (Finsupp.single () (d 0))
  · rw [PowerSeries.toMvPowerSeries_apply, MvPowerSeries.coeff_rename_eq_zero, zero_mul]
    rintro ⟨u, hu⟩; have h1u := congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) hu
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same] at h1u
    have hu0 : Finsupp.mapDomain (fun _ : Unit ↦ (0 : Fin 2)) u 1 = 0 := by
      rw [Finsupp.mapDomain, Finsupp.sum]; simp
    have hkd : k ≤ d 1 := by simpa using hle 1
    omega
  · exfalso; apply hle; rw [Finsupp.le_iff]; intro i; fin_cases i <;> simp [h1]
  · rfl

private lemma ringInverse_toMvPowerSeries_zero (p : PowerSeries ℤ) (hp : IsUnit p) :
    Ring.inverse (p.toMvPowerSeries (0 : Fin 2)) =
      (Ring.inverse p).toMvPowerSeries (0 : Fin 2) := by
  obtain ⟨u, rfl⟩ := hp
  have h1 : (u : PowerSeries ℤ).toMvPowerSeries (0 : Fin 2) *
      ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ).toMvPowerSeries (0 : Fin 2) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 : ((u⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ).toMvPowerSeries (0 : Fin 2) *
      (u : PowerSeries ℤ).toMvPowerSeries (0 : Fin 2) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [Ring.inverse_unit u]; exact Ring.inverse_unit (⟨_, _, h1, h2⟩ : (MvPowerSeries (Fin 2) ℤ)ˣ)

private lemma bivar_rhs_term_eq (m : ℕ) : bivarTermPS m =
    (evenTermPS m).toMvPowerSeries (0 : Fin 2) * (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m) +
      (oddTermPS m).toMvPowerSeries (0 : Fin 2) * (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m + 1) := by
  have hu1 : IsUnit (1 - (PowerSeries.X : PowerSeries ℤ)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hu2 : IsUnit (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have h1 : (1 - (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ 2) ^ m =
      ((1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m).toMvPowerSeries (0 : Fin 2) := by
    simp [map_pow, map_sub, map_one, PowerSeries.toMvPowerSeries_X]
  have h2 : (1 - MvPowerSeries.X (0 : Fin 2)) *
      (1 - (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ 2) ^ m =
      ((1 - (PowerSeries.X : PowerSeries ℤ)) *
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m).toMvPowerSeries (0 : Fin 2) := by
    simp [map_mul, map_pow, map_sub, map_one, PowerSeries.toMvPowerSeries_X]
  rw [bivarTermPS, h2, h1, ringInverse_toMvPowerSeries_zero _ (hu2.pow m),
    ringInverse_toMvPowerSeries_zero _ (hu1.mul (hu2.pow m))]
  simp only [evenTermPS, oddTermPS, map_mul, map_pow, PowerSeries.toMvPowerSeries_X]

private lemma coeff_bivar_rhs_term (d : Fin 2 →₀ ℕ) (m : ℕ) :
    MvPowerSeries.coeff d (bivarTermPS m) =
      if m = d 1 / 2 then (palindromicSuperdiagPartsCount (d 0) (d 1) : ℤ) else 0 := by
  rw [bivar_rhs_term_eq, map_add, coeff_toMvPowerSeries_zero_mul_X1_pow,
    coeff_toMvPowerSeries_zero_mul_X1_pow, coeff_evenTermPS, coeff_oddTermPS]
  rcases Nat.even_or_odd (d 1) with ⟨q, hq⟩ | ⟨q, hq⟩
  · rw [show d 1 = 2 * q by omega]; by_cases hm : m = q
    · subst hm; rw [ite_eq_left rfl, ite_eq_right (by omega), add_zero,
        ite_eq_left (by omega : m = 2 * m / 2)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), add_zero,
        ite_eq_right (by omega : m ≠ 2 * q / 2)]
  · rw [hq]; by_cases hm : m = q
    · subst hm; rw [ite_eq_right (by omega), ite_eq_left rfl, zero_add,
        ite_eq_left (by omega : m = (2 * m + 1) / 2)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), zero_add,
        ite_eq_right (by omega : m ≠ (2 * q + 1) / 2)]

/-- Summability of the `m`-indexed decomposition of `palindromicSuperdiagBivarSeries`. -/
theorem summable_palindromicSuperdiagBivarSeries_rhs :
    Summable fun m : ℕ ↦
      ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (3 * m ^ 2 + m) *
          Ring.inverse ((1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
          (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m) +
        (MvPowerSeries.X (0 : Fin 2)) ^ (3 * m ^ 2 + 4 * m + 1) *
          Ring.inverse
            ((1 - MvPowerSeries.X (0 : Fin 2)) * (1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
          (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m + 1)) := by
  rw [MvPowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d; change Summable fun m ↦ MvPowerSeries.coeff d (bivarTermPS m)
  simp_rw [coeff_bivar_rhs_term]
  exact (hasSum_ite_eq (d 1 / 2) (palindromicSuperdiagPartsCount (d 0) (d 1) : ℤ)).summable

/-- Bivariate generating function for palindromic superdiagonal compositions (with all
denominators $1 - x$ and $1 - x^2$ units in `MvPowerSeries (Fin 2) ℤ`):
$S(x, y) = \sum_{m \ge 0} \left( \frac{x^{3m^2+m}}{(1-x^2)^m} y^{2m} +
\frac{x^{3m^2+4m+1}}{(1-x)(1-x^2)^m} y^{2m+1} \right)$. -/
theorem palindromicSuperdiagBivarSeries_eq_tsum :
    palindromicSuperdiagBivarSeries =
      ∑' m : ℕ,
        ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ) ^ (3 * m ^ 2 + m) *
            Ring.inverse ((1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
            (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m) +
          (MvPowerSeries.X (0 : Fin 2)) ^ (3 * m ^ 2 + 4 * m + 1) *
            Ring.inverse
              ((1 - MvPowerSeries.X (0 : Fin 2)) * (1 - (MvPowerSeries.X (0 : Fin 2)) ^ 2) ^ m) *
            (MvPowerSeries.X (1 : Fin 2)) ^ (2 * m + 1)) := by
  symm; refine HasSum.tsum_eq ?_; rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; change HasSum (fun m ↦ MvPowerSeries.coeff d (bivarTermPS m)) _
  rw [coeff_palindromicSuperdiagBivarSeries]; simp_rw [coeff_bivar_rhs_term]
  exact hasSum_ite_eq (d 1 / 2) (palindromicSuperdiagPartsCount (d 0) (d 1) : ℤ)

end Bivariate

/-! ### 2. Univariate Specialization $S(x, 1)$ and Benchmark Sequences -/

section Univariate

open scoped PowerSeries.WithPiTopology

private noncomputable abbrev univTermPS (m : ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (3 * m ^ 2 + m) *
    (1 - PowerSeries.X + PowerSeries.X ^ (3 * m + 1)) *
    Ring.inverse ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ m)

/-- Univariate generating function $S(x, 1) = \sum_{n \ge 0} s(n) x^n$ for the total number of
palindromic superdiagonal compositions. -/
@[expose] def palindromicSuperdiagSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (palindromicSuperdiagCount n : ℤ)

/-- Definitional unfolding of `palindromicSuperdiagSeries`. -/
theorem palindromicSuperdiagSeries_def :
    palindromicSuperdiagSeries = PowerSeries.mk fun n ↦ (palindromicSuperdiagCount n : ℤ) := rfl

/-- The `n`-th coefficient of `palindromicSuperdiagSeries` is `palindromicSuperdiagCount n`. -/
@[simp]
theorem coeff_palindromicSuperdiagSeries (n : ℕ) :
    PowerSeries.coeff n palindromicSuperdiagSeries = (palindromicSuperdiagCount n : ℤ) := by
  rw [palindromicSuperdiagSeries_def, PowerSeries.coeff_mk]

private lemma coeff_natCast_mul_X_pow (d n : ℕ) :
    PowerSeries.coeff d ((palindromicSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n) =
      if n = d then (palindromicSuperdiagCount d : ℤ) else 0 := by
  rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_X_pow]; split_ifs with h1 h2 <;> simp_all

/-- Summability of the monomial series `n ↦ (s(n) : ℤ⟦X⟧) * X ^ n`. -/
theorem summable_palindromicSuperdiagCount_mul_X_pow :
    Summable fun n : ℕ ↦ (palindromicSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  intro d; simp_rw [coeff_natCast_mul_X_pow]
  exact (hasSum_ite_eq d (palindromicSuperdiagCount d : ℤ)).summable

/-- The monomial family `n ↦ (s(n) : ℤ⟦X⟧) * X ^ n` has sum `palindromicSuperdiagSeries`. -/
theorem hasSum_palindromicSuperdiagSeries :
    HasSum (fun n : ℕ ↦ (palindromicSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n)
      palindromicSuperdiagSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro d; rw [coeff_palindromicSuperdiagSeries]; simp_rw [coeff_natCast_mul_X_pow]
  exact hasSum_ite_eq d (palindromicSuperdiagCount d : ℤ)

/-- `palindromicSuperdiagSeries` expressed as the infinite sum $\sum_{n \ge 0} s(n) x^n$. -/
theorem tsum_palindromicSuperdiagCount_mul_X_pow :
    (∑' n : ℕ, (palindromicSuperdiagCount n : PowerSeries ℤ) * PowerSeries.X ^ n) =
      palindromicSuperdiagSeries := hasSum_palindromicSuperdiagSeries.tsum_eq

private lemma univ_rhs_term_eq (m : ℕ) : univTermPS m = evenTermPS m + oddTermPS m := by
  have hu1 : IsUnit (1 - (PowerSeries.X : PowerSeries ℤ)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hinv : Ring.inverse ((1 - (PowerSeries.X : PowerSeries ℤ)) *
      (1 - (PowerSeries.X : PowerSeries ℤ) ^ 2) ^ m) = Ring.inverse (1 - PowerSeries.X) *
      Ring.inverse ((1 - PowerSeries.X ^ 2) ^ m) := by rw [Ring.inverse_mul (Or.inl hu1), mul_comm]
  rw [univTermPS, show (1 - (PowerSeries.X : PowerSeries ℤ) + PowerSeries.X ^ (3 * m + 1)) =
      (1 - PowerSeries.X) + PowerSeries.X ^ (3 * m + 1) from rfl, mul_add, add_mul]
  congr 1
  · rw [hinv, mul_assoc ((PowerSeries.X : PowerSeries ℤ) ^ _), ← mul_assoc (1 - PowerSeries.X),
      Ring.mul_inverse_cancel _ hu1, one_mul, evenTermPS]
  · rw [oddTermPS, show 3 * m ^ 2 + 4 * m + 1 = (3 * m ^ 2 + m) + (3 * m + 1) by ring, pow_add]
    ring

private lemma coeff_univ_rhs_term (m n : ℕ) : PowerSeries.coeff n (univTermPS m) =
    (palindromicSuperdiagPartsCount n (2 * m) : ℤ) +
      (palindromicSuperdiagPartsCount n (2 * m + 1) : ℤ) := by
  rw [univ_rhs_term_eq, map_add, coeff_evenTermPS, coeff_oddTermPS]

private lemma sum_range_pair_eq (f : ℕ → ℤ) (N : ℕ) :
    ∑ m ∈ Finset.range N, (f (2 * m) + f (2 * m + 1)) = ∑ k ∈ Finset.range (2 * N), f k := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih, show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

private lemma hasSum_univ_rhs_coeff (n : ℕ) :
    HasSum (fun m : ℕ ↦ PowerSeries.coeff n (univTermPS m))
      (PowerSeries.coeff n palindromicSuperdiagSeries) := by
  simp_rw [coeff_univ_rhs_term]
  rw [coeff_palindromicSuperdiagSeries, palindromicSuperdiagCount_eq_sum_range]
  have hsum_eq : (∑ m ∈ Finset.range (n + 1), ((palindromicSuperdiagPartsCount n (2 * m) : ℤ) +
      (palindromicSuperdiagPartsCount n (2 * m + 1) : ℤ))) =
      ((∑ k ∈ Finset.range (n + 1), palindromicSuperdiagPartsCount n k : ℕ) : ℤ) := by
    rw [sum_range_pair_eq (fun k ↦ (palindromicSuperdiagPartsCount n k : ℤ)), Nat.cast_sum]
    refine (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ 2 * (n + 1))) ?_).symm
    intro k _ hkn; rw [Finset.mem_range, not_lt] at hkn
    simp [palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega : n < k)]
  rw [← hsum_eq]; refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  simp [palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega : n < 2 * m),
    palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega : n < 2 * m + 1)]

/-- Summability of the `m`-indexed decomposition of `palindromicSuperdiagSeries`. -/
theorem summable_palindromicSuperdiagSeries_rhs :
    Summable fun m : ℕ ↦ (PowerSeries.X : PowerSeries ℤ) ^ (3 * m ^ 2 + m) *
      (1 - PowerSeries.X + PowerSeries.X ^ (3 * m + 1)) *
      Ring.inverse ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ m) := by
  rw [PowerSeries.WithPiTopology.summable_iff_summable_coeff]
  exact fun n ↦ (hasSum_univ_rhs_coeff n).summable

/-- Univariate generating function $S(x, 1)$ for the total count $s(n)$:
$S(x, 1) = \sum_{n \ge 0} s(n) x^n = \sum_{m \ge 0}
\frac{x^{3m^2+m}(1 - x + x^{3m+1})}{(1 - x)(1 - x^2)^m}$. -/
theorem palindromicSuperdiagSeries_eq_tsum :
    palindromicSuperdiagSeries = ∑' m : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (3 * m ^ 2 + m) *
      (1 - PowerSeries.X + PowerSeries.X ^ (3 * m + 1)) *
      Ring.inverse ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) ^ m) := by
  symm; refine HasSum.tsum_eq ?_
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; exact hasSum_univ_rhs_coeff

/-- Coefficient specialization bridge from `palindromicSuperdiagBivarSeries`: the `n`-th
coefficient of `palindromicSuperdiagSeries` is the finite sum of `(n, k)` coefficients of
`palindromicSuperdiagBivarSeries` for `0 ≤ k ≤ n`. -/
theorem coeff_palindromicSuperdiagSeries_eq_sum_bivar (n : ℕ) :
    PowerSeries.coeff n palindromicSuperdiagSeries = ∑ k ∈ Finset.range (n + 1),
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
        palindromicSuperdiagBivarSeries := by
  rw [coeff_palindromicSuperdiagSeries, palindromicSuperdiagCount_eq_sum_range, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_palindromicSuperdiagBivarSeries]; simp

/-- Infinite-sum coefficient specialization bridge from `palindromicSuperdiagBivarSeries`. -/
theorem coeff_palindromicSuperdiagSeries_eq_tsum_bivar (n : ℕ) :
    PowerSeries.coeff n palindromicSuperdiagSeries = ∑' k : ℕ,
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
        palindromicSuperdiagBivarSeries := by
  rw [coeff_palindromicSuperdiagSeries_eq_sum_bivar]; symm
  refine HasSum.tsum_eq (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_)
  rw [Finset.mem_range, not_lt] at hk; rw [coeff_palindromicSuperdiagBivarSeries]
  simp [palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega : n < k)]

/-- Specialization of `palindromicSuperdiagBivarSeries` at $y = 1$ by summing its $y^k$-coefficient
series in `PowerSeries ℤ`. -/
theorem palindromicSuperdiagSeries_eq_tsum_ySlice :
    palindromicSuperdiagSeries = ∑' k : ℕ, PowerSeries.mk fun n : ℕ ↦
      MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 k)
        palindromicSuperdiagBivarSeries := by
  symm; refine HasSum.tsum_eq ?_; rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n; simp only [PowerSeries.coeff_mk]; rw [coeff_palindromicSuperdiagSeries_eq_sum_bivar]
  refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk; rw [coeff_palindromicSuperdiagBivarSeries]
  simp [palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega : n < k)]

/-- Specialization of the defining sum over `PalindromicSuperdiagComp` at $y = 1$ yields
`palindromicSuperdiagSeries`. -/
theorem hasSum_palindromicSuperdiagSeries_comp :
    HasSum (fun σ : PalindromicSuperdiagComp ↦ (PowerSeries.X : PowerSeries ℤ) ^ σ.weight)
      palindromicSuperdiagSeries := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro n
  rw [coeff_palindromicSuperdiagSeries]
  have hcoeff : ∀ σ : PalindromicSuperdiagComp, PowerSeries.coeff n
      ((PowerSeries.X : PowerSeries ℤ) ^ σ.weight) = if σ.weight = n then 1 else 0 := fun σ ↦ by
    rw [PowerSeries.coeff_X_pow]; by_cases h : σ.weight = n
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hcoeff]
  have hcard : Fintype.card {c : Composition n // IsPalindromicSuperdiagonal c} =
      palindromicSuperdiagCount n := by rw [Fintype.card_subtype, palindromicSuperdiagCount_def]
  exact hasSum_ite_card (fun σ : PalindromicSuperdiagComp ↦ σ.weight = n)
    (PalindromicSuperdiagComp.weightFiberEquiv n) _ hcard

/-- Evaluating the total-degree polynomial truncations of `palindromicSuperdiagBivarSeries` at
`(X, 1)` via `MvPowerSeries.eval₂` converges coefficientwise to `palindromicSuperdiagSeries`. -/
theorem tendsto_eval₂_truncTotal_palindromicSuperdiagBivarSeries :
    Filter.Tendsto (fun N : ℕ ↦ MvPowerSeries.eval₂ (PowerSeries.C : ℤ →+* PowerSeries ℤ)
        ![PowerSeries.X, (1 : PowerSeries ℤ)]
        ((palindromicSuperdiagBivarSeries.truncTotal N : MvPolynomial (Fin 2) ℤ) :
          MvPowerSeries (Fin 2) ℤ))
      Filter.atTop (nhds palindromicSuperdiagSeries) := by
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro n; refine tendsto_atTop_of_eventually_const (i₀ := 2 * n + 1) fun N hN ↦ ?_
  rw [MvPowerSeries.eval₂_coe, MvPolynomial.eval₂_eq]
  let q := palindromicSuperdiagBivarSeries.truncTotal N
  let S := (Finsupp.finite_of_degree_lt N (σ := Fin 2)).toFinset
  have hsupp : q.support ⊆ S := MvPowerSeries.support_truncFinset_subset _
  rw [Finset.sum_subset hsupp
    (fun x _ hx ↦ by rw [MvPolynomial.notMem_support_iff.mp hx, map_zero, zero_mul])]
  simp only [map_sum]
  have heval : ∀ d ∈ S, PowerSeries.coeff n ((PowerSeries.C : ℤ →+* PowerSeries ℤ) (q.coeff d) *
      ∏ i ∈ d.support, (![PowerSeries.X, (1 : PowerSeries ℤ)] i) ^ d i) =
      if d 0 = n then MvPowerSeries.coeff d palindromicSuperdiagBivarSeries else 0 := by
    intro d hd
    have hprod : (∏ i ∈ d.support, (![PowerSeries.X, (1 : PowerSeries ℤ)] i) ^ d i) =
        PowerSeries.X ^ (d 0) := by
      rw [Finset.prod_subset (Finset.subset_univ d.support) (fun i _ hi ↦ by
        simp [Finsupp.notMem_support_iff.mp hi]), Fin.prod_univ_two]; simp
    change PowerSeries.coeff n ((PowerSeries.C : ℤ →+* PowerSeries ℤ) (q.coeff d) * _) = _
    rw [MvPowerSeries.coeff_truncTotal palindromicSuperdiagBivarSeries
      (by simpa [S] using hd : d.degree < N), hprod, PowerSeries.coeff_C_mul_X_pow]
    by_cases hd0 : d 0 = n
    · simp [hd0]
    · simp [hd0, Ne.symm hd0]
  rw [Finset.sum_congr rfl heval]
  have hsub : Finset.image (fun k ↦ Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k)
      (Finset.range (n + 1)) ⊆ S := by
    rintro d hd; rw [Finset.mem_image] at hd; rcases hd with ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    have hdeg : (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 k).degree = n + k := by
      simp [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum_fintype,
        Fin.sum_univ_two]
    simp only [S, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hdeg]; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image, coeff_palindromicSuperdiagSeries_eq_sum_bivar]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [Finsupp.single_eq_same]
    · intro k₁ _ k₂ _ heq; simpa using congrArg (fun g : Fin 2 →₀ ℕ ↦ g 1) heq
  · intro d _ hd_not; split_ifs with hd0
    · by_cases hd1 : d 1 ≤ n
      · exfalso; apply hd_not; exact Finset.mem_image.mpr ⟨d 1, Finset.mem_range.mpr (by omega),
          by ext i; fin_cases i <;> simp [hd0]⟩
      · rw [coeff_palindromicSuperdiagBivarSeries, hd0]
        exact congrArg Nat.cast (palindromicSuperdiagPartsCount_eq_zero_of_length_gt (by omega))
    · rfl

/-! ### 3. Benchmark Values, Table Entries, and Worked `n = 10` Witness -/

private def palPartsFormula (n k : ℕ) : ℕ :=
  if k = 0 then (if n = 0 then 1 else 0)
  else if k % 2 = 0 then
    if n % 2 = 0 then subsetChoose (((n / 2 : ℕ) : ℤ) - ((k / 2 + 1).choose 2 : ℤ) -
      2 * ((k / 2).choose 2 : ℤ) - 1) (k / 2 - 1) else 0
  else subsetChoose (((n : ℤ) - 3 * (((k + 1) / 2 : ℕ) : ℤ) ^ 2) / 2 +
    2 * (((k + 1) / 2 : ℕ) : ℤ) - 1) ((k + 1) / 2 - 1)

private lemma palPartsFormula_eq_partsCount (n k : ℕ) :
    palindromicSuperdiagPartsCount n k = palPartsFormula n k := by
  dsimp only [palPartsFormula]; by_cases hk0 : k = 0
  · subst hk0; rcases n with _ | n <;> simp
  · rw [ite_eq_right hk0]; by_cases hk2 : k % 2 = 0
    · rw [ite_eq_left hk2]; have hk_eq : k = 2 * (k / 2) := by omega
      by_cases hn2 : n % 2 = 0
      · rw [ite_eq_left hn2]; conv_lhs => rw [hk_eq, show n = 2 * (n / 2) by omega]
        exact palindromicSuperdiagPartsCount_two_mul (n / 2) (by omega)
      · rw [ite_eq_right hn2]; conv_lhs => rw [hk_eq, show n = 2 * (n / 2) + 1 by omega]
        exact palindromicSuperdiagPartsCount_odd_two_mul (n / 2) (k / 2)
    · rw [ite_eq_right hk2]; conv_lhs => rw [show k = 2 * ((k + 1) / 2) - 1 by omega]
      exact palindromicSuperdiagPartsCount_two_mul_sub_one n (by omega)

private def palCountFormula (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), palPartsFormula n k

private lemma palCountFormula_eq_count (n : ℕ) :
    palindromicSuperdiagCount n = palCountFormula n := by
  rw [palindromicSuperdiagCount_eq_sum_range, palCountFormula]
  exact Finset.sum_congr rfl fun k _ ↦ palPartsFormula_eq_partsCount n k

/-- There are `4` palindromic superdiagonal compositions of `10`. -/
theorem palindromicSuperdiagCount_ten : palindromicSuperdiagCount 10 = 4 := by
  rw [palCountFormula_eq_count]; decide

/-- Exact classification of the `4` palindromic superdiagonal compositions of `10`:
`(10)`, `(5, 5)`, `(4, 2, 4)`, and `(3, 4, 3)`. -/
theorem palindromicSuperdiag_ten_eq :
    ({c : Composition 10 | IsPalindromicSuperdiagonal c} : Finset (Composition 10)) =
      {⟨[10], by decide, rfl⟩, ⟨[5, 5], by decide, rfl⟩,
        ⟨[4, 2, 4], by decide, rfl⟩, ⟨[3, 4, 3], by decide, rfl⟩} := by
  let l : List (Composition 10) :=
    [⟨[10], by decide, rfl⟩, ⟨[5, 5], by decide, rfl⟩,
      ⟨[4, 2, 4], by decide, rfl⟩, ⟨[3, 4, 3], by decide, rfl⟩]
  have hS : l.toFinset =
      ({⟨[10], by decide, rfl⟩, ⟨[5, 5], by decide, rfl⟩,
        ⟨[4, 2, 4], by decide, rfl⟩, ⟨[3, 4, 3], by decide, rfl⟩} : Finset (Composition 10)) := by
    simp [l]
  have hsub : l.toFinset ⊆
      ({c : Composition 10 | IsPalindromicSuperdiagonal c} : Finset (Composition 10)) := by
    intro c hc
    rw [hS] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, isPalindromicSuperdiagonal_iff,
      isPalindromic_iff_blocks_palindrome, isSuperdiagonal_iff_blocks_getElem]
    rcases hc with rfl | rfl | rfl | rfl <;> decide
  have hnodup : l.Nodup :=
    List.Nodup.of_map Composition.blocks (by decide : (l.map Composition.blocks).Nodup)
  have hcard : l.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnodup]
    rfl
  rw [← hS]
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, ← palindromicSuperdiagCount_def, palindromicSuperdiagCount_ten])).symm

/-- Concrete non-single-block witness: the composition `(3, 4, 3)` of `10` is a `3`-part
palindromic superdiagonal composition. -/
theorem palindromicSuperdiagExample_ten_343 :
    let c : Composition 10 := ⟨[3, 4, 3], by decide, rfl⟩
    IsPalindromicSuperdiagonal c ∧ c.length = 3 := by
  intro c
  refine ⟨?_, rfl⟩
  rw [isPalindromicSuperdiagonal_iff, isPalindromic_iff_blocks_palindrome,
    isSuperdiagonal_iff_blocks_getElem]
  decide

/-- The first 29 values $s(0), \dots, s(28)$ of the total palindromic superdiagonal count. -/
theorem palindromicSuperdiagCount_first_29 :
    List.ofFn (fun i : Fin 29 ↦ palindromicSuperdiagCount i) =
      [1, 1, 1, 1, 2, 1, 2, 1, 3, 2, 4, 3, 5, 4, 7, 5, 9, 6, 11, 7, 13, 9, 16, 12, 20, 16, 25,
        21, 31] := by
  simp_rw [palCountFormula_eq_count]; decide

/-- Full verification of Table 1 (`1 ≤ k ≤ 5`, `1 ≤ n ≤ 26`) of $s(n, k)$ values. -/
theorem palindromicSuperdiagPartsCount_table1 :
    List.ofFn (fun k : Fin 5 ↦
      List.ofFn (fun n : Fin 26 ↦ palindromicSuperdiagPartsCount (n + 1) (k + 1))) =
      [ [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
        [0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
        [0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7],
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 3, 3, 6, 6] ] := by
  simp_rw [palPartsFormula_eq_partsCount]; decide

/-- Table entry $s(10, 3) = 2$. -/
theorem palindromicSuperdiagPartsCount_10_3 : palindromicSuperdiagPartsCount 10 3 = 2 := by
  rw [palPartsFormula_eq_partsCount]; decide

/-- Table entry $s(14, 4) = 1$. -/
theorem palindromicSuperdiagPartsCount_14_4 : palindromicSuperdiagPartsCount 14 4 = 1 := by
  rw [palPartsFormula_eq_partsCount]; decide

/-- Table entry $s(21, 5) = 1$. -/
theorem palindromicSuperdiagPartsCount_21_5 : palindromicSuperdiagPartsCount 21 5 = 1 := by
  rw [palPartsFormula_eq_partsCount]; decide

/-- Table entry $s(26, 5) = 6$. -/
theorem palindromicSuperdiagPartsCount_26_5 : palindromicSuperdiagPartsCount 26 5 = 6 := by
  rw [palPartsFormula_eq_partsCount]; decide

end Univariate

end Papers.arxiv_2101_07733
