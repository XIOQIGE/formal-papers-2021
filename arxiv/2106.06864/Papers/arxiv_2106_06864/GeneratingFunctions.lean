module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chia-An Hsu, Hsu-Lin Chien, Han-Chun Chan,
   Bin-Shun Sun, Yuan-Ting Huang, "On the Refinement of Certain Statistics on Alternating
   Words", arXiv:2106.06864v1, https://arxiv.org/abs/2106.06864. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Field.Rat
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Papers.arxiv_2106_06864.AlternatingPaths
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Multivariate Generating Power Series for Glass-Plate Path Multiplicities

This module formalizes the power-series foundations of Section 3 of Chia-An Hsu, Hsu-Lin Chien,
Han-Chun Chan, Bin-Shun Sun, and Yuan-Ting Huang, *"On the Refinement of Certain Statistics on
Alternating Words"* (`arXiv:2106.06864v1`), under standard Lean axioms.

For `n` parallel glass plates represented by `Fin n`, we define the multivariate formal power
series `D^n_i` (`genSeries R n i`) counting reflection paths starting at plate `i`, together with
the variable-reversal involution `D ↦ D'` (`revSeries`), the first-reflection power-series
decomposition, the explicit `2`-plate rational generating function
`D^2_1 = (1 + t_2)/(1 - t_1 t_2)`, the starting-plate difference recursion, the `v_n = 0`
reduction `pathCount_of_last_eq_zero`, and the even-total-degree extraction operator `evenSeries`.

## Main declarations

* `Papers.arxiv_2106_06864.genSeries`, `Papers.arxiv_2106_06864.revSeries`: the multivariate
  generating power series `D^n_i` and the variable-reversal operator `D'`.
* `Papers.arxiv_2106_06864.genSeries_eq_split`: first-reflection power-series decomposition for
  `D^n_i`.
* `Papers.arxiv_2106_06864.genSeries_two_zero_eq`,
  `Papers.arxiv_2106_06864.revSeries_genSeries_two_zero_eq`,
  `Papers.arxiv_2106_06864.one_sub_mul_genSeries_two`,
  `Papers.arxiv_2106_06864.genSeries_two_eq_div`,
  `Papers.arxiv_2106_06864.pathCount_two_eq`: the `2`-plate rational generating function
  `D^2_1 = (1 + t_2) / (1 - t_1 t_2)` and characterization of `2`-plate path counts.
* `Papers.arxiv_2106_06864.genSeries_eq_sub`: starting-plate difference recursion for `D^n_i`.
* `Papers.arxiv_2106_06864.pathCount_of_last_eq_zero`,
  `Papers.arxiv_2106_06864.pathCount_snoc_zero`,
  `Papers.arxiv_2106_06864.evenSeries`: reduction when `v_n = 0` and even-total-degree extraction.

## Source correspondence

* Section 3, Definitions 3.1–3.2: `genSeries`, `revSeries`.
* Section 3, Lemma 3.3 and Remark 3.4: `genSeries_two_zero_eq`, `revSeries_genSeries_two_zero_eq`,
  `one_sub_mul_genSeries_two`, `genSeries_two_eq_div`, `pathCount_two_eq`.
* Section 3, Lemma 3.5: `genSeries_eq_sub`.
* Section 3, Theorem 3.6 (even-degree extraction operator): `evenSeries`, `coeff_evenSeries`.
* Section 3, Remark 3.9: `pathCount_of_last_eq_zero`, `pathCount_snoc_zero`.
-/

public section

namespace Papers.arxiv_2106_06864

/-! ### Multivariate Generating Power Series `D^n_i` and Variable Reversal `D'` -/

/-- Multivariate formal power series `D^n_i` over `R` in `n` indeterminates indexed by `Fin n`,
whose coefficient at `d : Fin n →₀ ℕ` is the number of reflection paths starting at plate `i` with
reflection-multiplicity vector `k ↦ (d k : ℤ)`. -/
noncomputable def genSeries (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin n) :
    MvPowerSeries (Fin n) R :=
  fun d ↦ (pathCountFrom i (fun k ↦ (d k : ℤ)) : R)

lemma genSeries_def (R : Type*) [CommSemiring R] (n : ℕ) (i : Fin n) :
    genSeries R n i = fun d ↦ (pathCountFrom i (fun k ↦ (d k : ℤ)) : R) := by rfl

@[simp, grind =]
lemma coeff_genSeries (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (genSeries R n i) = (pathCountFrom i (fun k ↦ (d k : ℤ)) : R) := by rfl

lemma natCastVec_eq_zero_iff {n : ℕ} (d : Fin n →₀ ℕ) :
    (fun k : Fin n ↦ (d k : ℤ)) = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ Finsupp.ext fun k ↦ ?_, by rintro rfl; ext k; simp⟩
  have hk := congr_fun h k
  simp only [Pi.zero_apply] at hk
  exact Int.natCast_eq_zero.mp hk

@[simp, grind =]
lemma constantCoeff_genSeries (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    MvPowerSeries.constantCoeff (genSeries R n i) = 1 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genSeries]
  have h0 : (fun k : Fin n ↦ ((0 : Fin n →₀ ℕ) k : ℤ)) = 0 := by ext k; simp
  rw [h0, pathCountFrom_zero, Nat.cast_one]

lemma coeff_genSeries_zero (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (genSeries R n ⟨0, hn⟩) = (pathCount (fun k ↦ (d k : ℤ)) : R) := by
  rw [coeff_genSeries, ← pathCount_eq_pathCountFrom_zero hn]

@[simp]
lemma map_genSeries {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℕ)
    (i : Fin n) : MvPowerSeries.map φ (genSeries R n i) = genSeries S n i := by
  ext d
  simp

/-- A path starting at the topmost plate `n - 1` cannot reflect at any higher plate, so the
corresponding generating power series `D^n_n` equals `1`. -/
lemma genSeries_last (R : Type*) [CommSemiring R] {n : ℕ} (hn : 0 < n) :
    genSeries R n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 := by
  classical
  ext d
  rw [coeff_genSeries, MvPowerSeries.coeff_one, pathCountFrom_last hn]
  by_cases hd0 : d = 0
  · subst hd0
    have hz : (fun k : Fin n ↦ ((0 : Fin n →₀ ℕ) k : ℤ)) = 0 := by ext k; simp
    rw [ite_eq_left hz, ite_eq_left rfl, Nat.cast_one]
  · have hnz : (fun k : Fin n ↦ (d k : ℤ)) ≠ 0 := fun h ↦ hd0 ((natCastVec_eq_zero_iff d).mp h)
    rw [ite_eq_right hnz, ite_eq_right hd0, Nat.cast_zero]

/-- Variable-reversal involution `D'(t_1, ..., t_n) = D(t_n, ..., t_1)` on multivariate formal
power series in `n` variables, defined by renaming variables along `Fin.rev`. -/
noncomputable def revSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  MvPowerSeries.rename Fin.rev F

lemma revSeries_def {R : Type*} [CommSemiring R] {n : ℕ} (F : MvPowerSeries (Fin n) R) :
    revSeries F = MvPowerSeries.rename Fin.rev F := by rfl

@[simp, grind =]
lemma revSeries_X {R : Type*} [CommSemiring R] {n : ℕ} (k : Fin n) :
    revSeries (MvPowerSeries.X k : MvPowerSeries (Fin n) R) = MvPowerSeries.X (Fin.rev k) :=
  MvPowerSeries.rename_X Fin.rev k

@[simp, grind =]
lemma revSeries_C {R : Type*} [CommSemiring R] {n : ℕ} (r : R) :
    revSeries (MvPowerSeries.C r : MvPowerSeries (Fin n) R) = MvPowerSeries.C r :=
  MvPowerSeries.rename_C Fin.rev r

@[simp]
lemma revSeries_one {R : Type*} [CommSemiring R] {n : ℕ} :
    revSeries (1 : MvPowerSeries (Fin n) R) = 1 :=
  map_one (MvPowerSeries.rename Fin.rev)

lemma revSeries_add {R : Type*} [CommSemiring R] {n : ℕ}
    (F G : MvPowerSeries (Fin n) R) : revSeries (F + G) = revSeries F + revSeries G :=
  map_add (MvPowerSeries.rename Fin.rev) F G

lemma revSeries_sub {R : Type*} [CommRing R] {n : ℕ}
    (F G : MvPowerSeries (Fin n) R) : revSeries (F - G) = revSeries F - revSeries G :=
  map_sub (MvPowerSeries.rename Fin.rev) F G

lemma revSeries_mul {R : Type*} [CommSemiring R] {n : ℕ}
    (F G : MvPowerSeries (Fin n) R) : revSeries (F * G) = revSeries F * revSeries G :=
  map_mul (MvPowerSeries.rename Fin.rev) F G

@[simp, grind =]
lemma revSeries_revSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPowerSeries (Fin n) R) : revSeries (revSeries F) = F := by
  rw [revSeries_def, revSeries_def, MvPowerSeries.rename_rename]
  have hcomp : (@Fin.rev n) ∘ (@Fin.rev n) = id := funext Fin.rev_rev
  change MvPowerSeries.rename ((@Fin.rev n) ∘ (@Fin.rev n)) F = F
  simp only [hcomp, MvPowerSeries.rename_id_apply]

private lemma mapDomain_finRev_apply {n : ℕ} (d : Fin n →₀ ℕ) (k : Fin n) :
    (d.mapDomain Fin.rev) k = d (Fin.rev k) := by
  rw [Finsupp.mapDomain_apply, Finsupp.sum_eq_single (Fin.rev k)]
  · simp
  · intro b _ hne
    have hne' : k ≠ Fin.rev b := fun h ↦ hne (by rw [h, Fin.rev_rev])
    simp [hne']
  · intro h0
    simp

private lemma mapDomain_finRev_involutive {n : ℕ} (d : Fin n →₀ ℕ) :
    (d.mapDomain Fin.rev).mapDomain Fin.rev = d := by
  ext k
  rw [mapDomain_finRev_apply, mapDomain_finRev_apply, Fin.rev_rev]

lemma coeff_revSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPowerSeries (Fin n) R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (revSeries F) = MvPowerSeries.coeff (d.mapDomain Fin.rev) F := by
  let e : Fin n ↪ Fin n := Fin.revPerm.toEmbedding
  have he : ⇑e = @Fin.rev n := rfl
  have hd : Finsupp.embDomain e (d.mapDomain Fin.rev) = d := by
    rw [Finsupp.embDomain_eq_mapDomain, he, mapDomain_finRev_involutive]
  have hcoeff := MvPowerSeries.coeff_embDomain_rename (e := e) F (d.mapDomain Fin.rev)
  rw [hd] at hcoeff
  simpa [revSeries_def, he] using hcoeff

lemma coeff_revSeries_genSeries (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n)
    (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (revSeries (genSeries R n i)) =
      (pathCountFrom i (revVec (fun k ↦ (d k : ℤ))) : R) := by
  rw [coeff_revSeries, coeff_genSeries]
  congr 2
  ext k
  simp [mapDomain_finRev_apply]

/-! ### Two-Plate Generating Function `D^2_1` and Starting-Plate Difference Identity -/

private lemma finsupp_single_cast_eq_pi_single {n : ℕ} (a k : Fin n) :
    ((Finsupp.single a (1 : ℕ)) k : ℤ) = (Pi.single a (1 : ℤ) : Fin n → ℤ) k := by
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka]

private lemma coeff_X_mul_revSeries_genSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (a : Fin n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X a * revSeries (genSeries R n (Fin.rev a))) =
      (pathCountFrom (Fin.rev a) (revVec ((fun k ↦ (d k : ℤ)) - Pi.single a 1)) : R) := by
  rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, coeff_revSeries_genSeries]
    congr 2
    ext k
    simp only [revVec_apply, Pi.sub_apply, Finsupp.tsub_apply]
    have hk : Finsupp.single a 1 (Fin.rev k) ≤ d (Fin.rev k) := hle (Fin.rev k)
    rw [Nat.cast_sub hk, finsupp_single_cast_eq_pi_single]
  · symm
    have hda : d a = 0 := by
      by_contra hne
      apply hle
      intro k
      by_cases hka : k = a
      · subst hka; simp only [Finsupp.single_eq_same]; omega
      · simp [hka]
    have hneg : (revVec ((fun k ↦ (d k : ℤ)) - Pi.single a 1)) (Fin.rev a) < 0 := by
      simp [hda]
    rw [pathCountFrom_eq_zero_of_neg (Fin.rev a) ⟨Fin.rev a, hneg⟩, Nat.cast_zero]

/-- First-reflection power-series decomposition: splitting paths starting at plate `i` at their
first reflection `a > i` expresses `D^n_i` in terms of `(D^n_{n + 1 - a})'`. -/
theorem genSeries_eq_split (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    genSeries R n i =
      1 + ∑ a : Fin n with i < a, MvPowerSeries.X a * revSeries (genSeries R n (Fin.rev a)) := by
  classical
  ext d
  rw [coeff_genSeries, map_add, MvPowerSeries.coeff_one, map_sum,
    pathCountFrom_eq_split i (fun k ↦ (d k : ℤ)), Nat.cast_add, Nat.cast_sum]
  congr 1
  · by_cases hd0 : d = 0
    · subst hd0
      have hz : (fun k : Fin n ↦ ((0 : Fin n →₀ ℕ) k : ℤ)) = 0 := by ext k; simp
      rw [ite_eq_left hz, ite_eq_left rfl, Nat.cast_one]
    · have hnz : (fun k : Fin n ↦ (d k : ℤ)) ≠ 0 := fun h ↦ hd0 ((natCastVec_eq_zero_iff d).mp h)
      rw [ite_eq_right hnz, ite_eq_right hd0, Nat.cast_zero]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (coeff_X_mul_revSeries_genSeries R a d).symm

/-- First functional equation for `D^2_1`: classifying `2`-plate paths into the empty path and
paths first reflecting at the second plate gives `D^2_1 = 1 + t_2 (D^2_1)'`. -/
theorem genSeries_two_zero_eq (R : Type*) [CommSemiring R] :
    genSeries R 2 0 = 1 + MvPowerSeries.X 1 * revSeries (genSeries R 2 0) := by
  have hs := genSeries_eq_split R (0 : Fin 2)
  have hfilt : (Finset.univ.filter fun a : Fin 2 ↦ (0 : Fin 2) < a) = {1} := by decide
  have hrev : Fin.rev (1 : Fin 2) = (0 : Fin 2) := by decide
  rw [hfilt, Finset.sum_singleton, hrev] at hs
  exact hs

/-- Variable-reversed functional equation for `D^2_1`: `(D^2_1)' = 1 + t_1 D^2_1`. -/
theorem revSeries_genSeries_two_zero_eq (R : Type*) [CommSemiring R] :
    revSeries (genSeries R 2 0) = 1 + MvPowerSeries.X 0 * genSeries R 2 0 := by
  have h := congr_arg revSeries (genSeries_two_zero_eq R)
  rw [revSeries_add, revSeries_one, revSeries_mul, revSeries_X, revSeries_revSeries] at h
  have hrev : Fin.rev (1 : Fin 2) = (0 : Fin 2) := by decide
  rwa [hrev] at h

/-- Ring-cleared rational generating function identity for `2` glass plates:
`(1 - t_1 t_2) D^2_1 = 1 + t_2`. -/
theorem one_sub_mul_genSeries_two (R : Type*) [CommRing R] :
    (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1) * genSeries R 2 0 = 1 + MvPowerSeries.X 1 := by
  have h1 := genSeries_two_zero_eq R
  have h2 := revSeries_genSeries_two_zero_eq R
  rw [h2] at h1
  linear_combination h1

/-- Exact rational power-series formula for `2` glass plates over `ℚ`:
`D^2_1 = (1 + t_2) (1 - t_1 t_2)⁻¹`. -/
theorem genSeries_two_eq_div :
    genSeries ℚ 2 0 =
      (1 + MvPowerSeries.X 1) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 1)⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp), mul_comm]
  exact one_sub_mul_genSeries_two ℚ

private noncomputable def fin2Deg (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![a, b]

private lemma coeff_fin2Deg_genSeries (a b : ℕ) :
    MvPowerSeries.coeff (fin2Deg a b) (genSeries ℤ 2 0) =
      (pathCount (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) : ℤ) := by
  have hc := coeff_genSeries_zero ℤ (by decide : 0 < 2) (fin2Deg a b)
  have hvec : (fun k : Fin 2 ↦ (fin2Deg a b k : ℤ)) = ![(a : ℤ), (b : ℤ)] := by
    ext k; fin_cases k <;> rfl
  simpa [hvec] using hc

private lemma coeff_fin2Deg_one_add_X1 (a b : ℕ) :
    MvPowerSeries.coeff (fin2Deg a b) (1 + MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) =
      if a = 0 ∧ (b = 0 ∨ b = 1) then 1 else 0 := by
  classical
  rw [map_add, MvPowerSeries.coeff_one, MvPowerSeries.coeff_X]
  have hz : fin2Deg a b = 0 ↔ a = 0 ∧ b = 0 := by
    refine ⟨fun h ↦ ⟨by simpa [fin2Deg] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
      by simpa [fin2Deg] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
    ext k; fin_cases k <;> simp [fin2Deg, ha, hb]
  have hs : fin2Deg a b = Finsupp.single 1 1 ↔ a = 0 ∧ b = 1 := by
    refine ⟨fun h ↦ ⟨by simpa [fin2Deg] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
      by simpa [fin2Deg] using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩, fun ⟨ha, hb⟩ ↦ ?_⟩
    ext k; fin_cases k <;> simp [fin2Deg, ha, hb]
  by_cases h0 : a = 0 ∧ b = 0
  · rw [ite_eq_left (hz.mpr h0), ite_eq_right (fun h ↦ by have := hs.mp h; omega),
      ite_eq_left ⟨h0.1, Or.inl h0.2⟩, add_zero]
  · by_cases h1 : a = 0 ∧ b = 1
    · rw [ite_eq_right (fun h ↦ h0 (hz.mp h)), ite_eq_left (hs.mpr h1),
        ite_eq_left ⟨h1.1, Or.inr h1.2⟩, zero_add]
    · rw [ite_eq_right (fun h ↦ h0 (hz.mp h)), ite_eq_right (fun h ↦ h1 (hs.mp h)),
        ite_eq_right (by omega), add_zero]

private lemma pathCount_two_nat :
    ∀ a b : ℕ, pathCount (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) = if b = a ∨ b = a + 1 then 1 else 0
  | 0, b => by
    classical
    have h := congr_arg (MvPowerSeries.coeff (fin2Deg 0 b)) (one_sub_mul_genSeries_two ℤ)
    have hmul : MvPowerSeries.coeff (fin2Deg 0 b)
        ((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) *
          genSeries ℤ 2 0) = 0 := by
      rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial_mul, ite_eq_right]
      intro hle; have h0 := hle 0; simp [fin2Deg] at h0
    change MvPowerSeries.coeff (fin2Deg 0 b) _ = MvPowerSeries.coeff (fin2Deg 0 b) _ at h
    rw [sub_mul, one_mul, map_sub, hmul, sub_zero, coeff_fin2Deg_genSeries,
      coeff_fin2Deg_one_add_X1] at h
    split_ifs at h ⊢ <;> simp_all
  | a + 1, 0 => by
    classical
    have h := congr_arg (MvPowerSeries.coeff (fin2Deg (a + 1) 0)) (one_sub_mul_genSeries_two ℤ)
    have hmul : MvPowerSeries.coeff (fin2Deg (a + 1) 0)
        ((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) *
          genSeries ℤ 2 0) = 0 := by
      rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial_mul, ite_eq_right]
      intro hle; have h1 := hle 1; simp [fin2Deg] at h1
    change MvPowerSeries.coeff (fin2Deg (a + 1) 0) _ =
      MvPowerSeries.coeff (fin2Deg (a + 1) 0) _ at h
    rw [sub_mul, one_mul, map_sub, hmul, sub_zero, coeff_fin2Deg_genSeries,
      coeff_fin2Deg_one_add_X1] at h
    split_ifs at h ⊢ <;> simp_all
  | a + 1, b + 1 => by
    classical
    have h := congr_arg (MvPowerSeries.coeff (fin2Deg (a + 1) (b + 1)))
      (one_sub_mul_genSeries_two ℤ)
    have hle : Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1 ≤
        fin2Deg (a + 1) (b + 1) := by
      intro k; fin_cases k <;> simp [fin2Deg]
    have hsub : fin2Deg (a + 1) (b + 1) -
        (Finsupp.single 0 1 + Finsupp.single 1 1) = fin2Deg a b := by
      ext k; fin_cases k <;> simp [fin2Deg]
    have hmul : MvPowerSeries.coeff (fin2Deg (a + 1) (b + 1))
        ((MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℤ) *
          genSeries ℤ 2 0) = (pathCount (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) : ℤ) := by
      rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
        MvPowerSeries.coeff_monomial_mul, ite_eq_left hle, one_mul, hsub, coeff_fin2Deg_genSeries]
    change MvPowerSeries.coeff (fin2Deg (a + 1) (b + 1)) _ =
      MvPowerSeries.coeff (fin2Deg (a + 1) (b + 1)) _ at h
    rw [sub_mul, one_mul, map_sub, hmul, coeff_fin2Deg_genSeries, coeff_fin2Deg_one_add_X1,
      ite_eq_right (by omega)] at h
    have heq : pathCount (![((a + 1 : ℕ) : ℤ), ((b + 1 : ℕ) : ℤ)] : Fin 2 → ℤ) =
        pathCount (![(a : ℤ), (b : ℤ)] : Fin 2 → ℤ) := by omega
    rw [heq, pathCount_two_nat a b]
    exact if_congr (by omega) rfl rfl

/-- Characterization of `2`-plate path counts: a vector `v ∈ ℤ^2` corresponds to a unique path
(`N(v) = 1`) if `v = (k, k)` or `v = (k, k + 1)` for some `k : ℕ`, and `N(v) = 0` otherwise. -/
theorem pathCount_two_eq (v : Fin 2 → ℤ) :
    pathCount v =
      @ite ℕ (∃ k : ℕ, (v 0 = k ∧ v 1 = k) ∨ (v 0 = k ∧ v 1 = k + 1))
        (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hneg : ∃ i : Fin 2, v i < 0
  · rw [pathCount_eq_zero_of_neg hneg, ite_eq_right]
    have h0' : (0 : Fin 2) = ⟨0, by decide⟩ := rfl
    have h1' : (1 : Fin 2) = ⟨1, by decide⟩ := rfl
    rintro ⟨k, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ <;> rcases hneg with ⟨i, hi⟩ <;> fin_cases i <;>
      dsimp only at hi <;> simp only [h0', h1'] at h0 h1 <;> omega
  · push Not at hneg
    let a := (v 0).toNat
    let b := (v 1).toNat
    have ha : (a : ℤ) = v 0 := Int.toNat_of_nonneg (hneg 0)
    have hb : (b : ℤ) = v 1 := Int.toNat_of_nonneg (hneg 1)
    have hv : v = ![(a : ℤ), (b : ℤ)] := by
      ext i; fin_cases i
      · exact ha.symm
      · exact hb.symm
    rw [hv, pathCount_two_nat a b]
    refine if_congr ?_ rfl rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (hba | hba)
      · exact ⟨a, Or.inl ⟨rfl, by rw [hba]⟩⟩
      · exact ⟨a, Or.inr ⟨rfl, by rw [hba]; push_cast; rfl⟩⟩
    · rintro ⟨k, ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩⟩ <;> omega

private lemma coeff_X_mul_X_mul_genSeries (R : Type*) [CommSemiring R] {n : ℕ}
    (a b : Fin n) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a) =
      (pathCountFrom a ((fun k ↦ (d k : ℤ)) - Pi.single b 1 - Pi.single a 1) : R) := by
  rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
    MvPowerSeries.coeff_monomial_mul]
  split_ifs with hle
  · rw [one_mul, coeff_genSeries]
    congr 2
    ext k
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Pi.sub_apply]
    have hk : (Finsupp.single b 1) k + (Finsupp.single a 1) k ≤ d k := hle k
    rw [Nat.cast_sub hk, Nat.cast_add, finsupp_single_cast_eq_pi_single,
      finsupp_single_cast_eq_pi_single, sub_sub]
  · symm
    have hneg : ∃ k : Fin n,
        (((fun k : Fin n ↦ (d k : ℤ)) - Pi.single b 1 - Pi.single a 1 : Fin n → ℤ) k) < 0 := by
      by_contra hnn
      push Not at hnn
      apply hle
      intro k
      have hk := hnn k
      change (d k : ℤ) - (Pi.single b (1 : ℤ) : Fin n → ℤ) k -
        (Pi.single a (1 : ℤ) : Fin n → ℤ) k ≥ 0 at hk
      rw [← finsupp_single_cast_eq_pi_single b k, ← finsupp_single_cast_eq_pi_single a k] at hk
      change (Finsupp.single b 1) k + (Finsupp.single a 1) k ≤ d k
      omega
    rw [pathCountFrom_eq_zero_of_neg a hneg, Nat.cast_zero]

private lemma genSeries_eq_two_step (R : Type*) [CommSemiring R] {n : ℕ} (i : Fin n) :
    genSeries R n i =
      1 + (∑ j : Fin n with i < j, MvPowerSeries.X j) +
        ∑ b : Fin n with i < b, ∑ a : Fin n with a < b,
          MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a := by
  classical
  ext d
  rw [coeff_genSeries, map_add, map_add, MvPowerSeries.coeff_one, map_sum, map_sum,
    pathCountFrom_eq_two_step i (fun k ↦ (d k : ℤ)), Nat.cast_add, Nat.cast_add, Nat.cast_sum,
    Nat.cast_sum]
  congr 1
  · congr 1
    · by_cases hd0 : d = 0
      · subst hd0
        have hz : (fun k : Fin n ↦ ((0 : Fin n →₀ ℕ) k : ℤ)) = 0 := by ext k; simp
        rw [ite_eq_left hz, ite_eq_left rfl, Nat.cast_one]
      · have hnz : (fun k : Fin n ↦ (d k : ℤ)) ≠ 0 :=
          fun h ↦ hd0 ((natCastVec_eq_zero_iff d).mp h)
        rw [ite_eq_right hnz, ite_eq_right hd0, Nat.cast_zero]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [MvPowerSeries.coeff_X]
      have hsing : (fun k : Fin n ↦ (d k : ℤ)) = Pi.single j 1 ↔ d = Finsupp.single j 1 := by
        refine ⟨fun h ↦ Finsupp.ext fun k ↦ ?_, by
          rintro rfl; ext k; exact finsupp_single_cast_eq_pi_single j k⟩
        have hk := congr_fun h k
        rw [← finsupp_single_cast_eq_pi_single j k] at hk
        exact Int.ofNat.inj hk
      by_cases hds : d = Finsupp.single j 1
      · have hds' := hsing.mpr hds
        rw [ite_eq_left hds', ite_eq_left hds, Nat.cast_one]
      · have hds' : (fun k : Fin n ↦ (d k : ℤ)) ≠ Pi.single j 1 := fun h ↦ hds (hsing.mp h)
        rw [ite_eq_right hds', ite_eq_right hds, Nat.cast_zero]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact (coeff_X_mul_X_mul_genSeries R a b d).symm

private lemma sum_filter_lt_swap {α : Type*} [AddCommMonoid α] {n : ℕ} (P : Fin n → Prop)
    [DecidablePred P] (f : Fin n → Fin n → α) :
    (∑ b : Fin n with P b, ∑ a : Fin n with a < b, f b a) =
      ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ P b), f b a := by
  simp_rw [Finset.sum_filter]
  have hcomm :
      (∑ x : Fin n, if P x then ∑ y : Fin n, if y < x then f x y else 0 else 0) =
        ∑ x : Fin n, ∑ y : Fin n, if P x ∧ y < x then f x y else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases hx : P x <;> simp [hx]
  rw [hcomm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hpb : P b <;> by_cases hab : a < b <;> simp [hpb, hab]

/-- Starting-plate difference recursion for `D^n_i`: subtracting paths starting at the first plate
whose first reflection occurs at or below plate `i` expresses `D^n_i` in terms of `D^n_1` and
`D^n_a` for `a < i`. -/
theorem genSeries_eq_sub {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    genSeries R n i =
      genSeries R n ⟨0, by omega⟩ -
        (∑ j : Fin n with (0 < j.val ∧ j ≤ i), MvPowerSeries.X j) -
        ∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b ≤ i),
          MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a := by
  classical
  have hi := genSeries_eq_two_step R i
  have h0 := genSeries_eq_two_step R (⟨0, by omega⟩ : Fin n)
  have hsum1 :
      (∑ j : Fin n with (⟨0, by omega⟩ : Fin n) < j, (MvPowerSeries.X j : MvPowerSeries (Fin n) R))
        = (∑ j : Fin n with (0 < j.val ∧ j ≤ i), MvPowerSeries.X j) +
            ∑ j : Fin n with i < j, MvPowerSeries.X j := by
    rw [← Finset.sum_union]
    · congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      change (0 < j.val ↔ (0 < j.val ∧ j.val ≤ i.val) ∨ i.val < j.val)
      omega
    · rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      have := Fin.le_def.mp hj1.2; have := Fin.lt_def.mp hj2; omega
  have hsum2 :
      (∑ b : Fin n with (⟨0, by omega⟩ : Fin n) < b, ∑ a : Fin n with a < b,
          MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a) =
        (∑ a : Fin n, ∑ b : Fin n with (a < b ∧ b ≤ i),
            MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a) +
          ∑ b : Fin n with i < b, ∑ a : Fin n with a < b,
            MvPowerSeries.X b * MvPowerSeries.X a * genSeries R n a := by
    rw [sum_filter_lt_swap, sum_filter_lt_swap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_union]
    · congr 1; ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      change ((a.val < b.val ∧ 0 < b.val) ↔
        (a.val < b.val ∧ b.val ≤ i.val) ∨ (a.val < b.val ∧ i.val < b.val))
      omega
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
      have := Fin.le_def.mp hb1.2; have := Fin.lt_def.mp hb2.2; omega
  rw [hsum1, hsum2] at h0
  linear_combination hi - h0

/-! ### Truncation When `v_n = 0`, Even-Part Extraction, and List-Span Helpers -/

private lemma list_count_map_inj {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (w : List α) (x : α) :
    (w.map f).count (f x) = w.count x := by
  induction w with
  | nil => simp
  | cons a tail ih =>
    by_cases hax : a = x
    · subst hax; simp [ih]
    · have hne : f a ≠ f x := fun h ↦ hax (hf h)
      simp [hax, hne, ih]

private lemma list_count_map_notMem_range {α β : Type*} [DecidableEq β]
    (f : α → β) (w : List α) {y : β} (hy : ∀ x, f x ≠ y) :
    (w.map f).count y = 0 := by
  rw [List.count_eq_zero]
  intro hmem
  rcases List.mem_map.mp hmem with ⟨x, _, rfl⟩
  exact hy x rfl

private def unmapCastLE {n : ℕ} (hn : 1 ≤ n) :
    ∀ (w : List (Fin n)), (∀ x ∈ w, x.val < n - 1) → List (Fin (n - 1))
  | [], _ => []
  | a :: rest, hw =>
    ⟨a.val, hw a List.mem_cons_self⟩ ::
      unmapCastLE hn rest (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))

private lemma unmapCastLE_map {n : ℕ} (hn : 1 ≤ n) :
    ∀ (w : List (Fin n)) (hw : ∀ x ∈ w, x.val < n - 1),
      (unmapCastLE hn w hw).map (Fin.castLE (by omega)) = w
  | [], _ => rfl
  | _ :: rest, hw => by
    simp [unmapCastLE, Fin.castLE, unmapCastLE_map hn rest _]

private lemma map_unmapCastLE {n : ℕ} (hn : 1 ≤ n) (w' : List (Fin (n - 1)))
    (hw : ∀ x ∈ w'.map (Fin.castLE (by omega)), x.val < n - 1) :
    unmapCastLE hn (w'.map (Fin.castLE (by omega))) hw = w' :=
  List.map_injective_iff.mpr (Fin.castLE_injective (by omega)) (unmapCastLE_map hn _ hw)

/-- When the `n`-th coordinate of `v ∈ ℤ^n` vanishes, paths within `n` glass plates corresponding
to `v` cannot reflect at the `n`-th plate and biject with `(n - 1)`-plate paths corresponding to
the truncated vector. -/
theorem pathCount_of_last_eq_zero {n : ℕ} (hn : 1 ≤ n) (v : Fin n → ℤ)
    (hv : v ⟨n - 1, by omega⟩ = 0) :
    pathCount v = pathCount (fun k : Fin (n - 1) ↦ v (Fin.castLE (by omega) k)) := by
  let emb : Fin (n - 1) → Fin n := Fin.castLE (by omega)
  have hemb_inj : Function.Injective emb := Fin.castLE_injective (by omega)
  have hemb_mono : ∀ x y : Fin (n - 1), emb x < emb y ↔ x < y := fun _ _ ↦ Iff.rfl
  by_cases hneg : ∃ k : Fin n, v k < 0
  · rcases hneg with ⟨k, hk⟩
    have hk_lt : k.val < n - 1 := by
      by_contra hge
      have hkeq : k = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp only; have := k.isLt; omega)
      rw [hkeq, hv] at hk
      omega
    rw [pathCount_eq_zero_of_neg ⟨k, hk⟩,
      pathCount_eq_zero_of_neg ⟨⟨k.val, hk_lt⟩, by simpa [emb, Fin.castLE] using hk⟩]
  · rw [pathCount_def, pathCount_def]
    have hlt_of_vec : ∀ P : GlassPath n, P.reflectionVec = v → ∀ x ∈ P.plates, x.val < n - 1 := by
      intro P hPv x hx
      by_contra hge
      have hxeq : x = ⟨n - 1, by omega⟩ :=
        Fin.ext (by simp only; have := x.isLt; omega)
      rw [hxeq] at hx
      have hc := congr_fun hPv ⟨n - 1, by omega⟩
      rw [GlassPath.reflectionVec_apply, hv] at hc
      have hmem : P.plates.count ⟨n - 1, by omega⟩ = 0 := by omega
      exact List.count_eq_zero.mp hmem hx
    exact Nat.card_congr
      { toFun := fun ⟨P, hP⟩ ↦
          let ⟨hs, hPv⟩ := (GlassPath.correspondsToVec_iff P v).mp hP
          let w' := unmapCastLE hn P.plates (hlt_of_vec P hPv)
          have hmap : w'.map emb = P.plates := unmapCastLE_map hn P.plates (hlt_of_vec P hPv)
          have halt' : IsAlternatingWord w' :=
            (isAlternatingWord_map_strictMono_iff hemb_mono w').mp (hmap ▸ P.isAlternating)
          ⟨⟨w', halt'⟩, (GlassPath.correspondsToVec_iff _ _).mpr
            ⟨by
              rw [GlassPath.startsAtFirstPlate_mk]
              rw [GlassPath.startsAtFirstPlate_def, ← hmap] at hs
              intro x hx
              cases hw' : w' with
              | nil => simp [hw'] at hx
              | cons a rest =>
                simp only [hw', List.head?_cons, Option.mem_def, Option.some.injEq] at hx
                subst hx
                simpa [emb, Fin.castLE] using hs (emb a) (by simp [hw']),
            by
              ext k
              rw [GlassPath.reflectionVec_apply, ← list_count_map_inj hemb_inj w' k, hmap,
                ← GlassPath.reflectionVec_apply, hPv]⟩⟩
        invFun := fun ⟨Q, hQ⟩ ↦
          let ⟨hQs, hQv⟩ := (GlassPath.correspondsToVec_iff Q _).mp hQ
          have halt : IsAlternatingWord (Q.plates.map emb) :=
            (isAlternatingWord_map_strictMono_iff hemb_mono Q.plates).mpr Q.isAlternating
          ⟨⟨Q.plates.map emb, halt⟩, (GlassPath.correspondsToVec_iff _ _).mpr
            ⟨by
              rw [GlassPath.startsAtFirstPlate_mk]
              rw [GlassPath.startsAtFirstPlate_def] at hQs
              intro x hx
              cases hQp : Q.plates with
              | nil => simp [hQp] at hx
              | cons a rest =>
                simp only [hQp, List.map_cons, List.head?_cons, Option.mem_def,
                  Option.some.injEq] at hx
                subst hx
                exact hQs a (by simp [hQp]),
            by
              ext k
              rw [GlassPath.reflectionVec_apply]
              by_cases hk : k.val < n - 1
              · let k' : Fin (n - 1) := ⟨k.val, hk⟩
                have hkeq : emb k' = k := Fin.ext rfl
                rw [← hkeq, list_count_map_inj hemb_inj Q.plates k',
                  ← GlassPath.reflectionVec_apply, hQv]
              · have hkeq : k = ⟨n - 1, by omega⟩ :=
                  Fin.ext (by simp only; have := k.isLt; omega)
                rw [hkeq, hv]
                change ((Q.plates.map emb).count ⟨n - 1, by omega⟩ : ℤ) = 0
                rw [list_count_map_notMem_range emb Q.plates]
                · rfl
                · intro j hj; exact absurd (congr_arg Fin.val hj) (by simp [emb]; omega)⟩⟩
        left_inv := fun ⟨P, hP⟩ ↦ Subtype.ext <| GlassPath.ext <|
          unmapCastLE_map hn P.plates (hlt_of_vec P ((GlassPath.correspondsToVec_iff P v).mp hP).2)
        right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| GlassPath.ext <| map_unmapCastLE hn Q.plates _ }

/-- Remark reducing `(n + 1)`-plate path counts with `v_{n + 1} = 0` to `n`-plate path counts. -/
theorem pathCount_snoc_zero {n : ℕ} (v : Fin (n + 1) → ℤ) (hv : v (Fin.last n) = 0) :
    pathCount v = pathCount (fun k : Fin n ↦ v (Fin.castSucc k)) :=
  pathCount_of_last_eq_zero (Nat.succ_pos n) v hv

/-- Restriction of a multivariate formal power series to its monomials of even total degree. -/
noncomputable def evenSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPowerSeries (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun d ↦ if Even (∑ k : Fin n, d k) then MvPowerSeries.coeff d F else 0

lemma coeff_evenSeries {R : Type*} [CommSemiring R] {n : ℕ}
    (F : MvPowerSeries (Fin n) R) (d : Fin n →₀ ℕ) :
    MvPowerSeries.coeff d (evenSeries F) =
      if Even (∑ k : Fin n, d k) then MvPowerSeries.coeff d F else 0 := by rfl

private lemma list_span_eq {α : Type*} (p : α → Bool) (xs : List α) :
    xs.span p = (xs.takeWhile p, xs.dropWhile p) := by
  simp

lemma list_span_first_hit {α : Type*} (p : α → Bool) :
    ∀ (w : List α), (∃ x ∈ w, p x = false) →
      ∃ (pre : List α) (b : α) (suf : List α),
        w.span p = (pre, b :: suf) ∧ w = pre ++ b :: suf ∧
          (∀ x ∈ pre, p x = true) ∧ p b = false
  | [], ⟨_, hx, _⟩ => nomatch hx
  | a :: rest, h => by
    by_cases ha : p a = true
    · have hrest : ∃ x ∈ rest, p x = false := by
        rcases h with ⟨x, hx, hpx⟩
        rcases List.mem_cons.mp hx with rfl | hxr
        · rw [ha] at hpx; cases hpx
        · exact ⟨x, hxr, hpx⟩
      obtain ⟨pre, b, suf, hspan, heq, hpre, hpb⟩ := list_span_first_hit p rest hrest
      refine ⟨a :: pre, b, suf, ?_, by simp [heq], ?_, hpb⟩
      · rw [list_span_eq, List.takeWhile_cons, List.dropWhile_cons, ha]
        have h1 : rest.takeWhile p = pre := by
          simpa [list_span_eq] using congr_arg Prod.fst hspan
        have h2 : rest.dropWhile p = b :: suf := by
          simpa [list_span_eq] using congr_arg Prod.snd hspan
        simp [h1, h2]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hxp
        · exact ha
        · exact hpre x hxp
    · have hfa : p a = false := Bool.eq_false_iff.mpr ha
      refine ⟨[], a, rest, ?_, rfl, ⟨(fun _ hx ↦ nomatch hx), hfa⟩⟩
      rw [list_span_eq, List.takeWhile_cons, List.dropWhile_cons, hfa]
      simp

lemma list_span_append_cons {α : Type*} (p : α → Bool) (pre : List α) (b : α)
    (suf : List α) (hpre : ∀ x ∈ pre, p x = true) (hpb : p b = false) :
    (pre ++ b :: suf).span p = (pre, b :: suf) := by
  induction pre with
  | nil =>
    rw [List.nil_append, list_span_eq, List.takeWhile_cons, List.dropWhile_cons, hpb]
    simp
  | cons a rest ih =>
    have ha : p a = true := hpre a List.mem_cons_self
    have hrest := ih (fun x hx ↦ hpre x (List.mem_cons_of_mem a hx))
    have ht : (rest ++ b :: suf).takeWhile p = rest := by
      simpa [list_span_eq] using congr_arg Prod.fst hrest
    have hd : (rest ++ b :: suf).dropWhile p = b :: suf := by
      simpa [list_span_eq] using congr_arg Prod.snd hrest
    rw [List.cons_append, list_span_eq, List.takeWhile_cons, List.dropWhile_cons, ha]
    simp [ht, hd]

end Papers.arxiv_2106_06864
