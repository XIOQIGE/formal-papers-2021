module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takao Komatsu, Yuan Zhang, "Weighted
   Sylvester sums on the Frobenius set in more variables", arXiv:2101.04298v3,
   https://arxiv.org/abs/2101.04298, DOI: https://doi.org/10.2206/kyushujm.76.163. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.NumericalSemigroup.AperyInvariants

import Papers.arxiv_2101_04298.Basic
import Papers.arxiv_2101_04298.WeightedSums
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Three-Variable Weighted Sylvester Sums Under `a ∣ lcm(b, c)`

This module formalizes Lemma 2 of Section 1 and Section 4 (Theorem 6, Theorem 7, and the
omitted case in Section 4) of Takao Komatsu and Yuan Zhang, *Weighted Sylvester sums on the
Frobenius set in more variables* (`arXiv:2101.04298v3`), under standard Lean axioms.

Under `0 < a`, `gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`, setting `r = gcd(a, b)`, `s = gcd(a, c)`,
`l₁ = lcm(a, b) = b * s`, and `l₂ = lcm(a, c) = c * r`, the Apéry set of `⟨a, b, c⟩` modulo `a`
equals `{b * x + c * y | 0 ≤ x < s, 0 ≤ y < r}`. This decomposition yields Tripathi's closed
formulas for the Frobenius number, genus, and linear Sylvester sum, as well as the linear
weighted Sylvester sum `s^{(lam)}(a, b, c)` in all root-of-unity regimes (`lam^b ≠ 1 ∧ lam^c ≠ 1`,
`lam^b ≠ 1 ∧ lam^c = 1`, `lam^b = 1 ∧ lam^c ≠ 1`, and `lam^b = lam^c = 1` with `lam^a ≠ 1`).

## Main declarations

- `Papers.arxiv_2101_04298.gcd_mul_gcd_eq_of_dvd_lcm`,
  `Papers.arxiv_2101_04298.sum_aperyMin_three_var`,
  `Papers.arxiv_2101_04298.sup_aperyMin_three_var`,
  `Papers.arxiv_2101_04298.sup_aperyMin_three_var_eq`:
  structural decomposition of `a = gcd(a, b) * gcd(a, c)` and the Apéry set of `⟨a, b, c⟩`
  modulo `a`.
- `Papers.arxiv_2101_04298.lem2_frobenius`,
  `Papers.arxiv_2101_04298.lem2_genus`,
  `Papers.arxiv_2101_04298.lem2_sylvester_sum`:
  closed-form Frobenius number, genus, and linear Sylvester sum under `a ∣ lcm(b, c)`.
- `Papers.arxiv_2101_04298.th3`:
  linear weighted Sylvester sum when `lam^a ≠ 1`, `lam^b ≠ 1`, and `lam^c ≠ 1`.
- `Papers.arxiv_2101_04298.th4`,
  `Papers.arxiv_2101_04298.th4_pow_b_eq_one`:
  linear weighted Sylvester sum in characteristic zero when `lam^a ≠ 1` and exactly one of
  `lam^b = 1`, `lam^c = 1` holds.
- `Papers.arxiv_2101_04298.exists_pow_ne_one_pow_b_eq_one_pow_c_eq_one`,
  `Papers.arxiv_2101_04298.weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one`:
  explicit minimal-generator counterexample `(a, b, c, lam) = (15, 6, 10, -1)` to the impossibility
  claim in Section 4, together with the repaired formula for `lam^a ≠ 1`, `lam^b = 1`, `lam^c = 1`.

## Source correspondence

Source file: `main.tex` (`arXiv:2101.04298v3`), Section 1 and Section 4.

- Lemma 2 (Section 1):
  `lem2_frobenius`, `lem2_genus`, `lem2_sylvester_sum`.
- Structural decomposition (Section 4):
  `gcd_mul_gcd_eq_of_dvd_lcm`, `sum_aperyMin_three_var`, `sup_aperyMin_three_var`.
- Theorem 6 (Section 1 and Section 4): `th3`.
- Theorem 7 (Section 4): `th4` (and symmetric `th4_pow_b_eq_one`).
- Section 4 remark on `lam^a ≠ 1`, `lam^b = lam^c = 1` (Section 4):
  `exists_pow_ne_one_pow_b_eq_one_pow_c_eq_one`,
  `weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one`.

## Formalization notes

- Section 4 (`arXiv:2101.04298v3`): the text asserts that `gcd(a, b, c) = 1` and
  `a ∣ lcm(b, c)` make `lam^a ≠ 1` with `lam^b = lam^c = 1` impossible. This fails whenever
  `gcd(b, c) > 1` (e.g., `(a, b, c) = (15, 6, 10)` with `lam = -1`); see
  `exists_pow_ne_one_pow_b_eq_one_pow_c_eq_one` and the repaired formula
  `weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one`.
-/

public section

namespace Papers.arxiv_2101_04298

section ThreeVariableStructure

private lemma gcd_ab_coprime_gcd_ac {a b c : ℕ} (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) :
    (a.gcd b).Coprime (a.gcd c) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp ?_
  rw [← hgcd]
  refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

private lemma gcd_ab_coprime_c {a b c : ℕ} (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) :
    (a.gcd b).Coprime c := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp ?_
  rw [← hgcd]
  refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  · exact Nat.gcd_dvd_right _ _

private lemma gcd_ac_coprime_b {a b c : ℕ} (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) :
    (a.gcd c).Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.dvd_one.mp ?_
  rw [← hgcd]
  refine Nat.dvd_setGcd_iff.mpr fun x hx ↦ ?_
  rcases hx with rfl | rfl | rfl
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  · exact Nat.gcd_dvd_right _ _
  · exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)

/-- Under `0 < a`, `gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`, the divisor `a` factors as
`gcd(a, b) * gcd(a, c)`, while `lcm(a, b) = b * gcd(a, c)` and `lcm(a, c) = c * gcd(a, b)`. -/
theorem gcd_mul_gcd_eq_of_dvd_lcm {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    a.gcd b * a.gcd c = a ∧ b * a.gcd c = Nat.lcm a b ∧ c * a.gcd b = Nat.lcm a c := by
  set r := a.gcd b
  set s := a.gcd c
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left b ha
  have hs_pos : 0 < s := Nat.gcd_pos_of_pos_left c ha
  have hrs_cop : r.Coprime s := gcd_ab_coprime_gcd_ac hgcd
  have hrs_dvd : r * s ∣ a :=
    hrs_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a c)
  have ha_dvd_bc : a ∣ b * c := dvd_trans hdvd (Nat.lcm_dvd_mul b c)
  have hdiv_cop : (a / r).Coprime (b / r) := Nat.coprime_div_gcd_div_gcd hr_pos
  have ha_eq : r * (a / r) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hb_eq : r * (b / r) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have ha_dvd_c : a / r ∣ c := by
    have hmul : r * (a / r) ∣ r * ((b / r) * c) := by
      rw [ha_eq, ← mul_assoc, hb_eq]
      exact ha_dvd_bc
    have h1 : a / r ∣ (b / r) * c := (Nat.mul_dvd_mul_iff_left hr_pos).mp hmul
    exact hdiv_cop.dvd_of_dvd_mul_left h1
  have ha_dvd_s : a / r ∣ s := Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)) ha_dvd_c
  have ha_dvd_rs : a ∣ r * s := by
    rw [← ha_eq]
    exact Nat.mul_dvd_mul_left r ha_dvd_s
  have hrs_eq : r * s = a := Nat.dvd_antisymm hrs_dvd ha_dvd_rs
  have h1 : b * s = Nat.lcm a b := by
    apply Nat.mul_left_cancel hr_pos
    calc
      r * (b * s) = (r * s) * b := by ring
      _ = a * b := by rw [hrs_eq]
      _ = a.gcd b * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
  have h2 : c * r = Nat.lcm a c := by
    apply Nat.mul_left_cancel hs_pos
    calc
      s * (c * r) = (r * s) * c := by ring
      _ = a * c := by rw [hrs_eq]
      _ = a.gcd c * Nat.lcm a c := (Nat.gcd_mul_lcm a c).symm
  exact ⟨hrs_eq, h1, h2⟩

private lemma mem_closure_triple {a b c n : ℕ} :
    n ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) ↔
      ∃ u v w : ℕ, n = u * a + v * b + w * c := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by ring⟩
      · exact ⟨0, 1, 0, by ring⟩
      · exact ⟨0, 0, 1, by ring⟩
    | zero => exact ⟨0, 0, 0, by ring⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨u₁, v₁, w₁, rfl⟩ := ihx
      obtain ⟨u₂, v₂, w₂, rfl⟩ := ihy
      exact ⟨u₁ + u₂, v₁ + v₂, w₁ + w₂, by ring⟩
  · rintro ⟨u, v, w, rfl⟩
    refine S.add_mem (S.add_mem ?_ ?_) ?_
    · simpa [smul_eq_mul] using
        S.nsmul_mem (AddSubmonoid.subset_closure (by simp : a ∈ ({a, b, c} : Set ℕ))) u
    · simpa [smul_eq_mul] using
        S.nsmul_mem (AddSubmonoid.subset_closure (by simp : b ∈ ({a, b, c} : Set ℕ))) v
    · simpa [smul_eq_mul] using
        S.nsmul_mem (AddSubmonoid.subset_closure (by simp : c ∈ ({a, b, c} : Set ℕ))) w

private lemma isNumericalSemigroup_closure_triple {a b c : ℕ}
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_iff ({a, b, c} : Set ℕ)).mpr hgcd

private lemma modEq_mod_le_of_mul_add {a b c u v w x y : ℕ}
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hx : x < a.gcd c) (hy : y < a.gcd b)
    (hmod : u * a + v * b + w * c ≡ b * x + c * y [MOD a]) :
    x ≤ v ∧ y ≤ w := by
  set r := a.gcd b
  set s := a.gcd c
  have hmod_s : u * a + v * b + w * c ≡ b * x + c * y [MOD s] :=
    hmod.of_dvd (Nat.gcd_dvd_left a c)
  have hmod_b : v * b ≡ x * b [MOD s] := by
    have ha_s : (u * a) % s = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a c) u)
    have hc_s : (w * c) % s = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a c) w)
    have hyc_s : (c * y) % s = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a c) y)
    have h1 : u * a + v * b + w * c ≡ v * b [MOD s] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.add_mod (u * a), ha_s, hc_s]
      simp
    have h2 : b * x + c * y ≡ x * b [MOD s] := by
      rw [Nat.ModEq, Nat.add_mod, hyc_s, mul_comm b x]
      simp
    exact h1.symm.trans (hmod_s.trans h2)
  have hvx : v ≡ x [MOD s] :=
    Nat.ModEq.cancel_right_of_coprime (gcd_ac_coprime_b hgcd) hmod_b
  have hxv : x ≤ v := by
    calc
      x = x % s := (Nat.mod_eq_of_lt hx).symm
      _ = v % s := hvx.symm
      _ ≤ v := Nat.mod_le v s
  have hmod_r : u * a + v * b + w * c ≡ b * x + c * y [MOD r] :=
    hmod.of_dvd (Nat.gcd_dvd_left a b)
  have hmod_c : w * c ≡ y * c [MOD r] := by
    have ha_r : (u * a) % r = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_left a b) u)
    have hb_r : (v * b) % r = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.gcd_dvd_right a b) v)
    have hxb_r : (b * x) % r = 0 :=
      Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.gcd_dvd_right a b) x)
    have h1 : u * a + v * b + w * c ≡ w * c [MOD r] := by
      rw [Nat.ModEq, Nat.add_mod, Nat.add_mod (u * a), ha_r, hb_r]
      simp
    have h2 : b * x + c * y ≡ y * c [MOD r] := by
      rw [Nat.ModEq, Nat.add_mod, hxb_r, mul_comm c y]
      simp
    exact h1.symm.trans (hmod_r.trans h2)
  have hwy : w ≡ y [MOD r] :=
    Nat.ModEq.cancel_right_of_coprime (gcd_ab_coprime_c hgcd) hmod_c
  have hyw : y ≤ w := by
    calc
      y = y % r := (Nat.mod_eq_of_lt hy).symm
      _ = w % r := hwy.symm
      _ ≤ w := Nat.mod_le w r
  exact ⟨hxv, hyw⟩

private lemma injOn_triple_apery {a b c : ℕ} (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) :
    Set.InjOn (fun p : ℕ × ℕ ↦ b * p.1 + c * p.2)
      ((Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨x₁, y₁⟩ hp₁ ⟨x₂, y₂⟩ hp₂ heq
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp₁ hp₂
  dsimp only at heq
  have hmod1 : 0 * a + x₁ * b + y₁ * c ≡ b * x₂ + c * y₂ [MOD a] := by
    rw [zero_mul, zero_add, mul_comm x₁ b, mul_comm y₁ c, heq]
  have hle1 := modEq_mod_le_of_mul_add hgcd hp₂.1 hp₂.2 hmod1
  have hmod2 : 0 * a + x₂ * b + y₂ * c ≡ b * x₁ + c * y₁ [MOD a] := by
    rw [zero_mul, zero_add, mul_comm x₂ b, mul_comm y₂ c, heq]
  have hle2 := modEq_mod_le_of_mul_add hgcd hp₁.1 hp₁.2 hmod2
  exact Prod.ext (le_antisymm hle2.1 hle1.1) (le_antisymm hle2.2 hle1.2)

private lemma toFinset_aperySet_closure_triple {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    ((isNumericalSemigroup_closure_triple hgcd).finite_aperySet a).toFinset =
      (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image (fun p ↦ b * p.1 + c * p.2) := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have hrs := (gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd).1
  have hinj := injOn_triple_apery (b := b) (c := c) hgcd
  have hsub :
      (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image (fun p ↦ b * p.1 + c * p.2) ⊆
        (hS.finite_aperySet a).toFinset := by
    intro n hn
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxy
    rw [Set.Finite.mem_toFinset, AddSubmonoid.mem_aperySet_iff_isLeast ha_mem ha]
    refine ⟨⟨mem_closure_triple.mpr ⟨0, x, y, by ring⟩, rfl⟩, fun t ⟨htS, htmod⟩ ↦ ?_⟩
    obtain ⟨u, v, w, rfl⟩ := mem_closure_triple.mp htS
    obtain ⟨hxv, hyw⟩ := modEq_mod_le_of_mul_add hgcd hxy.1 hxy.2 htmod
    nlinarith
  symm
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range,
    mul_comm (a.gcd c), hrs, hS.card_toFinset_aperySet ha_mem]

/-- Summing any `AddCommMonoid`-valued function over the Apéry residue minima modulo `a` of
`AddSubmonoid.closure {a, b, c}` (under `0 < a`, `gcd(a, b, c) = 1`, `a ∣ lcm(b, c)`) coincides
with the double sum over `0 ≤ x < gcd(a, c)` and `0 ≤ y < gcd(a, b)` of `f (b * x + c * y)`. -/
theorem sum_aperyMin_three_var {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c)
    {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i ∈ Finset.range a, f ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).aperyMin a i) =
      ∑ x ∈ Finset.range (a.gcd c), ∑ y ∈ Finset.range (a.gcd b), f (b * x + c * y) := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have himg : (Finset.range a).image (S.aperyMin a) =
      (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image (fun p ↦ b * p.1 + c * p.2) := by
    rw [← AddSubmonoid.toFinset_aperySet_eq_image_aperyMin hS ha_mem ha,
      toFinset_aperySet_closure_triple ha hgcd hdvd]
  have hinj_lhs : Set.InjOn (S.aperyMin a) (Finset.range a) :=
    AddSubmonoid.injOn_aperyMin_range hS ha
  have hinj_rhs := injOn_triple_apery (b := b) (c := c) hgcd
  calc
    ∑ i ∈ Finset.range a, f (S.aperyMin a i)
      = ∑ m ∈ (Finset.range a).image (S.aperyMin a), f m :=
        (Finset.sum_image fun i₁ hi₁ i₂ hi₂ h ↦ hinj_lhs hi₁ hi₂ h).symm
    _ = ∑ m ∈ (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image
          (fun p ↦ b * p.1 + c * p.2), f m := by rw [himg]
    _ = ∑ p ∈ Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b), f (b * p.1 + c * p.2) :=
        Finset.sum_image fun p₁ hp₁ p₂ hp₂ h ↦ hinj_rhs hp₁ hp₂ h
    _ = ∑ x ∈ Finset.range (a.gcd c), ∑ y ∈ Finset.range (a.gcd b), f (b * x + c * y) :=
        Finset.sum_product' (Finset.range (a.gcd c)) (Finset.range (a.gcd b))
          (fun x y ↦ f (b * x + c * y))

/-- Supremum of the Apéry residue minima modulo `a` of `AddSubmonoid.closure {a, b, c}` under
`0 < a`, `gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)` expressed as a nested supremum over
`0 ≤ x < gcd(a, c)` and `0 ≤ y < gcd(a, b)`. -/
theorem sup_aperyMin_three_var {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    (Finset.range a).sup ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).aperyMin a) =
      (Finset.range (a.gcd c)).sup
        (fun x ↦ (Finset.range (a.gcd b)).sup (fun y ↦ b * x + c * y)) := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have himg : (Finset.range a).image (S.aperyMin a) =
      (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image (fun p ↦ b * p.1 + c * p.2) := by
    rw [← AddSubmonoid.toFinset_aperySet_eq_image_aperyMin hS ha_mem ha,
      toFinset_aperySet_closure_triple ha hgcd hdvd]
  have hsup_prod :
      (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).sup (fun p ↦ b * p.1 + c * p.2) =
        (Finset.range (a.gcd c)).sup
          (fun x ↦ (Finset.range (a.gcd b)).sup (fun y ↦ b * x + c * y)) := by
    refine le_antisymm (Finset.sup_le fun p hp ↦ ?_)
      (Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ ?_)
    · rw [Finset.mem_product] at hp
      exact le_trans (Finset.le_sup (f := fun y ↦ b * p.1 + c * y) hp.2)
        (Finset.le_sup (f := fun x ↦ (Finset.range (a.gcd b)).sup (fun y ↦ b * x + c * y)) hp.1)
    · let p : ℕ × ℕ := (x, y)
      exact Finset.le_sup (f := fun q : ℕ × ℕ ↦ b * q.1 + c * q.2) (b := p)
        (Finset.mem_product.mpr ⟨hx, hy⟩)
  calc
    (Finset.range a).sup (S.aperyMin a)
      = ((Finset.range a).image (S.aperyMin a)).sup id := by rw [Finset.sup_image]; rfl
    _ = ((Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).image
          (fun p ↦ b * p.1 + c * p.2)).sup id := by rw [himg]
    _ = (Finset.range (a.gcd c) ×ˢ Finset.range (a.gcd b)).sup (fun p ↦ b * p.1 + c * p.2) := by
        rw [Finset.sup_image]; rfl
    _ = (Finset.range (a.gcd c)).sup
          (fun x ↦ (Finset.range (a.gcd b)).sup (fun y ↦ b * x + c * y)) := hsup_prod

/-- Closed form of the maximum Apéry residue minimum modulo `a` of `AddSubmonoid.closure {a, b, c}`
under `0 < a`, `gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`: `lcm(a, b) + lcm(a, c) - b - c`. -/
theorem sup_aperyMin_three_var_eq {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    (Finset.range a).sup ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).aperyMin a) =
      Nat.lcm a b + Nat.lcm a c - b - c := by
  rw [sup_aperyMin_three_var ha hgcd hdvd]
  set r := a.gcd b
  set s := a.gcd c
  have hr_pos : 0 < r := Nat.gcd_pos_of_pos_left b ha
  have hs_pos : 0 < s := Nat.gcd_pos_of_pos_left c ha
  have ⟨_, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  have hsup : (Finset.range s).sup (fun x ↦ (Finset.range r).sup (fun y ↦ b * x + c * y)) =
      b * (s - 1) + c * (r - 1) := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ ?_
      rw [Finset.mem_range] at hx hy
      exact Nat.add_le_add (Nat.mul_le_mul_left b (by omega)) (Nat.mul_le_mul_left c (by omega))
    · have hs_mem : s - 1 ∈ Finset.range s := Finset.mem_range.mpr (by omega)
      have hr_mem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
      exact le_trans (Finset.le_sup (f := fun y ↦ b * (s - 1) + c * y) hr_mem)
        (Finset.le_sup (f := fun x ↦ (Finset.range r).sup (fun y ↦ b * x + c * y)) hs_mem)
  have hbs : b * (s - 1) + b = Nat.lcm a b := by
    rw [← hl1, show b * (s - 1) + b = b * ((s - 1) + 1) by ring, Nat.sub_add_cancel hs_pos]
  have hcr : c * (r - 1) + c = Nat.lcm a c := by
    rw [← hl2, show c * (r - 1) + c = c * ((r - 1) + 1) by ring, Nat.sub_add_cancel hr_pos]
  rw [hsup]
  omega

end ThreeVariableStructure

section Lemma2Formulas

private lemma sum_range_nat_rat (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_rat (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℚ) ^ 2 =
      (n : ℚ) * ((n : ℚ) - 1) * (2 * (n : ℚ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_aperyMin_three_var_rat {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    ∑ i ∈ Finset.range a, ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).aperyMin a i : ℚ) =
      (a : ℚ) * ((Nat.lcm a b : ℚ) + (Nat.lcm a c : ℚ) - b - c) / 2 := by
  have ⟨hrs, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  set r := a.gcd b
  set s := a.gcd c
  have ha_q : (a : ℚ) = (r : ℚ) * (s : ℚ) := by exact_mod_cast hrs.symm
  have hl1_q : (Nat.lcm a b : ℚ) = (b : ℚ) * (s : ℚ) := by exact_mod_cast hl1.symm
  have hl2_q : (Nat.lcm a c : ℚ) = (c : ℚ) * (r : ℚ) := by exact_mod_cast hl2.symm
  rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ (m : ℚ))]
  have hinner :
      ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ) =
        (r : ℚ) * (b : ℚ) * ∑ x ∈ Finset.range s, (x : ℚ) +
          (s : ℚ) * (c : ℚ) * ∑ y ∈ Finset.range r, (y : ℚ) := by
    calc
      ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ)
        = ∑ x ∈ Finset.range s,
            (∑ _y ∈ Finset.range r, (b : ℚ) * (x : ℚ) +
              ∑ y ∈ Finset.range r, (c : ℚ) * (y : ℚ)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          push_cast
          ring
      _ = (∑ x ∈ Finset.range s, (r : ℚ) * (b : ℚ) * (x : ℚ)) +
            ∑ _x ∈ Finset.range s, (c : ℚ) * ∑ y ∈ Finset.range r, (y : ℚ) := by
          rw [Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
          · refine Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (r : ℚ) * (b : ℚ) * ∑ x ∈ Finset.range s, (x : ℚ) +
            (s : ℚ) * (c : ℚ) * ∑ y ∈ Finset.range r, (y : ℚ) := by
          rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  rw [hinner, sum_range_nat_rat s, sum_range_nat_rat r, ha_q, hl1_q, hl2_q]
  ring

/-- **Frobenius number of three variables under `a ∣ lcm(b, c)`**: for `0 < a`,
`gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`,
`g(a, b, c) = lcm(a, b) + lcm(a, c) - (a + b + c)`. -/
theorem lem2_frobenius {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).numericalFrobenius =
      (Nat.lcm a b : ℤ) + (Nat.lcm a c : ℤ) - ((a : ℤ) + (b : ℤ) + (c : ℤ)) := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have hr_pos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b ha
  have hs_pos : 0 < a.gcd c := Nat.gcd_pos_of_pos_left c ha
  have ⟨_, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  have hble : b ≤ Nat.lcm a b := by
    rw [← hl1]
    exact Nat.le_mul_of_pos_right b hs_pos
  have hcle : c ≤ Nat.lcm a c := by
    rw [← hl2]
    exact Nat.le_mul_of_pos_right c hr_pos
  rw [AddSubmonoid.numericalFrobenius_eq_sup_aperyMin hS ha_mem ha,
    sup_aperyMin_three_var_eq ha hgcd hdvd]
  omega

/-- **Genus (Sylvester number) of three variables under `a ∣ lcm(b, c)`**: for `0 < a`,
`gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`,
`n(a, b, c) = (lcm(a, b) + lcm(a, c) - (a + b + c) + 1) / 2`. -/
theorem lem2_genus {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).numericalGenus : ℚ) =
      ((Nat.lcm a b : ℚ) + (Nat.lcm a c : ℚ) - ((a : ℚ) + (b : ℚ) + (c : ℚ)) + 1) / 2 := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  rw [AddSubmonoid.numericalGenus_eq_sum_aperyMin hS ha_mem ha,
    sum_aperyMin_three_var_rat ha hgcd hdvd]
  field_simp [ha0]
  ring

/-- **Linear Sylvester sum of three variables under `a ∣ lcm(b, c)`**: for `0 < a`,
`gcd(a, b, c) = 1`, and `a ∣ lcm(b, c)`, `s(a, b, c)` equals
`(a^2 + b^2 + c^2 + 3(abc + ab + bc + ca) - 3(a + b + c)(l₁ + l₂) + 2(l₁^2 + l₂^2) - 1) / 12`. -/
theorem lem2_sylvester_sum {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) :
    ((AddSubmonoid.closure ({a, b, c} : Set ℕ)).gapPowerSum 1 : ℚ) =
      ((a : ℚ) ^ 2 + (b : ℚ) ^ 2 + (c : ℚ) ^ 2 +
          3 * ((a : ℚ) * b * c + a * b + b * c + c * a) -
          3 * ((a : ℚ) + b + c) * ((Nat.lcm a b : ℚ) + Nat.lcm a c) +
          2 * ((Nat.lcm a b : ℚ) ^ 2 + (Nat.lcm a c : ℚ) ^ 2) - 1) / 12 := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have ⟨hrs, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  set r := a.gcd b
  set s := a.gcd c
  have ha_q : (a : ℚ) = (r : ℚ) * (s : ℚ) := by exact_mod_cast hrs.symm
  have hl1_q : (Nat.lcm a b : ℚ) = (b : ℚ) * (s : ℚ) := by exact_mod_cast hl1.symm
  have hl2_q : (Nat.lcm a c : ℚ) = (c : ℚ) * (r : ℚ) := by exact_mod_cast hl2.symm
  have hsum2 : ∑ i ∈ Finset.range a, (S.aperyMin a i : ℚ) ^ 2 =
      (r : ℚ) * (b : ℚ) ^ 2 * ((s : ℚ) * ((s : ℚ) - 1) * (2 * (s : ℚ) - 1) / 6) +
        2 * (b : ℚ) * (c : ℚ) * ((s : ℚ) * ((s : ℚ) - 1) / 2) *
          ((r : ℚ) * ((r : ℚ) - 1) / 2) +
        (s : ℚ) * (c : ℚ) ^ 2 * ((r : ℚ) * ((r : ℚ) - 1) * (2 * (r : ℚ) - 1) / 6) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ (m : ℚ) ^ 2)]
    have hxy :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ) ^ 2 =
          (r : ℚ) * (b : ℚ) ^ 2 * ∑ x ∈ Finset.range s, (x : ℚ) ^ 2 +
            2 * (b : ℚ) * (c : ℚ) *
              (∑ x ∈ Finset.range s, (x : ℚ)) * (∑ y ∈ Finset.range r, (y : ℚ)) +
            (s : ℚ) * (c : ℚ) ^ 2 * ∑ y ∈ Finset.range r, (y : ℚ) ^ 2 := by
      have hinner : ∀ x : ℕ,
          ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ) ^ 2 =
            (r : ℚ) * (b : ℚ) ^ 2 * (x : ℚ) ^ 2 +
              2 * (b : ℚ) * (c : ℚ) * (x : ℚ) * (∑ y ∈ Finset.range r, (y : ℚ)) +
              (c : ℚ) ^ 2 * ∑ y ∈ Finset.range r, (y : ℚ) ^ 2 := fun x ↦ by
        calc
          ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ) ^ 2
            = ∑ y ∈ Finset.range r, ((b : ℚ) ^ 2 * (x : ℚ) ^ 2 +
                2 * (b : ℚ) * (c : ℚ) * (x : ℚ) * (y : ℚ) + (c : ℚ) ^ 2 * (y : ℚ) ^ 2) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              push_cast
              ring
          _ = (∑ _y ∈ Finset.range r, (b : ℚ) ^ 2 * (x : ℚ) ^ 2) +
                (∑ y ∈ Finset.range r, (2 * (b : ℚ) * (c : ℚ) * (x : ℚ)) * (y : ℚ)) +
                ∑ y ∈ Finset.range r, (c : ℚ) ^ 2 * (y : ℚ) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          _ = (r : ℚ) * (b : ℚ) ^ 2 * (x : ℚ) ^ 2 +
                2 * (b : ℚ) * (c : ℚ) * (x : ℚ) * (∑ y ∈ Finset.range r, (y : ℚ)) +
                (c : ℚ) ^ 2 * ∑ y ∈ Finset.range r, (y : ℚ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
                ← Finset.mul_sum]
              ring
      calc
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : ℚ) ^ 2
          = (∑ x ∈ Finset.range s, ((r : ℚ) * (b : ℚ) ^ 2) * (x : ℚ) ^ 2) +
              (∑ x ∈ Finset.range s,
                (x : ℚ) * (2 * (b : ℚ) * (c : ℚ) * ∑ y ∈ Finset.range r, (y : ℚ))) +
              ∑ _x ∈ Finset.range s, (c : ℚ) ^ 2 * ∑ y ∈ Finset.range r, (y : ℚ) ^ 2 := by
            simp_rw [hinner, Finset.sum_add_distrib]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = (r : ℚ) * (b : ℚ) ^ 2 * ∑ x ∈ Finset.range s, (x : ℚ) ^ 2 +
              2 * (b : ℚ) * (c : ℚ) *
                (∑ x ∈ Finset.range s, (x : ℚ)) * (∑ y ∈ Finset.range r, (y : ℚ)) +
              (s : ℚ) * (c : ℚ) ^ 2 * ∑ y ∈ Finset.range r, (y : ℚ) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
            ring
    rw [hxy, sum_range_sq_rat s, sum_range_sq_rat r, sum_range_nat_rat s, sum_range_nat_rat r]
  rw [AddSubmonoid.gapPowerSum_one_eq_sum_aperyMin hS ha_mem ha,
    sum_aperyMin_three_var_rat ha hgcd hdvd, hsum2, ha_q, hl1_q, hl2_q]
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left b ha).ne'
  have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left c ha).ne'
  field_simp [hr0, hs0]
  ring

end Lemma2Formulas

section WeightedThreeVariables

private lemma sum_range_geom_eq {K : Type*} [Field K] (n : ℕ) {x : K} (hx : x ≠ 1) :
    ∑ k ∈ Finset.range n, x ^ k = (x ^ n - 1) / (x - 1) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h := geom_sum_mul x n
  field_simp [hx1]
  linear_combination h

private lemma sum_range_mul_geom_eq {K : Type*} [Field K] (n : ℕ) {x : K} (hx : x ≠ 1) :
    ∑ k ∈ Finset.range n, (k : K) * x ^ k =
      (((n : K) - 1) * x ^ (n + 1) - (n : K) * x ^ n + x) / (x - 1) ^ 2 := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  have h : (x - 1) ^ 2 * ∑ k ∈ Finset.range n, (k : K) * x ^ k =
      ((n : K) - 1) * x ^ (n + 1) - (n : K) * x ^ n + x := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  field_simp [hx1]
  linear_combination h

private lemma sum_range_natCast_field {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : K) = (n : K) * ((n : K) - 1) / 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hsum : (2 : K) * ∑ k ∈ Finset.range n, (k : K) = (n : K) * ((n : K) - 1) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  field_simp [h2]
  linear_combination hsum

/-- **Three-variable weighted Sylvester sum (generic root regime)**: for `0 < a`,
`gcd(a, b, c) = 1`, `a ∣ lcm(b, c)`, and any `lam : K` satisfying `lam^a ≠ 1`, `lam^b ≠ 1`, and
`lam^c ≠ 1` (forcing `0 < b, 0 < c`), gives the closed form for `G_1(⟨a, b, c⟩; lam)`. -/
theorem th3 {K : Type*} [Field K] {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) {lam : K}
    (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) (hlamc : lam ^ c ≠ 1) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).gapWeightedPowerSum 1 lam =
      ((Nat.lcm a b : K) * (lam ^ Nat.lcm a c - 1) +
          (Nat.lcm a c : K) * (lam ^ Nat.lcm a b - 1) +
          ((Nat.lcm a b : K) + Nat.lcm a c - a - b - c) *
            (lam ^ Nat.lcm a b - 1) * (lam ^ Nat.lcm a c - 1)) /
        ((lam ^ a - 1) * (lam ^ b - 1) * (lam ^ c - 1)) -
      ((lam ^ Nat.lcm a b - 1) * (lam ^ Nat.lcm a c - 1) /
        ((lam ^ a - 1) * (lam ^ b - 1) * (lam ^ c - 1))) *
        ((a : K) / (lam ^ a - 1) + (b : K) / (lam ^ b - 1) + (c : K) / (lam ^ c - 1)) +
      lam / (lam - 1) ^ 2 := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have ⟨_, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlama_sub : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hlamb_sub : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  have hlamc_sub : lam ^ c - 1 ≠ 0 := sub_ne_zero.mpr hlamc
  set r := a.gcd b
  set s := a.gcd c
  have hpow_l1 : (lam ^ b) ^ s = lam ^ Nat.lcm a b := by rw [← pow_mul, hl1]
  have hpow_l2 : (lam ^ c) ^ r = lam ^ Nat.lcm a c := by rw [← pow_mul, hl2]
  have hpow_b1 : (lam ^ b) ^ (s + 1) = lam ^ Nat.lcm a b * lam ^ b := by
    rw [pow_succ, hpow_l1]
  have hpow_c1 : (lam ^ c) ^ (r + 1) = lam ^ Nat.lcm a c * lam ^ c := by
    rw [pow_succ, hpow_l2]
  have hsum_const :
      ∑ i ∈ Finset.range a, lam ^ (S.aperyMin a i) =
        ((lam ^ Nat.lcm a b - 1) / (lam ^ b - 1)) *
          ((lam ^ Nat.lcm a c - 1) / (lam ^ c - 1)) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ lam ^ m)]
    have hsplit :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, lam ^ (b * x + c * y) =
          (∑ x ∈ Finset.range s, (lam ^ b) ^ x) * (∑ y ∈ Finset.range r, (lam ^ c) ^ y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [pow_add, pow_mul, pow_mul]
    rw [hsplit, sum_range_geom_eq s hlamb, sum_range_geom_eq r hlamc, hpow_l1, hpow_l2]
  have hsum_lin :
      ∑ i ∈ Finset.range a, (S.aperyMin a i : K) * lam ^ (S.aperyMin a i) =
        (b : K) * ((((s : K) - 1) * (lam ^ Nat.lcm a b * lam ^ b) -
            (s : K) * lam ^ Nat.lcm a b + lam ^ b) / (lam ^ b - 1) ^ 2) *
            ((lam ^ Nat.lcm a c - 1) / (lam ^ c - 1)) +
          (c : K) * ((lam ^ Nat.lcm a b - 1) / (lam ^ b - 1)) *
            ((((r : K) - 1) * (lam ^ Nat.lcm a c * lam ^ c) -
              (r : K) * lam ^ Nat.lcm a c + lam ^ c) / (lam ^ c - 1) ^ 2) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ (m : K) * lam ^ m)]
    have hinner : ∀ x : ℕ,
        ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          ((b : K) * ((x : K) * (lam ^ b) ^ x)) * (∑ y ∈ Finset.range r, (lam ^ c) ^ y) +
            ((c : K) * (lam ^ b) ^ x) * (∑ y ∈ Finset.range r, (y : K) * (lam ^ c) ^ y) :=
      fun x ↦ by
        calc
          ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
            = ∑ y ∈ Finset.range r,
                (((b : K) * ((x : K) * (lam ^ b) ^ x)) * (lam ^ c) ^ y +
                  ((c : K) * (lam ^ b) ^ x) * ((y : K) * (lam ^ c) ^ y)) := by
              refine Finset.sum_congr rfl fun y _ ↦ ?_
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_add, pow_mul, pow_mul]
              ring
          _ = ((b : K) * ((x : K) * (lam ^ b) ^ x)) * (∑ y ∈ Finset.range r, (lam ^ c) ^ y) +
                ((c : K) * (lam ^ b) ^ x) * (∑ y ∈ Finset.range r, (y : K) * (lam ^ c) ^ y) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsplit :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          (b : K) * (∑ x ∈ Finset.range s, (x : K) * (lam ^ b) ^ x) *
              (∑ y ∈ Finset.range r, (lam ^ c) ^ y) +
            (c : K) * (∑ x ∈ Finset.range s, (lam ^ b) ^ x) *
              (∑ y ∈ Finset.range r, (y : K) * (lam ^ c) ^ y) := by
      calc
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
          = (∑ x ∈ Finset.range s,
              ((b : K) * ((x : K) * (lam ^ b) ^ x)) * (∑ y ∈ Finset.range r, (lam ^ c) ^ y)) +
              ∑ x ∈ Finset.range s,
                ((c : K) * (lam ^ b) ^ x) * (∑ y ∈ Finset.range r, (y : K) * (lam ^ c) ^ y) := by
            simp_rw [hinner, Finset.sum_add_distrib]
        _ = (b : K) * (∑ x ∈ Finset.range s, (x : K) * (lam ^ b) ^ x) *
              (∑ y ∈ Finset.range r, (lam ^ c) ^ y) +
            (c : K) * (∑ x ∈ Finset.range s, (lam ^ b) ^ x) *
              (∑ y ∈ Finset.range r, (y : K) * (lam ^ c) ^ y) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit, sum_range_geom_eq s hlamb, sum_range_geom_eq r hlamc,
      sum_range_mul_geom_eq s hlamb, sum_range_mul_geom_eq r hlamc,
      hpow_l1, hpow_l2, hpow_b1, hpow_c1]
  have h1 := gapWeightedPowerSum_one_of_isNumericalSemigroup hS ha_mem ha hlama
  rw [h1, hsum_lin, hsum_const]
  have hl1_k : (Nat.lcm a b : K) = (b : K) * (s : K) := by rw [← hl1, Nat.cast_mul]
  have hl2_k : (Nat.lcm a c : K) = (c : K) * (r : K) := by rw [← hl2, Nat.cast_mul]
  rw [hl1_k, hl2_k]
  field_simp [hlam_sub, hlama_sub, hlamb_sub, hlamc_sub]
  ring

/-- **Three-variable weighted Sylvester sum (`lam^c = 1` case)**: in characteristic zero, for
`0 < a`, `0 < c`, `gcd(a, b, c) = 1`, `a ∣ lcm(b, c)`, and any `lam : K` satisfying
`lam^a ≠ 1`, `lam^b ≠ 1` (forcing `0 < b`), and `lam^c = 1`, gives the closed form for
`G_1(⟨a, b, c⟩; lam)`. -/
theorem th4 {K : Type*} [Field K] [CharZero K] {a b c : ℕ} (ha : 0 < a)
    (hc : 0 < c) (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c)
    {lam : K} (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b ≠ 1) (hlamc : lam ^ c = 1) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).gapWeightedPowerSum 1 lam =
      ((Nat.lcm a c : K) * (lam ^ Nat.lcm a b - 1) /
        ((c : K) * (lam ^ a - 1) * (lam ^ b - 1))) *
        ((Nat.lcm a b : K) + (Nat.lcm a c : K) / 2 - a - b - (c : K) / 2 -
          (a : K) / (lam ^ a - 1) - (b : K) / (lam ^ b - 1)) +
      ((Nat.lcm a b : K) * (Nat.lcm a c : K)) /
        ((c : K) * (lam ^ a - 1) * (lam ^ b - 1)) +
      lam / (lam - 1) ^ 2 := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have ⟨_, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlama_sub : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have hlamb_sub : lam ^ b - 1 ≠ 0 := sub_ne_zero.mpr hlamb
  have hc0 : (c : K) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  set r := a.gcd b
  set s := a.gcd c
  have hpow_l1 : (lam ^ b) ^ s = lam ^ Nat.lcm a b := by rw [← pow_mul, hl1]
  have hpow_b1 : (lam ^ b) ^ (s + 1) = lam ^ Nat.lcm a b * lam ^ b := by
    rw [pow_succ, hpow_l1]
  have hpow_cy : ∀ y : ℕ, (lam ^ c) ^ y = 1 := fun y ↦ by rw [hlamc, one_pow]
  have hsum_const :
      ∑ i ∈ Finset.range a, lam ^ (S.aperyMin a i) =
        ((lam ^ Nat.lcm a b - 1) / (lam ^ b - 1)) * (r : K) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ lam ^ m)]
    have hsplit :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, lam ^ (b * x + c * y) =
          (∑ x ∈ Finset.range s, (lam ^ b) ^ x) * (r : K) := by
      calc
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, lam ^ (b * x + c * y)
          = ∑ x ∈ Finset.range s, ∑ _y ∈ Finset.range r, (lam ^ b) ^ x := by
            refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
            rw [pow_add, pow_mul, pow_mul, hpow_cy, mul_one]
        _ = ∑ x ∈ Finset.range s, (lam ^ b) ^ x * (r : K) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
        _ = (∑ x ∈ Finset.range s, (lam ^ b) ^ x) * (r : K) := (Finset.sum_mul _ _ _).symm
    rw [hsplit, sum_range_geom_eq s hlamb, hpow_l1]
  have hsum_lin :
      ∑ i ∈ Finset.range a, (S.aperyMin a i : K) * lam ^ (S.aperyMin a i) =
        (b : K) * (r : K) * ((((s : K) - 1) * (lam ^ Nat.lcm a b * lam ^ b) -
            (s : K) * lam ^ Nat.lcm a b + lam ^ b) / (lam ^ b - 1) ^ 2) +
          (c : K) * ((lam ^ Nat.lcm a b - 1) / (lam ^ b - 1)) *
            ((r : K) * ((r : K) - 1) / 2) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ (m : K) * lam ^ m)]
    have hinner : ∀ x : ℕ,
        ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          (b : K) * (r : K) * ((x : K) * (lam ^ b) ^ x) +
            ((c : K) * (lam ^ b) ^ x) * ∑ y ∈ Finset.range r, (y : K) := fun x ↦ by
      calc
        ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
          = ∑ y ∈ Finset.range r,
              ((b : K) * ((x : K) * (lam ^ b) ^ x) + ((c : K) * (lam ^ b) ^ x) * (y : K)) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_add, pow_mul, pow_mul, hpow_cy,
              mul_one]
            ring
        _ = (∑ _y ∈ Finset.range r, (b : K) * ((x : K) * (lam ^ b) ^ x)) +
              ∑ y ∈ Finset.range r, ((c : K) * (lam ^ b) ^ x) * (y : K) :=
            Finset.sum_add_distrib
        _ = (b : K) * (r : K) * ((x : K) * (lam ^ b) ^ x) +
              ((c : K) * (lam ^ b) ^ x) * ∑ y ∈ Finset.range r, (y : K) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hsplit :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          (b : K) * (r : K) * (∑ x ∈ Finset.range s, (x : K) * (lam ^ b) ^ x) +
            (c : K) * (∑ x ∈ Finset.range s, (lam ^ b) ^ x) * (∑ y ∈ Finset.range r, (y : K)) := by
      calc
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
          = (∑ x ∈ Finset.range s, ((b : K) * (r : K)) * ((x : K) * (lam ^ b) ^ x)) +
              ∑ x ∈ Finset.range s,
                (c : K) * (lam ^ b) ^ x * (∑ y ∈ Finset.range r, (y : K)) := by
            simp_rw [hinner, Finset.sum_add_distrib]
        _ = (b : K) * (r : K) * (∑ x ∈ Finset.range s, (x : K) * (lam ^ b) ^ x) +
              (c : K) * (∑ x ∈ Finset.range s, (lam ^ b) ^ x) *
                (∑ y ∈ Finset.range r, (y : K)) := by
            rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hsplit, sum_range_geom_eq s hlamb, sum_range_mul_geom_eq s hlamb,
      sum_range_natCast_field r, hpow_l1, hpow_b1]
  have h1 := gapWeightedPowerSum_one_of_isNumericalSemigroup hS ha_mem ha hlama
  rw [h1, hsum_lin, hsum_const]
  have hl1_k : (Nat.lcm a b : K) = (b : K) * (s : K) := by rw [← hl1, Nat.cast_mul]
  have hl2_k : (Nat.lcm a c : K) = (c : K) * (r : K) := by rw [← hl2, Nat.cast_mul]
  rw [hl1_k, hl2_k]
  field_simp [h2, hc0, hlam_sub, hlama_sub, hlamb_sub]
  ring

/-- Symmetric variant of `th4` when `lam^b = 1` and `lam^c ≠ 1`. -/
theorem th4_pow_b_eq_one {K : Type*} [Field K] [CharZero K] {a b c : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1)
    (hdvd : a ∣ Nat.lcm b c) {lam : K} (hlama : lam ^ a ≠ 1)
    (hlamb : lam ^ b = 1) (hlamc : lam ^ c ≠ 1) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).gapWeightedPowerSum 1 lam =
      ((Nat.lcm a b : K) * (lam ^ Nat.lcm a c - 1) /
        ((b : K) * (lam ^ a - 1) * (lam ^ c - 1))) *
        ((Nat.lcm a c : K) + (Nat.lcm a b : K) / 2 - a - c - (b : K) / 2 -
          (a : K) / (lam ^ a - 1) - (c : K) / (lam ^ c - 1)) +
      ((Nat.lcm a c : K) * (Nat.lcm a b : K)) /
        ((b : K) * (lam ^ a - 1) * (lam ^ c - 1)) +
      lam / (lam - 1) ^ 2 := by
  have hset : ({a, b, c} : Set ℕ) = ({a, c, b} : Set ℕ) := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hset]
  rw [hset] at hgcd
  rw [Nat.lcm_comm b c] at hdvd
  exact th4 ha hb hgcd hdvd hlama hlamc hlamb

end WeightedThreeVariables

section ErratumAndMissingCase

/-- Explicit counterexample `(a, b, c, lam) = (15, 6, 10, -1)` disproving the Section 4 claim that
`gcd(a, b, c) = 1` and `a ∣ lcm(b, c)` make `lam^a ≠ 1 ∧ lam^b = 1 ∧ lam^c = 1` impossible. -/
theorem exists_pow_ne_one_pow_b_eq_one_pow_c_eq_one :
    ∃ (a b c : ℕ) (lam : ℚ),
      0 < a ∧ 0 < b ∧ 0 < c ∧
        Nat.setGcd ({a, b, c} : Set ℕ) = 1 ∧ a ∣ Nat.lcm b c ∧
        lam ≠ 0 ∧ lam ^ a ≠ 1 ∧ lam ^ b = 1 ∧ lam ^ c = 1 := by
  refine ⟨15, 6, 10, -1, by decide, by decide, by decide, ?_, by decide,
    by norm_num, by norm_num, by norm_num, by norm_num⟩
  apply Nat.dvd_one.mp
  have h15 : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ 15 := Nat.setGcd_dvd_of_mem (by simp)
  have h6 : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ 6 := Nat.setGcd_dvd_of_mem (by simp)
  have h10 : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ 10 := Nat.setGcd_dvd_of_mem (by simp)
  have h2 : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ Nat.gcd 6 10 := Nat.dvd_gcd h6 h10
  have h2' : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ 2 := by
    simpa [show Nat.gcd 6 10 = 2 by decide] using h2
  have h1 : Nat.setGcd ({15, 6, 10} : Set ℕ) ∣ Nat.gcd 15 2 := Nat.dvd_gcd h15 h2'
  simpa [show Nat.gcd 15 2 = 1 by decide] using h1

/-- The triple `(15, 6, 10)` is minimally generated: none of `15, 6, 10` is generated by the
other two. -/
theorem minimal_generators_15_6_10 :
    15 ∉ AddSubmonoid.closure ({6, 10} : Set ℕ) ∧
      6 ∉ AddSubmonoid.closure ({15, 10} : Set ℕ) ∧
      10 ∉ AddSubmonoid.closure ({15, 6} : Set ℕ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [AddSubmonoid.mem_closure_pair] at h
    rcases h with ⟨x, y, hxy⟩
    dsimp only [smul_eq_mul] at hxy
    omega
  · intro h
    rw [AddSubmonoid.mem_closure_pair] at h
    rcases h with ⟨x, y, hxy⟩
    dsimp only [smul_eq_mul] at hxy
    omega
  · intro h
    rw [AddSubmonoid.mem_closure_pair] at h
    rcases h with ⟨x, y, hxy⟩
    dsimp only [smul_eq_mul] at hxy
    omega

/-- **Missing three-variable weighted Sylvester sum (`lam^b = lam^c = 1` case)**: in characteristic
zero, for `0 < a`, `gcd(a, b, c) = 1`, `a ∣ lcm(b, c)`, and any `lam : K` satisfying `lam^a ≠ 1`,
`lam^b = 1`, and `lam^c = 1`, gives the closed form
`a * (l₁ + l₂ - b - c) / (2 * (lam^a - 1)) - a^2 * lam^a / (lam^a - 1)^2 +`
`lam / (lam - 1)^2`. -/
theorem weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one
    {K : Type*} [Field K] [CharZero K] {a b c : ℕ} (ha : 0 < a)
    (hgcd : Nat.setGcd ({a, b, c} : Set ℕ) = 1) (hdvd : a ∣ Nat.lcm b c) {lam : K}
    (hlama : lam ^ a ≠ 1) (hlamb : lam ^ b = 1) (hlamc : lam ^ c = 1) :
    (AddSubmonoid.closure ({a, b, c} : Set ℕ)).gapWeightedPowerSum 1 lam =
      (a : K) * ((Nat.lcm a b : K) + (Nat.lcm a c : K) - b - c) / (2 * (lam ^ a - 1)) -
        (a : K) ^ 2 * lam ^ a / (lam ^ a - 1) ^ 2 + lam / (lam - 1) ^ 2 := by
  set S := AddSubmonoid.closure ({a, b, c} : Set ℕ)
  have hS : S.IsNumericalSemigroup := isNumericalSemigroup_closure_triple hgcd
  have ha_mem : a ∈ S := AddSubmonoid.subset_closure (by simp)
  have ⟨hrs, hl1, hl2⟩ := gcd_mul_gcd_eq_of_dvd_lcm ha hgcd hdvd
  have hlam1 : lam ≠ 1 := fun h ↦ hlama (by rw [h, one_pow])
  have hlam_sub : lam - 1 ≠ 0 := sub_ne_zero.mpr hlam1
  have hlama_sub : lam ^ a - 1 ≠ 0 := sub_ne_zero.mpr hlama
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  set r := a.gcd b
  set s := a.gcd c
  have hpow_bx : ∀ x : ℕ, (lam ^ b) ^ x = 1 := fun x ↦ by rw [hlamb, one_pow]
  have hpow_cy : ∀ y : ℕ, (lam ^ c) ^ y = 1 := fun y ↦ by rw [hlamc, one_pow]
  have hsum_const : ∑ i ∈ Finset.range a, lam ^ (S.aperyMin a i) = (a : K) := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ lam ^ m)]
    calc
      ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r, lam ^ (b * x + c * y)
        = ∑ _x ∈ Finset.range s, ∑ _y ∈ Finset.range r, (1 : K) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [pow_add, pow_mul, pow_mul, hpow_bx, hpow_cy, mul_one]
      _ = (s : K) * (r : K) := by simp
      _ = (a : K) := by exact_mod_cast (mul_comm s r).trans hrs
  have hsum_lin :
      ∑ i ∈ Finset.range a, (S.aperyMin a i : K) * lam ^ (S.aperyMin a i) =
        (a : K) * ((Nat.lcm a b : K) + (Nat.lcm a c : K) - b - c) / 2 := by
    rw [sum_aperyMin_three_var ha hgcd hdvd (fun m ↦ (m : K) * lam ^ m)]
    have hinner : ∀ x : ℕ,
        ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          (r : K) * (b : K) * (x : K) + (c : K) * ∑ y ∈ Finset.range r, (y : K) := fun x ↦ by
      calc
        ∑ y ∈ Finset.range r, ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
          = ∑ y ∈ Finset.range r, ((b : K) * (x : K) + (c : K) * (y : K)) := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, pow_add, pow_mul, pow_mul, hpow_bx,
              hpow_cy, mul_one, mul_one]
        _ = (∑ _y ∈ Finset.range r, (b : K) * (x : K)) +
              ∑ y ∈ Finset.range r, (c : K) * (y : K) := Finset.sum_add_distrib
        _ = (r : K) * (b : K) * (x : K) + (c : K) * ∑ y ∈ Finset.range r, (y : K) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have hsplit :
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y) =
          (r : K) * (b : K) * ∑ x ∈ Finset.range s, (x : K) +
            (s : K) * (c : K) * ∑ y ∈ Finset.range r, (y : K) := by
      calc
        ∑ x ∈ Finset.range s, ∑ y ∈ Finset.range r,
            ((b * x + c * y : ℕ) : K) * lam ^ (b * x + c * y)
          = (∑ x ∈ Finset.range s, ((r : K) * (b : K)) * (x : K)) +
              ∑ _x ∈ Finset.range s, (c : K) * ∑ y ∈ Finset.range r, (y : K) := by
            simp_rw [hinner, Finset.sum_add_distrib]
        _ = (r : K) * (b : K) * ∑ x ∈ Finset.range s, (x : K) +
              (s : K) * (c : K) * ∑ y ∈ Finset.range r, (y : K) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
    rw [hsplit, sum_range_natCast_field s, sum_range_natCast_field r]
    have ha_k : (r : K) * (s : K) = (a : K) := by rw [← hrs, Nat.cast_mul]
    have hl1_k : (b : K) * (s : K) = (Nat.lcm a b : K) := by rw [← hl1, Nat.cast_mul]
    have hl2_k : (c : K) * (r : K) = (Nat.lcm a c : K) := by rw [← hl2, Nat.cast_mul]
    rw [← ha_k, ← hl1_k, ← hl2_k]
    ring
  have h1 := gapWeightedPowerSum_one_of_isNumericalSemigroup hS ha_mem ha hlama
  rw [h1, hsum_lin, hsum_const]
  field_simp [h2, hlam_sub, hlama_sub]

end ErratumAndMissingCase

section Witnesses

private lemma setGcd_triple_dvd_one {a b c : ℕ} (hdvd : (a.gcd b).gcd c = 1) :
    Nat.setGcd ({a, b, c} : Set ℕ) = 1 := by
  apply Nat.dvd_one.mp
  rw [← hdvd]
  refine Nat.dvd_gcd (Nat.dvd_gcd ?_ ?_) ?_
  · exact Nat.setGcd_dvd_of_mem (by simp)
  · exact Nat.setGcd_dvd_of_mem (by simp)
  · exact Nat.setGcd_dvd_of_mem (by simp)

private def isTripleComb (a b c n : ℕ) : Bool :=
  (List.range (n / a + 1)).any fun u ↦
    (List.range (n / b + 1)).any fun v ↦
      (List.range (n / c + 1)).any fun w ↦
        decide (n = u * a + v * b + w * c)

private lemma mem_closure_triple_iff_isTripleComb {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (n : ℕ) :
    n ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) ↔ isTripleComb a b c n = true := by
  rw [mem_closure_triple]
  simp only [isTripleComb, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨u, v, w, rfl⟩
    have hua : u ≤ (u * a + v * b + w * c) / a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    have hvb : v ≤ (u * a + v * b + w * c) / b := (Nat.le_div_iff_mul_le hb).mpr (by omega)
    have hwc : w ≤ (u * a + v * b + w * c) / c := (Nat.le_div_iff_mul_le hc).mpr (by omega)
    exact ⟨u, by omega, v, by omega, w, by omega, rfl⟩
  · rintro ⟨u, _, v, _, w, _, h⟩
    exact ⟨u, v, w, h⟩

private lemma finite_numericalGaps_toFinset_eq_of_list {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hS : (AddSubmonoid.closure ({a, b, c} : Set ℕ)).IsNumericalSemigroup)
    {F : ℕ} (hF : (AddSubmonoid.closure ({a, b, c} : Set ℕ)).numericalFrobenius = F)
    {L : List ℕ} (hL : (List.range (F + 1)).filter (fun n ↦ !isTripleComb a b c n) = L) :
    hS.finite_numericalGaps.toFinset = L.toFinset := by
  ext n
  rw [Set.Finite.mem_toFinset, AddSubmonoid.mem_numericalGaps, ← hL, List.mem_toFinset,
    List.mem_filter, List.mem_range]
  by_cases hn : n ≤ F
  · rw [mem_closure_triple_iff_isTripleComb ha hb hc]
    cases hb' : isTripleComb a b c n with
    | true => simp [hn]
    | false => simp [Nat.lt_succ_of_le hn]
  · have hmem : n ∈ AddSubmonoid.closure ({a, b, c} : Set ℕ) :=
      AddSubmonoid.mem_of_numericalFrobenius_lt hS (by omega)
    simp [hmem, show ¬ n < F + 1 by omega]

/-- Joint non-vacuity witness on `(6, 9, 10)` (`lcm(6, 9) = 18`, `lcm(6, 10) = 30`,
`NR = {1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23}`): verifies `lem2_frobenius` (`23`),
`lem2_genus` (`12`), `lem2_sylvester_sum` (`108`), and `th3` at `lam = 2` (`195527810`). -/
example :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).numericalFrobenius = 23 ∧
      ((AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).numericalGenus : ℚ) = 12 ∧
      ((AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapPowerSum 1 : ℚ) = 108 ∧
      (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (2 : ℚ) = 195527810 ∧
      (isNumericalSemigroup_closure_triple
        (setGcd_triple_dvd_one (a := 6) (b := 9) (c := 10)
          (by decide))).finite_numericalGaps.toFinset =
        ([1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23] : List ℕ).toFinset ∧
      ∑ g ∈ ([1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23] : List ℕ).toFinset,
          (2 : ℚ) ^ g * (g : ℚ) ^ 1 = 195527810 := by
  have hgcd : Nat.setGcd ({6, 9, 10} : Set ℕ) = 1 := setGcd_triple_dvd_one (by decide)
  have hS : (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_triple hgcd
  have hfrob : (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).numericalFrobenius = 23 := by
    rw [lem2_frobenius (by decide) hgcd (by decide)]
    decide
  have hgen : ((AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).numericalGenus : ℚ) = 12 := by
    rw [lem2_genus (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 6 9 = 18 by decide, show Nat.lcm 6 10 = 30 by decide]
  have hsyl : ((AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapPowerSum 1 : ℚ) = 108 := by
    rw [lem2_sylvester_sum (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 6 9 = 18 by decide, show Nat.lcm 6 10 = 30 by decide]
  have hth3 := th3 (K := ℚ) (a := 6) (b := 9) (c := 10)
    (by decide) hgcd (by decide) (lam := (2 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [show Nat.lcm 6 9 = 18 by decide, show Nat.lcm 6 10 = 30 by decide] at hth3
  have hg : hS.finite_numericalGaps.toFinset =
      ([1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23] : List ℕ).toFinset :=
    finite_numericalGaps_toFinset_eq_of_list (by decide) (by decide) (by decide) hS hfrob
      (by decide)
  have hdirect :
      ∑ g ∈ ([1, 2, 3, 4, 5, 7, 8, 11, 13, 14, 17, 23] : List ℕ).toFinset,
          (2 : ℚ) ^ g * (g : ℚ) ^ 1 = 195527810 := by
    norm_num [List.toFinset_cons]
  exact ⟨hfrob, hgen, hsyl, hth3, hg, hdirect⟩

/-- Joint non-vacuity witness on `(5, 15, 6)` (`lcm(5, 15) = 15`, `lcm(5, 6) = 30`,
`NR = {1, 2, 3, 4, 7, 8, 9, 13, 14, 19}`): verifies `lem2_frobenius` (`19`), `lem2_genus` (`10`),
`lem2_sylvester_sum` (`80`), and `th4` at `lam = -1` (`-24`). -/
example :
    (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).numericalFrobenius = 19 ∧
      ((AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).numericalGenus : ℚ) = 10 ∧
      ((AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).gapPowerSum 1 : ℚ) = 80 ∧
      (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -24 ∧
      (isNumericalSemigroup_closure_triple
        (setGcd_triple_dvd_one (a := 5) (b := 15) (c := 6)
          (by decide))).finite_numericalGaps.toFinset =
        ([1, 2, 3, 4, 7, 8, 9, 13, 14, 19] : List ℕ).toFinset ∧
      ∑ g ∈ ([1, 2, 3, 4, 7, 8, 9, 13, 14, 19] : List ℕ).toFinset,
          (-1 : ℚ) ^ g * (g : ℚ) ^ 1 = -24 := by
  have hgcd : Nat.setGcd ({5, 15, 6} : Set ℕ) = 1 := setGcd_triple_dvd_one (by decide)
  have hS : (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_triple hgcd
  have hfrob : (AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).numericalFrobenius = 19 := by
    rw [lem2_frobenius (by decide) hgcd (by decide)]
    decide
  have hgen : ((AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).numericalGenus : ℚ) = 10 := by
    rw [lem2_genus (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 5 15 = 15 by decide, show Nat.lcm 5 6 = 30 by decide]
  have hsyl : ((AddSubmonoid.closure ({5, 15, 6} : Set ℕ)).gapPowerSum 1 : ℚ) = 80 := by
    rw [lem2_sylvester_sum (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 5 15 = 15 by decide, show Nat.lcm 5 6 = 30 by decide]
  have hth4 := th4 (K := ℚ) (a := 5) (b := 15) (c := 6)
    (by decide) (by decide) hgcd (by decide) (lam := (-1 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [show Nat.lcm 5 15 = 15 by decide, show Nat.lcm 5 6 = 30 by decide] at hth4
  have hg : hS.finite_numericalGaps.toFinset =
      ([1, 2, 3, 4, 7, 8, 9, 13, 14, 19] : List ℕ).toFinset :=
    finite_numericalGaps_toFinset_eq_of_list (by decide) (by decide) (by decide) hS hfrob
      (by decide)
  have hdirect :
      ∑ g ∈ ([1, 2, 3, 4, 7, 8, 9, 13, 14, 19] : List ℕ).toFinset,
          (-1 : ℚ) ^ g * (g : ℚ) ^ 1 = -24 := by
    norm_num [List.toFinset_cons]
  exact ⟨hfrob, hgen, hsyl, hth4, hg, hdirect⟩

/-- Joint non-vacuity witness on `(15, 6, 10)` (`lcm(15, 6) = 30`, `lcm(15, 10) = 30`,
`NR = {1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29}`): verifies `lem2_frobenius` (`29`),
`lem2_genus` (`15`), `lem2_sylvester_sum` (`165`), and
`weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one` at `lam = -1` (`-109`). -/
example :
    (AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).numericalFrobenius = 29 ∧
      ((AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).numericalGenus : ℚ) = 15 ∧
      ((AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).gapPowerSum 1 : ℚ) = 165 ∧
      (AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).gapWeightedPowerSum 1 (-1 : ℚ) = -109 ∧
      (isNumericalSemigroup_closure_triple
        (setGcd_triple_dvd_one (a := 15) (b := 6) (c := 10)
          (by decide))).finite_numericalGaps.toFinset =
        ([1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29] : List ℕ).toFinset ∧
      ∑ g ∈ ([1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29] : List ℕ).toFinset,
          (-1 : ℚ) ^ g * (g : ℚ) ^ 1 = -109 := by
  have hgcd : Nat.setGcd ({15, 6, 10} : Set ℕ) = 1 := setGcd_triple_dvd_one (by decide)
  have hS : (AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).IsNumericalSemigroup :=
    isNumericalSemigroup_closure_triple hgcd
  have hfrob : (AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).numericalFrobenius = 29 := by
    rw [lem2_frobenius (by decide) hgcd (by decide)]
    decide
  have hgen : ((AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).numericalGenus : ℚ) = 15 := by
    rw [lem2_genus (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 15 6 = 30 by decide, show Nat.lcm 15 10 = 30 by decide]
  have hsyl : ((AddSubmonoid.closure ({15, 6, 10} : Set ℕ)).gapPowerSum 1 : ℚ) = 165 := by
    rw [lem2_sylvester_sum (by decide) hgcd (by decide)]
    norm_num [show Nat.lcm 15 6 = 30 by decide, show Nat.lcm 15 10 = 30 by decide]
  have hmiss := weightedSylvesterSum_three_var_of_pow_b_eq_one_of_pow_c_eq_one
    (K := ℚ) (a := 15) (b := 6) (c := 10)
    (by decide) hgcd (by decide) (lam := (-1 : ℚ))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [show Nat.lcm 15 6 = 30 by decide, show Nat.lcm 15 10 = 30 by decide] at hmiss
  have hg : hS.finite_numericalGaps.toFinset =
      ([1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29] : List ℕ).toFinset :=
    finite_numericalGaps_toFinset_eq_of_list (by decide) (by decide) (by decide) hS hfrob
      (by decide)
  have hdirect :
      ∑ g ∈ ([1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 17, 19, 23, 29] : List ℕ).toFinset,
          (-1 : ℚ) ^ g * (g : ℚ) ^ 1 = -109 := by
    norm_num [List.toFinset_cons]
  exact ⟨hfrob, hgen, hsyl, hmiss, hg, hdirect⟩

/-- Degenerate `lam = 0` non-vacuity witness for `th3` on `(6, 9, 10)`. -/
example :
    (AddSubmonoid.closure ({6, 9, 10} : Set ℕ)).gapWeightedPowerSum 1 (0 : ℚ) = 0 := by
  have hgcd : Nat.setGcd ({6, 9, 10} : Set ℕ) = 1 := setGcd_triple_dvd_one (by decide)
  rw [th3 (K := ℚ) (a := 6) (b := 9) (c := 10) (by decide) hgcd (by decide)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num [show Nat.lcm 6 9 = 18 by decide, show Nat.lcm 6 10 = 30 by decide]

end Witnesses

end Papers.arxiv_2101_04298
