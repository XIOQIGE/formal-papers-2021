module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Bovdi, Attila Maroti, "On partial
   augmentations of elements in integral group rings", arXiv:2108.06977,
   https://arxiv.org/abs/2108.06977, DOI: https://doi.org/10.1142/s0219498823501724. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.MonoidAlgebra.PartialAugmentation
public import PaperLib.NumberTheory.TwoPowerCyclotomic.GroupRingUnit
public import Mathlib.GroupTheory.PGroup
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Normalized Units, Torsion Spectrum, Generalized Traces, and Möbius Bounds

This module formalizes the foundational definitions and elementary properties from Section 1 and
the divisor-sum Möbius bounds from Section 2 of Victor Bovdi and Attila Maróti,
*On partial augmentations of elements in integral group rings* (`arXiv:2108.06977`,
`main.tex`) under standard Lean axioms.

Canonical group-ring carriers `MonoidAlgebra.normalizedUnits` and
`MonoidAlgebra.partialAugmentation` are imported from `PaperLib`.

## Main declarations

* `Papers.arxiv_2108_06977.ofNormalizedUnit`,
  `Papers.arxiv_2108_06977.ofNormalizedUnit_injective`,
  `Papers.arxiv_2108_06977.unitsEquivNormalizedProd`: canonical embedding of `G` into
  `MonoidAlgebra.normalizedUnits R G` and direct-product decomposition
  `U(RG) ≃* V(RG) × U(R)` over a commutative ring `R`.
* `Papers.arxiv_2108_06977.torsionOrderSpectrum`,
  `Papers.arxiv_2108_06977.mem_torsionOrderSpectrum_iff`,
  `Papers.arxiv_2108_06977.mem_torsionOrderSpectrum_iff_isOfFinOrder`: the spectrum of a group
  (the set of orders of its torsion elements).
* `Papers.arxiv_2108_06977.primePowOrderSet`, `Papers.arxiv_2108_06977.generalizedTrace`,
  `Papers.arxiv_2108_06977.generalizedTraceLinearMap`,
  `Papers.arxiv_2108_06977.generalizedTrace_zero_exponent`,
  `Papers.arxiv_2108_06977.sum_generalizedTrace_of_isPGroup`: prime-power order slices `G{n}`
  and generalized traces `Tr^(n)(u)`, including `Tr^(0)(u) = partialAugmentation 1 u`.
* `Papers.arxiv_2108_06977.moebius_inversion_divisors`,
  `Papers.arxiv_2108_06977.sum_divisors_sum_divisors_moebius_mul`,
  `Papers.arxiv_2108_06977.card_divisors_le_two_mul_sqrt`,
  `Papers.arxiv_2108_06977.card_divisors_sq_le_four_mul`,
  `Papers.arxiv_2108_06977.sum_divisors_sum_divisors_abs_moebius_le`: divisor-restricted Möbius
  inversion, double-divisor telescoping, and the `4n` divisor-pair bound.

## Source correspondence

* Section 1, lines 55–64 (`main.tex`, normalized unit group
  `V(KG)` and `U(KG) = V(KG) × U(K)`):
  `ofNormalizedUnit`, `ofNormalizedUnit_injective`, `unitsEquivNormalizedProd`.
* Section 1, lines 73–74 (prime-power slices `G{n}`, generalized trace `Tr^(n)(u)`, and
  `Tr^(0)(u) = ν_1(u) = α_1`):
  `primePowOrderSet`, `generalizedTrace`, `generalizedTraceLinearMap`,
  `generalizedTrace_zero_exponent`, `sum_generalizedTrace_of_isPGroup`.
* Section 1, line 77 (spectrum of a group):
  `torsionOrderSpectrum`, `mem_torsionOrderSpectrum_iff_isOfFinOrder`.
* Section 1, line 94 and Section 2, lines 178, 185–195 (``), 223, and 242:
  `moebius_inversion_divisors`, `sum_divisors_sum_divisors_moebius_mul`,
  `card_divisors_le_two_mul_sqrt`, `card_divisors_sq_le_four_mul`,
  `sum_divisors_sum_divisors_abs_moebius_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06977

open MonoidAlgebra TauCeti.MonoidAlgebra

/-! ### 1. Normalized Group of Units `V(KG)` -/

section NormalizedUnits

/-- Canonical group homomorphism embedding `G` into `MonoidAlgebra.normalizedUnits R G` via
`(MonoidAlgebra.of R G).toHomUnits`. -/
noncomputable def ofNormalizedUnit (R G : Type*) [CommSemiring R] [Group G] :
    G →* MonoidAlgebra.normalizedUnits R G :=
  ((MonoidAlgebra.of R G).toHomUnits).codRestrict (MonoidAlgebra.normalizedUnits R G)
    (fun g ↦ MonoidAlgebra.of_mem_normalizedUnits g)

theorem val_ofNormalizedUnit {R G : Type*} [CommSemiring R] [Group G] (g : G) :
    (ofNormalizedUnit R G g : (MonoidAlgebra R G)ˣ) = (MonoidAlgebra.of R G).toHomUnits g := by
  rfl

@[simp]
theorem coe_ofNormalizedUnit {R G : Type*} [CommSemiring R] [Group G] (g : G) :
    ((ofNormalizedUnit R G g : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) = single g 1 := by
  rw [val_ofNormalizedUnit, MonoidHom.coe_toHomUnits, of_apply]

/-- Over a nontrivial commutative semiring `R`, the canonical embedding `ofNormalizedUnit R G` is
injective. -/
theorem ofNormalizedUnit_injective (R G : Type*) [CommSemiring R] [Nontrivial R] [Group G] :
    Function.Injective (ofNormalizedUnit R G) := by
  intro g h hgh
  have h1 : (single g (1 : R) : MonoidAlgebra R G) = single h 1 := by
    simpa only [coe_ofNormalizedUnit] using
      congrArg (fun x : MonoidAlgebra.normalizedUnits R G ↦
        ((x : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G)) hgh
  have h2 := congrArg (fun x : MonoidAlgebra R G ↦ x.coeff g) h1
  classical
  simp only [coeff_single, Finsupp.single_apply, ↓reduceIte] at h2
  by_contra hne
  rw [ite_eq_right_iff.mpr fun h' ↦ (hne h'.symm).elim] at h2
  exact one_ne_zero h2

private noncomputable def scalarToUnits (R G : Type*) [CommRing R] [Monoid G] :
    Rˣ →* (MonoidAlgebra R G)ˣ :=
  Units.map (algebraMap R (MonoidAlgebra R G) : R →* MonoidAlgebra R G)

private lemma coe_scalarToUnits {R G : Type*} [CommRing R] [Monoid G] (r : Rˣ) :
    (scalarToUnits R G r : MonoidAlgebra R G) = single (1 : G) (r : R) := by
  rfl

private lemma scalarToUnits_comm {R G : Type*} [CommRing R] [Monoid G]
    (u : (MonoidAlgebra R G)ˣ) (r : Rˣ) :
    u * scalarToUnits R G r = scalarToUnits R G r * u := by
  apply Units.ext
  exact (Algebra.commutes (r : R) (u : MonoidAlgebra R G)).symm

/-- Direct-product decomposition `U(RG) ≃* V(RG) × U(R)` of the unit group of a monoid algebra
over a commutative ring `R`. -/
noncomputable def unitsEquivNormalizedProd (R G : Type*) [CommRing R] [Monoid G] :
    (MonoidAlgebra R G)ˣ ≃* MonoidAlgebra.normalizedUnits R G × Rˣ where
  toFun u :=
    let ε : Rˣ := Units.map (augmentation R G : MonoidAlgebra R G →* R) u
    ⟨⟨u * scalarToUnits R G ε⁻¹, by
      rw [mem_normalizedUnits_iff, Units.val_mul, map_mul, coe_scalarToUnits, augmentation_single]
      exact Units.mul_inv ε⟩, ε⟩
  invFun p := (p.1 : (MonoidAlgebra R G)ˣ) * scalarToUnits R G p.2
  left_inv u := by
    simp [mul_assoc]
  right_inv p := by
    rcases p with ⟨⟨v, hv⟩, r⟩
    have hv1 : augmentation R G (v : MonoidAlgebra R G) = 1 :=
      mem_normalizedUnits_iff.mp hv
    have haug :
        Units.map (augmentation R G : MonoidAlgebra R G →* R) (v * scalarToUnits R G r) = r := by
      apply Units.ext
      change augmentation R G ((v * scalarToUnits R G r : (MonoidAlgebra R G)ˣ) :
        MonoidAlgebra R G) = (r : R)
      rw [Units.val_mul, map_mul, coe_scalarToUnits, augmentation_single, hv1, one_mul]
    refine Prod.ext (Subtype.ext ?_) haug
    dsimp only
    rw [haug, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  map_mul' u w := by
    let aug : (MonoidAlgebra R G)ˣ →* Rˣ :=
      Units.map (augmentation R G : MonoidAlgebra R G →* R)
    refine Prod.ext (Subtype.ext ?_) (map_mul aug u w)
    change (u * w) * scalarToUnits R G (aug (u * w))⁻¹ =
      (u * scalarToUnits R G (aug u)⁻¹) * (w * scalarToUnits R G (aug w)⁻¹)
    rw [map_mul, mul_inv_rev, map_mul]
    calc
      u * w * (scalarToUnits R G (aug w)⁻¹ * scalarToUnits R G (aug u)⁻¹)
          = u * (w * scalarToUnits R G (aug u)⁻¹) * scalarToUnits R G (aug w)⁻¹ := by
        rw [scalarToUnits_comm (scalarToUnits R G (aug w)⁻¹) (aug u)⁻¹, mul_assoc, mul_assoc,
          mul_assoc]
      _ = u * (scalarToUnits R G (aug u)⁻¹ * w) * scalarToUnits R G (aug w)⁻¹ := by
        rw [scalarToUnits_comm w (aug u)⁻¹]
      _ = u * scalarToUnits R G (aug u)⁻¹ * (w * scalarToUnits R G (aug w)⁻¹) := by
        simp only [mul_assoc]

@[simp]
theorem unitsEquivNormalizedProd_fst {R G : Type*} [CommRing R] [Monoid G]
    (u : (MonoidAlgebra R G)ˣ) :
    ((unitsEquivNormalizedProd R G u).1 : (MonoidAlgebra R G)ˣ) =
      u * Units.map (algebraMap R (MonoidAlgebra R G) : R →* MonoidAlgebra R G)
        (Units.map (augmentation R G : MonoidAlgebra R G →* R) u)⁻¹ := by
  rfl

@[simp]
theorem unitsEquivNormalizedProd_snd {R G : Type*} [CommRing R] [Monoid G]
    (u : (MonoidAlgebra R G)ˣ) :
    (unitsEquivNormalizedProd R G u).2 =
      Units.map (augmentation R G : MonoidAlgebra R G →* R) u := by
  rfl

@[simp]
theorem unitsEquivNormalizedProd_symm_apply {R G : Type*} [CommRing R] [Monoid G]
    (p : MonoidAlgebra.normalizedUnits R G × Rˣ) :
    (unitsEquivNormalizedProd R G).symm p =
      (p.1 : (MonoidAlgebra R G)ˣ) *
        Units.map (algebraMap R (MonoidAlgebra R G) : R →* MonoidAlgebra R G) p.2 := by
  rfl

end NormalizedUnits

/-! ### 2. Spectrum of a Group -/

section Spectrum

/-- The **spectrum** of a group `G`: the set of positive orders of torsion elements of `G`. -/
def torsionOrderSpectrum (G : Type*) [Group G] : Set ℕ :=
  {n : ℕ | 0 < n ∧ ∃ g : G, orderOf g = n}

/-- Explicit set-builder formula for `torsionOrderSpectrum`. -/
theorem torsionOrderSpectrum_def (G : Type*) [Group G] :
    torsionOrderSpectrum G = {n : ℕ | 0 < n ∧ ∃ g : G, orderOf g = n} := by
  rfl

@[simp, grind =]
theorem mem_torsionOrderSpectrum_iff {G : Type*} [Group G] {n : ℕ} :
    n ∈ torsionOrderSpectrum G ↔ 0 < n ∧ ∃ g : G, orderOf g = n := by
  rfl

/-- Characterization of `torsionOrderSpectrum G` via `IsOfFinOrder`: `n` belongs to the spectrum of
`G` if and only if `G` contains a finite-order element of order `n`. -/
theorem mem_torsionOrderSpectrum_iff_isOfFinOrder {G : Type*} [Group G] {n : ℕ} :
    n ∈ torsionOrderSpectrum G ↔ ∃ g : G, IsOfFinOrder g ∧ orderOf g = n := by
  rw [mem_torsionOrderSpectrum_iff]
  refine ⟨fun ⟨hn, g, hg⟩ ↦ ⟨g, orderOf_pos_iff.mp (hg.symm ▸ hn), hg⟩, ?_⟩
  rintro ⟨g, hfin, rfl⟩
  exact ⟨hfin.orderOf_pos, g, rfl⟩

end Spectrum

/-! ### 3. Prime-Power Order Slices `G{n}` and Generalized Traces `Tr^(n)(u)` -/

section GeneralizedTrace

/-- The slice `{g : G | orderOf g = p ^ n}` of elements in a group `G` having order `p ^ n`. -/
def primePowOrderSet (G : Type*) [Group G] (p n : ℕ) : Set G :=
  {g : G | orderOf g = p ^ n}

/-- Explicit set-builder formula for `primePowOrderSet`. -/
theorem primePowOrderSet_def (G : Type*) [Group G] (p n : ℕ) :
    primePowOrderSet G p n = {g : G | orderOf g = p ^ n} := by
  rfl

@[simp, grind =]
theorem mem_primePowOrderSet_iff {G : Type*} [Group G] {p n : ℕ} {g : G} :
    g ∈ primePowOrderSet G p n ↔ orderOf g = p ^ n := by
  rfl

/-- At exponent `0`, `primePowOrderSet G p 0` consists solely of the identity element `1`. -/
@[simp]
theorem primePowOrderSet_zero (G : Type*) [Group G] (p : ℕ) :
    primePowOrderSet G p 0 = {1} := by
  ext g
  simp

/-- Conjugacy preserves membership in `primePowOrderSet G p n`. -/
theorem mem_primePowOrderSet_of_isConj {G : Type*} [Group G] {p n : ℕ} {x y : G}
    (hxy : IsConj x y) (hx : x ∈ primePowOrderSet G p n) :
    y ∈ primePowOrderSet G p n := by
  obtain ⟨c, hc⟩ := hxy
  rw [mem_primePowOrderSet_iff] at hx ⊢
  exact hc.orderOf_eq.symm.trans hx

/-- When `p` is prime, every element of `primePowOrderSet G p n` has finite order. -/
theorem mem_primePowOrderSet_isOfFinOrder {G : Type*} [Group G] {p n : ℕ} (hp : p.Prime)
    {g : G} (hg : g ∈ primePowOrderSet G p n) : IsOfFinOrder g :=
  orderOf_pos_iff.mp (hg.symm ▸ pow_pos hp.pos n)

variable {R G : Type*} [Semiring R] [Group G]

/-- The `n`-th **generalized trace** `Tr^(n)(u)` of `u : MonoidAlgebra R G` with respect to
`p : ℕ`, summing `u.coeff g` over all support elements `g` of order `p ^ n`. -/
noncomputable def generalizedTrace (p n : ℕ) (u : MonoidAlgebra R G) : R :=
  ∑ g ∈ u.coeff.support with orderOf g = p ^ n, u.coeff g

/-- Explicit support-sum formula for `generalizedTrace`. -/
theorem generalizedTrace_def (p n : ℕ) (u : MonoidAlgebra R G) :
    generalizedTrace p n u = ∑ g ∈ u.coeff.support with orderOf g = p ^ n, u.coeff g := by
  rfl

private lemma generalizedTrace_eq_sum_of_support_subset {p n : ℕ} {u : MonoidAlgebra R G}
    {s : Finset G} (hsub : u.coeff.support ⊆ s) :
    generalizedTrace p n u = ∑ g ∈ s with orderOf g = p ^ n, u.coeff g := by
  rw [generalizedTrace_def]
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun g hg hnot ↦ ?_
  rw [Finset.mem_filter] at hg hnot
  exact Finsupp.notMem_support_iff.mp (fun hmem ↦ hnot ⟨hmem, hg.2⟩)

@[simp, grind =]
theorem generalizedTrace_zero (p n : ℕ) :
    generalizedTrace p n (0 : MonoidAlgebra R G) = 0 := by
  simp [generalizedTrace_def]

@[simp, grind =]
theorem generalizedTrace_single (p n : ℕ) (g : G) (r : R) :
    generalizedTrace p n (single g r) = if orderOf g = p ^ n then r else 0 := by
  classical
  rw [generalizedTrace_eq_sum_of_support_subset (s := {g}) (by
    rw [coeff_single]
    exact Finsupp.support_single_subset)]
  rw [Finset.filter_singleton]
  split_ifs <;> simp

@[simp, grind =]
theorem generalizedTrace_add (p n : ℕ) (u v : MonoidAlgebra R G) :
    generalizedTrace p n (u + v) = generalizedTrace p n u + generalizedTrace p n v := by
  classical
  let s := u.coeff.support ∪ v.coeff.support
  rw [generalizedTrace_eq_sum_of_support_subset (s := s) (by
      rw [coeff_add]
      exact Finsupp.support_add),
    generalizedTrace_eq_sum_of_support_subset (s := s) Finset.subset_union_left,
    generalizedTrace_eq_sum_of_support_subset (s := s) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [coeff_add, Finsupp.add_apply]

@[simp, grind =]
theorem generalizedTrace_smul (p n : ℕ) (r : R) (u : MonoidAlgebra R G) :
    generalizedTrace p n (r • u) = r * generalizedTrace p n u := by
  rw [generalizedTrace_eq_sum_of_support_subset (s := u.coeff.support) (by
      rw [coeff_smul]
      exact Finsupp.support_smul),
    generalizedTrace_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [coeff_smul, Finsupp.smul_apply, smul_eq_mul]

variable (R G) in
/-- `generalizedTrace` bundled as an `R`-linear functional `MonoidAlgebra R G →ₗ[R] R`. -/
noncomputable def generalizedTraceLinearMap (p n : ℕ) : MonoidAlgebra R G →ₗ[R] R where
  toFun := generalizedTrace p n
  map_add' := generalizedTrace_add p n
  map_smul' := generalizedTrace_smul p n

@[simp]
theorem generalizedTraceLinearMap_apply (p n : ℕ) (u : MonoidAlgebra R G) :
    generalizedTraceLinearMap R G p n u = generalizedTrace p n u := by
  rfl

/-- At exponent `0`, `generalizedTrace p 0 u` coincides with `MonoidAlgebra.partialAugmentation 1 u`
(and hence with `u.coeff 1`). -/
@[simp]
theorem generalizedTrace_zero_exponent (p : ℕ) (u : MonoidAlgebra R G) :
    generalizedTrace p 0 u = MonoidAlgebra.partialAugmentation (1 : G) u := by
  rw [MonoidAlgebra.partialAugmentation_one]
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [generalizedTrace_add, hu, hv, coeff_add, Finsupp.add_apply]
  | single g r =>
    classical
    simp [coeff_single, Finsupp.single_apply]

/-- For a finite `p`-group `G` with `p` prime, summing `generalizedTrace p n u` over
`n ≤ Nat.card G` recovers the augmentation `augmentation R G u`. -/
theorem sum_generalizedTrace_of_isPGroup [Finite G] {p : ℕ} (hp : p.Prime)
    (hG : IsPGroup p G) (u : MonoidAlgebra R G) :
    ∑ n ≤ Nat.card G, generalizedTrace p n u = augmentation R G u := by
  let _ : Fintype G := Fintype.ofFinite G
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [Finset.sum_congr rfl fun n _ ↦ generalizedTrace_add p n u v,
      Finset.sum_add_distrib, hu, hv, map_add]
  | single g r =>
    obtain ⟨m, hm⟩ := hG g
    obtain ⟨k, _, hord⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hm)
    have hk_le : k ≤ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact le_trans (Nat.lt_pow_self hp.one_lt).le (hord ▸ orderOf_le_card_univ)
    have hiff : ∀ n : ℕ, (orderOf g = p ^ n) ↔ n = k := fun n ↦ by
      rw [hord, (Nat.pow_right_injective hp.two_le).eq_iff, eq_comm]
    simp_rw [generalizedTrace_single, hiff]
    rw [Finset.sum_ite_eq' (Finset.Iic (Nat.card G)) k fun _ ↦ r,
      ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_Iic.mpr hk_le)).elim, augmentation_single]

end GeneralizedTrace

/-! ### 4. Möbius Inversion and Double-Divisor Bounds -/

section MoebiusBounds

/-- Every natural number `n` has at most `2 * Nat.sqrt n` positive divisors. -/
theorem card_divisors_le_two_mul_sqrt (n : ℕ) : n.divisors.card ≤ 2 * Nat.sqrt n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← Finset.card_filter_add_card_filter_not (fun d ↦ d ≤ n.sqrt), two_mul]
  refine add_le_add ?_ ?_
  · calc ({d ∈ n.divisors | d ≤ n.sqrt}).card
      _ ≤ (Finset.Icc 1 n.sqrt).card := by
        refine Finset.card_le_card fun d hd ↦ ?_
        rw [Finset.mem_filter] at hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd.1, hd.2⟩
      _ = n.sqrt := by simp
  · calc ({d ∈ n.divisors | ¬d ≤ n.sqrt}).card
      _ ≤ (Finset.Icc 1 n.sqrt).card := by
        refine Finset.card_le_card_of_injOn (fun d ↦ n / d)
          (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ hq ↦ ?_)
        · rw [Finset.mem_coe, Finset.mem_filter] at hd
          have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd.1
          have hpos : 0 < n / d :=
            Nat.div_pos (Nat.divisor_le hd.1) (Nat.pos_of_mem_divisors hd.1)
          have hle : n / d ≤ n.sqrt :=
            (Nat.le_sqrt_of_eq_mul (Nat.mul_div_cancel' hdvd).symm).resolve_left hd.2
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
        · rw [Finset.mem_coe, Finset.mem_filter] at hd₁ hd₂
          exact (Nat.div_eq_iff_eq_of_dvd_dvd hn
            (Nat.dvd_of_mem_divisors hd₁.1) (Nat.dvd_of_mem_divisors hd₂.1)).mp hq
      _ = n.sqrt := by simp

/-- For every natural number `n`, the square of the divisor count satisfies
`n.divisors.card ^ 2 ≤ 4 * n`. -/
theorem card_divisors_sq_le_four_mul (n : ℕ) : n.divisors.card ^ 2 ≤ 4 * n :=
  calc n.divisors.card ^ 2
    _ ≤ (2 * Nat.sqrt n) ^ 2 := Nat.pow_le_pow_left (card_divisors_le_two_mul_sqrt n) 2
    _ = 4 * (Nat.sqrt n * Nat.sqrt n) := by ring
    _ ≤ 4 * n := Nat.mul_le_mul_left 4 (Nat.sqrt_le n)

/-- **Divisor-restricted Möbius inversion**: if `f₁ t = ∑ r ∈ t.divisors, f₂ r` holds for every
divisor `t ∈ n.divisors`, then `f₂ t = ∑ r ∈ t.divisors, ArithmeticFunction.moebius r * f₁ (t / r)`
for every `t ∈ n.divisors`. -/
theorem moebius_inversion_divisors {n : ℕ} {f₁ f₂ : ℕ → ℤ}
    (h : ∀ t ∈ n.divisors, f₁ t = ∑ r ∈ t.divisors, f₂ r) {t : ℕ} (ht : t ∈ n.divisors) :
    f₂ t = ∑ r ∈ t.divisors, ArithmeticFunction.moebius r * f₁ (t / r) := by
  have hs : ∀ m k, m ∣ k → k ∈ (n.divisors : Set ℕ) → m ∈ (n.divisors : Set ℕ) := by
    intro m k hmk hk
    rw [Finset.mem_coe] at hk ⊢
    exact Nat.divisors_subset_of_dvd (Nat.ne_zero_of_mem_divisors hk)
      (dvd_trans hmk (Nat.dvd_of_mem_divisors hk)) (Nat.mem_divisors_self m
        (ne_zero_of_dvd_ne_zero (Nat.ne_zero_of_mem_divisors hk)
          (dvd_trans hmk (Nat.dvd_of_mem_divisors hk))))
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (n.divisors : Set ℕ) hs).mp
    (fun k _ hk ↦ (h k hk).symm) t (Nat.pos_of_mem_divisors ht) ht
  rw [← hinv]
  simpa using Nat.sum_divisorsAntidiagonal (fun r q ↦ ArithmeticFunction.moebius r * f₁ q) (n := t)

/-- Summing `∑ r ∈ t.divisors, ArithmeticFunction.moebius r * f (t / r)` over all `t ∈ n.divisors`
of a positive integer `n` telescopes back to `f n`. -/
theorem sum_divisors_sum_divisors_moebius_mul {n : ℕ} (hn : 0 < n) (f : ℕ → ℤ) :
    (∑ t ∈ n.divisors, ∑ r ∈ t.divisors, ArithmeticFunction.moebius r * f (t / r)) = f n := by
  refine ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mpr (fun k _ ↦ ?_) n hn
  simpa using Nat.sum_divisorsAntidiagonal (fun r q ↦ ArithmeticFunction.moebius r * f q) (n := k)

/-- For every natural number `n`, the double divisor sum of `|ArithmeticFunction.moebius r|` over
`t ∈ n.divisors` and `r ∈ t.divisors` is bounded above by `4 * (n : ℤ)`. -/
theorem sum_divisors_sum_divisors_abs_moebius_le (n : ℕ) :
    (∑ t ∈ n.divisors, ∑ r ∈ t.divisors, |ArithmeticFunction.moebius r|) ≤ 4 * (n : ℤ) :=
  calc (∑ t ∈ n.divisors, ∑ r ∈ t.divisors, |ArithmeticFunction.moebius r|)
    _ ≤ ∑ t ∈ n.divisors, ∑ _ ∈ t.divisors, (1 : ℤ) :=
      Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ArithmeticFunction.abs_moebius_le_one
    _ = ∑ t ∈ n.divisors, (t.divisors.card : ℤ) := by simp
    _ ≤ ∑ _ ∈ n.divisors, (n.divisors.card : ℤ) := by
      refine Finset.sum_le_sum fun t ht ↦ Nat.cast_le.mpr (Finset.card_le_card ?_)
      exact Nat.divisors_subset_of_dvd (Nat.ne_zero_of_mem_divisors ht)
        (Nat.dvd_of_mem_divisors ht)
    _ = ((n.divisors.card ^ 2 : ℕ) : ℤ) := by simp [sq]
    _ ≤ ((4 * n : ℕ) : ℤ) := Nat.cast_le.mpr (card_divisors_sq_le_four_mul n)
    _ = 4 * (n : ℤ) := by push_cast; rfl

end MoebiusBounds

end Papers.arxiv_2108_06977
