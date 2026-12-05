module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Beneš, "Counting extensions of
   imaginary quadratic fields", arXiv:2109.09848 (v1), https://arxiv.org/abs/2109.09848. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_09848.ImaginaryAsymptotics
public import Papers.arxiv_2109_09848.RamifiedTwoLocalFactor
public import TauCeti.NumberTheory.NumberField.Quadratic.Model
import PaperLib.NumberTheory.ClassFieldHecke.HeckeIntegral
import Papers.arxiv_2109_09848.OddPrimeCharacters
import Papers.arxiv_2109_09848.UnramifiedTwoCharacters
import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Basic
import TauCeti.NumberTheory.Multiquadratic.Prime.Discriminant.Even
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Imaginary Quadratic Asymptotics and Section 9 Special Cases

This module formalizes the main Introduction / Section 8 asymptotic theorem (`\label{main}`,
`thesis.tex`, lines 57–67 and 621–635) and Section 9 ("Special cases", `thesis.tex`, lines 636–670)
of Alexandr Beneš, *Counting extensions of imaginary quadratic fields* (`arXiv:2109.09848v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 9 Gaussian field $L$-function factorization and continuation** (`thesis.tex`,
  lines 665–669): `gaussian_unitSignedCountingFunction_eq_LFunction_mul` proves that when
  $\mathrm{disc}(K) = -4$ ($K \cong \mathbb{Q}(i)$), the $i$-signed counting series factors via
  $L(\chi_{-8}, s) L(\chi_8, s) / \zeta_K(2s)$ and extends complex-analytically to
  $\mathrm{Re}(s) > 1/2$.
* **Section 9 Special Cases Theorem** (`thesis.tex`, lines 638–657):
  `quadExtCountLE_asymptotic_imaginary_odd_classNumber` and `localFactor_dyadic_cases` establish
  $a_K(n) = C n + o(n)$ with $C = \frac{\mathfrak{d}_K^{-5/2} \pi h_K}{w_K \zeta_K(2)}
  \prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}$ and the
  split/inert/ramified-$2$ local factor formulas for **every** imaginary quadratic field $K$ with
  odd class number, including $\mathbb{Q}(i)$, $\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-3})$.
* **Theorem `\label{main}`** (`thesis.tex`, lines 57–67 and 621–631):
  `quadExtCountLE_asymptotic_main` and `quadExtCountLE_asymptotic_main_quadraticAlgebra` specialize
  the asymptotic formula to $K = \mathbb{Q}(\sqrt{-p})$ for primes $p > 3$ with
  $p \equiv 3 \pmod 4$.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_09848

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.Units Polynomial
open ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti TauCeti.Multiquadratic
open scoped nonZeroDivisors Topology

/-! ### Section 9 Gaussian field ($\mathrm{disc}(K) = -4$) and dyadic local factor cases -/

section SectionNineSpecialCases

instance instNeZeroNatAbsNegEight : NeZero ((-8 : ℤ).natAbs) :=
  isFundamentalDiscr_neg_eight.neZero_natAbs

instance instNeZeroNatAbsEight : NeZero ((8 : ℤ).natAbs) :=
  isFundamentalDiscr_eight.neZero_natAbs

/-- At an odd local field where $u^2 = -1$, the nontrivial quadratic character vanishes at $u$
iff $8 \mid |\kappa| - 1$. -/
private lemma unitEval_eq_one_iff_eight_dvd_of_sq_eq_negOne {A : Type*} [Field A]
    [ValuativeRel A] [TopologicalSpace A] [IsNonarchimedeanLocalField A] (h2 : IsUnit (2 : 𝒪[A]))
    {χ : TauCeti.unitFiltration A 0 →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1)
    {u : TauCeti.unitFiltration A 0} (hu : u ^ 2 = negOneLocalUnit A) :
    χ u = 1 ↔ 8 ∣ Nat.card 𝓀[A] - 1 := by
  let proj : TauCeti.unitFiltration A 0 →* 𝓀[A]ˣ :=
    TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.toMonoidHom.comp
      (QuotientGroup.mk' ((TauCeti.unitFiltration A 1).subgroupOf (TauCeti.unitFiltration A 0)))
  have hproj_surj : Function.Surjective proj :=
    TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.surjective.comp
      (QuotientGroup.mk'_surjective _)
  have hproj_ker : ∀ w₁ w₂ : TauCeti.unitFiltration A 0, proj w₁ = proj w₂ → χ w₁ = χ w₂ := by
    intro w₁ w₂ heq
    have hdiv : proj (w₁ * w₂⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    have hmem : (w₁ * w₂⁻¹ : TauCeti.unitFiltration A 0).1 ∈ TauCeti.unitFiltration A 1 := by
      have hq : QuotientGroup.mk (s := (TauCeti.unitFiltration A 1).subgroupOf
          (TauCeti.unitFiltration A 0)) (w₁ * w₂⁻¹) = 1 :=
        (map_eq_one_iff _ TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits.injective).mp hdiv
      exact (QuotientGroup.eq_one_iff (w₁ * w₂⁻¹)).mp hq
    have h1 := unitFiltration_one_le_ker_of_isUnit_two h2 χ hmem
    rw [show (⟨(w₁ * w₂⁻¹).1, _⟩ : TauCeti.unitFiltration A 0) = w₁ * w₂⁻¹ from rfl,
      map_mul, map_inv, mul_inv_eq_one] at h1
    exact h1
  have h2k : (2 : 𝓀[A]) ≠ 0 := by
    simpa only [map_ofNat] using (h2.map (IsLocalRing.residue 𝒪[A])).ne_zero
  have hm1_ne1 : (-1 : 𝓀[A]ˣ) ≠ 1 := fun h ↦ h2k (by
    have h' : (-1 : 𝓀[A]) = 1 := congrArg Units.val h
    linear_combination -h')
  have hproj_neg1 : proj (negOneLocalUnit A) = -1 := by
    apply Units.ext
    change ((TauCeti.unitFiltrationGradedZeroEquivResidueFieldUnits
      (QuotientGroup.mk (negOneLocalUnit A)) : 𝓀[A]ˣ) : 𝓀[A]) = (-1 : 𝓀[A])
    rw [TauCeti.coe_unitFiltrationGradedZeroEquivResidueFieldUnits_mk,
      unitFiltrationZeroToIntegerUnits_negOne, Units.val_neg, Units.val_one, map_neg, map_one]
  let r : 𝓀[A]ˣ := proj u
  have hr2 : r ^ 2 = -1 := by dsimp only [r]; rw [← map_pow, hu, hproj_neg1]
  have hr4 : r ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hr2]; ext; simp
  obtain ⟨g, hg⟩ : ∃ g : 𝓀[A]ˣ, orderOf g = Nat.card 𝓀[A]ˣ :=
    IsCyclic.exists_ofOrder_eq_natCard
  set N := Nat.card 𝓀[A]ˣ with hN_def
  have hN_pos : 0 < N := by
    rw [hN_def]
    let _ := Fintype.ofFinite 𝓀[A]ˣ
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos
  obtain ⟨u_g, hu_g⟩ := hproj_surj g
  have hχ_ug : χ u_g = Multiplicative.ofAdd (1 : ZMod 2) := by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (Multiplicative.toAdd (χ u_g)) with h0 | h1
    · exfalso; apply hχ; ext w
      have hmem_zpow : proj w ∈ Subgroup.zpowers g := by
        have htop : Subgroup.zpowers g = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
        rw [htop]; trivial
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem_zpow
      have hm_mod : ∃ m : ℕ, g ^ m = proj w := by
        refine ⟨(z % (N : ℤ)).toNat, ?_⟩
        have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
        have hmod_nn : 0 ≤ z % (N : ℤ) := Int.emod_nonneg z hN_int.ne'
        rw [← zpow_natCast, Int.toNat_of_nonneg hmod_nn, ← hg, zpow_mod_orderOf, hz]
      obtain ⟨m, hm⟩ := hm_mod
      have hproj_eq : proj w = proj (u_g ^ m) := by rw [map_pow, hu_g, hm]
      rw [hproj_ker w (u_g ^ m) hproj_eq, map_pow,
        show χ u_g = 1 from Multiplicative.toAdd.injective (by simpa using h0), one_pow]
      rfl
    · exact Multiplicative.toAdd.injective (by simpa using h1)
  have hmem_r : r ∈ Subgroup.zpowers g := by
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg])
    rw [htop]; trivial
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem_r
  have hN_int : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN_pos
  let m : ℕ := (z % (N : ℤ)).toNat
  have hm_z : (m : ℤ) = z % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z hN_int.ne')
  have hm_lt : m < N := by
    have hlt := Int.emod_lt_of_pos z hN_int
    linarith
  have hgm : g ^ m = r := by
    rw [← zpow_natCast, hm_z, ← hg, zpow_mod_orderOf, hz]
  have h4_dvd : N ∣ 4 * m := by
    rw [← hg]; exact orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, hgm, hr4])
  have h2_ndvd : ¬ N ∣ 2 * m := by
    rw [← hg]; intro hd
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [mul_comm, pow_mul, hgm, hr2] at h1
    exact hm1_ne1 h1
  obtain ⟨q, hq⟩ := h4_dvd
  have hq_odd : q = 1 ∨ q = 3 := by
    have hq_lt4 : q < 4 := by nlinarith
    have hq_pos : 0 < q := by
      rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hqp
      · exfalso
        have hm0 : m = 0 := by nlinarith
        exact h2_ndvd (by simp [hm0])
      · exact hqp
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      exact h2_ndvd ⟨1, by linarith⟩
    interval_cases q <;> simp at hq_ne2 ⊢
  have h4N : 4 ∣ N := by
    rcases hq_odd with rfl | rfl
    · exact ⟨m, by linarith⟩
    · have h3 : 4 ∣ 3 * N := ⟨m, by linarith⟩
      exact (Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 4 3) h3)
  obtain ⟨t, ht⟩ := h4N
  have hχ_u : χ u = Multiplicative.ofAdd ((m : ℕ) : ZMod 2) := by
    have hproj_eq : proj u = proj (u_g ^ m) := by rw [map_pow, hu_g, hgm]
    rw [hproj_ker u (u_g ^ m) hproj_eq, map_pow, hχ_ug, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rw [hχ_u]
  have hm_eq : m = q * t := by nlinarith
  have hcast_iff : Multiplicative.ofAdd ((m : ℕ) : ZMod 2) = 1 ↔ 2 ∣ m := by
    rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.natCast_eq_zero_iff]
  have hcard_sub : Nat.card 𝓀[A] - 1 = N := by rw [hN_def, Nat.card_units]
  rw [hcast_iff, hcard_sub, ht, hm_eq]
  rcases hq_odd with rfl | rfl
  · exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
  · refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨3 * k, by linarith⟩⟩
    have hle : t ≤ k := by linarith
    exact ⟨k - t, by zify [hle]; linarith⟩

/-- **Gaussian field $L$-function factorization (`thesis.tex`, lines 665–669)**: for an imaginary
quadratic field $K$ with $\mathrm{disc}(K) = -4$ ($K \cong \mathbb{Q}(i)$), there exists a unit
$u_i \in \mathcal{O}_K^\times$ with $u_i^2 = -1$ generating $\mathcal{O}_K^\times$ such that on
$\mathrm{Re}(s) > 1$,
$$f_{u_i}(s) = \frac{L(\chi_{-8}, s) L(\chi_8, s)}{\zeta_K(2s)} \times
\prod_{\mathfrak{p} \mid 2} g_{u_i}(s)_{\mathfrak{p}} \times B(s),$$
and $f_{u_i}(s)$ extends complex-analytically to $\{s \in \mathbb{C} \mid \mathrm{Re}(s) > 1/2\}$.
-/
theorem gaussian_unitSignedCountingFunction_eq_LFunction_mul (K : Type*) [Field K]
    [NumberField K] [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (h4 : NumberField.discr K = -4) :
    let χ_neg8 := fundamentalDiscriminantCharCast ℂ (-8) isFundamentalDiscr_neg_eight
    let χ_pos8 := fundamentalDiscriminantCharCast ℂ 8 isFundamentalDiscr_eight
    ∃ (u_i : (𝓞 K)ˣ) (F_i : ℂ → ℂ),
      u_i ^ 2 = -1 ∧
      (∀ χ : TauCeti.continuousZModDual 2 (integralIdeles K),
        (∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1) ↔
          χ.toMul (unitToIntegralIdele K u_i) = 1) ∧
      AnalyticOnNhd ℂ F_i {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        F_i s = unitSignedCountingFunction K u_i s ∧
          unitSignedCountingFunction K u_i s =
            (DirichletCharacter.LFunction χ_neg8 s * DirichletCharacter.LFunction χ_pos8 s /
                NumberField.dedekindZeta K (2 * s)) *
              (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
                unitTwistedLocalFactor u_i v s) *
              twoZetaFactor K s) := by
  classical
  let χ_neg8 := fundamentalDiscriminantCharCast ℂ (-8) isFundamentalDiscr_neg_eight
  let χ_pos8 := fundamentalDiscriminantCharCast ℂ 8 isFundamentalDiscr_eight
  have htors4 : torsionOrder K = 4 := by
    simpa [h4] using TauCeti.NumberField.Units.torsionOrder_eq_of_finrank_eq_two hK
  obtain ⟨μ, hμ⟩ : ∃ μ : torsion K, orderOf μ = torsionOrder K :=
    IsCyclic.exists_ofOrder_eq_natCard
  rw [htors4] at hμ
  let u_i : (𝓞 K)ˣ := μ.1
  have hu_i_ord : orderOf u_i = 4 := by
    rwa [← Subgroup.orderOf_mk]
  have hu_i4 : u_i ^ 4 = 1 := by rw [← hu_i_ord, pow_orderOf_eq_one]
  have hu_i2_ne1 : u_i ^ 2 ≠ 1 := fun h1 ↦ by
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [hu_i_ord] at hd
    exact absurd hd (by decide)
  have hu_i2_sq : (((u_i ^ 2 : (𝓞 K)ˣ) : 𝓞 K)) ^ 2 = 1 := by
    have h4u : (u_i ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hu_i4
    rw [← Units.val_pow_eq_pow_val, h4u, Units.val_one]
  have hu_i2 : u_i ^ 2 = -1 := by
    rcases sq_eq_one_iff.mp hu_i2_sq with h1 | hm1
    · exact absurd (Units.ext h1) hu_i2_ne1
    · exact Units.ext hm1
  have hgen_units : ∀ u : (𝓞 K)ˣ, u ∈ Subgroup.zpowers u_i := by
    have hcard4 : Nat.card (𝓞 K)ˣ = 4 := by
      simpa [h4] using TauCeti.NumberField.Units.card_units_of_isTotallyComplex_of_discr hK
    have _ : Finite (𝓞 K)ˣ := Nat.finite_of_card_ne_zero (by rw [hcard4]; decide)
    have htop : Subgroup.zpowers u_i = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hu_i_ord, hcard4])
    intro u; rw [htop]; trivial
  have hu_vanish : ∀ χ : TauCeti.continuousZModDual 2 (integralIdeles K),
      (∀ u : (𝓞 K)ˣ, χ.toMul (unitToIntegralIdele K u) = 1) ↔
        χ.toMul (unitToIntegralIdele K u_i) = 1 := by
    intro χ
    refine ⟨fun h ↦ h u_i, fun hi u ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hgen_units u)
    rw [map_zpow, map_zpow, hi, one_zpow]
  have h2_neg8 : χ_neg8 (2 : ℕ) = 0 := by
    have hnu : ¬ IsUnit ((2 : ℕ) : ZMod ((-8 : ℤ).natAbs)) := by
      rw [ZMod.isUnit_prime_iff_not_dvd Nat.prime_two, not_not]
      exact ⟨4, rfl⟩
    exact MulChar.map_nonunit _ hnu
  have h2_pos8 : χ_pos8 (2 : ℕ) = 0 := by
    have hnu : ¬ IsUnit ((2 : ℕ) : ZMod ((8 : ℤ).natAbs)) := by
      rw [ZMod.isUnit_prime_iff_not_dvd Nat.prime_two, not_not]
      exact ⟨4, rfl⟩
    exact MulChar.map_nonunit _ hnu
  have hId : ∀ {s : ℂ}, 1 < s.re →
      unitSignedCountingFunction K u_i s =
        (DirichletCharacter.LFunction χ_neg8 s * DirichletCharacter.LFunction χ_pos8 s /
            NumberField.dedekindZeta K (2 * s)) *
          (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
            unitTwistedLocalFactor u_i v s) *
          twoZetaFactor K s := by
    intro s hs
    refine unitSignedCountingFunction_eq_LFunction_mul_of_oddFiber u_i χ_neg8 χ_pos8
      h2_neg8 h2_pos8 (fun p hp hp2 {s} hs ↦ ?_) hs
    have _ : Fact p.Prime := ⟨hp⟩
    have hs0 : 0 < s.re := zero_lt_one.trans hs
    have hp_not_ram : p ∉ ramifiedPrimes K := by
      rw [NumberField.mem_ramifiedPrimes_iff_dvd_discr hp, h4]
      intro hdvd
      have hd4 : p ∣ 4 := Int.natCast_dvd_natCast.mp (Int.dvd_neg.mp hdvd)
      exact hp2 ((Nat.dvd_prime Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from hd4)) |>.resolve_left hp.ne_one)
    have hfib_iff := residueChar_eq_iff_mem_asIdeal (K := K) hp
    let Fib := {v : HeightOneSpectrum (𝓞 K) // TauCeti.residueChar (v.adicCompletion K) = p}
    have hlocal_u_i : ∀ v : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ v.asIdeal →
        unitTwistedLocalFactor u_i v s =
          if 8 ∣ Ideal.absNorm v.asIdeal - 1 then
            1 + (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)
          else
            1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := by
      intro v hpv
      have _ := liesOver_span_natCast_of_mem hp hpv
      have hv2 : (2 : 𝓞 K) ∉ v.asIdeal := fun h2 ↦ by
        have hrc2 := (residueChar_eq_iff_mem_asIdeal Nat.prime_two v).mpr h2
        have hrcp := (hfib_iff v).mpr hpv
        exact hp2 (hrcp.symm.trans hrc2)
      have h2u := (v.isUnit_natCast_integer_adicCompletion_iff (K := K) 2).mpr hv2
      have _ : CharZero (v.adicCompletion K) :=
        charZero_of_injective_algebraMap (algebraMap K (v.adicCompletion K)).injective
      let X := TauCeti.unitFiltration (v.adicCompletion K) 0 →* Multiplicative (ZMod 2)
      let _ := Fintype.ofFinite X
      obtain ⟨χ₁, hχ₁_ne, hχ₁_uniq⟩ := existsUnique_nontrivial_char_of_notMem_two hv2
      have huniv : (Finset.univ : Finset X) = {1, χ₁} := by
        ext χ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact eq_or_ne χ 1 |>.imp_right (hχ₁_uniq χ)
      rw [unitTwistedLocalFactor_def, finsum_eq_sum_of_fintype, huniv,
        Finset.sum_pair hχ₁_ne.symm,
        localArtinConductor_one, localArtinConductor_eq_one_of_notMem_two hv2 hχ₁_ne,
        localUnitEvalSign_one]
      simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one,
        Nat.cast_one, neg_one_mul]
      have hu_loc_sq : (integralIdeleUnitCoord K v (unitToIntegralIdele K u_i)) ^ 2 =
          negOneLocalUnit (v.adicCompletion K) := by
        rw [← map_pow, ← map_pow, hu_i2]
        apply Subtype.ext; apply Units.ext
        rw [coe_integralIdeleUnitCoord_apply, coe_unitToIntegralIdele_apply, coe_negOneLocalUnit,
          Units.val_neg, Units.val_one]
        change (((v.ideleFiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K (-1)) :
          (v.adicCompletion K)ˣ) : v.adicCompletion K)) = -1
        simp
      have hiff8 := unitEval_eq_one_iff_eight_dvd_of_sq_eq_negOne h2u hχ₁_ne hu_loc_sq
      rw [v.natCard_residueField_adicCompletion_eq_absNorm] at hiff8
      rw [localUnitEvalSign_def, quadSignHom_apply]
      by_cases h8 : 8 ∣ Ideal.absNorm v.asIdeal - 1
      · rw [ite_eq_left (hiff8.mpr h8), ite_eq_left h8]; simp
      · rw [ite_eq_right (mt hiff8.mp h8), ite_eq_right h8]; simp; ring
    have hsq_p : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = (2 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hfourth_p : (p : ℂ) ^ (-(4 * s)) = ((p : ℂ) ^ (-s)) ^ 4 := by
      rw [show -(4 * s) = (4 : ℕ) * (-s) by push_cast; ring, Complex.cpow_nat_mul]
    have hps_ne1 : 1 - (p : ℂ) ^ (-s) ≠ 0 :=
      cpow_sub_ne_zero_of_norm_lt (by simpa using norm_prime_cpow_neg_lt_one hp le_rfl hs0)
    have hps_add_ne0 : 1 + (p : ℂ) ^ (-s) ≠ 0 := by
      rw [show 1 + (p : ℂ) ^ (-s) = 1 - (-(p : ℂ) ^ (-s)) by ring]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [norm_neg]; simpa using norm_prime_cpow_neg_lt_one hp le_rfl hs0)
    have hp2s_ne1 : 1 - ((p : ℂ) ^ (-s)) ^ 2 ≠ 0 := by
      rw [← hsq_p]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [show -(2 * s) = -(2 : ℂ) * s by ring]
        exact norm_prime_cpow_neg_lt_one hp (by decide : 1 ≤ 2) hs0)
    have hp4s_ne1 : 1 - ((p : ℂ) ^ (-s)) ^ 4 ≠ 0 := by
      rw [← hfourth_p]
      exact cpow_sub_ne_zero_of_norm_lt (by
        rw [show -(4 * s) = -(4 : ℂ) * s by ring]
        exact norm_prime_cpow_neg_lt_one hp (by decide : 1 ≤ 4) hs0)
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
    have hmod8_cases : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
    have hχ8_vals :
        (p % 8 = 1 → χ_neg8 p = 1 ∧ χ_pos8 p = 1) ∧
        (p % 8 = 3 → χ_neg8 p = 1 ∧ χ_pos8 p = -1) ∧
        (p % 8 = 5 → χ_neg8 p = -1 ∧ χ_pos8 p = -1) ∧
        (p % 8 = 7 → χ_neg8 p = -1 ∧ χ_pos8 p = 1) := by
      have heval_neg8 : ∀ r : ℕ, (p : ZMod 8) = (r : ZMod 8) →
          χ_neg8 p = (fundamentalDiscriminantChar (-8) isFundamentalDiscr_neg_eight r : ℂ) :=
        fun r hr ↦ by
          dsimp only [χ_neg8]
          rw [show (p : ZMod ((-8 : ℤ).natAbs)) = (r : ZMod 8) from hr,
            fundamentalDiscriminantCharCast_apply]
      have heval_pos8 : ∀ r : ℕ, (p : ZMod 8) = (r : ZMod 8) →
          χ_pos8 p = (fundamentalDiscriminantChar 8 isFundamentalDiscr_eight r : ℂ) :=
        fun r hr ↦ by
          dsimp only [χ_pos8]
          rw [show (p : ZMod ((8 : ℤ).natAbs)) = (r : ZMod 8) from hr,
            fundamentalDiscriminantCharCast_apply]
      have hcast8 : ∀ r : ℕ, p % 8 = r → (p : ZMod 8) = (r : ZMod 8) := fun r hr ↦ by
        rw [← ZMod.natCast_mod p 8, hr]
      have hv_n8_1 : fundamentalDiscriminantChar (-8) isFundamentalDiscr_neg_eight (1 : ℤ) = 1 :=
        map_one _
      have hv_p8_1 : fundamentalDiscriminantChar 8 isFundamentalDiscr_eight (1 : ℤ) = 1 :=
        map_one _
      have hv_n8_3 : fundamentalDiscriminantChar (-8) isFundamentalDiscr_neg_eight (3 : ℤ) = 1 := by
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_neg_eight
            (by decide)]
        decide +revert
      have hv_p8_3 : fundamentalDiscriminantChar 8 isFundamentalDiscr_eight (3 : ℤ) = -1 := by
        have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
        rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_eight (by decide)]
        decide +revert
      have hv_n8_5 : fundamentalDiscriminantChar (-8) isFundamentalDiscr_neg_eight (5 : ℤ) =
          -1 := by
        have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_neg_eight
            (by decide)]
        decide +revert
      have hv_p8_5 : fundamentalDiscriminantChar 8 isFundamentalDiscr_eight (5 : ℤ) = -1 := by
        have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
        rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_eight (by decide)]
        decide +revert
      have hv_n8_7 : fundamentalDiscriminantChar (-8) isFundamentalDiscr_neg_eight (7 : ℤ) =
          -1 := by
        have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
        rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_neg_eight
            (by decide)]
        decide +revert
      have hv_p8_7 : fundamentalDiscriminantChar 8 isFundamentalDiscr_eight (7 : ℤ) = 1 := by
        have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
        rw [show (7 : ℤ) = ((7 : ℕ) : ℤ) from rfl,
          fundamentalDiscriminantChar_natCast_eq_legendreSym isFundamentalDiscr_eight (by decide)]
        decide +revert
      refine ⟨fun h1 ↦ ⟨?_, ?_⟩, fun h3 ↦ ⟨?_, ?_⟩, fun h5 ↦ ⟨?_, ?_⟩, fun h7 ↦ ⟨?_, ?_⟩⟩
      · rw [heval_neg8 1 (hcast8 1 h1)]; exact_mod_cast hv_n8_1
      · rw [heval_pos8 1 (hcast8 1 h1)]; exact_mod_cast hv_p8_1
      · rw [heval_neg8 3 (hcast8 3 h3)]; exact_mod_cast hv_n8_3
      · rw [heval_pos8 3 (hcast8 3 h3)]; exact_mod_cast hv_p8_3
      · rw [heval_neg8 5 (hcast8 5 h5)]; exact_mod_cast hv_n8_5
      · rw [heval_pos8 5 (hcast8 5 h5)]; exact_mod_cast hv_p8_5
      · rw [heval_neg8 7 (hcast8 7 h7)]; exact_mod_cast hv_n8_7
      · rw [heval_pos8 7 (hcast8 7 h7)]; exact_mod_cast hv_p8_7
    have hχD_val : fundamentalDiscriminantChar (NumberField.discr K)
        (isFundamentalDiscr_discr hK) p = if p % 4 = 1 then 1 else -1 := by
      have hfd_eq : ∀ (D : ℤ) (hD : Int.IsFundamentalDiscr D), D = -4 →
          (fundamentalDiscriminantChar D hD (p : ZMod D.natAbs) : ℂ) = dirichletCharModFour p := by
        rintro _ hD rfl
        rw [dirichletCharModFour_eq_fundamentalDiscriminantCharCast]
        exact (fundamentalDiscriminantCharCast_apply hD (p : ZMod ((-4 : ℤ).natAbs))).symm
      have hcast_eq := hfd_eq (NumberField.discr K) (isFundamentalDiscr_discr hK) h4
      rw [oddPrime_ModFour_sign hp hp2] at hcast_eq
      split_ifs at hcast_eq ⊢ <;> exact_mod_cast hcast_eq
    rcases hmod8_cases with hp8 | hp8 | hp8 | hp8
    · have hp4 : p % 4 = 1 := by omega
      have hsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 :=
        (fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp (by rw [hχD_val, ite_eq_left hp4])
      obtain ⟨v₁, v₂, hne12, hv₁_mem, hv₂_mem, hall_mem⟩ :=
        exists_two_heightOneSpectrum_of_ncard_primesOver_eq_two hp hsplit
      let f1 : Fib := ⟨v₁, (hfib_iff v₁).mpr hv₁_mem⟩
      let f2 : Fib := ⟨v₂, (hfib_iff v₂).mpr hv₂_mem⟩
      have hf12 : f1 ≠ f2 := fun h ↦ hne12 (congrArg (fun z ↦ z.1) h)
      have hfin_fib : Finite Fib := by
        refine Finite.of_injective
          (fun x : Fib ↦ if x = f1 then (0 : Fin 2) else 1) fun x y hxy ↦ ?_
        rcases hall_mem x.1 ((hfib_iff x.1).mp x.2) with hx | hx <;>
          rcases hall_mem y.1 ((hfib_iff y.1).mp y.2) with hy | hy
        · exact Subtype.ext (hx.trans hy.symm)
        · exfalso
          have hx1 : x = f1 := Subtype.ext hx
          have hy2 : y ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hy.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hx1, hy2] at hxy
        · exfalso
          have hy1 : y = f1 := Subtype.ext hy
          have hx2 : x ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hx.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hy1, hx2] at hxy
        · exact Subtype.ext (hx.trans hy.symm)
      let _ := Fintype.ofFinite Fib
      have huniv_fib : (Finset.univ : Finset Fib) = {f1, f2} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact (hall_mem x.1 ((hfib_iff x.1).mp x.2)).imp (fun h ↦ Subtype.ext h)
          (fun h ↦ Subtype.ext h)
      have _ := liesOver_span_natCast_of_mem hp hv₁_mem
      have _ := liesOver_span_natCast_of_mem hp hv₂_mem
      have hN1 : Ideal.absNorm v₁.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₁,
          (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₁)).2, pow_one]
      have hN2 : Ideal.absNorm v₂.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₂,
          (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₂)).2, pow_one]
      have h8_dvd : 8 ∣ p - 1 := ⟨p / 8, by omega⟩
      obtain ⟨hneg8, hpos8⟩ := hχ8_vals.1 hp8
      rw [tprod_fintype, tprod_fintype, huniv_fib, Finset.prod_pair hf12, Finset.prod_pair hf12,
        hlocal_u_i v₁ hv₁_mem, hlocal_u_i v₂ hv₂_mem, hN1, hN2, ite_eq_left h8_dvd, hneg8, hpos8,
        one_mul, hsq_p]
      field_simp [hps_ne1, hp2s_ne1]; ring
    · have hp4 : p % 4 ≠ 1 := by omega
      have hinert := (fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp
        (by rw [hχD_val, ite_eq_right hp4])
      obtain ⟨v₀, hv₀_mem, hv₀_uniq⟩ := existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one
        hp hinert.2
      let huniq_fib : Unique Fib :=
        { default := ⟨v₀, (hfib_iff v₀).mpr hv₀_mem⟩
          uniq := fun ⟨v, hv⟩ ↦ Subtype.ext (hv₀_uniq v ((hfib_iff v).mp hv)) }
      have _ := liesOver_span_natCast_of_mem hp hv₀_mem
      have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
        rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hp_not_ram
        exact hp_not_ram hp
      have _ := PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp hp).irreducible
      have _ : Algebra.IsUnramifiedAt ℤ v₀.asIdeal := hunramIn v₀.asIdeal v₀.isPrime inferInstance
      have he1 : v₀.asIdeal.ramificationIdx ℤ = 1 :=
        Ideal.ramificationIdx_eq_one (R := ℤ) v₀.asIdeal
      have hf2 : v₀.asIdeal.inertiaDeg ℤ = 2 := by
        have hm := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK hp hinert.2 (v := v₀)
        rwa [he1, one_mul] at hm
      have hNv₀ : Ideal.absNorm v₀.asIdeal = p ^ 2 := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₀, hf2]
      have h8_dvd : 8 ∣ p ^ 2 - 1 := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
        refine ⟨t, ?_⟩
        have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        rw [hk, hsq, ht]
        omega
      obtain ⟨hneg8, hpos8⟩ := hχ8_vals.2.1 hp8
      let _ : Fintype Fib := Fintype.ofSubsingleton default
      rw [tprod_fintype, tprod_fintype, Finset.univ_unique, Finset.prod_singleton,
        Finset.prod_singleton, show (default : Fib).1 = v₀ from rfl]
      rw [hlocal_u_i v₀ hv₀_mem, hNv₀, ite_eq_left h8_dvd, hneg8, hpos8, one_mul, neg_one_mul,
        sub_neg_eq_add, nat_sq_cpow hp.pos (-s), nat_sq_cpow hp.pos (-(2 * s)),
        show 2 * (-s) = -(2 * s) by ring,
        show 2 * (-(2 * s)) = -(4 * s) by ring, hsq_p, hfourth_p]
      field_simp [hps_ne1, hps_add_ne0, hp4s_ne1]; ring
    · have hp4 : p % 4 = 1 := by omega
      have hsplit : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard = 2 :=
        (fundamentalDiscriminantChar_discr_eq_one_iff hK p).mp (by rw [hχD_val, ite_eq_left hp4])
      obtain ⟨v₁, v₂, hne12, hv₁_mem, hv₂_mem, hall_mem⟩ :=
        exists_two_heightOneSpectrum_of_ncard_primesOver_eq_two hp hsplit
      let f1 : Fib := ⟨v₁, (hfib_iff v₁).mpr hv₁_mem⟩
      let f2 : Fib := ⟨v₂, (hfib_iff v₂).mpr hv₂_mem⟩
      have hf12 : f1 ≠ f2 := fun h ↦ hne12 (congrArg (fun z ↦ z.1) h)
      have hfin_fib : Finite Fib := by
        refine Finite.of_injective
          (fun x : Fib ↦ if x = f1 then (0 : Fin 2) else 1) fun x y hxy ↦ ?_
        rcases hall_mem x.1 ((hfib_iff x.1).mp x.2) with hx | hx <;>
          rcases hall_mem y.1 ((hfib_iff y.1).mp y.2) with hy | hy
        · exact Subtype.ext (hx.trans hy.symm)
        · exfalso
          have hx1 : x = f1 := Subtype.ext hx
          have hy2 : y ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hy.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hx1, hy2] at hxy
        · exfalso
          have hy1 : y = f1 := Subtype.ext hy
          have hx2 : x ≠ f1 := fun h ↦
            hf12.symm (Subtype.ext (hx.symm.trans (congrArg (fun z ↦ z.1) h)))
          simp [hy1, hx2] at hxy
        · exact Subtype.ext (hx.trans hy.symm)
      let _ := Fintype.ofFinite Fib
      have huniv_fib : (Finset.univ : Finset Fib) = {f1, f2} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact (hall_mem x.1 ((hfib_iff x.1).mp x.2)).imp (fun h ↦ Subtype.ext h)
          (fun h ↦ Subtype.ext h)
      have _ := liesOver_span_natCast_of_mem hp hv₁_mem
      have _ := liesOver_span_natCast_of_mem hp hv₂_mem
      have hN1 : Ideal.absNorm v₁.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₁,
          (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₁)).2, pow_one]
      have hN2 : Ideal.absNorm v₂.asIdeal = p := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₂,
          (split_ramificationIdx_inertiaDeg_eq_one hK hp hsplit (v := v₂)).2, pow_one]
      have h8_ndvd : ¬ 8 ∣ p - 1 := fun ⟨t, ht⟩ ↦ by omega
      obtain ⟨hneg8, hpos8⟩ := hχ8_vals.2.2.1 hp8
      rw [tprod_fintype, tprod_fintype, huniv_fib, Finset.prod_pair hf12, Finset.prod_pair hf12,
        hlocal_u_i v₁ hv₁_mem, hlocal_u_i v₂ hv₂_mem, hN1, hN2, ite_eq_right h8_ndvd, hneg8, hpos8,
        neg_one_mul, sub_neg_eq_add, hsq_p]
      field_simp [hps_add_ne0, hp2s_ne1]; ring
    · have hp4 : p % 4 ≠ 1 := by omega
      have hinert := (fundamentalDiscriminantChar_discr_eq_neg_one_iff hK p).mp
        (by rw [hχD_val, ite_eq_right hp4])
      obtain ⟨v₀, hv₀_mem, hv₀_uniq⟩ := existsUnique_heightOneSpectrum_of_ncard_primesOver_eq_one
        hp hinert.2
      let huniq_fib : Unique Fib :=
        { default := ⟨v₀, (hfib_iff v₀).mpr hv₀_mem⟩
          uniq := fun ⟨v, hv⟩ ↦ Subtype.ext (hv₀_uniq v ((hfib_iff v).mp hv)) }
      have _ := liesOver_span_natCast_of_mem hp hv₀_mem
      have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(p : ℤ)}) := by
        rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hp_not_ram
        exact hp_not_ram hp
      have _ := PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp hp).irreducible
      have _ : Algebra.IsUnramifiedAt ℤ v₀.asIdeal := hunramIn v₀.asIdeal v₀.isPrime inferInstance
      have he1 : v₀.asIdeal.ramificationIdx ℤ = 1 :=
        Ideal.ramificationIdx_eq_one (R := ℤ) v₀.asIdeal
      have hf2 : v₀.asIdeal.inertiaDeg ℤ = 2 := by
        have hm := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK hp hinert.2 (v := v₀)
        rwa [he1, one_mul] at hm
      have hNv₀ : Ideal.absNorm v₀.asIdeal = p ^ 2 := by
        rw [absNorm_eq_pow_inertiaDeg_of_liesOver hp v₀, hf2]
      have h8_dvd : 8 ∣ p ^ 2 - 1 := by
        obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
        refine ⟨t, ?_⟩
        have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
        rw [hk, hsq, ht]
        omega
      obtain ⟨hneg8, hpos8⟩ := hχ8_vals.2.2.2 hp8
      let _ : Fintype Fib := Fintype.ofSubsingleton default
      rw [tprod_fintype, tprod_fintype, Finset.univ_unique, Finset.prod_singleton,
        Finset.prod_singleton, show (default : Fib).1 = v₀ from rfl]
      rw [hlocal_u_i v₀ hv₀_mem, hNv₀, ite_eq_left h8_dvd, hneg8, hpos8, neg_one_mul,
        sub_neg_eq_add, one_mul, nat_sq_cpow hp.pos (-s), nat_sq_cpow hp.pos (-(2 * s)),
        show 2 * (-s) = -(2 * s) by ring,
        show 2 * (-(2 * s)) = -(4 * s) by ring, hsq_p, hfourth_p]
      field_simp [hps_ne1, hps_add_ne0, hp4s_ne1]; ring
  let F_i : ℂ → ℂ := fun s ↦
    (DirichletCharacter.LFunction χ_neg8 s * DirichletCharacter.LFunction χ_pos8 s *
        (TauCeti.LFunctions.dedekindZetaC K (2 * s))⁻¹) *
      (∏ᶠ (v : HeightOneSpectrum (𝓞 K)) (_ : (2 : 𝓞 K) ∈ v.asIdeal),
        unitTwistedLocalFactor u_i v s) *
      twoZetaFactor K s
  have hχ_neg8_ne : χ_neg8 ≠ 1 :=
    (fundamentalDiscriminantCharCast_eq_one_iff isFundamentalDiscr_neg_eight).not.mpr (by decide)
  have hχ_pos8_ne : χ_pos8 ≠ 1 :=
    (fundamentalDiscriminantCharCast_eq_one_iff isFundamentalDiscr_eight).not.mpr (by decide)
  have hF_anal : AnalyticOnNhd ℂ F_i {s : ℂ | 1 / 2 < s.re} := fun s hs ↦ by
    have hs0 : 0 < s.re := by linarith [show 1 / 2 < s.re from hs]
    have hL1 := (DirichletCharacter.differentiable_LFunction hχ_neg8_ne)
      |>.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    have hL2 := (DirichletCharacter.differentiable_LFunction hχ_pos8_ne)
      |>.differentiableOn.analyticOnNhd isOpen_univ s (Set.mem_univ s)
    exact ((((hL1.mul hL2).mul (analyticOnNhd_inv_dedekindZetaC_two_mul K s hs)).mul
      (analyticOnNhd_unitTwistedDyadic u_i s (Set.mem_univ s))).mul
      (analyticOnNhd_twoZetaFactor K s hs0))
  refine ⟨u_i, F_i, hu_i2, hu_vanish, hF_anal, fun s hs ↦ ⟨?_, hId hs⟩⟩
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hs2_pos : 0 < (2 * s).re := zero_lt_one.trans hs2
  have hs2_ne1 : 2 * s ≠ 1 := fun h ↦ by rw [h] at hs2; simp at hs2
  rw [hId hs]
  dsimp only [F_i]
  rw [NumberField.Hecke.dedekindZetaC_eq_dedekindZetaCont (K := K) hs2_pos hs2_ne1,
    NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re (K := K) hs2, div_eq_mul_inv]

/-- **Dyadic local-factor trichotomy (`thesis.tex`, lines 650–655)**: in any quadratic number field
$K$, at every prime $\mathfrak{p}$ above $2$, $g_{\mathfrak{p}}(s)$ equals $1 + 2^{-2s} +
2 \cdot 2^{-3s}$ if $2$ splits, $1 + 3 \cdot 4^{-2s} + 4 \cdot 4^{-3s}$ if $2$ is inert, and
$1 + 2^{-2s} + 2 \cdot 2^{-4s} + 4 \cdot 2^{-5s}$ if $2$ ramifies. -/
theorem localFactor_dyadic_cases (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {v : HeightOneSpectrum (𝓞 K)} (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (s : ℂ) :
    (((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 2 →
        localFactor v s = 1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-3 * s)) ∧
      ((2 ∉ NumberField.ramifiedPrimes K ∧
          ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1) →
        localFactor v s = 1 + 3 * (4 : ℂ) ^ (-2 * s) + 4 * (4 : ℂ) ^ (-3 * s)) ∧
      (2 ∈ NumberField.ramifiedPrimes K →
        localFactor v s =
          1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s)) := by
  have _ : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) :=
    liesOver_span_natCast_of_mem Nat.prime_two hv
  refine ⟨fun hsplit ↦ ?_, fun ⟨hunram, h1⟩ ↦ ?_, fun hram ↦ ?_⟩
  · obtain ⟨he1, hf1⟩ := split_ramificationIdx_inertiaDeg_eq_one hK Nat.prime_two hsplit (v := v)
    have hN : Ideal.absNorm v.asIdeal = 2 := by
      rw [absNorm_eq_pow_inertiaDeg_of_liesOver Nat.prime_two v, hf1, pow_one]
    rw [localFactor_split_two hv he1 hf1 s, hN, Nat.cast_ofNat]
  · have hunramIn : Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(2 : ℤ)}) := by
      rw [NumberField.mem_ramifiedPrimes_iff, not_and, not_not] at hunram
      exact hunram Nat.prime_two
    have _ := PrincipalIdealRing.isMaximal_of_irreducible
      (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
    have _ : Algebra.IsUnramifiedAt ℤ v.asIdeal := hunramIn v.asIdeal v.isPrime inferInstance
    have he1 : v.asIdeal.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one (R := ℤ) v.asIdeal
    have hf2 : v.asIdeal.inertiaDeg ℤ = 2 := by
      have hm := nonsplit_ramificationIdx_mul_inertiaDeg_eq_two hK Nat.prime_two h1 (v := v)
      rwa [he1, one_mul] at hm
    have hN : Ideal.absNorm v.asIdeal = 4 := by
      rw [absNorm_eq_pow_inertiaDeg_of_liesOver Nat.prime_two v, hf2]; norm_num
    rw [localFactor_inert_two hv he1 hf2 s, hN, show ((4 : ℕ) : ℂ) = 4 by norm_num]
  · exact localFactor_of_mem_ramifiedPrimes_two hK hram hv s

/-- **Section 9 Special Cases Theorem (`thesis.tex`, lines 638–657)**: for **every** imaginary
quadratic number field $K$ with odd class number (including $\mathbb{Q}(i)$,
$\mathbb{Q}(\sqrt{-2})$, and $\mathbb{Q}(\sqrt{-3})$), the cumulative count $a_K(n)$ satisfies
$$a_K(n) = C n + o(n), \qquad
C = \frac{\mathfrak{d}_K^{-5/2} \pi h_K}{w_K \zeta_K(2)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}},$$
with $0 < C$ and $g_{\mathfrak{p}}(s)$ given by the split/inert/ramified-$2$ formulas of
`localFactor_dyadic_cases`. -/
theorem quadExtCountLE_asymptotic_imaginary_odd_classNumber (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (hodd : Odd (NumberField.classNumber K)) :
    let C : ℝ :=
      (((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) * Real.pi *
          (NumberField.classNumber K : ℝ) /
          ((torsionOrder K : ℝ) * (NumberField.dedekindZeta K 2).re)) *
        dyadicEulerFactorAtOne K
    0 < C ∧
      C = (1 / (2 * ((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
          (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
          dyadicEulerFactorAtOne K ∧
      ((fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ (v : HeightOneSpectrum (𝓞 K)), (2 : 𝓞 K) ∈ v.asIdeal → ∀ s : ℂ,
        (((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 2 →
            localFactor v s = 1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-3 * s)) ∧
          ((2 ∉ NumberField.ramifiedPrimes K ∧
              ((Ideal.span {(2 : ℤ)}).primesOver (𝓞 K)).ncard = 1) →
            localFactor v s = 1 + 3 * (4 : ℂ) ^ (-2 * s) + 4 * (4 : ℂ) ^ (-3 * s)) ∧
          (2 ∈ NumberField.ramifiedPrimes K →
            localFactor v s =
              1 + (2 : ℂ) ^ (-2 * s) + 2 * (2 : ℂ) ^ (-4 * s) + 4 * (2 : ℂ) ^ (-5 * s)) := by
  intro C
  have hd_pos_nat : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hd_pos : 0 < ((NumberField.discr K).natAbs : ℝ) := by exact_mod_cast hd_pos_nat
  have hC_eq : C = (1 / 2 : ℝ) * ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ) *
      (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
      dyadicEulerFactorAtOne K := by
    dsimp only [C]
    have hres := (dedekindZeta_residue_imaginary_quadratic K hK).2.2.2
    have habs_eq : |(NumberField.discr K : ℝ)| = ((NumberField.discr K).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hsqrt : Real.sqrt ((NumberField.discr K).natAbs : ℝ) =
        ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) :=
      Real.sqrt_eq_rpow _
    have hrpow_comb : ((NumberField.discr K).natAbs : ℝ) ^ (-2 : ℝ) /
        ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) =
        ((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) := by
      rw [← Real.rpow_sub hd_pos]; norm_num
    have hw_ne : (torsionOrder K : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (torsionOrder_pos K).ne'
    have hζ2_ne : (NumberField.dedekindZeta K 2).re ≠ 0 := (dedekindZeta_two_re_pos K).ne'
    have hsq_ne : ((NumberField.discr K).natAbs : ℝ) ^ ((1 / 2 : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hd_pos _).ne'
    rw [hres, habs_eq, hsqrt, ← hrpow_comb]
    field_simp [hw_ne, hζ2_ne, hsq_ne]
  have hC_alt : C = (1 / (2 * ((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
      (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
      dyadicEulerFactorAtOne K := by
    rw [hC_eq, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hd_pos.le,
      Real.rpow_natCast]
    ring
  have hd_entire : AnalyticOnNhd ℂ
      (fun s : ℂ ↦ ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s)) Set.univ :=
    (Differentiable.differentiableOn fun s ↦
      (((differentiableAt_const (-2 : ℂ)).mul differentiableAt_id).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr hd_pos_nat.ne')))).analyticOnNhd isOpen_univ
  have hasymp : 0 < C ∧
      ((fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ)) := by
    rw [hC_eq]
    by_cases h4 : NumberField.discr K = -4
    · obtain ⟨u_i, F_i, _, hu_vanish, hF_anal, hF_eq⟩ :=
        gaussian_unitSignedCountingFunction_eq_LFunction_mul K hK h4
      let H : ℂ → ℂ := fun s ↦
        (1 / 2 : ℂ) * ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) * F_i s -
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s)
      have hH_anal : AnalyticOnNhd ℂ H {s : ℂ | 1 ≤ s.re} := fun s hs ↦ by
        have hs12 : s ∈ {z : ℂ | 1 / 2 < z.re} :=
          show 1 / 2 < s.re by linarith [show 1 ≤ s.re from hs]
        exact (((analyticAt_const.mul (hd_entire s (Set.mem_univ s))).mul
          (hF_anal s hs12)).sub (hd_entire s (Set.mem_univ s)))
      refine quadExtCountLE_asymptotic_of_countingFunction_eq
        (finite_quadExtAbsDiscr_fiber_of_isTotallyComplex hodd) (by norm_num) hH_anal
        fun s hs ↦ ?_
      obtain ⟨hsum, heq⟩ := countingFunction_eq_of_unitSignGenerator hodd u_i hu_vanish hs
      refine ⟨hsum, ?_⟩
      rw [heq, simplifiedCountingFunction_eq_eulerProduct hs,
        ← simplifiedCountingCont_eq_eulerProduct K hs, ← (hF_eq s hs).1]
      dsimp only [H]
      push_cast; ring
    · let H : ℂ → ℂ := fun s ↦
        (1 / 2 : ℂ) * ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s) *
            signedCountingCont K hK s -
          ((NumberField.discr K).natAbs : ℂ) ^ (-2 * s)
      have hH_anal : AnalyticOnNhd ℂ H {s : ℂ | 1 ≤ s.re} := fun s hs ↦ by
        have hs12 : s ∈ {z : ℂ | 1 / 2 < z.re} :=
          show 1 / 2 < s.re by linarith [show 1 ≤ s.re from hs]
        exact (((analyticAt_const.mul (hd_entire s (Set.mem_univ s))).mul
          (analyticOnNhd_signedCountingCont K hK h4 s hs12)).sub
          (hd_entire s (Set.mem_univ s)))
      refine quadExtCountLE_asymptotic_of_countingFunction_eq
        (finite_quadExtAbsDiscr_fiber_of_isTotallyComplex hodd) (by norm_num) hH_anal
        fun s hs ↦ ?_
      obtain ⟨hsum, heq⟩ := countingFunction_eq_of_isTotallyComplex_of_odd_classNumber
        hK hodd h4 hs
      refine ⟨hsum, ?_⟩
      rw [heq, simplifiedCountingFunction_eq_eulerProduct hs,
        ← simplifiedCountingCont_eq_eulerProduct K hs,
        ← signedCountingCont_eq_signedCountingFunction K hK hs]
      dsimp only [H]
      push_cast; ring
  exact ⟨hasymp.1, hC_alt, hasymp.2, fun v hv s ↦ localFactor_dyadic_cases K hK hv s⟩

end SectionNineSpecialCases

/-! ### Introduction & Section 8, Theorem `\label{main}` (`thesis.tex`, lines 57–67, 621–631) -/

section MainImaginaryTheorem

/-- **Theorem `\label{main}` (`thesis.tex`, lines 57–67 and 621–631)**: for an imaginary quadratic
number field $K$ of discriminant $-p$ where $p > 3$ is a prime with $p \equiv 3 \pmod 4$,
$$a_K(n) = C n + o(n)$$
where $C > 0$ satisfies both formulas of `thesis.tex`:
$$C = \frac{1}{2 \mathfrak{d}_K^2} \frac{\mathrm{Res}_{s=1} \zeta_K(s)}{\zeta_K(2)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}
= \frac{\mathfrak{d}_K^{-5/2} \pi h_K}{2 \zeta_K(2)}
\prod_{\mathfrak{p} \mid 2} \frac{g_{\mathfrak{p}}(1)}{1 + N(\mathfrak{p})^{-1}}.$$ -/
theorem quadExtCountLE_asymptotic_main (K : Type) [Field K] [NumberField K]
    [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hp4 : p % 4 = 3) (hdisc : NumberField.discr K = -(p : ℤ)) :
    let C : ℝ :=
      (1 / (2 * ((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
        (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K
    0 < C ∧
      C = (((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) * Real.pi *
          (NumberField.classNumber K : ℝ) /
          (2 * (NumberField.dedekindZeta K 2).re)) *
        dyadicEulerFactorAtOne K ∧
      (fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  intro C
  obtain ⟨hodd, h4, h3, _⟩ :=
    imaginary_quadratic_odd_classNumber_of_prime_discr K hK hp hp3 hp4 hdisc
  have hw2 : torsionOrder K = 2 :=
    (dedekindZeta_residue_imaginary_quadratic_of_discr_ne K hK h4 h3).1
  obtain ⟨hpos9, halt9, ho9, _⟩ :=
    quadExtCountLE_asymptotic_imaginary_odd_classNumber K hK hodd
  rw [hw2, Nat.cast_ofNat] at hpos9 halt9 ho9
  have hC9 : (((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) * Real.pi *
      (NumberField.classNumber K : ℝ) / (2 * (NumberField.dedekindZeta K 2).re)) *
    dyadicEulerFactorAtOne K = C := halt9
  rw [hC9] at hpos9 ho9
  exact ⟨hpos9, hC9.symm, ho9⟩

/-- Concrete `QuadraticAlgebra ℚ (d : ℚ) 0` ($d = -p$) instantiation of **Theorem `\label{main}`**
(`thesis.tex`, lines 57–67 and 621–631) for any prime $p > 3$ with $p \equiv 3 \pmod 4$. -/
theorem quadExtCountLE_asymptotic_main_quadraticAlgebra {p : ℕ} (hp : p.Prime)
    (hp3 : 3 < p) (hp4 : p % 4 = 3) :
    let d : ℤ := -(p : ℤ)
    let _ : Fact (¬ IsSquare d) :=
      ⟨fun ⟨r, hr⟩ ↦ by
        dsimp only [d] at hr
        nlinarith [Nat.cast_pos (α := ℤ).mpr hp.pos]⟩
    let K := QuadraticAlgebra ℚ (d : ℚ) 0
    let C : ℝ :=
      (1 / (2 * ((NumberField.discr K).natAbs : ℝ) ^ (2 : ℕ))) *
        (NumberField.dedekindZeta_residue K / (NumberField.dedekindZeta K 2).re) *
        dyadicEulerFactorAtOne K
    NumberField.discr K = -(p : ℤ) ∧
      0 < C ∧
      C = (((NumberField.discr K).natAbs : ℝ) ^ (-(5 / 2 : ℝ)) * Real.pi *
          (NumberField.classNumber K : ℝ) /
          (2 * (NumberField.dedekindZeta K 2).re)) *
        dyadicEulerFactorAtOne K ∧
      (fun n : ℕ ↦ (quadExtCountLE K n : ℝ) - C * (n : ℝ)) =o[atTop] fun n : ℕ ↦ (n : ℝ) := by
  let d : ℤ := -(p : ℤ)
  let _ : Fact (¬ IsSquare d) :=
    ⟨fun ⟨r, hr⟩ ↦ by
      dsimp only [d] at hr
      nlinarith [Nat.cast_pos (α := ℤ).mpr hp.pos]⟩
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have hsf : Squarefree d := by
    dsimp only [d]
    rw [← Int.squarefree_natAbs, Int.natAbs_neg, Int.natAbs_natCast]
    exact hp.squarefree
  have hmod1 : d % 4 = 1 := by dsimp only [d]; omega
  have hdisc : NumberField.discr K = -(p : ℤ) :=
    QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf hmod1
  have htc : IsTotallyComplex K := QuadraticAlgebra.isTotallyComplex_iff.mpr (by
    dsimp only [d]
    exact Int.cast_lt_zero.mpr (neg_lt_zero.mpr (Nat.cast_pos.mpr hp.pos)))
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  obtain ⟨hpos, hC2, ho⟩ := quadExtCountLE_asymptotic_main K hK hp hp3 hp4 hdisc
  exact ⟨hdisc, hpos, hC2, ho⟩

end MainImaginaryTheorem

end Papers.arxiv_2109_09848

end
