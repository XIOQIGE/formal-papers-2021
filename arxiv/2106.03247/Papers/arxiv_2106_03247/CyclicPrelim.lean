module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaul Zemel, "Integral Bases and Invariant
   Vectors for Weil Representations", arXiv:2106.03247, https://arxiv.org/abs/2106.03247, DOI:
   https://doi.org/10.1007/s40993-022-00413-x. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilCongruence
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.RingTheory.SimpleModule.Basic
public import Papers.arxiv_2106_03247.Basic
public import TauCeti.Data.ZMod.Divisibility
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Dyadic.Classification
public import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.Classification
public import TauCeti.RepresentationTheory.Subrepresentation

import Mathlib.Data.ZMod.Aut
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Preliminaries for Cyclic Discriminant Form Decomposition (Theorem 2.8)

Group-theoretic, arithmetic, orthogonal-group, and linear-algebraic preliminaries for the
irreducible decomposition of Weil representations of cyclic discriminant forms (Section 2,
Theorem 2.8 `\label{cycdecom}` of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations*, `arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra

universe u

/-! ## Cyclic subgroups and Zemel's isotropy criterion -/

section CyclicSubgroups

variable (D : FiniteQuadraticModule.{u})

/-- The subgroup of `D` annihilated by multiplication by `M` (unique subgroup of size `M` when
`D` is cyclic and `M ∣ Nat.card D`). -/
def cyclicSubgroup (M : ℕ) : AddSubgroup D :=
  (nsmulAddMonoidHom (α := D) M).ker

/-- Definitional formula for `cyclicSubgroup`. -/
theorem cyclicSubgroup_def (M : ℕ) :
    cyclicSubgroup D M = (nsmulAddMonoidHom (α := D) M).ker := rfl

/-- Membership criterion for `cyclicSubgroup D M`. -/
@[simp] theorem mem_cyclicSubgroup_iff (M : ℕ) (x : D) :
    x ∈ cyclicSubgroup D M ↔ M • x = 0 := Iff.rfl

/-- For `M ∣ Nat.card D` in cyclic `D`, `cyclicSubgroup D M` has cardinality `M`. -/
theorem card_cyclicSubgroup [IsAddCyclic D] {M : ℕ} (hM : M ∣ Nat.card D) :
    Nat.card (cyclicSubgroup D M) = M := by
  rw [cyclicSubgroup_def, IsAddCyclic.card_nsmulAddMonoidHom_ker D M, Nat.gcd_eq_right hM]

/-- Every subgroup of cyclic `D` equals `cyclicSubgroup D (Nat.card H)`. -/
theorem eq_cyclicSubgroup_card [IsAddCyclic D] (H : AddSubgroup D) :
    H = cyclicSubgroup D (Nat.card H) := by
  rw [IsAddCyclic.addSubgroup_eq_iff_card_eq,
    card_cyclicSubgroup D (AddSubgroup.card_addSubgroup_dvd_card H)]

/-- `cyclicSubgroup D 1 = ⊥`. -/
@[simp] theorem cyclicSubgroup_one : cyclicSubgroup D 1 = ⊥ := by
  ext x; simp

/-- `cyclicSubgroup D (Nat.card D) = ⊤`. -/
@[simp] theorem cyclicSubgroup_natCard : cyclicSubgroup D (Nat.card D) = ⊤ := by
  ext x; simp [card_nsmul_eq_zero']

/-- Order inclusion between `cyclicSubgroup D M₁` and `cyclicSubgroup D M₂`. -/
theorem cyclicSubgroup_le_iff [IsAddCyclic D] {M₁ M₂ : ℕ}
    (hM₁ : M₁ ∣ Nat.card D) (hM₂ : M₂ ∣ Nat.card D) :
    cyclicSubgroup D M₁ ≤ cyclicSubgroup D M₂ ↔ M₁ ∣ M₂ := by
  rw [IsAddCyclic.addSubgroup_le_iff_card_dvd, card_cyclicSubgroup D hM₁, card_cyclicSubgroup D hM₂]

/-- Join of cyclic subgroups corresponds to `Nat.lcm`. -/
theorem cyclicSubgroup_sup [IsAddCyclic D] {M₁ M₂ : ℕ}
    (hM₁ : M₁ ∣ Nat.card D) (hM₂ : M₂ ∣ Nat.card D) :
    cyclicSubgroup D M₁ ⊔ cyclicSubgroup D M₂ = cyclicSubgroup D (Nat.lcm M₁ M₂) := by
  have hlcm : Nat.lcm M₁ M₂ ∣ Nat.card D := Nat.lcm_dvd hM₁ hM₂
  refine le_antisymm (sup_le ((cyclicSubgroup_le_iff D hM₁ hlcm).mpr (Nat.dvd_lcm_left _ _))
    ((cyclicSubgroup_le_iff D hM₂ hlcm).mpr (Nat.dvd_lcm_right _ _))) ?_
  set S := cyclicSubgroup D M₁ ⊔ cyclicSubgroup D M₂
  have hSdvd : Nat.card S ∣ Nat.card D := AddSubgroup.card_addSubgroup_dvd_card S
  rw [eq_cyclicSubgroup_card D S, cyclicSubgroup_le_iff D hlcm hSdvd]
  refine Nat.lcm_dvd ?_ ?_
  · rw [← cyclicSubgroup_le_iff D hM₁ hSdvd, ← eq_cyclicSubgroup_card D S]; exact le_sup_left
  · rw [← cyclicSubgroup_le_iff D hM₂ hSdvd, ← eq_cyclicSubgroup_card D S]; exact le_sup_right

/-- In cyclic `D`, `(nsmulAddMonoidHom M).range = cyclicSubgroup D (Nat.card D / M)`. -/
theorem range_nsmul_eq_cyclicSubgroup [IsAddCyclic D] {M : ℕ} (hM : M ∣ Nat.card D) :
    (nsmulAddMonoidHom (α := D) M).range = cyclicSubgroup D (Nat.card D / M) := by
  rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, IsAddCyclic.card_nsmulAddMonoidHom_range,
    Nat.gcd_eq_right hM, card_cyclicSubgroup D (Nat.div_dvd_of_dvd hM)]

/-- For nondegenerate cyclic `D` and `M ∣ Nat.card D`, `H_M⊥ = H_{Nat.card D / M}`. -/
theorem orthogonalComplement_cyclicSubgroup [IsAddCyclic D] (hD : D.IsNondegenerate) {M : ℕ}
    (hM : M ∣ Nat.card D) :
    D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) =
      cyclicSubgroup D (Nat.card D / M) := by
  have hle : cyclicSubgroup D (Nat.card D / M) ≤
      D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) := by
    rw [← range_nsmul_eq_cyclicSubgroup D hM]
    rintro _ ⟨z, rfl⟩
    rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    intro x hx
    rw [D.toFiniteBilinearModule.pairing_comm, nsmulAddMonoidHom_apply, map_nsmul,
      D.toFiniteBilinearModule.pairing_comm, ← map_nsmul,
      (mem_cyclicSubgroup_iff D M x).mp hx, map_zero]
  refine (AddSubgroup.eq_of_le_of_card_ge hle ?_).symm
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    D.toFiniteBilinearModule hD (cyclicSubgroup D M)
  rw [card_cyclicSubgroup D hM] at hmul
  have hM0 : 0 < M := Nat.pos_of_dvd_of_pos hM Nat.card_pos
  have hcard : Nat.card (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M)) =
      Nat.card D / M := Nat.eq_div_of_mul_eq_right hM0.ne' hmul
  rw [hcard, card_cyclicSubgroup D (Nat.div_dvd_of_dvd hM)]

private lemma quadratic_nsmul_mul_card_of_gen {D : FiniteQuadraticModule.{u}}
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) {m : ℕ}
    (hm : (2 * m) • D.quadratic γ = 0) (hD : D.IsNondegenerate) : Nat.card D ∣ m := by
  have hordγ : addOrderOf γ = Nat.card D := by rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top]
  rw [← hordγ, addOrderOf_dvd_iff_nsmul_eq_zero]
  refine FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero _ hD fun y ↦ ?_
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top y)
  rw [FiniteBilinearModule.pairing_nsmul_left, map_zsmul, ← D.polar_eq_pairing,
    QuadraticMap.polar_self, smul_comm, ← mul_nsmul', mul_comm m 2, hm, zsmul_zero]

/-- Additive order of `D.quadratic γ` for a generator `γ` of nondegenerate cyclic `D`. -/
theorem addOrderOf_quadratic_generator {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) :
    addOrderOf (D.quadratic γ) = if Even (Nat.card D) then 2 * Nat.card D else Nat.card D := by
  have hordγ : addOrderOf γ = Nat.card D := by rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top]
  have hdvdN : Nat.card D ∣ addOrderOf (D.quadratic γ) := by
    rw [← hordγ, addOrderOf_dvd_iff_nsmul_eq_zero]
    refine FiniteBilinearModule.IsNondegenerate.eq_zero_of_forall_pairing_eq_zero _ hD fun y ↦ ?_
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top y)
    rw [FiniteBilinearModule.pairing_nsmul_left, map_zsmul, D.toFiniteBilinearModule.pairing_comm,
      smul_comm, ← D.polar_eq_pairing, QuadraticMap.polar_self, ← mul_nsmul', mul_comm, mul_nsmul',
      addOrderOf_nsmul_eq_zero, smul_zero, zsmul_zero]
  by_cases hev : Even (Nat.card D)
  · rw [ite_eq_left hev]; obtain ⟨m, hm⟩ := hev
    have hNpos : 0 < Nat.card D := Nat.card_pos
    have hne : Nat.card D • D.quadratic γ ≠ 0 := fun h0 ↦ by
      have hm2 : 2 * m = Nat.card D := by omega
      have hle := Nat.le_of_dvd (by omega)
        (quadratic_nsmul_mul_card_of_gen hγ (hm2 ▸ h0) hD)
      omega
    obtain ⟨r, hr⟩ := hdvdN
    have hr2 : r ∣ 2 := (Nat.mul_dvd_mul_iff_left Nat.card_pos).mp <| by
      rw [← hr, mul_comm (Nat.card D) 2]
      exact addOrderOf_dvd_of_nsmul_eq_zero (D.two_mul_natCard_nsmul_quadratic γ)
    rcases (Nat.dvd_prime Nat.prime_two).mp hr2 with rfl | rfl
    · exact absurd (by simpa [hr] using addOrderOf_nsmul_eq_zero (D.quadratic γ)) hne
    · rw [hr, mul_comm]
  · rw [ite_eq_right hev]
    exact Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero
      (D.natCard_nsmul_quadratic_of_odd (Nat.not_even_iff_odd.mp hev) γ)) hdvdN

/-- **Zemel's isotropy criterion** for cyclic discriminant forms: for `M ∣ N`, `H_M` is
quadratically isotropic iff `M ^ 2 ∣ N` and `(N / M ^ 2) % 2 = N % 2`. -/
theorem isIsotropic_cyclicSubgroup_iff [IsAddCyclic D] (hD : D.IsNondegenerate) {M : ℕ}
    (hM : M ∣ Nat.card D) :
    D.IsIsotropic (cyclicSubgroup D M) ↔
      M ^ 2 ∣ Nat.card D ∧ (Nat.card D / M ^ 2) % 2 = Nat.card D % 2 := by
  set N := Nat.card D; have hNpos : 0 < N := Nat.card_pos
  have hMpos : 0 < M := Nat.pos_of_dvd_of_pos hM hNpos
  obtain ⟨γ, hγ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D)
  have hordγ : addOrderOf γ = N := by rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top]
  have hq : ∀ K, N = M ^ 2 * K → D.quadratic ((M * K) • γ) = (K * N) • D.quadratic γ :=
    fun K hK ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℤ, D.quadratic.map_smul, hK,
        show ((M * K : ℕ) : ℤ) * ((M * K : ℕ) : ℤ) = ((K * (M ^ 2 * K) : ℕ) : ℤ) by
          push_cast; ring, natCast_zsmul]
  constructor
  · intro hiso
    have hle : cyclicSubgroup D M ≤ cyclicSubgroup D (N / M) := by
      rw [← orthogonalComplement_cyclicSubgroup D hD hM]; exact hiso.le_orthogonalComplement D
    have hsq : M ^ 2 ∣ N := by
      rw [sq]; exact (Nat.dvd_div_iff_mul_dvd hM).mp
        ((cyclicSubgroup_le_iff D hM (Nat.div_dvd_of_dvd hM)).mp hle)
    refine ⟨hsq, ?_⟩; obtain ⟨K, hK⟩ := hsq
    rw [show N / M ^ 2 = K by rw [hK, Nat.mul_div_cancel_left _ (pow_pos hMpos 2)]]
    by_cases hNeven : Even N
    · rw [Nat.even_iff.mp hNeven]; by_contra hKodd
      have hq0 := D.isIsotropic_def.mp hiso ((M * K) • γ) <| by
        rw [mem_cyclicSubgroup_iff, smul_smul, show M * (M * K) = N by rw [hK]; ring,
          card_nsmul_eq_zero']
      rw [hq K hK] at hq0
      have hord := addOrderOf_quadratic_generator hD hγ; rw [ite_eq_left hNeven] at hord
      have h2K := (Nat.mul_dvd_mul_iff_right hNpos).mp
        (hord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hq0)
      omega
    · have hNodd : Odd N := Nat.not_even_iff_odd.mp hNeven
      rw [Nat.odd_iff.mp (Nat.odd_mul.mp (hK ▸ hNodd)).2, Nat.odd_iff.mp hNodd]
  · rintro ⟨⟨K, hK⟩, hpar⟩
    rw [show N / M ^ 2 = K by rw [hK, Nat.mul_div_cancel_left _ (pow_pos hMpos 2)]] at hpar
    have hKpos : 0 < K := Nat.pos_of_mul_pos_left (hK ▸ hNpos)
    have heq_sub : AddSubgroup.zmultiples ((M * K) • γ) = cyclicSubgroup D M := by
      rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, card_cyclicSubgroup D hM, Nat.card_zmultiples,
        ← Nat.cast_smul_eq_nsmul ℤ, addOrderOf_zsmul, hordγ, Int.natAbs_natCast,
        Nat.gcd_eq_right (by rw [hK, sq]; exact ⟨M, by ring⟩),
        show N / (M * K) = M by rw [hK, sq, show M * M * K = (M * K) * M by ring]; exact
          Nat.mul_div_cancel_left M (mul_pos hMpos hKpos)]
    rw [← heq_sub, isIsotropic_zmultiples_iff, isIsotropicElem_def, hq K hK]
    by_cases hNeven : Even N
    · obtain ⟨q, rfl⟩ : 2 ∣ K := by have := Nat.even_iff.mp hNeven; omega
      rw [show 2 * q * N = q * (2 * N) by ring, mul_nsmul', D.two_mul_natCard_nsmul_quadratic,
        smul_zero]
    · rw [mul_nsmul', D.natCard_nsmul_quadratic_of_odd (Nat.not_even_iff_odd.mp hNeven) γ,
        smul_zero]

/-- If `H_{M₁}` and `H_{M₂}` are isotropic in nondegenerate cyclic `D`, so is `H_{lcm M₁ M₂}`. -/
theorem isIsotropic_cyclicSubgroup_lcm [IsAddCyclic D] (hD : D.IsNondegenerate) {M₁ M₂ : ℕ}
    (hM₁ : M₁ ∣ Nat.card D) (hM₂ : M₂ ∣ Nat.card D)
    (h₁ : D.IsIsotropic (cyclicSubgroup D M₁)) (h₂ : D.IsIsotropic (cyclicSubgroup D M₂)) :
    D.IsIsotropic (cyclicSubgroup D (Nat.lcm M₁ M₂)) := by
  set N := Nat.card D; have hN0 : N ≠ 0 := Nat.card_pos.ne'
  have hM₁0 : M₁ ≠ 0 := (Nat.pos_of_dvd_of_pos hM₁ Nat.card_pos).ne'
  have hM₂0 : M₂ ≠ 0 := (Nat.pos_of_dvd_of_pos hM₂ Nat.card_pos).ne'
  have hlcm : Nat.lcm M₁ M₂ ∣ N := Nat.lcm_dvd hM₁ hM₂
  have hlcm0 : Nat.lcm M₁ M₂ ≠ 0 := Nat.lcm_ne_zero hM₁0 hM₂0
  rw [isIsotropic_cyclicSubgroup_iff D hD hlcm]
  rw [isIsotropic_cyclicSubgroup_iff D hD hM₁] at h₁
  rw [isIsotropic_cyclicSubgroup_iff D hD hM₂] at h₂
  have h2f₁ := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hM₁0) hN0).mpr h₁.1
  have h2f₂ := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hM₂0) hN0).mpr h₂.1
  have hsq : Nat.lcm M₁ M₂ ^ 2 ∣ N := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hlcm0) hN0).mp
    fun p ↦ by
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcm hM₁0 hM₂0,
        Finsupp.sup_apply, mul_max_of_nonneg _ _ (by decide)]
      exact max_le (by simpa [Nat.factorization_pow] using h2f₁ p)
        (by simpa [Nat.factorization_pow] using h2f₂ p)
  refine ⟨hsq, ?_⟩
  by_cases hNeven : Even N
  · rw [Nat.even_iff.mp hNeven]
    have h2 : ∀ {M : ℕ}, M ≠ 0 → M ^ 2 ∣ N → (N / M ^ 2) % 2 = 0 →
        2 * M.factorization 2 + 1 ≤ N.factorization 2 := fun {M} hM0 ⟨K, hK⟩ hev ↦ by
      obtain ⟨r, rfl⟩ : 2 ∣ K := Nat.dvd_of_mod_eq_zero <| by
        rwa [hK, Nat.mul_div_cancel_left _ (pow_pos hM0.bot_lt 2)] at hev
      have hf := ((Nat.factorization_le_iff_dvd (mul_ne_zero two_ne_zero (pow_ne_zero 2 hM0))
        hN0).mpr ⟨r, by rw [hK]; ring⟩) 2
      rw [Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hM0), Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_pow, Finsupp.smul_apply,
        smul_eq_mul] at hf; omega
    have hlt₁ := h2 hM₁0 h₁.1 (h₁.2.trans (Nat.even_iff.mp hNeven))
    have hlt₂ := h2 hM₂0 h₂.1 (h₂.2.trans (Nat.even_iff.mp hNeven))
    have h2dvd : 2 * Nat.lcm M₁ M₂ ^ 2 ∣ N :=
      (Nat.factorization_le_iff_dvd (mul_ne_zero two_ne_zero (pow_ne_zero 2 hlcm0)) hN0).mp
        fun p ↦ by
          rw [Nat.factorization_mul two_ne_zero (pow_ne_zero 2 hlcm0), Finsupp.add_apply,
            Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_lcm hM₁0 hM₂0,
            Finsupp.sup_apply, smul_eq_mul]
          by_cases hp2 : p = 2
          · subst hp2; rw [Nat.Prime.factorization_self Nat.prime_two]; omega
          · rw [Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply,
              ite_eq_right (Ne.symm hp2), zero_add, mul_max_of_nonneg _ _ (by decide)]
            exact max_le (by simpa [Nat.factorization_pow] using h2f₁ p)
              (by simpa [Nat.factorization_pow] using h2f₂ p)
    obtain ⟨r, hr⟩ := h2dvd
    rw [show N / Nat.lcm M₁ M₂ ^ 2 = 2 * r by
      rw [hr, mul_comm 2 _, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos hlcm0.bot_lt 2)]]; omega
  · have hNodd : Odd N := Nat.not_even_iff_odd.mp hNeven
    rw [Nat.odd_iff.mp (hNodd.of_dvd_nat (Nat.div_dvd_of_dvd hsq)), Nat.odd_iff.mp hNodd]

/-- Any orthogonal quotient of a cyclic finite quadratic module is cyclic. -/
theorem isAddCyclic_orthogonalQuotient [IsAddCyclic D] {H : AddSubgroup D}
    (hH : D.IsIsotropic H) : IsAddCyclic (D.orthogonalQuotient H hH) :=
  isAddCyclic_of_surjective (D.orthogonalQuotientMk H hH) (D.orthogonalQuotientMk_surjective H hH)

/-- Any subgroup restriction of a cyclic finite quadratic module is cyclic. -/
theorem isAddCyclic_restrict [IsAddCyclic D] (H : AddSubgroup D) : IsAddCyclic (D.restrict H) :=
  inferInstanceAs (IsAddCyclic H)

/-- Pulling back `cyclicSubgroup (D.orthogonalQuotient H_M hM) (L / M)` gives
`cyclicSubgroup D L`. -/
theorem cyclicSubgroup_orthogonalQuotient_pullback [IsAddCyclic D]
    {M L : ℕ} (hM : M ∣ Nat.card D) (hML : M ∣ L)
    (hM_iso : D.IsIsotropic (cyclicSubgroup D M))
    (hL_dvd : L / M ∣ Nat.card (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso)) :
    (orthogonalQuotientSubgroupOrderIso hM_iso
      (cyclicSubgroup (D.orthogonalQuotient (cyclicSubgroup D M) hM_iso) (L / M)) :
        AddSubgroup D) = cyclicSubgroup D L := by
  let A_M := D.orthogonalQuotient (cyclicSubgroup D M) hM_iso
  have : IsAddCyclic A_M := isAddCyclic_orthogonalQuotient D hM_iso
  let K := (orthogonalQuotientSubgroupOrderIso hM_iso (cyclicSubgroup A_M (L / M)) : AddSubgroup D)
  have hKM : cyclicSubgroup D M ≤ K := (orthogonalQuotientSubgroupOrderIso hM_iso _).2.1
  have hKperp : K ≤ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M) :=
    (orthogonalQuotientSubgroupOrderIso hM_iso _).2.2
  let S := K.addSubgroupOf (D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D M))
  let f : S →+ A_M := (D.orthogonalQuotientMk (cyclicSubgroup D M) hM_iso).comp S.subtype
  have hrange : f.range = cyclicSubgroup A_M (L / M) := by
    have hsymm := (orthogonalQuotientSubgroupOrderIso hM_iso).symm_apply_apply
      (cyclicSubgroup A_M (L / M))
    rw [orthogonalQuotientSubgroupOrderIso_symm_apply] at hsymm
    refine Eq.trans ?_ hsymm; ext q; simp [f, S, K]
  have hS : Nat.card S = Nat.card K :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hKperp).toEquiv
  have hker : Nat.card f.ker = Nat.card (cyclicSubgroup D M) := Nat.card_congr
    { toFun := fun x ↦ ⟨(x.1 : D),
        (D.orthogonalQuotientMk_eq_zero_iff (cyclicSubgroup D M) hM_iso x.1).mp x.2⟩
      invFun := fun y ↦ ⟨⟨⟨y.1, hKperp (hKM y.2)⟩, hKM y.2⟩,
        (D.orthogonalQuotientMk_eq_zero_iff (cyclicSubgroup D M) hM_iso _).mpr y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hmul := AddSubgroup.card_ker_mul_card_range f
  rw [hrange, hker, hS, card_cyclicSubgroup D hM, card_cyclicSubgroup A_M hL_dvd,
    Nat.mul_div_cancel' hML] at hmul
  change K = cyclicSubgroup D L; rw [eq_cyclicSubgroup_card D K, ← hmul]

/-- Orthogonal splitting of cyclic `D` along coprime divisors `m₁ * m₂ = Nat.card D`. -/
noncomputable def isometryProdCyclicSubgroup [IsAddCyclic D] (hD : D.IsNondegenerate)
    {m₁ m₂ : ℕ} (hm : m₁ * m₂ = Nat.card D) (hcop : Nat.Coprime m₁ m₂) :
    Isometry ((D.restrict (cyclicSubgroup D m₁)).prod (D.restrict (cyclicSubgroup D m₂))) D :=
  let hm₁ : m₁ ∣ Nat.card D := ⟨m₂, hm.symm⟩
  let hm₂ : m₂ ∣ Nat.card D := ⟨m₁, by rw [mul_comm, hm]⟩
  let f : (D.restrict (cyclicSubgroup D m₁)).prod (D.restrict (cyclicSubgroup D m₂)) →+ D :=
    { toFun := fun p ↦ p.1.1 + p.2.1, map_zero' := add_zero 0
      map_add' := fun p q ↦ by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel }
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun ⟨x, y⟩ hxy ↦ by
    have hxeq : (x.1 : D) = -(y.1 : D) := eq_neg_of_add_eq_zero_left hxy
    have hx0 : (x.1 : D) = 0 := (AddMonoid.addOrderOf_eq_one_iff).mp <| Nat.dvd_one.mp <|
      hcop.gcd_eq_one ▸ Nat.dvd_gcd
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((mem_cyclicSubgroup_iff D m₁ x.1).mp x.2))
        (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by
          rw [hxeq, smul_neg, (mem_cyclicSubgroup_iff D m₂ y.1).mp y.2, neg_zero]))
    exact Prod.ext (Subtype.ext hx0) (Subtype.ext (neg_eq_zero.mp (hxeq.symm.trans hx0)))
  have hbij : Function.Bijective f := (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    change Nat.card (cyclicSubgroup D m₁ × cyclicSubgroup D m₂) = Nat.card D
    rw [Nat.card_prod, card_cyclicSubgroup D hm₁, card_cyclicSubgroup D hm₂, hm]⟩
  { toLinearEquiv := (AddEquiv.ofBijective f hbij).toIntLinearEquiv
    map_app' := fun ⟨x, y⟩ ↦ by
      have hcomp : cyclicSubgroup D m₂ =
          D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D m₁) := by
        rw [orthogonalComplement_cyclicSubgroup D hD hm₁, ← hm,
          Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hm₁ Nat.card_pos)]
      change D.quadratic (x.1 + y.1) = D.quadratic x.1 + D.quadratic y.1
      rw [QuadraticMap.map_add D.quadratic, D.polar_eq_pairing,
        D.toFiniteBilinearModule.pairing_comm,
        (D.toFiniteBilinearModule.mem_orthogonalComplement_iff _ _).mp (hcomp ▸ y.2) x.1 x.2,
        add_zero] }

/-- Pointwise evaluation of `isometryProdCyclicSubgroup`. -/
@[simp] theorem isometryProdCyclicSubgroup_apply [IsAddCyclic D] (hD : D.IsNondegenerate)
    {m₁ m₂ : ℕ} (hm : m₁ * m₂ = Nat.card D) (hcop : Nat.Coprime m₁ m₂)
    (p : (D.restrict (cyclicSubgroup D m₁)).prod (D.restrict (cyclicSubgroup D m₂))) :
    isometryProdCyclicSubgroup D hD hm hcop p = p.1.1 + p.2.1 := rfl

private lemma nsmul_eq_zero_iff_gcd_nsmul_eq_zero {G : Type*} [AddCommGroup G] (g : G) (L m : ℕ)
    (hm0 : m • g = 0) : L • g = 0 ↔ L.gcd m • g = 0 := by
  refine ⟨fun hLg ↦ ?_, fun hgg ↦ ?_⟩
  · have h1 : (L.gcd m : ℤ) • g = 0 := by
      rw [Nat.gcd_eq_gcd_ab L m, add_zsmul, mul_comm (L : ℤ), mul_comm (m : ℤ), mul_zsmul,
        mul_zsmul, natCast_zsmul, natCast_zsmul, hLg, hm0, smul_zero, smul_zero, add_zero]
    rwa [natCast_zsmul] at h1
  · obtain ⟨q, hq⟩ := Nat.gcd_dvd_left L m; rw [hq, mul_comm, mul_nsmul', hgg, smul_zero]

/-- Cyclic subgroups of a coprime product split as product subgroups. -/
theorem cyclicSubgroup_prod_eq (m₁ m₂ L : ℕ) :
    let D₁ := D.restrict (cyclicSubgroup D m₁)
    let D₂ := D.restrict (cyclicSubgroup D m₂)
    cyclicSubgroup (D₁.prod D₂) L =
      (cyclicSubgroup D₁ (L.gcd m₁)).prod (cyclicSubgroup D₂ (L.gcd m₂)) := by
  intro D₁ D₂; ext ⟨x, y⟩
  have hx0 : m₁ • x = 0 := Subtype.ext ((mem_cyclicSubgroup_iff D m₁ x.1).mp x.2)
  have hy0 : m₂ • y = 0 := Subtype.ext ((mem_cyclicSubgroup_iff D m₂ y.1).mp y.2)
  change L • (x, y) = 0 ↔ L.gcd m₁ • x = 0 ∧ L.gcd m₂ • y = 0
  rw [Prod.smul_mk, Prod.mk_eq_zero]
  exact and_congr (nsmul_eq_zero_iff_gcd_nsmul_eq_zero x L m₁ hx0)
    (nsmul_eq_zero_iff_gcd_nsmul_eq_zero y L m₂ hy0)

end CyclicSubgroups

/-! ## Orthogonal group of a cyclic discriminant form and admissible characters -/

section OrthogonalGroupStructure

private lemma zmod_units_val_mul_nsmul {D : Type*} [AddCommGroup D] [Finite D]
    (u v : (ZMod (Nat.card D))ˣ) (x : D) :
    (u : ZMod (Nat.card D)).val • (v : ZMod (Nat.card D)).val • x =
      ((u * v : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val • x := by
  have : NeZero (Nat.card D) := ⟨Nat.card_pos.ne'⟩
  have hmod : (((u : ZMod (Nat.card D)).val * (v : ZMod (Nat.card D)).val : ℕ) : ℤ) ≡
      ((u * v : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val [ZMOD Nat.card D] :=
    (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp [Units.val_mul])
  obtain ⟨k, hk⟩ := hmod.dvd
  have hzd : (((u : ZMod (Nat.card D)).val * (v : ZMod (Nat.card D)).val : ℕ) : ℤ) • x =
      ((((u * v : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val : ℕ) : ℤ) • x :=
    Eq.symm <| sub_eq_zero.mp <| by
      rw [sub_eq_add_neg, ← sub_zsmul, hk, mul_comm, mul_zsmul, natCast_zsmul,
        card_nsmul_eq_zero', zsmul_zero]
  simpa only [smul_smul, natCast_zsmul] using hzd

private lemma one_unit_val_nsmul {D : Type*} [AddCommGroup D] [Finite D] (x : D) :
    ((1 : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val • x = x := by
  rcases eq_or_ne (Nat.card D) 1 with h1 | h1
  · have : Subsingleton D := (Nat.card_eq_one_iff_unique.mp h1).1; exact Subsingleton.elim _ _
  · have : Fact (1 < Nat.card D) :=
      ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨Nat.card_pos.ne', h1⟩⟩
    rw [Units.val_one, ZMod.val_one, one_smul]

/-- Linear automorphism `x ↦ (u : ZMod |D|).val • x` attached to `u ∈ (ZMod |D|)ˣ`. -/
noncomputable def zmodUnitToLinearAut (D : FiniteQuadraticModule.{u})
    (u : (ZMod (Nat.card D))ˣ) : D ≃ₗ[ℤ] D where
  toFun x := (u : ZMod (Nat.card D)).val • x
  map_add' x y := smul_add _ x y
  map_smul' _ _ := smul_comm _ _ _
  invFun x := ((u⁻¹ : (ZMod (Nat.card D))ˣ) : ZMod (Nat.card D)).val • x
  left_inv x := by dsimp; rw [zmod_units_val_mul_nsmul, inv_mul_cancel, one_unit_val_nsmul]
  right_inv x := by dsimp; rw [zmod_units_val_mul_nsmul, mul_inv_cancel, one_unit_val_nsmul]

@[simp] theorem zmodUnitToLinearAut_apply (D : FiniteQuadraticModule.{u})
    (u : (ZMod (Nat.card D))ˣ) (x : D) :
    zmodUnitToLinearAut D u x = (u : ZMod (Nat.card D)).val • x := rfl

/-- Canonical isomorphism `(D ≃ₗ[ℤ] D) ≃* (ZMod (Nat.card D))ˣ` for cyclic `D`. -/
noncomputable def linearAutEquivZModUnits (D : FiniteQuadraticModule.{u})
    [IsAddCyclic D] : (D ≃ₗ[ℤ] D) ≃* (ZMod (Nat.card D))ˣ :=
  let e : ZMod (Nat.card D) ≃+ D := zmodAddCyclicAddEquiv inferInstance
  have hmul : ∀ (f : AddAut (ZMod (Nat.card D))) (x : ZMod (Nat.card D)), f x = f 1 * x :=
    fun f x ↦ by
      obtain ⟨z, rfl⟩ := ZMod.intCast_surjective x
      rw [← zsmul_one z, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm]
  { toFun := fun g ↦
      ((ZMod.AddAutEquivUnits (Nat.card D)) (e.trans (g.toAddEquiv.trans e.symm))).toMul
    invFun := zmodUnitToLinearAut D
    left_inv := fun g ↦ by
      ext x; obtain ⟨k, rfl⟩ := e.surjective x
      set φ : AddAut (ZMod (Nat.card D)) := e.trans (g.toAddEquiv.trans e.symm)
      set u := ((ZMod.AddAutEquivUnits (Nat.card D)) φ).toMul
      have h1 : φ 1 = (u : ZMod (Nat.card D)) := by simp [u, ZMod.AddAutEquivUnits_apply]
      have hgk : g (e k) = e ((u : ZMod (Nat.card D)) * k) := by
        simpa [φ, h1, AddEquiv.trans_apply] using congrArg e (hmul φ k)
      rw [zmodUnitToLinearAut_apply, hgk, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val]
    right_inv := fun u ↦ by
      ext; have : NeZero (Nat.card D) := ⟨Nat.card_pos.ne'⟩
      have hact : (e.trans ((zmodUnitToLinearAut D u).toAddEquiv.trans e.symm)) 1 =
          (u : ZMod (Nat.card D)) := by
        change e.symm (zmodUnitToLinearAut D u (e 1)) = (u : ZMod (Nat.card D))
        rw [zmodUnitToLinearAut_apply, map_nsmul, e.symm_apply_apply, nsmul_eq_mul, mul_one,
          ZMod.natCast_zmod_val]
      simp [ZMod.AddAutEquivUnits_apply, hact]
    map_mul' := fun g₁ g₂ ↦ by
      ext; let φ₁ : AddAut (ZMod (Nat.card D)) := e.trans (g₁.toAddEquiv.trans e.symm)
      let φ₂ : AddAut (ZMod (Nat.card D)) := e.trans (g₂.toAddEquiv.trans e.symm)
      change (e.trans ((g₁ * g₂).toAddEquiv.trans e.symm)) 1 = φ₁ 1 * φ₂ 1
      rw [show (e.trans ((g₁ * g₂).toAddEquiv.trans e.symm)) 1 = φ₁ (φ₂ 1) by
        simp [φ₁, φ₂, AddEquiv.trans_apply], hmul] }

/-- Symm evaluation of `linearAutEquivZModUnits`. -/
@[simp] theorem linearAutEquivZModUnits_symm_apply {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (u : (ZMod (Nat.card D))ˣ) (x : D) :
    (linearAutEquivZModUnits D).symm u x = (u : ZMod (Nat.card D)).val • x := rfl

/-- Every `g : D ≃ₗ[ℤ] D` acts on `D` by scalar multiplication by `u.val`. -/
theorem linearAutEquivZModUnits_smul {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (g : D ≃ₗ[ℤ] D) (x : D) :
    g x = (linearAutEquivZModUnits D g : ZMod (Nat.card D)).val • x :=
  (congrArg (fun h : D ≃ₗ[ℤ] D ↦ h x) ((linearAutEquivZModUnits D).symm_apply_apply g)).symm

/-- Criterion for `g : D ≃ₗ[ℤ] D` to lie in `orthogonalGroup D`. -/
theorem mem_orthogonalGroup_iff_zmodUnits {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (g : D ≃ₗ[ℤ] D) :
    g ∈ orthogonalGroup D ↔
      (if Even (Nat.card D) then (2 * Nat.card D : ℤ) else (Nat.card D : ℤ)) ∣
        ((linearAutEquivZModUnits D g : ZMod (Nat.card D)).val : ℤ) ^ 2 - 1 := by
  obtain ⟨γ, hγ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D)
  have hstep : (∀ x : D, D.quadratic (g x) = D.quadratic x) ↔ D.quadratic (g γ) = D.quadratic γ :=
    ⟨fun h ↦ h γ, fun h x ↦ by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top x)
      rw [map_zsmul, D.quadratic.map_smul, D.quadratic.map_smul, h]⟩
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff, hstep, linearAutEquivZModUnits_smul,
    ← Nat.cast_smul_eq_nsmul ℤ, D.quadratic.map_smul, ← sq, ← sub_eq_zero,
    show ((linearAutEquivZModUnits D g : ZMod (Nat.card D)).val : ℤ) ^ 2 • D.quadratic γ -
      D.quadratic γ = (((linearAutEquivZModUnits D g : ZMod (Nat.card D)).val : ℤ) ^ 2 - 1) •
        D.quadratic γ by rw [sub_zsmul, one_zsmul, sub_eq_add_neg],
    ← addOrderOf_dvd_iff_zsmul_eq_zero, addOrderOf_quadratic_generator hD hγ]
  split_ifs <;> norm_cast

/-- Arithmetic classification of solutions to `u^2 ≡ 1` in `(ZMod (p^k))ˣ` (mod `2^{k+1}` if
`p = 2`). -/
theorem zmod_primePow_sq_eq_one_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (u : (ZMod (p ^ k))ˣ) :
    ((if p = 2 then (2 ^ (k + 1) : ℤ) else (p ^ k : ℤ)) ∣ ((u : ZMod (p ^ k)).val : ℤ) ^ 2 - 1) ↔
      u = 1 ∨ u = -1 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  set a : ℤ := ((u : ZMod (p ^ k)).val : ℤ)
  have hcast : (a : ZMod (p ^ k)) = (u : ZMod (p ^ k)) := by simp [a]
  have hpm : ((p ^ k : ℕ) : ℤ) ∣ a - 1 ∨ ((p ^ k : ℕ) : ℤ) ∣ a + 1 ↔ u = 1 ∨ u = -1 := by
    refine or_congr ?_ ?_ <;>
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Units.ext_iff]
      simp [hcast, add_eq_zero_iff_eq_neg, sub_eq_zero]
  rw [← hpm, show a ^ 2 - 1 = (a - 1) * (a + 1) by ring]
  by_cases hp2 : p = 2
  · subst hp2; rw [ite_eq_left rfl]
    obtain ⟨s, hs⟩ : Odd (u : ZMod (2 ^ k)).val := Nat.coprime_two_right.mp <|
      Nat.Coprime.coprime_dvd_right (dvd_pow_self 2 hk.ne') (ZMod.val_coe_unit_coprime u)
    obtain ⟨t, ht⟩ : ∃ t : ℤ, a = 2 * t + 1 :=
      ⟨(s : ℤ), by dsimp [a]; exact_mod_cast hs⟩
    rcases k with _ | m; · omega
    push_cast
    rw [show (2 : ℤ) ^ (m + 1 + 1) = 4 * 2 ^ m by ring,
      show (2 : ℤ) ^ (m + 1) = 2 * 2 ^ m by ring, ht,
      show (2 * t + 1 - 1) * (2 * t + 1 + 1) = 4 * (t * (t + 1)) by ring,
      show (2 * t + 1 - 1) = 2 * t by ring, show (2 * t + 1 + 1) = 2 * (t + 1) by ring,
      mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0),
      mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0),
      mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)]
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim (fun h ↦ dvd_mul_of_dvd_left h _)
      (fun h ↦ dvd_mul_of_dvd_right h _)⟩
    rcases Int.even_or_odd t with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · left; exact (IsCoprime.pow_left ⟨-w, 1, by ring⟩).dvd_of_dvd_mul_right hd
    · right; exact (IsCoprime.pow_left ⟨w + 1, -1, by ring⟩).dvd_of_dvd_mul_left hd
  · rw [ite_eq_right hp2]; push_cast
    refine ⟨fun hd ↦ ?_, fun h ↦ h.elim (fun h ↦ dvd_mul_of_dvd_left h _)
      (fun h ↦ dvd_mul_of_dvd_right h _)⟩
    have hcop2 : IsCoprime (p : ℤ) 2 := by
      exact_mod_cast (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    have hpint : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rcases hpint.dvd_or_dvd ((dvd_pow_self (p : ℤ) hk.ne').trans hd) with h1 | h1
    · left; refine (IsCoprime.pow_left ?_).dvd_of_dvd_mul_right hd
      obtain ⟨x, y, hxy⟩ := hcop2; obtain ⟨r, hr⟩ := h1
      exact ⟨x - y * r, y, by linear_combination hxy + y * hr⟩
    · right; refine (IsCoprime.pow_left ?_).dvd_of_dvd_mul_left hd
      obtain ⟨x, y, hxy⟩ := hcop2; obtain ⟨r, hr⟩ := h1
      exact ⟨x + y * r, -y, by linear_combination hxy - y * hr⟩

/-- Primes supporting a `-1` factor in `orthogonalGroup D`: odd primes dividing `|D|`, plus `2`
when `4 ∣ |D|`. -/
def orthoSignPrimes (N : ℕ) : Finset ℕ :=
  N.primeFactors.filter (fun p ↦ p ≠ 2 ∨ 4 ∣ N)

/-- Membership in `orthoSignPrimes N`. -/
@[simp] theorem mem_orthoSignPrimes_iff {N p : ℕ} :
    p ∈ orthoSignPrimes N ↔ p ∈ N.primeFactors ∧ (p ≠ 2 ∨ 4 ∣ N) :=
  Finset.mem_filter

private lemma zmod_unitsEquivPi_symm_sq_sub_one_dvd {N : ℕ} (hn : N ≠ 0)
    (v : Π q : N.primeFactors, (ZMod (q.1 ^ N.factorization q.1))ˣ)
    (hv : ∀ q, v q = 1 ∨ v q = -1) :
    let u := (ZMod.unitsEquivPi hn).symm v
    (if Even N then (2 * N : ℤ) else (N : ℤ)) ∣ ((u : ZMod N).val : ℤ) ^ 2 - 1 := by
  intro u; have : NeZero N := ⟨hn⟩
  set M : ℕ := if Even N then 2 * N else N
  suffices h : M ∣ (((u : ZMod N).val : ℤ) ^ 2 - 1).natAbs by
    have hz := (Int.natCast_dvd_natCast.mpr h).trans (Int.natAbs_dvd.mpr dvd_rfl)
    dsimp [M] at hz; split_ifs at hz ⊢ <;> exact_mod_cast hz
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]; intro q e hq hqe
  rcases eq_or_ne e 0 with rfl | he; · simp
  have hqN : q ∣ N := by
    dsimp [M] at hqe; split_ifs at hqe with hev
    · rcases hq.dvd_mul.mp ((dvd_pow_self q he).trans hqe) with hq2 | hqN
      · rw [(Nat.dvd_prime Nat.prime_two).mp hq2 |>.resolve_left hq.ne_one]
        exact even_iff_two_dvd.mp hev
      · exact hqN
    · exact (dvd_pow_self q he).trans hqe
  have hqmem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, hn⟩
  set k := N.factorization q
  have hkpos : 0 < k := hq.factorization_pos_of_dvd hn hqN
  have he_bound : e ≤ (if q = 2 then k + 1 else k) := by
    dsimp [M] at hqe
    by_cases hq2 : q = 2
    · subst hq2; rw [ite_eq_left rfl]; rw [ite_eq_left (even_iff_two_dvd.mpr hqN)] at hqe
      have hf := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hqe
      rwa [Nat.factorization_mul (by norm_num) hn, Finsupp.add_apply,
        Nat.Prime.factorization_self Nat.prime_two, add_comm] at hf
    · rw [ite_eq_right hq2]; apply (hq.pow_dvd_iff_le_factorization hn).mp
      split_ifs at hqe with hev
      · exact ((hq.coprime_iff_not_dvd.mpr fun h ↦
          hq2 ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hq.ne_one)).pow_left
          e).dvd_of_dvd_mul_left hqe
      · exact hqe
  have hq_pm : (q ^ k : ℤ) ∣ ((u : ZMod N).val : ℤ) - 1 ∨
      (q ^ k : ℤ) ∣ ((u : ZMod N).val : ℤ) + 1 := by
    have hcast_eq : (((u : ZMod N).val : ℤ) : ZMod (q ^ k)) =
        ((ZMod.unitsMap (Nat.ordProj_dvd N q) u : (ZMod (q ^ k))ˣ) : ZMod (q ^ k)) := by
      rw [Int.cast_natCast, ← ZMod.cast_natCast (Nat.ordProj_dvd N q) (u : ZMod N).val,
        ZMod.natCast_zmod_val, ZMod.unitsMap_val]
    have huq := (ZMod.unitsMap_unitsEquivPi_symm hn v ⟨q, hqmem⟩).symm ▸ hv ⟨q, hqmem⟩
    rcases huq with h | h
    · left; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        rw [Int.cast_sub, Int.cast_one, hcast_eq, h, Units.val_one, sub_self])
    · right; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by
        rw [Int.cast_add, Int.cast_one, hcast_eq, h, Units.val_neg, Units.val_one, neg_add_cancel])
  have hpow_dvd : ((if q = 2 then 2 ^ (k + 1) else q ^ k : ℕ) : ℤ) ∣
      ((u : ZMod N).val : ℤ) ^ 2 - 1 := by
    rw [show ((u : ZMod N).val : ℤ) ^ 2 - 1 =
        (((u : ZMod N).val : ℤ) - 1) * (((u : ZMod N).val : ℤ) + 1) by ring]
    by_cases hq2 : q = 2
    · subst hq2; rw [ite_eq_left rfl]; push_cast; rw [pow_succ]
      have h2_2k : (2 : ℤ) ∣ 2 ^ k := by exact_mod_cast dvd_pow_self 2 hkpos.ne'
      rcases hq_pm with hd | hd
      · obtain ⟨r, hr⟩ := h2_2k.trans hd
        refine mul_dvd_mul hd ⟨r + 1, ?_⟩
        linear_combination hr
      · rw [mul_comm (2 ^ k : ℤ) 2]
        obtain ⟨r, hr⟩ := h2_2k.trans hd
        refine mul_dvd_mul ⟨r - 1, ?_⟩ hd
        linear_combination hr
    · rw [ite_eq_right hq2]; push_cast
      rcases hq_pm with hd | hd
      · exact dvd_mul_of_dvd_left hd _
      · exact dvd_mul_of_dvd_right hd _
  have hqe' : (q ^ e : ℤ) ∣ ((if q = 2 then 2 ^ (k + 1) else q ^ k : ℕ) : ℤ) := by
    by_cases hq2 : q = 2
    · subst hq2; rw [ite_eq_left rfl] at he_bound ⊢; exact_mod_cast pow_dvd_pow 2 he_bound
    · rw [ite_eq_right hq2] at he_bound ⊢; exact_mod_cast pow_dvd_pow q he_bound
  exact Int.natCast_dvd.mp (hqe'.trans hpow_dvd)

private lemma mem_orthogonalGroup_of_unitsMap_pm_one {D : FiniteQuadraticModule.{u}}
    [IsAddCyclic D] (v : Π q : (Nat.card D).primeFactors,
      (ZMod (q.1 ^ (Nat.card D).factorization q.1))ˣ)
    (hv : ∀ q, v q = 1 ∨ v q = -1) :
    (linearAutEquivZModUnits D).symm ((ZMod.unitsEquivPi Nat.card_pos.ne').symm v) ∈
      orthogonalGroup D := by
  rw [TauCeti.QuadraticMap.mem_orthogonalGroup_iff]; intro x
  rw [← sub_eq_zero, linearAutEquivZModUnits_symm_apply, ← Nat.cast_smul_eq_nsmul ℤ,
    D.quadratic.map_smul, ← sq, sub_eq_add_neg, ← neg_one_zsmul (D.quadratic x), ← add_zsmul,
    ← sub_eq_add_neg]
  obtain ⟨m, hm⟩ := zmod_unitsEquivPi_symm_sq_sub_one_dvd (N := Nat.card D) Nat.card_pos.ne' v hv
  rw [hm, mul_comm, mul_zsmul]
  split_ifs with hev
  · rw [show (2 * (Nat.card D : ℤ)) = ((2 * Nat.card D : ℕ) : ℤ) by push_cast; rfl,
      natCast_zsmul, D.two_mul_natCard_nsmul_quadratic, zsmul_zero]
  · rw [natCast_zsmul, D.natCard_nsmul_quadratic_of_odd (Nat.not_even_iff_odd.mp hev),
      zsmul_zero]

/-- The involution in `orthogonalGroup D` acting as `-1` on the `p`-primary part and `1`
elsewhere (and as `1` if `p ∉ orthoSignPrimes (Nat.card D)`). -/
noncomputable def orthoGen (D : FiniteQuadraticModule.{u}) [IsAddCyclic D] (p : ℕ) :
    orthogonalGroup D :=
  let v : Π q : (Nat.card D).primeFactors, (ZMod (q.1 ^ (Nat.card D).factorization q.1))ˣ :=
    fun q ↦ if q.1 = p then -1 else 1
  ⟨(linearAutEquivZModUnits D).symm ((ZMod.unitsEquivPi Nat.card_pos.ne').symm v),
    by exact mem_orthogonalGroup_of_unitsMap_pm_one v (fun q ↦ by dsimp [v]; split_ifs <;> simp)⟩

/-- Prime-power reduction of `orthoGen D p`. -/
@[simp] theorem orthoGen_unitsMap {D : FiniteQuadraticModule.{u}} [IsAddCyclic D] (p : ℕ)
    {q : ℕ} (hq : q ∈ (Nat.card D).primeFactors) :
    ZMod.unitsMap (Nat.ordProj_dvd (Nat.card D) q)
        (linearAutEquivZModUnits D (orthoGen D p).1) =
      if q = p then -1 else 1 := by
  unfold orthoGen; dsimp only; rw [MulEquiv.apply_symm_apply]
  exact ZMod.unitsMap_unitsEquivPi_symm Nat.card_pos.ne' _ ⟨q, hq⟩

private lemma unitsMap_factor_ordProj {N q e : ℕ} (hq : q.Prime) (hn : N ≠ 0) (hqe : q ^ e ∣ N)
    (z : (ZMod N)ˣ) :
    ZMod.unitsMap hqe z =
      ZMod.unitsMap (pow_dvd_pow q ((hq.pow_dvd_iff_le_factorization hn).mp hqe))
        (ZMod.unitsMap (Nat.ordProj_dvd N q) z) := by
  rw [← MonoidHom.comp_apply, ZMod.unitsMap_comp]

private lemma zmod_primePow_neg_one_ne_one {N p : ℕ} (hn : N ≠ 0) (hp : p ∈ orthoSignPrimes N) :
    (-1 : (ZMod (p ^ N.factorization p))ˣ) ≠ 1 := by
  rw [mem_orthoSignPrimes_iff] at hp
  have hprime := Nat.prime_of_mem_primeFactors hp.1
  have hpos := hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp.1)
  have hge3 : 3 ≤ p ^ N.factorization p := by
    by_cases hp2 : p = 2
    · subst hp2
      have h2le : 2 ≤ N.factorization 2 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn).mp (hp.2.resolve_left (by decide))
      exact le_trans (by decide : 3 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) h2le)
    · exact le_trans (by have := hprime.two_le; omega) (Nat.le_self_pow hpos.ne' p)
  intro heq
  set m := p ^ N.factorization p
  have hval := congrArg (fun u : (ZMod m)ˣ ↦ (u : ZMod m).val) heq
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Units.val_neg, Units.val_one, hk, ZMod.val_neg_one k, ZMod.val_one_eq_one_mod,
    Nat.mod_eq_of_lt (by omega)] at hval
  omega

/-- Every `orthoGen D p` has order dividing `2`. -/
@[simp] theorem orthoGen_sq (D : FiniteQuadraticModule.{u}) [IsAddCyclic D] (p : ℕ) :
    orthoGen D p ^ 2 = 1 := by
  ext1; apply (linearAutEquivZModUnits D).injective; rw [Subgroup.coe_pow, Subgroup.coe_one,
    map_pow, map_one]
  apply ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd; intro q e hq he hqe
  have hqmem : q ∈ (Nat.card D).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q he).trans hqe, Nat.card_pos.ne'⟩
  rw [unitsMap_factor_ordProj hq Nat.card_pos.ne' hqe, map_one, map_pow, orthoGen_unitsMap p hqmem]
  split_ifs <;> simp

/-- Outside `orthoSignPrimes (Nat.card D)`, `orthoGen D p = 1`. -/
theorem orthoGen_eq_one_of_notMem {D : FiniteQuadraticModule.{u}} [IsAddCyclic D] {p : ℕ}
    (hp : p ∉ orthoSignPrimes (Nat.card D)) : orthoGen D p = 1 := by
  ext1; apply (linearAutEquivZModUnits D).injective; rw [Subgroup.coe_one, map_one]
  apply ZMod.units_eq_of_forall_unitsMap_eq_of_prime_pow_dvd; intro q e hq he hqe
  have hqmem : q ∈ (Nat.card D).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, (dvd_pow_self q he).trans hqe, Nat.card_pos.ne'⟩
  rw [unitsMap_factor_ordProj hq Nat.card_pos.ne' hqe, map_one, orthoGen_unitsMap p hqmem]
  by_cases hqp : q = p
  · subst hqp
    have hnot : ¬ (q ≠ 2 ∨ 4 ∣ Nat.card D) :=
      fun hor ↦ hp (mem_orthoSignPrimes_iff.mpr ⟨hqmem, hor⟩)
    push Not at hnot; obtain ⟨rfl, hnot4⟩ := hnot
    have he1 : e = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mp hqe
      have h2 : ¬ 2 ≤ (Nat.card D).factorization 2 := fun h2le ↦
        hnot4 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two Nat.card_pos.ne').mpr h2le)
      omega
    subst he1; rw [ite_eq_left rfl]
    have hsub : ∀ x : (ZMod (2 ^ 1))ˣ, x = 1 := by decide
    exact (hsub _).trans (hsub 1).symm
  · rw [ite_eq_right hqp, map_one]

/-- `orthoGen D p ≠ 1` if and only if `p ∈ orthoSignPrimes (Nat.card D)`. -/
theorem orthoGen_ne_one_iff {D : FiniteQuadraticModule.{u}} [IsAddCyclic D] (p : ℕ) :
    orthoGen D p ≠ 1 ↔ p ∈ orthoSignPrimes (Nat.card D) := by
  refine ⟨fun hne ↦ by_contra fun hp ↦ hne (orthoGen_eq_one_of_notMem hp), fun hp heq ↦ ?_⟩
  have hred := congrArg (fun g : orthogonalGroup D ↦ ZMod.unitsMap
    (Nat.ordProj_dvd (Nat.card D) p) (linearAutEquivZModUnits D g.1)) heq
  rw [orthoGen_unitsMap p (mem_orthoSignPrimes_iff.mp hp).1, ite_eq_left rfl,
    Subgroup.coe_one, map_one, map_one] at hred
  exact zmod_primePow_neg_one_ne_one Nat.card_pos.ne' hp hred

end OrthogonalGroupStructure

end Papers.arxiv_2106_03247
