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

public import Papers.arxiv_2106_03247.HyperbolicInvariants

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Invariant Vector Basis for Cyclic Hyperbolic Planes `H(ℤ/nℤ)`

Section 5 (`\label{InvVect}`) cyclic hyperbolic plane foundations for Corollary 5.5 of Shaul Zemel,
*Integral Bases and Invariant Vectors for Weil Representations* (`arXiv:2106.03247`):
- `zmodStdGen`, `hyperbolicCyclicSubgroup`: standard generator of `CharacterModule (ZMod n)` and
  cyclic Lagrangian subgroups `H_d = ⟨d e, (n/d) f⟩` (`d ∣ n`).
- `selfDual_isIsotropic_hyperbolic_zmod_iff`: classification of all self-dual isotropic
  subgroups of `hyperbolic (ZMod n)` as `{H_d}_{d ∣ n}`.
- `finrank_weilInvariantSubspace_hyperbolic_zmod`:
  `dim ℂ[H(ℤ/nℤ)]^{inv} = σ₀(n)` (`n.divisors.card`).
- `hyperbolicCyclicVec`, `hyperbolicCyclicBasis`: explicit basis `{a_d}_{d ∣ n}` of
  `ℂ[H(ℤ/nℤ)]^{inv}`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

/-! ## Cyclic Hyperbolic Plane `H(ℤ/nℤ)` and Subgroups `H_d` -/

section HyperbolicZMod

/-- Canonical generator `x ↦ x / n (mod ℤ)` of `CharacterModule (ZMod n)`. -/
def zmodStdGen (n : ℕ) [NeZero n] : CharacterModule (ZMod n) :=
  (FiniteBilinearModule.zmodStandard n).pairing (1 : ZMod n)

@[simp] theorem zmodStdGen_apply (n : ℕ) [NeZero n] (x : ZMod n) :
    zmodStdGen n x = ZMod.toRatAddCircle n x := by
  change (FiniteBilinearModule.zmodStandard n).pairing (1 : ZMod n) x = ZMod.toRatAddCircle n x
  rw [FiniteBilinearModule.zmodStandard_pairing, one_mul]

theorem zmodStdGen_surjective (n : ℕ) [NeZero n] (χ : CharacterModule (ZMod n)) :
    ∃ b : ℕ, b • zmodStdGen n = χ := by
  obtain ⟨y, hy⟩ := ((FiniteBilinearModule.zmodStandard n).adjointEquiv
    (FiniteBilinearModule.isNondegenerate_zmodStandard n)).surjective χ
  refine ⟨y.val, CharacterModule.ext (ZMod n) fun x ↦ ?_⟩
  change y.val • zmodStdGen n x = χ x
  rw [zmodStdGen_apply, ← hy, FiniteBilinearModule.adjointEquiv_apply,
    FiniteBilinearModule.zmodStandard_pairing, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_zmod_val,
    mul_comm]

theorem nsmul_zmodStdGen_eq_zero_iff (n : ℕ) [NeZero n] (k : ℕ) :
    k • zmodStdGen n = 0 ↔ n ∣ k := by
  constructor
  · intro hk
    have hk1 : k • zmodStdGen n 1 = 0 := DFunLike.congr_fun hk 1
    rw [zmodStdGen_apply, ← map_nsmul, nsmul_eq_mul, mul_one, ZMod.toRatAddCircle_eq_zero,
      ZMod.natCast_eq_zero_iff] at hk1
    exact hk1
  · intro hk
    apply CharacterModule.ext (ZMod n)
    intro x
    change k • zmodStdGen n x = 0
    rw [zmodStdGen_apply, ← map_nsmul, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff k n).mpr hk,
      zero_mul, map_zero]

theorem zsmul_zmodStdGen_eq_zero_iff (n : ℕ) [NeZero n] (k : ℤ) :
    k • zmodStdGen n = 0 ↔ (n : ℤ) ∣ k := by
  constructor
  · intro hk
    have hk1 : k • zmodStdGen n 1 = 0 := DFunLike.congr_fun hk 1
    rw [zmodStdGen_apply, ← map_zsmul, zsmul_eq_mul, mul_one, ZMod.toRatAddCircle_eq_zero,
      ZMod.intCast_zmod_eq_zero_iff_dvd] at hk1
    exact hk1
  · intro hk
    apply CharacterModule.ext (ZMod n)
    intro x
    change k • zmodStdGen n x = 0
    rw [zmodStdGen_apply, ← map_zsmul, zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd k n).mpr hk,
      zero_mul, map_zero]

private lemma addOrderOf_zmod_coe {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    addOrderOf (d : ZMod n) = n / d := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul, ← Nat.cast_mul, Nat.div_mul_cancel hd,
      ZMod.natCast_self]
  · have h := addOrderOf_nsmul_eq_zero (x := (d : ZMod n))
    rw [nsmul_eq_mul, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h
    have h1 : d * (n / d) ∣ addOrderOf (d : ZMod n) * d := by
      rwa [Nat.mul_div_cancel' hd]
    rw [mul_comm d (n / d)] at h1
    exact Nat.dvd_of_mul_dvd_mul_right hd_pos h1

private lemma addOrderOf_div_nsmul_zmodStdGen {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    addOrderOf ((n / d : ℕ) • zmodStdGen n) = d := by
  have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) hd)
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos n))
  apply Nat.dvd_antisymm
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← mul_nsmul, Nat.div_mul_cancel hd,
      nsmul_zmodStdGen_eq_zero_iff]
  · have h := addOrderOf_nsmul_eq_zero (x := (n / d : ℕ) • zmodStdGen n)
    rw [← mul_nsmul, nsmul_zmodStdGen_eq_zero_iff] at h
    rw [mul_comm (n / d) _] at h
    have h1 : d * (n / d) ∣ addOrderOf ((n / d : ℕ) • zmodStdGen n) * (n / d) := by
      rwa [Nat.mul_div_cancel' hd]
    exact Nat.dvd_of_mul_dvd_mul_right hnd_pos h1

/-- The subgroup `H_d = ⟨d e, (n/d) f⟩` of `hyperbolic (ZMod n)` for `d ∣ n`. -/
def hyperbolicCyclicSubgroup (n : ℕ) [NeZero n] (d : ℕ) : AddSubgroup (hyperbolic (ZMod n)) :=
  (AddSubgroup.zmultiples (d : ZMod n)).prod
    (AddSubgroup.zmultiples ((n / d : ℕ) • zmodStdGen n))

@[simp] theorem mem_hyperbolicCyclicSubgroup_iff {n d : ℕ} [NeZero n] (z : hyperbolic (ZMod n)) :
    z ∈ hyperbolicCyclicSubgroup n d ↔
      z.1 ∈ AddSubgroup.zmultiples (d : ZMod n) ∧
        z.2 ∈ AddSubgroup.zmultiples ((n / d : ℕ) • zmodStdGen n) :=
  AddSubgroup.mem_prod

private lemma mem_zmultiples_coe_zmod_iff {n d : ℕ} [NeZero n] (hd : d ∣ n) (x : ZMod n) :
    x ∈ AddSubgroup.zmultiples (d : ZMod n) ↔ d ∣ x.val := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hmod : ((x.val : ℤ) : ZMod n) = ((k * (d : ℤ) : ℤ) : ZMod n) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, ← hk, zsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast]
    rw [ZMod.intCast_eq_intCast_iff] at hmod
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hmod
    have hdn : (d : ℤ) ∣ (n : ℤ) := Int.ofNat_dvd.mpr hd
    have hdx : (d : ℤ) ∣ (x.val : ℤ) := by
      have : (x.val : ℤ) = k * d - n * t := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left hdn _)
    exact Int.ofNat_dvd.mp hdx
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ← hq, ZMod.natCast_zmod_val]

private lemma mem_zmultiples_div_nsmul_zmodStdGen_iff {n d : ℕ} [NeZero n] (hd : d ∣ n)
    (χ : CharacterModule (ZMod n)) :
    χ ∈ AddSubgroup.zmultiples ((n / d : ℕ) • zmodStdGen n) ↔ χ (d : ZMod n) = 0 := by
  obtain ⟨b, rfl⟩ := zmodStdGen_surjective n χ
  constructor
  · rintro hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hk' := DFunLike.congr_fun hk (d : ZMod n)
    change (k • ((n / d : ℕ) • zmodStdGen n)) (d : ZMod n) = b • zmodStdGen n (d : ZMod n) at hk'
    change b • zmodStdGen n (d : ZMod n) = 0
    rw [← hk']
    change k • ((n / d : ℕ) • zmodStdGen n (d : ZMod n)) = 0
    rw [zmodStdGen_apply, ← natCast_zsmul, ← mul_zsmul, ← map_zsmul, zsmul_eq_mul,
      Int.cast_mul, Int.cast_natCast, mul_right_comm, mul_assoc, ← Nat.cast_mul,
      Nat.mul_div_cancel' hd, ZMod.natCast_self n, mul_zero, map_zero]
  · intro h0
    change b • zmodStdGen n (d : ZMod n) = 0 at h0
    rw [zmodStdGen_apply, ← map_nsmul, nsmul_eq_mul, ZMod.toRatAddCircle_eq_zero, ← Nat.cast_mul,
      ZMod.natCast_eq_zero_iff] at h0
    have hnd_dvd : n / d ∣ b := by
      have h1 : d * (n / d) ∣ b * d := by rwa [Nat.mul_div_cancel' hd]
      rw [mul_comm d (n / d)] at h1
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)) h1
    obtain ⟨q, rfl⟩ := hnd_dvd
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨q, by rw [natCast_zsmul, ← mul_nsmul]⟩

theorem isIsotropic_hyperbolicCyclicSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (hyperbolic (ZMod n)).IsIsotropic (hyperbolicCyclicSubgroup n d) := by
  rw [(hyperbolic (ZMod n)).isIsotropic_def]
  intro z hz
  rw [mem_hyperbolicCyclicSubgroup_iff, mem_zmultiples_div_nsmul_zmodStdGen_iff hd] at hz
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hz.1
  rw [hyperbolic_quadratic, ← hk, map_zsmul, hz.2, zsmul_zero]

theorem natCard_hyperbolicCyclicSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    Nat.card (hyperbolicCyclicSubgroup n d) = n := by
  change Nat.card ↥((AddSubgroup.zmultiples (d : ZMod n)).prod
    (AddSubgroup.zmultiples ((n / d : ℕ) • zmodStdGen n))) = n
  rw [Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, Nat.card_zmultiples,
    Nat.card_zmultiples, addOrderOf_zmod_coe hd, addOrderOf_div_nsmul_zmodStdGen hd,
    Nat.div_mul_cancel hd]

theorem isSelfDual_hyperbolicCyclicSubgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    IsSelfDual (hyperbolic (ZMod n)) (hyperbolicCyclicSubgroup n d) := by
  have hLag := IsIsotropic.isLagrangian_of_card_sq_eq (hyperbolic (ZMod n))
    (isIsotropic_hyperbolicCyclicSubgroup hd) (isNondegenerate_hyperbolic (ZMod n))
    (by rw [natCard_hyperbolicCyclicSubgroup hd, natCard_hyperbolic, Nat.card_zmod])
  exact ((hyperbolic (ZMod n)).toFiniteBilinearModule.isLagrangian_def _).mp
    (IsLagrangian.toFiniteBilinearModule (hyperbolic (ZMod n)) hLag) |>.symm

/-- Classification of self-dual isotropic subgroups of `H(ℤ/nℤ)`: every such subgroup equals
`H_d` for a unique `d ∣ n`. -/
theorem selfDual_isIsotropic_hyperbolic_zmod_iff {n : ℕ} [NeZero n]
    (H : AddSubgroup (hyperbolic (ZMod n))) :
    IsSelfDual (hyperbolic (ZMod n)) H ∧ (hyperbolic (ZMod n)).IsIsotropic H ↔
      ∃ d ∈ n.divisors, H = hyperbolicCyclicSubgroup n d := by
  constructor
  · rintro ⟨hSelf, hIso⟩
    have hHcard : Nat.card H = n := by
      have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
        (hyperbolic (ZMod n)).toFiniteBilinearModule (isNondegenerate_hyperbolic (ZMod n)) H
      rw [hSelf, natCard_hyperbolic, Nat.card_zmod, ← sq] at hmul
      exact Nat.pow_left_injective (by decide : 2 ≠ 0) hmul
    let fstHom : hyperbolic (ZMod n) →+ ZMod n :=
      AddMonoidHom.fst (ZMod n) (CharacterModule (ZMod n))
    let H₁ : AddSubgroup (ZMod n) := H.map fstHom
    let d : ℕ := n / Nat.card H₁
    have hH₁dvd : Nat.card H₁ ∣ n := by
      simpa only [Nat.card_zmod] using AddSubgroup.card_addSubgroup_dvd_card H₁
    have hd : d ∣ n := Nat.div_dvd_of_dvd hH₁dvd
    have hd_mem : d ∈ n.divisors := Nat.mem_divisors.mpr ⟨hd, NeZero.ne n⟩
    have hH₁_eq : H₁ = AddSubgroup.zmultiples (d : ZMod n) := by
      rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, Nat.card_zmultiples, addOrderOf_zmod_coe hd,
        Nat.div_div_self hH₁dvd (NeZero.ne n)]
    refine ⟨d, hd_mem, ?_⟩
    refine AddSubgroup.eq_of_le_of_card_ge (fun z hzH ↦ ?_)
      (by rw [hHcard, natCard_hyperbolicCyclicSubgroup hd])
    rw [mem_hyperbolicCyclicSubgroup_iff, ← hH₁_eq, mem_zmultiples_div_nsmul_zmodStdGen_iff hd]
    refine ⟨⟨z, hzH, rfl⟩, ?_⟩
    have hdH₁ : (d : ZMod n) ∈ H₁ := hH₁_eq ▸ AddSubgroup.mem_zmultiples (d : ZMod n)
    obtain ⟨w, hwH, hw⟩ := hdH₁
    change w.1 = (d : ZMod n) at hw
    have hq₀ : (hyperbolic (ZMod n)).quadratic w = 0 :=
      (hyperbolic (ZMod n)).isIsotropic_def.mp hIso w hwH
    rw [hyperbolic_quadratic, hw] at hq₀
    have hw_perp : w ∈ (hyperbolic (ZMod n)).toFiniteBilinearModule.orthogonalComplement H := by
      rw [((isSelfDual_def _ _).mp hSelf)]; exact hwH
    have hpair : (hyperbolic (ZMod n)).toFiniteBilinearModule.pairing w z = 0 :=
      ((hyperbolic (ZMod n)).toFiniteBilinearModule.mem_orthogonalComplement_iff H w).mp
        hw_perp z hzH
    rw [hyperbolic_pairing, hw] at hpair
    have hx_mem : z.1 ∈ AddSubgroup.zmultiples (d : ZMod n) := hH₁_eq ▸ ⟨z, hzH, rfl⟩
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx_mem
    have hψx : w.2 z.1 = 0 := by rw [← hk, map_zsmul, hq₀, zsmul_zero]
    rw [hψx, zero_add] at hpair
    exact hpair
  · rintro ⟨d, hd, rfl⟩
    have hdvd := Nat.dvd_of_mem_divisors hd
    exact ⟨isSelfDual_hyperbolicCyclicSubgroup hdvd, isIsotropic_hyperbolicCyclicSubgroup hdvd⟩

private lemma nonempty_addEquiv_zmod_of_isAddCyclic {K : Type*} [AddCommGroup K] [Finite K]
    [IsAddCyclic K] {k : ℕ} [NeZero k] (hk : Nat.card K = k) : Nonempty (K ≃+ ZMod k) := by
  obtain ⟨g, hg⟩ := IsAddCyclic.exists_generator (α := K)
  have htop : AddSubgroup.zmultiples g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hord : addOrderOf g = k := by rw [← Nat.card_zmultiples, htop, AddSubgroup.card_top, hk]
  have hkg : k • g = 0 := hord ▸ addOrderOf_nsmul_eq_zero g
  have hmod : ∀ m : ℕ, (m % k) • g = m • g := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m k, add_nsmul, mul_nsmul, hkg, smul_zero, zero_add]
  let φ : ZMod k →+ K :=
    { toFun := fun a ↦ a.val • g
      map_zero' := by simp [ZMod.val_zero]
      map_add' := fun a b ↦ by rw [ZMod.val_add, hmod, add_nsmul] }
  have hsurj : Function.Surjective φ := fun x ↦ by
    obtain ⟨n, rfl⟩ := hg x
    refine ⟨(n : ZMod k), ?_⟩
    have hdvd : (k : ℤ) ∣ ((n : ZMod k).val : ℤ) - n := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
        ZMod.natCast_zmod_val, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    change ((n : ZMod k).val) • g = n • g
    rw [← natCast_zsmul, ← sub_eq_zero, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← sub_eq_add_neg,
      ht, mul_comm (k : ℤ) t, mul_zsmul, natCast_zsmul, hkg, smul_zero]
  cases nonempty_fintype K
  have hcard : Fintype.card (ZMod k) = Fintype.card K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_zmod, hk]
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hsurj, hcard⟩
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

private lemma isoSubgroupCount_zmod_prod_eq {n k m : ℕ} [NeZero n] (hk : k ∈ n.divisors)
    (hm : m ∈ k.divisors) :
    AddCommGroup.isoSubgroupCount (ZMod n) (ZMod k × ZMod m) * m.totient =
      if m = 1 then 1 else 0 := by
  have hk_pos : 0 < k := Nat.pos_of_mem_divisors hk
  have hm_pos : 0 < m := Nat.pos_of_mem_divisors hm
  have hmk : m ∣ k := Nat.dvd_of_mem_divisors hm
  have : NeZero k := ⟨hk_pos.ne'⟩
  have : NeZero m := ⟨hm_pos.ne'⟩
  by_cases hm1 : m = 1
  · subst hm1
    rw [ite_eq_left rfl, Nat.totient_one, mul_one, AddCommGroup.isoSubgroupCount_def]
    let eK : ZMod k ≃+ ZMod k × ZMod 1 :=
      { toFun := fun x ↦ (x, 0)
        invFun := fun p ↦ p.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim _ _)
        map_add' := fun _ _ ↦ Prod.ext rfl (add_zero 0).symm }
    have huniq : ∀ K : AddSubgroup (ZMod n),
        Nonempty (K ≃+ ZMod k × ZMod 1) ↔ K = (nsmulAddMonoidHom (α := ZMod n) k).ker := by
      intro K
      constructor
      · rintro ⟨e⟩
        have hcard : Nat.card K = k := by
          rw [Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod, Nat.card_zmod, mul_one]
        rw [IsAddCyclic.addSubgroup_eq_iff_card_eq, IsAddCyclic.card_nsmulAddMonoidHom_ker,
          Nat.card_zmod, Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hk), hcard]
      · rintro rfl
        have hcard : Nat.card (nsmulAddMonoidHom (α := ZMod n) k).ker = k := by
          rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod,
            Nat.gcd_eq_right (Nat.dvd_of_mem_divisors hk)]
        obtain ⟨e₀⟩ :=
          nonempty_addEquiv_zmod_of_isAddCyclic (K := (nsmulAddMonoidHom (α := ZMod n) k).ker) hcard
        exact ⟨e₀.trans eK⟩
    have hu : Unique {K : AddSubgroup (ZMod n) // Nonempty (K ≃+ ZMod k × ZMod 1)} :=
      { default := ⟨(nsmulAddMonoidHom (α := ZMod n) k).ker, (huniq _).mpr rfl⟩
        uniq := fun a ↦ Subtype.ext ((huniq a.1).mp a.2) }
    exact Nat.card_unique
  · rw [ite_eq_right hm1]
    convert zero_mul m.totient
    rw [AddCommGroup.isoSubgroupCount_def]
    have his : IsEmpty {K : AddSubgroup (ZMod n) // Nonempty (K ≃+ ZMod k × ZMod m)} := by
      refine ⟨fun ⟨K, e⟩ ↦ ?_⟩
      obtain ⟨e⟩ := e
      let _ : IsAddCyclic (ZMod k × ZMod m) :=
        isAddCyclic_of_surjective e.toAddMonoidHom e.surjective
      obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm1
      have hpk : p ∣ k := hpm.trans hmk
      let f : ZMod k × ZMod m →+ ZMod p × ZMod p :=
        (ZMod.castHom hpk (ZMod p)).toAddMonoidHom.prodMap
          (ZMod.castHom hpm (ZMod p)).toAddMonoidHom
      have hsurj : Function.Surjective f :=
        (ZMod.castHom_surjective hpk).prodMap (ZMod.castHom_surjective hpm)
      let _ : IsAddCyclic (ZMod p × ZMod p) := isAddCyclic_of_surjective f hsurj
      have hnot : ¬ IsAddCyclic (ZMod p × ZMod p) := by
        intro hcyc_pp
        have : NeZero p := ⟨hp.ne_zero⟩
        obtain ⟨g, hg⟩ := hcyc_pp.exists_generator
        have hexp : ∀ z : ZMod p × ZMod p, p • z = 0 := fun z ↦ by
          ext <;> simp [nsmul_eq_mul]
        have hdiv : p * p ∣ p := by
          have hord : addOrderOf g = p * p := by
            rw [← Nat.card_zmultiples]
            have htop : AddSubgroup.zmultiples g = ⊤ := by
              rw [eq_top_iff]; intro x _; exact hg x
            rw [htop, AddSubgroup.card_top, Nat.card_prod, Nat.card_zmod]
          rw [← hord]
          exact addOrderOf_dvd_of_nsmul_eq_zero (hexp g)
        have hle := Nat.le_of_dvd hp.pos hdiv
        nlinarith [hp.two_le]
      exact hnot inferInstance
    exact Nat.card_of_isEmpty

/-- **Theorem 5.4 (`\label{hypplane}`) for cyclic `G = ℤ/nℤ`**:
`dim ℂ[H(ℤ/nℤ)]^{inv} = σ₀(n) = n.divisors.card`. -/
theorem finrank_weilInvariantSubspace_hyperbolic_zmod (n : ℕ) [NeZero n] :
    Module.finrank ℂ
        (weilInvariantSubspace (hyperbolic (ZMod n)) (isNondegenerate_hyperbolic (ZMod n))) =
      n.divisors.card := by
  rw [finrank_weilInvariantSubspace_hyperbolic (ZMod n), Nat.card_zmod]
  have hinner : ∀ k ∈ n.divisors, (∑ m ∈ k.divisors,
      AddCommGroup.isoSubgroupCount (ZMod n) (ZMod k × ZMod m) * m.totient) = 1 := by
    intro k hk
    have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hk).ne'
    calc ∑ m ∈ k.divisors, AddCommGroup.isoSubgroupCount (ZMod n) (ZMod k × ZMod m) * m.totient
        = ∑ m ∈ k.divisors, if m = 1 then 1 else 0 :=
          Finset.sum_congr rfl fun m hm ↦ isoSubgroupCount_zmod_prod_eq hk hm
      _ = 1 := by simp [h1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_one]

/-- Explicit invariant basis vector `a_d = ∑_{d ∣ a} ∑_{(n/d) ∣ b} e_{(a, b f)}` on
`hyperbolic (ZMod n)`. -/
noncomputable def hyperbolicCyclicVec (n : ℕ) [NeZero n] (d : ℕ) : hyperbolic (ZMod n) → ℂ :=
  ∑ a ∈ (Finset.range n).filter (d ∣ ·),
    ∑ b ∈ (Finset.range n).filter (n / d ∣ ·),
      (hyperbolic (ZMod n)).weilE ((a : ZMod n), b • zmodStdGen n)

private lemma mem_hyperbolicCyclicSubgroup_of_eq {n d a b : ℕ} [NeZero n] (hd : d ∣ n)
    (ha : d ∣ a) (hb : n / d ∣ b) {z : hyperbolic (ZMod n)}
    (hz1 : z.1 = (a : ZMod n)) (hz2 : z.2 = b • zmodStdGen n) :
    z ∈ hyperbolicCyclicSubgroup n d := by
  rw [mem_hyperbolicCyclicSubgroup_iff, mem_zmultiples_coe_zmod_iff hd,
    mem_zmultiples_div_nsmul_zmodStdGen_iff hd, hz1, hz2]
  refine ⟨?_, ?_⟩
  · rw [ZMod.val_natCast]; exact (Nat.dvd_mod_iff hd).mpr ha
  · obtain ⟨q, rfl⟩ := hb
    change (n / d * q) • (zmodStdGen n (d : ZMod n)) = 0
    rw [zmodStdGen_apply, ← map_nsmul, nsmul_eq_mul, ← Nat.cast_mul, mul_right_comm,
      Nat.div_mul_cancel hd, Nat.cast_mul, ZMod.natCast_self n, zero_mul, map_zero]

private lemma weilE_hyperbolic_zmod_pair {n : ℕ} [NeZero n] (a b : ℕ) (z : hyperbolic (ZMod n)) :
    (hyperbolic (ZMod n)).weilE ((a : ZMod n), b • zmodStdGen n) z =
      @ite ℂ (z.1 = (a : ZMod n) ∧ z.2 = b • zmodStdGen n) (Classical.propDecidable _) 1 0 := by
  classical
  rw [(hyperbolic (ZMod n)).weilE_apply
    (((a : ZMod n), b • zmodStdGen n) : hyperbolic (ZMod n)) z]
  by_cases h : z = ((a : ZMod n), b • zmodStdGen n)
  · rw [ite_eq_left h, ite_eq_left (Prod.ext_iff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt Prod.ext_iff.mpr h)]

private lemma hyperbolicCyclicVec_eq_sum_subgroup {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    hyperbolicCyclicVec n d =
      ∑ᶠ γ : hyperbolicCyclicSubgroup n d, (hyperbolic (ZMod n)).weilE γ.1 := by
  classical
  let _ : Fintype (hyperbolic (ZMod n)) := Fintype.ofFinite _
  let _ : Fintype (hyperbolicCyclicSubgroup n d) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype (fun γ : hyperbolicCyclicSubgroup n d ↦
    (hyperbolic (ZMod n)).weilE γ.1)]
  ext z
  rw [hyperbolicCyclicVec, Finset.sum_apply, Finset.sum_apply]
  simp_rw [Finset.sum_apply, weilE_hyperbolic_zmod_pair, weilE_apply]
  by_cases hz : z ∈ hyperbolicCyclicSubgroup n d
  · have hrhs : (∑ γ : hyperbolicCyclicSubgroup n d,
        if z = γ.1 then (1 : ℂ) else 0) = 1 :=
      (Finset.sum_eq_single ⟨z, hz⟩
        (fun w _ hw ↦ ite_eq_right fun h ↦ hw (Subtype.ext h.symm))
        (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left rfl)
    rw [hrhs]
    have hzx : z.1 ∈ AddSubgroup.zmultiples (d : ZMod n) ∧
        z.2 ∈ AddSubgroup.zmultiples ((n / d : ℕ) • zmodStdGen n) :=
      (mem_hyperbolicCyclicSubgroup_iff z).mp hz
    have hdx : d ∣ z.1.val := (mem_zmultiples_coe_zmod_iff hd z.1).mp hzx.1
    obtain ⟨b', hb'⟩ := zmodStdGen_surjective n z.2
    have hnd_b' : n / d ∣ b' := by
      have h0 : (b' • zmodStdGen n) (d : ZMod n) = 0 := by
        rw [hb']
        exact (mem_zmultiples_div_nsmul_zmodStdGen_iff hd z.2).mp hzx.2
      change b' • zmodStdGen n (d : ZMod n) = 0 at h0
      rw [zmodStdGen_apply, ← map_nsmul, nsmul_eq_mul, ZMod.toRatAddCircle_eq_zero, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff] at h0
      have h1 : d * (n / d) ∣ b' * d := by rwa [Nat.mul_div_cancel' hd]
      rw [mul_comm d (n / d)] at h1
      exact Nat.dvd_of_mul_dvd_mul_right (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)) h1
    have hnd_n : n / d ∣ n := Nat.div_dvd_of_dvd hd
    let a₀ := z.1.val
    let b₀ := b' % n
    have ha₀ : a₀ ∈ (Finset.range n).filter (d ∣ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt z.1), hdx⟩
    have hb₀ : b₀ ∈ (Finset.range n).filter (n / d ∣ ·) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (NeZero.pos n)),
        (Nat.dvd_mod_iff hnd_n).mpr hnd_b'⟩
    have hb₀_eq : b₀ • zmodStdGen n = z.2 := by
      rw [← hb']
      change (b' % n) • zmodStdGen n = b' • zmodStdGen n
      conv_rhs =>
        rw [← Nat.div_add_mod b' n, add_nsmul, mul_nsmul,
          (nsmul_zmodStdGen_eq_zero_iff n n).mpr dvd_rfl, smul_zero, zero_add]
    have hz_eq : z.1 = (a₀ : ZMod n) ∧ z.2 = b₀ • zmodStdGen n :=
      ⟨(ZMod.natCast_zmod_val z.1).symm, hb₀_eq.symm⟩
    refine (Finset.sum_eq_single a₀ ?_ fun h ↦ absurd ha₀ h).trans ?_
    · intro a ha hne
      refine Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun heq ↦ hne ?_
      have ha_lt := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hv := congrArg ZMod.val heq.1
      rw [ZMod.val_natCast_of_lt ha_lt] at hv
      exact hv.symm
    · refine (Finset.sum_eq_single b₀ ?_ fun h ↦ absurd hb₀ h).trans ?_
      · intro b hb hne
        refine ite_eq_right fun heq ↦ hne ?_
        have hsnd : b₀ • zmodStdGen n = b • zmodStdGen n := hb₀_eq.trans heq.2
        have hsub : ((b₀ : ℤ) - b) • zmodStdGen n = 0 := by
          rw [sub_zsmul, natCast_zsmul, natCast_zsmul, hsnd, add_neg_cancel]
        obtain ⟨k, hk⟩ := (zsmul_zmodStdGen_eq_zero_iff n _).mp hsub
        have hb₀_lt : b₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hb₀).1
        have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
        have hk0 : k = 0 := by nlinarith
        subst hk0
        omega
      · exact ite_eq_left hz_eq
  · have hrhs : (∑ γ : hyperbolicCyclicSubgroup n d,
        if z = γ.1 then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ hz (by rw [h]; exact w.2)
    rw [hrhs]
    refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
    exact ite_eq_right fun h ↦ hz (mem_hyperbolicCyclicSubgroup_of_eq hd
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 h.1 h.2)

private lemma hyperbolicCyclicVec_eq_smul_vecH {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    hyperbolicCyclicVec n d =
      (√n : ℂ) • vecH (hyperbolic (ZMod n)) (hyperbolicCyclicSubgroup n d) 0 0 := by
  classical
  let _ : Fintype (hyperbolicCyclicSubgroup n d) := Fintype.ofFinite _
  have hne : (√n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos n)))
  rw [vecH_eq_sum, natCard_hyperbolicCyclicSubgroup hd, smul_smul, mul_inv_cancel₀ hne, one_smul]
  simp_rw [FiniteBilinearModule.pairing_zero_right, AddChar.map_zero_eq_one, one_smul, zero_add]
  exact (hyperbolicCyclicVec_eq_sum_subgroup hd).trans (finsum_eq_sum_of_fintype _)

theorem hyperbolicCyclicVec_mem_weilInvariantSubspace {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    hyperbolicCyclicVec n d ∈
      weilInvariantSubspace (hyperbolic (ZMod n)) (isNondegenerate_hyperbolic (ZMod n)) := by
  rw [hyperbolicCyclicVec_eq_smul_vecH hd]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weilInvariantSubspace_iff]
  intro ξ
  have hact := weilRep_selfDual_isIsotropic (isNondegenerate_hyperbolic (ZMod n))
    (isIsotropic_hyperbolicCyclicSubgroup hd) (isSelfDual_hyperbolicCyclicSubgroup hd) ξ (0, 0)
  have h0 : mp2zVecAct ξ ((0 : hyperbolic (ZMod n)), (0 : hyperbolic (ZMod n))) = (0, 0) := by
    change (toSL2Z ξ 0 0 • (0 : hyperbolic (ZMod n)) + toSL2Z ξ 0 1 • 0,
      toSL2Z ξ 1 0 • (0 : hyperbolic (ZMod n)) + toSL2Z ξ 1 1 • 0) = (0, 0)
    simp
  have hq : cocycleQ (hyperbolic (ZMod n)) (toSL2Z ξ)
      ((0 : hyperbolic (ZMod n)), (0 : hyperbolic (ZMod n))) = 0 := by
    rw [cocycleQ_def]
    simp only [QuadraticMap.map_zero, FiniteBilinearModule.pairing_zero_left, smul_zero, add_zero]
  rw [h0, hq, AddChar.map_zero_eq_one, one_smul] at hact
  exact hact

theorem hyperbolicCyclicVec_apply_of_mem {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {z : hyperbolic (ZMod n)} (hz : z ∈ hyperbolicCyclicSubgroup n d) :
    hyperbolicCyclicVec n d z = 1 := by
  classical
  let _ : Fintype (hyperbolicCyclicSubgroup n d) := Fintype.ofFinite _
  rw [hyperbolicCyclicVec_eq_sum_subgroup hd,
    finsum_eq_sum_of_fintype (fun γ : hyperbolicCyclicSubgroup n d ↦
      (hyperbolic (ZMod n)).weilE γ.1), Finset.sum_apply]
  simp_rw [weilE_apply]
  exact (Finset.sum_eq_single ⟨z, hz⟩
    (fun w _ hw ↦ ite_eq_right fun h ↦ hw (Subtype.ext h.symm))
    (fun h ↦ absurd (Finset.mem_univ _) h)).trans (ite_eq_left rfl)

theorem hyperbolicCyclicVec_apply_of_notMem {n d : ℕ} [NeZero n] (hd : d ∣ n)
    {z : hyperbolic (ZMod n)} (hz : z ∉ hyperbolicCyclicSubgroup n d) :
    hyperbolicCyclicVec n d z = 0 := by
  classical
  let _ : Fintype (hyperbolicCyclicSubgroup n d) := Fintype.ofFinite _
  rw [hyperbolicCyclicVec_eq_sum_subgroup hd,
    finsum_eq_sum_of_fintype (fun γ : hyperbolicCyclicSubgroup n d ↦
      (hyperbolic (ZMod n)).weilE γ.1), Finset.sum_apply]
  simp_rw [weilE_apply]
  exact Finset.sum_eq_zero fun w _ ↦ ite_eq_right fun h ↦ hz (by rw [h]; exact w.2)

/-- Explicit basis `{a_d}_{d ∣ n}` of `ℂ[H(ℤ/nℤ)]^{inv}` indexed by `n.divisors`. -/
noncomputable def hyperbolicCyclicBasis (n : ℕ) [NeZero n] :
    Module.Basis n.divisors ℂ
      (weilInvariantSubspace (hyperbolic (ZMod n)) (isNondegenerate_hyperbolic (ZMod n))) :=
  let _ : Nonempty n.divisors := ⟨⟨1, Nat.one_mem_divisors.mpr (NeZero.ne n)⟩⟩
  have hli : LinearIndependent ℂ fun d : n.divisors ↦
      (⟨hyperbolicCyclicVec n d.1,
          hyperbolicCyclicVec_mem_weilInvariantSubspace (Nat.dvd_of_mem_divisors d.2)⟩ :
        weilInvariantSubspace (hyperbolic (ZMod n)) (isNondegenerate_hyperbolic (ZMod n))) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hne
    push Not at hne
    let S : Finset n.divisors := Finset.univ.filter fun d ↦ c d ≠ 0
    have hS : S.Nonempty := by
      obtain ⟨d, hd⟩ := hne
      exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
    obtain ⟨d₀, hd₀S, hd₀min⟩ := Finset.exists_min_image S (fun d : n.divisors ↦ d.1) hS
    have hc0 : c d₀ ≠ 0 := (Finset.mem_filter.mp hd₀S).2
    let z₀ : hyperbolic (ZMod n) := ((d₀.1 : ZMod n), 0)
    have hsum_val : (∑ d : n.divisors, c d * hyperbolicCyclicVec n d.1 z₀) = 0 := by
      have h0 := congrArg (fun v : weilInvariantSubspace (hyperbolic (ZMod n))
          (isNondegenerate_hyperbolic (ZMod n)) ↦ v.1 z₀) hc
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] using h0
    have hterm : ∀ d : n.divisors, c d * hyperbolicCyclicVec n d.1 z₀ =
        if d = d₀ then c d₀ else 0 := fun d ↦ by
      have hd_dvd : d.1 ∣ n := Nat.dvd_of_mem_divisors d.2
      by_cases hdeq : d = d₀
      · subst hdeq
        have hz₀ : z₀ ∈ hyperbolicCyclicSubgroup n d.1 := by
          rw [mem_hyperbolicCyclicSubgroup_iff]
          exact ⟨AddSubgroup.mem_zmultiples _, AddSubgroup.zero_mem _⟩
        rw [hyperbolicCyclicVec_apply_of_mem hd_dvd hz₀, mul_one, ite_eq_left rfl]
      · rw [ite_eq_right hdeq]
        by_cases hc_zero : c d = 0
        · simp [hc_zero]
        · have hdS : d ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc_zero⟩
          have hle : d₀.1 ≤ d.1 := hd₀min d hdS
          have hnot_mem : z₀ ∉ hyperbolicCyclicSubgroup n d.1 := by
            intro hm
            rw [mem_hyperbolicCyclicSubgroup_iff, mem_zmultiples_coe_zmod_iff hd_dvd] at hm
            have hd_div_d0 : d.1 ∣ d₀.1 := by
              have hd₀_le : d₀.1 ≤ n :=
                Nat.le_of_dvd (NeZero.pos n) (Nat.dvd_of_mem_divisors d₀.2)
              rcases lt_or_eq_of_le hd₀_le with hlt | heq
              · have h1 := hm.1
                rwa [ZMod.val_natCast_of_lt hlt] at h1
              · rw [heq]; exact hd_dvd
            have hle' : d.1 ≤ d₀.1 := Nat.le_of_dvd (Nat.pos_of_mem_divisors d₀.2) hd_div_d0
            exact hdeq (Subtype.ext (le_antisymm hle' hle))
          rw [hyperbolicCyclicVec_apply_of_notMem hd_dvd hnot_mem, mul_zero]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum_val
    exact hc0 hsum_val
  basisOfLinearIndependentOfCardEqFinrank hli
    (by rw [Fintype.card_coe, finrank_weilInvariantSubspace_hyperbolic_zmod])

@[simp] theorem hyperbolicCyclicBasis_apply (n : ℕ) [NeZero n] (d : n.divisors) :
    (hyperbolicCyclicBasis n d : hyperbolic (ZMod n) → ℂ) = hyperbolicCyclicVec n d.1 := by
  let _ : Nonempty n.divisors := ⟨⟨1, Nat.one_mem_divisors.mpr (NeZero.ne n)⟩⟩
  dsimp only [hyperbolicCyclicBasis]
  exact congrArg Subtype.val
    (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) d)

end HyperbolicZMod

end Papers.arxiv_2106_03247
