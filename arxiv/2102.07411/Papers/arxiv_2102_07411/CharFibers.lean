module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Elia, "On the Fiber Characters of
   $\mathbb F^*_{p^m}$ and related Polynomial Algebras", arXiv:2102.07411,
   https://arxiv.org/abs/2102.07411. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_07411.Defs

/-!
# Character Fibers, Order Properties, and Fiber Characteristic Polynomial Identities

This module formalizes the Section 2 preliminary results on power-basis coordinates, $n$-th
power subgroups (`Units.nthPowerSubgroup`), multiplicative fiber characters, character-fiber
partitions and cardinalities, degree bounds, partition identities, and filter sum formulas from
Michele Elia, *On the Fiber Characters of $\mathbb F^*_{p^m}$ and related Polynomial Algebras*
(`arXiv:2102.07411v1`).

## Main declarations

- **Power-basis coordinates and minimal polynomial root**:
  `Papers.arxiv_2102_07411.aeval_minpoly_primitive`,
  `Papers.arxiv_2102_07411.powerCoords_bijective`,
  `Papers.arxiv_2102_07411.powerCoords_injective`,
  `Papers.arxiv_2102_07411.powerCoords_add`,
  `Papers.arxiv_2102_07411.powerCoords_sub`,
  `Papers.arxiv_2102_07411.powerCoords_neg`,
  `Papers.arxiv_2102_07411.powerCoords_smul`,
  `Papers.arxiv_2102_07411.powerCoords_pow_gen`,
  `Papers.arxiv_2102_07411.sum_powerCoords_smul`,
  `Papers.arxiv_2102_07411.sum_powerCoords_val_nsmul`,
  `Papers.arxiv_2102_07411.sum_powerCoords_zsmul`,
  `Papers.arxiv_2102_07411.powerCoords_eq_of_sum_val_nsmul`.
- **Subgroup of $n$-th powers and multiplicative character fibers**:
  `Papers.arxiv_2102_07411.nthPowerSubgroup_eq_zpowers_pow`,
  `Papers.arxiv_2102_07411.natCard_nthPowerSubgroup`,
  `Papers.arxiv_2102_07411.orderOf_pow_gen_eq_quot`,
  `Papers.arxiv_2102_07411.orderOf_fiberMulChar`,
  `Papers.arxiv_2102_07411.fiberMulCharUnitsEquiv`,
  `Papers.arxiv_2102_07411.coe_fiberMulCharUnitsEquiv`,
  `Papers.arxiv_2102_07411.coe_fiberMulCharUnitsEquiv_gen`,
  `Papers.arxiv_2102_07411.mem_charFiber_iff_coset`,
  `Papers.arxiv_2102_07411.mem_charFiber_mk_zero_iff`,
  `Papers.arxiv_2102_07411.mem_charFiber_zero_iff`,
  `Papers.arxiv_2102_07411.mul_mem_charFiber_of_mem_nthPowerSubgroup`,
  `Papers.arxiv_2102_07411.mul_mem_charFiber_of_mem_nthPowerSubgroup'`,
  `Papers.arxiv_2102_07411.ncard_charFiber`,
  `Papers.arxiv_2102_07411.iUnion_charFiber`,
  `Papers.arxiv_2102_07411.existsUnique_mem_charFiber`.
- **Fiber characteristic polynomial identities and degree bounds**:
  `Papers.arxiv_2102_07411.degreeOf_elemMonomialInt_lt`,
  `Papers.arxiv_2102_07411.degreeOf_elemMonomial_lt`,
  `Papers.arxiv_2102_07411.eval_one_elemMonomialInt`,
  `Papers.arxiv_2102_07411.eval_one_elemMonomial`,
  `Papers.arxiv_2102_07411.fiberCharPolyInt_eq_sum_range`,
  `Papers.arxiv_2102_07411.fiberCharPoly_eq_sum_range`,
  `Papers.arxiv_2102_07411.one_add_sum_fiberCharPolyInt`,
  `Papers.arxiv_2102_07411.sum_fiberBasisPoly`,
  `Papers.arxiv_2102_07411.prod_X_sub_one_mul_sum_fiberBasisPoly`,
  `Papers.arxiv_2102_07411.eval_one_fiberCharPolyInt`,
  `Papers.arxiv_2102_07411.eval_one_fiberCharPoly`,
  `Papers.arxiv_2102_07411.degreeOf_fiberCharPolyInt_lt`,
  `Papers.arxiv_2102_07411.degreeOf_fiberCharPoly_lt`,
  `Papers.arxiv_2102_07411.degreeOf_fiberCharPoly_le`,
  `Papers.arxiv_2102_07411.fiberCharPolyInt_eq_sum_filter`,
  `Papers.arxiv_2102_07411.fiberCharPoly_eq_sum_filter`.

## Source correspondence

- Section 2, preliminary setup (`main.tex`, lines 128–175): `aeval_minpoly_primitive`,
  `powerCoords_bijective`, `nthPowerSubgroup_eq_zpowers_pow`, `natCard_nthPowerSubgroup`,
  `orderOf_pow_gen_eq_quot`, `orderOf_fiberMulChar`, `fiberMulCharUnitsEquiv`,
  `mem_charFiber_iff_coset`, `ncard_charFiber`, `iUnion_charFiber`,
  `existsUnique_mem_charFiber`, `degreeOf_elemMonomialInt_lt`, `degreeOf_elemMonomial_lt`,
  `eval_one_elemMonomialInt`, `eval_one_elemMonomial`, `fiberCharPolyInt_eq_sum_range`,
  `fiberCharPoly_eq_sum_range`, `one_add_sum_fiberCharPolyInt`, `sum_fiberBasisPoly`,
  `prod_X_sub_one_mul_sum_fiberBasisPoly`, `eval_one_fiberCharPolyInt`,
  `eval_one_fiberCharPoly`, `degreeOf_fiberCharPolyInt_lt`, `degreeOf_fiberCharPoly_lt`,
  `degreeOf_fiberCharPoly_le`, `fiberCharPolyInt_eq_sum_filter`,
  `fiberCharPoly_eq_sum_filter`.
-/

public section

namespace Papers.arxiv_2102_07411

open Function

/-! ### Power-basis coordinate identities -/

section PowerCoords

/-- `(γ : F)` is a root of its minimal polynomial over `ZMod p`. -/
theorem aeval_minpoly_primitive (p : ℕ) {F : Type*} [Field F] [Algebra (ZMod p) F] (γ : Fˣ) :
    Polynomial.aeval (γ : F) (minpoly (ZMod p) (γ : F)) = 0 :=
  minpoly.aeval (ZMod p) (γ : F)

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- The coordinate map `powerCoords` is bijective. -/
theorem powerCoords_bijective : Function.Bijective (powerCoords p γ hγ hm) := by
  have heq : powerCoords p γ hγ hm = (primitivePowerBasis p γ hγ hm).equivFun :=
    funext (powerCoords_eq_equivFun p γ hγ hm)
  rw [heq]; exact (primitivePowerBasis p γ hγ hm).equivFun.bijective

/-- The coordinate map `powerCoords` is injective. -/
theorem powerCoords_injective : Function.Injective (powerCoords p γ hγ hm) :=
  (powerCoords_bijective p γ hγ hm).injective

@[simp, grind =]
theorem powerCoords_add (α β : F) :
    powerCoords p γ hγ hm (α + β) = powerCoords p γ hγ hm α + powerCoords p γ hγ hm β := by
  simp_rw [powerCoords_eq_equivFun]; exact map_add _ α β

@[simp, grind =]
theorem powerCoords_sub (α β : F) :
    powerCoords p γ hγ hm (α - β) = powerCoords p γ hγ hm α - powerCoords p γ hγ hm β := by
  simp_rw [powerCoords_eq_equivFun]; exact map_sub _ α β

@[simp, grind =]
theorem powerCoords_neg (β : F) : powerCoords p γ hγ hm (-β) = -powerCoords p γ hγ hm β := by
  simp_rw [powerCoords_eq_equivFun]; exact map_neg _ β

@[simp, grind =]
theorem powerCoords_smul (c : ZMod p) (β : F) :
    powerCoords p γ hγ hm (c • β) = c • powerCoords p γ hγ hm β := by
  simp_rw [powerCoords_eq_equivFun]; exact map_smul _ c β

@[simp, grind =]
theorem powerCoords_pow_gen (i : Fin m) :
    powerCoords p γ hγ hm ((γ : F) ^ (i : ℕ)) = Pi.single i 1 := by
  ext j
  rw [powerCoords_apply, ← primitivePowerBasis_apply p γ hγ hm i,
    Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply]
  aesop

@[simp]
theorem sum_powerCoords_smul (β : F) :
    ∑ i : Fin m, powerCoords p γ hγ hm β i • (γ : F) ^ (i : ℕ) = β := by
  simpa [powerCoords_eq_equivFun, primitivePowerBasis_apply] using
    (primitivePowerBasis p γ hγ hm).sum_equivFun β

/-- Expansion of `β` in the primitive power basis using `ℕ`-valued canonical representatives
`(powerCoords p γ hγ hm β i).val`. -/
theorem sum_powerCoords_val_nsmul (β : F) :
    ∑ i : Fin m, (powerCoords p γ hγ hm β i).val • (γ : F) ^ (i : ℕ) = β := by
  have hcast (c : ZMod p) (x : F) : c.val • x = c • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  simp_rw [hcast]; exact sum_powerCoords_smul p γ hγ hm β

/-- Expansion of `β` in the primitive power basis using `ℤ`-cast canonical representatives. -/
theorem sum_powerCoords_zsmul (β : F) :
    ∑ i : Fin m, ((powerCoords p γ hγ hm β i).val : ℤ) • (γ : F) ^ (i : ℕ) = β := by
  simp_rw [natCast_zsmul]; exact sum_powerCoords_val_nsmul p γ hγ hm β

/-- Uniqueness criterion for `powerCoords` from an `ℕ`-scalar expansion
`∑ i : Fin m, (c i).val • (γ : F) ^ (i : ℕ) = β`. -/
theorem powerCoords_eq_of_sum_val_nsmul {c : Fin m → ZMod p} {β : F}
    (hβ : ∑ i : Fin m, (c i).val • (γ : F) ^ (i : ℕ) = β) :
    powerCoords p γ hγ hm β = c := by
  have hcast (a : ZMod p) (x : F) : a.val • x = a • x := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  simp_rw [hcast, ← primitivePowerBasis_apply p γ hγ hm] at hβ
  rw [powerCoords_eq_equivFun, ← hβ, map_sum]
  ext j
  simp only [map_smul, Module.Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · exact fun i _ hij ↦ by simp [hij]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

end PowerCoords

/-! ### Subgroup of $n$-th powers and character fibers -/

section SubgroupPowers

/-- For any generator `γ` of `Fˣ`, the subgroup of $n$-th powers is generated by `γ ^ n`. -/
theorem nthPowerSubgroup_eq_zpowers_pow {F : Type*} [Field F] {γ : Fˣ}
    (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ) :
    Units.nthPowerSubgroup F n = Subgroup.zpowers (γ ^ n) := by
  rw [Units.nthPowerSubgroup_def, MonoidHom.range_eq_map, ← hγ, MonoidHom.map_zpowers,
    powMonoidHom_apply]

/-- When `n ∣ Nat.card F - 1`, the subgroup of $n$-th powers in `Fˣ` has cardinality
`(Nat.card F - 1) / n`. -/
theorem natCard_nthPowerSubgroup {F : Type*} [Field F] [Finite F] {n : ℕ}
    (hn : n ∣ Nat.card F - 1) :
    Nat.card (Units.nthPowerSubgroup F n) = (Nat.card F - 1) / n := by
  rw [Units.nthPowerSubgroup_def, IsCyclic.card_powMonoidHom_range, natCard_units,
    Nat.gcd_eq_right hn]

/-- For any generator `γ` of `Fˣ` and divisor `n` of `Nat.card F - 1`, the power `γ ^ n`
has multiplicative order `(Nat.card F - 1) / n`. -/
theorem orderOf_pow_gen_eq_quot {F : Type*} [Field F] [Finite F] {γ : Fˣ}
    (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    orderOf (γ ^ n) = (Nat.card F - 1) / n := by
  rw [← Nat.card_zpowers, ← nthPowerSubgroup_eq_zpowers_pow hγ n, natCard_nthPowerSubgroup hn]

end SubgroupPowers

section MulCharAndFibers

variable {F : Type*} [Field F] [Finite F]

private lemma forall_mem_zpowers_of_eq_top {G : Type*} [Group G] {g : G}
    (hg : Subgroup.zpowers g = ⊤) (x : G) : x ∈ Subgroup.zpowers g :=
  hg ▸ Subgroup.mem_top x

/-- The multiplicative character `fiberMulChar γ hγ n hn` has exact order `n` in `MulChar F ℂ`. -/
theorem orderOf_fiberMulChar (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (n : ℕ)
    (hn : n ∣ Nat.card F - 1) : orderOf (fiberMulChar γ hγ n hn) = n := by
  have hn0 : 0 < n := pos_of_dvd_natCard_sub_one hn
  rw [orderOf_eq_iff hn0]
  refine ⟨?_, fun m hmn hm0 hpow ↦ ?_⟩
  · ext u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe]
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (forall_mem_zpowers_of_eq_top hγ u)
    rw [fiberMulChar_zpow_gen, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, primitiveRootUnity_pow_self, one_zpow]
  · have hval : (fiberMulChar γ hγ n hn ^ m) (γ : F) = (1 : MulChar F ℂ) (γ : F) :=
      congrArg (fun χ : MulChar F ℂ ↦ χ (γ : F)) hpow
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, fiberMulChar_apply_gen] at hval
    exact Nat.not_dvd_of_pos_of_lt hm0 hmn
      ((isPrimitiveRoot_primitiveRootUnity hn0).pow_eq_one_iff_dvd m |>.mp hval)

/-- When `n = Nat.card F - 1`, `fiberMulChar` restricts on `Fˣ` to a group isomorphism onto the
group `rootsOfUnity (Nat.card F - 1) ℂ` of complex `(Nat.card F - 1)`-th roots of unity. -/
noncomputable def fiberMulCharUnitsEquiv (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) :
    Fˣ ≃* rootsOfUnity (Nat.card F - 1) ℂ := by
  have hq : 0 < Nat.card F - 1 := one_le_natCard_sub_one F
  let _ : NeZero (Nat.card F - 1) := ⟨hq.ne'⟩
  let φ : Fˣ →* rootsOfUnity (Nat.card F - 1) ℂ :=
    { toFun := fun u ↦ ⟨(fiberMulChar γ hγ (Nat.card F - 1) (dvd_refl _)).toUnitHom u, by
        rw [mem_rootsOfUnity, ← map_pow]
        have hu : u ^ (Nat.card F - 1) = 1 := by
          rw [← orderOf_eq_natCard_sub_one hγ]
          obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp (forall_mem_zpowers_of_eq_top hγ u)
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one,
            one_zpow]
        rw [hu, map_one]⟩
      map_one' := by ext; simp
      map_mul' := fun _ _ ↦ by ext; simp }
  refine MulEquiv.ofBijective φ ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro u hu
    have hval : fiberMulChar γ hγ (Nat.card F - 1) (dvd_refl _) (u : F) = 1 :=
      congrArg (fun z : rootsOfUnity (Nat.card F - 1) ℂ ↦ ((z : ℂˣ) : ℂ)) (MonoidHom.mem_ker.mp hu)
    obtain ⟨k, hk, hk_eq⟩ := exists_pow_lt_eq_of_ne_zero hγ u.ne_zero
    rw [← hk_eq, fiberMulChar_pow_gen] at hval
    have hk0 : k = 0 := Nat.eq_zero_of_dvd_of_lt
      ((isPrimitiveRoot_primitiveRootUnity hq).pow_eq_one_iff_dvd k |>.mp hval) hk
    exact Units.ext (by simpa [hk0] using hk_eq.symm)
  · intro z
    obtain ⟨k, _, hk⟩ := (isPrimitiveRoot_primitiveRootUnity hq).eq_pow_of_pow_eq_one
      ((mem_rootsOfUnity' (Nat.card F - 1) (z : ℂˣ)).mp z.prop)
    refine ⟨γ ^ k, Subtype.ext (Units.ext ?_)⟩
    change fiberMulChar γ hγ (Nat.card F - 1) (dvd_refl _) ((γ ^ k : Fˣ) : F) = ((z : ℂˣ) : ℂ)
    rw [Units.val_pow_eq_pow_val, fiberMulChar_pow_gen, hk]

@[simp, grind =]
theorem coe_fiberMulCharUnitsEquiv (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) (u : Fˣ) :
    (((fiberMulCharUnitsEquiv γ hγ u : rootsOfUnity (Nat.card F - 1) ℂ) : ℂˣ) : ℂ) =
      fiberMulChar γ hγ (Nat.card F - 1) (dvd_refl _) (u : F) := by
  rw [fiberMulCharUnitsEquiv]; rfl

/-- Under `fiberMulCharUnitsEquiv`, the generator `γ` maps to
`primitiveRootUnity (Nat.card F - 1)`. -/
@[grind =]
theorem coe_fiberMulCharUnitsEquiv_gen (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) :
    (((fiberMulCharUnitsEquiv γ hγ γ : rootsOfUnity (Nat.card F - 1) ℂ) : ℂˣ) : ℂ) =
      primitiveRootUnity (Nat.card F - 1) := by
  rw [coe_fiberMulCharUnitsEquiv, fiberMulChar_apply_gen]

/-- Coset characterization of the $k$-th character fiber: `β ∈ charFiber γ hγ hn k` if and only if
`β` belongs to the coset `γ ^ (k : ℕ) * Units.nthPowerSubgroup F n`. -/
theorem mem_charFiber_iff_coset (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) {β : F} :
    β ∈ charFiber γ hγ hn k ↔
      ∃ u ∈ Units.nthPowerSubgroup F n, ((γ ^ (k : ℕ) * u : Fˣ) : F) = β := by
  rw [mem_charFiber_iff]
  constructor
  · rintro ⟨hβ0, hχ⟩
    let u : Fˣ := (γ ^ (k : ℕ))⁻¹ * Units.mk0 β hβ0
    have huv : ((γ ^ (k : ℕ) * u : Fˣ) : F) = β := by simp [u]
    refine ⟨u, ?_, huv⟩
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (forall_mem_zpowers_of_eq_top hγ u)
    have hmul : fiberMulChar γ hγ n hn ((γ ^ (k : ℕ) * u : Fˣ) : F) =
        primitiveRootUnity n ^ (k : ℕ) * primitiveRootUnity n ^ a := by
      rw [Units.val_mul, map_mul, Units.val_pow_eq_pow_val, fiberMulChar_pow_gen, ← ha,
        fiberMulChar_zpow_gen]
    rw [huv, hχ] at hmul
    have hza : primitiveRootUnity n ^ a = 1 := mul_left_cancel₀
      (pow_ne_zero _ (primitiveRootUnity_ne_zero n)) (hmul.symm.trans (mul_one _).symm)
    obtain ⟨t, rfl⟩ := (isPrimitiveRoot_primitiveRootUnity (pos_of_dvd_natCard_sub_one hn))
      |>.zpow_eq_one_iff_dvd a |>.mp hza
    rw [nthPowerSubgroup_eq_zpowers_pow hγ n, Subgroup.mem_zpowers_iff]
    exact ⟨t, by rw [← zpow_natCast, ← zpow_mul, ha]⟩
  · rintro ⟨u, hu, rfl⟩
    rw [nthPowerSubgroup_eq_zpowers_pow hγ n, Subgroup.mem_zpowers_iff] at hu
    obtain ⟨t, rfl⟩ := hu
    refine ⟨Units.ne_zero _, ?_⟩
    have hexp : γ ^ (k : ℕ) * (γ ^ n) ^ t = γ ^ ((n : ℤ) * t + (k : ℕ)) := by
      rw [zpow_add, zpow_mul, zpow_natCast, zpow_natCast, mul_comm]
    rw [hexp, fiberMulChar_gen_mul_add]

/-- The zero-indexed fiber `charFiber γ hγ hn ⟨0, hn0⟩` is the image in `F` of the subgroup
`Units.nthPowerSubgroup F n` of $n$-th powers. -/
theorem mem_charFiber_mk_zero_iff (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (hn0 : 0 < n) {β : F} :
    β ∈ charFiber γ hγ hn ⟨0, hn0⟩ ↔ ∃ u ∈ Units.nthPowerSubgroup F n, (u : F) = β := by
  simpa using mem_charFiber_iff_coset γ hγ hn ⟨0, hn0⟩ (β := β)

/-- When `[NeZero n]`, `charFiber γ hγ hn 0` consists precisely of the $n$-th powers in `Fˣ`. -/
theorem mem_charFiber_zero_iff (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ} [NeZero n]
    (hn : n ∣ Nat.card F - 1) {β : F} :
    β ∈ charFiber γ hγ hn 0 ↔ ∃ u ∈ Units.nthPowerSubgroup F n, (u : F) = β := by
  simpa using mem_charFiber_iff_coset γ hγ hn 0 (β := β)

/-- Each character fiber is closed under left multiplication by $n$-th powers in `Fˣ`. -/
theorem mul_mem_charFiber_of_mem_nthPowerSubgroup {γ : Fˣ} {hγ : Subgroup.zpowers γ = ⊤}
    {n : ℕ} {hn : n ∣ Nat.card F - 1} {k : Fin n} {u : Fˣ}
    (hu : u ∈ Units.nthPowerSubgroup F n)
    {β : F} (hβ : β ∈ charFiber γ hγ hn k) : (u : F) * β ∈ charFiber γ hγ hn k := by
  rw [mem_charFiber_iff_coset] at hβ ⊢
  obtain ⟨w, hw, rfl⟩ := hβ
  exact ⟨u * w, mul_mem hu hw, by push_cast; ring⟩

/-- Each character fiber is closed under right multiplication by $n$-th powers in `Fˣ`. -/
theorem mul_mem_charFiber_of_mem_nthPowerSubgroup' {γ : Fˣ} {hγ : Subgroup.zpowers γ = ⊤}
    {n : ℕ} {hn : n ∣ Nat.card F - 1} {k : Fin n} {β : F} (hβ : β ∈ charFiber γ hγ hn k)
    {u : Fˣ} (hu : u ∈ Units.nthPowerSubgroup F n) :
    β * (u : F) ∈ charFiber γ hγ hn k :=
  mul_comm β (u : F) ▸ mul_mem_charFiber_of_mem_nthPowerSubgroup hu hβ

/-- Every character fiber `charFiber γ hγ hn k` has cardinality `(Nat.card F - 1) / n`. -/
theorem ncard_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    (charFiber γ hγ hn k).ncard = (Nat.card F - 1) / n := by
  have heq : charFiber γ hγ hn k =
      (fun u : Fˣ ↦ ((γ ^ (k : ℕ) * u : Fˣ) : F)) ''
        (Units.nthPowerSubgroup F n : Set Fˣ) := by
    ext β; rw [mem_charFiber_iff_coset]; simp
  have hinj : Function.Injective (fun u : Fˣ ↦ ((γ ^ (k : ℕ) * u : Fˣ) : F)) :=
    fun _ _ h ↦ mul_left_cancel (Units.ext h)
  rw [heq, Set.ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq]
  exact natCard_nthPowerSubgroup hn

/-- The character fibers `charFiber γ hγ hn k` (`k : Fin n`) partition the nonzero elements
`{0}ᶜ` of `F`. -/
theorem iUnion_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) : (⋃ k : Fin n, charFiber γ hγ hn k) = ({0} : Set F)ᶜ := by
  ext β
  simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hβ⟩ ↦ ne_zero_of_mem_charFiber hβ, fun hβ ↦ ?_⟩
  obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp
    (forall_mem_zpowers_of_eq_top hγ (Units.mk0 β hβ))
  have hn_int : (0 : ℤ) < n := Int.natCast_pos.mpr (pos_of_dvd_natCard_sub_one hn)
  let h : ℕ := (a % (n : ℤ)).toNat
  have hh_lt : h < n := by
    have hlt := Int.emod_lt_of_pos a hn_int
    have hnonneg := Int.emod_nonneg a hn_int.ne'
    omega
  refine ⟨⟨h, hh_lt⟩, ?_⟩
  rw [mem_charFiber_iff]
  have ha_decomp : a = (n : ℤ) * (a / (n : ℤ)) + (h : ℤ) := by
    have hh_eq : (h : ℤ) = a % (n : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg a hn_int.ne')
    rw [hh_eq, Int.mul_ediv_add_emod]
  have hβ_eq : β = ((γ ^ ((n : ℤ) * (a / (n : ℤ)) + h) : Fˣ) : F) := by rw [← ha_decomp, ha]; rfl
  exact ⟨hβ, by rw [hβ_eq, fiberMulChar_gen_mul_add]⟩

/-- Every nonzero element `β : F` belongs to a unique character fiber `charFiber γ hγ hn k`. -/
theorem existsUnique_mem_charFiber (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {n : ℕ}
    (hn : n ∣ Nat.card F - 1) {β : F} (hβ : β ≠ 0) :
    ∃! k : Fin n, β ∈ charFiber γ hγ hn k := by
  have hmem : β ∈ ⋃ k : Fin n, charFiber γ hγ hn k := by
    rw [iUnion_charFiber]
    exact hβ
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hjk
  exact Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hjk) hj hk

end MulCharAndFibers

/-! ### Characteristic polynomial degrees, partition identities, and filter formulas -/

private lemma prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {m : ℕ} (e : Fin m → ℕ) :
    (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) R) ^ e i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul, Finsupp.prod_fintype]
  · rfl
  · exact fun _ ↦ pow_zero _

private lemma sub_one_mul_sum_range_pow {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    (x - 1) * ∑ b ∈ Finset.range k, x ^ b = x ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

section CharacteristicPolynomials

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F] [Algebra (ZMod p) F]
  (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ} (hm : Module.finrank (ZMod p) F = m)

/-- Every associated integral monomial has degree strictly less than `p` in each variable `X i`. -/
theorem degreeOf_elemMonomialInt_lt (β : F) (i : Fin m) :
    MvPolynomial.degreeOf i (elemMonomialInt p γ hγ hm β) < p := by
  rw [elemMonomialInt_def, prod_X_pow_eq_monomial,
    MvPolynomial.degreeOf_monomial_eq _ i one_ne_zero]
  exact ZMod.val_lt (powerCoords p γ hγ hm β i)

/-- Every associated rational monomial has degree strictly less than `p` in each variable `X i`. -/
theorem degreeOf_elemMonomial_lt (β : F) (i : Fin m) :
    MvPolynomial.degreeOf i (elemMonomial p γ hγ hm β) < p := by
  rw [elemMonomial_eq_prod, prod_X_pow_eq_monomial,
    MvPolynomial.degreeOf_monomial_eq _ i one_ne_zero]
  exact ZMod.val_lt (powerCoords p γ hγ hm β i)

@[simp, grind =]
theorem eval_one_elemMonomialInt (β : F) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (elemMonomialInt p γ hγ hm β) = 1 := by
  rw [elemMonomialInt_def, map_prod]; simp

@[simp, grind =]
theorem eval_one_elemMonomial (β : F) :
    MvPolynomial.eval (fun _ ↦ (1 : ℚ)) (elemMonomial p γ hγ hm β) = 1 := by
  rw [elemMonomial_eq_prod, map_prod]; simp

/-- Explicit sum over exponents `t ∈ Finset.range ((Nat.card F - 1) / n)` for `fiberCharPolyInt`. -/
theorem fiberCharPolyInt_eq_sum_range {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPolyInt p γ hγ hm hn k =
      ∑ t ∈ Finset.range ((Nat.card F - 1) / n),
        elemMonomialInt p γ hγ hm ((γ : F) ^ (n * t + (k : ℕ))) := by
  classical
  rw [fiberCharPolyInt_def]
  let g : ℕ → F := fun t ↦ (γ : F) ^ (n * t + (k : ℕ))
  have hinj : Set.InjOn g (Finset.range ((Nat.card F - 1) / n)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
    have hns : n * ((Nat.card F - 1) / n) = Nat.card F - 1 := Nat.mul_div_cancel' hn
    have hk := k.isLt
    have hlt₁ : n * t₁ + (k : ℕ) < orderOf γ := by
      rw [orderOf_eq_natCard_sub_one hγ]; nlinarith
    have hlt₂ : n * t₂ + (k : ℕ) < orderOf γ := by
      rw [orderOf_eq_natCard_sub_one hγ]; nlinarith
    have hexp := pow_injOn_Iio_orderOf hlt₁ hlt₂ (Units.ext (by simpa [g] using heq))
    exact Nat.eq_of_mul_eq_mul_left (pos_of_dvd_natCard_sub_one hn) (Nat.add_right_cancel hexp)
  have himg : Finset.image g (Finset.range ((Nat.card F - 1) / n)) =
      (charFiber γ hγ hn k).toFinite.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro β hβ
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hβ
      rw [Set.Finite.mem_toFinset, mem_charFiber_iff]
      dsimp only [g]
      have hcast : ((γ : F) ^ (n * t + (k : ℕ))) =
          ((γ ^ ((n : ℤ) * (t : ℤ) + (k : ℕ)) : Fˣ) : F) := by norm_cast
      exact ⟨pow_ne_zero _ γ.ne_zero, by rw [hcast, fiberMulChar_gen_mul_add]⟩
    · rw [Finset.card_image_of_injOn hinj, Finset.card_range, ← ncard_charFiber γ hγ hn k,
        Set.ncard_eq_toFinset_card]
  rw [← himg, Finset.sum_image hinj]

/-- Explicit sum over exponents `t ∈ Finset.range ((Nat.card F - 1) / n)` for `fiberCharPoly`. -/
theorem fiberCharPoly_eq_sum_range {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPoly p γ hγ hm hn k =
      ∑ t ∈ Finset.range ((Nat.card F - 1) / n),
        elemMonomial p γ hγ hm ((γ : F) ^ (n * t + (k : ℕ))) := by
  rw [fiberCharPoly_def, fiberCharPolyInt_eq_sum_range, map_sum]; simp_rw [elemMonomial_def]

/-- Partition identity in $\mathbb Z[X_0, \ldots, X_{m-1}]$:
$1 + \sum_{k=0}^{n-1} q_{k+1}(\mathbf X) = \prod_{i=0}^{m-1} \sum_{b=0}^{p-1} X_i^b$. -/
theorem one_add_sum_fiberCharPolyInt {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    1 + ∑ k : Fin n, fiberCharPolyInt p γ hγ hm hn k =
      ∏ i : Fin m, ∑ b ∈ Finset.range p, MvPolynomial.X i ^ b := by
  let _ : Fintype F := Fintype.ofFinite F
  classical
  have hsum_fibers : 1 + ∑ k : Fin n, fiberCharPolyInt p γ hγ hm hn k =
      ∑ β : F, elemMonomialInt p γ hγ hm β := by
    simp_rw [fiberCharPolyInt_def]
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n))
        (fun k ↦ (charFiber γ hγ hn k).toFinite.toFinset) := by
      intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro β hβi hβj
      exact Set.disjoint_left.mp (pairwise_disjoint_charFiber γ hγ hn hij)
        (by simpa using hβi) (by simpa using hβj)
    rw [← Finset.sum_biUnion hdisj]
    have hbiUnion : Finset.univ.biUnion (fun k : Fin n ↦ (charFiber γ hγ hn k).toFinite.toFinset) =
        Finset.univ.erase (0 : F) := by
      ext β; simpa using Set.ext_iff.mp (iUnion_charFiber γ hγ hn) β
    rw [hbiUnion, ← elemMonomialInt_zero p γ hγ hm,
      Finset.add_sum_erase Finset.univ (elemMonomialInt p γ hγ hm) (Finset.mem_univ 0)]
  rw [hsum_fibers]
  have hbij : ∑ β : F, elemMonomialInt p γ hγ hm β =
      ∑ v : Fin m → ZMod p, ∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (v i).val :=
    Fintype.sum_equiv (primitivePowerBasis p γ hγ hm).equivFun.toEquiv _ _
      (fun β ↦ by rw [elemMonomialInt_def, powerCoords_eq_equivFun]; rfl)
  rw [hbij, ← Fintype.prod_sum (fun (i : Fin m) (c : ZMod p) ↦
    (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ c.val)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases p with _ | p
  · exact absurd rfl (Fact.out : Nat.Prime 0).ne_zero
  · exact Fin.sum_univ_eq_sum_range
      (fun b ↦ (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ b) (p + 1)

/-- Partition identity for `fiberBasisPoly` in $\mathbb Q[X_0, \ldots, X_{m-1}]$:
$\sum_{j=0}^n q_j(\mathbf X) = \prod_{i=0}^{m-1} \sum_{b=0}^{p-1} X_i^b$. -/
theorem sum_fiberBasisPoly {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    ∑ j : Fin (n + 1), fiberBasisPoly p γ hγ hm hn j =
      ∏ i : Fin m, ∑ b ∈ Finset.range p, MvPolynomial.X i ^ b := by
  rw [Fin.sum_univ_succ, fiberBasisPoly_zero]
  simp_rw [fiberBasisPoly_succ, fiberCharPoly_def]
  simpa [map_add, map_sum, map_prod] using congrArg (MvPolynomial.map (Int.castRingHom ℚ))
    (one_add_sum_fiberCharPolyInt p γ hγ hm hn)

/-- Cleared-denominator form of the partition identity:
$(\prod_{i=0}^{m-1} (X_i - 1)) \sum_{j=0}^n q_j(\mathbf X) = \prod_{i=0}^{m-1} (X_i^p - 1)$. -/
theorem prod_X_sub_one_mul_sum_fiberBasisPoly {n : ℕ} (hn : n ∣ Nat.card F - 1) :
    (∏ i : Fin m, (MvPolynomial.X i - 1)) *
        ∑ j : Fin (n + 1), fiberBasisPoly p γ hγ hm hn j =
      ∏ i : Fin m, (MvPolynomial.X i ^ p - 1) := by
  rw [sum_fiberBasisPoly, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ sub_one_mul_sum_range_pow (MvPolynomial.X i) p

@[simp, grind =]
theorem eval_one_fiberCharPolyInt {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    MvPolynomial.eval (fun _ ↦ (1 : ℤ)) (fiberCharPolyInt p γ hγ hm hn k) =
      (((Nat.card F - 1) / n : ℕ) : ℤ) := by
  rw [fiberCharPolyInt_def, map_sum]
  simp only [eval_one_elemMonomialInt, Finset.sum_const, Int.nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card, ncard_charFiber γ hγ hn k]

/-- Evaluating any fiber characteristic polynomial at the all-ones vector gives the fiber size
`(Nat.card F - 1) / n`. -/
@[simp, grind =]
theorem eval_one_fiberCharPoly {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    MvPolynomial.eval (fun _ ↦ (1 : ℚ)) (fiberCharPoly p γ hγ hm hn k) =
      ((Nat.card F - 1) / n : ℚ) := by
  rw [fiberCharPoly_eq_sum_toFinset, map_sum]
  simp only [eval_one_elemMonomial, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Set.ncard_eq_toFinset_card, ncard_charFiber γ hγ hn k]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_dvd_natCard_sub_one hn).ne'
  rw [Nat.cast_div hn hn0, Nat.cast_sub Finite.one_lt_card.le, Nat.cast_one]

/-- Every integral fiber characteristic polynomial has degree strictly less than `p` in each
variable `X i`. -/
theorem degreeOf_fiberCharPolyInt_lt {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) (i : Fin m) :
    MvPolynomial.degreeOf i (fiberCharPolyInt p γ hγ hm hn k) < p := by
  rw [fiberCharPolyInt_def]
  exact lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _)
    ((Finset.sup_lt_iff (Fact.out : p.Prime).pos).mpr fun β _ ↦
      degreeOf_elemMonomialInt_lt p γ hγ hm β i)

/-- Every rational fiber characteristic polynomial has degree strictly less than `p` in each
variable `X i`. -/
theorem degreeOf_fiberCharPoly_lt {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) (i : Fin m) :
    MvPolynomial.degreeOf i (fiberCharPoly p γ hγ hm hn k) < p := by
  rw [fiberCharPoly_eq_sum_toFinset]
  exact lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le _ _ _)
    ((Finset.sup_lt_iff (Fact.out : p.Prime).pos).mpr fun β _ ↦
      degreeOf_elemMonomial_lt p γ hγ hm β i)

/-- Every rational fiber characteristic polynomial has degree at most `p - 1` in each variable
`X i`. -/
theorem degreeOf_fiberCharPoly_le {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) (i : Fin m) :
    MvPolynomial.degreeOf i (fiberCharPoly p γ hγ hm hn k) ≤ p - 1 :=
  Nat.le_sub_one_of_lt (degreeOf_fiberCharPoly_lt p γ hγ hm hn k i)

end CharacteristicPolynomials

section FilterFormulas

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod p) F]

/-- Explicit `Finset.filter` formula for `fiberCharPolyInt` on a `Fintype` presentation of `F`
using the coset condition `∃ x : F, x ≠ 0 ∧ (γ : F) ^ (k : ℕ) * x ^ n = β`. -/
theorem fiberCharPolyInt_eq_sum_filter (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPolyInt p γ hγ hm hn k =
      ∑ β ∈ Finset.univ.filter (fun β : F ↦ ∃ x : F, x ≠ 0 ∧ (γ : F) ^ (k : ℕ) * x ^ n = β),
        elemMonomialInt p γ hγ hm β := by
  rw [fiberCharPolyInt_def]
  congr 1
  ext β
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_charFiber_iff_coset, Units.mem_nthPowerSubgroup_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
    exact ⟨(v : F), v.ne_zero, by push_cast; rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨Units.mk0 x hx ^ n, ⟨Units.mk0 x hx, rfl⟩, by push_cast; rfl⟩

/-- Explicit `Finset.filter` formula for `fiberCharPoly` on a `Fintype` presentation of `F`
using the coset condition `∃ x : F, x ≠ 0 ∧ (γ : F) ^ (k : ℕ) * x ^ n = β`. -/
theorem fiberCharPoly_eq_sum_filter (γ : Fˣ) (hγ : Subgroup.zpowers γ = ⊤) {m : ℕ}
    (hm : Module.finrank (ZMod p) F = m) {n : ℕ} (hn : n ∣ Nat.card F - 1) (k : Fin n) :
    fiberCharPoly p γ hγ hm hn k =
      ∑ β ∈ Finset.univ.filter (fun β : F ↦ ∃ x : F, x ≠ 0 ∧ (γ : F) ^ (k : ℕ) * x ^ n = β),
        elemMonomial p γ hγ hm β := by
  rw [fiberCharPoly_def, fiberCharPolyInt_eq_sum_filter, map_sum]; simp_rw [elemMonomial_def]

end FilterFormulas

end Papers.arxiv_2102_07411
