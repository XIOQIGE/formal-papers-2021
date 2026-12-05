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

public import Papers.arxiv_2106_03247.PrimeQuotientAction

/-!
# Erratum 2 and the Orthogonal Complement Basis of `↑_J ℂ[J⊥/J]`

Section 3 (Proposition 3.9 Erratum 2 and Remarks 3.11–3.12 `\label{Jperpiso}`, `\label{rootunit}`)
of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*
(`arXiv:2106.03247`):
- `formbHJ_counterexample_nonisotropic`, `formbHJ_counterexample_dyadic`: dual counterexamples
  isolating the missing hypotheses `A.IsIsotropic J` and `Odd p ∨ ∀ τ ∈ H⊥, 2 • q(τ) = 0` in
  Proposition 3.9 (`\label{formbHJ}`).
- `VecBHJPerpIdx`, `vecBHJPerpBasis`, `isCompl_range_arrowOp_vecBHJPerpSubmodule`: canonical
  orthonormal basis of `(↑_J ℂ[J⊥/J])⊥` inside `A → ℂ` (Remark 3.11).
- `weilRep_vecBHJPerpBasis_monomial`: unconditional monomial root-of-unity `Mp2Z`-action on the
  orthogonal complement basis whenever `J ≤ H` is isotropic and `H⊥/H` has prime exponent `p`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real MatrixGroups

universe u

private lemma weilInner_sum_right' {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [FiniteQuadraticModule.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using
    Finset.sum_comm

private lemma weilInner_sum_left' {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : ι → A → ℂ) (g : A → ℂ) :
    A.weilInner (∑ i ∈ s, f i) g = ∑ i ∈ s, A.weilInner (f i) g := by
  cases nonempty_fintype A
  simpa only [FiniteQuadraticModule.weilInner_eq_sum, Finset.sum_apply, map_sum,
    Finset.sum_mul] using Finset.sum_comm

private lemma vecBHJSum_eq_smul_sum {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) (l : ℤ) (η lam : A)
    [Fintype (QPerp A H)] :
    vecBHJSum hA hc l η lam =
      (√(Nat.card (QPerp A H)) : ℂ)⁻¹ • ∑ q : QPerp A H, bHJTerm hA hc l η lam q := by
  change (√(Nat.card (QPerp A H)) : ℂ)⁻¹ • ∑ᶠ q : QPerp A H, _ = _
  rw [finsum_eq_sum_of_fintype]

private lemma h_le_orthogonalComplement_of_le {A : FiniteQuadraticModule.{u}}
    {H J : AddSubgroup A} (hH : IsQuasiIsotropic A H) (hJH : J ≤ H) :
    H ≤ HPerp A J ∧ HPerp A H ≤ HPerp A J :=
  ⟨((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH).trans
      (A.toFiniteBilinearModule.orthogonalComplement_anti hJH),
    A.toFiniteBilinearModule.orthogonalComplement_anti hJH⟩

/-! ## Erratum 2 (`\label{formbHJ}`): Dual Counterexamples -/

section Erratum2

private lemma expCircle_ne_zero' (θ : AddCircle (1 : ℚ)) : expCircle θ ≠ 0 := by
  intro h
  have hn := TauCeti.norm_expCircle θ
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Erratum 2, part 1 (`\label{formbHJ}`): even when `p = 2` and `∀ τ ∈ H⊥, 2 • q(τ) = 0` holds,
dropping `A.IsIsotropic J` falsifies the `T` formula of Proposition 3.9 on
`A = dyadicCyclic 2 1 ⊥ dyadicU 1` with `H = J = ⟨(2, (0, 0))⟩`. -/
theorem formbHJ_counterexample_nonisotropic :
    ∃ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate) (H HtildePerp J : AddSubgroup A)
      (hH : IsQuasiIsotropic A H) (hc : IsQuasiIsotropicComplement hH HtildePerp)
      (_hexp : ∀ x ∈ HPerp A H, 2 • x ∈ H)
      (_hII : ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0)
      (_hJH : J ≤ H) (hJ : Nat.card J = 2) (_hJ_notIso : ¬ A.IsIsotropic J) (η lam : A),
      weilRep hA mpT (vecBHJ hA hc Nat.prime_two hJ η lam) ≠
        expCircle (A.quadratic lam) •
          vecBHJ hA hc Nat.prime_two hJ (η + lam + xiHComp hA hc) lam := by
  let A : FiniteQuadraticModule.{0} := (dyadicCyclic 2 1).prod (dyadicU 1)
  have hA : A.IsNondegenerate := (FiniteBilinearModule.isNondegenerate_prod
    (dyadicCyclic 2 1).toFiniteBilinearModule (dyadicU 1).toFiniteBilinearModule).mpr
    ⟨(isNondegenerate_dyadicCyclic_iff 2 1).mpr odd_one, isNondegenerate_dyadicU 1⟩
  let mkA : ZMod (2 ^ 2) → ZMod (2 ^ 1) → ZMod (2 ^ 1) → A := fun a u v ↦ (a, (u, v))
  let g₀ : A := mkA 2 0 0
  let H : AddSubgroup A := AddSubgroup.zmultiples g₀
  have h2mod2 : ∀ t : ZMod (2 ^ 1), (2 : ℕ) • t = 0 := by decide
  have h2mod4 : ∀ t : ZMod (2 ^ 2), 2 * t = 0 → t = 0 ∨ t = 2 := by decide
  have hnot2mod4 : ∀ t : ZMod (2 ^ 2), 2 * t ≠ 0 → t = 1 ∨ t = 3 := by decide
  have hg₀2 : 2 • g₀ = 0 := by
    refine Prod.ext ?_ (Prod.ext (h2mod2 0) (h2mod2 0))
    change (2 : ℕ) • (2 : ZMod 4) = 0; decide
  have hH_mem_iff : ∀ x : A, x ∈ H ↔ x = 0 ∨ x = g₀ := fun x ↦ by
    rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · rintro ⟨k, rfl⟩
      rw [← Int.emod_add_mul_ediv k 2, add_zsmul, mul_comm 2, mul_zsmul, two_zsmul,
        ← two_nsmul, hg₀2, smul_zero, add_zero]
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · left; rw [h0, zero_zsmul]
      · right; rw [h1, one_zsmul]
    · rintro (rfl | rfl); exacts [⟨0, zero_zsmul _⟩, ⟨1, one_zsmul _⟩]
  have hH_iso_bil : ∀ γ ∈ H, ∀ δ ∈ H, A.toFiniteBilinearModule.pairing γ δ = 0 := by
    intro γ hγ δ hδ
    rcases (hH_mem_iff γ).mp hγ with rfl | rfl <;> rcases (hH_mem_iff δ).mp hδ with rfl | rfl
    · exact FiniteBilinearModule.pairing_zero_left _ _
    · exact FiniteBilinearModule.pairing_zero_left _ _
    · exact FiniteBilinearModule.pairing_zero_right _ _
    · change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing ((2 : ℤ) : ZMod (2 ^ 2))
          ((2 : ℤ) : ZMod (2 ^ 2)) +
        (dyadicU 1).toFiniteBilinearModule.pairing ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1)))
          ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = 0
      rw [dyadicCyclic_pairing_intCast, dyadicU_pairing]
      simp only [MulZeroClass.mul_zero, map_zero, add_zero]
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, by norm_num⟩
  have hH : IsQuasiIsotropic A H :=
    (isQuasiIsotropic_def A H).mpr (A.toFiniteBilinearModule.isIsotropic_def.mpr hH_iso_bil)
  have hqg₀ : A.quadratic g₀ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (dyadicCyclic 2 1).quadratic ((2 : ℤ) : ZMod (2 ^ 2)) +
      (dyadicU 1).quadratic ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = _
    rw [dyadicCyclic_quadratic_intCast, dyadicU_quadratic, MulZeroClass.mul_zero, map_zero,
      add_zero]
    congr 1; norm_num
  have hqg₀_ne0 : A.quadratic g₀ ≠ 0 := by
    rw [hqg₀, Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have hn2 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hn]; norm_num
    have h21 := Int.cast_injective hn2
    omega
  have hJ_notIso : ¬ A.IsIsotropic H := fun h ↦ hqg₀_ne0 (A.isIsotropic_def.mp h g₀
    ((hH_mem_iff g₀).mpr (Or.inr rfl)))
  have hH0_bot : isotropicPart hH = ⊥ := eq_bot_iff.mpr fun x ⟨hxH, hxq⟩ ↦ by
    rcases (hH_mem_iff x).mp hxH with rfl | rfl
    · exact rfl
    · exact absurd hxq hqg₀_ne0
  have hH_perp_iff : ∀ a : ZMod (2 ^ 2), ∀ u v : ZMod (2 ^ 1),
      mkA a u v ∈ HPerp A H ↔ (2 : ZMod (2 ^ 2)) * a = 0 := fun a u v ↦ by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; constructor
    · intro h
      have h1 := h g₀ ((hH_mem_iff g₀).mpr (Or.inr rfl))
      have hu0 : (dyadicU 1).toFiniteBilinearModule.pairing (u, v)
          ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = 0 := by
        rw [dyadicU_pairing]; simp
      change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing a ((2 : ℤ) : ZMod (2 ^ 2)) +
        (dyadicU 1).toFiniteBilinearModule.pairing (u, v)
          ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = 0 at h1
      rw [hu0, add_zero] at h1
      obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (n := 2 ^ 2) a
      rw [dyadicCyclic_pairing_intCast] at h1
      push_cast at h1
      rw [show ((1 : ℚ) * j * 2 / 2 ^ 2 : ℚ) =
          ((2 * j : ℤ) : ℚ) / ((2 ^ 2 : ℕ) : ℚ) by push_cast; ring,
        AddCircle.coe_intCast_div_natCast_eq_zero_iff (by norm_num)] at h1
      rw [← Int.cast_ofNat, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
      obtain ⟨q, hq⟩ := h1
      exact ⟨q, hq⟩
    · intro ha γ hγ
      rcases (hH_mem_iff γ).mp hγ with rfl | rfl
      · exact FiniteBilinearModule.pairing_zero_right _ _
      · have hu0 : (dyadicU 1).toFiniteBilinearModule.pairing (u, v)
            ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = 0 := by
          rw [dyadicU_pairing]; simp
        change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing a ((2 : ℤ) : ZMod (2 ^ 2)) +
          (dyadicU 1).toFiniteBilinearModule.pairing (u, v)
            ((0 : ZMod (2 ^ 1)), (0 : ZMod (2 ^ 1))) = 0
        rw [hu0, add_zero]
        obtain ⟨j, rfl⟩ := ZMod.intCast_surjective (n := 2 ^ 2) a
        rw [← Int.cast_ofNat, ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd] at ha
        obtain ⟨q, hq⟩ := ha
        rw [dyadicCyclic_pairing_intCast]
        exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨q, by
          rw [zsmul_eq_mul, mul_one]; push_cast
          have hq' : (2 : ℚ) * j = 4 * q := by exact_mod_cast hq
          linarith⟩
  let HtildePerp : AddSubgroup A :=
    (⊥ : AddSubgroup (ZMod (2 ^ 2))).prod (⊤ : AddSubgroup (ZMod (2 ^ 1) × ZMod (2 ^ 1)))
  have hT_mem : ∀ (a : ZMod (2 ^ 2)) (u v : ZMod (2 ^ 1)),
      mkA a u v ∈ HtildePerp ↔ a = 0 := fun a u v ↦ by
    change (a ∈ (⊥ : AddSubgroup (ZMod (2 ^ 2))) ∧
      (u, v) ∈ (⊤ : AddSubgroup (ZMod (2 ^ 1) × ZMod (2 ^ 1)))) ↔ a = 0
    simp
  have hc : IsQuasiIsotropicComplement hH HtildePerp :=
    { isotropicPart_le := hH0_bot ▸ bot_le
      le_orthogonalComplement := fun ⟨a, u, v⟩ hx ↦
        (hH_perp_iff a u v).mpr (by rw [(hT_mem a u v).mp hx]; simp)
      inf_eq := by
        rw [hH0_bot]; refine eq_bot_iff.mpr fun x ⟨hxH, hxT⟩ ↦ ?_
        rcases x with ⟨a, ⟨u, v⟩⟩
        let a' : ZMod (2 ^ 2) := a
        let u' : ZMod (2 ^ 1) := u
        let v' : ZMod (2 ^ 1) := v
        have hx1 := (hT_mem a' u' v').mp hxT
        rcases (hH_mem_iff _).mp hxH with h0 | h1
        · exact h0
        · exfalso; have h1' := congrArg Prod.fst h1
          have ha2 : a' = 2 := h1'
          rw [hx1] at ha2
          exact (by decide : (0 : ZMod (2 ^ 2)) ≠ 2) ha2
      sup_eq := by
        refine le_antisymm (sup_le ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)
            (fun ⟨a, u, v⟩ hx ↦
              (hH_perp_iff a u v).mpr (by rw [(hT_mem a u v).mp hx]; simp))) fun x hx ↦ ?_
        rcases x with ⟨a, ⟨u, v⟩⟩
        let a' : ZMod (2 ^ 2) := a
        let u' : ZMod (2 ^ 1) := u
        let v' : ZMod (2 ^ 1) := v
        have h2x1 := (hH_perp_iff a' u' v').mp hx
        rcases h2mod4 a' h2x1 with hx0 | hx2
        · exact AddSubgroup.mem_sup_right ((hT_mem a' u' v').mpr hx0)
        · have hx_split : mkA a' u' v' = g₀ + mkA 0 u' v' :=
            Prod.ext (by change a' = 2 + 0; rw [hx2, add_zero])
              (Prod.ext (by change u' = 0 + u'; rw [zero_add])
                (by change v' = 0 + v'; rw [zero_add]))
          change mkA a' u' v' ∈ H ⊔ HtildePerp
          rw [hx_split]
          exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left ((hH_mem_iff g₀).mpr (Or.inr rfl)))
            (AddSubgroup.mem_sup_right ((hT_mem 0 u' v').mpr rfl)) }
  have hexp : ∀ x ∈ HPerp A H, 2 • x ∈ H := fun ⟨a, u, v⟩ hx ↦ by
    let a' : ZMod (2 ^ 2) := a
    let u' : ZMod (2 ^ 1) := u
    let v' : ZMod (2 ^ 1) := v
    have h2x1 := (hH_perp_iff a' u' v').mp hx
    have h2x0 : 2 • mkA a' u' v' = 0 := by
      refine Prod.ext (by change (2 : ℕ) • a' = 0; rwa [nsmul_eq_mul, Nat.cast_ofNat])
        (Prod.ext (h2mod2 u') (h2mod2 v'))
    change 2 • mkA a' u' v' ∈ H; rw [h2x0]; exact H.zero_mem
  have hII : ∀ τ ∈ HPerp A H, 2 • A.quadratic τ = 0 := fun ⟨a, u, v⟩ hτ ↦ by
    let a' : ZMod (2 ^ 2) := a
    let u' : ZMod (2 ^ 1) := u
    let v' : ZMod (2 ^ 1) := v
    have h2τ1 := (hH_perp_iff a' u' v').mp hτ
    have h2u : 2 • (dyadicU 1).quadratic (u', v') = 0 := by
      rw [dyadicU_quadratic, ← map_nsmul, h2mod2 (u' * v'), map_zero]
    change 2 • ((dyadicCyclic 2 1).quadratic a' + (dyadicU 1).quadratic (u', v')) = 0
    rw [smul_add, h2u, add_zero]
    rcases h2mod4 a' h2τ1 with ha0 | ha2
    · have ha' : a = (0 : (dyadicCyclic 2 1).carrier) := ha0
      change 2 • ((dyadicCyclic 2 1).quadratic a) = 0
      rw [ha', map_zero, smul_zero]
    · rw [ha2]
      change 2 • (dyadicCyclic 2 1).quadratic ((2 : ℤ) : ZMod (2 ^ 2)) = 0
      rw [dyadicCyclic_quadratic_intCast, ← AddCircle.coe_nsmul]
      exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, by norm_num⟩
  have hHcard : Nat.card H = 2 := by
    classical
    let eH : Fin 2 ≃ H :=
      { toFun := fun i ↦ if i = 0 then ⟨0, H.zero_mem⟩ else ⟨g₀, (hH_mem_iff g₀).mpr (Or.inr rfl)⟩
        invFun := fun x ↦ if (x.1 : A) = 0 then 0 else 1
        left_inv := fun i ↦ by
          fin_cases i
          · simp
          · have hg0 : g₀ ≠ 0 := fun h ↦
              (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) (congrArg Prod.fst h)
            simp [hg0]
        right_inv := fun x ↦ by
          rcases (hH_mem_iff x.1).mp x.2 with h0 | h1
          · exact Subtype.ext (by simp [h0])
          · have hg0 : g₀ ≠ 0 := fun h ↦
              (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) (congrArg Prod.fst h)
            exact Subtype.ext (by simp [h1, hg0]) }
    rw [← Nat.card_congr eH, Nat.card_fin]
  let η : A := 0
  let lam : A := mkA 1 0 0
  have hlam_not : lam ∉ HPerp A H := fun h ↦
    (by decide : (2 : ZMod (2 ^ 2)) * 1 ≠ 0) ((hH_perp_iff 1 0 0).mp h)
  have hb0 : bParam hA Nat.prime_two hHcard η lam = 0 := by
    have hlt := bParam_lt hA Nat.prime_two hHcard η lam
    have hnn := bParam_nonneg hA Nat.prime_two hHcard η lam
    by_contra hne
    have h1 : bParam hA Nat.prime_two hHcard η lam = 1 := by omega
    have hm := sub_bParam_smul_mem hA Nat.prime_two hHcard η lam hlam_not
    rw [h1, one_smul, show η - lam = -lam from zero_sub _, neg_mem_iff] at hm
    exact hlam_not hm
  have hξ_eq : xiHComp hA hc = mkA 1 0 0 ∨ xiHComp hA hc = mkA 3 0 0 := by
    have hT0 := xiHComp_pairing_complement hA hc
    have h10 : mkA 0 1 0 ∈ HtildePerp := (hT_mem 0 1 0).mpr rfl
    have h01 : mkA 0 0 1 ∈ HtildePerp := (hT_mem 0 0 1).mpr rfl
    rcases hxi : xiHComp hA hc with ⟨a, ⟨u, v⟩⟩
    let a' : ZMod (2 ^ 2) := a
    let u' : ZMod (2 ^ 1) := u
    let v' : ZMod (2 ^ 1) := v
    have hxi' : xiHComp hA hc = mkA a' u' v' := hxi
    have hp10 := hT0 _ h10
    have hp01 := hT0 _ h01
    rw [hxi'] at hp10 hp01
    change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing 0 a' +
      (dyadicU 1).toFiniteBilinearModule.pairing (1, 0) (u', v') = 0 at hp10
    change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing 0 a' +
      (dyadicU 1).toFiniteBilinearModule.pairing (0, 1) (u', v') = 0 at hp01
    rw [FiniteBilinearModule.pairing_zero_left, zero_add, dyadicU_pairing] at hp10 hp01
    simp only [MulZeroClass.mul_zero, zero_add, add_zero, one_mul, mul_one, zero_mul,
      ZMod.toRatAddCircle_eq_zero] at hp10 hp01
    have hu0 : u' = 0 := hp01
    have hv0 : v' = 0 := hp10
    have hsub := xiHComp_pairing_sub hA hc g₀ ((hH_mem_iff g₀).mpr (Or.inr rfl))
    rw [hqg₀, hxi'] at hsub
    have h1_not : (2 : ZMod (2 ^ 2)) * a' ≠ 0 := fun h2 ↦ by
      have hmem : mkA a' u' v' ∈ HPerp A H := (hH_perp_iff a' u' v').mpr h2
      have hpair0 := (A.toFiniteBilinearModule.mem_orthogonalComplement_iff H _).mp hmem g₀
        ((hH_mem_iff g₀).mpr (Or.inr rfl))
      rw [A.toFiniteBilinearModule.pairing_comm] at hpair0
      change A.toFiniteBilinearModule.pairing g₀ (mkA a' u' v') = 0 at hpair0
      exact hqg₀_ne0 (hqg₀.trans (hsub.trans hpair0))
    rcases hnot2mod4 a' h1_not with ha | ha <;> [left; right] <;>
      · change mkA a' u' v' = _; exact Prod.ext ha (Prod.ext hu0 hv0)
  have hη'_mem : η + lam + xiHComp hA hc ∈ H := by
    rw [hH_mem_iff]
    rcases hξ_eq with h1 | h3
    · right; rw [h1]
      exact Prod.ext (by change (0 : ZMod 4) + 1 + 1 = 2; decide) (Prod.ext (by decide) (by decide))
    · left; rw [h3]
      exact Prod.ext (by change (0 : ZMod 4) + 1 + 3 = 0; decide) (Prod.ext (by decide) (by decide))
  have hbp' : bParam hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam = 0 := by
    have hmemJ : η + lam + xiHComp hA hc ∈ HPerp A H :=
      (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hη'_mem
    have hlt := bParam_lt hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam
    have hnn := bParam_nonneg hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam
    by_contra hne
    have h1 : bParam hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam = 1 := by omega
    have hm := sub_bParam_smul_mem hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam hlam_not
    rw [h1, one_smul] at hm
    have hlam_mem := (HPerp A H).sub_mem hmemJ hm
    rw [sub_sub_cancel] at hlam_mem
    exact hlam_not hlam_mem
  refine ⟨A, hA, H, HtildePerp, H, hH, hc, hexp, hII, le_rfl, hHcard, hJ_notIso, η, lam, ?_⟩
  intro heq
  rw [vecBHJ_of_notMem_perp hA hc Nat.prime_two hHcard hlam_not, hb0,
    vecBHJ_of_notMem_perp hA hc Nat.prime_two hHcard hlam_not, hbp',
    weilRep_mpT_vecBHJSum] at heq
  have heq_sum := smul_right_injective _ (expCircle_ne_zero' _) heq
  let x₀ : A := mkA 1 1 1
  let τ₁ : A := mkA 0 1 1
  have hτ₁_T : τ₁ ∈ HtildePerp := (hT_mem 0 1 1).mpr rfl
  have hτ₁_perp : τ₁ ∈ HPerp A H := hc.le_orthogonalComplement hτ₁_T
  let q₁ : QPerp A H := QuotientAddGroup.mk ⟨τ₁, hτ₁_perp⟩
  have hq_vanish : ∀ (l : ℤ) (q : QPerp A H), q ≠ q₁ →
      bHJTerm hA hc l (η + lam + xiHComp hA hc) lam q x₀ = 0 := fun l q hq ↦ by
    obtain ⟨⟨⟨a, ⟨u, v⟩⟩, hτ⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    let a' : ZMod (2 ^ 2) := a
    let u' : ZMod (2 ^ 1) := u
    let v' : ZMod (2 ^ 1) := v
    have ha_or : a' = 0 ∨ a' = 2 := h2mod4 a' ((hH_perp_iff a' u' v').mp hτ)
    have huv_ne : u' ≠ 1 ∨ v' ≠ 1 := by
      by_contra h11; push Not at h11; obtain ⟨hu1, hv1⟩ := h11
      apply hq; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
      change mkA a' u' v' - τ₁ ∈ H
      rw [hH_mem_iff]
      rcases ha_or with ha0 | ha2
      · left; exact Prod.ext (by change a' - 0 = 0; rw [ha0, sub_zero])
          (Prod.ext (by change u' - 1 = 0; rw [hu1, sub_self])
            (by change v' - 1 = 0; rw [hv1, sub_self]))
      · right; exact Prod.ext (by change a' - 0 = 2; rw [ha2, sub_zero])
          (Prod.ext (by change u' - 1 = 0; rw [hu1, sub_self])
            (by change v' - 1 = 0; rw [hv1, sub_self]))
    rw [bHJTerm_mk, Pi.smul_apply, smul_eq_mul, vecH_apply_of_sub_notMem, mul_zero]
    intro hxH
    rcases (hH_mem_iff _).mp hxH with h0 | h1
    · have hu := congrArg (fun z : A ↦ z.2.1) h0
      have hv := congrArg (fun z : A ↦ z.2.2) h0
      change (1 : ZMod (2 ^ 1)) - (0 + u') = 0 at hu
      change (1 : ZMod (2 ^ 1)) - (0 + v') = 0 at hv
      rw [zero_add, sub_eq_zero] at hu hv
      exact huv_ne.elim (· hu.symm) (· hv.symm)
    · have hu := congrArg (fun z : A ↦ z.2.1) h1
      have hv := congrArg (fun z : A ↦ z.2.2) h1
      change (1 : ZMod (2 ^ 1)) - (0 + u') = 0 at hu
      change (1 : ZMod (2 ^ 1)) - (0 + v') = 0 at hv
      rw [zero_add, sub_eq_zero] at hu hv
      exact huv_ne.elim (· hu.symm) (· hv.symm)
  have hvec_q1 : vecH A H (η + lam + xiHComp hA hc) (lam + τ₁) x₀ = (√(Nat.card H) : ℂ)⁻¹ := by
    have hdiff : x₀ - (lam + τ₁) = 0 := Prod.ext
      (by change (1 : ZMod 4) - (1 + 0) = 0; decide)
      (Prod.ext (by change (1 : ZMod 2) - (0 + 1) = 0; decide)
        (by change (1 : ZMod 2) - (0 + 1) = 0; decide))
    rw [vecH_apply_of_sub_mem (hdiff ▸ H.zero_mem), hdiff,
      FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one, mul_one]
  have hval := congrFun heq_sum x₀
  classical
  cases nonempty_fintype (QPerp A H)
  simp only [vecBHJSum_eq_smul_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.sum_eq_single q₁ (fun q _ hq ↦ hq_vanish _ q hq)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hval
  have hpair_η' : A.toFiniteBilinearModule.pairing τ₁ (η + lam + xiHComp hA hc) = 0 := by
    rcases hξ_eq with h1 | h3
    · rw [h1, show η + lam + mkA 1 0 0 = mkA 2 0 0 from Prod.ext
        (by change (0 : ZMod 4) + 1 + 1 = 2; decide)
        (Prod.ext (by change (0 : ZMod 2) + 0 + 0 = 0; decide)
          (by change (0 : ZMod 2) + 0 + 0 = 0; decide))]
      change (dyadicCyclic 2 1).toFiniteBilinearModule.pairing ((0 : ℤ) : ZMod (2 ^ 2))
          ((2 : ℤ) : ZMod (2 ^ 2)) +
        (dyadicU 1).toFiniteBilinearModule.pairing (1, 1) (0, 0) = 0
      rw [dyadicCyclic_pairing_intCast, dyadicU_pairing]
      simp
    · rw [h3, show η + lam + mkA 3 0 0 = 0 from Prod.ext
        (by change (0 : ZMod 4) + 1 + 3 = 0; decide)
        (Prod.ext (by change (0 : ZMod 2) + 0 + 0 = 0; decide)
          (by change (0 : ZMod 2) + 0 + 0 = 0; decide)),
        FiniteBilinearModule.pairing_zero_right]
  have hpair_xi : A.toFiniteBilinearModule.pairing τ₁ (xiHComp hA hc) = 0 :=
    xiHComp_pairing_complement hA hc τ₁ hτ₁_T
  have hqτ₁ : A.quadratic τ₁ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (dyadicCyclic 2 1).quadratic 0 + (dyadicU 1).quadratic (1, 1) = _
    rw [map_zero, zero_add, dyadicU_quadratic, mul_one,
      ← Int.cast_one (R := ZMod (2 ^ 1)), ZMod.toRatAddCircle_intCast]
    norm_num
  rw [bHJTerm_mk, bHJTerm_mk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hvec_q1]
    at hval
  dsimp only at hval
  rw [xiLComp_of_odd hA hc (by decide : Odd ((0 : ℤ) + 1)),
    xiLComp_of_even hA hc (by decide : Even (0 : ℤ)), zero_smul,
    sub_zero, map_sub (A.toFiniteBilinearModule.pairing τ₁), hpair_η', hpair_xi, sub_zero,
    zero_add, zero_add, one_zsmul, hqτ₁, TauCeti.expCircle_one_div_two, add_zero,
    AddChar.map_zero_eq_one, one_mul] at hval
  have hne0 : (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr Nat.card_pos)))) (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))))
  apply hne0
  have h0 : (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (1 * (√(Nat.card H) : ℂ)⁻¹) -
      (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (-1 * (√(Nat.card H) : ℂ)⁻¹) = 0 := by
    rw [one_mul, ← hval, sub_self]
  linear_combination (2 : ℂ)⁻¹ * h0

/-- Erratum 2, part 2 (`\label{formbHJ}`): even when `J` is isotropic (`A.IsIsotropic J`),
dropping `∀ τ ∈ H⊥, 2 • q(τ) = 0` at `p = 2` falsifies the `T` formula of Proposition 3.9 on
`A = dyadicU 1 ⊥ dyadicCyclic 1 1` with `H = J = ({0, 1} × {0}) × {0}`. -/
theorem formbHJ_counterexample_dyadic :
    ∃ (A : FiniteQuadraticModule.{0}) (hA : A.IsNondegenerate) (H HtildePerp J : AddSubgroup A)
      (hH : IsQuasiIsotropic A H) (hc : IsQuasiIsotropicComplement hH HtildePerp)
      (_hexp : ∀ x ∈ HPerp A H, 2 • x ∈ H)
      (_hJH : J ≤ H) (hJ : Nat.card J = 2) (_hJ_iso : A.IsIsotropic J) (η lam : A),
      weilRep hA mpT (vecBHJ hA hc Nat.prime_two hJ η lam) ≠
        expCircle (A.quadratic lam) •
          vecBHJ hA hc Nat.prime_two hJ (η + lam + xiHComp hA hc) lam := by
  let A : FiniteQuadraticModule.{0} := (dyadicU 1).prod (dyadicCyclic 1 1)
  have hA : A.IsNondegenerate := (FiniteBilinearModule.isNondegenerate_prod
    (dyadicU 1).toFiniteBilinearModule (dyadicCyclic 1 1).toFiniteBilinearModule).mpr
    ⟨isNondegenerate_dyadicU 1, (isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one⟩
  let H₀ : AddSubgroup (ZMod (2 ^ 1) × ZMod (2 ^ 1)) :=
    (⊤ : AddSubgroup (ZMod (2 ^ 1))).prod (⊥ : AddSubgroup (ZMod (2 ^ 1)))
  let H : AddSubgroup A := H₀.prod (⊥ : AddSubgroup (ZMod (2 ^ 1)))
  have hH_iso : A.IsIsotropic H := by
    rw [A.isIsotropic_def]; rintro ⟨⟨a, b⟩, c⟩ hx
    obtain ⟨hab, hc0⟩ := AddSubgroup.mem_prod.mp hx
    have hb0 : b = 0 := (AddSubgroup.mem_prod.mp hab).2
    have hc0' : c = 0 := AddSubgroup.mem_bot.mp hc0
    change (dyadicU 1).quadratic (a, b) + (dyadicCyclic 1 1).quadratic c = 0
    simp [hb0, hc0']
  have hH : IsQuasiIsotropic A H :=
    (isQuasiIsotropic_iff_le_orthogonalComplement A H).mpr (hH_iso.le_orthogonalComplement A)
  have hH_perp_iff : ∀ x : A, x ∈ HPerp A H ↔ x.1.2 = 0 := fun ⟨⟨a, b⟩, c⟩ ↦ by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; constructor
    · intro h
      have h1 := h ((1, 0), 0) (AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_prod.mpr
        ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩)
      change (dyadicU 1).toFiniteBilinearModule.pairing (a, b) (1, 0) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing c 0 = 0 at h1
      rw [FiniteBilinearModule.pairing_zero_right, add_zero, dyadicU_pairing,
        ZMod.toRatAddCircle_eq_zero] at h1
      simpa using h1
    · rintro rfl ⟨⟨x₁, x₂⟩, y⟩ hy
      obtain ⟨hx, hy0⟩ := AddSubgroup.mem_prod.mp hy
      have hx2 : x₂ = 0 := (AddSubgroup.mem_prod.mp hx).2
      have hy0' : y = 0 := AddSubgroup.mem_bot.mp hy0
      subst hx2; subst hy0'
      change (dyadicU 1).toFiniteBilinearModule.pairing (a, 0) (x₁, 0) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing c 0 = 0
      simp
  let HtildePerp : AddSubgroup A := HPerp A H
  have h2all : ∀ x : A, 2 • x = 0 := fun ⟨⟨a, b⟩, c⟩ ↦ by
    have h2 : (2 : ZMod (2 ^ 1)) = 0 := by decide
    have hc_mul : (2 : ℕ) • c = 0 := by
      let c' : ZMod (2 ^ 1) := c
      change (2 : ℕ) • c' = 0; rw [nsmul_eq_mul]; simp [h2]
    refine Prod.ext (Prod.ext ?_ ?_) hc_mul
    · change (2 : ℕ) • (a : ZMod (2 ^ 1)) = 0; rw [nsmul_eq_mul]; simp [h2]
    · change (2 : ℕ) • (b : ZMod (2 ^ 1)) = 0; rw [nsmul_eq_mul]; simp [h2]
  have hc : IsQuasiIsotropicComplement hH HtildePerp :=
    { isotropicPart_le := (isotropicPart_eq_self_of_isIsotropic hH hH_iso).symm ▸
        ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)
      le_orthogonalComplement := le_rfl
      inf_eq := (inf_of_le_left ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH)).trans
        (isotropicPart_eq_self_of_isIsotropic hH hH_iso).symm
      sup_eq := sup_of_le_right ((isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH) }
  have hexp : ∀ x ∈ HPerp A H, 2 • x ∈ H := fun x _ ↦ by rw [h2all x]; exact H.zero_mem
  have hHcard : Nat.card H = 2 := by
    let eH : ZMod (2 ^ 1) ≃ H :=
      { toFun := fun a ↦ ⟨((a, 0), 0), AddSubgroup.mem_prod.mpr
          ⟨AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩⟩
        invFun := fun x ↦ x.1.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          rcases x with ⟨⟨⟨a, b⟩, c⟩, hx⟩
          obtain ⟨hab, hc0⟩ := AddSubgroup.mem_prod.mp hx
          have hb0 : b = 0 := (AddSubgroup.mem_prod.mp hab).2
          have hc0' : c = 0 := AddSubgroup.mem_bot.mp hc0
          subst hb0; subst hc0'; rfl }
    rw [← Nat.card_congr eH, Nat.card_zmod]; norm_num
  have hξ_mem : xiHComp hA hc ∈ H := by
    suffices hpp : xiHComp hA hc ∈ A.toFiniteBilinearModule.orthogonalComplement
        (A.toFiniteBilinearModule.orthogonalComplement H) by
      rwa [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_orthogonalComplement
        A.toFiniteBilinearModule hA H] at hpp
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    intro x hx; rw [← hc.sup_eq] at hx
    obtain ⟨γ, hγH, τ, hτT, rfl⟩ := AddSubgroup.mem_sup.mp hx
    rw [A.toFiniteBilinearModule.pairing_comm, A.toFiniteBilinearModule.pairing_add_left,
      xiHComp_pairing_complement hA hc τ hτT, add_zero, ← xiHComp_pairing_sub hA hc γ hγH,
      A.isIsotropic_def.mp hH_iso γ hγH]
  let lam : A := ((0, (1 : ZMod (2 ^ 1))), (0 : ZMod (2 ^ 1)))
  let η : A := lam
  have hlam_not : lam ∉ HPerp A H := by rw [hH_perp_iff]; decide
  have hb1 : bParam hA Nat.prime_two hHcard η lam = 1 := by
    have hlt := bParam_lt hA Nat.prime_two hHcard η lam
    have hnn := bParam_nonneg hA Nat.prime_two hHcard η lam
    by_contra hne
    have h0 : bParam hA Nat.prime_two hHcard η lam = 0 := by omega
    have hm := sub_bParam_smul_mem hA Nat.prime_two hHcard η lam hlam_not
    rw [h0, zero_smul, sub_zero] at hm; exact hlam_not hm
  have hη'_eq : η + lam + xiHComp hA hc = xiHComp hA hc := by
    rw [show η + lam = 2 • lam from (two_nsmul lam).symm, h2all lam, zero_add]
  have hbp0 : bParam hA Nat.prime_two hHcard (η + lam + xiHComp hA hc) lam = 0 := by
    rw [hη'_eq]
    have hξp : xiHComp hA hc ∈ HPerp A H :=
      (isQuasiIsotropic_iff_le_orthogonalComplement A H).mp hH hξ_mem
    have hlt := bParam_lt hA Nat.prime_two hHcard (xiHComp hA hc) lam
    have hnn := bParam_nonneg hA Nat.prime_two hHcard (xiHComp hA hc) lam
    by_contra hne
    have h1 : bParam hA Nat.prime_two hHcard (xiHComp hA hc) lam = 1 := by omega
    have hm := sub_bParam_smul_mem hA Nat.prime_two hHcard (xiHComp hA hc) lam hlam_not
    rw [h1, one_smul] at hm
    have hlam_mem := (HPerp A H).sub_mem hξp hm
    rw [sub_sub_cancel] at hlam_mem
    exact hlam_not hlam_mem
  refine ⟨A, hA, H, HtildePerp, H, hH, hc, hexp, le_rfl, hHcard, hH_iso, η, lam, ?_⟩
  intro heq
  rw [vecBHJ_of_notMem_perp hA hc Nat.prime_two hHcard hlam_not, hb1,
    vecBHJ_of_notMem_perp hA hc Nat.prime_two hHcard hlam_not, hbp0,
    weilRep_mpT_vecBHJSum, hη'_eq] at heq
  have heq_sum := smul_right_injective _ (expCircle_ne_zero' _) heq
  let x₀ : A := ((0, (1 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1)))
  let τ₁ : A := ((0, (0 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1)))
  have hτ₁_mem : τ₁ ∈ HPerp A H := (hH_perp_iff τ₁).mpr rfl
  let q₁ : QPerp A H := QuotientAddGroup.mk ⟨τ₁, hτ₁_mem⟩
  have hq_vanish : ∀ (l : ℤ) (q : QPerp A H), q ≠ q₁ →
      bHJTerm hA hc l (xiHComp hA hc) lam q x₀ = 0 := fun l q hq ↦ by
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, hτ⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hb : b = 0 := (hH_perp_iff _).mp hτ
    subst hb
    have hc0 : (c : ZMod (2 ^ 1)) = 0 := by
      let c' : ZMod (2 ^ 1) := c
      have hcv : c'.val = 0 ∨ c'.val = 1 := by have := ZMod.val_lt c'; omega
      change c' = 0; rw [← ZMod.natCast_zmod_val c']
      rcases hcv with h0 | h1
      · simp [h0]
      · exfalso; apply hq; rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf]
        change (((a, (0 : ZMod (2 ^ 1))), c) : A) - τ₁ ∈ H
        rw [show c = (c'.val : ZMod (2 ^ 1)) from (ZMod.natCast_zmod_val c').symm, h1, Nat.cast_one,
          show (((a, (0 : ZMod (2 ^ 1))), (1 : ZMod (2 ^ 1))) : A) - τ₁ =
            ((a, (0 : ZMod (2 ^ 1))), (0 : ZMod (2 ^ 1))) from
            Prod.ext (Prod.ext (sub_zero _) (sub_zero _)) (sub_self _)]
        exact AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_prod.mpr
          ⟨AddSubgroup.mem_top _, rfl⟩, rfl⟩
    subst hc0
    rw [bHJTerm_mk, Pi.smul_apply, smul_eq_mul, vecH_apply_of_sub_notMem, mul_zero]
    intro hxH
    obtain ⟨_, h2⟩ := AddSubgroup.mem_prod.mp hxH
    have h2' := AddSubgroup.mem_bot.mp h2
    change ((1 : ZMod (2 ^ 1)) - ((0 : ZMod (2 ^ 1)) + 0)) = 0 at h2'
    rw [add_zero, sub_zero] at h2'
    exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) h2'
  have hvec_q1 : vecH A H (xiHComp hA hc) (lam + τ₁) x₀ = (√(Nat.card H) : ℂ)⁻¹ := by
    have hdiff : x₀ - (lam + τ₁) = 0 := Prod.ext
      (Prod.ext (by decide) (by change (1 : ZMod 2) - (1 + 0) = 0; decide))
      (by change (1 : ZMod 2) - (0 + 1) = 0; decide)
    rw [vecH_apply_of_sub_mem (hdiff ▸ H.zero_mem), hdiff,
      FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one, mul_one]
  have hval := congrFun heq_sum x₀
  classical
  cases nonempty_fintype (QPerp A H)
  simp only [vecBHJSum_eq_smul_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
    Finset.sum_eq_single q₁ (fun q _ hq ↦ hq_vanish _ q hq)
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at hval
  have hpair_xi : A.toFiniteBilinearModule.pairing τ₁ (xiHComp hA hc) = 0 :=
    xiHComp_pairing_complement hA hc τ₁ hτ₁_mem
  have hqτ₁ : (2 : ℤ) • A.quadratic τ₁ = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (2 : ℤ) • ((dyadicU 1).quadratic (0, 0) +
      (dyadicCyclic 1 1).quadratic (1 : ZMod (2 ^ 1))) = _
    rw [dyadicU_quadratic, MulZeroClass.mul_zero, map_zero, zero_add,
      show (1 : ZMod (2 ^ 1)) = ((1 : ℤ) : ZMod (2 ^ 1)) from Int.cast_one.symm,
      dyadicCyclic_quadratic_intCast, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    norm_num
  rw [bHJTerm_mk, bHJTerm_mk, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hvec_q1]
    at hval
  dsimp only at hval
  rw [xiLComp_of_even hA hc (by decide : Even ((1 : ℤ) + 1)),
    xiLComp_of_even hA hc (by decide : Even (0 : ℤ)), sub_zero, zero_smul, hpair_xi,
    zero_add, zero_add, AddChar.map_zero_eq_one, one_mul, show (1 : ℤ) + 1 = 2 by rfl, hqτ₁,
    TauCeti.expCircle_one_div_two] at hval
  have hne0 : (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (√(Nat.card H) : ℂ)⁻¹ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr
      (Nat.cast_pos.mpr Nat.card_pos)))) (inv_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr Nat.card_pos))))
  apply hne0
  have h0 : (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (1 * (√(Nat.card H) : ℂ)⁻¹) -
      (√(Nat.card (QPerp A H)) : ℂ)⁻¹ * (-1 * (√(Nat.card H) : ℂ)⁻¹) = 0 := by
    rw [one_mul, ← hval, sub_self]
  linear_combination (2 : ℂ)⁻¹ * h0

end Erratum2

/-! ## Remarks 3.11–3.12 (`\label{Jperpiso}`, `\label{rootunit}`): Orthogonal Complement Basis -/

section ComplementBasis

/-- Canonical index type for the orthonormal basis of `(↑_J ℂ[J⊥/J])⊥` modulo Corollary 3.8.
Left branch indexes `(η, λ)` with `λ ∈ J⊥`, `η ∉ J⊥`; right branch indexes `λ ∉ J⊥`, `η : D/H`.
-/
abbrev VecBHJPerpIdx (A : FiniteQuadraticModule.{u}) (H J : AddSubgroup A) : Type u :=
  ({q : A ⧸ HPerp A H // (Quotient.out q : A) ∉ HPerp A J} ×
      {q : A ⧸ H // (Quotient.out q : A) ∈ HPerp A J}) ⊕
    ({q : A ⧸ HPerp A H // (Quotient.out q : A) ∉ HPerp A J} × (A ⧸ H))

/-- Canonical `(η, λ)` representative attached to `i : VecBHJPerpIdx A H J`. -/
noncomputable def vecBHJPerpRep {A : FiniteQuadraticModule.{u}} {H J : AddSubgroup A}
    (i : VecBHJPerpIdx A H J) : A × A :=
  match i with
  | Sum.inl (qη, qlam) => (Quotient.out qη.1, Quotient.out qlam.1)
  | Sum.inr (qlam, qη) => (Quotient.out qη, Quotient.out qlam.1)

@[simp] theorem vecBHJPerpRep_inl {A : FiniteQuadraticModule.{u}} {H J : AddSubgroup A}
    (qη : {q : A ⧸ HPerp A H // (Quotient.out q : A) ∉ HPerp A J})
    (qlam : {q : A ⧸ H // (Quotient.out q : A) ∈ HPerp A J}) :
    vecBHJPerpRep (Sum.inl (qη, qlam)) = (Quotient.out qη.1, Quotient.out qlam.1) := rfl

@[simp] theorem vecBHJPerpRep_inr {A : FiniteQuadraticModule.{u}} {H J : AddSubgroup A}
    (qlam : {q : A ⧸ HPerp A H // (Quotient.out q : A) ∉ HPerp A J}) (qη : A ⧸ H) :
    vecBHJPerpRep (Sum.inr (qlam, qη)) = (Quotient.out qη, Quotient.out qlam.1) := rfl

theorem vecBHJPerpRep_notBothPerp {A : FiniteQuadraticModule.{u}} {H J : AddSubgroup A}
    (i : VecBHJPerpIdx A H J) :
    (vecBHJPerpRep i).1 ∉ HPerp A J ∨ (vecBHJPerpRep i).2 ∉ HPerp A J := by
  rcases i with ⟨qη, _⟩ | ⟨qlam, _⟩
  · exact Or.inl qη.2
  · exact Or.inr qlam.2

/-- Orthonormal basis vector in `(↑_J ℂ[J⊥/J])⊥` indexed by `VecBHJPerpIdx A H J`. -/
noncomputable def vecBHJPerpBasis {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (i : VecBHJPerpIdx A H J) : A → ℂ :=
  vecBHJ hA hc hp hJ (vecBHJPerpRep i).1 (vecBHJPerpRep i).2

/-- Definitional expansion of `vecBHJPerpBasis` in terms of `vecBHJ` and `vecBHJPerpRep`. -/
theorem vecBHJPerpBasis_def {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (i : VecBHJPerpIdx A H J) :
    vecBHJPerpBasis hA hc hp hJ i =
      vecBHJ hA hc hp hJ (vecBHJPerpRep i).1 (vecBHJPerpRep i).2 := rfl

theorem weilInner_vecBHJPerpBasis {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (i j : VecBHJPerpIdx A H J) :
    A.weilInner (vecBHJPerpBasis hA hc hp hJ i) (vecBHJPerpBasis hA hc hp hJ j) =
      @ite ℂ (i = j) (Classical.propDecidable _) 1 0 := by
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl]; exact weilInner_vecBHJ_self hA hc hp hJ _ _
  · rw [ite_eq_right hij]
    rcases i with ⟨qη₁, qlam₁⟩ | ⟨qlam₁, qη₁⟩ <;> rcases j with ⟨qη₂, qlam₂⟩ | ⟨qlam₂, qη₂⟩ <;>
      dsimp only [vecBHJPerpBasis, vecBHJPerpRep] <;>
      rw [weilInner_vecBHJ hA hc hp hJ hJH]
    · rw [ite_eq_left qlam₁.2, ite_eq_left qlam₂.2, weilInner_vecH, ite_eq_right]
      rintro ⟨hlam, hη⟩
      apply hij; congr 1; apply Prod.ext <;> apply Subtype.ext
      · rw [← Quotient.out_eq qη₁.1, ← Quotient.out_eq qη₂.1]
        exact QuotientAddGroup.eq_iff_sub_mem.mpr hη
      · rw [← Quotient.out_eq qlam₂.1, ← Quotient.out_eq qlam₁.1]
        exact (QuotientAddGroup.eq_iff_sub_mem.mpr hlam).symm
    · rw [ite_eq_left qlam₁.2, ite_eq_right qlam₂.2]
    · rw [ite_eq_right qlam₁.2, ite_eq_left qlam₂.2]
    · rw [ite_eq_right qlam₁.2, ite_eq_right qlam₂.2, ite_eq_right]
      rintro ⟨hlam, hη⟩
      have hqlam : qlam₁ = qlam₂ := Subtype.ext (by
        rw [← Quotient.out_eq qlam₁.1, ← Quotient.out_eq qlam₂.1]
        exact QuotientAddGroup.eq_iff_sub_mem.mpr hlam)
      subst hqlam
      rw [sub_self, smul_zero, sub_zero] at hη
      have hqη : qη₁ = qη₂ := by
        rw [← Quotient.out_eq qη₁, ← Quotient.out_eq qη₂]
        exact QuotientAddGroup.eq_iff_sub_mem.mpr hη
      exact absurd (by rw [hqη]) hij

theorem weilInner_arrowOp_vecBHJ_eq_zero {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (φ : A.orthogonalQuotient J hJ_iso → ℂ)
    {η lam : A} (hnot : η ∉ HPerp A J ∨ lam ∉ HPerp A J) :
    A.weilInner (arrowOp A hJ_iso φ) (vecBHJ hA hc hp hJ η lam) = 0 := by
  classical
  cases nonempty_fintype A
  obtain ⟨hH_le_Jperp, hHperp_le_Jperp⟩ := h_le_orthogonalComplement_of_le hH hJH
  have hnot_lam : ∀ {u lam' : A}, lam' ∉ HPerp A J →
      A.weilInner (arrowOp A hJ_iso φ) (vecH A H u lam') = 0 := by
    intro u lam' hlam'
    rw [weilInner_eq_sum, Finset.sum_eq_zero]
    intro x _
    by_cases hx : x ∈ HPerp A J
    · have hsub : x - lam' ∉ H := fun hmem ↦
        hlam' (by simpa only [sub_sub_cancel] using (HPerp A J).sub_mem hx (hH_le_Jperp hmem))
      rw [vecH_apply_of_sub_notMem hsub, mul_zero]
    · rw [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply,
        A.isotropicInd_apply_of_notMem hJ_iso _ hx, smul_zero, map_zero, zero_mul]
  have hnot_eta : ∀ {η' lam' : A}, η' ∉ HPerp A J → lam' ∈ HPerp A J →
      A.weilInner (arrowOp A hJ_iso φ) (vecH A H η' lam') = 0 := by
    intro η' lam' hη' hlam'
    cases nonempty_fintype H
    cases nonempty_fintype J
    have hJ_act : ∀ x ∈ HPerp A J, ∀ δ : J,
        arrowOp A hJ_iso φ (x + δ) = arrowOp A hJ_iso φ x := fun x hx δ ↦ by
      have hxg : x + (δ : A) ∈ HPerp A J :=
        (HPerp A J).add_mem hx (hH_le_Jperp (hJH δ.2))
      simp only [arrowOp_def, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      rw [A.isotropicInd_apply_of_mem hJ_iso _ hxg, A.isotropicInd_apply_of_mem hJ_iso _ hx]
      congr 2; rw [A.orthogonalQuotientMk_eq_iff]; simp
    have hsupp : ∀ x : A, x - lam' ∉ H →
        starRingEnd ℂ (arrowOp A hJ_iso φ x) * vecH A H η' lam' x = 0 := fun x hx ↦ by
      rw [vecH_apply_of_sub_notMem hx, mul_zero]
    have hsumH : A.weilInner (arrowOp A hJ_iso φ) (vecH A H η' lam') =
        ∑ γ : H, starRingEnd ℂ (arrowOp A hJ_iso φ (lam' + γ)) *
          vecH A H η' lam' (lam' + γ) := by
      rw [weilInner_eq_sum,
        ← Finset.sum_subset (Finset.subset_univ (Finset.image (fun γ : H ↦ lam' + γ) Finset.univ))
          (fun x _ hx ↦ hsupp x fun hm ↦ hx <| Finset.mem_image.mpr
            ⟨⟨x - lam', hm⟩, Finset.mem_univ _, add_sub_cancel _ _⟩),
        Finset.sum_image (fun a _ b _ hab ↦ Subtype.ext (add_left_cancel hab))]
    have hJ_ne : (Nat.card J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    apply mul_left_cancel₀ hJ_ne
    rw [mul_zero, hsumH, Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul,
      ← Finset.sum_const]
    have hshift : (∑ _ : J, ∑ γ : H, starRingEnd ℂ (arrowOp A hJ_iso φ (lam' + γ)) *
          vecH A H η' lam' (lam' + γ)) =
        ∑ δ : J, ∑ γ : H, starRingEnd ℂ (arrowOp A hJ_iso φ (lam' + (γ + ⟨δ.1, hJH δ.2⟩ : H))) *
          vecH A H η' lam' (lam' + (γ + ⟨δ.1, hJH δ.2⟩ : H)) := by
      refine Finset.sum_congr rfl fun δ _ ↦ ?_
      exact (Fintype.sum_equiv (Equiv.addRight (⟨δ.1, hJH δ.2⟩ : H)) _ _ fun _ ↦ rfl).symm
    rw [hshift, Finset.sum_comm, Finset.sum_eq_zero]
    intro γ _
    have hmem : lam' + (γ : A) ∈ HPerp A J := (HPerp A J).add_mem hlam' (hH_le_Jperp γ.2)
    have hsum_char : ∑ δ : J, expCircle (A.toFiniteBilinearModule.pairing (δ : A) η') = 0 := by
      have hne0 : A.toFiniteBilinearModule.pairingRestrict J η' ≠ 0 := by
        intro h0; apply hη'
        have hk : η' ∈ (A.toFiniteBilinearModule.pairingRestrict J).ker := h0
        rwa [A.toFiniteBilinearModule.pairingRestrict_ker J] at hk
      simpa only [FiniteBilinearModule.pairingRestrict_apply,
        A.toFiniteBilinearModule.pairing_comm] using
        (CharacterModule.sum_expCircle (A.toFiniteBilinearModule.pairingRestrict J η')).trans
          (ite_eq_right hne0)
    have hterm : ∀ δ : J,
        starRingEnd ℂ (arrowOp A hJ_iso φ (lam' + (γ + ⟨δ.1, hJH δ.2⟩ : H))) *
            vecH A H η' lam' (lam' + (γ + ⟨δ.1, hJH δ.2⟩ : H)) =
          (starRingEnd ℂ (arrowOp A hJ_iso φ (lam' + γ)) *
              ((√(Nat.card H) : ℂ)⁻¹ * expCircle (A.toFiniteBilinearModule.pairing γ η'))) *
            expCircle (A.toFiniteBilinearModule.pairing (δ : A) η') := fun δ ↦ by
      rw [show lam' + ((γ + ⟨δ.1, hJH δ.2⟩ : H) : A) = (lam' + γ) + (δ : A) by
          simp [add_assoc], hJ_act (lam' + γ) hmem δ,
        show (lam' + (γ : A)) + (δ : A) = lam' + ((γ : A) + δ) by abel,
        vecH_mem_apply (H.add_mem γ.2 (hJH δ.2)),
        A.toFiniteBilinearModule.pairing_add_left, AddChar.map_add_eq_mul]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hsum_char, mul_zero]
  by_cases hlam : lam ∈ HPerp A J
  · rw [vecBHJ_of_mem_perp hA hc hp hJ hlam]
    exact hnot_eta (hnot.resolve_right (not_not.mpr hlam)) hlam
  · rw [vecBHJ_of_notMem_perp hA hc hp hJ hlam]
    cases nonempty_fintype (QPerp A H)
    rw [vecBHJSum_eq_smul_sum, weilInner_smul_right, weilInner_sum_right',
      Finset.sum_eq_zero, mul_zero]
    intro q _
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [bHJTerm_mk, weilInner_smul_right, hnot_lam fun hm ↦
        hlam (by simpa only [add_sub_cancel_right] using
          (HPerp A J).sub_mem hm (hHperp_le_Jperp τ.2)),
      mul_zero]

theorem weilInner_arrowOp_vecBHJPerpBasis {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (φ : A.orthogonalQuotient J hJ_iso → ℂ)
    (i : VecBHJPerpIdx A H J) :
    A.weilInner (arrowOp A hJ_iso φ) (vecBHJPerpBasis hA hc hp hJ i) = 0 :=
  weilInner_arrowOp_vecBHJ_eq_zero hA hc hp hJ hJH hJ_iso φ (vecBHJPerpRep_notBothPerp i)

/-- Cardinality partition: `|VecBHJPerpIdx A H J| + |J⊥/J| = |A|`. -/
theorem card_vecBHJPerpIdx {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H J : AddSubgroup A} (hH : IsQuasiIsotropic A H) {p : ℕ} (hp : p.Prime)
    (hJ : Nat.card J = p) (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) :
    Nat.card (VecBHJPerpIdx A H J) + Nat.card (A.orthogonalQuotient J hJ_iso) = Nat.card A := by
  classical
  obtain ⟨hH_le_Jperp, hHperp_le_Jperp⟩ := h_le_orthogonalComplement_of_le hH hJH
  have hmem_card : ∀ (K : AddSubgroup A) (_hKJ : K ≤ HPerp A J),
      Nat.card K * Nat.card {q : A ⧸ K // (Quotient.out q : A) ∈ HPerp A J} =
        Nat.card (HPerp A J) := by
    intro K hKJ
    let e : {q : A ⧸ K // (Quotient.out q : A) ∈ HPerp A J} ≃
        (HPerp A J) ⧸ K.addSubgroupOf (HPerp A J) :=
      { toFun := fun q ↦ QuotientAddGroup.mk ⟨Quotient.out q.1, q.2⟩
        invFun := fun x ↦ ⟨QuotientAddGroup.mk (Quotient.out x).1, by
          have hsub : (Quotient.out (QuotientAddGroup.mk (Quotient.out x).1 : A ⧸ K) : A) -
              (Quotient.out x).1 ∈ K :=
            QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _)
          simpa only [sub_add_cancel] using
            (HPerp A J).add_mem (hKJ hsub) (Quotient.out x).2⟩
        left_inv := fun q ↦ Subtype.ext <| by
          have hsub : ((Quotient.out (QuotientAddGroup.mk ⟨Quotient.out q.1, q.2⟩ :
              (HPerp A J) ⧸ K.addSubgroupOf (HPerp A J)) : HPerp A J) : A) -
              Quotient.out q.1 ∈ K :=
            AddSubgroup.mem_addSubgroupOf.mp
              (QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _))
          calc QuotientAddGroup.mk ((Quotient.out (QuotientAddGroup.mk ⟨Quotient.out q.1, q.2⟩ :
                  (HPerp A J) ⧸ K.addSubgroupOf (HPerp A J)) : HPerp A J) : A)
              = QuotientAddGroup.mk (Quotient.out q.1) := QuotientAddGroup.eq_iff_sub_mem.mpr hsub
            _ = q.1 := Quotient.out_eq q.1
        right_inv := fun x ↦ by
          have hsub : (Quotient.out (QuotientAddGroup.mk (Quotient.out x).1 : A ⧸ K) : A) -
              (Quotient.out x).1 ∈ K :=
            QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq _)
          calc QuotientAddGroup.mk ⟨Quotient.out (QuotientAddGroup.mk (Quotient.out x).1 : A ⧸ K),
                  _⟩
              = QuotientAddGroup.mk (Quotient.out x) :=
                QuotientAddGroup.eq_iff_sub_mem.mpr (AddSubgroup.mem_addSubgroupOf.mpr hsub)
            _ = x := Quotient.out_eq x }
    rw [Nat.card_congr e, ← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hKJ).toEquiv]
    simpa only [AddSubgroup.index_eq_card] using (K.addSubgroupOf (HPerp A J)).card_mul_index
  have hp_Jperp : p * Nat.card (HPerp A J) = Nat.card A := by
    rw [← hJ]
    exact FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      A.toFiniteBilinearModule hA J
  have hH_mul : Nat.card H * Nat.card (HPerp A H) = Nat.card A :=
    FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      A.toFiniteBilinearModule hA H
  have hQ_card : p * Nat.card (A.orthogonalQuotient J hJ_iso) = Nat.card (HPerp A J) := by
    have hK := Nat.card_congr
      (AddSubgroup.addSubgroupOfEquivOfLe (hJ_iso.le_orthogonalComplement A)).toEquiv
    have heq := Nat.card_congr (A.orthogonalQuotientUnderlyingEquiv J hJ_iso).toEquiv
    have hidx := (J.addSubgroupOf (HPerp A J)).card_mul_index
    rw [AddSubgroup.index_eq_card] at hidx
    change Nat.card (J.addSubgroupOf (HPerp A J)) *
      Nat.card (A.toFiniteBilinearModule.orthogonalQuotient J) = Nat.card (HPerp A J) at hidx
    rw [hK, hJ, ← heq] at hidx
    exact hidx
  let a := Nat.card {q : A ⧸ HPerp A H // (Quotient.out q : A) ∈ HPerp A J}
  let b := Nat.card {q : A ⧸ HPerp A H // (Quotient.out q : A) ∉ HPerp A J}
  let c := Nat.card {q : A ⧸ H // (Quotient.out q : A) ∈ HPerp A J}
  let d := Nat.card {q : A ⧸ H // (Quotient.out q : A) ∉ HPerp A J}
  have hab : a + b = Nat.card (A ⧸ HPerp A H) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr
      (Equiv.sumCompl (fun q : A ⧸ HPerp A H ↦ (Quotient.out q : A) ∈ HPerp A J))
  have hcd : c + d = Nat.card (A ⧸ H) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun q : A ⧸ H ↦ (Quotient.out q : A) ∈ HPerp A J))
  have ha_mul : Nat.card (HPerp A H) * a = Nat.card (HPerp A J) :=
    hmem_card (HPerp A H) hHperp_le_Jperp
  have hc_mul : Nat.card H * c = Nat.card (HPerp A J) := hmem_card H hH_le_Jperp
  have hHp_idx : Nat.card (HPerp A H) * (a + b) = Nat.card A := by
    rw [hab]; simpa only [AddSubgroup.index_eq_card] using (HPerp A H).card_mul_index
  have hH_idx : Nat.card H * (c + d) = Nat.card A := by
    rw [hcd]; simpa only [AddSubgroup.index_eq_card] using H.card_mul_index
  have hpa : p * a = a + b := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := HPerp A H))
    calc Nat.card (HPerp A H) * (p * a) = p * (Nat.card (HPerp A H) * a) := by ring
      _ = p * Nat.card (HPerp A J) := by rw [ha_mul]
      _ = Nat.card A := hp_Jperp
      _ = Nat.card (HPerp A H) * (a + b) := hHp_idx.symm
  have hpc : p * c = c + d := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := H))
    calc Nat.card H * (p * c) = p * (Nat.card H * c) := by ring
      _ = p * Nat.card (HPerp A J) := by rw [hc_mul]
      _ = Nat.card A := hp_Jperp
      _ = Nat.card H * (c + d) := hH_idx.symm
  have hac_q : a * c = Nat.card (A.orthogonalQuotient J hJ_iso) := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := A))
    calc Nat.card A * (a * c) = (Nat.card (HPerp A H) * Nat.card H) * (a * c) := by
          rw [mul_comm (Nat.card (HPerp A H)), hH_mul]
      _ = (Nat.card (HPerp A H) * a) * (Nat.card H * c) := by ring
      _ = Nat.card (HPerp A J) * (p * Nat.card (A.orthogonalQuotient J hJ_iso)) := by
          rw [ha_mul, hc_mul, hQ_card]
      _ = (p * Nat.card (HPerp A J)) * Nat.card (A.orthogonalQuotient J hJ_iso) := by ring
      _ = Nat.card A * Nat.card (A.orthogonalQuotient J hJ_iso) := by rw [hp_Jperp]
  have hab_cd : (a + b) * (c + d) = Nat.card A := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := A))
    calc Nat.card A * ((a + b) * (c + d)) =
          (Nat.card (HPerp A H) * Nat.card H) * ((a + b) * (c + d)) := by
          rw [mul_comm (Nat.card (HPerp A H)), hH_mul]
      _ = (Nat.card (HPerp A H) * (a + b)) * (Nat.card H * (c + d)) := by ring
      _ = Nat.card A * Nat.card A := by rw [hHp_idx, hH_idx]
  have hidx_card : Nat.card (VecBHJPerpIdx A H J) = b * c + b * (c + d) := by
    rw [VecBHJPerpIdx, Nat.card_sum, Nat.card_prod, Nat.card_prod, hcd]
  have hp_pos : 0 < p := hp.pos
  have hbc_ad : b * c = a * d := by nlinarith
  rw [hidx_card, ← hac_q, ← hab_cd]
  nlinarith

/-- Span of the orthogonal complement basis `vecBHJPerpBasis` in `A → ℂ`. -/
noncomputable def vecBHJPerpSubmodule {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p) :
    Submodule ℂ (A → ℂ) :=
  Submodule.span ℂ (Set.range (vecBHJPerpBasis hA hc hp hJ))

/-- Definitional expansion of `vecBHJPerpSubmodule` as the span of `vecBHJPerpBasis`. -/
theorem vecBHJPerpSubmodule_def {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p) :
    vecBHJPerpSubmodule hA hc hp hJ =
      Submodule.span ℂ (Set.range (vecBHJPerpBasis hA hc hp hJ)) := rfl

theorem linearIndependent_vecBHJPerpBasis {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) :
    LinearIndependent ℂ (vecBHJPerpBasis hA hc hp hJ) := by
  classical
  cases nonempty_fintype (VecBHJPerpIdx A H J)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hi := congrArg (A.weilInner (vecBHJPerpBasis hA hc hp hJ i)) hg
  rw [weilInner_zero_right, weilInner_sum_right'] at hi
  simp_rw [weilInner_smul_right, weilInner_vecBHJPerpBasis hA hc hp hJ hJH] at hi
  simpa using hi

/-- Remark 3.11 (`\label{Jperpiso}`): `↑_J ℂ[J⊥/J]` and `vecBHJPerpSubmodule` form complementary
orthogonal subspaces of `A → ℂ`. -/
theorem isCompl_range_arrowOp_vecBHJPerpSubmodule {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) :
    IsCompl (LinearMap.range (arrowOp A hJ_iso)) (vecBHJPerpSubmodule hA hc hp hJ) := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype (A.orthogonalQuotient J hJ_iso)
  cases nonempty_fintype (VecBHJPerpIdx A H J)
  have horth : ∀ φ : A.orthogonalQuotient J hJ_iso → ℂ, ∀ y ∈ vecBHJPerpSubmodule hA hc hp hJ,
      A.weilInner (arrowOp A hJ_iso φ) y = 0 := by
    intro φ y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact weilInner_arrowOp_vecBHJPerpBasis hA hc hp hJ hJH hJ_iso φ i
    | zero => exact A.weilInner_zero_right _
    | add u v _ _ ihu ihv => rw [A.weilInner_add_right, ihu, ihv, add_zero]
    | smul c u _ ihu => rw [A.weilInner_smul_right, ihu, mul_zero]
  have hdisj : Disjoint (LinearMap.range (arrowOp A hJ_iso))
      (vecBHJPerpSubmodule hA hc hp hJ) := by
    rw [Submodule.disjoint_def]
    rintro x ⟨φ, rfl⟩ hx
    exact A.weilInner_self_eq_zero_iff.mp (horth φ _ hx)
  have hinj : Function.Injective (arrowOp A hJ_iso) := by
    rw [injective_iff_map_eq_zero]
    intro φ hφ
    rw [← (A.orthogonalQuotient J hJ_iso).weilInner_self_eq_zero_iff,
      ← weilInner_arrowOp (A := A) hJ_iso φ φ, hφ, A.weilInner_zero_left]
  have hrank_range : Module.finrank ℂ (LinearMap.range (arrowOp A hJ_iso)) =
      Nat.card (A.orthogonalQuotient J hJ_iso) := by
    rw [← (LinearEquiv.ofInjective (arrowOp A hJ_iso) hinj).finrank_eq,
      Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
  have hrank_perp : Module.finrank ℂ (vecBHJPerpSubmodule hA hc hp hJ) =
      Nat.card (VecBHJPerpIdx A H J) := by
    rw [vecBHJPerpSubmodule,
      finrank_span_eq_card (linearIndependent_vecBHJPerpBasis hA hc hp hJ hJH),
      Nat.card_eq_fintype_card]
  have hsum : Module.finrank ℂ ↥(LinearMap.range (arrowOp A hJ_iso) ⊔
      vecBHJPerpSubmodule hA hc hp hJ) = Module.finrank ℂ (A → ℂ) := by
    have hs := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range (arrowOp A hJ_iso)) (vecBHJPerpSubmodule hA hc hp hJ)
    rw [hdisj.eq_bot, finrank_bot, add_zero, hrank_range, hrank_perp, add_comm,
      card_vecBHJPerpIdx hA hH hp hJ hJH hJ_iso] at hs
    rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    exact hs
  exact ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq hsum)⟩

/-- Any `vecBHJ η λ` with `η ∉ J⊥ ∨ λ ∉ J⊥` is a root-of-unity scalar multiple of a unique
canonical basis vector `vecBHJPerpBasis hA hc hp hJ i`. -/
theorem vecBHJ_eq_smul_vecBHJPerpBasis {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) {η lam : A} (hnot : η ∉ HPerp A J ∨ lam ∉ HPerp A J) :
    ∃ (θ : AddCircle (1 : ℚ)) (i : VecBHJPerpIdx A H J),
      vecBHJ hA hc hp hJ η lam = expCircle θ • vecBHJPerpBasis hA hc hp hJ i := by
  obtain ⟨hH_le_Jperp, hHperp_le_Jperp⟩ := h_le_orthogonalComplement_of_le hH hJH
  by_cases hlam : lam ∈ HPerp A J
  · have hη : η ∉ HPerp A J := hnot.resolve_right (not_not.mpr hlam)
    let qη : A ⧸ HPerp A H := QuotientAddGroup.mk η
    let qlam : A ⧸ H := QuotientAddGroup.mk lam
    have hqη_not : (Quotient.out qη : A) ∉ HPerp A J := by
      have hsub : (Quotient.out qη : A) - η ∈ HPerp A H :=
        QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qη)
      intro hm
      exact hη (by simpa only [sub_sub_cancel] using (HPerp A J).sub_mem hm (hHperp_le_Jperp hsub))
    have hqlam_mem : (Quotient.out qlam : A) ∈ HPerp A J := by
      have hsub : (Quotient.out qlam : A) - lam ∈ H :=
        QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qlam)
      simpa only [sub_add_cancel] using (HPerp A J).add_mem (hH_le_Jperp hsub) hlam
    let i : VecBHJPerpIdx A H J := Sum.inl (⟨qη, hqη_not⟩, ⟨qlam, hqlam_mem⟩)
    have hδ : lam - Quotient.out qlam ∈ H := by
      rw [← neg_mem_iff, neg_sub]; exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qlam)
    have hη_sub : η - Quotient.out qη ∈ HPerp A H := by
      rw [← neg_mem_iff, neg_sub]; exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qη)
    refine ⟨-A.toFiniteBilinearModule.pairing (lam - Quotient.out qlam) η, i, ?_⟩
    rw [vecBHJPerpBasis, vecBHJPerpRep,
      show lam = Quotient.out qlam + (lam - Quotient.out qlam) by abel,
      vecBHJ_add_mem_sub_of_mem_perp hA hc hp hJ hJH hqlam_mem hδ]
    congr 1
    · congr 2; abel_nf
    · exact vecBHJ_eq_of_sub_mem_orthogonalComplement_of_mem_perp hA hc hp hJ hqlam_mem hη_sub
  · let qlam : A ⧸ HPerp A H := QuotientAddGroup.mk lam
    have hqlam_not : (Quotient.out qlam : A) ∉ HPerp A J := by
      have hsub : (Quotient.out qlam : A) - lam ∈ HPerp A H :=
        QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qlam)
      intro hm
      exact hlam
        (by simpa only [sub_sub_cancel] using (HPerp A J).sub_mem hm (hHperp_le_Jperp hsub))
    let δ : A := lam - Quotient.out qlam
    have hδ : δ ∈ HPerp A H := by
      rw [← neg_mem_iff, neg_sub]; exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qlam)
    let l := bParam hA hp hJ η (Quotient.out qlam)
    let qη : A ⧸ H := QuotientAddGroup.mk (η - l • δ)
    let i : VecBHJPerpIdx A H J := Sum.inr (⟨qlam, hqlam_not⟩, qη)
    have hη_sub : (η - l • δ) - Quotient.out qη ∈ H := by
      rw [← neg_mem_iff, neg_sub]; exact QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq qη)
    refine ⟨l • A.quadratic δ - A.toFiniteBilinearModule.pairing δ (η - xiLComp hA hc l), i, ?_⟩
    rw [vecBHJPerpBasis, vecBHJPerpRep,
      show lam = Quotient.out qlam + δ by dsimp [δ]; abel,
      vecBHJ_add_mem_orthogonalComplement hA hc hp hJ hJH hqlam_not hδ]
    congr 1
    exact vecBHJ_eq_of_sub_mem_sub hA hc hp hJ hJH hqlam_not hη_sub

private lemma exists_root_of_unity_expCircle (θ : AddCircle (1 : ℚ)) :
    ∃ n : ℕ, 0 < n ∧ expCircle θ ^ n = 1 := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨q.den, q.pos, ?_⟩
  rw [← hq, ← AddChar.map_nsmul_eq_pow, ← AddCircle.coe_nsmul, nsmul_eq_mul, mul_comm,
    Rat.mul_den_eq_num, (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨q.num, by simp⟩,
    AddChar.map_zero_eq_one]

/-- Unconditional monomial action of `mpT` on `vecBHJPerpBasis` assuming only `J ≤ H`,
`A.IsIsotropic J`, and `∀ x ∈ H⊥, p • x ∈ H` (no index-`II` / odd-`p` condition required). -/
theorem weilRep_mpT_vecBHJPerpBasis_monomial {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (i : VecBHJPerpIdx A H J) :
    ∃ (ζ : ℂ) (j : VecBHJPerpIdx A H J), IsIntegral ℤ ζ ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      weilRep hA mpT (vecBHJPerpBasis hA hc hp hJ i) = ζ • vecBHJPerpBasis hA hc hp hJ j := by
  obtain ⟨δ, hδ_perp, _, hT⟩ := weilRep_mpT_vecBHJ_exists_shift hA hc hp hJ hJH hJ_iso hexp
    (vecBHJPerpRep i).1 (vecBHJPerpRep i).2
  have hξJ : xiHComp hA hc ∈ HPerp A J := by
    rw [A.toFiniteBilinearModule.mem_orthogonalComplement_iff]; intro γ hγ
    rw [A.toFiniteBilinearModule.pairing_comm, ← xiHComp_pairing_sub hA hc γ (hJH hγ)]
    exact A.isIsotropic_def.mp hJ_iso γ hγ
  have hδ_J : δ ∈ HPerp A J := A.toFiniteBilinearModule.orthogonalComplement_anti hJH hδ_perp
  have hnot_act : ((vecBHJPerpRep i).1 + (vecBHJPerpRep i).2 + xiHComp hA hc + δ) ∉ HPerp A J ∨
      (vecBHJPerpRep i).2 ∉ HPerp A J := by
    rcases vecBHJPerpRep_notBothPerp i with h1 | h2
    · by_cases h2' : (vecBHJPerpRep i).2 ∈ HPerp A J
      · left; intro hm
        have hm' := (HPerp A J).sub_mem hm ((HPerp A J).add_mem hξJ hδ_J)
        rw [add_assoc _ (xiHComp hA hc) δ, add_sub_cancel_right] at hm'
        have hm'' := (HPerp A J).sub_mem hm' h2'
        rw [add_sub_cancel_right] at hm''
        exact h1 hm''
      · exact Or.inr h2'
    · exact Or.inr h2
  obtain ⟨θ', j, hvec⟩ := vecBHJ_eq_smul_vecBHJPerpBasis hA hc hp hJ hJH hnot_act
  rw [vecBHJPerpBasis, hT, hvec, smul_smul]
  obtain ⟨n₁, _, hp₁⟩ := exists_root_of_unity_expCircle (A.quadratic (vecBHJPerpRep i).2)
  obtain ⟨n₂, _, hp₂⟩ := exists_root_of_unity_expCircle θ'
  refine ⟨_, j, isIntegral_of_pow_eq_one (by positivity : 0 < n₁ * n₂) ?_,
    ⟨n₁ * n₂, by positivity, ?_⟩, rfl⟩
  · rw [mul_pow, pow_mul, hp₁, one_pow, one_mul, mul_comm n₁ n₂, pow_mul, hp₂, one_pow]
  · rw [mul_pow, pow_mul, hp₁, one_pow, one_mul, mul_comm n₁ n₂, pow_mul, hp₂, one_pow]

/-- Unconditional monomial action of `mpS` on `vecBHJPerpBasis` assuming only `J ≤ H`,
`A.IsIsotropic J`, and `∀ x ∈ H⊥, p • x ∈ H` (no index-`II` / odd-`p` condition required). -/
theorem weilRep_mpS_vecBHJPerpBasis_monomial {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H) (i : VecBHJPerpIdx A H J) :
    ∃ (ζ : ℂ) (j : VecBHJPerpIdx A H J), IsIntegral ℤ ζ ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      weilRep hA mpS (vecBHJPerpBasis hA hc hp hJ i) = ζ • vecBHJPerpBasis hA hc hp hJ j := by
  obtain ⟨ε, δ, hε8, hδ_perp, _, hS⟩ := weilRep_mpS_vecBHJ_exists_shift hA hc hp hJ hJH hexp
    (vecBHJPerpRep_notBothPerp i)
  have hδ_J : δ ∈ HPerp A J := A.toFiniteBilinearModule.orthogonalComplement_anti hJH hδ_perp
  have hnot_act : (-(vecBHJPerpRep i).2 + δ) ∉ HPerp A J ∨ (vecBHJPerpRep i).1 ∉ HPerp A J := by
    rcases vecBHJPerpRep_notBothPerp i with h1 | h2
    · exact Or.inr h1
    · left; intro hm
      have hm' := (HPerp A J).sub_mem hm hδ_J
      rw [add_sub_cancel_right, neg_mem_iff] at hm'
      exact h2 hm'
  obtain ⟨θ', j, hvec⟩ := vecBHJ_eq_smul_vecBHJPerpBasis hA hc hp hJ hJH hnot_act
  rw [vecBHJPerpBasis, hS, hvec, smul_smul]
  obtain ⟨n₁, _, hp₁⟩ := exists_root_of_unity_expCircle
    (-A.toFiniteBilinearModule.pairing (vecBHJPerpRep i).2 (vecBHJPerpRep i).1)
  obtain ⟨n₂, _, hp₂⟩ := exists_root_of_unity_expCircle θ'
  have hpow : (ε * expCircle (-A.toFiniteBilinearModule.pairing (vecBHJPerpRep i).2
        (vecBHJPerpRep i).1) * expCircle θ') ^ (8 * (n₁ * n₂)) = 1 := by
    rw [mul_pow, mul_pow, pow_mul, hε8, one_pow, one_mul,
      show (expCircle (-A.toFiniteBilinearModule.pairing (vecBHJPerpRep i).2
          (vecBHJPerpRep i).1)) ^ (8 * (n₁ * n₂)) =
        ((expCircle (-A.toFiniteBilinearModule.pairing (vecBHJPerpRep i).2
          (vecBHJPerpRep i).1)) ^ n₁) ^ (8 * n₂) by rw [← pow_mul]; congr 1; ring,
      hp₁, one_pow, one_mul,
      show (expCircle θ') ^ (8 * (n₁ * n₂)) = ((expCircle θ') ^ n₂) ^ (8 * n₁) by
        rw [← pow_mul]; congr 1; ring,
      hp₂, one_pow]
  exact ⟨_, j, isIntegral_of_pow_eq_one (by positivity : 0 < 8 * (n₁ * n₂)) hpow,
    ⟨8 * (n₁ * n₂), by positivity, hpow⟩, rfl⟩

/-- Theorem 3.10 + Remarks 3.11–3.12: unconditionally for any isotropic `J ≤ H` of prime order `p`
with `∀ x ∈ H⊥, p • x ∈ H`, `weilRep hA M` acts monomially on `vecBHJPerpBasis` via root-of-unity
scalars (hence algebraic integers), without requiring odd `p` or the index-`II` condition on
`H⊥`. -/
theorem weilRep_vecBHJPerpBasis_monomial {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {H HtildePerp J : AddSubgroup A} {hH : IsQuasiIsotropic A H}
    (hc : IsQuasiIsotropicComplement hH HtildePerp) {p : ℕ} (hp : p.Prime) (hJ : Nat.card J = p)
    (hJH : J ≤ H) (hJ_iso : A.IsIsotropic J) (hexp : ∀ x ∈ HPerp A H, p • x ∈ H)
    (M : Mp2Z) (i : VecBHJPerpIdx A H J) :
    ∃ (ζ : ℂ) (j : VecBHJPerpIdx A H J), IsIntegral ℤ ζ ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
      weilRep hA M (vecBHJPerpBasis hA hc hp hJ i) = ζ • vecBHJPerpBasis hA hc hp hJ j := by
  let b := vecBHJPerpBasis hA hc hp hJ
  have hM : M ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z) := by
    rw [closure_mpS_mpT]; trivial
  revert i
  refine Subgroup.closure_induction
    (p := fun N _ ↦ ∀ i : VecBHJPerpIdx A H J,
      ∃ (ζ : ℂ) (j : VecBHJPerpIdx A H J), IsIntegral ℤ ζ ∧ (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧
        weilRep hA N (b i) = ζ • b j)
    ?_ ?_ ?_ ?_ hM
  · intro x hx i
    rcases Set.mem_insert_iff.mp hx with rfl | hx'
    · exact weilRep_mpS_vecBHJPerpBasis_monomial hA hc hp hJ hJH hexp i
    · rw [Set.mem_singleton_iff.mp hx']
      exact weilRep_mpT_vecBHJPerpBasis_monomial hA hc hp hJ hJH hJ_iso hexp i
  · intro i
    exact ⟨1, i, isIntegral_one, ⟨1, one_pos, one_pow 1⟩, by simp⟩
  · intro x y _ _ ihx ihy i
    obtain ⟨ζ₁, k, _, ⟨n₁, hn₁, hζ₁⟩, hy⟩ := ihy i
    obtain ⟨ζ₂, j, _, ⟨n₂, hn₂, hζ₂⟩, hx⟩ := ihx k
    have hpow : (ζ₁ * ζ₂) ^ (n₁ * n₂) = 1 := by
      rw [mul_pow, pow_mul, hζ₁, one_pow, one_mul, mul_comm n₁ n₂, pow_mul, hζ₂, one_pow]
    refine ⟨ζ₁ * ζ₂, j, isIntegral_of_pow_eq_one (Nat.mul_pos hn₁ hn₂) hpow,
      ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, hpow⟩, ?_⟩
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, hy, map_smul, hx, smul_smul]
  · intro x _ ihx i
    choose ζ f _ hroot hfx using ihx
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hfk
      obtain ⟨n₂, hn₂, hζ₂⟩ := hroot k₂
      have hζ₂_ne : ζ k₂ ≠ 0 := by
        intro h0; rw [h0, zero_pow hn₂.ne'] at hζ₂; exact zero_ne_one hζ₂
      have heq : weilRep hA x (b k₁) = (ζ k₁ * (ζ k₂)⁻¹) • weilRep hA x (b k₂) := by
        rw [hfx k₁, hfx k₂, hfk, smul_smul, mul_assoc, inv_mul_cancel₀ hζ₂_ne, mul_one]
      have hinv := congrArg (weilRep hA x⁻¹) heq
      rw [map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel,
        map_one, one_apply_eq_self, one_apply_eq_self] at hinv
      have hinner := congrArg (A.weilInner (b k₁)) hinv
      rw [weilInner_smul_right, weilInner_vecBHJPerpBasis hA hc hp hJ hJH,
        weilInner_vecBHJPerpBasis hA hc hp hJ hJH, ite_eq_left rfl] at hinner
      by_contra hne
      rw [ite_eq_right hne, mul_zero] at hinner
      exact one_ne_zero hinner
    obtain ⟨j, hfj⟩ := (Finite.injective_iff_surjective.mp hf_inj) i
    obtain ⟨n, hn, hζn⟩ := hroot j
    have hζ_ne : ζ j ≠ 0 := by
      intro h0; rw [h0, zero_pow hn.ne'] at hζn; exact zero_ne_one hζn
    have hpow : (ζ j)⁻¹ ^ n = 1 := by rw [inv_pow, hζn, inv_one]
    refine ⟨(ζ j)⁻¹, j, isIntegral_of_pow_eq_one hn hpow, ⟨n, hn, hpow⟩, ?_⟩
    have h1 := congrArg (weilRep hA x⁻¹) (hfx j)
    rw [hfj, map_smul, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
      inv_mul_cancel, map_one, one_apply_eq_self] at h1
    calc weilRep hA x⁻¹ (b i) = (ζ j)⁻¹ • (ζ j • weilRep hA x⁻¹ (b i)) := by
          rw [smul_smul, inv_mul_cancel₀ hζ_ne, one_smul]
      _ = (ζ j)⁻¹ • b j := by rw [← h1]

end ComplementBasis

end Papers.arxiv_2106_03247

