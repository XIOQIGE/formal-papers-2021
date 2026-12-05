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

public import Papers.arxiv_2106_03247.CyclicRepDecomp

/-!
# Scaling Operators and Prime-Power Irreducibility for `M = 1`

Scaling operators `weilRep_scaling_weilE`, canonical `O(D)`-equivariant basis vectors
`cyclicBaseVec`, spectral projectors `specProj`, and irreducibility of `cyclicIrredSubrep` for
`M = 1` in the prime-power cyclic case (Theorem 2.8 `\label{cycdecom}` of Shaul Zemel, *Integral
Bases and Invariant Vectors for Weil Representations*, `arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ComplexConjugate ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real TensorProduct MonoidAlgebra InnerProductSpace

universe u

/-! ## Scaling operators `weilRep_scaling_weilE` and `cyclicBaseVec` -/

section ScalingAndBaseVec

private lemma zmod_natCast_isCoprime_iff {n : ℕ} (hn : 0 < n) (a : (ZMod n)ˣ) :
    ∃ u : ℤ, IsCoprime u (2 * n : ℤ) ∧ ∀ x : ZMod n, (u : ZMod n) * x = (a : ZMod n) * x := by
  have : NeZero n := ⟨hn.ne'⟩
  have hcop : Nat.Coprime (a : ZMod n).val n := ZMod.val_coe_unit_coprime a
  by_cases hev : Even n
  · obtain ⟨k, hk⟩ := hev
    have h2 : Nat.Coprime (a : ZMod n).val 2 := hcop.coprime_dvd_right ⟨k, by omega⟩
    refine ⟨((a : ZMod n).val : ℤ), ?_, fun x ↦ by simp⟩
    exact_mod_cast (h2.mul_right hcop).isCoprime
  · have hodd_n : Odd n := Nat.not_even_iff_odd.mp hev
    by_cases hodd_a : Odd (a : ZMod n).val
    · have h2 : Nat.Coprime (a : ZMod n).val 2 := Nat.coprime_two_right.mpr hodd_a
      refine ⟨((a : ZMod n).val : ℤ), ?_, fun x ↦ by simp⟩
      exact_mod_cast (h2.mul_right hcop).isCoprime
    · have hodd_sum : Odd ((a : ZMod n).val + n) :=
        (Nat.not_odd_iff_even.mp hodd_a).add_odd hodd_n
      have h2 : Nat.Coprime ((a : ZMod n).val + n) 2 := Nat.coprime_two_right.mpr hodd_sum
      have hn_cop : Nat.Coprime ((a : ZMod n).val + n) n := by
        simpa [Nat.coprime_add_self_left] using hcop
      refine ⟨(((a : ZMod n).val + n : ℕ) : ℤ), ?_, fun x ↦ by push_cast; simp⟩
      exact_mod_cast (h2.mul_right hn_cop).isCoprime

private lemma scaling_exp_identity {A : FiniteQuadraticModule.{u}} {N : ℕ}
    (hkill : ∀ x : A, N • x = 0) {u v k : ℤ} (huv_eq : u * v = 1 + (2 * N : ℤ) * k)
    (x z y' w : A) :
    (-u) • A.quadratic x - A.toFiniteBilinearModule.pairing x (y' - u • (x + z)) +
        (-v) • A.quadratic (y' - u • (x + z)) -
        A.toFiniteBilinearModule.pairing (y' - u • (x + z)) z +
        (-u) • A.quadratic z - A.toFiniteBilinearModule.pairing z w =
      (-v) • A.quadratic y' + A.toFiniteBilinearModule.pairing (u • x - w) z := by
  have h2N_q : ∀ s : A, (2 * N : ℤ) • A.quadratic s = 0 := fun s ↦ by
    have hp : (2 : ℤ) • A.quadratic s = A.toFiniteBilinearModule.pairing s s := by
      rw [← A.polar_eq_pairing, QuadraticMap.polar_self, ofNat_zsmul]
    rw [mul_comm (2 : ℤ) (N : ℤ), mul_smul, hp, A.toFiniteBilinearModule.pairing_comm,
      ← map_zsmul, natCast_zsmul, hkill s, map_zero]
  have hN_b : ∀ s t : A, (N : ℤ) • A.toFiniteBilinearModule.pairing s t = 0 := fun s t ↦ by
    rw [← map_zsmul, natCast_zsmul, hkill t, map_zero]
  have hq1 : A.quadratic (y' - u • (x + z)) = A.quadratic y' + (u * u) • A.quadratic (x + z) -
      u • A.toFiniteBilinearModule.pairing y' (x + z) := by
    rw [sub_eq_add_neg, QuadraticMap.map_add A.quadratic, QuadraticMap.map_neg A.quadratic,
      A.quadratic.map_smul, A.polar_eq_pairing, A.toFiniteBilinearModule.pairing_neg_right,
      map_zsmul]; abel
  have hq2 : A.quadratic (x + z) =
      A.quadratic x + A.quadratic z + A.toFiniteBilinearModule.pairing x z := by
    rw [QuadraticMap.map_add A.quadratic, A.polar_eq_pairing]
  have h2q : A.toFiniteBilinearModule.pairing (x + z) (x + z) =
      (2 : ℤ) • A.quadratic (x + z) := by
    rw [← A.polar_eq_pairing, QuadraticMap.polar_self, ofNat_zsmul]
  have hpair : A.toFiniteBilinearModule.pairing x (y' - u • (x + z)) +
        A.toFiniteBilinearModule.pairing (y' - u • (x + z)) z =
      A.toFiniteBilinearModule.pairing y' (x + z) - (2 * u) • A.quadratic (x + z) := by
    rw [A.toFiniteBilinearModule.pairing_comm (y' - u • (x + z)) z,
      ← A.toFiniteBilinearModule.pairing_add_left,
      map_sub (A.toFiniteBilinearModule.pairing (x + z)),
      A.toFiniteBilinearModule.pairing_comm (x + z) y', map_zsmul, h2q, smul_smul, mul_comm u 2,
      sub_eq_add_neg]
  have huv_b : (u * v - 1) • A.toFiniteBilinearModule.pairing y' (x + z) = 0 := by
    have h1 : (2 * (N : ℤ)) * k = (2 * k) * (N : ℤ) := by ring
    rw [huv_eq, add_sub_cancel_left, h1, mul_smul, hN_b, smul_zero]
  have huv_q : ∀ s : A, (u * (u * v - 1)) • A.quadratic s = 0 := fun s ↦ by
    have h1 : u * ((2 * (N : ℤ)) * k) = (u * k) * (2 * (N : ℤ)) := by ring
    rw [huv_eq, add_sub_cancel_left, h1, mul_smul, h2N_q s, smul_zero]
  have huv_b2 : (u * (u * v - 1)) • A.toFiniteBilinearModule.pairing x z = 0 := by
    have h1 : u * ((2 * (N : ℤ)) * k) = (u * k * 2) * (N : ℤ) := by ring
    rw [huv_eq, add_sub_cancel_left, h1, mul_smul, hN_b, smul_zero]
  have hlhs : (-u) • A.quadratic x - A.toFiniteBilinearModule.pairing x (y' - u • (x + z)) +
        (-v) • A.quadratic (y' - u • (x + z)) -
        A.toFiniteBilinearModule.pairing (y' - u • (x + z)) z +
        (-u) • A.quadratic z - A.toFiniteBilinearModule.pairing z w =
      (-v) • A.quadratic y' + (u * v - 1) • A.toFiniteBilinearModule.pairing y' (x + z) -
        (u * (u * v - 1)) • A.quadratic x - (u * (u * v - 1)) • A.quadratic z +
        (u • A.toFiniteBilinearModule.pairing x z -
          (u * (u * v - 1)) • A.toFiniteBilinearModule.pairing x z) -
        A.toFiniteBilinearModule.pairing z w := by
    have hexp : (-u) • A.quadratic x - A.toFiniteBilinearModule.pairing x (y' - u • (x + z)) +
          (-v) • A.quadratic (y' - u • (x + z)) -
          A.toFiniteBilinearModule.pairing (y' - u • (x + z)) z +
          (-u) • A.quadratic z - A.toFiniteBilinearModule.pairing z w =
        ((-u) • A.quadratic x + (2 * u) • A.quadratic x +
            (-v * (u * u)) • A.quadratic x) +
          ((-u) • A.quadratic z + (2 * u) • A.quadratic z +
            (-v * (u * u)) • A.quadratic z) +
          (-v) • A.quadratic y' +
          ((2 * u) • A.toFiniteBilinearModule.pairing x z +
            (-v * (u * u)) • A.toFiniteBilinearModule.pairing x z) +
          (-A.toFiniteBilinearModule.pairing y' (x + z) +
            -((-v * u) • A.toFiniteBilinearModule.pairing y' (x + z))) -
          A.toFiniteBilinearModule.pairing z w := by
      calc _ = (-u) • A.quadratic x + (-u) • A.quadratic z -
            (A.toFiniteBilinearModule.pairing x (y' - u • (x + z)) +
              A.toFiniteBilinearModule.pairing (y' - u • (x + z)) z) +
            (-v) • A.quadratic (y' - u • (x + z)) - A.toFiniteBilinearModule.pairing z w := by abel
        _ = (-u) • A.quadratic x + (-u) • A.quadratic z -
            (A.toFiniteBilinearModule.pairing y' (x + z) - (2 * u) • A.quadratic (x + z)) +
            (-v) • (A.quadratic y' + (u * u) • A.quadratic (x + z) -
              u • A.toFiniteBilinearModule.pairing y' (x + z)) -
            A.toFiniteBilinearModule.pairing z w := by rw [hpair, hq1]
        _ = _ := by
            rw [hq2]
            simp only [smul_add, smul_sub, smul_smul]
            abel
    have hQ1 : (-u) • A.quadratic x + (2 * u) • A.quadratic x +
          (-v * (u * u)) • A.quadratic x = -(u * (u * v - 1)) • A.quadratic x := by
      rw [← add_smul, ← add_smul]; congr 1; ring
    have hQ2 : (-u) • A.quadratic z + (2 * u) • A.quadratic z +
          (-v * (u * u)) • A.quadratic z = -(u * (u * v - 1)) • A.quadratic z := by
      rw [← add_smul, ← add_smul]; congr 1; ring
    have hP1 : (2 * u) • A.toFiniteBilinearModule.pairing x z +
          (-v * (u * u)) • A.toFiniteBilinearModule.pairing x z =
        u • A.toFiniteBilinearModule.pairing x z -
          (u * (u * v - 1)) • A.toFiniteBilinearModule.pairing x z := by
      rw [← add_smul, ← sub_smul]; congr 1; ring
    have hP2 : -A.toFiniteBilinearModule.pairing y' (x + z) +
          -((-v * u) • A.toFiniteBilinearModule.pairing y' (x + z)) =
        (u * v - 1) • A.toFiniteBilinearModule.pairing y' (x + z) := by
      calc -A.toFiniteBilinearModule.pairing y' (x + z) +
            -((-v * u) • A.toFiniteBilinearModule.pairing y' (x + z))
          = (-1 + -(-v * u)) • A.toFiniteBilinearModule.pairing y' (x + z) := by
            rw [add_smul, neg_smul, neg_smul, one_smul]
        _ = (u * v - 1) • A.toFiniteBilinearModule.pairing y' (x + z) := by congr 1; ring
    rw [hexp, hQ1, hQ2, hP1, hP2, neg_smul, neg_smul]
    abel
  rw [hlhs, huv_b, huv_q x, huv_q z, huv_b2, add_zero, sub_zero, sub_zero, sub_zero,
    A.toFiniteBilinearModule.pairing_comm (u • x - w) z,
    map_sub (A.toFiniteBilinearModule.pairing z), map_zsmul,
    A.toFiniteBilinearModule.pairing_comm z x, A.toFiniteBilinearModule.pairing_comm z w]
  abel

/-- Scaling operator `ρ_A(S T^{-u} S T^{-v} S T^{-u}) e_x = c • e_{u • x}` with `‖c‖ = 1`
whenever `u * v ≡ 1 [ZMOD (2 * N)]` and `N` kills `A`. -/
theorem weilRep_scaling_weilE {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    {N : ℕ} (_hNpos : 0 < N) (hkill : ∀ x : A, N • x = 0) {u v : ℤ}
    (huv : u * v ≡ 1 [ZMOD (2 * N : ℤ)]) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x : A,
      weilRep hA (mpS * mpT ^ (-u) * mpS * mpT ^ (-v) * mpS * mpT ^ (-u)) (A.weilE x) =
        c • A.weilE (u • x) := by
  classical
  cases nonempty_fintype A
  obtain ⟨k, hk⟩ : (2 * N : ℤ) ∣ u * v - 1 := Int.modEq_iff_dvd.mp huv.symm
  have huv_eq : u * v = 1 + (2 * N : ℤ) * k := by linarith
  have hstep : ∀ (a : ℤ) (y : A),
      weilRep hA (mpS * mpT ^ a) (A.weilE y) =
        (A.gaussSum)⁻¹ • ∑ z : A,
          expCircle (a • A.quadratic y - A.toFiniteBilinearModule.pairing y z) • A.weilE z := by
    intro a y
    rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, weilRep_weilE_mpT_zpow, map_smul,
      weilRep_mpS_eq_inv_gaussSum_smul_weilFourier, LinearMap.smul_apply, A.weilFourier_weilE,
      smul_comm, Finset.smul_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [smul_smul, ← AddChar.map_add_eq_mul, sub_eq_add_neg, add_comm]
  let c : ℂ := (A.gaussSum)⁻¹ ^ 3 * (Nat.card A : ℂ) *
    ∑ y' : A, expCircle ((-v) • A.quadratic y')
  have hξ : ∀ x : A,
      weilRep hA (mpS * mpT ^ (-u) * mpS * mpT ^ (-v) * mpS * mpT ^ (-u)) (A.weilE x) =
        c • A.weilE (u • x) := by
    intro x
    have hassoc : mpS * mpT ^ (-u) * mpS * mpT ^ (-v) * mpS * mpT ^ (-u) =
        (mpS * mpT ^ (-u)) * ((mpS * mpT ^ (-v)) * (mpS * mpT ^ (-u))) := by group
    rw [hassoc, map_mul, map_mul (weilRep hA) (mpS * mpT ^ (-v)), Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_apply, LinearMap.comp_apply, hstep (-u) x]
    simp only [map_smul, map_sum, hstep (-v), hstep (-u)]
    ext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A.weilE_apply]
    have hpull : (A.gaussSum)⁻¹ * ∑ y : A, expCircle ((-u) • A.quadratic x -
        A.toFiniteBilinearModule.pairing x y) * ((A.gaussSum)⁻¹ * ∑ z : A,
        expCircle ((-v) • A.quadratic y - A.toFiniteBilinearModule.pairing y z) *
        ((A.gaussSum)⁻¹ * ∑ t : A, expCircle ((-u) • A.quadratic z -
        A.toFiniteBilinearModule.pairing z t) * if w = t then (1 : ℂ) else 0)) =
        (A.gaussSum)⁻¹ ^ 3 * ∑ z : A, ∑ y : A,
          expCircle ((-u) • A.quadratic x - A.toFiniteBilinearModule.pairing x y +
            (-v) • A.quadratic y - A.toFiniteBilinearModule.pairing y z +
            (-u) • A.quadratic z - A.toFiniteBilinearModule.pairing z w) := by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp_rw [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      rw [show (A.gaussSum)⁻¹ * (expCircle ((-u) • A.quadratic x -
          A.toFiniteBilinearModule.pairing x y) * ((A.gaussSum)⁻¹ *
          (expCircle ((-v) • A.quadratic y - A.toFiniteBilinearModule.pairing y z) *
          ((A.gaussSum)⁻¹ * expCircle ((-u) • A.quadratic z -
          A.toFiniteBilinearModule.pairing z w))))) =
          (A.gaussSum)⁻¹ ^ 3 * (expCircle ((-u) • A.quadratic x -
          A.toFiniteBilinearModule.pairing x y) * expCircle ((-v) • A.quadratic y -
          A.toFiniteBilinearModule.pairing y z) * expCircle ((-u) • A.quadratic z -
          A.toFiniteBilinearModule.pairing z w)) by ring]
      congr 1
      simp only [← AddChar.map_add_eq_mul, sub_eq_add_neg]; congr 1; abel
    rw [hpull]
    have hsum_sep :
        ∑ z : A, ∑ y : A, expCircle ((-u) • A.quadratic x -
            A.toFiniteBilinearModule.pairing x y + (-v) • A.quadratic y -
            A.toFiniteBilinearModule.pairing y z + (-u) • A.quadratic z -
            A.toFiniteBilinearModule.pairing z w) =
          (∑ y' : A, expCircle ((-v) • A.quadratic y')) *
            ∑ z : A, expCircle (A.toFiniteBilinearModule.pairing (u • x - w) z) := by
      have hrhs : (∑ y' : A, expCircle ((-v) • A.quadratic y')) *
            ∑ z : A, expCircle (A.toFiniteBilinearModule.pairing (u • x - w) z) =
          ∑ z : A, ∑ y' : A, expCircle ((-v) • A.quadratic y') *
            expCircle (A.toFiniteBilinearModule.pairing (u • x - w) z) := by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hrhs]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      conv_lhs => rw [← Equiv.sum_comp (Equiv.subRight (u • x + u • z))]
      simp only [Equiv.subRight_apply]
      have hsub_eq (y' : A) : y' - (u • x + u • z) = y' - u • (x + z) := by rw [smul_add]
      simp_rw [hsub_eq, scaling_exp_identity hkill huv_eq x z _ w, AddChar.map_add_eq_mul]
    rw [hsum_sep]
    have hchar : ∑ z : A, expCircle (A.toFiniteBilinearModule.pairing (u • x - w) z) =
        if w = u • x then (Nat.card A : ℂ) else 0 := by
      have h := CharacterModule.sum_expCircle (A.toFiniteBilinearModule.pairing (u • x - w))
      rw [Nat.card_eq_fintype_card]
      refine h.trans (if_congr ⟨fun h0 ↦ (sub_eq_zero.mp <|
        FiniteBilinearModule.IsNondegenerate.injective _ hA (h0.trans (map_zero _).symm)).symm,
        by rintro rfl; rw [sub_self, map_zero]⟩ rfl rfl)
    rw [hchar]
    split_ifs
    · simp only [c]; ring
    · simp
  have hnorm : ‖c‖ = 1 := by
    have h0 := hξ 0
    rw [smul_zero] at h0
    have hinner := congrArg (fun f ↦ A.weilInner f f) h0
    rw [weilInner_weilRep, A.weilInner_smul_left, A.weilInner_smul_right,
      A.weilInner_weilE, ite_eq_left rfl, mul_one, Complex.conj_mul'] at hinner
    have hsq1 : ‖c‖ ^ 2 = 1 := by exact_mod_cast hinner.symm
    exact (sq_eq_one_iff.mp hsq1).resolve_right (by linarith [norm_nonneg c])
  exact ⟨c, hnorm, hξ⟩

/-- Canonical `ψ`-equivariant vector `w_1 = ∑_{g ∈ O(D)} ψ(g)⁻¹ e_{g • γ}` for `M = 1`. -/
noncomputable def cyclicBaseVec (D : FiniteQuadraticModule.{u})
    (ψ : orthogonalGroup D →* ℂˣ) (γ : D) : D → ℂ :=
  ∑ᶠ g : orthogonalGroup D, ((ψ g)⁻¹ : ℂ) • D.weilE (g • γ)

private lemma cyclicBaseVec_eq_sum (D : FiniteQuadraticModule.{u})
    [Fintype (orthogonalGroup D)] (ψ : orthogonalGroup D →* ℂˣ) (γ : D) :
    cyclicBaseVec D ψ γ = ∑ g : orthogonalGroup D, ((ψ g)⁻¹ : ℂ) • D.weilE (g • γ) :=
  finsum_eq_sum_of_fintype _

private lemma ortho_fix_gen_eq_one {D : FiniteQuadraticModule.{u}} {γ : D}
    (hγ : AddSubgroup.zmultiples γ = ⊤) {g : orthogonalGroup D} (hg : g • γ = γ) : g = 1 := by
  ext x
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top x)
  change g.1 (k • γ) = k • γ
  rw [map_zsmul]; change k • (g • γ) = k • γ; rw [hg]

/-- Evaluation of `cyclicBaseVec D ψ γ` at the generator `γ` equals `1`, hence `≠ 0`. -/
theorem cyclicBaseVec_apply_gen (D : FiniteQuadraticModule.{u})
    (ψ : orthogonalGroup D →* ℂˣ) {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) :
    cyclicBaseVec D ψ γ γ = 1 := by
  cases nonempty_fintype (orthogonalGroup D)
  rw [cyclicBaseVec_eq_sum, Finset.sum_apply, Finset.sum_eq_single (1 : orthogonalGroup D)]
  · simp
  · intro g _ hg1
    rw [Pi.smul_apply, smul_eq_mul, D.weilE_ne fun h ↦ hg1 (ortho_fix_gen_eq_one hγ h.symm),
      mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `cyclicBaseVec D ψ γ` is nonzero whenever `γ` generates `D`. -/
theorem cyclicBaseVec_ne_zero (D : FiniteQuadraticModule.{u})
    (ψ : orthogonalGroup D →* ℂˣ) {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) :
    cyclicBaseVec D ψ γ ≠ 0 := fun h ↦ by
  have h1 := cyclicBaseVec_apply_gen D ψ hγ
  rw [h, Pi.zero_apply] at h1
  exact zero_ne_one h1

/-- `cyclicBaseVec D ψ γ` lies in
`cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ`. -/
theorem cyclicBaseVec_mem_cyclicIrredSubrep {D : FiniteQuadraticModule.{u}} [IsAddCyclic D]
    (hD : D.IsNondegenerate) (ψ : orthogonalGroup D →* ℂˣ) {γ : D}
    (hγ : AddSubgroup.zmultiples γ = ⊤) :
    cyclicBaseVec D ψ γ ∈
      cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ := by
  cases nonempty_fintype (orthogonalGroup D)
  rw [mem_cyclicIrredSubrep_iff]
  refine ⟨fun g₀ ↦ ?_, (mem_range_arrowOp_iff D _ _).mpr
      ⟨fun x hx ↦ absurd (by rw [cyclicSubgroup_one]; simp) hx,
       fun x δ hδ ↦ by rw [cyclicSubgroup_one, AddSubgroup.mem_bot] at hδ; rw [hδ, add_zero]⟩,
    fun L hL hL_iso _ hL1 w hw ↦ ?_⟩
  · rw [cyclicBaseVec_eq_sum, map_sum, Finset.smul_sum,
      ← Fintype.sum_equiv (Equiv.mulLeft g₀⁻¹) _ _ fun _ ↦ rfl]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [map_smul, orthogonalAction_weilE, Equiv.coe_mulLeft, mul_smul, smul_inv_smul,
      map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv,
      smul_smul, mul_comm ((ψ g : ℂ)⁻¹)]
  · rw [cyclicBaseVec_eq_sum, weilInner_sum_right]
    refine Finset.sum_eq_zero fun g _ ↦ ?_
    have hw_supp := ((mem_range_arrowOp_iff D hL_iso w).mp hw).1
    have hnot : g • γ ∉ D.toFiniteBilinearModule.orthogonalComplement (cyclicSubgroup D L) := by
      rw [orthogonalComplement_cyclicSubgroup D hD hL, mem_cyclicSubgroup_iff]
      intro hkill
      have hord_gen : addOrderOf (g • γ) = Nat.card D := by
        have hg_gen : AddSubgroup.zmultiples (g • γ) = ⊤ := by
          rw [eq_top_iff]; intro y _
          obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top (g⁻¹ • y))
          refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
          have h1 := congrArg g.1 hk
          rw [map_zsmul] at h1
          rw [show g.1 (g⁻¹ • y) = y from smul_inv_smul g y] at h1
          exact h1
        rw [← Nat.card_zmultiples, hg_gen, AddSubgroup.card_top]
      have hdvd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hkill
      rw [hord_gen] at hdvd
      have hLgt : 1 < L := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨(Nat.pos_of_dvd_of_pos hL Nat.card_pos).ne', hL1⟩
      have hlt : Nat.card D / L < Nat.card D := Nat.div_lt_self Nat.card_pos hLgt
      have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd Nat.card_pos hL)
        (Nat.pos_of_dvd_of_pos hL Nat.card_pos)) hdvd
      omega
    have hinner0 : D.weilInner w (D.weilE (g • γ)) = 0 := by
      cases nonempty_fintype D
      rw [D.weilInner_eq_sum, Finset.sum_eq_single (g • γ)
        (fun x _ hx ↦ by rw [D.weilE_ne hx, mul_zero]) (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [D.weilE_self, mul_one, hw_supp _ hnot, map_zero]
    rw [D.weilInner_smul_right, hinner0, mul_zero]

end ScalingAndBaseVec

/-! ## Prime-power irreducibility for `M = 1` -/

section PrimePowerIrred

private lemma cyclic_quadratic_eq_gen_iff_of_prime_pow {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hcard : Nat.card D = p ^ e)
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) (x : D) :
    D.quadratic x = D.quadratic γ ↔ x = γ ∨ x = -γ := by
  refine ⟨fun hqx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top x)
  have hordγ : addOrderOf γ = p ^ e := by
    rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top, hcard]
  have hordq : addOrderOf (D.quadratic γ) = if Even (p ^ e) then 2 * p ^ e else p ^ e := by
    rw [← hcard]; exact addOrderOf_quadratic_generator hD hγ
  have hkillq : (k ^ 2 - 1) • D.quadratic γ = 0 := by
    rw [sub_zsmul, one_zsmul, sq, ← D.quadratic.map_smul, hqx, add_neg_cancel]
  have hdvd_ord : ((if Even (p ^ e) then 2 * p ^ e else p ^ e : ℕ) : ℤ) ∣ k ^ 2 - 1 := by
    rw [← hordq]; exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hkillq
  have hpm : (p : ℤ) ^ e ∣ k - 1 ∨ (p : ℤ) ^ e ∣ k + 1 := by
    by_cases hp2 : p = 2
    · subst hp2
      have hev : Even (2 ^ e) := even_iff_two_dvd.mpr (dvd_pow_self 2 he.ne')
      rw [ite_eq_left hev] at hdvd_ord
      have h2_div : (2 : ℤ) ∣ k ^ 2 - 1 :=
        (by exact_mod_cast dvd_mul_right 2 (2 ^ e) : (2 : ℤ) ∣ ((2 * 2 ^ e : ℕ) : ℤ)).trans
          hdvd_ord
      have hk_odd : Odd k := by
        by_contra hevk; obtain ⟨t, rfl⟩ := Int.not_odd_iff_even.mp hevk
        obtain ⟨q, hq⟩ := h2_div
        have : (2 : ℤ) ∣ 1 := ⟨2 * t ^ 2 - q, by linarith⟩
        omega
      obtain ⟨t, rfl⟩ := hk_odd
      rcases e with _ | m; · omega
      have hm_dvd : (2 : ℤ) ^ m ∣ t * (t + 1) := by
        have hd : (4 * (2 : ℤ) ^ m : ℤ) ∣ 4 * (t * (t + 1)) := by
          push_cast at hdvd_ord
          rw [show (2 : ℤ) * 2 ^ (m + 1) = 4 * 2 ^ m by ring,
            show (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) by ring] at hdvd_ord
          exact hdvd_ord
        exact (mul_dvd_mul_iff_left (by norm_num)).mp hd
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · left; exact ⟨t, by ring⟩
      · have h2m : (2 : ℤ) ∣ t * (t + 1) := (dvd_pow_self (2 : ℤ) hmpos.ne').trans hm_dvd
        rcases Int.prime_two.dvd_or_dvd h2m with h2t | h2t1
        · left; obtain ⟨w, hw⟩ := h2t
          obtain ⟨r, hr⟩ := (IsCoprime.pow_left ⟨-w, 1, by linarith⟩).dvd_of_dvd_mul_right hm_dvd
          exact ⟨r, by rw [pow_succ, show 2 * t + 1 - 1 = 2 * t by ring, hr]; ring⟩
        · right; obtain ⟨w, hw⟩ := h2t1
          obtain ⟨r, hr⟩ := (IsCoprime.pow_left ⟨w, -1, by linarith⟩).dvd_of_dvd_mul_left hm_dvd
          exact ⟨r, by rw [pow_succ, show 2 * t + 1 + 1 = 2 * (t + 1) by ring, hr]; ring⟩
    · have hodd_p : Odd (p ^ e) := (hp.eq_two_or_odd.resolve_left hp2 |> Nat.odd_iff.mpr).pow
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr hodd_p)] at hdvd_ord
      push_cast at hdvd_ord
      rw [show k ^ 2 - 1 = (k - 1) * (k + 1) by ring] at hdvd_ord
      have hcop2 : IsCoprime (p : ℤ) 2 := by
        exact_mod_cast (Nat.coprime_primes hp Nat.prime_two).mpr hp2
      have hpint : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
      rcases hpint.dvd_or_dvd ((dvd_pow_self (p : ℤ) he.ne').trans hdvd_ord) with h1 | h1
      · left; refine (IsCoprime.pow_left ?_).dvd_of_dvd_mul_right hdvd_ord
        obtain ⟨x, y, hxy⟩ := hcop2; obtain ⟨r, hr⟩ := h1
        exact ⟨x - y * r, y, by linear_combination hxy + y * hr⟩
      · right; refine (IsCoprime.pow_left ?_).dvd_of_dvd_mul_left hdvd_ord
        obtain ⟨x, y, hxy⟩ := hcop2; obtain ⟨r, hr⟩ := h1
        exact ⟨x + y * r, -y, by linear_combination hxy - y * hr⟩
  have hpe : ((p ^ e : ℕ) : ℤ) • γ = 0 := by
    rw [natCast_zsmul, ← hordγ, addOrderOf_nsmul_eq_zero]
  rcases hpm with ⟨r, hr⟩ | ⟨r, hr⟩
  · left; rw [← sub_eq_zero, sub_eq_add_neg, ← sub_one_zsmul, hr, mul_comm, mul_zsmul,
      show ((p : ℤ) ^ e) = ((p ^ e : ℕ) : ℤ) by push_cast; rfl, hpe, smul_zero]
  · right; rw [← add_eq_zero_iff_eq_neg, ← add_one_zsmul, hr, mul_comm, mul_zsmul,
      show ((p : ℤ) ^ e) = ((p ^ e : ℕ) : ℤ) by push_cast; rfl, hpe, smul_zero]

private def negOrtho (D : FiniteQuadraticModule.{u}) : orthogonalGroup D :=
  ⟨{ toFun := fun x ↦ -x, map_add' := neg_add, map_smul' := fun r x ↦ (smul_neg r x).symm,
     invFun := fun x ↦ -x, left_inv := neg_neg, right_inv := neg_neg },
   TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr fun x ↦ D.quadratic.map_neg x⟩

@[simp] private lemma negOrtho_smul (D : FiniteQuadraticModule.{u}) (x : D) :
    negOrtho D • x = -x := rfl

private lemma ortho_eq_one_or_negOrtho_of_prime_pow {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hcard : Nat.card D = p ^ e)
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) (g : orthogonalGroup D) :
    g = 1 ∨ g = negOrtho D := by
  rcases (cyclic_quadratic_eq_gen_iff_of_prime_pow hD hp he hcard hγ (g • γ)).mp
      (D.quadratic_smul g γ) with h1 | hneg
  · exact Or.inl (ortho_fix_gen_eq_one hγ h1)
  · right
    have hinv : ((negOrtho D)⁻¹ * g) • γ = γ := by
      have hneg_inv : (negOrtho D)⁻¹ = negOrtho D := by ext x; rfl
      rw [mul_smul, hneg, hneg_inv, negOrtho_smul, neg_neg]
    exact (inv_mul_eq_one.mp (ortho_fix_gen_eq_one hγ hinv)).symm

/-- Spectral projection onto the `e(q(γ))`-eigenspace of `ρ(mpT)` in `D → ℂ`. -/
noncomputable def specProj {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    (γ : D) : (D → ℂ) →ₗ[ℂ] (D → ℂ) :=
  ((addOrderOf (D.quadratic γ) : ℂ)⁻¹) • ∑ j : Fin (addOrderOf (D.quadratic γ)),
    expCircle (-((j : ℤ) • D.quadratic γ)) • weilRep hD (mpT ^ (j : ℤ))

/-- Definitional formula for `specProj`. -/
theorem specProj_def {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate) (γ : D) :
    specProj hD γ = ((addOrderOf (D.quadratic γ) : ℂ)⁻¹) •
      ∑ j : Fin (addOrderOf (D.quadratic γ)),
        expCircle (-((j : ℤ) • D.quadratic γ)) • weilRep hD (mpT ^ (j : ℤ)) := rfl

/-- Any `Mp2Z`-invariant submodule `U` is preserved by `specProj hD γ`. -/
theorem specProj_mem_of_mp2Z_invariant {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) (γ : D) {U : Submodule ℂ (D → ℂ)}
    (hU : ∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U) {f : D → ℂ} (hf : f ∈ U) :
    specProj hD γ f ∈ U := by
  rw [specProj_def, LinearMap.smul_apply, LinearMap.sum_apply]
  exact U.smul_mem _ (U.sum_mem fun j _ ↦ U.smul_mem _ (hU _ f hf))

private lemma specProj_weilE {D : FiniteQuadraticModule.{u}} (hD : D.IsNondegenerate)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hcard : Nat.card D = p ^ e)
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) (x : D) :
    specProj hD γ (D.weilE x) =
      @ite ℂ (x = γ ∨ x = -γ) (Classical.propDecidable _) 1 0 • D.weilE x := by
  let M := addOrderOf (D.quadratic γ)
  have hMpos : 0 < M := by
    dsimp [M]; rw [addOrderOf_quadratic_generator hD hγ]
    split_ifs
    · exact Nat.mul_pos (by decide) Nat.card_pos
    · exact Nat.card_pos
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  have hMx : M • D.quadratic x = 0 := by
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top x)
    rw [D.quadratic.map_smul, smul_comm, ← Nat.cast_smul_eq_nsmul ℤ M, natCast_zsmul,
      addOrderOf_nsmul_eq_zero, smul_zero]
  let z : ℂ := expCircle (D.quadratic x - D.quadratic γ)
  have hzM : z ^ M = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, smul_sub, hMx, addOrderOf_nsmul_eq_zero, sub_self,
      AddChar.map_zero_eq_one]
  have hsum : ∑ j : Fin M, expCircle (-((j : ℤ) • D.quadratic γ)) *
      expCircle ((j : ℤ) • D.quadratic x) = ∑ j ∈ Finset.range M, z ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← AddChar.map_add_eq_mul, ← smul_neg, ← smul_add, add_comm (-D.quadratic γ),
      ← sub_eq_add_neg, natCast_zsmul, AddChar.map_nsmul_eq_pow]
  have hgeom : (M : ℂ)⁻¹ * ∑ j ∈ Finset.range M, z ^ j =
      @ite ℂ (x = γ ∨ x = -γ) (Classical.propDecidable _) 1 0 := by
    have hz1 : z = 1 ↔ x = γ ∨ x = -γ := by
      rw [expCircle_eq_one_iff, sub_eq_zero]
      exact cyclic_quadratic_eq_gen_iff_of_prime_pow hD hp he hcard hγ x
    by_cases h : x = γ ∨ x = -γ
    · rw [ite_eq_left h, hz1.mpr h]; simp [inv_mul_cancel₀ hMne]
    · have hzne : z ≠ 1 := fun heq ↦ h (hz1.mp heq)
      have h0 : (∑ j ∈ Finset.range M, z ^ j) * (z - 1) = 0 := by
        rw [geom_sum_mul, hzM, sub_self]
      rw [ite_eq_right h, (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hzne), mul_zero]
  rw [specProj_def, LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
  simp_rw [LinearMap.smul_apply, weilRep_weilE_mpT_zpow, smul_smul,
    mul_comm (expCircle (-((_ : ℤ) • D.quadratic γ)))]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hcoeff : (M : ℂ)⁻¹ * ∑ j : Fin M, expCircle ((j : ℤ) • D.quadratic x) *
        expCircle (-((j : ℤ) • D.quadratic γ)) =
      @ite ℂ (x = γ ∨ x = -γ) (Classical.propDecidable _) 1 0 := by
    simp_rw [mul_comm (expCircle ((_ : ℤ) • D.quadratic x))]
    rw [hsum, hgeom]
  simpa [M] using congrArg (· • D.weilE x) hcoeff

/-- On `O(D)`-equivariant vectors of a prime-power cyclic `D`, `specProj hD γ f = f γ • w_1`. -/
theorem specProj_eq_smul_cyclicBaseVec {D : FiniteQuadraticModule.{u}}
    (hD : D.IsNondegenerate) {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hcard : Nat.card D = p ^ e)
    {γ : D} (hγ : AddSubgroup.zmultiples γ = ⊤) (ψ : orthogonalGroup D →* ℂˣ)
    {f : D → ℂ} (hf : ∀ g : orthogonalGroup D, D.orthogonalAction g f = (ψ g : ℂ) • f) :
    specProj hD γ f = f γ • cyclicBaseVec D ψ γ := by
  classical
  cases nonempty_fintype D
  cases nonempty_fintype (orthogonalGroup D)
  conv_lhs => rw [D.fun_eq_sum_weilE f, map_sum]
  simp_rw [map_smul, specProj_weilE hD hp he hcard hγ, smul_smul]
  by_cases hneg : γ = -γ
  · have h_only : ∀ g : orthogonalGroup D, g = 1 := fun g ↦
      (ortho_eq_one_or_negOrtho_of_prime_pow hD hp he hcard hγ g).elim id fun hg ↦ by
        apply ortho_fix_gen_eq_one hγ; rw [hg, negOrtho_smul, ← hneg]
    have hbase : cyclicBaseVec D ψ γ = D.weilE γ := by
      rw [cyclicBaseVec_eq_sum, Finset.sum_eq_single (1 : orthogonalGroup D)
        (fun g _ hg ↦ absurd (h_only g) hg) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [hbase, Finset.sum_eq_single γ (fun x _ hx ↦ by
      have hnot : ¬ (x = γ ∨ x = -γ) := by rintro (rfl | rfl) <;> exact hx (by simp [← hneg])
      rw [ite_eq_right hnot, mul_zero, zero_smul]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left (Or.inl rfl), mul_one]
  · have hgn_ne : (1 : orthogonalGroup D) ≠ negOrtho D := fun heq ↦ hneg <| by
      have := congrArg (· • γ) heq; simpa using this
    have huniv : (Finset.univ : Finset (orthogonalGroup D)) = {1, negOrtho D} := by
      ext g; simp [ortho_eq_one_or_negOrtho_of_prime_pow hD hp he hcard hγ g]
    have hbase : cyclicBaseVec D ψ γ =
        D.weilE γ + ((ψ (negOrtho D))⁻¹ : ℂ) • D.weilE (-γ) := by
      rw [cyclicBaseVec_eq_sum, huniv, Finset.sum_pair hgn_ne]; simp
    have hfneg : f (-γ) = (ψ (negOrtho D) : ℂ)⁻¹ * f γ := by
      have hact := congrFun (hf (negOrtho D)) (-γ)
      rw [D.orthogonalAction_apply, Pi.smul_apply, smul_eq_mul] at hact
      have hinv : (negOrtho D)⁻¹ • (-γ) = γ := by rw [inv_smul_eq_iff, negOrtho_smul]
      rw [hinv] at hact
      have hnz : (ψ (negOrtho D) : ℂ) ≠ 0 := Units.ne_zero _
      rw [hact, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    rw [hbase, smul_add, smul_smul, mul_comm (f γ), ← hfneg]
    rw [← Finset.sum_subset (Finset.subset_univ {γ, -γ}) (fun x _ hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [ite_eq_right (not_or.mpr hx), mul_zero, zero_smul]),
      Finset.sum_pair hneg, ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr rfl), mul_one, mul_one]

/-- Irreducibility of `cyclicIrredSubrep` for `M = 1` when `|D| = p^e` is a prime power. -/
theorem eq_top_of_mp2Z_invariant_le_cyclicIrredSubrep_prime_pow
    {D : FiniteQuadraticModule.{u}} [IsAddCyclic D] (hD : D.IsNondegenerate)
    {p e : ℕ} (hp : p.Prime) (he : 0 < e) (hcard : Nat.card D = p ^ e)
    (ψ : orthogonalGroup D →* ℂˣ) {U : Submodule ℂ (D → ℂ)}
    (hUne : U ≠ ⊥)
    (hUV : U ≤ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ)
    (hUinv : ∀ ξ : Mp2Z, ∀ v ∈ U, weilRep hD ξ v ∈ U) :
    U = cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ := by
  classical
  cases nonempty_fintype D
  obtain ⟨γ, hγ⟩ := isAddCyclic_iff_exists_zmultiples_eq_top.mp (inferInstance : IsAddCyclic D)
  have hordγ : addOrderOf γ = p ^ e := by
    rw [← Nat.card_zmultiples, hγ, AddSubgroup.card_top, hcard]
  have hzsmul_eq : ∀ {a b : ℤ}, ((p ^ e : ℕ) : ℤ) ∣ a - b → a • γ = b • γ := fun {a b} ⟨r, hr⟩ ↦
    sub_eq_zero.mp <| by
      rw [sub_eq_add_neg, ← sub_zsmul, hr, mul_comm, mul_zsmul, natCast_zsmul, ← hordγ,
        addOrderOf_nsmul_eq_zero, smul_zero]
  have hw_mem_of : ∀ (W : Submodule ℂ (D → ℂ)), W ≠ ⊥ →
      W ≤ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ →
      (∀ ξ : Mp2Z, ∀ v ∈ W, weilRep hD ξ v ∈ W) → cyclicBaseVec D ψ γ ∈ W := by
    intro W hWne hWV hWinv
    by_contra hw_not
    have hγ0 : ∀ f ∈ W, f γ = 0 := fun f hf ↦ by
      have hsp := specProj_mem_of_mp2Z_invariant hD γ hWinv hf
      rw [specProj_eq_smul_cyclicBaseVec hD hp he hcard hγ ψ
        ((mem_cyclicIrredSubrep_iff hD _ _ ψ f).mp (hWV hf)).1] at hsp
      by_contra hnz
      have h1 := W.smul_mem (f γ)⁻¹ hsp
      rw [smul_smul, inv_mul_cancel₀ hnz, one_smul] at h1
      exact hw_not h1
    have hp_dvd : p ∣ Nat.card D := hcard ▸ dvd_pow_self p he.ne'
    let Hp := cyclicSubgroup D p
    have hHp_perp : D.toFiniteBilinearModule.orthogonalComplement Hp =
        cyclicSubgroup D (p ^ (e - 1)) := by
      rw [orthogonalComplement_cyclicSubgroup D hD hp_dvd, hcard,
        show p ^ e / p = p ^ (e - 1) by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
          simp [pow_succ, Nat.mul_div_cancel _ hp.pos]]
    have hsupp : ∀ f ∈ W, ∀ x ∉ D.toFiniteBilinearModule.orthogonalComplement Hp, f x = 0 := by
      intro f hf x hx
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp (hγ ▸ AddSubgroup.mem_top x)
      let kn : ℕ := (k : ZMod (p ^ e)).val
      have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
      have hkx : (kn : ℤ) • γ = k • γ :=
        hzsmul_eq ((ZMod.intCast_eq_intCast_iff_dvd_sub k kn (p ^ e)).mp (by simp [kn]))
      have hndvd : ¬ (p ∣ kn) := by
        intro hpk; apply hx; rw [hHp_perp, mem_cyclicSubgroup_iff, ← hkx, natCast_zsmul, smul_smul]
        obtain ⟨r, hr⟩ := hpk
        rw [hr, show p ^ (e - 1) * (p * r) = (p ^ (e - 1) * p) * r by ring,
          ← pow_succ, Nat.sub_add_cancel he, mul_comm, mul_smul, ← hordγ, addOrderOf_nsmul_eq_zero,
          smul_zero]
      have hcop_k : Nat.Coprime kn (p ^ e) :=
        (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right e
      obtain ⟨u, hcop_u, hu_eq⟩ := zmod_natCast_isCoprime_iff (pow_pos hp.pos e)
        (ZMod.unitOfCoprime kn hcop_k)
      have hu_gamma : u • γ = k • γ := by
        rw [← hkx]
        exact hzsmul_eq ((ZMod.intCast_eq_intCast_iff_dvd_sub kn u (p ^ e)).mp <| by
          have hu1 := hu_eq 1
          rw [mul_one, mul_one, ZMod.coe_unitOfCoprime] at hu1
          simpa using hu1.symm)
      obtain ⟨v, r, hvr⟩ := hcop_u
      have huv : u * v ≡ 1 [ZMOD (2 * (p ^ e : ℕ) : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨r, by linear_combination -hvr⟩
      obtain ⟨c, hcnorm, hsc⟩ := weilRep_scaling_weilE hD (pow_pos hp.pos e)
        (fun y ↦ by rw [← hcard, card_nsmul_eq_zero']) huv
      set ξ := mpS * mpT ^ (-u) * mpS * mpT ^ (-v) * mpS * mpT ^ (-u)
      have hcnz : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hcnorm]; exact one_ne_zero)
      have hinner1 : D.weilInner (D.weilE (u • γ)) f = f (u • γ) := by
        rw [D.weilInner_eq_sum, Finset.sum_eq_single (u • γ)
          (fun y _ hy ↦ by rw [D.weilE_ne hy, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h), D.weilE_self, map_one, one_mul]
      have hinner2 : D.weilInner (D.weilE (u • γ)) f =
          starRingEnd ℂ c⁻¹ * D.weilInner (D.weilE γ) (weilRep hD ξ⁻¹ f) := by
        have hE : D.weilE (u • γ) = c⁻¹ • weilRep hD ξ (D.weilE γ) := by
          rw [hsc γ, smul_smul, inv_mul_cancel₀ hcnz, one_smul]
        rw [hE, D.weilInner_smul_left]; congr 1
        conv_lhs => rw [show f = weilRep hD ξ (weilRep hD ξ⁻¹ f) by
          simp [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]]
        exact weilInner_weilRep hD ξ _ _
      have hinner3 : D.weilInner (D.weilE γ) (weilRep hD ξ⁻¹ f) = 0 := by
        rw [D.weilInner_eq_sum, Finset.sum_eq_single γ
          (fun y _ hy ↦ by rw [D.weilE_ne hy, map_zero, zero_mul])
          (fun h ↦ absurd (Finset.mem_univ _) h), D.weilE_self, map_one, one_mul]
        exact hγ0 _ (hWinv ξ⁻¹ f hf)
      rw [← hu_gamma, ← hinner1, hinner2, hinner3, mul_zero]
    have hHp_inv : ∀ f ∈ W, ∀ x : D, ∀ δ ∈ Hp, f (x + δ) = f x := by
      intro f hf x δ hδ
      set g := weilRep hD mpS f
      have hg_supp := hsupp g (hWinv mpS f hf)
      have hSg : ∀ y : D, weilRep hD mpS g (y - δ) = weilRep hD mpS g y := fun y ↦ by
        simp only [weilRep_mpS_eq_inv_gaussSum_smul_weilFourier, LinearMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, D.weilFourier_apply_eq_sum]
        congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ D.toFiniteBilinearModule.orthogonalComplement Hp
        · have hb : D.toFiniteBilinearModule.pairing (y - δ) z =
              D.toFiniteBilinearModule.pairing y z := by
            rw [D.toFiniteBilinearModule.pairing_comm (y - δ) z,
              D.toFiniteBilinearModule.pairing_comm y z,
              map_sub (D.toFiniteBilinearModule.pairing z) y δ,
              (D.toFiniteBilinearModule.mem_orthogonalComplement_iff Hp z).mp hz δ hδ, sub_zero]
          rw [hb]
        · rw [hg_supp z hz, mul_zero, mul_zero]
      have hmpZ : weilRep hD mpS g =
          expCircle (-((2 : ℕ) • ZMod.toRatAddCircle 8 D.gaussSign)) • D.chargeConj f := by
        dsimp [g]; rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, ← sq,
          ← mpZ_def, weilRep_mpZ, LinearMap.smul_apply]
      have hS_eq := hSg (-x)
      rw [hmpZ] at hS_eq
      simp only [Pi.smul_apply, smul_eq_mul, D.chargeConj_apply] at hS_eq
      rw [show -(-x - δ) = x + δ by abel, neg_neg] at hS_eq
      exact mul_left_cancel₀ (TauCeti.norm_expCircle _ |> fun h ↦ by
        intro hz; rw [hz, norm_zero] at h; exact zero_ne_one h) hS_eq
    obtain ⟨f, hfW, hfnz⟩ : ∃ f ∈ W, f ≠ 0 := by
      by_contra hc; push Not at hc; exact hWne ((Submodule.eq_bot_iff W).mpr hc)
    by_cases hHp_iso : D.IsIsotropic Hp
    · have hf_range : f ∈ LinearMap.range (arrowOp D hHp_iso) :=
        (mem_range_arrowOp_iff D hHp_iso f).mpr ⟨hsupp f hfW, hHp_inv f hfW⟩
      have h0 := ((mem_cyclicIrredSubrep_iff hD _ _ ψ f).mp (hWV hfW)).2.2
        p hp_dvd hHp_iso (one_dvd p) hp.ne_one f hf_range
      exact hfnz (D.weilInner_self_eq_zero_iff.mp h0)
    · obtain ⟨δ, hδ, hqδ⟩ : ∃ δ ∈ Hp, D.quadratic δ ≠ 0 := by
        by_contra hc; push Not at hc; exact hHp_iso (D.isIsotropic_def.mpr hc)
      have hfx0 : ∀ x : D, f x = 0 := fun x ↦ by
        by_cases hx : x ∈ D.toFiniteBilinearModule.orthogonalComplement Hp
        · have hTf := hHp_inv (weilRep hD mpT f) (hWinv mpT f hfW) x δ hδ
          rw [weilRep_mpT, D.weilT_apply, D.weilT_apply, hHp_inv f hfW x δ hδ] at hTf
          have hq_add : D.quadratic (x + δ) = D.quadratic x + D.quadratic δ := by
            rw [QuadraticMap.map_add D.quadratic, D.polar_eq_pairing,
              (D.toFiniteBilinearModule.mem_orthogonalComplement_iff Hp x).mp hx δ hδ, add_zero]
          rw [hq_add, AddChar.map_add_eq_mul] at hTf
          have hnz1 : expCircle (D.quadratic x) ≠ 0 := fun hz ↦ by
            have h1 := TauCeti.norm_expCircle (D.quadratic x); rw [hz, norm_zero] at h1
            exact zero_ne_one h1
          have hnz2 : expCircle (D.quadratic δ) - 1 ≠ 0 :=
            sub_ne_zero.mpr (mt expCircle_eq_one_iff.mp hqδ)
          have hmul0 : (expCircle (D.quadratic x) * (expCircle (D.quadratic δ) - 1)) * f x = 0 := by
            linear_combination hTf
          exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hnz1 hnz2)
        · exact hsupp f hfW x hx
      exact hfnz (funext hfx0)
  by_contra hne_top
  let U' :=
    weilInnerOrth D U (cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ)
  have hU'_le : U' ≤ cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ :=
    fun _ hv ↦ hv.1
  have hU'_ne : U' ≠ ⊥ := fun h0 ↦ hne_top <| by
    have hs := sup_weilInnerOrth_eq D hUV
    change U ⊔ U' = cyclicIrredSubrep hD (one_dvd _) (isIsotropic_cyclicSubgroup_one D) ψ at hs
    rwa [h0, sup_bot_eq] at hs
  have hU'_inv : ∀ ξ : Mp2Z, ∀ v ∈ U', weilRep hD ξ v ∈ U' := fun ξ v hv ↦ by
    refine ⟨weilRep_mem_cyclicIrredSubrep hD (one_dvd _)
        (isIsotropic_cyclicSubgroup_one D) ψ ξ hv.1,
      fun w hw ↦ ?_⟩
    rw [← weilInner_weilRep hD ξ⁻¹ w (weilRep hD ξ v),
      show weilRep hD ξ⁻¹ (weilRep hD ξ v) = v by
        simp [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul]]
    exact hv.2 _ (hUinv ξ⁻¹ w hw)
  have hwU := hw_mem_of U hUne hUV hUinv
  have hwU' := hw_mem_of U' hU'_ne hU'_le hU'_inv
  exact cyclicBaseVec_ne_zero D ψ hγ (D.weilInner_self_eq_zero_iff.mp (hwU'.2 _ hwU))

end PrimePowerIrred

end Papers.arxiv_2106_03247
