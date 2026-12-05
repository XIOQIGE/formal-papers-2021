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

public import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Anisotropic
public import Papers.arxiv_2106_03247.IntegralBasisGenerators
public import TauCeti.LinearAlgebra.FiniteBilinearModule.Decomposition

/-!
# Integral Weil Bases for General Discriminant Forms (Section 4)

Main results of Section 4 of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil
Representations* (`arXiv:2106.03247`):
- `anisotropic_primePow_hasIntegralWeilBasis`: Proposition 4.6 (`\label{aniso}`) for anisotropic
  modules of prime-power order.
- `fin_proof_quasiIsotropic_not_isotropic_counterexample`: Erratum 3 counterexample to the proof
  step of Theorem 4.7 (`main.tex:441-443`) claiming a maximal quasi-isotropic subgroup `H` induces
  an isotropic quotient `H/J` inside `J⊥/J`.
- `hasIntegralWeilBasis`: Theorem 4.7 (`\label{fin}`) for every nondegenerate finite quadratic
  module via Nikulin generator decomposition.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real

universe u

/-! ## Proposition 4.6, Erratum 3, and Theorem 4.7 -/

section MainTheorems

private theorem hasIntegralWeilBasis_oddCyclic_gen {m : ℕ} (hm : Odd m) {θ : ℤ}
    (hpm : IsPrimePow m) (hθ : IsCoprime (m : ℤ) θ) :
    HasIntegralWeilBasis (oddCyclic m hm θ) ((isNondegenerate_oddCyclic_iff m hm θ).mpr hθ) := by
  obtain ⟨p, k, hp, hk_pos, rfl⟩ := (isPrimePow_nat_iff m).mp hpm
  have hp_odd : Odd p := by
    by_contra hev
    obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hev)
    have h2 : 2 ∣ p ^ k := dvd_trans ⟨t, ht⟩ (dvd_pow_self p (by omega))
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2) hm
  have hθp : IsCoprime (p : ℤ) θ := by
    rw [Nat.cast_pow] at hθ
    exact (IsCoprime.pow_left_iff hk_pos).mp hθ
  let e : Isometry (oddCyclic (p ^ k) hp_odd.pow θ) (oddCyclic (p ^ k) hm θ) :=
    { toLinearEquiv := LinearEquiv.refl ℤ (ZMod (p ^ k))
      map_app' := fun _ ↦ rfl }
  exact (Isometry.hasIntegralWeilBasis_iff _ e).mp
    (hasIntegralWeilBasis_oddCyclic_pow hp hp_odd k hθp)

private lemma natCard_fqm_prod (X Y : FiniteQuadraticModule.{u}) :
    Nat.card (X.prod Y) = Nat.card X * Nat.card Y :=
  Nat.card_prod X Y

private lemma natCard_fqm_pi {n : ℕ} (F : Fin n → FiniteQuadraticModule.{u}) :
    Nat.card (FiniteQuadraticModule.pi F) = ∏ i, Nat.card (F i) :=
  Nat.card_pi

private lemma natCard_prod_fin_oddCyclic {a : ℕ} (m : Fin a → ℕ) (hm : ∀ i, Odd (m i))
    (θ : Fin a → ℤ) :
    Odd (Nat.card (pi fun i ↦ oddCyclic (m i) (hm i) (θ i))) := by
  rw [natCard_fqm_pi]
  refine Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one fun i _ ↦ ?_
  rw [natCard_oddCyclic]
  exact hm i

/-- **Proposition 4.6 (`\label{aniso}`)**: every anisotropic nondegenerate finite quadratic module
of prime-power cardinality admits an integral Weil basis. -/
theorem anisotropic_primePow_hasIntegralWeilBasis {A : FiniteQuadraticModule.{u}}
    (hA : A.IsNondegenerate) (hAniso : A.IsAnisotropic) {p n : ℕ} (hp : p.Prime)
    (hcard : Nat.card A = p ^ n) : HasIntegralWeilBasis A hA := by
  obtain ⟨a, m, hm, θ, b, k, η, c, ku, d, kv, hmθ, hη, ⟨e⟩⟩ :=
    exists_isometry_prod_pi_generators A hA
  let P := (pi fun i ↦ oddCyclic (m i) (hm i) (θ i)).prod
    ((pi fun i ↦ dyadicCyclic (k i + 1) (η i)).prod
      ((pi fun i ↦ dyadicU (ku i + 1)).prod (pi fun i ↦ dyadicV (kv i + 1))))
  have hP_aniso : P.IsAnisotropic := e.isAnisotropic_iff.mpr hAniso
  have hP_nd : P.IsNondegenerate := e.isNondegenerate_iff.mpr hA
  have hcard_P : Nat.card P = p ^ n := by
    rwa [← Nat.card_congr e.toLinearEquiv.toEquiv] at hcard
  have hc0 : c = 0 := by
    by_contra hc_ne
    have h0 : 0 < c := Nat.pos_of_ne_zero hc_ne
    let i0 : Fin c := ⟨0, h0⟩
    let u0 : ∀ i : Fin c, (dyadicU (ku i + 1)) :=
      Pi.single (M := fun i ↦ (dyadicU (ku i + 1) : Type)) i0 ((1 : ZMod (2 ^ (ku i0 + 1))), 0)
    let x0 : P := (0, (0, (u0, 0)))
    have hq_u : (pi fun i ↦ dyadicU (ku i + 1)).quadratic u0 = 0 := by
      rw [pi_quadratic]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hi : i = i0
      · subst hi
        change (dyadicU (ku i0 + 1)).quadratic
          ((1 : ZMod (2 ^ (ku i0 + 1))), (0 : ZMod (2 ^ (ku i0 + 1)))) = 0
        rw [dyadicU_quadratic, mul_zero, map_zero]
      · have hpi0 : u0 i = 0 := Pi.single_eq_of_ne hi _
        change (dyadicU (ku i + 1)).quadratic (u0 i) = 0
        rw [hpi0, QuadraticMap.map_zero]
    have hq0 : P.quadratic x0 = 0 := by
      change (pi fun i ↦ oddCyclic (m i) (hm i) (θ i)).quadratic 0 +
        ((pi fun i ↦ dyadicCyclic (k i + 1) (η i)).quadratic 0 +
          ((pi fun i ↦ dyadicU (ku i + 1)).quadratic u0 +
            (pi fun i ↦ dyadicV (kv i + 1)).quadratic 0)) = 0
      rw [QuadraticMap.map_zero, QuadraticMap.map_zero, hq_u, QuadraticMap.map_zero,
        zero_add, add_zero, add_zero]
    have hx0 : x0 = 0 := hP_aniso.eq_zero_of_quadratic_eq_zero hq0
    have h1 := congrFun (congrArg (fun z : P ↦ z.2.2.1) hx0) i0
    change u0 i0 = 0 at h1
    rw [show u0 i0 = ((1 : ZMod (2 ^ (ku i0 + 1))), (0 : ZMod (2 ^ (ku i0 + 1)))) from
      Pi.single_eq_same (M := fun i ↦ (dyadicU (ku i + 1) : Type)) i0 _] at h1
    have : Fact (1 < 2 ^ (ku i0 + 1)) := ⟨one_lt_pow₀ one_lt_two (Nat.succ_ne_zero _)⟩
    exact one_ne_zero (congrArg Prod.fst h1)
  rcases eq_or_ne p 2 with rfl | hp2
  · have hA_odd : ∀ i, HasIntegralWeilBasis (oddCyclic (m i) (hm i) (θ i))
        ((isNondegenerate_oddCyclic_iff _ _ _).mpr (hmθ i).2) := by
      intro i
      have hdvd_m : m i ∣ 2 ^ n := by
        have hpi : m i ∣ Nat.card (pi fun j ↦ oddCyclic (m j) (hm j) (θ j)) := by
          rw [natCard_fqm_pi, ← natCard_oddCyclic (m i) (hm i) (θ i)]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
        have hP_m : Nat.card (pi fun j ↦ oddCyclic (m j) (hm j) (θ j)) ∣ Nat.card P := by
          rw [show P = _ from rfl, natCard_fqm_prod]
          exact dvd_mul_right _ _
        exact dvd_trans hpi (hcard_P ▸ hP_m)
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_m
      rcases j with _ | j
      · have hm1 : m i = 1 := by simpa using hj
        exact absurd (hm1 ▸ (hmθ i).1.one_lt) (by decide)
      · have hev : ¬ Odd (m i) := by
          rw [hj, pow_succ', Nat.not_odd_iff_even]
          exact even_two_mul _
        exact absurd (hm i) hev
    have hA_dc : ∀ i, HasIntegralWeilBasis (dyadicCyclic (k i + 1) (η i))
        ((isNondegenerate_dyadicCyclic_iff _ _).mpr (hη i)) := fun i ↦
      hasIntegralWeilBasis_dyadicCyclic (k i + 1) (hη i)
    have hA_du : ∀ i, HasIntegralWeilBasis (dyadicU (ku i + 1)) (isNondegenerate_dyadicU _) :=
      fun i ↦ Fin.elim0 (hc0 ▸ i)
    have hA_dv : ∀ i, HasIntegralWeilBasis (dyadicV (kv i + 1)) (isNondegenerate_dyadicV _) :=
      fun i ↦ hasIntegralWeilBasis_dyadicV _
    have hP_int : HasIntegralWeilBasis P hP_nd :=
      (HasIntegralWeilBasis.pi _ _ hA_odd).prod
        ((HasIntegralWeilBasis.pi _ _ hA_dc).prod
          ((HasIntegralWeilBasis.pi _ _ hA_du).prod (HasIntegralWeilBasis.pi _ _ hA_dv)))
    exact (Isometry.hasIntegralWeilBasis_iff hP_nd e).mp hP_int
  · have h2_not_dvd : ¬ 2 ∣ Nat.card P := by
      rw [hcard_P]
      intro h2
      have h2p := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      exact hp2 ((Nat.dvd_prime hp).mp h2p |>.resolve_left (by decide)).symm
    have hb0 : b = 0 := by
      by_contra hb_ne
      let i0 : Fin b := ⟨0, Nat.pos_of_ne_zero hb_ne⟩
      have hdvd2 : 2 ∣ Nat.card P := by
        have h1 : 2 ∣ 2 ^ (k i0 + 1) := dvd_pow_self 2 (Nat.succ_ne_zero _)
        have h2 : 2 ^ (k i0 + 1) ∣ Nat.card (pi fun j ↦ dyadicCyclic (k j + 1) (η j)) := by
          rw [natCard_fqm_pi, ← natCard_dyadicCyclic (k i0 + 1) (η i0)]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)
        have h3 : Nat.card (pi fun j ↦ dyadicCyclic (k j + 1) (η j)) ∣ Nat.card P := by
          rw [show P = _ from rfl, natCard_fqm_prod, natCard_fqm_prod]
          exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
        exact h1.trans (h2.trans h3)
      exact h2_not_dvd hdvd2
    have hd0 : d = 0 := by
      by_contra hd_ne
      let i0 : Fin d := ⟨0, Nat.pos_of_ne_zero hd_ne⟩
      have hdvd2 : 2 ∣ Nat.card P := by
        have h1 : 2 ∣ 2 ^ (kv i0 + 1) * 2 ^ (kv i0 + 1) :=
          dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero _)) _
        have h2 : 2 ^ (kv i0 + 1) * 2 ^ (kv i0 + 1) ∣ Nat.card (pi fun j ↦ dyadicV (kv j + 1)) := by
          rw [natCard_fqm_pi, ← natCard_dyadicV (kv i0 + 1)]
          exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i0)
        have h3 : Nat.card (pi fun j ↦ dyadicV (kv j + 1)) ∣ Nat.card P := by
          rw [show P = _ from rfl, natCard_fqm_prod, natCard_fqm_prod, natCard_fqm_prod]
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
        exact h1.trans (h2.trans h3)
      exact h2_not_dvd hdvd2
    have hA_odd : ∀ i, HasIntegralWeilBasis (oddCyclic (m i) (hm i) (θ i))
        ((isNondegenerate_oddCyclic_iff _ _ _).mpr (hmθ i).2) := fun i ↦
      hasIntegralWeilBasis_oddCyclic_gen (hm i) (hmθ i).1 (hmθ i).2
    have hA_dc : ∀ i, HasIntegralWeilBasis (dyadicCyclic (k i + 1) (η i))
        ((isNondegenerate_dyadicCyclic_iff _ _).mpr (hη i)) :=
      fun i ↦ Fin.elim0 (hb0 ▸ i)
    have hA_du : ∀ i, HasIntegralWeilBasis (dyadicU (ku i + 1)) (isNondegenerate_dyadicU _) :=
      fun i ↦ Fin.elim0 (hc0 ▸ i)
    have hA_dv : ∀ i, HasIntegralWeilBasis (dyadicV (kv i + 1)) (isNondegenerate_dyadicV _) :=
      fun i ↦ Fin.elim0 (hd0 ▸ i)
    have hP_int : HasIntegralWeilBasis P hP_nd :=
      (HasIntegralWeilBasis.pi _ _ hA_odd).prod
        ((HasIntegralWeilBasis.pi _ _ hA_dc).prod
          ((HasIntegralWeilBasis.pi _ _ hA_du).prod (HasIntegralWeilBasis.pi _ _ hA_dv)))
    exact (Isometry.hasIntegralWeilBasis_iff hP_nd e).mp hP_int

/-- **Erratum 3 (`main.tex:441-443`)**: in Zemel's proof of Theorem 4.7, for a nondegenerate
module `D` of prime-power cardinality `2 ^ n`, a maximal quasi-isotropic subgroup `H` with
`H⊥ ≠ H` (so `A = H⊥ / H` is nontrivial, i.e., `¬ IsSelfDual D H`), and an isotropic subgroup
`J ≤ H` of order `2`, the induced quotient subgroup `H / J` need NOT be isotropic in `B = J⊥ / J`
(so the induction step in Theorem 4.7 on maximal isotropic size in `B` is misstated in that
sentence, even though Theorem 4.7 itself remains true). Witnessed on
`D = dyadicU 1 ⊥ dyadicCyclic 2 1 ⊥ dyadicCyclic 1 1` (`|D| = 2 ^ 5`), with `J = ⟨((1,0), 0, 0)⟩`
and `H = ⟨((1,0), 0, 0), ((0,0), 2, 0)⟩`: `H` is maximal quasi-isotropic of order `4` with
`H⊥ ≠ H` (`H⊥ / H ≅ dyadicCyclic 1 1`), `J ≤ H` is isotropic of order `2`, yet `H / J` contains
the non-isotropic image of `((0,0), 2, 0)`. -/
theorem fin_proof_quasiIsotropic_not_isotropic_counterexample :
    ∃ (D : FiniteQuadraticModule.{0}) (_ : D.IsNondegenerate) (H J : AddSubgroup D),
      (∃ n : ℕ, Nat.card D = 2 ^ n) ∧
      Maximal (IsQuasiIsotropic D) H ∧
      HPerp D H ≠ H ∧
      (∃ hJ_iso : D.IsIsotropic J, Nat.card J = 2 ∧ J ≤ H ∧
        ¬ (D.orthogonalQuotient J hJ_iso).IsIsotropic
          ((H.addSubgroupOf (HPerp D J)).map (D.orthogonalQuotientMk J hJ_iso))) := by
  let D : FiniteQuadraticModule.{0} :=
    (dyadicU 1).prod ((dyadicCyclic 2 1).prod (dyadicCyclic 1 1))
  have hD : D.IsNondegenerate := (FiniteBilinearModule.isNondegenerate_prod _ _).mpr
    ⟨isNondegenerate_dyadicU 1, (FiniteBilinearModule.isNondegenerate_prod _ _).mpr
      ⟨(isNondegenerate_dyadicCyclic_iff 2 1).mpr odd_one,
        (isNondegenerate_dyadicCyclic_iff 1 1).mpr odd_one⟩⟩
  let gJ : D := (((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 4), (0 : ZMod 2)))
  let gH : D := (((0 : ZMod 2), (0 : ZMod 2)), ((2 : ZMod 4), (0 : ZMod 2)))
  let J : AddSubgroup D := AddSubgroup.zmultiples gJ
  let H : AddSubgroup D := J ⊔ AddSubgroup.zmultiples gH
  have h2gJ : (2 : ℕ) • gJ = 0 := by
    change (2 : ℕ) • (((1 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 4), (0 : ZMod 2))) =
      (((0 : ZMod 2), (0 : ZMod 2)), ((0 : ZMod 4), (0 : ZMod 2)))
    decide
  have hJ_mem : ∀ x : D, x ∈ J ↔ x = 0 ∨ x = gJ := fun x ↦ by
    rw [AddSubgroup.mem_zmultiples_iff]; constructor
    · rintro ⟨k, rfl⟩
      rw [← Int.emod_add_mul_ediv k 2, add_zsmul, mul_comm 2, mul_zsmul, two_zsmul,
        ← two_nsmul, h2gJ, smul_zero, add_zero]
      rcases Int.emod_two_eq_zero_or_one k with h0 | h1
      · left; rw [h0, zero_zsmul]
      · right; rw [h1, one_zsmul]
    · rintro (rfl | rfl); exacts [⟨0, zero_zsmul _⟩, ⟨1, one_zsmul _⟩]
  have hJ_iso : D.IsIsotropic J := by
    rw [D.isIsotropic_def]
    intro x hx
    rcases (hJ_mem x).mp hx with rfl | rfl
    · exact D.quadratic.map_zero
    · change (dyadicU 1).quadratic ((1 : ZMod 2), (0 : ZMod 2)) +
        ((dyadicCyclic 2 1).quadratic (0 : (dyadicCyclic 2 1)) +
          (dyadicCyclic 1 1).quadratic (0 : (dyadicCyclic 1 1))) = 0
      rw [dyadicU_quadratic, mul_zero, map_zero, QuadraticMap.map_zero, QuadraticMap.map_zero,
        add_zero, add_zero]
  have hJ_card : Nat.card J = 2 := by
    have hg1 : gJ ≠ 0 := fun h ↦ by
      have := congrArg (fun z : D ↦ z.1.1) h
      exact (by decide : (1 : ZMod 2) ≠ 0) this
    rw [Nat.card_zmultiples]
    have hd : addOrderOf gJ ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2gJ
    exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
      (fun h1 ↦ hg1 (AddMonoid.addOrderOf_eq_one_iff.mp h1))
  have hqgH : D.quadratic gH = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    change (dyadicU 1).quadratic ((0 : ZMod 2), (0 : ZMod 2)) +
      ((dyadicCyclic 2 1).quadratic ((2 : ℤ) : ZMod (2 ^ 2)) +
        (dyadicCyclic 1 1).quadratic (0 : (dyadicCyclic 1 1))) = _
    rw [dyadicU_quadratic, MulZeroClass.mul_zero, map_zero, zero_add,
      dyadicCyclic_quadratic_intCast, QuadraticMap.map_zero, add_zero]
    congr 1; norm_num
  have hqgH_ne : D.quadratic gH ≠ 0 := by
    rw [hqgH, Ne, AddCircle.coe_eq_zero_iff]
    rintro ⟨n, hn⟩
    rw [zsmul_eq_mul, mul_one] at hn
    have : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; rw [hn]; norm_num
    have := Int.cast_injective this; omega
  have hpair_J_H : D.toFiniteBilinearModule.pairing gJ gH = 0 := by
    have h1 : (dyadicU 1).toFiniteBilinearModule.pairing ((1 : ZMod 2), (0 : ZMod 2))
        ((0 : ZMod 2), (0 : ZMod 2)) = 0 := by
      rw [dyadicU_pairing]; simp
    have h2 : (dyadicCyclic 2 1).toFiniteBilinearModule.pairing (0 : (dyadicCyclic 2 1))
        (2 : ZMod (2 ^ 2)) = 0 := FiniteBilinearModule.pairing_zero_left _ _
    have h3 : (dyadicCyclic 1 1).toFiniteBilinearModule.pairing (0 : (dyadicCyclic 1 1))
        (0 : (dyadicCyclic 1 1)) = 0 := FiniteBilinearModule.pairing_zero_left _ _
    change (dyadicU 1).toFiniteBilinearModule.pairing ((1 : ZMod 2), (0 : ZMod 2))
        ((0 : ZMod 2), (0 : ZMod 2)) +
      ((dyadicCyclic 2 1).toFiniteBilinearModule.pairing (0 : (dyadicCyclic 2 1))
          (2 : ZMod (2 ^ 2)) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing (0 : (dyadicCyclic 1 1))
          (0 : (dyadicCyclic 1 1))) = 0
    rw [h1, h2, h3, add_zero, add_zero]
  have hpair_H_H : D.toFiniteBilinearModule.pairing gH gH = 0 := by
    change (dyadicU 1).toFiniteBilinearModule.pairing ((0 : ZMod 2), (0 : ZMod 2))
        ((0 : ZMod 2), (0 : ZMod 2)) +
      ((dyadicCyclic 2 1).toFiniteBilinearModule.pairing ((2 : ℤ) : ZMod (2 ^ 2))
          ((2 : ℤ) : ZMod (2 ^ 2)) +
        (dyadicCyclic 1 1).toFiniteBilinearModule.pairing (0 : (dyadicCyclic 1 1))
          (0 : (dyadicCyclic 1 1))) = 0
    rw [dyadicU_pairing, dyadicCyclic_pairing_intCast, FiniteBilinearModule.pairing_zero_left]
    simp only [mul_zero, zero_add, map_zero, add_zero]
    exact (AddCircle.coe_eq_zero_iff (1 : ℚ)).mpr ⟨1, by norm_num⟩
  have hH_qiso : IsQuasiIsotropic D H := by
    rw [isQuasiIsotropic_def, FiniteBilinearModule.isIsotropic_def]
    intro x hx y hy
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := AddSubgroup.mem_sup.mp hy
    obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp hx₂
    obtain ⟨b, hb⟩ := AddSubgroup.mem_zmultiples_iff.mp hy₂
    have hpx1 : ∀ z ∈ J, ∀ w ∈ J, D.toFiniteBilinearModule.pairing z w = 0 := fun z hz w hw ↦
      (D.toFiniteBilinearModule.isIsotropic_def.mp
        (IsIsotropic.toFiniteBilinearModule D hJ_iso)) z hz w hw
    have hpair_JJ := hpx1 gJ ((hJ_mem gJ).mpr (Or.inr rfl)) gJ ((hJ_mem gJ).mpr (Or.inr rfl))
    have hpair_HJ : D.toFiniteBilinearModule.pairing gH gJ = 0 := by
      rw [FiniteBilinearModule.pairing_comm, hpair_J_H]
    rw [← ha, ← hb]
    have hzp : ∀ (c d : ℤ) (z w : D),
        D.toFiniteBilinearModule.pairing (c • z) (d • w) =
          (c * d) • D.toFiniteBilinearModule.pairing z w := fun c d z w ↦ by
      rw [D.toFiniteBilinearModule.pairing_comm, map_zsmul, D.toFiniteBilinearModule.pairing_comm,
        map_zsmul, mul_zsmul]
    have hz1 : ∀ (c : ℤ) (z w : D),
        D.toFiniteBilinearModule.pairing z (c • w) = c • D.toFiniteBilinearModule.pairing z w :=
      fun c z w ↦ map_zsmul (D.toFiniteBilinearModule.pairing z) c w
    have hz2 : ∀ (c : ℤ) (z w : D),
        D.toFiniteBilinearModule.pairing (c • z) w = c • D.toFiniteBilinearModule.pairing z w :=
      fun c z w ↦ by
        rw [D.toFiniteBilinearModule.pairing_comm, map_zsmul, D.toFiniteBilinearModule.pairing_comm]
    rcases (hJ_mem x₁).mp hx₁ with rfl | rfl <;> rcases (hJ_mem y₁).mp hy₁ with rfl | rfl
    · rw [zero_add, zero_add, hzp, hpair_H_H, smul_zero]
    · rw [zero_add, D.toFiniteBilinearModule.pairing_add_right, hz2, hpair_HJ, smul_zero,
        zero_add, hzp, hpair_H_H, smul_zero]
    · rw [zero_add, D.toFiniteBilinearModule.pairing_add_left, hz1, hpair_J_H, smul_zero,
        zero_add, hzp, hpair_H_H, smul_zero]
    · rw [D.toFiniteBilinearModule.pairing_add_left, D.toFiniteBilinearModule.pairing_add_right,
        D.toFiniteBilinearModule.pairing_add_right, hpair_JJ, hz1, hpair_J_H, smul_zero, add_zero,
        hz2, hpair_HJ, smul_zero, hzp, hpair_H_H, smul_zero, add_zero, add_zero]
  have hH_card4 : Nat.card H = 4 := by
    let S : AddSubgroup D :=
      (AddSubgroup.zmultiples ((1 : ZMod 2), (0 : ZMod 2))).prod
        ((AddSubgroup.zmultiples (2 : ZMod 4)).prod (⊥ : AddSubgroup (ZMod 2)))
    have heq : H = S := by
      ext ⟨⟨u₁, u₂⟩, ⟨v, w⟩⟩
      simp only [H, AddSubgroup.mem_sup, AddSubgroup.mem_zmultiples_iff]
      change (∃ x, (∃ k : ℤ, k • gJ = x) ∧ ∃ y, (∃ l : ℤ, l • gH = y) ∧ x + y =
          ((u₁, u₂), (v, w))) ↔
        (∃ k : ℤ, k • ((1 : ZMod 2), (0 : ZMod 2)) = (u₁, u₂)) ∧
          (∃ l : ℤ, l • (2 : ZMod 4) = v) ∧ w = (0 : ZMod 2)
      constructor
      · rintro ⟨x, ⟨k, rfl⟩, y, ⟨l, rfl⟩, hxy⟩
        have h1 : k • ((1 : ZMod 2), (0 : ZMod 2)) = (u₁, u₂) := by
          have := congrArg Prod.fst hxy
          change k • ((1 : ZMod 2), (0 : ZMod 2)) + l • ((0 : ZMod 2), (0 : ZMod 2)) = (u₁, u₂)
            at this
          simpa using this
        have h2 : l • (2 : ZMod 4) = v := by
          have := congrArg (fun z : ((ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 2)) ↦ z.2.1) hxy
          change k • (0 : ZMod 4) + l • (2 : ZMod 4) = v at this
          simpa using this
        have h3 : (0 : ZMod 2) = w := by
          have := congrArg (fun z : ((ZMod 2 × ZMod 2) × (ZMod 4 × ZMod 2)) ↦ z.2.2) hxy
          change k • (0 : ZMod 2) + l • (0 : ZMod 2) = w at this
          simpa using this
        exact ⟨⟨k, h1⟩, ⟨l, h2⟩, h3.symm⟩
      · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩, rfl⟩
        refine ⟨k • gJ, ⟨k, rfl⟩, l • gH, ⟨l, rfl⟩, ?_⟩
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · change k • ((1 : ZMod 2), (0 : ZMod 2)) + l • ((0 : ZMod 2), (0 : ZMod 2)) = (u₁, u₂)
          simpa using hk
        · change k • (0 : ZMod 4) + l • (2 : ZMod 4) = v
          simpa using hl
        · change k • (0 : ZMod 2) + l • (0 : ZMod 2) = 0; simp
    rw [heq]
    change Nat.card ((AddSubgroup.zmultiples ((1 : ZMod 2), (0 : ZMod 2))).prod
      ((AddSubgroup.zmultiples (2 : ZMod 4)).prod (⊥ : AddSubgroup (ZMod 2)))) = 4
    have hord1 : addOrderOf ((1 : ZMod 2), (0 : ZMod 2)) = 2 := by
      have hd : addOrderOf ((1 : ZMod 2), (0 : ZMod 2)) ∣ 2 :=
        addOrderOf_dvd_of_nsmul_eq_zero (by decide)
      have hne : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := by decide
      exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
        (fun h1 ↦ hne (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    have hord2 : addOrderOf (2 : ZMod 4) = 2 := by
      have hd : addOrderOf (2 : ZMod 4) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by decide)
      have hne : (2 : ZMod 4) ≠ 0 := by decide
      exact (Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left
        (fun h1 ↦ hne (AddMonoid.addOrderOf_eq_one_iff.mp h1))
    rw [Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      AddSubgroup.card_bot, mul_one, Nat.card_zmultiples, Nat.card_zmultiples, hord1, hord2]
  have hD_card : Nat.card D = 32 := by
    rw [show D = _ from rfl, natCard_fqm_prod, natCard_fqm_prod, natCard_dyadicU,
      natCard_dyadicCyclic, natCard_dyadicCyclic]
    norm_num
  have hH_ne_perp : HPerp D H ≠ H := by
    intro heq
    have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      D.toFiniteBilinearModule hD H
    rw [show D.toFiniteBilinearModule.orthogonalComplement H = HPerp D H from rfl,
      heq, hH_card4, hD_card] at hmul
    omega
  have hH_max : Maximal (IsQuasiIsotropic D) H := by
    refine ⟨hH_qiso, fun K hK hHK x hxK ↦ ?_⟩
    have hK_perp : K ≤ HPerp D K := (isQuasiIsotropic_iff_le_orthogonalComplement D K).mp hK
    have hK_mul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
      D.toFiniteBilinearModule hD K
    have hK_dvd : Nat.card K ^ 2 ∣ Nat.card D := by
      have hcard_le : Nat.card K ∣ Nat.card (HPerp D K) :=
        AddSubgroup.card_dvd_of_le hK_perp
      rw [pow_two]
      exact Nat.dvd_trans (Nat.mul_dvd_mul_left (Nat.card K) hcard_le) ⟨1, by rw [hK_mul, mul_one]⟩
    rw [hD_card] at hK_dvd
    have hK_dvd_H : Nat.card H ∣ Nat.card K := AddSubgroup.card_dvd_of_le hHK
    rw [hH_card4] at hK_dvd_H
    have hK_le4 : Nat.card K ≤ 4 := by
      by_contra hgt
      have hge8 : 8 ≤ Nat.card K := by
        obtain ⟨t, ht⟩ := hK_dvd_H
        have ht2 : 2 ≤ t := by omega
        omega
      have hsq : 64 ≤ Nat.card K ^ 2 := by nlinarith
      have hle32 : Nat.card K ^ 2 ≤ 32 := Nat.le_of_dvd (by decide) hK_dvd
      omega
    have hHK_eq : H = K := AddSubgroup.eq_of_le_of_card_ge hHK (by rwa [hH_card4])
    exact hHK_eq ▸ hxK
  refine ⟨D, hD, H, J, ⟨5, by rw [hD_card]; decide⟩, hH_max, hH_ne_perp, hJ_iso, hJ_card,
    le_sup_left, fun hQiso ↦ hqgH_ne ?_⟩
  have hgH_perp : gH ∈ HPerp D J := by
    rw [D.toFiniteBilinearModule.mem_orthogonalComplement_iff]
    intro x hx
    rcases (hJ_mem x).mp hx with rfl | rfl
    · exact FiniteBilinearModule.pairing_zero_right _ _
    · rw [FiniteBilinearModule.pairing_comm]; exact hpair_J_H
  have hmemQ : D.orthogonalQuotientMk J hJ_iso ⟨gH, hgH_perp⟩ ∈
      (H.addSubgroupOf (HPerp D J)).map (D.orthogonalQuotientMk J hJ_iso) :=
    ⟨⟨gH, hgH_perp⟩, AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples gH), rfl⟩
  have hq0 := (D.orthogonalQuotient J hJ_iso).isIsotropic_def.mp hQiso _ hmemQ
  rwa [D.orthogonalQuotient_quadratic_mk] at hq0

/-- **Theorem 4.7 (`\label{fin}`)**: every nondegenerate finite quadratic module admits an
integral Weil basis. -/
theorem hasIntegralWeilBasis (A : FiniteQuadraticModule.{u}) (hA : A.IsNondegenerate) :
    HasIntegralWeilBasis A hA := by
  obtain ⟨a, m, hm, θ, b, k, η, c, ku, d, kv, hmθ, hη, ⟨e⟩⟩ :=
    exists_isometry_prod_pi_generators A hA
  let P := (pi fun i ↦ oddCyclic (m i) (hm i) (θ i)).prod
    ((pi fun i ↦ dyadicCyclic (k i + 1) (η i)).prod
      ((pi fun i ↦ dyadicU (ku i + 1)).prod (pi fun i ↦ dyadicV (kv i + 1))))
  have hP_nd : P.IsNondegenerate := e.isNondegenerate_iff.mpr hA
  have hP_int : HasIntegralWeilBasis P hP_nd :=
    (HasIntegralWeilBasis.pi _ _ fun i ↦
      hasIntegralWeilBasis_oddCyclic_gen (hm i) (hmθ i).1 (hmθ i).2).prod
      ((HasIntegralWeilBasis.pi _ _ fun i ↦
        hasIntegralWeilBasis_dyadicCyclic (k i + 1) (hη i)).prod
        ((HasIntegralWeilBasis.pi _ _ fun i ↦ hasIntegralWeilBasis_dyadicU _).prod
          (HasIntegralWeilBasis.pi _ _ fun i ↦ hasIntegralWeilBasis_dyadicV _)))
  exact (Isometry.hasIntegralWeilBasis_iff hP_nd e).mp hP_int

end MainTheorems

end Papers.arxiv_2106_03247
