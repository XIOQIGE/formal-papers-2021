module

/- Source paper attribution (adapted work):
Zhengheng Bao and Zinovy Reichstein, "A non-commutative Nullstellensatz",
arXiv:2108.03306, https://arxiv.org/abs/2108.03306 (published in Journal of Algebra and
Its Applications, 2022, DOI: 10.1142/s0219498823500925).
Copyright (c) 2021 Zhengheng Bao, Zinovy Reichstein.
Licensed under CC BY 4.0: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties (CC BY 4.0, Section 5).
Adapted into an AI-generated Lean 4 formalization; no endorsement by the authors is implied. -/

public import Papers.arxiv_2108_03306.NonCommNullstellensatz

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import TauCeti.Algebra.Central.Quaternion
import TauCeti.Algebra.Quaternion.BaseChange
import TauCeti.Algebra.Quaternion.SquareSplit

/-!
# Specializations, Remarks, and Intended-Domain Witnesses

This module formalizes the examples, specializations, and remarks accompanying Theorem 1 in
Bao–Reichstein's *A non-commutative Nullstellensatz* (`arXiv:2108.03306`):

1. **Quaternionic Nullstellensatz (`\eqref{e.H-null}`)**: the Alon–Paran quaternionic radical
   `radAP` over `K = ℝ` and `D = ℍ[ℝ]` (`radAPSet`, `radAP`), shown to satisfy
   `vanishingIdealD (zeroLocusD J) = radAP J` and `radAP J = radD J`.
2. **Commutative specialization (`D = K`, degree `1`)**: identification `polyFunSelfAlgEquiv` of
   `PolyFun K K n` with `MvPolynomial (Fin n) K`, `normFun_self`, and deduction of Laksov's
   $K$-Nullstellensatz (`vanishingIdeal_zeroLocus_of_thm_main_self`) from `thm_main_a`.
3. **Finite fields and Wedderburn's Little Theorem**: why assuming `K` is infinite loses no
   finite-dimensional central division algebras (`nonempty_algEquiv_self_of_finite`,
   `deg_eq_one_of_finite`) while being necessary for injectivity of `coordEvalAlgHom`
   (`not_injective_coordEvalAlgHom_zmod_two`).
4. **Laksov's anisotropic vs. quasi-anisotropic remark**: replacing `IsQuasiAnisotropic` by
   `IsAnisotropic` in `MvPolynomial.kRadicalSet` yields `anisotropicKRadicalSet`, which can fail
   to equal `vanishingIdeal ℝ (zeroLocus ℝ I)`
   (`anisotropicKRadicalSet_ne_vanishingIdeal_zeroLocus_real`).
5. **Non-degenerate `n = 2` intended-domain witnesses**: joint satisfaction of all hypotheses of
   `thm_main_a`, `thm_main_b`, Proposition 3, and `vanishingIdealD_zeroLocusD_eq_radAP` on concrete
   non-radical two-sided ideals in `PolyFun ℚ ℍ[ℚ] 2` and `PolyFun ℝ ℍ[ℝ] 2`.

## Main declarations

* `Papers.arxiv_2108_03306.radAPSet`, `Papers.arxiv_2108_03306.radAP`,
  `Papers.arxiv_2108_03306.vanishingIdealD_zeroLocusD_eq_radAP`,
  `Papers.arxiv_2108_03306.radAP_eq_radD`: Alon–Paran quaternionic radical and recovery of the
  quaternionic Nullstellensatz from Theorem 1(a).
* `Papers.arxiv_2108_03306.center_polyFun_self_eq_top`,
  `Papers.arxiv_2108_03306.normFun_self`, `Papers.arxiv_2108_03306.polyFunSelfAlgEquiv`,
  `Papers.arxiv_2108_03306.vanishingIdeal_zeroLocus_of_thm_main_self`: specialization to `D = K`.
* `Papers.arxiv_2108_03306.nonempty_algEquiv_self_of_finite`,
  `Papers.arxiv_2108_03306.deg_eq_one_of_finite`,
  `Papers.arxiv_2108_03306.not_injective_coordEvalAlgHom_zmod_two`: Wedderburn's Little Theorem
  remark and finite-field non-injectivity witness.
* `Papers.arxiv_2108_03306.anisotropicKRadicalSet`,
  `Papers.arxiv_2108_03306.anisotropicKRadicalSet_ne_vanishingIdeal_zeroLocus_real`: Laksov's
  counterexample to anisotropic `kRadical`.
* `Papers.arxiv_2108_03306.nontrivial_non_dradical_ideal_quat_rat_fin_two`,
  `Papers.arxiv_2108_03306.nontrivial_non_dradical_ideal_quat_real_fin_two`: non-degenerate
  intended-domain witnesses in two variables over `ℍ[ℚ]` and `ℍ[ℝ]`.

## Source correspondence

- `main.tex` (`arXiv:2108.03306`):
  - Section 1, `\eqref{e.K-null}` anisotropic remark: `anisotropicKRadicalSet`,
    `anisotropicKRadicalSet_ne_vanishingIdeal_zeroLocus_real`.
  - Section 1 & Section 2 Example (`\eqref{e.H-null}`): `radAPSet`,
    `radAPSet_subset_vanishingIdealD_zeroLocusD`, `radDSet_subset_radAPSet`,
    `vanishingIdealD_zeroLocusD_eq_radAPSet`, `radAP`,
    `vanishingIdealD_zeroLocusD_eq_radAP`, `radAP_eq_radD`.
  - Section 1, `D = K` (`s = 1`) specialization: `center_polyFun_self_eq_top`, `normFun_self`,
    `polyFunSelfAlgEquiv`, `vanishingIdeal_zeroLocus_of_thm_main_self`.
  - Section 1, finite-field Wedderburn remark: `nonempty_algEquiv_self_of_finite`,
    `deg_eq_one_of_finite`, `not_injective_coordEvalAlgHom_zmod_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped _root_.Quaternion TensorProduct

namespace Papers.arxiv_2108_03306

/-! ### Alon–Paran Quaternionic Nullstellensatz -/

section QuaternionicExample

private lemma exists_fin_sum_sq_of_isSumSq {R : Type*} [CommRing R] {s : R} (hs : IsSumSq s) :
    ∃ (l : ℕ) (u : Fin l → R), s = ∑ i : Fin l, u i ^ 2 := by
  induction hs using IsSumSq.rec' with
  | zero =>
    exact ⟨0, Fin.elim0, by simp⟩
  | @sq_add a t ha _ ih =>
    rcases ha with ⟨c, rfl⟩
    obtain ⟨l, u, rfl⟩ := ih
    refine ⟨l + 1, Fin.cons c u, ?_⟩
    rw [Fin.sum_univ_succ, sq]
    simp

private lemma deg_quaternion_real : TauCeti.Algebra.deg ℝ ℍ[ℝ] = 2 :=
  TauCeti.Algebra.deg_eq_of_finrank_eq_sq
    (by rw [_root_.QuaternionAlgebra.finrank_eq_four]; norm_num)

/-- The Alon–Paran quaternionic radical set `Rad_AP(J)` of a two-sided ideal `J` of
`PolyFun ℝ ℍ[ℝ] n`: the set of `f` for which there exist `m : ℕ`, `1 ≤ k`, and
`g : Fin m → PolyFun ℝ ℍ[ℝ] n` with `(∑ i, N_ℍ(g i)) + N_ℍ(f) ^ k ∈ J`. -/
def radAPSet {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) : Set (PolyFun ℝ ℍ[ℝ] n) :=
  {f | ∃ (m k : ℕ), 1 ≤ k ∧ ∃ g : Fin m → PolyFun ℝ ℍ[ℝ] n,
    (∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
      (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k ∈ J}

/-- Definitional formula for `radAPSet`. -/
theorem radAPSet_def {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    radAPSet J =
      {f | ∃ (m k : ℕ), 1 ≤ k ∧ ∃ g : Fin m → PolyFun ℝ ℍ[ℝ] n,
        (∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
          (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k ∈ J} :=
  rfl

/-- Membership characterization for `radAPSet`. -/
@[simp, grind =]
theorem mem_radAPSet_iff {n : ℕ} {J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)}
    {f : PolyFun ℝ ℍ[ℝ] n} :
    f ∈ radAPSet J ↔
      ∃ (m k : ℕ), 1 ≤ k ∧ ∃ g : Fin m → PolyFun ℝ ℍ[ℝ] n,
        (∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
          (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k ∈ J :=
  Iff.rfl

private lemma reducedNorm_quaternion_real_eq_normSq (q : ℍ[ℝ]) :
    TauCeti.Algebra.reducedNorm ℝ ℍ[ℝ] q = _root_.Quaternion.normSq q := by
  rw [TauCeti.Algebra.reducedNorm_quaternionAlgebra, _root_.Quaternion.normSq_eq_normForm]

/-- Inclusion `radAPSet J ⊆ vanishingIdealD (zeroLocusD J)` over `ℍ[ℝ]`. -/
theorem radAPSet_subset_vanishingIdealD_zeroLocusD {n : ℕ}
    (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    radAPSet J ⊆ (vanishingIdealD (K := ℝ) (zeroLocusD J) : Set (PolyFun ℝ ℍ[ℝ] n)) := by
  rintro f ⟨m, k, hk, g, hmem⟩
  rw [SetLike.mem_coe, mem_vanishingIdealD_iff]
  intro a ha
  have hval :
      ((∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
        (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k).1 a = 0 :=
    ha _ hmem
  have heval_sum :
      (∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)).1 a =
        algebraMap ℝ ℍ[ℝ] (∑ i : Fin m, _root_.Quaternion.normSq ((g i).1 a)) := by
    rw [← PolyFun.evalAlgHom_apply a, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PolyFun.evalAlgHom_apply, normFun_apply, reducedNorm_quaternion_real_eq_normSq]
  have heval_pow :
      ((normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k).1 a =
        algebraMap ℝ ℍ[ℝ] (_root_.Quaternion.normSq (f.1 a) ^ k) := by
    rw [← PolyFun.evalAlgHom_apply a, map_pow, PolyFun.evalAlgHom_apply, normFun_apply,
      reducedNorm_quaternion_real_eq_normSq, map_pow]
  have halg :
      algebraMap ℝ ℍ[ℝ] ((∑ i : Fin m, _root_.Quaternion.normSq ((g i).1 a)) +
        _root_.Quaternion.normSq (f.1 a) ^ k) = 0 := by
    rw [map_add, ← heval_sum, ← heval_pow]
    exact hval
  have hreal : (∑ i : Fin m, _root_.Quaternion.normSq ((g i).1 a)) +
      _root_.Quaternion.normSq (f.1 a) ^ k = 0 :=
    RingHom.injective (algebraMap ℝ ℍ[ℝ]) (by simpa using halg)
  have hsum_nn : 0 ≤ ∑ i : Fin m, _root_.Quaternion.normSq ((g i).1 a) :=
    Finset.sum_nonneg fun i _ ↦ _root_.Quaternion.normSq_nonneg
  have hpow_nn : 0 ≤ _root_.Quaternion.normSq (f.1 a) ^ k :=
    pow_nonneg _root_.Quaternion.normSq_nonneg k
  have hpow0 : _root_.Quaternion.normSq (f.1 a) ^ k = 0 := by linarith
  have hns0 : _root_.Quaternion.normSq (f.1 a) = 0 :=
    (pow_eq_zero_iff (by omega)).mp hpow0
  exact _root_.Quaternion.normSq_eq_zero.mp hns0

/-- Inclusion `radDSet J ⊆ radAPSet J` over `ℍ[ℝ]`. -/
theorem radDSet_subset_radAPSet {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    radDSet J ⊆ radAPSet J := by
  intro f hf
  let b := Module.finBasis ℝ ℍ[ℝ]
  rw [mem_radDSet_iff_mem_kRadical_coordContraction b,
    MvPolynomial.kRadical_eq_realRadical_of_isRealClosed, Ideal.mem_realRadical_iff] at hf
  obtain ⟨k, s, hs, hmem⟩ := hf
  let u := (centerPolyFunAlgEquiv b).symm (normFun f)
  change u ^ (2 * k) + s ∈ coordContraction b J at hmem
  have hex : ∃ (k' : ℕ) (s' : MvPolynomial (Fin n × Fin (Module.finrank ℝ ℍ[ℝ])) ℝ),
      1 ≤ k' ∧ IsSumSq s' ∧ u ^ (2 * k') + s' ∈ coordContraction b J := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · refine ⟨1, u ^ 2 * s, le_rfl, (IsSquare.sq u).isSumSq.mul hs, ?_⟩
      have hmul : u ^ (2 * 1) + u ^ 2 * s = u ^ 2 * (u ^ (2 * 0) + s) := by ring
      rw [hmul]
      exact (coordContraction b J).mul_mem_left _ hmem
    · exact ⟨k, s, hkpos, hs, hmem⟩
  obtain ⟨k', s', hk', hs', hmem'⟩ := hex
  obtain ⟨l, v, rfl⟩ := exists_fin_sum_sq_of_isSumSq hs'
  let g : Fin l → PolyFun ℝ ℍ[ℝ] n := fun i ↦ (centerPolyFunAlgEquiv b (v i) : PolyFun ℝ ℍ[ℝ] n)
  refine ⟨l, 2 * k', by omega, g, ?_⟩
  have hnorm_gi : ∀ i : Fin l, normFun (g i) = centerPolyFunAlgEquiv b (v i) ^ 2 := fun i ↦ by
    simp [g, deg_quaternion_real]
  let φ : MvPolynomial (Fin n × Fin (Module.finrank ℝ ℍ[ℝ])) ℝ →+* PolyFun ℝ ℍ[ℝ] n :=
    (Subalgebra.center ℝ (PolyFun ℝ ℍ[ℝ] n)).val.toRingHom.comp (centerPolyFunAlgEquiv b).toRingHom
  have hφ_apply : ∀ q, φ q = (centerPolyFunAlgEquiv b q : PolyFun ℝ ℍ[ℝ] n) := fun _ ↦ rfl
  have hsum_eq :
      (∑ i : Fin l, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
          (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ (2 * k') =
        (centerPolyFunAlgEquiv b (u ^ (2 * k') + ∑ i : Fin l, v i ^ 2) : PolyFun ℝ ℍ[ℝ] n) := by
    rw [← hφ_apply, map_add, map_pow, map_sum, hφ_apply u, AlgEquiv.apply_symm_apply, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, hφ_apply, hnorm_gi i, Subalgebra.coe_pow]
  rw [hsum_eq]
  change (centralPolyAlgHom b (u ^ (2 * k') + ∑ i : Fin l, v i ^ 2) : PolyFun ℝ ℍ[ℝ] n) ∈ J
  exact (mem_coordContraction_iff b).mp hmem'

/-- **Alon–Paran Quaternionic Nullstellensatz (set form).** For any `n : ℕ` and any two-sided
ideal `J` of `PolyFun ℝ ℍ[ℝ] n`,
`(vanishingIdealD (K := ℝ) (zeroLocusD J) : Set (PolyFun ℝ ℍ[ℝ] n)) = radAPSet J`. -/
theorem vanishingIdealD_zeroLocusD_eq_radAPSet {n : ℕ}
    (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    (vanishingIdealD (K := ℝ) (zeroLocusD J) : Set (PolyFun ℝ ℍ[ℝ] n)) = radAPSet J := by
  refine Set.Subset.antisymm ?_ (radAPSet_subset_vanishingIdealD_zeroLocusD J)
  rw [vanishingIdealD_zeroLocusD_eq_radDSet]
  exact radDSet_subset_radAPSet J

/-- Equality `radAPSet J = radDSet J` for two-sided ideals in `PolyFun ℝ ℍ[ℝ] n`. -/
theorem radAPSet_eq_radDSet {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    radAPSet J = radDSet J := by
  rw [← vanishingIdealD_zeroLocusD_eq_radAPSet, vanishingIdealD_zeroLocusD_eq_radDSet]

/-- The bundled Alon–Paran quaternionic radical two-sided ideal `radAP J` of `PolyFun ℝ ℍ[ℝ] n`.
-/
noncomputable def radAP {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n) :=
  TwoSidedIdeal.mk' (radAPSet J)
    (by
      rw [← vanishingIdealD_zeroLocusD_eq_radAPSet]
      exact (vanishingIdealD (zeroLocusD J)).zero_mem)
    (fun {f g} hf hg ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radAPSet] at hf hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).add_mem hf hg)
    (fun {f} hf ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radAPSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).neg_mem hf)
    (fun {f g} hg ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radAPSet] at hg ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_left f g hg)
    (fun {f g} hf ↦ by
      rw [← vanishingIdealD_zeroLocusD_eq_radAPSet] at hf ⊢
      exact (vanishingIdealD (zeroLocusD J)).mul_mem_right f g hf)

/-- Carrier formula for `radAP`. -/
theorem coe_radAP {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    (radAP J : Set (PolyFun ℝ ℍ[ℝ] n)) = radAPSet J :=
  TwoSidedIdeal.coe_mk' _ _ _ _ _ _

/-- Membership characterization for `radAP`. -/
@[simp, grind =]
theorem mem_radAP_iff {n : ℕ} {J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)} {f : PolyFun ℝ ℍ[ℝ] n} :
    f ∈ radAP J ↔
      ∃ (m k : ℕ), 1 ≤ k ∧ ∃ g : Fin m → PolyFun ℝ ℍ[ℝ] n,
        (∑ i : Fin m, (normFun (g i) : PolyFun ℝ ℍ[ℝ] n)) +
          (normFun f : PolyFun ℝ ℍ[ℝ] n) ^ k ∈ J :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ f

/-- **Alon–Paran Quaternionic Nullstellensatz (two-sided ideal form).** For any `n : ℕ` and any
two-sided ideal `J` of `PolyFun ℝ ℍ[ℝ] n`, `vanishingIdealD (zeroLocusD J) = radAP J`. -/
theorem vanishingIdealD_zeroLocusD_eq_radAP {n : ℕ}
    (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    vanishingIdealD (zeroLocusD J) = radAP J :=
  SetLike.coe_injective <|
    (vanishingIdealD_zeroLocusD_eq_radAPSet J).trans (coe_radAP J).symm

/-- Identification `radAP J = radD J` of the Alon–Paran radical and the non-commutative
`ℝ`-radical on `PolyFun ℝ ℍ[ℝ] n`. -/
theorem radAP_eq_radD {n : ℕ} (J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] n)) :
    radAP J = radD J :=
  SetLike.coe_injective <| by rw [coe_radAP, coe_radD, radAPSet_eq_radDSet]

end QuaternionicExample

/-! ### Specialization `D = K` (`s = 1`) and Deduction of Laksov's `K`-Nullstellensatz -/

section CommutativeSpecialization

/-- When `D = K`, `PolyFun K K n` is commutative, so its center `C_{K,n}` equals `⊤`. -/
theorem center_polyFun_self_eq_top (K : Type*) [CommRing K] (n : ℕ) :
    Subalgebra.center K (PolyFun K K n) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ Subalgebra.mem_center_iff.mpr fun g ↦ mul_comm g f

/-- When `D = K` over a field `K`, the reduced norm map `normFun : PolyFun K K n → C_{K,n}` is
the identity on underlying polynomial functions. -/
theorem normFun_self {K : Type*} [Field K] {n : ℕ} (f : PolyFun K K n) :
    (normFun f : PolyFun K K n) = f := by
  have hmem : f ∈ Subalgebra.center K (PolyFun K K n) := by
    rw [center_polyFun_self_eq_top]
    trivial
  have hcent := normFun_central (⟨f, hmem⟩ : Subalgebra.center K (PolyFun K K n))
  rw [TauCeti.Algebra.deg_self, pow_one] at hcent
  exact congrArg Subtype.val hcent

/-- Over an infinite field `K`, canonical `K`-algebra isomorphism between `MvPolynomial (Fin n) K`
and `PolyFun K K n`. -/
noncomputable def polyFunSelfAlgEquiv (K : Type*) [Field K] [Infinite K] (n : ℕ) :
    MvPolynomial (Fin n) K ≃ₐ[K] PolyFun K K n :=
  ((MvPolynomial.renameEquiv K (Equiv.prodPUnit (Fin n)).symm).trans
      (centerPolyFunAlgEquiv (n := n) (Module.Basis.singleton Unit K))).trans
    ((Subalgebra.equivOfEq _ _ (center_polyFun_self_eq_top K n)).trans Subalgebra.topEquiv)

/-- Evaluation formula for `polyFunSelfAlgEquiv`. -/
@[simp, grind =]
theorem polyFunSelfAlgEquiv_apply (K : Type*) [Field K] [Infinite K] (n : ℕ)
    (p : MvPolynomial (Fin n) K) (x : Fin n → K) :
    (polyFunSelfAlgEquiv K n p).1 x = MvPolynomial.eval x p := by
  change ((centerPolyFunAlgEquiv (n := n) (Module.Basis.singleton Unit K)
    (MvPolynomial.rename (Equiv.prodPUnit (Fin n)).symm p) : PolyFun K K n) :
      (Fin n → K) → K) x = MvPolynomial.eval x p
  rw [centerPolyFunAlgEquiv_apply, Algebra.algebraMap_self_apply]
  have hcoord :
      coordEquiv (Module.Basis.singleton Unit K) x ∘ (Equiv.prodPUnit (Fin n)).symm = x := by
    ext i
    simp
  rw [MvPolynomial.eval_rename, hcoord]

/-- **Reduction of `thm_main_a` to Laksov's `K`-Nullstellensatz when `D = K`.** Over an infinite
field `K`, specializing `thm_main_a` to `D = K` recovers
`MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = MvPolynomial.kRadical I`. -/
theorem vanishingIdeal_zeroLocus_of_thm_main_self {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K I) = MvPolynomial.kRadical I := by
  let Φ := polyFunSelfAlgEquiv K n
  let π : PolyFun K K n →ₐ[K] MvPolynomial (Fin n) K ⧸ I :=
    (Ideal.Quotient.mkₐ K I).comp Φ.symm.toAlgHom
  let J : TwoSidedIdeal (PolyFun K K n) := TwoSidedIdeal.ker π.toRingHom
  have hmemJ : ∀ f : PolyFun K K n, f ∈ J ↔ Φ.symm f ∈ I := fun f ↦ by
    rw [TwoSidedIdeal.mem_ker]
    change Ideal.Quotient.mk I (Φ.symm f) = 0 ↔ Φ.symm f ∈ I
    exact Ideal.Quotient.eq_zero_iff_mem
  have hzero : zeroLocusD J = MvPolynomial.zeroLocus K I := by
    ext x
    rw [mem_zeroLocusD_iff, MvPolynomial.mem_zeroLocus_iff]
    refine ⟨fun hx p hp ↦ ?_, fun hx f hf ↦ ?_⟩
    · have h0 := hx (Φ p) ((hmemJ (Φ p)).mpr (by simpa using hp))
      simpa [Φ] using h0
    · obtain ⟨p, rfl⟩ := Φ.surjective f
      have hpx := hx p (by simpa using (hmemJ (Φ p)).mp hf)
      simpa [Φ] using hpx
  have hmain := thm_main_a J
  ext p
  rw [MvPolynomial.mem_vanishingIdeal_iff, MvPolynomial.mem_kRadical_iff]
  have hp_van : (∀ x ∈ MvPolynomial.zeroLocus K I, MvPolynomial.aeval x p = 0) ↔
      Φ p ∈ vanishingIdealD (zeroLocusD J) := by
    rw [mem_vanishingIdealD_iff, hzero]
    refine ⟨fun hx x hx' ↦ ?_, fun hx x hx' ↦ ?_⟩
    · have h0 := hx x hx'
      simpa [Φ] using h0
    · have h0 := hx x hx'
      simpa [Φ] using h0
  rw [hp_van, hmain, mem_radD_iff]
  constructor
  · rintro ⟨m, q, d, g, hhom, hqa, hmem⟩
    refine ⟨m, q, d, fun i ↦ Φ.symm (g i : PolyFun K K n), hhom, hqa, ?_⟩
    have hcomp :
        Φ (MvPolynomial.aeval (Fin.snoc (fun i ↦ Φ.symm (g i : PolyFun K K n)) p) q) =
          ((MvPolynomial.aeval (Fin.snoc g (normFun (Φ p))) q :
            Subalgebra.center K (PolyFun K K n)) : PolyFun K K n) := by
      have heq1 :
          Φ.toAlgHom.comp (MvPolynomial.aeval
              (Fin.snoc (fun i ↦ Φ.symm (g i : PolyFun K K n)) p)) =
            (Subalgebra.center K (PolyFun K K n)).val.comp
              (MvPolynomial.aeval (Fin.snoc g (normFun (Φ p)))) := by
        apply MvPolynomial.algHom_ext
        intro k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k
        · simp [normFun_self]
        · simp
      exact AlgHom.congr_fun heq1 q
    rw [← hcomp] at hmem
    simpa [Φ] using (hmemJ _).mp hmem
  · rintro ⟨m, q, d, g, hhom, hqa, hmem⟩
    let gc : Fin m → Subalgebra.center K (PolyFun K K n) := fun i ↦
      ⟨Φ (g i), by rw [center_polyFun_self_eq_top]; trivial⟩
    refine ⟨m, q, d, gc, hhom, hqa, ?_⟩
    have heq1 :
        (Subalgebra.center K (PolyFun K K n)).val.comp
            (MvPolynomial.aeval (Fin.snoc gc (normFun (Φ p)))) =
          Φ.toAlgHom.comp (MvPolynomial.aeval (Fin.snoc g p)) := by
      apply MvPolynomial.algHom_ext
      intro k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [normFun_self]
      · simp [gc]
    have hval := AlgHom.congr_fun heq1 q
    change ((Subalgebra.center K (PolyFun K K n)).val.comp
      (MvPolynomial.aeval (Fin.snoc gc (normFun (Φ p))))) q ∈ J
    rw [hval]
    exact (hmemJ _).mpr (by simpa [Φ] using hmem)

end CommutativeSpecialization

/-! ### Finite Fields and Wedderburn's Little Theorem Remark -/

section FiniteFieldRemark

/-- **Wedderburn's Little Theorem specialization.** Over a finite field `K`, any finite-dimensional
central division `K`-algebra `D` is `K`-algebra isomorphic to `K` itself. -/
theorem nonempty_algEquiv_self_of_finite (K D : Type*) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Finite K] :
    Nonempty (D ≃ₐ[K] K) := by
  have : Finite D := Module.finite_of_finite K
  let _ : Field D := littleWedderburn D
  have hcent : Subalgebra.center K D = ⊤ := eq_top_iff.mpr fun d _ ↦
    Subalgebra.mem_center_iff.mpr fun x ↦ mul_comm x d
  have htop : (⊤ : Subalgebra K D) ≤ ⊥ := hcent ▸ Algebra.IsCentral.out
  have hsurj : Function.Surjective (Algebra.ofId K D) := fun d ↦
    Algebra.mem_bot.mp (htop (by trivial : d ∈ (⊤ : Subalgebra K D)))
  have hinj : Function.Injective (Algebra.ofId K D) := RingHom.injective (algebraMap K D)
  exact ⟨(AlgEquiv.ofBijective (Algebra.ofId K D) ⟨hinj, hsurj⟩).symm⟩

/-- Over a finite field `K`, every finite-dimensional central division `K`-algebra `D` has degree
`1`. -/
theorem deg_eq_one_of_finite (K D : Type*) [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] [Finite K] :
    TauCeti.Algebra.deg K D = 1 := by
  obtain ⟨e⟩ := nonempty_algEquiv_self_of_finite K D
  rw [TauCeti.Algebra.deg_eq_of_algEquiv e, TauCeti.Algebra.deg_self]

/-- **Necessity of infinite `K` for faithful polynomial representation.** Over `ZMod 2`, the
evaluation homomorphism `coordEvalAlgHom` fails to be injective (`X (0, ()) ^ 2 - X (0, ()) ⊗ₜ 1`
lies in its kernel). -/
theorem not_injective_coordEvalAlgHom_zmod_two :
    ¬ Function.Injective (coordEvalAlgHom (K := ZMod 2) (D := ZMod 2) (n := 1)
      (Module.Basis.singleton Unit (ZMod 2))) := by
  let b := Module.Basis.singleton Unit (ZMod 2)
  let p : MvPolynomial (Fin 1 × Unit) (ZMod 2) :=
    MvPolynomial.X (0, ()) ^ 2 - MvPolynomial.X (0, ())
  let z : MvPolynomial (Fin 1 × Unit) (ZMod 2) ⊗[ZMod 2] ZMod 2 := p ⊗ₜ[ZMod 2] 1
  intro hinj
  have hker : coordEvalAlgHom (K := ZMod 2) (D := ZMod 2) (n := 1) b z = 0 := by
    apply Subtype.ext
    ext x
    rw [coordEvalAlgHom_tmul]
    simp only [p, map_sub, map_pow, MvPolynomial.eval_X, smul_eq_mul, mul_one,
      ZeroMemClass.coe_zero, Pi.zero_apply]
    have h2 : ∀ a : ZMod 2, a ^ 2 - a = 0 := by decide
    exact h2 _
  have hz0 : z = 0 := hinj (hker.trans (map_zero _).symm)
  have hp0 : p = 0 := by
    have hrid := congrArg
      (TensorProduct.rid (ZMod 2) (MvPolynomial (Fin 1 × Unit) (ZMod 2))) hz0
    simpa [z] using hrid
  have hcoeff := congrArg
    (fun f : MvPolynomial (Fin 1 × Unit) (ZMod 2) ↦ f.coeff (Finsupp.single (0, ()) 2)) hp0
  have h1 : (p : MvPolynomial (Fin 1 × Unit) (ZMod 2)).coeff (Finsupp.single (0, ()) 2) = 1 := by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X]
    have hne : Finsupp.single ((0 : Fin 1), ()) 1 ≠ Finsupp.single ((0 : Fin 1), ()) 2 := by
      intro h
      have h0 := DFunLike.congr_fun h (0, ())
      simp at h0
    simp [hne]
  rw [h1] at hcoeff
  have h0 : ((0 : MvPolynomial (Fin 1 × Unit) (ZMod 2)).coeff (Finsupp.single (0, ()) 2)) = 0 := by
    simp
  rw [h0] at hcoeff
  exact one_ne_zero hcoeff

end FiniteFieldRemark

/-! ### Laksov's Remark: Anisotropic vs. Quasi-Anisotropic Radical -/

section LaksovAnisotropicRemark

/-- Variant of Laksov's $K$-radical replacing `MvPolynomial.IsQuasiAnisotropic` by
`MvPolynomial.IsAnisotropic`. -/
def anisotropicKRadicalSet {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    Set (MvPolynomial σ K) :=
  {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
    p.IsHomogeneous d ∧ p.IsAnisotropic ∧ MvPolynomial.aeval (Fin.snoc g f) p ∈ I}

/-- Definitional formula for `anisotropicKRadicalSet`. -/
theorem anisotropicKRadicalSet_def {K σ : Type*} [Field K] (I : Ideal (MvPolynomial σ K)) :
    anisotropicKRadicalSet I =
      {f | ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        p.IsHomogeneous d ∧ p.IsAnisotropic ∧ MvPolynomial.aeval (Fin.snoc g f) p ∈ I} :=
  rfl

/-- Membership characterization for `anisotropicKRadicalSet`. -/
@[simp, grind =]
theorem mem_anisotropicKRadicalSet_iff {K σ : Type*} [Field K]
    {I : Ideal (MvPolynomial σ K)} {f : MvPolynomial σ K} :
    f ∈ anisotropicKRadicalSet I ↔
      ∃ (m : ℕ) (p : MvPolynomial (Fin (m + 1)) K) (d : ℕ) (g : Fin m → MvPolynomial σ K),
        p.IsHomogeneous d ∧ p.IsAnisotropic ∧ MvPolynomial.aeval (Fin.snoc g f) p ∈ I :=
  Iff.rfl

/-- Every element of `anisotropicKRadicalSet I` belongs to `MvPolynomial.kRadicalSet I`. -/
theorem anisotropicKRadicalSet_subset_kRadicalSet {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) :
    anisotropicKRadicalSet I ⊆ MvPolynomial.kRadicalSet I :=
  fun _ ⟨m, p, d, g, hhom, ha, hmem⟩ ↦ ⟨m, p, d, g, hhom, ha.isQuasiAnisotropic, hmem⟩

private lemma X_one_dvd_sub_aeval_zero (q : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.X 1 ∣
      q - MvPolynomial.aeval ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) ℝ)] q := by
  induction q using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb =>
    rw [map_add]
    exact (show a + b - (MvPolynomial.aeval ![MvPolynomial.X 0, 0] a +
      MvPolynomial.aeval ![MvPolynomial.X 0, 0] b) =
      (a - MvPolynomial.aeval ![MvPolynomial.X 0, 0] a) +
        (b - MvPolynomial.aeval ![MvPolynomial.X 0, 0] b) by ring) ▸ dvd_add ha hb
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X]
    fin_cases i
    · change MvPolynomial.X 1 ∣
        p * MvPolynomial.X 0 - MvPolynomial.aeval ![MvPolynomial.X 0, 0] p * MvPolynomial.X 0
      rw [← sub_mul]
      exact dvd_mul_of_dvd_left hp _
    · change MvPolynomial.X 1 ∣
        p * MvPolynomial.X 1 - MvPolynomial.aeval ![MvPolynomial.X 0, 0] p * 0
      rw [mul_zero, sub_zero]
      exact dvd_mul_left _ _

private lemma exists_X_one_mul_of_eval_zero {q : MvPolynomial (Fin 2) ℝ}
    (hq : ∀ a : ℝ, MvPolynomial.eval ![a, 0] q = 0) :
    ∃ h : MvPolynomial (Fin 2) ℝ, q = MvPolynomial.X 1 * h := by
  have hdiv := X_one_dvd_sub_aeval_zero q
  let q₀ : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 0] q
  have hq₀ : q₀ = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (s := Set.univ) (fun a _ ↦ ?_) Set.infinite_univ
    change Polynomial.eval a q₀ = 0
    have hcomp :
        (Polynomial.evalRingHom a).comp (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0]) =
          MvPolynomial.eval ![a, 0] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        fin_cases i <;> simp
    have hev := RingHom.congr_fun hcomp q
    change Polynomial.eval a q₀ = MvPolynomial.eval ![a, 0] q at hev
    rw [hev]
    exact hq a
  have haeval0 : MvPolynomial.aeval ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) ℝ)] q = 0 := by
    have hpoly :
        (MvPolynomial.aeval ![MvPolynomial.X 0, (0 : MvPolynomial (Fin 2) ℝ)]).toRingHom =
          (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)).toRingHom.comp
            (MvPolynomial.eval₂Hom (Polynomial.C : ℝ →+* Polynomial ℝ) ![Polynomial.X, 0]) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro i
        fin_cases i <;> simp
    have hev := RingHom.congr_fun hpoly q
    change MvPolynomial.aeval ![MvPolynomial.X 0, 0] q =
      Polynomial.aeval (MvPolynomial.X 0) q₀ at hev
    rw [hev, hq₀, map_zero]
  rw [haeval0, sub_zero] at hdiv
  exact hdiv

private lemma aeval_smul_of_isHomogeneous {R σ S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {d : ℕ} {p : MvPolynomial σ R} (hp : p.IsHomogeneous d) (s : S) (u : σ → S) :
    MvPolynomial.aeval (fun i ↦ s * u i) p = s ^ d * MvPolynomial.aeval u p := by
  classical
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have hmem := hp (MvPolynomial.mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using hmem
  calc algebraMap R S (p.coeff m) * ∏ i ∈ m.support, (s * u i) ^ m i
      = algebraMap R S (p.coeff m) * ((∏ i ∈ m.support, s ^ m i) * ∏ i ∈ m.support, u i ^ m i) := by
        simp_rw [mul_pow, Finset.prod_mul_distrib]
    _ = algebraMap R S (p.coeff m) * (s ^ (∑ i ∈ m.support, m i) * ∏ i ∈ m.support, u i ^ m i) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ = s ^ d * (algebraMap R S (p.coeff m) * ∏ i ∈ m.support, u i ^ m i) := by
        rw [hdeg]; ring

/-- **Laksov's counterexample showing `anisotropicKRadicalSet I` can be strictly smaller than
`vanishingIdeal ℝ (zeroLocus ℝ I)`.** Over `ℝ` with `I = Ideal.span {X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4}`,
`X 1 ∈ vanishingIdeal ℝ (zeroLocus ℝ I)` (indeed `X 1 ∈ MvPolynomial.kRadical I`), yet
`X 1 ∉ anisotropicKRadicalSet I`. -/
theorem anisotropicKRadicalSet_ne_vanishingIdeal_zeroLocus_real :
    let I : Ideal (MvPolynomial (Fin 2) ℝ) :=
      Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 4}
    (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
        MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ I) ∧
      (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∉ anisotropicKRadicalSet I ∧
      anisotropicKRadicalSet I ≠
        (MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ I) :
          Set (MvPolynomial (Fin 2) ℝ)) := by
  let I : Ideal (MvPolynomial (Fin 2) ℝ) :=
    Ideal.span {MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 4}
  have hvan : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∈
      MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ I) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro a ha
    have h0 := ha _ (Ideal.subset_span (Set.mem_singleton _))
    simp only [map_add, map_mul, map_pow, MvPolynomial.aeval_X] at h0 ⊢
    have hnn1 : 0 ≤ a 0 ^ 2 * a 1 ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hnn2 : 0 ≤ a 1 ^ 4 := by positivity
    have h4 : a 1 ^ 4 = 0 := by linarith
    exact (pow_eq_zero_iff (by norm_num : 4 ≠ 0)).mp h4
  have hnot : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ) ∉ anisotropicKRadicalSet I := by
    rintro ⟨m, p, d, g, hhom, hp, hmem⟩
    have hg0 : ∀ (i : Fin m) (a : ℝ), MvPolynomial.eval ![a, 0] (g i) = 0 := by
      intro i a
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      have h0 : MvPolynomial.eval ![a, 0] (MvPolynomial.aeval (Fin.snoc g (MvPolynomial.X 1)) p) =
          0 := by
        rw [hq, map_mul]
        simp
      have hev :
          MvPolynomial.eval (Fin.snoc (fun j ↦ MvPolynomial.eval ![a, 0] (g j)) 0) p = 0 := by
        have hcomp :
            (MvPolynomial.eval ![a, 0]).comp
                (MvPolynomial.aeval
                  (Fin.snoc g (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ))).toRingHom =
              MvPolynomial.eval (Fin.snoc (fun j ↦ MvPolynomial.eval ![a, 0] (g j)) 0) := by
          apply MvPolynomial.ringHom_ext
          · intro c
            simp
          · intro k
            refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp
        exact (RingHom.congr_fun hcomp p).symm.trans h0
      have hall := hp.eq_zero_of_eval_eq_zero hev
      simpa using congrFun hall (Fin.castSucc i)
    have hfactor : ∀ i : Fin m, ∃ h : MvPolynomial (Fin 2) ℝ, g i = MvPolynomial.X 1 * h :=
      fun i ↦ exists_X_one_mul_of_eval_zero (hg0 i)
    choose h hh using hfactor
    let h' : Fin m → MvPolynomial (Fin 2) ℝ := h
    let u : Fin (m + 1) → MvPolynomial (Fin 2) ℝ := Fin.snoc h' (1 : MvPolynomial (Fin 2) ℝ)
    have harg :
        (Fin.snoc g (MvPolynomial.X 1) : Fin (m + 1) → MvPolynomial (Fin 2) ℝ) =
          fun k : Fin (m + 1) ↦ MvPolynomial.X 1 * u k := by
      funext k
      refine Fin.lastCases ?_ (fun i ↦ ?_) k
      · simp [u]
      · simp [u, h', hh i]
    have haeval_eq :
        MvPolynomial.aeval (Fin.snoc g (MvPolynomial.X 1)) p =
          MvPolynomial.X 1 ^ d * MvPolynomial.aeval u p := by
      rw [harg]
      exact aeval_smul_of_isHomogeneous hhom (MvPolynomial.X 1) u
    let Φ : MvPolynomial (Fin 2) ℝ →+* Polynomial ℂ :=
      MvPolynomial.eval₂Hom (Polynomial.C.comp (algebraMap ℝ ℂ))
        ![Polynomial.X, Complex.I • Polynomial.X]
    have hgen : Φ (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 1 ^ 4) = 0 := by
      simp only [Φ, map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Algebra.smul_def]
      have hsq : (algebraMap ℂ (Polynomial ℂ) Complex.I * Polynomial.X) ^ 2 =
          -Polynomial.X ^ 2 := by
        rw [mul_pow, ← map_pow, Complex.I_sq, map_neg, map_one, neg_one_mul]
      have hfour : (algebraMap ℂ (Polynomial ℂ) Complex.I * Polynomial.X) ^ 4 =
          Polynomial.X ^ 4 := by
        rw [mul_pow, ← map_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq, neg_one_sq,
          map_one, one_mul]
      rw [hsq, hfour]
      ring
    have hΦ_mem : Φ (MvPolynomial.aeval (Fin.snoc g (MvPolynomial.X 1)) p) = 0 := by
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
      rw [hq, map_mul, hgen, zero_mul]
    rw [haeval_eq, map_mul, map_pow] at hΦ_mem
    have hX1 : Φ (MvPolynomial.X 1) ≠ 0 := by
      simp only [Φ, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Algebra.smul_def]
      exact mul_ne_zero (by simp [Complex.I_ne_zero]) Polynomial.X_ne_zero
    have hΦ_p : Φ (MvPolynomial.aeval u p) = 0 :=
      (mul_eq_zero.mp hΦ_mem).resolve_left (pow_ne_zero d hX1)
    have hcomp0 :
        (Polynomial.evalRingHom (0 : ℂ)).comp Φ =
          (algebraMap ℝ ℂ).comp (MvPolynomial.eval ![0, 0]) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [Φ]
      · intro i
        fin_cases i <;> simp [Φ]
    have hev0_ℂ :
        algebraMap ℝ ℂ (MvPolynomial.eval ![0, 0] (MvPolynomial.aeval u p)) = 0 := by
      have hcomp0_ev := RingHom.congr_fun hcomp0 (MvPolynomial.aeval u p)
      simp only [RingHom.comp_apply, hΦ_p, map_zero] at hcomp0_ev
      exact hcomp0_ev.symm
    have hev0 : MvPolynomial.eval ![0, 0] (MvPolynomial.aeval u p) = 0 :=
      RingHom.injective (algebraMap ℝ ℂ) (by simpa using hev0_ℂ)
    have hcomp_p :
        (MvPolynomial.eval (![0, 0] : Fin 2 → ℝ)).comp (MvPolynomial.aeval u).toRingHom =
          MvPolynomial.eval (Fin.snoc (fun i ↦ MvPolynomial.eval ![0, 0] (h' i)) 1) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp
      · intro k
        refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [u]
    have hp0 : MvPolynomial.eval (Fin.snoc (fun i ↦ MvPolynomial.eval ![0, 0] (h' i)) 1) p = 0 :=
      (RingHom.congr_fun hcomp_p p).symm.trans hev0
    have hlast := congrFun (hp.eq_zero_of_eval_eq_zero hp0) (Fin.last m)
    simp at hlast
  exact ⟨hvan, hnot, fun heq ↦ hnot (heq.symm ▸ hvan)⟩

end LaksovAnisotropicRemark

/-! ### Non-Degenerate `n = 2` Intended-Domain Joint Witnesses -/

section IntendedDomainWitnesses

private lemma two_ne_zero_of_isCentral_quaternion (K : Type*) [Field K]
    [Algebra.IsCentral K ℍ[K]] : (2 : K) ≠ 0 := by
  intro h2
  have hmem : (⟨0, 1, 0, 0⟩ : ℍ[K]) ∈ Subalgebra.center K ℍ[K] :=
    TauCeti.Quaternion.mem_center_iff.mpr (by simp [h2])
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hmem)
  have h1 := congrArg QuaternionAlgebra.imI hc
  simp at h1

private lemma reducedNormPoly_quat_basisOneIJK (K : Type*) [Field K]
    [Algebra.IsCentral K ℍ[K]] [IsSimpleRing ℍ[K]] :
    Algebra.reducedNormPoly K (QuaternionAlgebra.basisOneIJK (-1 : K) 0 (-1)) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 +
        MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 := by
  classical
  let F := AlgebraicClosure K
  have h2K : (2 : K) ≠ 0 := two_ne_zero_of_isCentral_quaternion K
  have h2F : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero (algebraMap K F)).mpr h2K
  let _ : Invertible (2 : F) := invertibleOfNonzero h2F
  have hdeg : (Polynomial.X ^ 2 + Polynomial.C (1 : F)).degree ≠ 0 := by
    rw [Polynomial.degree_X_pow_add_C (by decide : 0 < 2) (1 : F)]
    decide
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C (1 : F)) hdeg
  have ha2 : a ^ 2 = -1 := by
    rw [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at ha
    exact eq_neg_iff_add_eq_zero.mpr ha
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0)] at ha2
    exact one_ne_zero (neg_eq_zero.mp ha2.symm)
  let au : Fˣ := Units.mk0 a ha0
  let bu : Fˣ := -1
  have hcast : (-1 : F) = (au : F) ^ 2 := by simp [au, ha2]
  have heq_neg1 : algebraMap K F (-1 : K) = (-1 : F) := by simp
  let e1 : F ⊗[K] ℍ[K] ≃ₐ[F] ℍ[F, (-1 : F), (-1 : F)] :=
    (TauCeti.QuaternionAlgebra.baseChangeTwoParams K F (-1 : K) (-1 : K)).trans
      ((AlgEquiv.cast (A := fun t ↦ ℍ[F, t, algebraMap K F (-1)]) heq_neg1).trans
        (AlgEquiv.cast (A := fun t ↦ ℍ[F, -1, t]) heq_neg1))
  let e2 : ℍ[F, (-1 : F), (-1 : F)] ≃ₐ[F] ℍ[F, (au : F) ^ 2, (bu : F)] :=
    AlgEquiv.cast (A := fun t ↦ ℍ[F, t, (bu : F)]) hcast
  let Ψ : F ⊗[K] ℍ[K] ≃ₐ[F] Matrix (Fin 2) (Fin 2) F :=
    e1.trans (e2.trans (TauCeti.QuaternionAlgebra.firstSquareEquivMatrix au bu))
  let b := QuaternionAlgebra.basisOneIJK (-1 : K) 0 (-1)
  refine Algebra.reducedNormPoly_eq_of_map_eq_det K Ψ b ?_
  have hcast_apply : ∀ {c₁ c₂ d₁ d₂ : F} (h₁ : c₁ = c₂) (h₂ : d₁ = d₂) (q : ℍ[F, c₁, d₁]),
      ((AlgEquiv.cast (R := F) (A := fun t ↦ ℍ[F, c₂, t]) h₂
        (AlgEquiv.cast (R := F) (A := fun t ↦ ℍ[F, t, d₁]) h₁ q) : ℍ[F, c₂, d₂])) =
        ⟨q.re, q.imI, q.imJ, q.imK⟩ := by
    rintro c₁ _ d₁ _ rfl rfl q; rfl
  have hcast_one : ∀ {c₁ c₂ d : F} (h : c₁ = c₂) (q : ℍ[F, c₁, d]),
      (AlgEquiv.cast (R := F) (A := fun t ↦ ℍ[F, t, d]) h q : ℍ[F, c₂, d]) =
        ⟨q.re, q.imI, q.imJ, q.imK⟩ := by
    rintro c₁ _ d rfl q; rfl
  have hΨ_tmul : ∀ q : ℍ[K], Ψ (1 ⊗ₜ q) =
      Matrix.of fun r s : Fin 2 ↦
        if r = 0 then
          if s = 0 then algebraMap K F q.re + a * algebraMap K F q.imI
          else -(algebraMap K F q.imJ) - a * algebraMap K F q.imK
        else
          if s = 0 then algebraMap K F q.imJ - a * algebraMap K F q.imK
          else algebraMap K F q.re - a * algebraMap K F q.imI := fun q ↦ by
    simp only [Ψ, AlgEquiv.trans_apply, e1, TauCeti.QuaternionAlgebra.baseChangeTwoParams_tmul,
      one_smul]
    rw [hcast_apply]
    dsimp only [e2]
    rw [hcast_one, TauCeti.QuaternionAlgebra.firstSquareEquivMatrix_apply]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [au, bu, sub_eq_add_neg, mul_comm, neg_mul]
  have hb0 : b 0 = 1 := by
    apply b.repr.injective; ext k
    rw [b.repr_self, QuaternionAlgebra.coe_basisOneIJK_repr]; fin_cases k <;> simp
  have hb1 : b 1 = ⟨0, 1, 0, 0⟩ := by
    apply b.repr.injective; ext k
    rw [b.repr_self, QuaternionAlgebra.coe_basisOneIJK_repr]; fin_cases k <;> simp
  have hb2 : b 2 = ⟨0, 0, 1, 0⟩ := by
    apply b.repr.injective; ext k
    rw [b.repr_self, QuaternionAlgebra.coe_basisOneIJK_repr]; fin_cases k <;> simp
  have hb3 : b 3 = ⟨0, 0, 0, 1⟩ := by
    apply b.repr.injective; ext k
    rw [b.repr_self, QuaternionAlgebra.coe_basisOneIJK_repr]; fin_cases k <;> simp
  rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3, hΨ_tmul, hΨ_tmul, hΨ_tmul, hΨ_tmul,
    Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul,
    Fin.isValue, ite_true, (by decide : (1 : Fin 2) ≠ 0), ite_false,
    QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one, QuaternionAlgebra.imJ_one,
    QuaternionAlgebra.imK_one, map_zero, map_one, map_add, map_sub, map_neg, map_pow,
    MvPolynomial.map_X, mul_zero, mul_one, add_zero, zero_add, sub_zero, neg_zero]
  have ha2M : (MvPolynomial.C a : MvPolynomial (Fin 4) F) ^ 2 = -1 := by
    rw [← map_pow, ha2, map_neg, map_one]
  linear_combination (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 3 ^ 2) * ha2M

private lemma quat_witness_zeroLocus_and_van {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] :
    let f₀ : PolyFun K ℍ[K] 2 := PolyFun.proj 0
    let f₁ : PolyFun K ℍ[K] 2 := PolyFun.proj 1
    let J : TwoSidedIdeal (PolyFun K ℍ[K] 2) :=
      TwoSidedIdeal.span {(normFun f₀ : PolyFun K ℍ[K] 2) - 2, f₁ ^ 2}
    (![(⟨1, 1, 0, 0⟩ : ℍ[K]), (0 : ℍ[K])] ∈ zeroLocusD J) ∧
      (f₁ ∈ vanishingIdealD (zeroLocusD J)) := by
  let f₀ : PolyFun K ℍ[K] 2 := PolyFun.proj 0
  let f₁ : PolyFun K ℍ[K] 2 := PolyFun.proj 1
  let J : TwoSidedIdeal (PolyFun K ℍ[K] 2) :=
    TwoSidedIdeal.span {(normFun f₀ : PolyFun K ℍ[K] 2) - 2, f₁ ^ 2}
  have hz : (![(⟨1, 1, 0, 0⟩ : ℍ[K]), (0 : ℍ[K])] ∈ zeroLocusD J) := by
    rw [mem_zeroLocusD_iff]
    let a : Fin 2 → ℍ[K] := ![⟨1, 1, 0, 0⟩, 0]
    have hle : J ≤ vanishingIdealD {a} := by
      rw [TwoSidedIdeal.span_le]
      rintro g (rfl | rfl)
      · rw [SetLike.mem_coe, mem_vanishingIdealD_iff]
        rintro _ rfl
        change ((normFun f₀ : PolyFun K ℍ[K] 2) : (Fin 2 → ℍ[K]) → ℍ[K]) a -
          (2 : PolyFun K ℍ[K] 2).1 a = 0
        rw [normFun_apply, TauCeti.Algebra.reducedNorm_quaternionAlgebra,
          QuaternionAlgebra.normForm_apply_coordinates]
        have ha0 : f₀.1 a = ⟨1, 1, 0, 0⟩ := rfl
        rw [ha0]
        change algebraMap K ℍ[K] (1 ^ 2 + 0 * 1 * 1 - (-1) * 1 ^ 2 - (-1) * 0 ^ 2 -
          0 * (-1) * 0 * 0 + (-1) * (-1) * 0 ^ 2) - 2 = 0
        have hval2 : (1 ^ 2 + 0 * 1 * 1 - (-1) * 1 ^ 2 - (-1) * 0 ^ 2 -
            0 * (-1) * 0 * 0 + (-1) * (-1) * 0 ^ 2 : K) = 2 := by ring
        rw [hval2, map_ofNat, sub_self]
      · rw [SetLike.mem_coe, mem_vanishingIdealD_iff]
        rintro _ rfl
        change (f₁.1 a) ^ 2 = 0
        change (0 : ℍ[K]) ^ 2 = 0
        norm_num
    intro g hg
    exact (mem_vanishingIdealD_iff.mp (hle hg)) a rfl
  have hvan : f₁ ∈ vanishingIdealD (zeroLocusD J) := by
    rw [mem_vanishingIdealD_iff]
    intro x hx
    have hsq : (f₁ ^ 2).1 x = 0 := hx _ (TwoSidedIdeal.subset_span (by simp))
    change f₁.1 x ^ 2 = 0 at hsq
    exact eq_zero_of_pow_eq_zero hsq
  exact ⟨hz, hvan⟩

private lemma quat_witness_proj_one_not_mem {K : Type*} [Field K] [Infinite K]
    [Algebra.IsCentral K ℍ[K]] [IsSimpleRing ℍ[K]] :
    let f₀ : PolyFun K ℍ[K] 2 := PolyFun.proj 0
    let f₁ : PolyFun K ℍ[K] 2 := PolyFun.proj 1
    let J : TwoSidedIdeal (PolyFun K ℍ[K] 2) :=
      TwoSidedIdeal.span {(normFun f₀ : PolyFun K ℍ[K] 2) - 2, f₁ ^ 2}
    f₁ ∉ J := by
  intro f₀ f₁ J hf1J
  let b := QuaternionAlgebra.basisOneIJK (-1 : K) 0 (-1)
  let I₀ : Ideal (Polynomial K) := Ideal.span {Polynomial.X ^ 2}
  let Q := Polynomial K ⧸ I₀
  let mkQ : Polynomial K →ₐ[K] Q := Ideal.Quotient.mkₐ K I₀
  let val : Fin 2 × Fin 4 → Q := fun
    | (0, 0) => 1
    | (0, 1) => 1
    | (0, 2) => 0
    | (0, 3) => 0
    | (1, 0) => mkQ Polynomial.X
    | (1, 1) => 0
    | (1, 2) => 0
    | (1, 3) => 0
  let Ψ : PolyFun K ℍ[K] 2 →ₐ[K] Q ⊗[K] ℍ[K] :=
    (Algebra.TensorProduct.map (MvPolynomial.aeval val) (AlgHom.id K ℍ[K])).comp
      (polyFunAlgEquivTensor (n := 2) b).symm.toAlgHom
  have hcoord_proj : ∀ (k₀ : Fin 2) (k : Fin 4),
      coordPoly b (PolyFun.proj k₀) k = MvPolynomial.X (k₀, k) := fun k₀ k ↦ by
    apply coordPoly_eq_of_eq_sum (n := 2) b
    apply Subtype.ext
    funext x
    change (PolyFun.evalAlgHom x) (PolyFun.proj k₀ : PolyFun K ℍ[K] 2) =
      (PolyFun.evalAlgHom x) (∑ j : Fin 4,
        (centralPolyAlgHom (K := K) (n := 2) b (MvPolynomial.X (k₀, j)) : PolyFun K ℍ[K] 2) *
          PolyFun.const (b j))
    rw [map_sum, PolyFun.evalAlgHom_apply]
    conv_lhs =>
      rw [show (PolyFun.proj k₀ : PolyFun K ℍ[K] 2).1 x = x k₀ from rfl, ← b.sum_repr (x k₀)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PolyFun.evalAlgHom_apply]
    change b.repr (x k₀) j • b j =
      ((centralPolyAlgHom (n := 2) b (MvPolynomial.X (k₀, j)) : PolyFun K ℍ[K] 2).1 x) *
        (PolyFun.const (b j)).1 x
    rw [centralPolyAlgHom_apply, MvPolynomial.eval_X, coordEquiv_apply, PolyFun.const_apply,
      Algebra.smul_def]
  have hb0 : b 0 = (1 : ℍ[K]) := by
    apply b.repr.injective
    ext i
    rw [b.repr_self, QuaternionAlgebra.coe_basisOneIJK_repr]
    fin_cases i <;> simp
  have hΨ_proj1 : Ψ f₁ = mkQ Polynomial.X ⊗ₜ[K] (1 : ℍ[K]) := by
    have hsymm : (polyFunAlgEquivTensor (n := 2) b).symm f₁ =
        MvPolynomial.X (1, 0) ⊗ₜ[K] b 0 + MvPolynomial.X (1, 1) ⊗ₜ[K] b 1 +
          MvPolynomial.X (1, 2) ⊗ₜ[K] b 2 + MvPolynomial.X (1, 3) ⊗ₜ[K] b 3 := by
      rw [polyFunAlgEquivTensor_symm_eq_sum]
      simp_rw [f₁, hcoord_proj 1]
      rw [Fin.sum_univ_four]
    change Ψ f₁ = _
    simp only [Ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm, map_add,
      Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, AlgHom.id_apply, val]
    rw [TensorProduct.zero_tmul, TensorProduct.zero_tmul, TensorProduct.zero_tmul,
      add_zero, add_zero, add_zero, hb0]
  have hΨ_norm0 : Ψ (normFun f₀ : PolyFun K ℍ[K] 2) = (2 : Q ⊗[K] ℍ[K]) := by
    have hsymm_norm : (polyFunAlgEquivTensor (n := 2) b).symm (normFun f₀ : PolyFun K ℍ[K] 2) =
        ((centerPolyFunAlgEquiv (n := 2) b).symm (normFun f₀)) ⊗ₜ[K] (1 : ℍ[K]) := by
      apply (polyFunAlgEquivTensor (n := 2) b).injective
      rw [AlgEquiv.apply_symm_apply, polyFunAlgEquivTensor_tmul_one, AlgEquiv.apply_symm_apply]
    have hnp : ((centerPolyFunAlgEquiv (n := 2) b).symm (normFun f₀)) =
        MvPolynomial.X (0, 0) ^ 2 + MvPolynomial.X (0, 1) ^ 2 +
          MvPolynomial.X (0, 2) ^ 2 + MvPolynomial.X (0, 3) ^ 2 := by
      rw [centerPolyFunAlgEquiv_symm_normFun, reducedNormPoly_quat_basisOneIJK]
      simp only [f₀, map_add, map_pow, MvPolynomial.aeval_X, hcoord_proj]
    change Ψ (normFun f₀ : PolyFun K ℍ[K] 2) = _
    simp only [Ψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsymm_norm, hnp,
      Algebra.TensorProduct.map_tmul, map_add, map_pow, MvPolynomial.aeval_X, AlgHom.id_apply,
      val, one_pow, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [TensorProduct.add_tmul, ← Algebra.TensorProduct.one_def, one_add_one_eq_two]
  have hJ_le : J ≤ TwoSidedIdeal.ker Ψ.toRingHom := by
    rw [TwoSidedIdeal.span_le]
    rintro g (rfl | rfl)
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      change Ψ ((normFun f₀ : PolyFun K ℍ[K] 2) - 2) = 0
      rw [map_sub, hΨ_norm0, map_ofNat, sub_self]
    · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
      change Ψ (f₁ ^ 2) = 0
      rw [map_pow, hΨ_proj1, Algebra.TensorProduct.tmul_pow, one_pow, ← map_pow]
      have hX2 : mkQ (Polynomial.X ^ 2) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [hX2, TensorProduct.zero_tmul]
  have hker := (TwoSidedIdeal.mem_ker Ψ.toRingHom).mp (hJ_le hf1J)
  change Ψ f₁ = 0 at hker
  rw [hΨ_proj1] at hker
  let π₀ : Q ⊗[K] ℍ[K] →ₗ[K] Q :=
    (TensorProduct.rid K Q).toLinearMap.comp (LinearMap.lTensor Q (b.coord 0))
  have hmkX0 : mkQ Polynomial.X = 0 := by
    have hcoord0 : b.coord 0 (1 : ℍ[K]) = 1 := by
      change b.repr (1 : ℍ[K]) 0 = 1
      rw [QuaternionAlgebra.coe_basisOneIJK_repr]
      rfl
    have hπ : π₀ (mkQ Polynomial.X ⊗ₜ[K] (1 : ℍ[K])) = mkQ Polynomial.X := by
      change TensorProduct.rid K Q (mkQ Polynomial.X ⊗ₜ[K] b.coord 0 (1 : ℍ[K])) =
        mkQ Polynomial.X
      rw [hcoord0, TensorProduct.rid_tmul, one_smul]
    rw [← hπ, hker, map_zero]
  have hX_mem : Polynomial.X ∈ I₀ := Ideal.Quotient.eq_zero_iff_mem.mp hmkX0
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hX_mem
  have hdeg := congrArg Polynomial.natDegree hr
  rcases eq_or_ne r 0 with rfl | hr0
  · simp at hr
  · rw [Polynomial.natDegree_X, Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hr0,
      Polynomial.natDegree_X_pow] at hdeg
    omega

/-- **Non-degenerate `n = 2` intended-domain witness over `ℍ[ℚ]`.** For `K = ℚ`, `D = ℍ[ℚ]`,
`n = 2`, and the two-sided ideal `J = TwoSidedIdeal.span {normFun (PolyFun.proj 0) - 2,
PolyFun.proj 1 ^ 2}`, all hypotheses of `thm_main_a`, `thm_main_b`, and the central-contraction
$D$-radical characterization hold simultaneously: `zeroLocusD J` is nonempty,
`PolyFun.proj 1 ∈ radD J` and `PolyFun.proj 1 ∈ radD' _ J`, yet `PolyFun.proj 1 ∉ J`, so `J` is
not `ℍ[ℚ]`-radical while `radD J` is `ℍ[ℚ]`-radical. -/
theorem nontrivial_non_dradical_ideal_quat_rat_fin_two :
    let f₀ : PolyFun ℚ ℍ[ℚ] 2 := PolyFun.proj 0
    let f₁ : PolyFun ℚ ℍ[ℚ] 2 := PolyFun.proj 1
    let J : TwoSidedIdeal (PolyFun ℚ ℍ[ℚ] 2) :=
      TwoSidedIdeal.span {(normFun f₀ : PolyFun ℚ ℍ[ℚ] 2) - 2, f₁ ^ 2}
    have hchar : ¬ ringChar ℚ ∣ (TauCeti.Algebra.deg ℚ ℍ[ℚ]).factorial := by
      rw [ringChar.eq_zero, zero_dvd_iff]
      exact (Nat.factorial_pos _).ne'
    (![(⟨1, 1, 0, 0⟩ : ℍ[ℚ]), (0 : ℍ[ℚ])] ∈ zeroLocusD J) ∧
      (f₁ ∈ radD J) ∧
      (f₁ ∈ radD' hchar J) ∧
      (f₁ ∉ J) ∧
      ¬ IsDRadical J ∧
      IsDRadical (radD J) ∧
      ¬ IsKRadicalCenter (centralContraction J) ∧
      IsKRadicalCenter (centralContraction (radD J)) := by
  let f₀ : PolyFun ℚ ℍ[ℚ] 2 := PolyFun.proj 0
  let f₁ : PolyFun ℚ ℍ[ℚ] 2 := PolyFun.proj 1
  let J : TwoSidedIdeal (PolyFun ℚ ℍ[ℚ] 2) :=
    TwoSidedIdeal.span {(normFun f₀ : PolyFun ℚ ℍ[ℚ] 2) - 2, f₁ ^ 2}
  have hchar : ¬ ringChar ℚ ∣ (TauCeti.Algebra.deg ℚ ℍ[ℚ]).factorial := by
    rw [ringChar.eq_zero, zero_dvd_iff]
    exact (Nat.factorial_pos _).ne'
  obtain ⟨hz, hf₁_van⟩ := quat_witness_zeroLocus_and_van (K := ℚ)
  have hf₁_rad : f₁ ∈ radD J := by
    rw [← thm_main_a]
    exact hf₁_van
  have hf₁_rad' : f₁ ∈ radD' hchar J := by
    rw [← thm_main_b hchar J]
    exact hf₁_rad
  have hf₁_not_mem : f₁ ∉ J := quat_witness_proj_one_not_mem (K := ℚ)
  have hnot_rad : ¬ IsDRadical J := by
    intro hJ
    rw [isDRadical_iff] at hJ
    exact hf₁_not_mem (hJ ▸ hf₁_van)
  have hrad : IsDRadical (radD J) := isDRadical_radD J
  refine ⟨hz, hf₁_rad, hf₁_rad', hf₁_not_mem, hnot_rad, hrad, ?_, ?_⟩
  · rwa [← isDRadical_iff_isKRadicalCenter]
  · rwa [← isDRadical_iff_isKRadicalCenter]

/-- **Non-degenerate `n = 2` intended-domain witness over `ℍ[ℝ]` and `radAP`.** For `K = ℝ`,
`D = ℍ[ℝ]`, `n = 2`, and `J = TwoSidedIdeal.span {normFun (PolyFun.proj 0) - 2,
PolyFun.proj 1 ^ 2}`, `zeroLocusD J` is nonempty, `PolyFun.proj 1 ∈ radAP J = radD J`, yet
`PolyFun.proj 1 ∉ J`. -/
theorem nontrivial_non_dradical_ideal_quat_real_fin_two :
    let f₀ : PolyFun ℝ ℍ[ℝ] 2 := PolyFun.proj 0
    let f₁ : PolyFun ℝ ℍ[ℝ] 2 := PolyFun.proj 1
    let J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] 2) :=
      TwoSidedIdeal.span {(normFun f₀ : PolyFun ℝ ℍ[ℝ] 2) - 2, f₁ ^ 2}
    (![(⟨1, 1, 0, 0⟩ : ℍ[ℝ]), (0 : ℍ[ℝ])] ∈ zeroLocusD J) ∧
      (f₁ ∈ radAP J) ∧
      (f₁ ∈ radD J) ∧
      (f₁ ∉ J) := by
  let f₀ : PolyFun ℝ ℍ[ℝ] 2 := PolyFun.proj 0
  let f₁ : PolyFun ℝ ℍ[ℝ] 2 := PolyFun.proj 1
  let J : TwoSidedIdeal (PolyFun ℝ ℍ[ℝ] 2) :=
    TwoSidedIdeal.span {(normFun f₀ : PolyFun ℝ ℍ[ℝ] 2) - 2, f₁ ^ 2}
  obtain ⟨hz, hf₁_van⟩ := quat_witness_zeroLocus_and_van (K := ℝ)
  have hf₁_radAP : f₁ ∈ radAP J := by
    rw [← vanishingIdealD_zeroLocusD_eq_radAP]
    exact hf₁_van
  have hf₁_radD : f₁ ∈ radD J := by
    rw [← radAP_eq_radD]
    exact hf₁_radAP
  exact ⟨hz, hf₁_radAP, hf₁_radD, quat_witness_proj_one_not_mem (K := ℝ)⟩

end IntendedDomainWitnesses

end Papers.arxiv_2108_03306
