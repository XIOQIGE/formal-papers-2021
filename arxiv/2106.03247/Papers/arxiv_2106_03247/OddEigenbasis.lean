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

public import Papers.arxiv_2106_03247.OddCyclotomic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# Orthonormal Eigenbasis and Vandermonde Basis for Odd Prime Cyclic Modules

Eigenbasis `oddEigVec` / `oddEigBasis` and integral-candidate Vandermonde basis `oddIntVec` /
`oddIntBasis` for `oddCyclic p hp_odd θ → ℂ`, establishing linear independence, `mpT`
eigenvectors, and the `vecHMinus A ⊤ (k : ZMod p) 0` expansion used in Lemma 4.5
(`\label{irrodd}`) of Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*
(`arXiv:2106.03247`).
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real

universe u

/-! ## Orthonormal eigenbasis and Vandermonde basis for `oddCyclic p hp_odd θ` -/

section EigenbasisAndBlocks

/-- The distinguished `p`-th root of unity `ζ = e(q(1))` on `oddCyclic p hp_odd θ`. -/
noncomputable def oddZeta {p : ℕ} (hp_odd : Odd p) (θ : ℤ) : ℂ :=
  expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p))

/-- Explicit unfolding of `oddZeta`. -/
theorem oddZeta_def {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    oddZeta hp_odd θ = expCircle ((oddCyclic p hp_odd θ).quadratic (1 : ZMod p)) := rfl

/-- Canonical additive equivalence identifying `ZMod p` with `oddCyclic p hp_odd θ`. -/
def oddZModEquivCarrier {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    ZMod p ≃+ oddCyclic p hp_odd θ :=
  AddEquiv.refl (ZMod p)

/-- Explicit application formula for `oddZModEquivCarrier`. -/
theorem oddZModEquivCarrier_apply {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (x : ZMod p) :
    oddZModEquivCarrier hp_odd θ x = (x : oddCyclic p hp_odd θ) := rfl

private lemma oddCyclic_quadratic_cast {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (k : ℕ) :
    expCircle ((oddCyclic p hp_odd θ).quadratic (oddZModEquivCarrier hp_odd θ (k : ZMod p))) =
      oddZeta hp_odd θ ^ (k ^ 2) :=
  oddCyclic_expCircle_quadratic hp_odd θ k

private lemma oddCyclic_pairing_cast {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (a b : ℕ) :
    expCircle ((oddCyclic p hp_odd θ).toFiniteBilinearModule.pairing
        (oddZModEquivCarrier hp_odd θ (a : ZMod p))
        (oddZModEquivCarrier hp_odd θ (b : ZMod p))) =
      oddZeta hp_odd θ ^ (2 * a * b) :=
  oddCyclic_expCircle_pairing hp_odd θ a b

private lemma oddCyclic_neg_pairing_cast {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (a b : ℕ) :
    expCircle (-(oddCyclic p hp_odd θ).toFiniteBilinearModule.pairing
        (oddZModEquivCarrier hp_odd θ (a : ZMod p))
        (oddZModEquivCarrier hp_odd θ (b : ZMod p))) =
      oddZeta hp_odd θ ^ (-(2 * a * b : ℤ)) :=
  oddCyclic_expCircle_neg_pairing hp_odd θ a b

/-- Even (`Sum.inl`) and odd (`Sum.inr`) orthonormal `weilE`-eigenbasis vectors for
`oddCyclic p hp_odd θ` (`n = (p - 1) / 2`). -/
noncomputable def oddEigVec {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2) → (oddCyclic p hp_odd θ → ℂ)
  | Sum.inl j =>
    vecHSign (oddCyclic p hp_odd θ) ⊥ 1 0 (oddZModEquivCarrier hp_odd θ (j.1 : ZMod p))
  | Sum.inr j =>
    vecHSign (oddCyclic p hp_odd θ) ⊥ (-1) 0
      (oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p))

private lemma natCard_bot_eq_one {A : Type*} [AddCommGroup A] :
    Nat.card (⊥ : AddSubgroup A) = 1 :=
  Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun a b ↦ Subtype.ext (by rw [AddSubgroup.mem_bot.mp a.2, AddSubgroup.mem_bot.mp b.2])⟩,
      ⟨0⟩⟩

private lemma weilInner_sub_left (A : FiniteQuadraticModule.{u}) (f₁ f₂ g : A → ℂ) :
    A.weilInner (f₁ - f₂) g = A.weilInner f₁ g - A.weilInner f₂ g := by
  rw [sub_eq_add_neg, A.weilInner_add_left, A.weilInner_neg_left, ← sub_eq_add_neg]

private lemma weilInner_sub_right (A : FiniteQuadraticModule.{u}) (f g₁ g₂ : A → ℂ) :
    A.weilInner f (g₁ - g₂) = A.weilInner f g₁ - A.weilInner f g₂ := by
  rw [sub_eq_add_neg, A.weilInner_add_right, A.weilInner_neg_right, ← sub_eq_add_neg]

private lemma weilInner_sum_right (A : FiniteQuadraticModule.{u}) {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [A.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using Finset.sum_comm

private lemma two_nsmul_not_mem_bot_of_odd {p : ℕ} (hp_odd : Odd p) {x : ZMod p} (hx : x ≠ 0) :
    2 • x ∉ (⊥ : AddSubgroup (ZMod p)) := by
  intro hm
  rw [AddSubgroup.mem_bot] at hm
  have h2 : x * 2 = 0 := by simpa [two_nsmul, two_mul, mul_comm] using hm
  have hcop : Nat.Coprime 2 p := Nat.coprime_two_left.mpr hp_odd
  have hinv : IsUnit (2 : ZMod p) := (ZMod.isUnit_iff_coprime 2 p).mpr hcop
  exact hx (hinv.mul_left_eq_zero.mp h2)

/-- Formula for `oddEigVec hp_odd θ (Sum.inl 0) = weilE 0`. -/
theorem oddEigVec_inl_zero {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    oddEigVec hp_odd θ (Sum.inl 0) = (oddCyclic p hp_odd θ).weilE 0 := by
  let A := oddCyclic p hp_odd θ
  cases nonempty_fintype (⊥ : AddSubgroup A)
  have hzero : oddZModEquivCarrier hp_odd θ ((0 : Fin ((p - 1) / 2 + 1)).1 : ZMod p) = (0 : A) :=
    by rw [Fin.val_zero, Nat.cast_zero, map_zero]
  have h1 : (2 : ℕ) • (0 : A) ∈ (⊥ : AddSubgroup A) := by rw [smul_zero]; exact zero_mem _
  have h2 : (2 : ℕ) • (0 : A) ∈ A.toFiniteBilinearModule.orthogonalComplement ⊥ := by
    rw [smul_zero]; exact zero_mem _
  rw [oddEigVec, hzero, vecHSign_eq_ite_of_mem _ _ h1 h2]
  simp only [nsmul_zero, FiniteBilinearModule.pairing_zero_left,
    AddChar.map_zero_eq_one, Units.val_one, Int.cast_one, ↓reduceIte]
  rw [vecH_eq_sum, natCard_bot_eq_one]
  simp only [Nat.cast_one, Real.sqrt_one, ofReal_one, inv_one, one_smul]
  rw [Finset.univ_unique, Finset.sum_singleton]
  have hbot0 : ((default : (⊥ : AddSubgroup A)) : A) = 0 :=
    AddSubgroup.mem_bot.mp (default : (⊥ : AddSubgroup A)).2
  rw [hbot0]
  simp [A]

/-- Formula for `oddEigVec hp_odd θ (Sum.inl j.succ)`. -/
theorem oddEigVec_inl_succ {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (j : Fin ((p - 1) / 2)) :
    oddEigVec hp_odd θ (Sum.inl j.succ) =
      (√2 : ℂ)⁻¹ •
        ((oddCyclic p hp_odd θ).weilE (oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p)) +
         (oddCyclic p hp_odd θ).weilE
           (-oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p))) := by
  let A := oddCyclic p hp_odd θ
  have hne : ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hlt : j.1 + 1 < p := by obtain ⟨t, rfl⟩ := hp_odd; have := j.2; omega
    omega
  have hnot : (2 : ℕ) • oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p) ∉
      (⊥ : AddSubgroup A) := fun hm ↦
    two_nsmul_not_mem_bot_of_odd hp_odd hne <| by
      rw [AddSubgroup.mem_bot]
      exact (oddZModEquivCarrier hp_odd θ).injective <| by
        rw [map_nsmul, map_zero]
        exact AddSubgroup.mem_bot.mp hm
  rw [oddEigVec, Fin.val_succ, vecHSign_eq_sum_of_two_nsmul_notMem _ _ hnot,
    finsum_eq_sum_of_fintype, natCard_bot_eq_one, Finset.univ_unique, Finset.sum_singleton]
  have hbot0 : ((default : (⊥ : AddSubgroup A)) : A) = 0 :=
    AddSubgroup.mem_bot.mp (default : (⊥ : AddSubgroup A)).2
  rw [hbot0]
  simp only [FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one, add_zero,
    Units.val_one, Int.cast_one, one_smul, Nat.cast_one, mul_one, one_div]
  rw [smul_add]

/-- Formula for `oddEigVec hp_odd θ (Sum.inr j)`. -/
theorem oddEigVec_inr {p : ℕ} (hp_odd : Odd p) (θ : ℤ) (j : Fin ((p - 1) / 2)) :
    oddEigVec hp_odd θ (Sum.inr j) =
      (√2 : ℂ)⁻¹ •
        ((oddCyclic p hp_odd θ).weilE (oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p)) -
         (oddCyclic p hp_odd θ).weilE
           (-oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p))) := by
  let A := oddCyclic p hp_odd θ
  have hne : ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hle := Nat.le_of_dvd (Nat.succ_pos _) hd
    have hlt : j.1 + 1 < p := by obtain ⟨t, rfl⟩ := hp_odd; have := j.2; omega
    omega
  have hnot : (2 : ℕ) • oddZModEquivCarrier hp_odd θ ((j.1 + 1 : ℕ) : ZMod p) ∉
      (⊥ : AddSubgroup A) := fun hm ↦
    two_nsmul_not_mem_bot_of_odd hp_odd hne <| by
      rw [AddSubgroup.mem_bot]
      exact (oddZModEquivCarrier hp_odd θ).injective <| by
        rw [map_nsmul, map_zero]
        exact AddSubgroup.mem_bot.mp hm
  rw [oddEigVec, vecHSign_eq_sum_of_two_nsmul_notMem _ _ hnot,
    finsum_eq_sum_of_fintype, natCard_bot_eq_one, Finset.univ_unique, Finset.sum_singleton]
  have hbot0 : ((default : (⊥ : AddSubgroup A)) : A) = 0 :=
    AddSubgroup.mem_bot.mp (default : (⊥ : AddSubgroup A)).2
  rw [hbot0]
  simp only [FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one, add_zero,
    Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_smul, ← sub_eq_add_neg,
    Nat.cast_one, mul_one, one_div]
  rw [smul_sub]

private lemma zmod_pos_ne_neg {p : ℕ} (hp_odd : Odd p) {a b : ℕ}
    (ha0 : 0 < a) (hb0 : 0 < b) (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2) :
    ((a : ℕ) : ZMod p) ≠ -((b : ℕ) : ZMod p) := by
  intro heq
  have h0 : ((a + b : ℕ) : ZMod p) = 0 := by push_cast; rw [heq, neg_add_cancel]
  have hd := (ZMod.natCast_eq_zero_iff (a + b) p).mp h0
  have hle := Nat.le_of_dvd (by omega) hd
  obtain ⟨t, rfl⟩ := hp_odd; omega

private lemma zmod_pos_eq_iff {p : ℕ} (hp_odd : Odd p) {a b : ℕ}
    (ha : a ≤ (p - 1) / 2) (hb : b ≤ (p - 1) / 2) :
    ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p) ↔ a = b := by
  constructor
  · intro h
    wlog hle : b ≤ a generalizing a b with aux
    · exact (aux hb ha h.symm (le_of_not_ge hle)).symm
    have hsub : ((a - b : ℕ) : ZMod p) = 0 := by rw [Nat.cast_sub hle, h, sub_self]
    have hd := (ZMod.natCast_eq_zero_iff (a - b) p).mp hsub
    by_cases heq : a = b
    · exact heq
    · have hle' := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm heq))) hd
      obtain ⟨t, rfl⟩ := hp_odd; omega
  · rintro rfl; rfl

/-- Orthonormality of `oddEigVec hp_odd θ` under `A.weilInner`. -/
theorem weilInner_oddEigVec {p : ℕ} (hp_odd : Odd p) (θ : ℤ)
    (x y : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) :
    (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ x) (oddEigVec hp_odd θ y) =
      if x = y then 1 else 0 := by
  classical
  let A := oddCyclic p hp_odd θ
  let e : ZMod p ≃+ A := oddZModEquivCarrier hp_odd θ
  have hsqrt2 : (starRingEnd ℂ (√2 : ℂ)⁻¹) * (√2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, conj_ofReal, ← mul_inv, ← ofReal_mul, Real.mul_self_sqrt (by norm_num),
      ofReal_ofNat]
  have hne_0 : ∀ j : Fin ((p - 1) / 2), e ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := fun j h ↦ by
    have hZ : ((j.1 + 1 : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
      simpa using e.injective (h.trans (map_zero e).symm)
    rw [zmod_pos_eq_iff hp_odd (by omega : j.1 + 1 ≤ (p - 1) / 2) (Nat.zero_le _)] at hZ
    exact Nat.succ_ne_zero j.1 hZ
  have hne_0_neg : ∀ j : Fin ((p - 1) / 2), -e ((j.1 + 1 : ℕ) : ZMod p) ≠ 0 := fun j h ↦
    hne_0 j (neg_eq_zero.mp h)
  rcases x with ix | ix <;> rcases y with iy | iy
  · refine Fin.cases ?_ (fun i' ↦ ?_) ix <;> refine Fin.cases ?_ (fun j' ↦ ?_) iy
    · simp [oddEigVec_inl_zero hp_odd θ]
    · rw [oddEigVec_inl_zero hp_odd θ, oddEigVec_inl_succ hp_odd θ, weilInner_smul_right,
        weilInner_add_right, A.weilInner_weilE, A.weilInner_weilE,
        ite_eq_right (hne_0 j').symm, ite_eq_right (hne_0_neg j').symm, add_zero, mul_zero,
        ite_eq_right (fun h ↦ Fin.succ_ne_zero j' (Sum.inl.inj h).symm)]
    · rw [oddEigVec_inl_succ hp_odd θ, oddEigVec_inl_zero hp_odd θ, weilInner_smul_left,
        weilInner_add_left, A.weilInner_weilE, A.weilInner_weilE,
        ite_eq_right (hne_0 i'), ite_eq_right (hne_0_neg i'), add_zero, mul_zero,
        ite_eq_right (fun h ↦ Fin.succ_ne_zero i' (Sum.inl.inj h))]
    · rw [oddEigVec_inl_succ hp_odd θ, oddEigVec_inl_succ hp_odd θ,
        weilInner_smul_left, weilInner_smul_right, ← mul_assoc, hsqrt2,
        weilInner_add_left, weilInner_add_right, weilInner_add_right,
        A.weilInner_weilE, A.weilInner_weilE, A.weilInner_weilE, A.weilInner_weilE]
      have h12 : e ((i'.1 + 1 : ℕ) : ZMod p) ≠ -e ((j'.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos i'.1) (Nat.succ_pos j'.1) (by omega) (by omega)
          (e.injective (h.trans (map_neg e _)))
      have h21 : -e ((i'.1 + 1 : ℕ) : ZMod p) ≠ e ((j'.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos j'.1) (Nat.succ_pos i'.1) (by omega) (by omega)
          (e.injective (h.symm.trans (map_neg e _)))
      rw [ite_eq_right h12, ite_eq_right h21]
      by_cases hij : i' = j'
      · rw [hij]; simp; norm_num
      · have hne_cast : e ((i'.1 + 1 : ℕ) : ZMod p) ≠ e ((j'.1 + 1 : ℕ) : ZMod p) := fun h ↦ by
          have := (zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp (e.injective h)
          exact hij (Fin.ext (by omega))
        have hne_neg : -e ((i'.1 + 1 : ℕ) : ZMod p) ≠ -e ((j'.1 + 1 : ℕ) : ZMod p) :=
          fun h ↦ hne_cast (neg_inj.mp h)
        rw [ite_eq_right hne_cast, ite_eq_right hne_neg,
          ite_eq_right (by simpa [Fin.succ_inj] using hij)]
        ring
  · refine Fin.cases ?_ (fun i' ↦ ?_) ix
    · rw [oddEigVec_inl_zero hp_odd θ, oddEigVec_inr hp_odd θ, weilInner_smul_right,
        weilInner_sub_right A, A.weilInner_weilE, A.weilInner_weilE,
        ite_eq_right (hne_0 iy).symm, ite_eq_right (hne_0_neg iy).symm, sub_zero, mul_zero,
        ite_eq_right (fun h ↦ by cases h)]
    · rw [oddEigVec_inl_succ hp_odd θ, oddEigVec_inr hp_odd θ, weilInner_smul_left,
        weilInner_smul_right, ← mul_assoc, hsqrt2, weilInner_add_left, weilInner_sub_right A,
        weilInner_sub_right A, A.weilInner_weilE, A.weilInner_weilE, A.weilInner_weilE,
        A.weilInner_weilE]
      have h12 : e ((i'.1 + 1 : ℕ) : ZMod p) ≠ -e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos i'.1) (Nat.succ_pos iy.1) (by omega) (by omega)
          (e.injective (h.trans (map_neg e _)))
      have h21 : -e ((i'.1 + 1 : ℕ) : ZMod p) ≠ e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos iy.1) (Nat.succ_pos i'.1) (by omega) (by omega)
          (e.injective (h.symm.trans (map_neg e _)))
      rw [ite_eq_right h12, ite_eq_right h21]
      by_cases hij : i' = iy
      · rw [hij]; simp
      · have hne_cast : e ((i'.1 + 1 : ℕ) : ZMod p) ≠ e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦ by
          have := (zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp (e.injective h)
          exact hij (Fin.ext (by omega))
        have hne_neg : -e ((i'.1 + 1 : ℕ) : ZMod p) ≠ -e ((iy.1 + 1 : ℕ) : ZMod p) :=
          fun h ↦ hne_cast (neg_inj.mp h)
        dsimp only [e] at hne_cast hne_neg
        rw [ite_eq_right hne_cast, ite_eq_right hne_neg]
        simp
  · rw [← conj_weilInner, ite_eq_right (fun h ↦ by cases h)]
    refine Fin.cases ?_ (fun j' ↦ ?_) iy
    · rw [oddEigVec_inl_zero hp_odd θ, oddEigVec_inr hp_odd θ, weilInner_smul_right,
        weilInner_sub_right A, A.weilInner_weilE, A.weilInner_weilE,
        ite_eq_right (hne_0 ix).symm, ite_eq_right (hne_0_neg ix).symm, sub_zero, mul_zero,
        map_zero]
    · rw [oddEigVec_inl_succ hp_odd θ, oddEigVec_inr hp_odd θ, weilInner_smul_left,
        weilInner_smul_right, ← mul_assoc, hsqrt2, weilInner_add_left, weilInner_sub_right A,
        weilInner_sub_right A, A.weilInner_weilE, A.weilInner_weilE, A.weilInner_weilE,
        A.weilInner_weilE]
      have h12 : e ((j'.1 + 1 : ℕ) : ZMod p) ≠ -e ((ix.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos j'.1) (Nat.succ_pos ix.1) (by omega) (by omega)
          (e.injective (h.trans (map_neg e _)))
      have h21 : -e ((j'.1 + 1 : ℕ) : ZMod p) ≠ e ((ix.1 + 1 : ℕ) : ZMod p) := fun h ↦
        zmod_pos_ne_neg hp_odd (Nat.succ_pos ix.1) (Nat.succ_pos j'.1) (by omega) (by omega)
          (e.injective (h.symm.trans (map_neg e _)))
      rw [ite_eq_right h12, ite_eq_right h21]
      by_cases hij : j' = ix
      · rw [hij]; simp
      · have hne_cast : e ((j'.1 + 1 : ℕ) : ZMod p) ≠ e ((ix.1 + 1 : ℕ) : ZMod p) := fun h ↦ by
          have := (zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp (e.injective h)
          exact hij (Fin.ext (by omega))
        have hne_neg : -e ((j'.1 + 1 : ℕ) : ZMod p) ≠ -e ((ix.1 + 1 : ℕ) : ZMod p) :=
          fun h ↦ hne_cast (neg_inj.mp h)
        dsimp only [e] at hne_cast hne_neg
        rw [ite_eq_right hne_cast, ite_eq_right hne_neg]
        simp
  · rw [oddEigVec_inr hp_odd θ, oddEigVec_inr hp_odd θ, weilInner_smul_left,
      weilInner_smul_right, ← mul_assoc, hsqrt2, weilInner_sub_left A, weilInner_sub_right A,
      weilInner_sub_right A, A.weilInner_weilE, A.weilInner_weilE, A.weilInner_weilE,
      A.weilInner_weilE]
    have h12 : e ((ix.1 + 1 : ℕ) : ZMod p) ≠ -e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦
      zmod_pos_ne_neg hp_odd (Nat.succ_pos ix.1) (Nat.succ_pos iy.1) (by omega) (by omega)
        (e.injective (h.trans (map_neg e _)))
    have h21 : -e ((ix.1 + 1 : ℕ) : ZMod p) ≠ e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦
      zmod_pos_ne_neg hp_odd (Nat.succ_pos iy.1) (Nat.succ_pos ix.1) (by omega) (by omega)
        (e.injective (h.symm.trans (map_neg e _)))
    rw [ite_eq_right h12, ite_eq_right h21]
    by_cases hij : ix = iy
    · rw [hij]; simp; norm_num
    · have hne_cast : e ((ix.1 + 1 : ℕ) : ZMod p) ≠ e ((iy.1 + 1 : ℕ) : ZMod p) := fun h ↦ by
        have := (zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp (e.injective h)
        exact hij (Fin.ext (by omega))
      have hne_neg : -e ((ix.1 + 1 : ℕ) : ZMod p) ≠ -e ((iy.1 + 1 : ℕ) : ZMod p) :=
        fun h ↦ hne_cast (neg_inj.mp h)
      dsimp only [e] at hne_cast hne_neg
      rw [ite_eq_right hne_cast, ite_eq_right hne_neg,
        ite_eq_right (fun h ↦ hij (Sum.inr.inj h))]
      ring

/-- Orthonormal eigenbasis `oddEigBasis` of `oddCyclic p hp_odd θ → ℂ`. -/
noncomputable def oddEigBasis {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    Module.Basis (Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) ℂ (oddCyclic p hp_odd θ → ℂ) :=
  let A := oddCyclic p hp_odd θ
  have hli : LinearIndependent ℂ (oddEigVec hp_odd θ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    have h0 : A.weilInner (oddEigVec hp_odd θ x) (∑ y, c y • oddEigVec hp_odd θ y) = 0 := by
      rw [hc, A.weilInner_zero_right]
    dsimp only [A] at h0
    simp_rw [weilInner_sum_right _, FiniteQuadraticModule.weilInner_smul_right,
      weilInner_oddEigVec hp_odd θ] at h0
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [hy.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)] at h0
    simpa using h0
  have hcard : Fintype.card (Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) =
      Module.finrank ℂ (A → ℂ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, A.finrank_fun_eq_natCard,
      natCard_oddCyclic]
    obtain ⟨t, rfl⟩ := hp_odd; omega
  basisOfLinearIndependentOfCardEqFinrank hli hcard

private lemma oddEigBasis_apply {p : ℕ} (hp_odd : Odd p) (θ : ℤ)
    (x : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) :
    oddEigBasis hp_odd θ x = oddEigVec hp_odd θ x := by
  dsimp only [oddEigBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) x

/-- Every `oddEigVec` is an eigenvector of `weilRep hA mpT` with eigenvalue `ζ ^ (j ^ 2)`. -/
theorem weilRep_mpT_oddEigVec {p : ℕ} (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (x : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) :
    weilRep ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) mpT (oddEigVec hp_odd θ x) =
      (match x with
        | Sum.inl j => oddZeta hp_odd θ ^ (j.1 ^ 2)
        | Sum.inr j => oddZeta hp_odd θ ^ ((j.1 + 1) ^ 2)) • oddEigVec hp_odd θ x := by
  let A := oddCyclic p hp_odd θ
  rcases x with ix | ix
  · refine Fin.cases ?_ (fun j ↦ ?_) ix
    · rw [oddEigVec_inl_zero hp_odd θ, weilRep_weilE_mpT, A.quadratic.map_zero,
        AddChar.map_zero_eq_one]
      dsimp only
      rw [Fin.val_zero, zero_pow (by decide : 2 ≠ 0), pow_zero]
    · rw [oddEigVec_inl_succ hp_odd θ, map_smul, map_add, weilRep_weilE_mpT,
        weilRep_weilE_mpT, QuadraticMap.map_neg, oddCyclic_quadratic_cast hp_odd θ (j.1 + 1),
        ← smul_add, smul_comm (√2 : ℂ)⁻¹]
      dsimp only
      rw [Fin.val_succ]
  · rw [oddEigVec_inr hp_odd θ, map_smul, map_sub, weilRep_weilE_mpT,
      weilRep_weilE_mpT, QuadraticMap.map_neg, oddCyclic_quadratic_cast hp_odd θ (ix.1 + 1),
      ← smul_sub, smul_comm (√2 : ℂ)⁻¹]

private noncomputable def oddZModEquiv {p : ℕ} (hp_odd : Odd p) :
    Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2) ≃ ZMod p :=
  let φ : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2) → ZMod p
    | Sum.inl j => (j.1 : ZMod p)
    | Sum.inr j => -((j.1 + 1 : ℕ) : ZMod p)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    rcases a with ia | ia <;> rcases b with ib | ib
    · exact congrArg Sum.inl (Fin.ext ((zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp hab))
    · dsimp only [φ] at hab
      refine Fin.cases (fun h ↦ ?_) (fun i' h ↦ ?_) ia hab
      · rw [Fin.val_zero, Nat.cast_zero] at h
        have hd := (ZMod.natCast_eq_zero_iff (ib.1 + 1) p).mp (neg_eq_zero.mp h.symm)
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        obtain ⟨t, rfl⟩ := hp_odd; have := ib.2; omega
      · rw [Fin.val_succ] at h
        exact absurd h (zmod_pos_ne_neg hp_odd (Nat.succ_pos i'.1) (Nat.succ_pos ib.1)
          (by omega) (by omega))
    · dsimp only [φ] at hab
      refine Fin.cases (fun h ↦ ?_) (fun j' h ↦ ?_) ib hab
      · rw [Fin.val_zero, Nat.cast_zero] at h
        have hd := (ZMod.natCast_eq_zero_iff (ia.1 + 1) p).mp (neg_eq_zero.mp h)
        have := Nat.le_of_dvd (Nat.succ_pos _) hd
        obtain ⟨t, rfl⟩ := hp_odd; have := ia.2; omega
      · rw [Fin.val_succ] at h
        exact absurd h.symm (zmod_pos_ne_neg hp_odd (Nat.succ_pos j'.1) (Nat.succ_pos ia.1)
          (by omega) (by omega))
    · exact congrArg Sum.inr (Fin.ext (by
        have h := (zmod_pos_eq_iff hp_odd (by omega) (by omega)).mp (neg_inj.mp hab)
        omega))
  have : NeZero p := ⟨hp_odd.pos.ne'⟩
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      obtain ⟨t, rfl⟩ := hp_odd; simp; omega⟩
  Equiv.ofBijective φ hbij

/-- `vecH A ⊤ 0 0` expanded in the even orthonormal vectors `oddEigVec (Sum.inl j)`. -/
theorem vecH_top_zero_eq_sum_oddEigVec {p : ℕ} (hp_odd : Odd p) (θ : ℤ) :
    vecH (oddCyclic p hp_odd θ) ⊤ 0 0 =
      (√(p : ℝ) : ℂ)⁻¹ • oddEigVec hp_odd θ (Sum.inl 0) +
      ∑ j : Fin ((p - 1) / 2),
        ((√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) • oddEigVec hp_odd θ (Sum.inl j.succ) := by
  classical
  let A := oddCyclic p hp_odd θ
  let e : ZMod p ≃+ A := oddZModEquivCarrier hp_odd θ
  cases nonempty_fintype (⊤ : AddSubgroup A)
  have : NeZero p := ⟨hp_odd.pos.ne'⟩
  have hcardT : Nat.card (⊤ : AddSubgroup A) = p := by
    rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, natCard_oddCyclic]
  rw [vecH_eq_sum, hcardT]
  have hsum : (∑ γ : (⊤ : AddSubgroup A), expCircle (A.toFiniteBilinearModule.pairing γ 0) •
        A.weilE (0 + γ)) =
      A.weilE 0 + ∑ j : Fin ((p - 1) / 2),
        (A.weilE (e ((j.1 + 1 : ℕ) : ZMod p)) + A.weilE (-e ((j.1 + 1 : ℕ) : ZMod p))) := by
    simp only [FiniteBilinearModule.pairing_zero_right, AddChar.map_zero_eq_one, one_smul,
      zero_add]
    have htop : (∑ γ : (⊤ : AddSubgroup A), A.weilE (γ : A)) =
        ∑ x : ZMod p, A.weilE (e x) :=
      Fintype.sum_equiv (AddSubgroup.topEquiv.trans e.symm) _ _ fun γ ↦ by simp
    rw [htop, ← (oddZModEquiv hp_odd).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_succ]
    simp only [oddZModEquiv, Equiv.ofBijective_apply, Fin.val_zero, Nat.cast_zero,
      map_zero, Fin.val_succ, map_neg, ← Finset.sum_add_distrib, add_assoc]
  rw [hsum, smul_add, Finset.smul_sum, oddEigVec_inl_zero hp_odd θ]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [oddEigVec_inl_succ hp_odd θ j, smul_smul]
  congr 1
  have hrt2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [mul_right_comm, mul_inv_cancel₀ hrt2, one_mul]

/-- Integral basis candidate vectors `bPlus` and `bMinus` for `oddCyclic p hp_odd θ`:
`(weilRep hA mpT ^ l) (vecH A ⊤ 0 0)` (`0 ≤ l ≤ n`) and
`(weilRep hA mpT ^ l) (vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ 1) 0)` (`0 ≤ l ≤ n - 1`).
-/
noncomputable def oddIntVec {p : ℕ} (hp_odd : Odd p) {θ : ℤ} (hθ : IsCoprime (p : ℤ) θ) :
    Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2) → (oddCyclic p hp_odd θ → ℂ)
  | Sum.inl l =>
    (weilRep ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) mpT ^ l.1)
      (vecH (oddCyclic p hp_odd θ) ⊤ 0 0)
  | Sum.inr l =>
    (weilRep ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) mpT ^ l.1)
      (vecHSign (oddCyclic p hp_odd θ) ⊤ (-1) (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0)

/-- Evaluation of `oddIntVec` on `Sum.inl`. -/
theorem oddIntVec_inl {p : ℕ} (hp_odd : Odd p) {θ : ℤ} (hθ : IsCoprime (p : ℤ) θ)
    (l : Fin ((p - 1) / 2 + 1)) :
    oddIntVec hp_odd hθ (Sum.inl l) =
      (weilRep ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) mpT ^ l.1)
        (vecH (oddCyclic p hp_odd θ) ⊤ 0 0) := rfl

/-- Evaluation of `oddIntVec` on `Sum.inr`. -/
theorem oddIntVec_inr {p : ℕ} (hp_odd : Odd p) {θ : ℤ} (hθ : IsCoprime (p : ℤ) θ)
    (l : Fin ((p - 1) / 2)) :
    oddIntVec hp_odd hθ (Sum.inr l) =
      (weilRep ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) mpT ^ l.1)
        (vecHSign (oddCyclic p hp_odd θ) ⊤ (-1)
          (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0) := rfl

/-- Expansion of `oddIntVec hp_odd hθ (Sum.inl l)` in the even orthonormal basis `oddEigVec`. -/
theorem oddIntVec_inl_eq_sum {p : ℕ} (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (l : Fin ((p - 1) / 2 + 1)) :
    oddIntVec hp_odd hθ (Sum.inl l) =
      ∑ j : Fin ((p - 1) / 2 + 1),
        ((Fin.cons (√(p : ℝ) : ℂ)⁻¹ (fun _ ↦ (√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) :
            Fin ((p - 1) / 2 + 1) → ℂ) j *
          (oddZeta hp_odd θ ^ (j.1 ^ 2)) ^ l.1) • oddEigVec hp_odd θ (Sum.inl j) := by
  let A := oddCyclic p hp_odd θ
  let hA : A.IsNondegenerate := (isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ
  have heig : ∀ (k : ℕ) (j : Fin ((p - 1) / 2 + 1)),
      (weilRep hA mpT ^ k) (oddEigVec hp_odd θ (Sum.inl j)) =
        (oddZeta hp_odd θ ^ (j.1 ^ 2)) ^ k • oddEigVec hp_odd θ (Sum.inl j) := fun k j ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul,
        weilRep_mpT_oddEigVec hp_odd hθ (Sum.inl j), smul_smul]
      dsimp only
      rw [← pow_succ]
  rw [oddIntVec, vecH_top_zero_eq_sum_oddEigVec hp_odd θ, map_add, map_smul, map_sum,
    heig l.1 0, Fin.sum_univ_succ]
  congr 1
  · simp [mul_comm]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, heig l.1 j.succ, smul_smul]
    simp [Fin.cons_succ, mul_comm]

/-- Expansion of `vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0` in
`oddEigVec`. -/
theorem vecHMinus_top_eq_sum_oddEigVec {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (k : ℕ) :
    vecHSign (oddCyclic p hp_odd θ) ⊤ (-1) (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0 =
      ∑ m : Fin ((p - 1) / 2),
        ((√(p : ℝ) : ℂ)⁻¹ *
          (oddZeta hp_odd θ ^ (2 * k * (m.1 + 1)) -
            oddZeta hp_odd θ ^ (-(2 * k * (m.1 + 1) : ℤ)))) •
          oddEigVec hp_odd θ (Sum.inr m) := by
  classical
  let A := oddCyclic p hp_odd θ
  let e : ZMod p ≃+ A := oddZModEquivCarrier hp_odd θ
  let hA : A.IsNondegenerate := (isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ
  have hζ : IsPrimitiveRoot (oddZeta hp_odd θ) p := oddCyclic_primitiveRoot hp hp_odd hθ
  by_cases hk0 : (k : ZMod p) = 0
  · have hpk : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hk0
    have hek : e (k : ZMod p) = 0 := by rw [hk0, map_zero]
    have h1 : (2 : ℕ) • (0 : A) ∈ (⊤ : AddSubgroup A) := trivial
    have h2 : (2 : ℕ) • e (k : ZMod p) ∈ A.toFiniteBilinearModule.orthogonalComplement ⊤ := by
      rw [hek, smul_zero]; exact zero_mem _
    rw [vecHSign_eq_ite_of_mem _ _ h1 h2, hek]
    simp only [nsmul_zero, FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one,
      Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      ite_eq_right (by norm_num : (1 : ℂ) ≠ -1)]
    symm
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    obtain ⟨q, rfl⟩ := hpk
    have hpos : oddZeta hp_odd θ ^ (2 * (p * q) * (m.1 + 1)) = 1 := by
      rw [show 2 * (p * q) * (m.1 + 1) = p * (2 * q * (m.1 + 1)) by ring, pow_mul,
        hζ.pow_eq_one, one_pow]
    have hneg : oddZeta hp_odd θ ^ (-(2 * (p * q) * (m.1 + 1) : ℤ)) = 1 := by
      rw [zpow_neg]
      norm_cast
      rw [hpos, inv_one]
    change ((√(p : ℝ) : ℂ)⁻¹ * (oddZeta hp_odd θ ^ (2 * (p * q) * (m.1 + 1)) -
        oddZeta hp_odd θ ^ (-(2 * (p * q) * (m.1 + 1) : ℤ)))) •
      oddEigVec hp_odd θ (Sum.inr m) = 0
    rw [hpos, hneg, sub_self, mul_zero, zero_smul]
  · have h2top : (2 : ℕ) • e (k : ZMod p) ∉ A.toFiniteBilinearModule.orthogonalComplement ⊤ := by
      rw [FiniteBilinearModule.IsNondegenerate.orthogonalComplement_top_eq_bot _ hA,
        AddSubgroup.mem_bot]
      intro h2
      have h2Z : (2 : ℕ) • (k : ZMod p) ∈ (⊥ : AddSubgroup (ZMod p)) := by
        rw [AddSubgroup.mem_bot]
        exact e.injective (by rw [map_nsmul, map_zero]; exact h2)
      exact two_nsmul_not_mem_bot_of_odd hp_odd hk0 h2Z
    cases nonempty_fintype (⊤ : AddSubgroup A)
    have : NeZero p := ⟨hp_odd.pos.ne'⟩
    have hcardT : Nat.card (⊤ : AddSubgroup A) = p := by
      rw [Nat.card_congr AddSubgroup.topEquiv.toEquiv, natCard_oddCyclic]
    rw [vecHSign_eq_sum_of_two_nsmul_mem _ _ (trivial : (2 : ℕ) • (0 : A) ∈ ⊤) h2top,
      finsum_eq_sum_of_fintype, hcardT]
    have hterm : (∑ γ : (⊤ : AddSubgroup A), ((expCircle (A.toFiniteBilinearModule.pairing γ
          (e (k : ZMod p))) + ((-1 : ℤˣ) : ℤ) * expCircle (-A.toFiniteBilinearModule.pairing
          ((2 : ℕ) • (0 : A) + γ) (e (k : ZMod p)))) / (√(2 * p : ℝ) : ℂ)) •
          A.weilE (0 + γ)) =
        ∑ x : ZMod p, ((expCircle (A.toFiniteBilinearModule.pairing (e x) (e (k : ZMod p))) -
          expCircle (-A.toFiniteBilinearModule.pairing (e x) (e (k : ZMod p)))) /
          (√(2 * p : ℝ) : ℂ)) • A.weilE (e x) := by
      refine Fintype.sum_equiv (AddSubgroup.topEquiv.trans e.symm) _ _ fun γ ↦ ?_
      simp [sub_eq_add_neg]
    rw [hterm, ← (oddZModEquiv hp_odd).sum_comp, Fintype.sum_sum_type, Fin.sum_univ_succ]
    simp only [oddZModEquiv, Equiv.ofBijective_apply, Fin.val_zero, Nat.cast_zero, e.map_zero,
      Fin.val_succ, e.map_neg]
    rw [FiniteBilinearModule.pairing_zero_left, neg_zero, AddChar.map_zero_eq_one, sub_self,
      zero_div, zero_smul, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hp1 : expCircle (A.toFiniteBilinearModule.pairing (e ((m.1 + 1 : ℕ) : ZMod p))
        (e (k : ZMod p))) = oddZeta hp_odd θ ^ (2 * k * (m.1 + 1)) := by
      rw [oddCyclic_pairing_cast hp_odd θ, show 2 * (m.1 + 1) * k = 2 * k * (m.1 + 1) by ring]
    have hn1 : expCircle (-A.toFiniteBilinearModule.pairing (e ((m.1 + 1 : ℕ) : ZMod p))
        (e (k : ZMod p))) = oddZeta hp_odd θ ^ (-(2 * k * (m.1 + 1) : ℤ)) := by
      rw [oddCyclic_neg_pairing_cast hp_odd θ]
      congr 2; push_cast; ring
    have hp2 : expCircle (A.toFiniteBilinearModule.pairing (-e ((m.1 + 1 : ℕ) : ZMod p))
        (e (k : ZMod p))) = oddZeta hp_odd θ ^ (-(2 * k * (m.1 + 1) : ℤ)) := by
      rw [FiniteBilinearModule.pairing_neg_left, hn1]
    have hn2 : expCircle (-A.toFiniteBilinearModule.pairing (-e ((m.1 + 1 : ℕ) : ZMod p))
        (e (k : ZMod p))) = oddZeta hp_odd θ ^ (2 * k * (m.1 + 1)) := by
      rw [FiniteBilinearModule.pairing_neg_left, _root_.neg_neg, hp1]
    have hsqrt_eq : (√(2 * p : ℝ) : ℂ)⁻¹ = (√(p : ℝ) : ℂ)⁻¹ * (√2 : ℂ)⁻¹ := by
      rw [Real.sqrt_mul (by norm_num), ofReal_mul, mul_inv, mul_comm]
    have hsub_neg :
        oddZeta hp_odd θ ^ (-(2 * k * (m.1 + 1) : ℤ)) - oddZeta hp_odd θ ^ (2 * k * (m.1 + 1)) =
          -(oddZeta hp_odd θ ^ (2 * k * (m.1 + 1)) -
            oddZeta hp_odd θ ^ (-(2 * k * (m.1 + 1) : ℤ))) := by ring
    rw [hp1, hn1, hp2, hn2, oddEigVec_inr hp_odd θ m, hsub_neg]
    simp_rw [smul_sub, smul_smul, div_eq_mul_inv, hsqrt_eq]
    dsimp only [A, e]
    conv_rhs => rw [sub_eq_add_neg, ← neg_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring

/-- Expansion of `oddIntVec hp_odd hθ (Sum.inr l)` in the odd orthonormal basis `oddEigVec`. -/
theorem oddIntVec_inr_eq_sum {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (l : Fin ((p - 1) / 2)) :
    oddIntVec hp_odd hθ (Sum.inr l) =
      ∑ m : Fin ((p - 1) / 2),
        ((√(p : ℝ) : ℂ)⁻¹ *
          (oddZeta hp_odd θ ^ (2 * (m.1 + 1)) - oddZeta hp_odd θ ^ (-(2 * (m.1 + 1) : ℤ))) *
          (oddZeta hp_odd θ ^ ((m.1 + 1) ^ 2)) ^ l.1) • oddEigVec hp_odd θ (Sum.inr m) := by
  let A := oddCyclic p hp_odd θ
  let hA : A.IsNondegenerate := (isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ
  have heig : ∀ (k : ℕ) (m : Fin ((p - 1) / 2)),
      (weilRep hA mpT ^ k) (oddEigVec hp_odd θ (Sum.inr m)) =
        (oddZeta hp_odd θ ^ ((m.1 + 1) ^ 2)) ^ k • oddEigVec hp_odd θ (Sum.inr m) := fun k m ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul,
        weilRep_mpT_oddEigVec hp_odd hθ (Sum.inr m), smul_smul]
      dsimp only
      rw [← pow_succ]
  rw [oddIntVec, show (1 : ZMod p) = ((1 : ℕ) : ZMod p) from Nat.cast_one.symm,
    vecHMinus_top_eq_sum_oddEigVec hp hp_odd hθ 1, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, heig l.1 m, smul_smul]
  simp only [Nat.cast_one, mul_one]

/-- `oddIntVec hp_odd hθ` forms a `ℂ`-basis of `oddCyclic p hp_odd θ → ℂ`. -/
noncomputable def oddIntBasis {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    Module.Basis (Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) ℂ (oddCyclic p hp_odd θ → ℂ) :=
  let A := oddCyclic p hp_odd θ
  let ζ := oddZeta hp_odd θ
  have hζ : IsPrimitiveRoot ζ p := oddCyclic_primitiveRoot hp hp_odd hθ
  have hlinj_sq : ∀ {n : ℕ}, n ≤ (p - 1) / 2 + 1 →
      Function.Injective (fun j : Fin n ↦ ζ ^ (j.1 ^ 2)) := fun _ i j hij ↦ by
    wlog hle : i.1 ≤ j.1 generalizing i j with aux
    · exact (aux j i hij.symm (le_of_not_ge hle)).symm
    by_cases heq : i.1 = j.1
    · exact Fin.ext heq
    · exfalso
      have hpow1 : ζ ^ (j.1 ^ 2 - i.1 ^ 2) = 1 := by
        have hmul := congrArg (· * (ζ ^ (i.1 ^ 2))⁻¹) hij
        rw [mul_inv_cancel₀ (pow_ne_zero _ (hζ.ne_zero hp.ne_zero)), ← pow_sub₀ _
          (hζ.ne_zero hp.ne_zero) (Nat.pow_le_pow_left hle 2)] at hmul
        exact hmul.symm
      have hdvd : p ∣ (j.1 - i.1) * (j.1 + i.1) := by
        have hfac : j.1 ^ 2 - i.1 ^ 2 = (j.1 - i.1) * (j.1 + i.1) := by
          zify [hle, Nat.pow_le_pow_left hle 2]; ring
        rw [← hfac]; exact hζ.dvd_of_pow_eq_one _ hpow1
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · have := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hle heq)) h1
        obtain ⟨t, rfl⟩ := hp_odd; have := j.2; omega
      · have := Nat.le_of_dvd (by omega) h2
        obtain ⟨t, rfl⟩ := hp_odd; have := j.2; omega
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  have hrt2 : (√2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hli : LinearIndependent ℂ (oddIntVec hp_odd hθ) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc x
    rw [Fintype.sum_sum_type] at hc
    let eB := oddEigBasis hp_odd θ
    have hcoord_zero := fun y ↦ congrArg (eB.coord y) hc
    have horth : ∀ (y a : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)),
        eB.coord y (oddEigVec hp_odd θ a) = if a = y then 1 else 0 := fun y a ↦ by
      rw [eB.coord_apply, ← oddEigBasis_apply, eB.repr_self, Finsupp.single_apply, eq_comm]
    have hc_left : ∀ j : Fin ((p - 1) / 2 + 1),
        (∑ l : Fin ((p - 1) / 2 + 1), c (Sum.inl l) * (ζ ^ (j.1 ^ 2)) ^ l.1) = 0 := by
      have hcEven : ∀ j : Fin ((p - 1) / 2 + 1),
          (Fin.cons (√(p : ℝ) : ℂ)⁻¹ (fun _ ↦ (√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) :
            Fin ((p - 1) / 2 + 1) → ℂ) j ≠ 0 := fun j ↦ by
        refine Fin.cases ?_ (fun _ ↦ ?_) j
        · simpa using hrtP
        · exact mul_ne_zero hrt2 (inv_ne_zero hrtP)
      intro j
      have hz := hcoord_zero (Sum.inl j)
      simp only [map_add, map_sum, map_smul, oddIntVec_inl_eq_sum hp_odd hθ,
        oddIntVec_inr_eq_sum hp hp_odd hθ, horth (Sum.inl j), smul_eq_mul, mul_ite, mul_one,
        mul_zero, ↓reduceIte, Finset.sum_const_zero, add_zero, reduceCtorEq] at hz
      have hz' :
          (Fin.cons (√(p : ℝ) : ℂ)⁻¹ (fun _ ↦ (√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) :
            Fin ((p - 1) / 2 + 1) → ℂ) j *
          (∑ l : Fin ((p - 1) / 2 + 1), c (Sum.inl l) * (ζ ^ (j.1 ^ 2)) ^ l.1) = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hz
      exact (mul_eq_zero.mp hz').resolve_left (hcEven j)
    have hc_right : ∀ m : Fin ((p - 1) / 2),
        (∑ l : Fin ((p - 1) / 2), c (Sum.inr l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1) = 0 := by
      have hcOdd : ∀ m : Fin ((p - 1) / 2),
          ((√(p : ℝ) : ℂ)⁻¹ * (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ)))) ≠ 0 := by
        intro m
        refine mul_ne_zero (inv_ne_zero hrtP) ?_
        intro hdiff
        have h4 : ζ ^ (4 * (m.1 + 1)) = 1 := by
          have hpow_neg : ζ ^ (-(2 * (m.1 + 1) : ℤ)) * ζ ^ (2 * (m.1 + 1)) = 1 := by
            rw [← zpow_natCast ζ, ← zpow_add₀ (hζ.ne_zero hp.ne_zero)]
            have hexp : -(2 * ((m.1 : ℤ) + 1)) + ((2 * (m.1 + 1) : ℕ) : ℤ) = 0 := by
              push_cast; ring
            rw [hexp, zpow_zero]
          have hmul := congrArg (· * ζ ^ (2 * (m.1 + 1))) (sub_eq_zero.mp hdiff)
          rw [← pow_add, show 2 * (m.1 + 1) + 2 * (m.1 + 1) = 4 * (m.1 + 1) by ring] at hmul
          exact hmul.trans hpow_neg
        have hd := hζ.dvd_of_pow_eq_one (4 * (m.1 + 1)) h4
        have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
          have h2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
            (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
          obtain ⟨t, rfl⟩ := hp_odd; omega
        have := Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left hd)
        obtain ⟨t, rfl⟩ := hp_odd; have := m.2; omega
      intro m
      have hz := hcoord_zero (Sum.inr m)
      simp only [map_add, map_sum, map_smul, oddIntVec_inl_eq_sum hp_odd hθ,
        oddIntVec_inr_eq_sum hp hp_odd hθ, horth (Sum.inr m), smul_eq_mul, mul_ite, mul_one,
        mul_zero, ↓reduceIte, Finset.sum_const_zero, zero_add, reduceCtorEq] at hz
      have hz' : ((√(p : ℝ) : ℂ)⁻¹ * (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ)))) *
          (∑ l : Fin ((p - 1) / 2), c (Sum.inr l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1) = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hz
      exact (mul_eq_zero.mp hz').resolve_left (hcOdd m)
    have hfinj_inl : Function.Injective (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) :=
      hlinj_sq le_rfl
    have hfinj_inr : Function.Injective (fun m : Fin ((p - 1) / 2) ↦ ζ ^ ((m.1 + 1) ^ 2)) :=
      fun a b hab ↦ Fin.ext <| by
        have hab' : (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) a.succ =
            (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) b.succ := by simpa using hab
        have h := Fin.val_eq_of_eq (hlinj_sq le_rfl hab')
        rw [Fin.val_succ, Fin.val_succ] at h
        omega
    have hv1 : (fun l ↦ c (Sum.inl l)) = 0 :=
      Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hfinj_inl hc_left
    have hv2 : (fun l ↦ c (Sum.inr l)) = 0 :=
      Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hfinj_inr hc_right
    rcases x with l | l
    · exact congrFun hv1 l
    · exact congrFun hv2 l
  have hcard : Fintype.card (Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) =
      Module.finrank ℂ (A → ℂ) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, A.finrank_fun_eq_natCard,
      natCard_oddCyclic]
    obtain ⟨t, rfl⟩ := hp_odd; omega
  basisOfLinearIndependentOfCardEqFinrank hli hcard

/-- Evaluation of `oddIntBasis` at index `x` equals `oddIntVec hp_odd hθ x`. -/
theorem oddIntBasis_apply {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (x : Fin ((p - 1) / 2 + 1) ⊕ Fin ((p - 1) / 2)) :
    oddIntBasis hp hp_odd hθ x = oddIntVec hp_odd hθ x := by
  dsimp only [oddIntBasis]
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) x

end EigenbasisAndBlocks

end Papers.arxiv_2106_03247
