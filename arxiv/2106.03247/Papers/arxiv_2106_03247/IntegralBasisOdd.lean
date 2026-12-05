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

public import Papers.arxiv_2106_03247.OddEigenbasis

import Papers.arxiv_2106_03247.VandermondeBasis

/-!
# Integral Weil Basis for Odd Prime Cyclic Modules (Lemma 4.5)

Formalization of Lemma 4.5 (`\label{irrodd}`) of Shaul Zemel, *Integral Bases and Invariant
Vectors for Weil Representations* (`arXiv:2106.03247`): for any odd prime `p` and `θ` coprime to
`p`, `oddCyclic p hp_odd θ` admits an integral Weil basis via `oddIntBasis hp hp_odd hθ`.
-/

@[expose] public section

namespace Papers.arxiv_2106_03247

open Complex ModularGroup TauCeti TauCeti.FiniteQuadraticModule
open scoped Real

universe u

/-! ## Lemma 4.5 (`\label{irrodd}`): Odd Prime Cyclic Integral Weil Basis -/

section OddPrimeIntegralBasis

private lemma weilInner_sum_right {A : FiniteQuadraticModule.{u}} {ι : Type*} (s : Finset ι)
    (f : A → ℂ) (g : ι → A → ℂ) :
    A.weilInner f (∑ i ∈ s, g i) = ∑ i ∈ s, A.weilInner f (g i) := by
  cases nonempty_fintype A
  simpa only [FiniteQuadraticModule.weilInner_eq_sum, Finset.sum_apply, Finset.mul_sum] using
    Finset.sum_comm

private lemma isIntegral_zpow_of_isPrimitiveRoot {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (m : ℤ) : IsIntegral ℤ (ζ ^ m) := by
  have hm : (ζ ^ m) ^ p = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm m (p : ℤ), zpow_mul, zpow_natCast,
      hζ.pow_eq_one, one_zpow]
  exact ⟨Polynomial.X ^ p - 1, Polynomial.monic_X_pow_sub_one hp.ne_zero, by simp [hm]⟩

private lemma isIntegral_pow_of_isPrimitiveRoot {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) (m : ℕ) : IsIntegral ℤ (ζ ^ m) := by
  simpa using isIntegral_zpow_of_isPrimitiveRoot hp hζ (m : ℤ)

private lemma isIntegral_sum' {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, IsIntegral ℤ (f i)) : IsIntegral ℤ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isIntegral_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isIntegral_repr_smul {A : FiniteQuadraticModule.{u}} {ι : Type*}
    (b : Module.Basis ι ℂ (A → ℂ)) {v : A → ℂ} {c : ℂ} (hc : IsIntegral ℤ c)
    (hv : ∀ i, IsIntegral ℤ (b.repr v i)) (i : ι) : IsIntegral ℤ (b.repr (c • v) i) := by
  rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact hc.mul (hv i)

private lemma isIntegral_repr_pow_basis {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Finite ι] (b : Module.Basis ι ℂ V) {T : V →ₗ[ℂ] V}
    (hT : ∀ i j, IsIntegral ℤ (b.repr (T (b j)) i))
    {v : V} (hv : ∀ i, IsIntegral ℤ (b.repr v i)) (k : ℕ) (i : ι) :
    IsIntegral ℤ (b.repr ((T ^ k) v) i) := by
  cases nonempty_fintype ι
  induction k generalizing v with
  | zero => simpa using hv i
  | succ k ih =>
    rw [pow_succ, Module.End.mul_eq_comp, LinearMap.comp_apply]
    refine ih (v := T v) fun j ↦ ?_
    rw [← b.sum_repr v, map_sum, ← b.coord_apply, map_sum]
    simp_rw [map_smul, b.coord_apply, smul_eq_mul]
    exact isIntegral_sum' _ _ fun m _ ↦ (hv m).mul (hT j m)

private lemma weilRep_mpT_zpow_eq_pow {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate)
    (z : ℤ) : ∃ r : ℕ, weilRep hA (mpT ^ z) = (weilRep hA mpT) ^ r := by
  let N : ℕ := 2 * Nat.card A
  have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr (by have := Nat.card_pos (α := A); omega)
  let r : ℕ := (z % (N : ℤ)).natAbs
  let q : ℤ := z / (N : ℤ)
  have hz : z = (r : ℤ) + (N : ℤ) * q := by
    have hnn := Int.emod_nonneg z hN_pos.ne'
    dsimp [r, q]; rw [Int.natAbs_of_nonneg hnn, Int.emod_add_mul_ediv]
  have hker : mpT ^ (N : ℤ) ∈ (weilRep hA).ker := by
    rw [MonoidHom.mem_ker, zpow_natCast, map_pow]
    exact weilRep_mpT_pow_two_mul_natCard hA
  refine ⟨r, ?_⟩
  rw [hz, zpow_add, map_mul, zpow_mul, MonoidHom.mem_ker.mp ((weilRep hA).ker.zpow_mem hker q),
    mul_one, zpow_natCast, map_pow]

private lemma oddInt_eig_inj {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) := fun i j hij ↦ by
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

private lemma oddInt_eig_inr_inj {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) :
    Function.Injective (fun m : Fin ((p - 1) / 2) ↦ ζ ^ ((m.1 + 1) ^ 2)) :=
  fun a b hab ↦ Fin.ext <| by
    have hab' : (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) a.succ =
        (fun j : Fin ((p - 1) / 2 + 1) ↦ ζ ^ (j.1 ^ 2)) b.succ := by simpa using hab
    have h := Fin.val_eq_of_eq (oddInt_eig_inj hp hp_odd hζ hab')
    rw [Fin.val_succ, Fin.val_succ] at h; omega

private lemma prod_X_sub_C_dvd_of_isRoot {ι : Type*} (s : Finset ι) (α : ι → ℂ)
    (hinj : ∀ a ∈ s, ∀ b ∈ s, α a = α b → a = b) (Q : Polynomial ℂ)
    (hQ : ∀ a ∈ s, Q.IsRoot (α a)) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C (α a))) ∣ Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hd1 := Polynomial.dvd_iff_isRoot.mpr (hQ a (Finset.mem_insert_self a s))
    have hd2 := ih (fun x hx y hy ↦ hinj x (Finset.mem_insert_of_mem hx) y
      (Finset.mem_insert_of_mem hy)) fun x hx ↦ hQ x (Finset.mem_insert_of_mem hx)
    have hcop : IsCoprime (Polynomial.X - Polynomial.C (α a))
        (∏ b ∈ s, (Polynomial.X - Polynomial.C (α b))) := by
      refine IsCoprime.prod_right fun b hb ↦ ?_
      have hne : α a ≠ α b := fun heq ↦ ha ((hinj a (Finset.mem_insert_self a s) b
        (Finset.mem_insert_of_mem hb) heq) ▸ hb)
      refine ⟨-Polynomial.C (α a - α b)⁻¹, Polynomial.C (α a - α b)⁻¹, ?_⟩
      rw [neg_mul, add_comm, ← sub_eq_add_neg, ← mul_sub,
        show (Polynomial.X - Polynomial.C (α b)) - (Polynomial.X - Polynomial.C (α a)) =
          Polynomial.C (α a - α b) by simp [map_sub],
        ← Polynomial.C_mul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), Polynomial.C_1]
    exact hcop.mul_dvd hd1 hd2

private lemma poly_eq_C_mul_monic_of_dvd_of_natDegree_le {D Q : Polynomial ℂ} (hD : D.Monic)
    (hdvd : D ∣ Q) (hdeg : Q.natDegree ≤ D.natDegree) :
    Q = Polynomial.C (Q.coeff D.natDegree) * D := by
  obtain ⟨R, hR⟩ := hdvd
  have hQ0 : R = Polynomial.C (R.coeff 0) := by
    by_cases hR0 : R = 0
    · simp [hR0]
    · have hadd := Polynomial.natDegree_mul hD.ne_zero hR0
      rw [← hR] at hadd; exact Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hlc : Q.coeff D.natDegree = R.coeff 0 := by
    conv_lhs => rw [hR, hQ0]
    rw [Polynomial.coeff_mul_C, show D.coeff D.natDegree = D.leadingCoeff from rfl,
      hD.leadingCoeff, one_mul]
  calc Q = D * Polynomial.C (R.coeff 0) := by conv_lhs => rw [hR, hQ0]
    _ = Polynomial.C (R.coeff 0) * D := mul_comm _ _
    _ = Polynomial.C (Q.coeff D.natDegree) * D := by rw [← hlc]

private lemma oddInt_inl_inner_inr {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (j : Fin ((p - 1) / 2 + 1)) (l : Fin ((p - 1) / 2)) :
    (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ (Sum.inl j))
      (oddIntVec hp_odd hθ (Sum.inr l)) = 0 := by
  rw [oddIntVec_inr_eq_sum hp hp_odd hθ l, weilInner_sum_right]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [FiniteQuadraticModule.weilInner_smul_right, weilInner_oddEigVec,
      ite_eq_right (fun h ↦ by cases h), mul_zero]

private lemma oddInt_inr_inner_inl {p : ℕ} (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (m : Fin ((p - 1) / 2)) (l : Fin ((p - 1) / 2 + 1)) :
    (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ (Sum.inr m))
      (oddIntVec hp_odd hθ (Sum.inl l)) = 0 := by
  rw [oddIntVec_inl_eq_sum hp_odd hθ l, weilInner_sum_right]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [FiniteQuadraticModule.weilInner_smul_right, weilInner_oddEigVec,
      ite_eq_right (fun h ↦ by cases h), mul_zero]

private lemma oddInt_inl_inner_inl {p : ℕ} (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (j l : Fin ((p - 1) / 2 + 1)) :
    (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ (Sum.inl j))
        (oddIntVec hp_odd hθ (Sum.inl l)) =
      (Fin.cons (√(p : ℝ) : ℂ)⁻¹ (fun _ ↦ (√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) :
        Fin ((p - 1) / 2 + 1) → ℂ) j * (oddZeta hp_odd θ ^ (j.1 ^ 2)) ^ l.1 := by
  rw [oddIntVec_inl_eq_sum hp_odd hθ l, weilInner_sum_right]
  simp_rw [FiniteQuadraticModule.weilInner_smul_right, weilInner_oddEigVec]
  rw [Finset.sum_eq_single j
    (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk (Sum.inl.inj h).symm), mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte, mul_one]

private lemma oddInt_inr_inner_inr {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (m l : Fin ((p - 1) / 2)) :
    (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ (Sum.inr m))
        (oddIntVec hp_odd hθ (Sum.inr l)) =
      (√(p : ℝ) : ℂ)⁻¹ *
        (oddZeta hp_odd θ ^ (2 * (m.1 + 1)) - oddZeta hp_odd θ ^ (-(2 * (m.1 + 1) : ℤ))) *
        (oddZeta hp_odd θ ^ ((m.1 + 1) ^ 2)) ^ l.1 := by
  rw [oddIntVec_inr_eq_sum hp hp_odd hθ l, weilInner_sum_right]
  simp_rw [FiniteQuadraticModule.weilInner_smul_right, weilInner_oddEigVec]
  rw [Finset.sum_eq_single m
    (fun k _ hk ↦ by rw [ite_eq_right (fun h ↦ hk (Sum.inr.inj h).symm), mul_zero])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp only [↓reduceIte, mul_one]

private lemma oddInt_nz_m {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (m : Fin ((p - 1) / 2)) :
    (√(p : ℝ) : ℂ)⁻¹ *
      (oddZeta hp_odd θ ^ (2 * (m.1 + 1)) - oddZeta hp_odd θ ^ (-(2 * (m.1 + 1) : ℤ))) ≠ 0 := by
  have hζ := oddCyclic_primitiveRoot hp hp_odd hθ
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  refine mul_ne_zero (inv_ne_zero hrtP) fun hd ↦ ?_
  have h4 : oddZeta hp_odd θ ^ (4 * (m.1 + 1)) = 1 := by
    have hpn : oddZeta hp_odd θ ^ (-(2 * (m.1 + 1) : ℤ)) *
        oddZeta hp_odd θ ^ (2 * (m.1 + 1)) = 1 := by
      rw [← zpow_natCast (oddZeta hp_odd θ),
        ← zpow_add₀ (by simpa [oddZeta_def] using hζ.ne_zero hp.ne_zero),
        show -(2 * (m.1 + 1) : ℤ) + ((2 * (m.1 + 1) : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero]
    have hm := congrArg (· * oddZeta hp_odd θ ^ (2 * (m.1 + 1))) (sub_eq_zero.mp hd)
    rw [← pow_add, show 2 * (m.1 + 1) + 2 * (m.1 + 1) = 4 * (m.1 + 1) by ring] at hm
    exact hm.trans hpn
  have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
    obtain ⟨t, rfl⟩ := hp_odd; omega
  have := Nat.le_of_dvd (Nat.succ_pos _) (hcop.dvd_of_dvd_mul_left (hζ.dvd_of_pow_eq_one _ h4))
  have := m.2; omega

private lemma oddInt_hc_inl_eq_zero {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (v : oddCyclic p hp_odd θ → ℂ)
    (hv : ∀ j : Fin ((p - 1) / 2 + 1),
      (oddCyclic p hp_odd θ).weilInner (oddEigVec hp_odd θ (Sum.inl j)) v = 0) :
    ∀ l : Fin ((p - 1) / 2 + 1), (oddIntBasis hp hp_odd hθ).repr v (Sum.inl l) = 0 := by
  let b := oddIntBasis hp hp_odd hθ
  let c := b.repr v
  let A := oddCyclic p hp_odd θ
  have hζ := oddCyclic_primitiveRoot hp hp_odd hθ
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  have hrt2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hsum : v = (∑ l : Fin ((p - 1) / 2 + 1), c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) +
      ∑ l : Fin ((p - 1) / 2), c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;> rw [oddIntBasis_apply]
  have hsys : ∀ j : Fin ((p - 1) / 2 + 1),
      ∑ l : Fin ((p - 1) / 2 + 1), c (Sum.inl l) * (oddZeta hp_odd θ ^ (j.1 ^ 2)) ^ l.1 = 0 :=
    fun j ↦ by
    have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inl j))) hsum
    have hzero_inr : ∑ l : Fin ((p - 1) / 2),
        A.weilInner (oddEigVec hp_odd θ (Sum.inl j))
          (c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l)) = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [A.weilInner_smul_right]
        dsimp only [A]
        rw [oddInt_inl_inner_inr hp hp_odd hθ j l, mul_zero]
    rw [hv j, A.weilInner_add_right, weilInner_sum_right, weilInner_sum_right,
      hzero_inr, add_zero] at hi
    dsimp only [A] at hi
    simp_rw [FiniteQuadraticModule.weilInner_smul_right, oddInt_inl_inner_inl hp_odd hθ j] at hi
    have hi' : (Fin.cons (√(p : ℝ) : ℂ)⁻¹ (fun _ ↦ (√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) :
          Fin ((p - 1) / 2 + 1) → ℂ) j *
        ∑ l : Fin ((p - 1) / 2 + 1), c (Sum.inl l) * (oddZeta hp_odd θ ^ (j.1 ^ 2)) ^ l.1 = 0 := by
      simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hi.symm
    exact (mul_eq_zero.mp hi').resolve_left
      (Fin.cases (inv_ne_zero hrtP) (fun _ ↦ mul_ne_zero hrt2 (inv_ne_zero hrtP)) j)
  exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
    (oddInt_eig_inj hp hp_odd hζ) hsys)

private lemma oddIntBasis_mpT_integral {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    let b := oddIntBasis hp hp_odd hθ
    let hA := (isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ
    ∀ i j, IsIntegral ℤ (b.repr (weilRep hA mpT (b j)) i) := by
  intro b hA i j
  let A := oddCyclic p hp_odd θ
  let ζ := oddZeta hp_odd θ
  let n := (p - 1) / 2
  have hζ : IsPrimitiveRoot ζ p := oddCyclic_primitiveRoot hp hp_odd hθ
  have hodd_vec : ∀ y : Fin (n + 1) ⊕ Fin n, b y = oddIntVec hp_odd hθ y :=
    oddIntBasis_apply hp hp_odd hθ
  rw [hodd_vec j]
  rcases j with l | l
  · by_cases hl : l.1 + 1 < n + 1
    · have heq : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inl l)) =
          b (Sum.inl ⟨l.1 + 1, hl⟩) := by
        rw [hodd_vec, oddIntVec_inl, oddIntVec_inl, ← LinearMap.comp_apply,
          ← Module.End.mul_eq_comp, ← pow_succ']
      rw [heq, b.repr_self, Finsupp.single_apply]; split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · have hln : l.1 = n := by have := l.2; omega
      let P : Polynomial ℂ := ∏ k : Fin (n + 1), (Polynomial.X - Polynomial.C (ζ ^ (k.1 ^ 2)))
      have hP_mon : P.Monic := Polynomial.monic_prod_X_sub_C _ _
      have hP_deg : P.natDegree = n + 1 := by
        rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
          (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
        simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      have hP_int : ∀ m, IsIntegral ℤ (P.coeff m) := isIntegral_coeff_prod_X_sub_C _ _
        fun k _ ↦ isIntegral_pow_of_isPrimitiveRoot hp hζ (k.1 ^ 2)
      let R : Polynomial ℂ := P - Polynomial.X ^ (n + 1)
      have hR_deg : R.natDegree < n + 1 := by
        have hlt : ∀ m ≥ n + 1, R.coeff m = 0 := fun m hm ↦ by
          dsimp [R]; rw [Polynomial.coeff_X_pow]
          rcases Nat.eq_or_lt_of_le hm with rfl | hgt
          · rw [ite_eq_left rfl, ← hP_deg, ← Polynomial.leadingCoeff, hP_mon.leadingCoeff,
              sub_self]
          · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt
              (hP_deg ▸ hgt), sub_zero]
        by_cases hR0 : R = 0
        · simp [hR0]
        · exact lt_of_not_ge fun hge ↦ Polynomial.leadingCoeff_ne_zero.mpr hR0 (hlt R.natDegree hge)
      have hP_zero : Polynomial.aeval (weilRep hA mpT) P (vecH A ⊤ 0 0) = 0 := by
        rw [vecH_top_zero_eq_sum_oddEigVec hp_odd θ, map_add, map_smul, map_sum]
        have hz0 : Polynomial.aeval (weilRep hA mpT) P (oddEigVec hp_odd θ (Sum.inl 0)) = 0 := by
          rw [aeval_eigenvector (weilRep hA mpT) P (weilRep_mpT_oddEigVec hp_odd hθ (Sum.inl 0))]
          have hroot : P.eval (ζ ^ (0 ^ 2)) = 0 := by
            dsimp [P]; rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (n + 1))) (by simp [ζ])
          dsimp only; rw [Fin.val_zero, hroot, zero_smul]
        rw [hz0, smul_zero, zero_add]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, aeval_eigenvector (weilRep hA mpT) P
          (weilRep_mpT_oddEigVec hp_odd hθ (Sum.inl k.succ))]
        have hroot : P.eval (ζ ^ (k.succ.1 ^ 2)) = 0 := by
          dsimp [P]; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ k.succ) (by simp [ζ])
        dsimp only; rw [hroot, zero_smul, smul_zero]
      have hpow_eq : (weilRep hA mpT ^ (n + 1)) (vecH A ⊤ 0 0) =
          -Polynomial.aeval (weilRep hA mpT) R (vecH A ⊤ 0 0) := by
        have hsub : Polynomial.aeval (weilRep hA mpT) P (vecH A ⊤ 0 0) =
            (weilRep hA mpT ^ (n + 1)) (vecH A ⊤ 0 0) +
              Polynomial.aeval (weilRep hA mpT) R (vecH A ⊤ 0 0) := by
          have hPeq : P = Polynomial.X ^ (n + 1) + R := by dsimp [R]; abel
          conv_lhs => rw [hPeq, map_add, LinearMap.add_apply, map_pow, Polynomial.aeval_X]
        exact eq_neg_of_add_eq_zero_left (hsub.symm.trans hP_zero)
      have hT_eq : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inl l)) =
          ∑ k : Fin (n + 1), (-R.coeff k.1) • b (Sum.inl k) := by
        have h1 : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inl l)) =
            (weilRep hA mpT ^ (n + 1)) (vecH A ⊤ 0 0) := by
          rw [oddIntVec_inl, hln, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
        rw [h1, hpow_eq, aeval_eq_sum_lt (weilRep hA mpT) R hR_deg, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul, hodd_vec, oddIntVec_inl]
      rw [hT_eq, ← b.coord_apply, map_sum]
      refine isIntegral_sum' _ _ fun k _ ↦ ?_
      rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs
      · rw [mul_one]; dsimp [R]
        rw [Polynomial.coeff_X_pow, ite_eq_right k.2.ne, sub_zero]
        exact (hP_int k.1).neg
      · rw [mul_zero]; exact isIntegral_zero
  · by_cases hl : l.1 + 1 < n
    · have heq : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inr l)) =
          b (Sum.inr ⟨l.1 + 1, hl⟩) := by
        rw [hodd_vec, oddIntVec_inr, oddIntVec_inr, ← LinearMap.comp_apply,
          ← Module.End.mul_eq_comp, ← pow_succ']
      rw [heq, b.repr_self, Finsupp.single_apply]; split_ifs
      · exact isIntegral_one
      · exact isIntegral_zero
    · have hln : l.1 + 1 = n := by have := l.2; omega
      have hn_pos : 0 < n := by omega
      let P : Polynomial ℂ := ∏ k : Fin n, (Polynomial.X - Polynomial.C (ζ ^ ((k.1 + 1) ^ 2)))
      have hP_mon : P.Monic := Polynomial.monic_prod_X_sub_C _ _
      have hP_deg : P.natDegree = n := by
        rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
          (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
        simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_one]
      have hP_int : ∀ m, IsIntegral ℤ (P.coeff m) := isIntegral_coeff_prod_X_sub_C _ _
        fun k _ ↦ isIntegral_pow_of_isPrimitiveRoot hp hζ ((k.1 + 1) ^ 2)
      let R : Polynomial ℂ := P - Polynomial.X ^ n
      have hR_deg : R.natDegree < n := by
        have hlt : ∀ m ≥ n, R.coeff m = 0 := fun m hm ↦ by
          dsimp [R]; rw [Polynomial.coeff_X_pow]
          rcases Nat.eq_or_lt_of_le hm with rfl | hgt
          · rw [ite_eq_left rfl, ← hP_deg, ← Polynomial.leadingCoeff, hP_mon.leadingCoeff,
              sub_self]
          · rw [ite_eq_right hgt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt
              (hP_deg ▸ hgt), sub_zero]
        by_cases hR0 : R = 0
        · simpa [hR0] using hn_pos
        · exact lt_of_not_ge fun hge ↦ Polynomial.leadingCoeff_ne_zero.mpr hR0 (hlt R.natDegree hge)
      let v0 := vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0
      have hP_zero : Polynomial.aeval (weilRep hA mpT) P v0 = 0 := by
        have hv0_eq : v0 = oddIntVec hp_odd hθ (Sum.inr ⟨0, hn_pos⟩) := rfl
        rw [hv0_eq, oddIntVec_inr_eq_sum hp hp_odd hθ ⟨0, hn_pos⟩, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, aeval_eigenvector (weilRep hA mpT) P
          (weilRep_mpT_oddEigVec hp_odd hθ (Sum.inr k))]
        have hroot : P.eval (ζ ^ ((k.1 + 1) ^ 2)) = 0 := by
          dsimp [P]; rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [ζ])
        dsimp only; rw [hroot, zero_smul, smul_zero]
      have hpow_eq : (weilRep hA mpT ^ n) v0 = -Polynomial.aeval (weilRep hA mpT) R v0 := by
        have hsub : Polynomial.aeval (weilRep hA mpT) P v0 =
            (weilRep hA mpT ^ n) v0 + Polynomial.aeval (weilRep hA mpT) R v0 := by
          have hPeq : P = Polynomial.X ^ n + R := by dsimp [R]; abel
          conv_lhs => rw [hPeq, map_add, LinearMap.add_apply, map_pow, Polynomial.aeval_X]
        exact eq_neg_of_add_eq_zero_left (hsub.symm.trans hP_zero)
      have hT_eq : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inr l)) =
          ∑ k : Fin n, (-R.coeff k.1) • b (Sum.inr k) := by
        have h1 : weilRep hA mpT (oddIntVec hp_odd hθ (Sum.inr l)) = (weilRep hA mpT ^ n) v0 := by
          rw [oddIntVec_inr, ← hln, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← pow_succ']
        rw [h1, hpow_eq, aeval_eq_sum_lt (weilRep hA mpT) R hR_deg, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← neg_smul, hodd_vec, oddIntVec_inr]
      rw [hT_eq, ← b.coord_apply, map_sum]
      refine isIntegral_sum' _ _ fun k _ ↦ ?_
      rw [map_smul, b.coord_apply, b.repr_self, Finsupp.single_apply, smul_eq_mul]
      split_ifs
      · rw [mul_one]; dsimp [R]
        rw [Polynomial.coeff_X_pow, ite_eq_right k.2.ne, sub_zero]
        exact (hP_int k.1).neg
      · rw [mul_zero]; exact isIntegral_zero

private lemma poly_eval_sum {ι : Type*} (t : Finset ι) (g : ι → Polynomial ℂ) (x : ℂ) :
    (∑ i ∈ t, g i).eval x = ∑ i ∈ t, (g i).eval x :=
  map_sum (Polynomial.evalRingHom x) g t

private lemma oddInt_weilE0_integral {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    let b := oddIntBasis hp hp_odd hθ
    ∀ i, IsIntegral ℤ (b.repr ((oddCyclic p hp_odd θ).weilE 0) i) := by
  intro b i
  let A := oddCyclic p hp_odd θ
  let ζ := oddZeta hp_odd θ
  let n := (p - 1) / 2
  have hn2 : 2 * n + 1 = p := by obtain ⟨t, rfl⟩ := hp_odd; omega
  have hζ : IsPrimitiveRoot ζ p := oddCyclic_primitiveRoot hp hp_odd hθ
  let c := b.repr (A.weilE 0)
  have hsum : A.weilE 0 = ∑ x, c x • oddIntVec hp_odd hθ x := by
    conv_lhs => rw [← b.sum_repr (A.weilE 0)]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [oddIntBasis_apply]
  have hsum' : oddEigVec hp_odd θ (Sum.inl 0) =
      (∑ l : Fin (n + 1), c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) +
        ∑ l : Fin n, c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l) := by
    rw [oddEigVec_inl_zero hp_odd θ, hsum, Fintype.sum_sum_type]
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  have hrt2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hc_inr : ∀ l : Fin n, c (Sum.inr l) = 0 := by
    have hsys : ∀ m : Fin n,
        ∑ l : Fin n, c (Sum.inr l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 = 0 := fun m ↦ by
      have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inr m))) hsum'
      have hzero_inl : ∑ l : Fin (n + 1),
          A.weilInner (oddEigVec hp_odd θ (Sum.inr m))
            (c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ by
          rw [A.weilInner_smul_right]; dsimp only [A]
          rw [oddInt_inr_inner_inl hp_odd hθ m l, mul_zero]
      rw [weilInner_oddEigVec, ite_eq_right (fun h ↦ by cases h), A.weilInner_add_right,
        weilInner_sum_right, weilInner_sum_right, hzero_inl, zero_add] at hi
      dsimp only [A] at hi
      simp_rw [FiniteQuadraticModule.weilInner_smul_right,
        oddInt_inr_inner_inr hp hp_odd hθ m] at hi
      have hi' : ((√(p : ℝ) : ℂ)⁻¹ * (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ)))) *
          ∑ l : Fin n, c (Sum.inr l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 = 0 := by
        simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hi.symm
      exact (mul_eq_zero.mp hi').resolve_left (oddInt_nz_m hp hp_odd hθ m)
    exact congrFun (Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero
      (oddInt_eig_inr_inj hp hp_odd hζ) hsys)
  have hzero_inr (w : A → ℂ) :
      A.weilInner w (∑ l : Fin n, c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l)) = 0 := by
    rw [weilInner_sum_right]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hc_inr l, zero_smul, A.weilInner_zero_right]
  have h0_val : (√(p : ℝ) : ℂ)⁻¹ * ∑ l : Fin (n + 1), c (Sum.inl l) = 1 := by
    have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inl 0))) hsum'
    rw [weilInner_oddEigVec, ite_eq_left rfl, A.weilInner_add_right, hzero_inr, add_zero,
      weilInner_sum_right] at hi
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun l _ ↦ ?_) hi.symm
    rw [A.weilInner_smul_right]; dsimp only [A]
    rw [oddInt_inl_inner_inl hp_odd hθ 0 l]
    simp only [Fin.val_zero, zero_pow (by decide : 2 ≠ 0), pow_zero, one_pow, mul_one,
      Fin.cons_zero]
    ring
  have hroots : ∀ m : Fin n,
      ∑ l : Fin (n + 1), c (Sum.inl l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 = 0 := fun m ↦ by
    have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inl m.succ))) hsum'
    rw [weilInner_oddEigVec, ite_eq_right (fun h ↦ Fin.succ_ne_zero m (Sum.inl.inj h)),
      A.weilInner_add_right, hzero_inr, add_zero, weilInner_sum_right] at hi
    dsimp only [A] at hi
    simp_rw [FiniteQuadraticModule.weilInner_smul_right,
      oddInt_inl_inner_inl hp_odd hθ m.succ] at hi
    have hi' : ((√2 : ℂ) * (√(p : ℝ) : ℂ)⁻¹) *
        ∑ l : Fin (n + 1), c (Sum.inl l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 = 0 := by
      simpa [Finset.mul_sum, Fin.cons_succ, Fin.val_succ, mul_left_comm, mul_assoc] using hi.symm
    exact (mul_eq_zero.mp hi').resolve_left (mul_ne_zero hrt2 (inv_ne_zero hrtP))
  let Q : Polynomial ℂ := ∑ l : Fin (n + 1), Polynomial.C (c (Sum.inl l)) * Polynomial.X ^ l.1
  let D : Polynomial ℂ := ∏ m : Fin n, (Polynomial.X - Polynomial.C (ζ ^ ((m.1 + 1) ^ 2)))
  have hQ_coeff : ∀ l : Fin (n + 1), Q.coeff l.1 = c (Sum.inl l) := fun l ↦ by
    dsimp [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l (fun k _ hk ↦ ite_eq_right (Fin.val_ne_of_ne hk).symm)
      (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left rfl]
  have hQ_deg : Q.natDegree ≤ n := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by have := l.2; omega)]
  have hD_mon : D.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hD_deg : D.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
      (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hD_dvd_Q : D ∣ Q := prod_X_sub_C_dvd_of_isRoot Finset.univ
    (fun m : Fin n ↦ ζ ^ ((m.1 + 1) ^ 2))
    (fun a _ b _ h ↦ oddInt_eig_inr_inj hp hp_odd hζ h) Q fun m _ ↦ by
      rw [Polynomial.IsRoot]; dsimp [Q]; rw [poly_eval_sum]
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        using hroots m
  have hQ_eq : Q = Polynomial.C (Q.coeff n) * D := by
    simpa [hD_deg] using poly_eq_C_mul_monic_of_dvd_of_natDegree_le hD_mon hD_dvd_Q
      (hD_deg ▸ hQ_deg)
  have hctop_eq : Q.coeff n = (√(p : ℝ) : ℂ) / ∏ m : Fin n, (1 - ζ ^ ((m.1 + 1) ^ 2)) := by
    have hev := congrArg (Polynomial.eval (1 : ℂ)) hQ_eq
    have hQ1 : Q.eval 1 = √(p : ℝ) := by
      dsimp [Q]; rw [poly_eval_sum]
      simp_rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, mul_one]
      have hm := congrArg ((√(p : ℝ) : ℂ) * ·) h0_val
      rwa [← mul_assoc, mul_inv_cancel₀ hrtP, one_mul, mul_one] at hm
    have hD1 : D.eval 1 = ∏ m : Fin n, (1 - ζ ^ ((m.1 + 1) ^ 2)) := by
      dsimp [D]; rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun m _ ↦ by simp
    have hD1_ne : ∏ m : Fin n, (1 - ζ ^ ((m.1 + 1) ^ 2)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]; intro m _ h0
      have hd := hζ.dvd_of_pow_eq_one ((m.1 + 1) ^ 2) (sub_eq_zero.mp h0).symm
      rcases hp.dvd_mul.mp (show p ∣ (m.1 + 1) * (m.1 + 1) by simpa [sq] using hd) with h | h <;>
        exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m.1) (by have := m.2; omega)) h
    rw [hQ1, Polynomial.eval_mul, Polynomial.eval_C, hD1] at hev
    exact eq_div_of_mul_eq hD1_ne hev.symm
  have hctop_int : IsIntegral ℤ (Q.coeff n) := by
    rw [hctop_eq]
    refine isIntegral_sqrt_div_prod_one_sub hp hn2 hζ (fun m : Fin n ↦ (m.1 + 1) ^ 2) fun m hd ↦ ?_
    rcases hp.dvd_mul.mp (show p ∣ (m.1 + 1) * (m.1 + 1) by simpa [sq] using hd) with h | h <;>
      exact (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m.1) (by have := m.2; omega)) h
  have hD_int : ∀ m, IsIntegral ℤ (D.coeff m) := isIntegral_coeff_prod_X_sub_C _ _
    fun m _ ↦ isIntegral_pow_of_isPrimitiveRoot hp hζ ((m.1 + 1) ^ 2)
  rcases i with l | l
  · rw [← hQ_coeff l, hQ_eq, Polynomial.coeff_C_mul]; exact hctop_int.mul (hD_int l.1)
  · rw [show c (Sum.inr l) = 0 from hc_inr l]; exact isIntegral_zero

private lemma oddInt_eig_inr0_integral {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (hn_pos : 0 < (p - 1) / 2) :
    let b := oddIntBasis hp hp_odd hθ
    ∀ i, IsIntegral ℤ (b.repr (oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩)) i) := by
  intro b i
  let A := oddCyclic p hp_odd θ
  let ζ := oddZeta hp_odd θ
  let n := (p - 1) / 2
  have hn2 : 2 * n + 1 = p := by obtain ⟨t, rfl⟩ := hp_odd; omega
  have hζ : IsPrimitiveRoot ζ p := oddCyclic_primitiveRoot hp hp_odd hθ
  have hζ_ne : ζ ≠ 0 := hζ.ne_zero hp.ne_zero
  let c := b.repr (oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩))
  have hsum : oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩) =
      (∑ l : Fin (n + 1), c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) +
        ∑ l : Fin n, c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l) := by
    conv_lhs => rw [← b.sum_repr (oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩))]
    rw [Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;> rw [oddIntBasis_apply]
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  have hc_inl : ∀ l : Fin (n + 1), c (Sum.inl l) = 0 :=
    oddInt_hc_inl_eq_zero hp hp_odd hθ (oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩)) fun j ↦ by
      rw [weilInner_oddEigVec, ite_eq_right (fun h ↦ by cases h)]
  have hinner_inr : ∀ m : Fin n,
      ((√(p : ℝ) : ℂ)⁻¹ * (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ)))) *
        ∑ l : Fin n, c (Sum.inr l) * (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 =
      if m = ⟨0, hn_pos⟩ then 1 else 0 := fun m ↦ by
    have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inr m))) hsum
    rw [weilInner_oddEigVec, A.weilInner_add_right, weilInner_sum_right,
      Finset.sum_eq_zero (fun l _ ↦ by rw [hc_inl l, zero_smul, A.weilInner_zero_right]),
      zero_add, weilInner_sum_right] at hi
    simp_rw [A.weilInner_smul_right] at hi
    have hin : ∀ l : Fin n, A.weilInner (oddEigVec hp_odd θ (Sum.inr m))
        (oddIntVec hp_odd hθ (Sum.inr l)) =
        (√(p : ℝ) : ℂ)⁻¹ * (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ))) *
          (ζ ^ ((m.1 + 1) ^ 2)) ^ l.1 :=
      oddInt_inr_inner_inr hp hp_odd hθ m
    simp_rw [hin] at hi
    simpa [Finset.mul_sum, mul_left_comm, mul_assoc] using hi.symm
  let s : Finset (Fin n) := Finset.univ.erase ⟨0, hn_pos⟩
  let Q : Polynomial ℂ := ∑ l : Fin n, Polynomial.C (c (Sum.inr l)) * Polynomial.X ^ l.1
  let D : Polynomial ℂ := ∏ m ∈ s, (Polynomial.X - Polynomial.C (ζ ^ ((m.1 + 1) ^ 2)))
  have hQ_coeff : ∀ l : Fin n, Q.coeff l.1 = c (Sum.inr l) := fun l ↦ by
    dsimp [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single l (fun k _ hk ↦ ite_eq_right (Fin.val_ne_of_ne hk).symm)
      (fun hm ↦ absurd (Finset.mem_univ _) hm), ite_eq_left rfl]
  have hQ_deg : Q.natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    dsimp [Q]; rw [← Polynomial.lcoeff_apply, map_sum]
    exact Finset.sum_eq_zero fun l _ ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        ite_eq_right (by have := l.2; omega)]
  have hD_mon : D.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hD_deg : D.natDegree = n - 1 := by
    rw [Polynomial.natDegree_prod_of_monic (s := s) (h := fun _ _ ↦ Polynomial.monic_X_sub_C _)]
    simp_rw [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    dsimp [s]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  have hD_dvd_Q : D ∣ Q := prod_X_sub_C_dvd_of_isRoot s
    (fun m : Fin n ↦ ζ ^ ((m.1 + 1) ^ 2))
    (fun a _ b _ h ↦ oddInt_eig_inr_inj hp hp_odd hζ h) Q fun m hm ↦ by
      have hm0 : m ≠ ⟨0, hn_pos⟩ := (Finset.mem_erase.mp hm).1
      have h0 := (mul_eq_zero.mp ((hinner_inr m).trans
        (ite_eq_right hm0))).resolve_left (oddInt_nz_m hp hp_odd hθ m)
      rw [Polynomial.IsRoot]; dsimp [Q]; rw [poly_eval_sum]
      simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        using h0
  have hQ_eq : Q = Polynomial.C (Q.coeff (n - 1)) * D := by
    simpa [hD_deg] using poly_eq_C_mul_monic_of_dvd_of_natDegree_le hD_mon hD_dvd_Q
      (hD_deg ▸ hQ_deg)
  have hm0 : ((√(p : ℝ) : ℂ)⁻¹ * (ζ ^ 2 - ζ ^ (-2 : ℤ))) * Q.eval ζ = 1 := by
    have h0 := hinner_inr ⟨0, hn_pos⟩
    rw [ite_eq_left rfl] at h0
    dsimp [Q]; rw [poly_eval_sum]
    simpa [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] using h0
  have heval_D : D.eval ζ = ∏ m ∈ s, (ζ - ζ ^ ((m.1 + 1) ^ 2)) := by
    dsimp [D]; rw [Polynomial.eval_prod]; exact Finset.prod_congr rfl fun m _ ↦ by simp
  let f : Fin n → ℕ := fun j ↦ if j = ⟨0, hn_pos⟩ then 4 else (j.1 + 1) ^ 2 - 1
  have hf_ndvd : ∀ j : Fin n, ¬ p ∣ f j := fun j hd ↦ by
    dsimp [f] at hd
    by_cases hj : j = ⟨0, hn_pos⟩
    · rw [ite_eq_left hj] at hd
      have hcop : Nat.Coprime p 4 := hp.coprime_iff_not_dvd.mpr fun h ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
          (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h))
        obtain ⟨t, rfl⟩ := hp_odd; omega
      exact hp.ne_one (Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hd)))
    · rw [ite_eq_right hj] at hd
      have hj0 : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj (Fin.ext h)
      have hfac : (j.1 + 1) ^ 2 - 1 = j.1 * (j.1 + 2) := by
        zify [show 1 ≤ (j.1 + 1) ^ 2 by nlinarith]; ring
      rw [hfac, hp.dvd_mul] at hd
      rcases hd with h1 | h2
      · have := Nat.le_of_dvd hj0 h1; have := j.2; omega
      · have := Nat.le_of_dvd (by omega) h2; have := j.2; omega
  have hprod_eq : (ζ ^ 2 - ζ ^ (-2 : ℤ)) * ∏ m ∈ s, (ζ - ζ ^ ((m.1 + 1) ^ 2)) =
      (-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) * ∏ j : Fin n, (1 - ζ ^ f j) := by
    have hsplit : ∏ j : Fin n, (1 - ζ ^ f j) =
        (1 - ζ ^ 4) * ∏ m ∈ s, (1 - ζ ^ ((m.1 + 1) ^ 2 - 1)) := by
      rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) (fun j ↦ (1 - ζ ^ f j))
        (Finset.mem_univ ⟨0, hn_pos⟩)]
      have h1 : 1 - ζ ^ f ⟨0, hn_pos⟩ = 1 - ζ ^ 4 := by simp [f]
      have h2 : ∏ x ∈ Finset.univ.erase ⟨0, hn_pos⟩, (1 - ζ ^ f x) =
          ∏ m ∈ s, (1 - ζ ^ ((m.1 + 1) ^ 2 - 1)) :=
        Finset.prod_congr rfl fun m hm ↦ by simp [f, (Finset.mem_erase.mp hm).1]
      rw [h1, h2]
    have h0_eq : ζ ^ 2 - ζ ^ (-2 : ℤ) = (-ζ ^ (-2 : ℤ)) * (1 - ζ ^ 4) := by
      rw [neg_mul, mul_sub, mul_one, neg_sub, ← zpow_natCast ζ 4, ← zpow_add₀ hζ_ne]
      norm_num
    have hs_eq : ∏ m ∈ s, (ζ - ζ ^ ((m.1 + 1) ^ 2)) =
        ζ ^ s.card * ∏ m ∈ s, (1 - ζ ^ ((m.1 + 1) ^ 2 - 1)) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      have hge1 : 1 ≤ (m.1 + 1) ^ 2 := Nat.one_le_pow 2 (m.1 + 1) (Nat.succ_pos m.1)
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hge1]
    have hscard : s.card = n - 1 := by
      dsimp [s]; rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    rw [hsplit, h0_eq, hs_eq, hscard, zpow_natCast]; ring
  have hprod_f_ne : ∏ j : Fin n, (1 - ζ ^ f j) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro j _ h0
    exact hf_ndvd j (hζ.dvd_of_pow_eq_one (f j) (sub_eq_zero.mp h0).symm)
  have hctop_eq : Q.coeff (n - 1) =
      (-ζ ^ (-((n - 1 : ℕ) : ℤ) + 2)) * ((√(p : ℝ) : ℂ) / ∏ j : Fin n, (1 - ζ ^ f j)) := by
    have hev := congrArg (Polynomial.eval ζ) hQ_eq
    rw [Polynomial.eval_mul, Polynomial.eval_C, heval_D] at hev
    rw [hev] at hm0
    rw [show (√(p : ℝ) : ℂ)⁻¹ * (ζ ^ 2 - ζ ^ (-2 : ℤ)) *
          (Q.coeff (n - 1) * ∏ m ∈ s, (ζ - ζ ^ ((m.1 + 1) ^ 2))) =
        (√(p : ℝ) : ℂ)⁻¹ * Q.coeff (n - 1) *
          ((ζ ^ 2 - ζ ^ (-2 : ℤ)) * ∏ m ∈ s, (ζ - ζ ^ ((m.1 + 1) ^ 2))) by ring,
      hprod_eq] at hm0
    have hinv_zeta : (-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) *
        (-ζ ^ (-((n - 1 : ℕ) : ℤ) + 2)) = 1 := by
      rw [neg_mul, neg_mul_neg, mul_assoc, ← zpow_add₀ hζ_ne,
        show (-2 : ℤ) + (-↑(n - 1) + 2) = -↑(n - 1) by ring,
        ← zpow_add₀ hζ_ne, add_neg_cancel, zpow_zero]
    have hstep : Q.coeff (n - 1) * (-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) *
        ∏ j : Fin n, (1 - ζ ^ f j) = √(p : ℝ) := by
      have hm1 := congrArg ((√(p : ℝ) : ℂ) * ·) hm0
      rw [show (√(p : ℝ) : ℂ) * ((√(p : ℝ) : ℂ)⁻¹ * Q.coeff (n - 1) *
            ((-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) * ∏ j : Fin n, (1 - ζ ^ f j))) =
          ((√(p : ℝ) : ℂ) * (√(p : ℝ) : ℂ)⁻¹) * Q.coeff (n - 1) *
            (-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) * ∏ j : Fin n, (1 - ζ ^ f j) by ring,
        mul_inv_cancel₀ hrtP, one_mul, mul_one] at hm1
      exact hm1
    have hm2 := congrArg (· * (-ζ ^ (-((n - 1 : ℕ) : ℤ) + 2))) hstep
    rw [show Q.coeff (n - 1) * (-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) *
          (∏ j : Fin n, (1 - ζ ^ f j)) * (-ζ ^ (-((n - 1 : ℕ) : ℤ) + 2)) =
        Q.coeff (n - 1) * ((-ζ ^ ((n - 1 : ℕ) : ℤ) * ζ ^ (-2 : ℤ)) *
          (-ζ ^ (-((n - 1 : ℕ) : ℤ) + 2))) * (∏ j : Fin n, (1 - ζ ^ f j)) by ring,
      hinv_zeta, mul_one] at hm2
    exact eq_div_of_mul_eq hprod_f_ne hm2 |>.trans (by ring)
  have hctop_int : IsIntegral ℤ (Q.coeff (n - 1)) := by
    rw [hctop_eq]
    exact (isIntegral_zpow_of_isPrimitiveRoot hp hζ _).neg.mul
      (isIntegral_sqrt_div_prod_one_sub hp hn2 hζ f hf_ndvd)
  have hD_int : ∀ m, IsIntegral ℤ (D.coeff m) := isIntegral_coeff_prod_X_sub_C s _
    fun m _ ↦ isIntegral_pow_of_isPrimitiveRoot hp hζ ((m.1 + 1) ^ 2)
  rcases i with l | l
  · rw [show c (Sum.inl l) = 0 from hc_inl l]; exact isIntegral_zero
  · rw [← hQ_coeff l, hQ_eq, Polynomial.coeff_C_mul]; exact hctop_int.mul (hD_int l.1)

private lemma natCard_qperp_bot {A : FiniteQuadraticModule.{u}} (hA : A.IsNondegenerate) :
    Nat.card (QPerp A ⊥) = Nat.card A := by
  have hmul := FiniteBilinearModule.IsNondegenerate.card_mul_card_orthogonalComplement
    A.toFiniteBilinearModule hA ⊥
  have hbot : Nat.card (⊥ : AddSubgroup A) = 1 := AddSubgroup.card_bot
  rw [hbot, one_mul] at hmul
  have hle : (⊥ : AddSubgroup A) ≤ HPerp A ⊥ := bot_le
  have h1 : Nat.card ((⊥ : AddSubgroup A).addSubgroupOf (HPerp A ⊥)) = 1 := by
    rw [Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hle).toEquiv, hbot]
  have hidx := ((⊥ : AddSubgroup A).addSubgroupOf (HPerp A ⊥)).card_mul_index
  rw [h1, one_mul, AddSubgroup.index_eq_card] at hidx
  have hmul' : Nat.card (HPerp A ⊥) = Nat.card A := hmul
  exact hidx.trans hmul'

private lemma vecHSign_top_add (A : FiniteQuadraticModule.{u}) (ε : ℤˣ) (η δ : A) :
    vecHSign A ⊤ ε η δ =
      expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecHSign A ⊤ ε η 0 := by
  have hv1 : vecH A ⊤ η δ = expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecH A ⊤ η 0 := by
    simpa only [zero_add] using vecH_add_mem (H := ⊤) η 0 (AddSubgroup.mem_top δ)
  have hv2 : vecH A ⊤ (-η) (-δ) =
      expCircle (-A.toFiniteBilinearModule.pairing δ η) • vecH A ⊤ (-η) 0 := by
    have h := vecH_add_mem (H := ⊤) (-η) 0 (AddSubgroup.mem_top (-δ))
    rw [FiniteBilinearModule.pairing_neg_left, FiniteBilinearModule.pairing_neg_right,
      zero_add] at h
    have hneg : - - -(A.toFiniteBilinearModule.pairing δ η) =
        -A.toFiniteBilinearModule.pairing δ η := by abel
    rwa [hneg] at h
  by_cases hη : 2 • η ∉ A.toFiniteBilinearModule.orthogonalComplement ⊤
  · have hsum_eta (x : A) : vecHSign A ⊤ ε η x =
        (√2 : ℂ)⁻¹ • (vecH A ⊤ η x + ((ε : ℤ) : ℂ) • vecH A ⊤ (-η) (-x)) := by
      cases nonempty_fintype (⊤ : AddSubgroup A)
      have h2x : 2 • x ∈ (⊤ : AddSubgroup A) := trivial
      have hneg : ∑ γ : (⊤ : AddSubgroup A),
            expCircle (A.toFiniteBilinearModule.pairing (γ : A) (-η)) • A.weilE (-x + γ) =
          ∑ γ : (⊤ : AddSubgroup A),
            expCircle (-A.toFiniteBilinearModule.pairing (2 • x + γ) η) • A.weilE (x + γ) :=
        (Fintype.sum_equiv (Equiv.addLeft (⟨2 • x, h2x⟩ : (⊤ : AddSubgroup A))) _ _ fun γ ↦ by
          simp only [Equiv.coe_addLeft, AddSubgroup.coe_add, FiniteBilinearModule.pairing_neg_right,
            show -x + (2 • x + (γ : A)) = x + γ by rw [two_nsmul]; abel]).symm
      rw [vecHSign_eq_sum_of_two_nsmul_mem ⊤ ε h2x hη, finsum_eq_sum_of_fintype,
        vecH_eq_sum, vecH_eq_sum, hneg, smul_add, smul_smul, smul_comm ((ε : ℤ) : ℂ), smul_smul,
        show (√2 : ℂ)⁻¹ * (√(Nat.card (⊤ : AddSubgroup A)) : ℂ)⁻¹ =
          (√(2 * Nat.card (⊤ : AddSubgroup A) : ℝ) : ℂ)⁻¹ by
          rw [Real.sqrt_mul (by norm_num), ofReal_mul, mul_inv],
        Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, div_eq_mul_inv]; congr 1; ring
    rw [hsum_eta δ, hsum_eta 0, show (-0 : A) = 0 from neg_zero, hv1, hv2,
      smul_comm ((ε : ℤ) : ℂ), ← smul_add, smul_comm (√2 : ℂ)⁻¹]
  · have hη_mem : 2 • η ∈ A.toFiniteBilinearModule.orthogonalComplement ⊤ := not_not.mp hη
    have hp1 : expCircle (A.toFiniteBilinearModule.pairing (2 • δ) η) =
        expCircle (A.toFiniteBilinearModule.pairing (2 • (0 : A)) η) := by
      have hp_eq : expCircle (A.toFiniteBilinearModule.pairing δ η) ^ 2 = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, A.toFiniteBilinearModule.pairing_comm,
          ← FiniteBilinearModule.pairing_nsmul_left,
          (A.toFiniteBilinearModule.mem_orthogonalComplement_iff ⊤ _).mp hη_mem δ trivial,
          AddChar.map_zero_eq_one]
      rw [FiniteBilinearModule.pairing_nsmul_left, AddChar.map_nsmul_eq_pow, hp_eq,
        smul_zero, FiniteBilinearModule.pairing_zero_left, AddChar.map_zero_eq_one]
    rw [vecHSign_eq_ite_of_mem ⊤ ε trivial hη_mem,
      vecHSign_eq_ite_of_mem ⊤ ε trivial hη_mem, hp1]
    split_ifs
    · exact hv1
    · rw [smul_zero]

private lemma oddInt_vecHMinus_k_integral {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) (k : ℕ) :
    let b := oddIntBasis hp hp_odd hθ
    ∀ i, IsIntegral ℤ (b.repr (vecHSign (oddCyclic p hp_odd θ) ⊤ (-1)
      (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0) i) := by
  intro b i
  let A := oddCyclic p hp_odd θ
  let ζ := oddZeta hp_odd θ
  let n := (p - 1) / 2
  have hζ : IsPrimitiveRoot ζ p := oddCyclic_primitiveRoot hp hp_odd hθ
  let v := vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0
  let c := b.repr v
  have hsum : v =
      (∑ l : Fin (n + 1), c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) +
        ∑ l : Fin n, c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l) := by
    conv_lhs => rw [← b.sum_repr v]
    rw [Fintype.sum_sum_type]
    congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_ <;> rw [oddIntBasis_apply]
  have hv_exp := vecHMinus_top_eq_sum_oddEigVec hp hp_odd hθ k
  have hrtP : (√(p : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos))
  have hc_inl : ∀ l : Fin (n + 1), c (Sum.inl l) = 0 :=
    oddInt_hc_inl_eq_zero hp hp_odd hθ v fun j ↦ by
      change A.weilInner (oddEigVec hp_odd θ (Sum.inl j))
        (vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0) = 0
      rw [hv_exp, weilInner_sum_right]
      exact Finset.sum_eq_zero fun m _ ↦ by
        have h0 : A.weilInner (oddEigVec hp_odd θ (Sum.inl j))
            (oddEigVec hp_odd θ (Sum.inr m)) = 0 := by
          simpa using weilInner_oddEigVec hp_odd θ (Sum.inl j) (Sum.inr m)
        rw [A.weilInner_smul_right, h0, mul_zero]
  have hsys_inr : ∀ m : Fin n,
      ∑ l : Fin n, (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ))) *
        ζ ^ (l.1 * (m.1 + 1) ^ 2) * c (Sum.inr l) =
      ζ ^ (2 * k * (m.1 + 1)) - ζ ^ (-(2 * k * (m.1 + 1) : ℤ)) := fun m ↦ by
    have hi := congrArg (A.weilInner (oddEigVec hp_odd θ (Sum.inr m))) hsum
    have hlhs : A.weilInner (oddEigVec hp_odd θ (Sum.inr m)) v =
        (√(p : ℝ) : ℂ)⁻¹ *
          (ζ ^ (2 * k * (m.1 + 1)) - ζ ^ (-(2 * k * (m.1 + 1) : ℤ))) := by
      change A.weilInner (oddEigVec hp_odd θ (Sum.inr m))
        (vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (k : ZMod p)) 0) = _
      rw [hv_exp, weilInner_sum_right]
      simp_rw [A.weilInner_smul_right]
      change ∑ x : Fin n, _ * (oddCyclic p hp_odd θ).weilInner _ _ = _
      simp_rw [weilInner_oddEigVec]
      rw [Finset.sum_eq_single m
        (fun a _ ha ↦ by rw [ite_eq_right (fun h ↦ ha (Sum.inr.inj h).symm), mul_zero])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]
      simp only [↓reduceIte, mul_one]; rfl
    have hrhs : A.weilInner (oddEigVec hp_odd θ (Sum.inr m))
          ((∑ l : Fin (n + 1), c (Sum.inl l) • oddIntVec hp_odd hθ (Sum.inl l)) +
            ∑ l : Fin n, c (Sum.inr l) • oddIntVec hp_odd hθ (Sum.inr l)) =
        (√(p : ℝ) : ℂ)⁻¹ * ∑ l : Fin n,
          (ζ ^ (2 * (m.1 + 1)) - ζ ^ (-(2 * (m.1 + 1) : ℤ))) *
            ζ ^ (l.1 * (m.1 + 1) ^ 2) * c (Sum.inr l) := by
      rw [A.weilInner_add_right, weilInner_sum_right,
        Finset.sum_eq_zero (fun l _ ↦ by rw [hc_inl l, zero_smul, A.weilInner_zero_right]),
        zero_add, weilInner_sum_right, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [A.weilInner_smul_right, oddInt_inr_inner_inr hp hp_odd hθ m l, ← pow_mul,
        mul_comm ((m.1 + 1) ^ 2) l.1]
      ring
    rw [hlhs, hrhs] at hi
    exact (mul_left_cancel₀ (inv_ne_zero hrtP) hi).symm
  have hc_inr := vandermonde_antidiag_system_integral hp hp_odd hζ k
    (fun l ↦ c (Sum.inr l)) hsys_inr
  rcases i with l | l
  · rw [show c (Sum.inl l) = 0 from hc_inl l]; exact isIntegral_zero
  · exact hc_inr l

private lemma isMilgramInverse_pos_bot {A : FiniteQuadraticModule.{u}} {l : ℤ} {ξ_l : A} {k : ℤ}
    (hcase : A.IsIsotropic ⊥ ∨ Odd l) :
    IsMilgramInverse A ⊥ l ξ_l k ↔
      (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement ⊥,
          (k * l - 1) • A.toFiniteBilinearModule.pairing γ ξ_l = 0) ∧
        (∀ γ ∈ A.toFiniteBilinearModule.orthogonalComplement ⊥,
          (k * l - 1) • A.quadratic γ = 0) ∧ (k * l - 1) • A.quadratic ξ_l = 0 := by
  change (@ite Prop (A.IsIsotropic ⊥ ∨ Odd l) (Classical.propDecidable _) _ _) ↔ _
  rw [ite_eq_left hcase]

private lemma oddIntBasis_mpS_integral {p : ℕ} (hp : p.Prime) (hp_odd : Odd p) {θ : ℤ}
    (hθ : IsCoprime (p : ℤ) θ) :
    let b := oddIntBasis hp hp_odd hθ
    let hA := (isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ
    ∀ i j, IsIntegral ℤ (b.repr (weilRep hA mpS (b j)) i) := by
  intro b hA i j
  let A := oddCyclic p hp_odd θ
  let n := (p - 1) / 2
  have hT_int := oddIntBasis_mpT_integral hp hp_odd hθ
  have hodd_vec : ∀ y : Fin (n + 1) ⊕ Fin n, b y = oddIntVec hp_odd hθ y :=
    oddIntBasis_apply hp hp_odd hθ
  have hw0_int := oddInt_weilE0_integral hp hp_odd hθ
  have hcardQ : Nat.card (QPerp A ⊥) = p := by
    rw [natCard_qperp_bot hA, natCard_oddCyclic]
  have hb0_int : ∀ x, IsIntegral ℤ (b.repr (vecH A ⊤ 0 0) x) := fun x ↦ by
    have heq : vecH A ⊤ 0 0 = b (Sum.inl ⟨0, Nat.succ_pos n⟩) := by
      dsimp only [A]; rw [hodd_vec, oddIntVec_inl]; simp
    rw [heq, b.repr_self, Finsupp.single_apply]; split_ifs
    · exact isIntegral_one
    · exact isIntegral_zero
  have htop_bot : A.toFiniteBilinearModule.orthogonalComplement ⊤ = ⊥ :=
    FiniteBilinearModule.IsNondegenerate.orthogonalComplement_top_eq_bot _ hA
  have hbot_top : A.toFiniteBilinearModule.orthogonalComplement ⊥ = ⊤ :=
    FiniteBilinearModule.orthogonalComplement_bot A.toFiniteBilinearModule
  have hbot_qiso : IsQuasiIsotropic A ⊥ := IsIsotropic.isQuasiIsotropic A.isIsotropic_bot
  rw [hodd_vec j]
  rcases j with l | l
  · refine Fin.cases ?_ (fun l' ↦ ?_) l
    · have hS0 : weilRep hA mpS (oddIntVec hp_odd hθ (Sum.inl 0)) =
          expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilE 0 := by
        rw [oddIntVec_inl, Fin.val_zero, pow_zero, Module.End.one_eq_id, LinearMap.id_apply,
          weilRep_mpS_vecH hA ⊤ 0 0, htop_bot, FiniteBilinearModule.pairing_zero_left, neg_zero,
          AddChar.map_zero_eq_one, mul_one, vecH_bot]
      rw [hS0]
      exact isIntegral_repr_smul b (isIntegral_expCircle _) hw0_int i
    · have hl_pos : 0 < l'.succ.1 := Nat.succ_pos l'.1
      have hl_lt : l'.succ.1 < p := by
        dsimp only [n] at *; obtain ⟨t, rfl⟩ := hp_odd; have := l'.2; omega
      have hcop_p : IsCoprime (l'.succ.1 : ℤ) (p : ℤ) := by
        have hnat : Nat.Coprime l'.succ.1 p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl_pos hl_lt)).symm
        exact_mod_cast hnat.isCoprime
      have hcop : IsCoprime (l'.succ.1 : ℤ) (Nat.card (QPerp A ⊥) : ℤ) := by
        rwa [hcardQ]
      obtain ⟨k, c, hkc⟩ := hcop_p
      have hk_mil : IsMilgramInverse A ⊥ (l'.succ.1 : ℤ) 0 k := by
        rw [isMilgramInverse_pos_bot (Or.inl A.isIsotropic_bot)]
        refine ⟨fun γ _ ↦ by simp, fun γ _ ↦ ?_, by simp⟩
        have hkl : k * (l'.succ.1 : ℤ) - 1 = -(c * p) := by linarith
        have hpq : p • A.quadratic γ = 0 := by
          have h := A.natCard_nsmul_quadratic_of_odd (by
            dsimp only [A]; rw [natCard_oddCyclic]; exact hp_odd) γ
          rwa [show Nat.card A = p from by dsimp only [A]; rw [natCard_oddCyclic]] at h
        rw [hkl, neg_zsmul, mul_zsmul, natCast_zsmul, hpq, smul_zero, neg_zero]
      have hact := weilRep_mpS_mul_mpT_zpow_vecH_perp hA hbot_qiso hcop
        (fun _ hγ ↦ by rw [AddSubgroup.mem_bot.mp hγ]; simp) hk_mil 0 0
      rw [hbot_top, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, zpow_natCast,
        map_pow] at hact
      have hlhs : (weilRep hA mpT ^ l'.succ.1) (vecH A ⊤ 0 0) =
          oddIntVec hp_odd hθ (Sum.inl l'.succ) := rfl
      rw [hlhs, show ((k * (l'.succ.1 : ℤ) - 1) • (0 : A) + k • 0) = 0 by simp,
        show ((0 : A) + (l'.succ.1 : ℤ) • 0 + 0) = 0 by simp] at hact
      rw [hact]
      obtain ⟨r, hr⟩ := weilRep_mpT_zpow_eq_pow hA (-k)
      rw [hr]
      refine isIntegral_repr_smul b ((isIntegral_expCircle _).mul (isIntegral_expCircle _))
        (fun x ↦ isIntegral_repr_pow_basis b hT_int hb0_int r x) i
  · have hn_pos : 0 < n := by
      have := hp.two_le; dsimp only [n]; obtain ⟨t, rfl⟩ := hp_odd; omega
    have hnot_perp : (2 : ℕ) • oddZModEquivCarrier hp_odd θ (1 : ZMod p) ∉
        A.toFiniteBilinearModule.orthogonalComplement ⊤ := by
      rw [htop_bot, AddSubgroup.mem_bot]
      intro h2
      have h1ne : (1 : ZMod p) ≠ 0 := by
        have : NeZero p := ⟨hp.ne_zero⟩; have : Fact p.Prime := ⟨hp⟩; exact one_ne_zero
      have h2z : (2 : ℕ) • (1 : ZMod p) = 0 := (oddZModEquivCarrier hp_odd θ).injective <| by
        rw [map_nsmul, map_zero]; exact h2
      have h2m : (2 : ZMod p) = 0 := by simpa [two_nsmul, two_mul] using h2z
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h2m
      have := Nat.le_of_dvd (by decide) hd
      obtain ⟨t, rfl⟩ := hp_odd; omega
    by_cases hl0 : l.1 = 0
    · have hv_eq : oddIntVec hp_odd hθ (Sum.inr l) =
          (√2 : ℂ)⁻¹ • (vecH A ⊤ (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0 +
            (-1 : ℂ) • vecH A ⊤ (-oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0) := by
        rw [oddIntVec_inr, hl0, pow_zero, Module.End.one_eq_id,
          LinearMap.id_apply]
        cases nonempty_fintype (⊤ : AddSubgroup A)
        have h20 : (2 : ℕ) • (0 : A) ∈ (⊤ : AddSubgroup A) := trivial
        have hneg : ∑ γ : (⊤ : AddSubgroup A),
              expCircle (A.toFiniteBilinearModule.pairing (γ : A)
                (-oddZModEquivCarrier hp_odd θ (1 : ZMod p))) • A.weilE (0 + γ) =
            ∑ γ : (⊤ : AddSubgroup A),
              expCircle (-A.toFiniteBilinearModule.pairing ((2 : ℕ) • (0 : A) + γ)
                (oddZModEquivCarrier hp_odd θ (1 : ZMod p))) • A.weilE (0 + γ) :=
          Finset.sum_congr rfl fun γ _ ↦ by simp
        rw [vecHSign_eq_sum_of_two_nsmul_mem ⊤ (-1) h20 hnot_perp, finsum_eq_sum_of_fintype,
          vecH_eq_sum, vecH_eq_sum, hneg, smul_add, smul_smul, smul_comm (-1 : ℂ),
          smul_smul, show (√2 : ℂ)⁻¹ * (√(Nat.card (⊤ : AddSubgroup A)) : ℂ)⁻¹ =
            (√(2 * Nat.card (⊤ : AddSubgroup A) : ℝ) : ℂ)⁻¹ by
            rw [Real.sqrt_mul (by norm_num), ofReal_mul, mul_inv],
          Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [smul_smul, smul_smul, smul_smul, ← add_smul, div_eq_mul_inv]
        congr 1
        · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]; ring
      have hS_pos := weilRep_mpS_vecH hA ⊤ (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0
      have hS_neg := weilRep_mpS_vecH hA ⊤ (-oddZModEquivCarrier hp_odd θ (1 : ZMod p)) 0
      rw [htop_bot, FiniteBilinearModule.pairing_zero_left, neg_zero, AddChar.map_zero_eq_one,
        mul_one, vecH_bot] at hS_pos hS_neg
      have heig_eq :
          (√2 : ℂ)⁻¹ •
              (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) •
                  A.weilE (oddZModEquivCarrier hp_odd θ (1 : ZMod p)) +
                (-1 : ℂ) • (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) •
                  A.weilE (-oddZModEquivCarrier hp_odd θ (1 : ZMod p)))) =
            expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) •
              oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩) := by
        rw [oddEigVec_inr hp_odd θ ⟨0, hn_pos⟩]
        dsimp only
        rw [zero_add, Nat.cast_one]
        ext x
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        ring
      have hS_v : weilRep hA mpS (oddIntVec hp_odd hθ (Sum.inr l)) =
          expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) •
            oddEigVec hp_odd θ (Sum.inr ⟨0, hn_pos⟩) := by
        rw [hv_eq]
        dsimp only [A] at heig_eq ⊢
        rw [map_smul, map_add, map_smul, hS_pos, hS_neg, heig_eq]
      dsimp only [A] at hS_v ⊢
      rw [hS_v]
      exact isIntegral_repr_smul b (isIntegral_expCircle _)
        (oddInt_eig_inr0_integral hp hp_odd hθ hn_pos) i
    · have hl_pos : 0 < l.1 := Nat.pos_of_ne_zero hl0
      have hl_lt : l.1 < p := by
        dsimp only [n] at *; obtain ⟨t, rfl⟩ := hp_odd; have := l.2; omega
      have hcop_p : IsCoprime (l.1 : ℤ) (p : ℤ) := by
        have hnat : Nat.Coprime l.1 p :=
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl_pos hl_lt)).symm
        exact_mod_cast hnat.isCoprime
      have hcop : IsCoprime (l.1 : ℤ) (Nat.card (QPerp A ⊥) : ℤ) := by rwa [hcardQ]
      obtain ⟨k, c, hkc⟩ := hcop_p
      have hk_mil : IsMilgramInverse A ⊥ (l.1 : ℤ) 0 k := by
        rw [isMilgramInverse_pos_bot (Or.inl A.isIsotropic_bot)]
        refine ⟨fun γ _ ↦ by simp, fun γ _ ↦ ?_, by simp⟩
        have hkl : k * (l.1 : ℤ) - 1 = -(c * p) := by linarith
        have hpq : p • A.quadratic γ = 0 := by
          have h := A.natCard_nsmul_quadratic_of_odd (by
            dsimp only [A]; rw [natCard_oddCyclic]; exact hp_odd) γ
          rwa [show Nat.card A = p from by dsimp only [A]; rw [natCard_oddCyclic]] at h
        rw [hkl, neg_zsmul, mul_zsmul, natCast_zsmul, hpq, smul_zero, neg_zero]
      let e1 := oddZModEquivCarrier hp_odd θ (1 : ZMod p)
      have hact := weilRep_mpS_mul_mpT_zpow_vecHSign_perp hA hbot_qiso hcop
        (fun _ hγ ↦ by rw [AddSubgroup.mem_bot.mp hγ]; simp) hk_mil (-1) e1 0
      rw [show HPerp A ⊥ = A.toFiniteBilinearModule.orthogonalComplement ⊥ from rfl, hbot_top,
        map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply, zpow_natCast, map_pow] at hact
      have hlhs : (weilRep hA mpT ^ l.1) (vecHSign A ⊤ (-1) e1 0) =
          oddIntVec hp_odd hθ (Sum.inr l) := rfl
      rw [hlhs, show ((k * (l.1 : ℤ) - 1) • (0 : A) + k • e1) = k • e1 by simp,
        show (e1 + (l.1 : ℤ) • (0 : A) + 0) = e1 by simp,
        vecHSign_top_add A (-1) (k • e1) e1, map_smul, smul_smul] at hact
      have hke1 : vecHSign A ⊤ (-1) (k • e1) 0 =
          vecHSign A ⊤ (-1) (oddZModEquivCarrier hp_odd θ (((k % p).natAbs : ℕ) : ZMod p)) 0 := by
        congr 2
        have hk_eq : k • (1 : ZMod p) = ((k % (p : ℤ)).natAbs : ZMod p) := by
          have hnn := Int.emod_nonneg k (Int.natCast_ne_zero.mpr hp.ne_zero)
          rw [zsmul_one, ← ZMod.intCast_mod k p, ← Int.natAbs_of_nonneg hnn]
          simp
        calc k • e1 = oddZModEquivCarrier hp_odd θ (k • (1 : ZMod p)) :=
              (map_zsmul (oddZModEquivCarrier hp_odd θ) k (1 : ZMod p)).symm
          _ = oddZModEquivCarrier hp_odd θ (((k % p).natAbs : ℕ) : ZMod p) :=
              congrArg (oddZModEquivCarrier hp_odd θ) hk_eq
      rw [hact, hke1]
      obtain ⟨r, hr⟩ := weilRep_mpT_zpow_eq_pow hA (-k)
      rw [hr]
      refine isIntegral_repr_smul b
        (((isIntegral_expCircle _).mul (isIntegral_expCircle _)).mul (isIntegral_expCircle _))
        (fun x ↦ isIntegral_repr_pow_basis b hT_int
          (oddInt_vecHMinus_k_integral hp hp_odd hθ (k % p).natAbs) r x) i

/-- **Lemma 4.5 (`\label{irrodd}`)**: for any odd prime `p` and `θ` coprime to `p`,
the irreducible-type odd prime cyclic module `oddCyclic p hp_odd θ` admits an integral
Weil basis (realized concretely by `oddIntBasis hp hp_odd hθ`). -/
theorem oddCyclic_prime_hasIntegralWeilBasis {p : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    {θ : ℤ} (hθ : IsCoprime (p : ℤ) θ) :
    HasIntegralWeilBasis (oddCyclic p hp_odd θ)
      ((isNondegenerate_oddCyclic_iff p hp_odd θ).mpr hθ) :=
  hasIntegralWeilBasis_of_mpS_mpT (oddIntBasis hp hp_odd hθ)
    (oddIntBasis_mpS_integral hp hp_odd hθ)
    (oddIntBasis_mpT_integral hp hp_odd hθ)

end OddPrimeIntegralBasis

end Papers.arxiv_2106_03247
