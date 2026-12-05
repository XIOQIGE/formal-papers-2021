module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyung Kyu Jun, "On the non primality of
   certain symmetric ideals", arXiv:2112.10207, https://arxiv.org/abs/2112.10207. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Parity
public import Papers.arxiv_2112_10207.OddDimensionBound

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-!
# Odd-Exponent Equivariant Primality of Symmetric Difference Ideals

This module completes the Nagpal–Snowden proof that the symmetric difference-power ideal
$I(N) = \langle (x_i - x_j)^N \rangle$ in $k[x_0, x_1, \dots]$ is $\mathfrak{S}_\infty$-prime
whenever $N$ is odd and $k$ is a field of characteristic zero:

1. **Total partial derivation and lower dimension bound**: using the total derivation
   $D = \sum_{j = 0}^n \partial / \partial X_j$ on $k[X_0, \dots, X_n]$, we show that
   $\ker(D : k[X_0, \dots, X_n] / \langle X_j^{m + 1} \rangle \to
   k[X_0, \dots, X_n] / \langle X_j^m \rangle)$ lies in the image of `phiBarQuot k n m`,
   forcing $\dim_k \mathrm{im}(\mathrm{phiBarQuot}) \ge (m + 1)^{n + 1} - m^{n + 1}$.
2. **Injectivity of `phiBarQuot` and odd-exponent $\mathfrak{S}_\infty$-primality**: combining the
   lower bound with `finrank_localDiffQuot_le` from `OddDimensionBound`, we deduce
   $\ker(\mathrm{phiBarAlg}) \subseteq \mathrm{localDiffIdeal}$, hence
   $\ker(\mathrm{phiOdd}) = I(2m + 1)$, and conclude `isSPrime_symmetricDiffIdeal_of_odd`.

## Main declarations

* `Papers.«arxiv-2112.10207».ker_phiBarAlg_le_localDiffIdeal`: injectivity of `phiBarQuot`,
  establishing `phiBarAlg k n m c = 0 → c ∈ localDiffIdeal k n m`.
* `Papers.«arxiv-2112.10207».isSPrime_symmetricDiffIdeal_of_odd`: for any odd natural number `N`
  and characteristic-zero field `k`, `symmetricDiffIdeal k N` is $\mathfrak{S}_\infty$-prime.

## Source correspondence

* `main.tex` (`arXiv:2112.10207v1`), Section 1.1
  (`\label{theorem:NS}`, odd direction via Nagpal–Snowden [NS21]):
  `ker_phiBarAlg_le_localDiffIdeal`, `isSPrime_symmetricDiffIdeal_of_odd`.
-/

public section

namespace Papers.arxiv_2112_10207

/-! ### Total Partial Derivation and Lower Dimension Bound -/

private noncomputable def totalPDeriv (k : Type*) [CommRing k] (n : ℕ) :
    MvPolynomial (Fin (n + 1)) k →ₗ[k] MvPolynomial (Fin (n + 1)) k :=
  ∑ i : Fin (n + 1), (MvPolynomial.pderiv i).toLinearMap

private theorem totalPDeriv_X {k : Type*} [CommRing k] {n : ℕ} (j : Fin (n + 1)) :
    totalPDeriv k n (MvPolynomial.X j) = 1 := by
  simp only [totalPDeriv, LinearMap.sum_apply, Derivation.coeFn_coe]
  rw [Finset.sum_eq_single j]
  · exact MvPolynomial.pderiv_X_self j
  · intro i _ hij; exact MvPolynomial.pderiv_X_of_ne hij.symm
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem totalPDeriv_mul {k : Type*} [CommRing k] {n : ℕ}
    (f g : MvPolynomial (Fin (n + 1)) k) :
    totalPDeriv k n (f * g) = totalPDeriv k n f * g + f * totalPDeriv k n g := by
  simp only [totalPDeriv, LinearMap.sum_apply, Derivation.coeFn_coe, MvPolynomial.pderiv_mul,
    Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]

private theorem totalPDeriv_X_pow {k : Type*} [CommRing k] {n : ℕ} (j : Fin (n + 1)) (r : ℕ) :
    totalPDeriv k n (MvPolynomial.X j ^ r) = (r : k) • MvPolynomial.X j ^ (r - 1) := by
  simp only [totalPDeriv, LinearMap.sum_apply, Derivation.coeFn_coe]
  rw [Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, MvPolynomial.C_eq_natCast]
  · intro i _ hij; rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne hij.symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem totalPDeriv_mem_finTruncIdeal {k : Type*} [CommRing k] {n m : ℕ}
    {f : MvPolynomial (Fin (n + 1)) k} (hf : f ∈ finTruncIdeal k (n + 1) (m + 1)) :
    totalPDeriv k n f ∈ finTruncIdeal k (n + 1) m := by
  have hsub := finTruncIdeal_succ_le k (n + 1) m
  refine finTruncIdeal_induction (k := k) (r := n + 1) (d := m + 1)
    (P := fun x ↦ totalPDeriv k n x ∈ finTruncIdeal k (n + 1) m) ?_ (by simp) ?_ ?_ hf
  · intro j
    rw [totalPDeriv_X_pow, Nat.add_sub_cancel, Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (pow_X_mem_finTruncIdeal k (n + 1) m j)
  · intro x y hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
  · intro a x hx_m1 hx
    rw [totalPDeriv_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hsub hx_m1)) (Ideal.mul_mem_left _ _ hx)

private noncomputable def quotTotalPDeriv (k : Type*) [CommRing k] (n m : ℕ) :
    (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) (m + 1)) →ₗ[k]
      (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) m) :=
  Submodule.liftQ ((finTruncIdeal k (n + 1) (m + 1)).restrictScalars k)
    ((Ideal.Quotient.mkₐ k (finTruncIdeal k (n + 1) m)).toLinearMap.comp (totalPDeriv k n))
    fun _ hf ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (totalPDeriv_mem_finTruncIdeal hf)

private theorem exists_totalPDeriv_eq_of_mem_finTruncIdeal {k : Type*} [Field k] [CharZero k]
    {n m : ℕ} {u : MvPolynomial (Fin (n + 1)) k} (hu : u ∈ finTruncIdeal k (n + 1) m) :
    ∃ h ∈ finTruncIdeal k (n + 1) (m + 1), totalPDeriv k n h = u := by
  have hmon : ∀ d : ℕ, ∀ e : Fin (n + 1) →₀ ℕ, (∑ b : Fin (n + 1), e b) = d →
      ∀ (c : k) (i : Fin (n + 1)) (r : ℕ), m ≤ r →
        ∃ h ∈ finTruncIdeal k (n + 1) (m + 1),
          totalPDeriv k n h = MvPolynomial.monomial e c * MvPolynomial.X i ^ r := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro e hd c i r hr
      let inv_r : k := (r + 1 : k)⁻¹
      have hr_ne : (r + 1 : k) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      let h₀ : MvPolynomial (Fin (n + 1)) k :=
        inv_r • (MvPolynomial.monomial e c * MvPolynomial.X i ^ (r + 1))
      have hh₀_mem : h₀ ∈ finTruncIdeal k (n + 1) (m + 1) := by
        dsimp only [h₀]
        rw [Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (monomial_mul_pow_X_mem_finTruncIdeal k e c i (by omega))
      have hex_a : ∀ a : Fin (n + 1),
          ∃ ha ∈ finTruncIdeal k (n + 1) (m + 1),
            totalPDeriv k n ha =
              inv_r • (MvPolynomial.pderiv a (MvPolynomial.monomial e c) *
                MvPolynomial.X i ^ (r + 1)) := by
        intro a
        rw [MvPolynomial.pderiv_monomial]
        by_cases hea : e a = 0
        · refine ⟨0, Ideal.zero_mem _, ?_⟩
          simp [hea]
        · have hdeg_lt :
              (∑ b : Fin (n + 1), ((e - Finsupp.single a 1 : Fin (n + 1) →₀ ℕ) b)) < d := by
            rw [← hd]
            refine Finset.sum_lt_sum (fun b _ ↦ Nat.sub_le _ _) ⟨a, Finset.mem_univ a, ?_⟩
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
          obtain ⟨ha, hha_mem, hha_eq⟩ := ihd _ hdeg_lt (e - Finsupp.single a 1) rfl
            (inv_r * (c * (e a : k))) i (r + 1) (by omega)
          refine ⟨ha, hha_mem, ?_⟩
          rw [hha_eq, ← smul_mul_assoc, MvPolynomial.smul_monomial, smul_eq_mul]
      choose ha hha_mem hha_eq using hex_a
      refine ⟨h₀ - ∑ a : Fin (n + 1), ha a,
        Ideal.sub_mem _ hh₀_mem (Ideal.sum_mem _ fun a _ ↦ hha_mem a), ?_⟩
      rw [map_sub, map_sum]
      simp_rw [hha_eq]
      dsimp only [h₀, inv_r]
      rw [LinearMap.map_smul, totalPDeriv_mul, totalPDeriv_X_pow, Nat.add_sub_cancel, smul_add,
        mul_smul_comm, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ hr_ne, one_smul]
      have hsum_eq :
          (∑ a : Fin (n + 1),
              (r + 1 : k)⁻¹ • (MvPolynomial.pderiv a (MvPolynomial.monomial e c) *
                MvPolynomial.X i ^ (r + 1))) =
            (r + 1 : k)⁻¹ • (totalPDeriv k n (MvPolynomial.monomial e c) *
              MvPolynomial.X i ^ (r + 1)) := by
        dsimp only [totalPDeriv]
        rw [LinearMap.sum_apply, Finset.sum_mul, Finset.smul_sum]
        rfl
      rw [hsum_eq]
      exact add_sub_cancel_left _ _
  have hpoly : ∀ (g : MvPolynomial (Fin (n + 1)) k) (i : Fin (n + 1)),
      ∃ h ∈ finTruncIdeal k (n + 1) (m + 1), totalPDeriv k n h = g * MvPolynomial.X i ^ m := by
    intro g i
    induction g using MvPolynomial.induction_on' with
    | monomial e c => exact hmon _ e rfl c i m le_rfl
    | add p q hp hq =>
      obtain ⟨hp', hpm, hpe⟩ := hp; obtain ⟨hq', hqm, hqe⟩ := hq
      exact ⟨hp' + hq', Ideal.add_mem _ hpm hqm, by rw [map_add, hpe, hqe, add_mul]⟩
  suffices hgen : ∀ a : MvPolynomial (Fin (n + 1)) k,
      ∃ h ∈ finTruncIdeal k (n + 1) (m + 1), totalPDeriv k n h = a * u by
    simpa using hgen 1
  refine finTruncIdeal_induction (k := k) (r := n + 1) (d := m)
    (P := fun v ↦ ∀ a : MvPolynomial (Fin (n + 1)) k,
      ∃ h ∈ finTruncIdeal k (n + 1) (m + 1), totalPDeriv k n h = a * v)
    (fun i a ↦ hpoly a i) (fun _ ↦ ⟨0, Ideal.zero_mem _, by simp⟩) ?_ ?_ hu
  · intro x y hx hy a
    obtain ⟨hx', hxm, hxe⟩ := hx a; obtain ⟨hy', hym, hye⟩ := hy a
    exact ⟨hx' + hy', Ideal.add_mem _ hxm hym, by rw [map_add, hxe, hye, mul_add]⟩
  · intro b x _ hx a
    obtain ⟨h, hm, he⟩ := hx (a * b)
    exact ⟨h, hm, by simpa [mul_assoc] using he⟩

private theorem mem_range_phiBarRaw_of_totalPDeriv_eq_zero {k : Type*} [Field k] [CharZero k]
    {n : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (hp : totalPDeriv k n p = 0) :
    p ∈ AlgHom.range (phiBarRaw k n) := by
  let F : MvPolynomial (Fin (n + 1)) k →ₐ[k] Polynomial (MvPolynomial (Fin n) k) :=
    (MvPolynomial.finSuccEquiv k n).toAlgHom.comp (shiftToDiff k n)
  have hderiv : ∀ q : MvPolynomial (Fin (n + 1)) k,
      F (totalPDeriv k n q) = Polynomial.derivative (F q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have hc0 : totalPDeriv k n (MvPolynomial.C c) = 0 := by simp [totalPDeriv]
      rw [hc0, map_zero]
      dsimp only [F]
      rw [AlgHom.comp_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      simp
    | add a b ha hb => simp [map_add, ha, hb]
    | mul_X a i ha =>
      rw [totalPDeriv_mul, totalPDeriv_X, mul_one, map_add, map_mul, ha, map_mul,
        Polynomial.derivative_mul]
      have hFi : Polynomial.derivative (F (MvPolynomial.X i)) = 1 := by
        dsimp only [F]
        rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
        refine Fin.cases ?_ ?_ i
        · simp [shiftToDiff_X_zero, MvPolynomial.finSuccEquiv_X_zero]
        · intro j
          simp [shiftToDiff_X_succ, MvPolynomial.finSuccEquiv_X_succ,
            MvPolynomial.finSuccEquiv_X_zero]
      rw [hFi, mul_one]
  let Q : Polynomial (MvPolynomial (Fin n) k) := F p
  have hQ_deriv : Polynomial.derivative Q = 0 := by
    rw [← hderiv p, hp, map_zero]
  have hQ_eq : Q = Polynomial.C (Q.coeff 0) := by
    ext d
    rcases d with _ | d
    · simp
    · simp only [Polynomial.coeff_C_succ]
      have hcd := congrArg (fun r ↦ r.coeff d) hQ_deriv
      simp only [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hcd
      have hne : ((d : k) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
      have hmul : Q.coeff (d + 1) * MvPolynomial.C ((d : k) + 1) = 0 := by
        simpa [map_add, map_one] using hcd
      have hcancel := congrArg (· * MvPolynomial.C ((d : k) + 1)⁻¹) hmul
      have hq0 : Q.coeff (d + 1) = 0 := by
        simp only [mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hne, map_one, mul_one,
          zero_mul] at hcancel
        exact hcancel
      rw [hq0, AddMonoidAlgebra.coeff_zero]
  refine ⟨Q.coeff 0, ?_⟩
  calc
    phiBarRaw k n (Q.coeff 0) =
        unshiftFromDiff k n ((MvPolynomial.finSuccEquiv k n).symm (Polynomial.C (Q.coeff 0))) :=
      (unshiftFromDiff_finSuccEquiv_symm_C (Q.coeff 0)).symm
    _ = unshiftFromDiff k n ((MvPolynomial.finSuccEquiv k n).symm Q) := by rw [← hQ_eq]
    _ = unshiftFromDiff k n (shiftToDiff k n p) := by
      dsimp only [Q, F]; rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    _ = p := unshiftFromDiff_shiftToDiff p

private theorem ker_quotTotalPDeriv_le_range_phiBarQuot (k : Type*) [Field k] [CharZero k]
    (n m : ℕ) :
    LinearMap.ker (quotTotalPDeriv k n m) ≤ LinearMap.range (phiBarQuot k n m) := by
  intro x hx
  rw [LinearMap.mem_ker] at hx
  refine Submodule.Quotient.induction_on _ x (fun f hx ↦ ?_) hx
  have hx' : Ideal.Quotient.mk (finTruncIdeal k (n + 1) m) (totalPDeriv k n f) = 0 := hx
  have hf_mem : totalPDeriv k n f ∈ finTruncIdeal k (n + 1) m :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx'
  obtain ⟨h, hh_mem, hh_eq⟩ := exists_totalPDeriv_eq_of_mem_finTruncIdeal hf_mem
  have hsub_zero : totalPDeriv k n (f - h) = 0 := by rw [map_sub, hh_eq, sub_self]
  obtain ⟨c, hc⟩ := mem_range_phiBarRaw_of_totalPDeriv_eq_zero hsub_zero
  change phiBarRaw k n c = f - h at hc
  refine ⟨Ideal.Quotient.mk (localDiffIdeal k n m) c, ?_⟩
  change phiBarQuot k n m (Ideal.Quotient.mk (localDiffIdeal k n m) c) =
    Ideal.Quotient.mk (finTruncIdeal k (n + 1) (m + 1)) f
  rw [phiBarQuot_apply, phiBarAlg_apply, hc, Ideal.Quotient.eq]
  simpa using Submodule.neg_mem _ hh_mem

/-! ### Kernel of `phiBarAlg` and Odd-Exponent $\mathfrak{S}_\infty$-Primality -/

/-- Over any characteristic-zero field `k`, the kernel of `phiBarAlg k n m` is contained in
`localDiffIdeal k n m`. -/
theorem ker_phiBarAlg_le_localDiffIdeal (k : Type*) [Field k] [CharZero k] (n m : ℕ)
    {c : MvPolynomial (Fin n) k} (hc : phiBarAlg k n m c = 0) :
    c ∈ localDiffIdeal k n m := by
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (quotTotalPDeriv k n m)
  have hrange_le :
      Module.finrank k (LinearMap.range (quotTotalPDeriv k n m)) ≤ m ^ (n + 1) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hsub : Subsingleton (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) 0) := by
        refine subsingleton_iff.mpr fun x y ↦ ?_
        refine Submodule.Quotient.induction_on _ x fun f ↦ ?_
        refine Submodule.Quotient.induction_on _ y fun g ↦ ?_
        change Ideal.Quotient.mk (finTruncIdeal k (n + 1) 0) f =
          Ideal.Quotient.mk (finTruncIdeal k (n + 1) 0) g
        rw [Ideal.Quotient.eq]
        have h1 : (1 : MvPolynomial (Fin (n + 1)) k) ∈ finTruncIdeal k (n + 1) 0 := by
          simpa using pow_X_mem_finTruncIdeal k (n + 1) 0 0
        simpa using Ideal.mul_mem_left _ (f - g) h1
      have hsub_r : Subsingleton (LinearMap.range (quotTotalPDeriv k n 0)) :=
        Function.Injective.subsingleton Subtype.val_injective
      have hbot : LinearMap.range (quotTotalPDeriv k n 0) = ⊥ :=
        eq_bot_iff.mpr fun y _ ↦ Subsingleton.elim y 0
      rw [hbot, finrank_bot]
      exact Nat.zero_le _
    · calc
        Module.finrank k (LinearMap.range (quotTotalPDeriv k n m)) ≤
            Module.finrank k (MvPolynomial (Fin (n + 1)) k ⧸ finTruncIdeal k (n + 1) m) :=
          Submodule.finrank_le _
        _ = m ^ (n + 1) := finrank_finTruncQuot k (n + 1) m
  rw [finrank_finTruncQuot k (n + 1) (m + 1)] at hrn1
  have hker_ge :
      (m + 1) ^ (n + 1) - m ^ (n + 1) ≤
        Module.finrank k (LinearMap.ker (quotTotalPDeriv k n m)) := by omega
  have hphi_ge :
      (m + 1) ^ (n + 1) - m ^ (n + 1) ≤
        Module.finrank k (LinearMap.range (phiBarQuot k n m)) :=
    hker_ge.trans (Submodule.finrank_mono (ker_quotTotalPDeriv_le_range_phiBarQuot k n m))
  have : Module.Finite k (MvPolynomial (Fin n) k ⧸ localDiffIdeal k n m) :=
    moduleFinite_localDiffQuot k n m
  have hrn2 := LinearMap.finrank_range_add_finrank_ker (phiBarQuot k n m)
  have hquot_le := finrank_localDiffQuot_le k n m
  have hker_zero : Module.finrank k (LinearMap.ker (phiBarQuot k n m)) = 0 := by omega
  have hker_bot : LinearMap.ker (phiBarQuot k n m) = ⊥ := Submodule.finrank_eq_zero.mp hker_zero
  have hmem_ker :
      Ideal.Quotient.mk (localDiffIdeal k n m) c ∈ LinearMap.ker (phiBarQuot k n m) := by
    rw [LinearMap.mem_ker, phiBarQuot_apply]
    exact hc
  rw [hker_bot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem_ker
  exact hmem_ker

/-- Over a field of characteristic zero, the symmetric difference-power ideal $I(N)$ is
$\mathfrak{S}$-prime for every odd natural number $N$. -/
theorem isSPrime_symmetricDiffIdeal_of_odd (k : Type*) [Field k] [CharZero k] {N : ℕ}
    (hN : Odd N) :
    IsSPrime (symmetricDiffIdeal k N) := by
  obtain ⟨m, rfl⟩ := hN
  rw [isSPrime_iff]
  refine ⟨symmetricDiffIdeal_ne_top k (by omega), isSIdeal_symmetricDiffIdeal k (2 * m + 1), ?_⟩
  intro f g hfg
  by_contra hnot
  push Not at hnot
  obtain ⟨hf, hg⟩ := hnot
  have hker_iff : ∀ p : MvPolynomial ℕ k,
      phiOdd k m p = 0 ↔ p ∈ symmetricDiffIdeal k (2 * m + 1) := fun p ↦
    ⟨ker_phiOdd_le_symmetricDiffIdeal_of_ker_phiBar fun n _ hc ↦
      ker_phiBarAlg_le_localDiffIdeal k n m hc,
      fun hp ↦ symmetricDiffIdeal_le_ker_phiOdd k m hp⟩
  have hf_ne : phiOdd k m f ≠ 0 := fun h0 ↦ hf ((hker_iff f).mp h0)
  have hg_ne : phiOdd k m g ≠ 0 := fun h0 ↦ hg ((hker_iff g).mp h0)
  obtain ⟨σ, hσ, hmul_ne⟩ := exists_finitary_mul_phiOdd_ne_zero k m hf_ne hg_ne
  exact hmul_ne ((hker_iff _).mpr (hfg σ hσ))

end Papers.arxiv_2112_10207
