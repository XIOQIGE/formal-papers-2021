module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.FixedIdeals
public import Papers.arxiv_2110_12872.IrredDivisorOrders

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Int

/-!
# Maximal Ideal Criterion and Finite Common Divisors in $\mathfrak{A}$

This module formalizes the $m(f) = 1$ maximal-ideal criterion and finite common-divisor
property in $\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`), corresponding to
Lemma 3.2 (`main.tex:162-164`), Theorem 3.3 (``, `main.tex:178-180`), and
Corollary 3.4 (``, `main.tex:187-189`) of Béchir Amri, *On the structure of the ring of
integer-valued entire functions* (`arXiv:2110.12872`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.exists_coprime_of_isMaximal_of_not_mem`
* `IntValuedEntire.exists_supOrderIrred_eq_one_of_isMaximal`
* `IntValuedEntire.isMaximal_iff_exists_supOrderIrred_eq_one`
* `IntValuedEntire.exists_dvd_mem_of_isMaximal`
* `IntValuedEntire.exists_common_divisor_with_supOrderIrred_of_isMaximal`

## Source correspondence

Corresponds to Section 3 (`main.tex:162-194`) of `arXiv:2110.12872`:
* Lemma 3.2 (`main.tex:162-164`): `IntValuedEntire.exists_supOrderIrred_eq_one_of_isMaximal`.
* Theorem 3.3 (``, `main.tex:178-180`):
  `IntValuedEntire.isMaximal_iff_exists_supOrderIrred_eq_one`.
* Corollary 3.4 (``, `main.tex:187-189`):
  `IntValuedEntire.exists_dvd_mem_of_isMaximal`,
  `IntValuedEntire.exists_common_divisor_with_supOrderIrred_of_isMaximal`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section MaximalCriterion

private lemma nat_prime_natAbs_of_prime {p : ℤ} (hp : Prime p) : Nat.Prime p.natAbs :=
  Nat.prime_iff_prime_int.mpr (Associated.prime (Int.associated_natAbs p) hp)

/-- Helper: in any maximal ideal $M$ of $\mathfrak{A}$ and $c \notin M$, there exist
$u \in \mathfrak{A}$ and $m \in M$ with $u c + m = 1$. -/
theorem exists_coprime_of_isMaximal_of_not_mem {M : Ideal IntValuedEntire}
    (hM : M.IsMaximal) {c : IntValuedEntire} (hc : c ∉ M) :
    ∃ u : IntValuedEntire, ∃ m ∈ M, u * c + m = 1 := by
  have htop : Ideal.span {c} ⊔ M = ⊤ := by
    by_contra hne
    exact hc ((hM.eq_of_le hne le_sup_right).symm ▸
      le_sup_left (a := Ideal.span {c}) (b := M) (Ideal.mem_span_singleton_self c))
  have h1 : (1 : IntValuedEntire) ∈ Ideal.span {c} ⊔ M := htop ▸ Submodule.mem_top
  obtain ⟨x, hx, m, hm, hxm⟩ := Submodule.mem_sup.mp h1
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hx
  exact ⟨u, m, hm, by rw [mul_comm]; exact hxm⟩

private lemma exists_mem_forall_int_ne_zero_of_isMaximal {M : Ideal IntValuedEntire}
    (hM : M.IsMaximal) : ∃ f ∈ M, ∀ n : ℤ, f (n : ℂ) ≠ 0 := by
  by_cases h2 : ((2 : ℕ) : IntValuedEntire) ∈ M
  · have h3 : ((3 : ℕ) : IntValuedEntire) ∉ M := fun h3 ↦
      hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
        have hsub : ((3 : ℕ) : IntValuedEntire) - ((2 : ℕ) : IntValuedEntire) = 1 := by
          ext z; rw [sub_apply, natCast_apply, natCast_apply, one_apply]; norm_num
        rw [← hsub]
        exact M.sub_mem h3 h2))
    obtain ⟨_, f, hfM, hgf⟩ := exists_coprime_of_isMaximal_of_not_mem hM h3
    refine ⟨f, hfM, fun n hn0 ↦ ?_⟩
    have h1 := congrArg (fun u : IntValuedEntire ↦ u.intVal n) hgf
    rw [intVal_add, intVal_mul, intVal_natCast, intVal_eq_zero_iff.mpr hn0, add_zero, intVal_one]
      at h1
    omega
  · obtain ⟨_, f, hfM, hgf⟩ := exists_coprime_of_isMaximal_of_not_mem hM h2
    refine ⟨f, hfM, fun n hn0 ↦ ?_⟩
    have h1 := congrArg (fun u : IntValuedEntire ↦ u.intVal n) hgf
    rw [intVal_add, intVal_mul, intVal_natCast, intVal_eq_zero_iff.mpr hn0, add_zero, intVal_one]
      at h1
    omega

/-- **Lemma 3.2** (`arXiv:2110.12872`): every (proper) maximal ideal $M$ of $\mathfrak{A}$
contains an element $f$ with $m(f) = 1$. -/
theorem exists_supOrderIrred_eq_one_of_isMaximal {M : Ideal IntValuedEntire} (hM : M.IsMaximal) :
    ∃ f ∈ M, supOrderIrred f = 1 := by
  obtain ⟨f, hfM, hfnz⟩ := exists_mem_forall_int_ne_zero_of_isMaximal hM
  let h_int : ℤ → ℤ := fun n ↦ ∏ p ∈ (f.intVal n).natAbs.primeFactors, (p : ℤ)
  have hh_nz : ∀ n : ℤ, h_int n ≠ 0 := fun n ↦ by
    dsimp only [h_int]
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  obtain ⟨h₀, hh₀_nz, hh₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun n ↦ (h_int n : ℂ)) (fun n ↦ Int.cast_ne_zero.mpr (hh_nz n))
  let h : IntValuedEntire := ⟨h₀, fun n ↦ ⟨h_int n, hh₀_eq n⟩⟩
  have hh_to : h.toEntire = h₀ := rfl
  have hh_val : ∀ n : ℤ, h.intVal n = h_int n := fun n ↦ intVal_eq_iff.mpr (by
    rw [← coe_toEntire, hh_to]
    exact hh₀_eq n)
  have hh_natAbs : ∀ n : ℤ,
      (h.intVal n).natAbs = ∏ q ∈ (f.intVal n).natAbs.primeFactors, q := fun n ↦ by
    rw [hh_val n]
    have hpos : ((h_int n).natAbs : ℤ) =
        ∏ q ∈ (f.intVal n).natAbs.primeFactors, (q : ℤ) :=
      Int.natAbs_of_nonneg (Finset.prod_nonneg fun q _ ↦ Int.natCast_nonneg q)
    rw [← Nat.cast_prod] at hpos
    exact Int.ofNat.inj hpos
  have hh_sqf : ∀ (n p : ℤ), Prime p → ¬ p ^ 2 ∣ h.intVal n := by
    intro n p hp hp2
    have hp_nat : Nat.Prime p.natAbs := nat_prime_natAbs_of_prime hp
    have hp2_nat : p.natAbs ^ 2 ∣ ∏ q ∈ (f.intVal n).natAbs.primeFactors, q := by
      rw [← hh_natAbs n, ← Int.natAbs_pow]
      exact Int.natAbs_dvd_natAbs.mpr hp2
    have hmem : p.natAbs ∈ (f.intVal n).natAbs.primeFactors := by
      obtain ⟨q, hq_mem, hq_dvd⟩ :=
        (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp_nat) _).mp
          (dvd_trans (dvd_pow_self _ (by norm_num)) hp2_nat)
      have hq_eq : p.natAbs = q :=
        (Nat.prime_dvd_prime_iff_eq hp_nat (Nat.prime_of_mem_primeFactors hq_mem)).mp hq_dvd
      rwa [hq_eq]
    rw [← Finset.mul_prod_erase _ _ hmem, pow_two] at hp2_nat
    have hdvd_erase : p.natAbs ∣ ∏ q ∈ (f.intVal n).natAbs.primeFactors.erase p.natAbs, q :=
      (Nat.mul_dvd_mul_iff_left hp_nat.pos).mp hp2_nat
    obtain ⟨q, hq_mem, hq_dvd⟩ :=
      (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hp_nat) _).mp hdvd_erase
    have hq_ne : q ≠ p.natAbs := (Finset.mem_erase.mp hq_mem).1
    have hq_p : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq_mem).2
    exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp_nat hq_p).mp hq_dvd).symm
  by_cases hhM : h ∈ M
  · refine ⟨h, hhM, supOrderIrred_eq_one_iff.mpr ⟨not_isUnit_of_mem_proper hM.ne_top hhM,
      fun n hn0 ↦ hh_nz n (by rw [← hh_val n, intVal_eq_zero_iff.mpr hn0]), fun z ↦ by
        rw [orderAt_eq_zero_iff.mpr (by rw [← coe_toEntire, hh_to]; exact hh₀_nz z)]
        exact bot_le, hh_sqf⟩⟩
  · obtain ⟨u, v, hvM, huv⟩ := exists_coprime_of_isMaximal_of_not_mem hM hhM
    have hgcd_fv : ∀ n : ℤ, Int.gcd (f.intVal n) (v.intVal n) = 1 := by
      intro n
      have huv_n : u.intVal n * h.intVal n + v.intVal n = 1 := by
        have := congrArg (fun g : IntValuedEntire ↦ g.intVal n) huv
        simpa using this
      have hcop_hv : Nat.Coprime (h.intVal n).natAbs (v.intVal n).natAbs := by
        rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_def]
        exact Int.isCoprime_iff_gcd_eq_one.mp ⟨u.intVal n, 1, by linarith⟩
      rw [Int.gcd_def, Nat.coprime_iff_gcd_eq_one.symm]
      refine Nat.coprime_of_dvd fun p hp_p hpf hpv ↦ ?_
      have hp_mem : p ∈ (f.intVal n).natAbs.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hp_p, hpf, Int.natAbs_ne_zero.mpr (fun h0 ↦ hfnz n (intVal_eq_zero_iff.mp h0))⟩
      have hph : p ∣ (h.intVal n).natAbs := by
        rw [hh_natAbs n]
        exact Finset.dvd_prod_of_mem _ hp_mem
      exact hp_p.ne_one (Nat.eq_one_of_dvd_one (hcop_hv.gcd_eq_one ▸ Nat.dvd_gcd hph hpv))
    have hcop_fv : ∀ n : ℤ, ∃ α β : ℤ, α * f.intVal n + β * v.intVal n = 1 := fun n ↦
      Int.isCoprime_iff_gcd_eq_one.mpr (hgcd_fv n)
    choose αn βn hαβ using hcop_fv
    obtain ⟨α, hα⟩ := exists_intVal_eq αn
    obtain ⟨β, hβ⟩ := exists_intVal_eq βn
    let d : IntValuedEntire := α * f + β * v
    have hdM : d ∈ M := M.add_mem (M.mul_mem_left α hfM) (M.mul_mem_left β hvM)
    have hd_one : ∀ n : ℤ, d.intVal n = 1 := fun n ↦ by
      simp only [d, intVal_add, intVal_mul, hα n, hβ n]
      exact hαβ n
    have hd_nu : ¬ IsUnit d := not_isUnit_of_mem_proper hM.ne_top hdM
    have hd0 : d ≠ 0 := fun h0 ↦ by have := hd_one 0; simp [h0] at this
    obtain ⟨d'₀, _, hd'₀_zero, hd'₀_ord⟩ := Complex.EntireFunction.exists_zeroSet_eq
      (isClosed_zeroSet d) (isDiscrete_zeroSet hd0)
    have hd'₀_int_nz : ∀ n : ℤ, d'₀ (n : ℂ) ≠ 0 := fun n h0 ↦ by
      have hmem : (n : ℂ) ∈ d.zeroSet :=
        hd'₀_zero ▸ Complex.EntireFunction.mem_zeroSet_iff.mpr h0
      have := hd_one n
      rw [intVal_eq_zero_iff.mpr (mem_zeroSet_iff.mp hmem)] at this
      norm_num at this
    obtain ⟨w₀, hw₀_nz, hw₀_eq⟩ := exists_isUnit_entire_apply_int_eq
      (a := fun n ↦ (d'₀ (n : ℂ))⁻¹) (fun n ↦ inv_ne_zero (hd'₀_int_nz n))
    let d' : IntValuedEntire := ⟨w₀ * d'₀, fun n ↦ ⟨1, by
      rw [Complex.EntireFunction.mul_apply, hw₀_eq n, inv_mul_cancel₀ (hd'₀_int_nz n),
        Int.cast_one]⟩⟩
    have hd'_to : d'.toEntire = w₀ * d'₀ := rfl
    have hd'_one : ∀ n : ℤ, d'.intVal n = 1 := fun n ↦ intVal_eq_iff.mpr (by
      rw [Int.cast_one, ← coe_toEntire, hd'_to]
      rw [Complex.EntireFunction.mul_apply, hw₀_eq n, inv_mul_cancel₀ (hd'₀_int_nz n)])
    have hd'_zero : d'.zeroSet = d.zeroSet := by
      ext z
      rw [mem_zeroSet_iff, ← coe_toEntire, hd'_to]
      rw [Complex.EntireFunction.mul_apply, mul_eq_zero, or_iff_right (hw₀_nz z),
        ← Complex.EntireFunction.mem_zeroSet_iff, hd'₀_zero]
    have hd'_nu : ¬ IsUnit d' := fun hu ↦ hd_nu (isUnit_iff.mpr ⟨fun z hz ↦
      (isUnit_iff.mp hu).1 z (mem_zeroSet_iff.mp (hd'_zero ▸ mem_zeroSet_iff.mpr hz)),
      fun k ↦ Or.inl (hd_one k)⟩)
    have hd'_ord : ∀ z : ℂ, d'.orderAt z ≤ 1 := fun z ↦ by
      rw [orderAt_def, hd'_to, Complex.EntireFunction.orderAt_mul,
        Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hw₀_nz z), zero_add]
      by_cases hz : z ∈ d.zeroSet
      · rw [hd'₀_ord z hz]
      · have hz0 : d'₀ z ≠ 0 := fun h0 ↦
          hz (hd'₀_zero ▸ Complex.EntireFunction.mem_zeroSet_iff.mpr h0)
        rw [Complex.EntireFunction.orderAt_eq_zero_iff.mpr hz0]; exact bot_le
    have hd'_sqf : ∀ (n p : ℤ), Prime p → ¬ p ^ 2 ∣ d'.intVal n := fun n p hp hp2 ↦ by
      rw [hd'_one n] at hp2
      exact hp.not_isUnit (isUnit_of_dvd_one (dvd_trans (dvd_pow_self p (by norm_num)) hp2))
    have hd'_m1 : supOrderIrred d' = 1 := supOrderIrred_eq_one_iff.mpr
      ⟨hd'_nu, fun n hn0 ↦ by
        have := hd'_one n
        rw [intVal_eq_zero_iff.mpr hn0] at this
        omega, hd'_ord, hd'_sqf⟩
    have hd'M : d' ∈ M := by
      by_contra hd'_not
      obtain ⟨_, b, hbM, hab⟩ := exists_coprime_of_isMaximal_of_not_mem hM hd'_not
      have hdisj : Disjoint d.zeroSet b.zeroSet :=
        Set.disjoint_left.mpr fun z hzd hzb ↦ by
          have hzd' : d' z = 0 := mem_zeroSet_iff.mp (hd'_zero ▸ hzd)
          have h1 := congrArg (fun g : IntValuedEntire ↦ g z) hab
          rw [add_apply, mul_apply, hzd', mul_zero, zero_add, mem_zeroSet_iff.mp hzb,
            one_apply] at h1
          exact zero_ne_one h1
      have hgcd : ∀ n : ℤ, Int.gcd (d.intVal n) (b.intVal n) = 1 := fun n ↦ by
        rw [hd_one n]; simp
      obtain ⟨r, s, hrs⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj hgcd
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr
        (hrs ▸ M.add_mem (M.mul_mem_left r hdM) (M.mul_mem_left s hbM)))
    exact ⟨d', hd'M, hd'_m1⟩

/-- **Theorem 3.3** (`arXiv:2110.12872`, ``): a prime ideal $P$ of $\mathfrak{A}$
is maximal if and only if $P$ contains an element $f$ with $m(f) = 1$. -/
theorem isMaximal_iff_exists_supOrderIrred_eq_one {P : Ideal IntValuedEntire} (hP : P.IsPrime) :
    P.IsMaximal ↔ ∃ f ∈ P, supOrderIrred f = 1 := by
  refine ⟨exists_supOrderIrred_eq_one_of_isMaximal, ?_⟩
  rintro ⟨f, hfP, hmf⟩
  obtain ⟨M, hM, hPM⟩ := Ideal.exists_le_maximal P hP.ne_top
  obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf
  suffices M = P from this ▸ hM
  refine le_antisymm (fun h hhM ↦ ?_) hPM
  obtain ⟨d, hd_span, _, hd_f, hd_h⟩ :=
    exists_common_divisor_of_forall_int_ne_zero hfnz (fun _ : Fin 1 ↦ h)
  have hd_mem_M : d ∈ M := by
    have : d ∈ Ideal.span (insert f (Set.range (fun _ : Fin 1 ↦ h))) :=
      hd_span ▸ Ideal.mem_span_singleton_self d
    have hle : Ideal.span (insert f (Set.range (fun _ : Fin 1 ↦ h))) ≤ M := by
      rw [Ideal.span_le, Set.insert_subset_iff]
      refine ⟨hPM hfP, ?_⟩
      rintro _ ⟨_, rfl⟩
      exact hhM
    exact hle this
  obtain ⟨g, hdg⟩ := hd_f
  have hcop : IsCoprime g d := by
    rw [isCoprime_iff, ← disjoint_irredDivisors_iff]
    refine Set.disjoint_left.mpr fun δ hδg hδd ↦ ?_
    obtain ⟨hδ_irr, hδg'⟩ := mem_irredDivisors_iff.mp hδg
    obtain ⟨_, hδd'⟩ := mem_irredDivisors_iff.mp hδd
    have h2 : δ ^ 2 ∣ f := by rw [hdg, pow_two]; exact mul_dvd_mul hδd' hδg'
    have h2_le : (2 : ℕ∞) ≤ orderIrred δ f := le_orderIrred_iff_pow_dvd.mpr h2
    have hle1 : orderIrred δ f ≤ 1 := by
      rw [← hmf, supOrderIrred_def]
      exact le_sSup ⟨δ, mem_irredDivisors_iff.mpr ⟨hδ_irr, dvd_trans hδd' ⟨g, hdg⟩⟩, rfl⟩
    have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle1
    norm_num at h21
  have hg_not_M : g ∉ M := fun hgM ↦ by
    obtain ⟨u, v, huv⟩ := hcop
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr
      (huv ▸ M.add_mem (M.mul_mem_left u hgM) (M.mul_mem_left v hd_mem_M)))
  have hg_not_P : g ∉ P := fun hgP ↦ hg_not_M (hPM hgP)
  have hd_P : d ∈ P := (hP.mem_or_mem (by rw [← hdg]; exact hfP)).resolve_right hg_not_P
  obtain ⟨q, hq⟩ := hd_h 0
  rw [hq]
  exact P.mul_mem_right q hd_P

/-- **Corollary 3.4** (`arXiv:2110.12872`, ``): any finite family of elements in
a maximal ideal $M$ of $\mathfrak{A}$ has a common divisor in $M$. -/
theorem exists_dvd_mem_of_isMaximal {M : Ideal IntValuedEntire} (hM : M.IsMaximal)
    {ι : Type*} [Finite ι] (f : ι → IntValuedEntire) (hf : ∀ i : ι, f i ∈ M) :
    ∃ d ∈ M, ∀ i : ι, d ∣ f i := by
  obtain ⟨f₀, hf₀M, hmf₀⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM
  obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf₀
  obtain ⟨d, hd_span, _, _, hd_dvd⟩ := exists_common_divisor_of_forall_int_ne_zero hfnz f
  have hd_mem : d ∈ M := by
    have hsub : Ideal.span (insert f₀ (Set.range f)) ≤ M := by
      rw [Ideal.span_le, Set.insert_subset_iff]
      refine ⟨hf₀M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hf i
    exact hsub (hd_span ▸ Ideal.mem_span_singleton_self d)
  exact ⟨d, hd_mem, hd_dvd⟩

/-- Helper: any finite family in a maximal ideal $M$ has a common divisor $d \in M$ with
$m(d) = 1$ (in particular nonvanishing on $\mathbb{Z}$). -/
theorem exists_common_divisor_with_supOrderIrred_of_isMaximal {M : Ideal IntValuedEntire}
    (hM : M.IsMaximal) {ι : Type*} [Finite ι] (f : ι → IntValuedEntire)
    (hf : ∀ i : ι, f i ∈ M) :
    ∃ d ∈ M, supOrderIrred d = 1 ∧ (∀ n : ℤ, d (n : ℂ) ≠ 0) ∧ ∀ i : ι, d ∣ f i := by
  obtain ⟨f₀, hf₀M, hmf₀⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM
  obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf₀
  obtain ⟨d, hd_span, hd_nz, hd_f₀, hd_dvd⟩ :=
    exists_common_divisor_of_forall_int_ne_zero hfnz f
  have hd_mem : d ∈ M := by
    have hsub : Ideal.span (insert f₀ (Set.range f)) ≤ M := by
      rw [Ideal.span_le, Set.insert_subset_iff]
      refine ⟨hf₀M, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact hf i
    exact hsub (hd_span ▸ Ideal.mem_span_singleton_self d)
  have hmd : supOrderIrred d = 1 :=
    supOrderIrred_eq_one_of_dvd_of_not_isUnit hd_f₀
      (not_isUnit_of_mem_proper hM.ne_top hd_mem) hmf₀
  exact ⟨d, hd_mem, hmd, hd_nz, hd_dvd⟩

end MaximalCriterion

end IntValuedEntire

end Papers.arxiv_2110_12872
