module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.Defs

import Mathlib.Analysis.Meromorphic.Order

/-!
# Bézout-Type Identities and Principal Finitely Generated Ideals in $\mathfrak{A}$

This module formalizes Bézout-type coprime identities, pair principality, and the finitely
generated principal ideal criterion in $\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`),
corresponding to Section 2 (`main.tex:102-137`) of Béchir Amri, *On the structure of the ring of
integer-valued entire functions* (`arXiv:2110.12872`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.exists_mul_add_mul_eq_one_of_disjoint_zeroSet`, `IntValuedEntire.isCoprime_iff`
* `IntValuedEntire.exists_gcd_of_disjoint_int`,
  `IntValuedEntire.isPrincipal_span_pair_of_disjoint_int`
* `IntValuedEntire.isPrincipal_span_range_iff`,
  `IntValuedEntire.exists_common_divisor_of_forall_int_ne_zero`

## Source correspondence

Corresponds to Section 2 (`main.tex:102-137`) of `arXiv:2110.12872`:
* Lemma 2.7 (``, `main.tex:102-113`):
  `IntValuedEntire.exists_mul_add_mul_eq_one_of_disjoint_zeroSet`, `IntValuedEntire.isCoprime_iff`.
* Lemma 2.8 (``, `main.tex:114-120`):
  `IntValuedEntire.exists_gcd_of_disjoint_int`,
  `IntValuedEntire.isPrincipal_span_pair_of_disjoint_int`.
* Theorem 2.9 (``, `main.tex:121-137`):
  `IntValuedEntire.isPrincipal_span_range_iff`,
  `IntValuedEntire.exists_common_divisor_of_forall_int_ne_zero`.

## Formalization Notes

None for this module; note that Theorem `` (`main.tex:121-123`) tacitly assumes not
all $f_j = 0$ (explicitly represented by `hne`, entailing $r > 0$) and interprets
$(f_j / f_{j_n})(n) \in \mathbb{Q}$ via the removable-singularity limit along $\mathcal{N}[\neq]\,
n$ (as used in `main.tex:138` for $(\sin(\pi z)/z)(0) = \pi$).
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section BezoutAndPrincipalIdeals

private lemma sum_apply_finset {ι : Type*} (s : Finset ι) (u : ι → IntValuedEntire) (z : ℂ) :
    (∑ i ∈ s, u i) z = ∑ i ∈ s, u i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih => simp [Finset.sum_insert has, ih]

/-- **Lemma 2.7** (`arXiv:2110.12872`, ``): if $f, g \in \mathfrak{A}$ satisfy
$Z(f) \cap Z(g) = \emptyset$ and $\gcd(f(n), g(n)) = 1$ for all $n \in \mathbb{Z}$, then there exist
$u, v \in \mathfrak{A}$ with $u f + v g = 1$. -/
theorem exists_mul_add_mul_eq_one_of_disjoint_zeroSet {f g : IntValuedEntire}
    (hdisj : Disjoint f.zeroSet g.zeroSet)
    (hgcd : ∀ n : ℤ, Int.gcd (f.intVal n) (g.intVal n) = 1) :
    ∃ u v : IntValuedEntire, u * f + v * g = 1 := by
  obtain ⟨u₁, v₁, huv₁⟩ :=
    Complex.EntireFunction.exists_mul_add_mul_eq_one_of_disjoint_zeroSet
      (by simpa only [zeroSet_def] using hdisj)
  have hcop : ∀ n : ℤ, ∃ a b : ℤ, a * f.intVal n + b * g.intVal n = 1 := fun n ↦ by
    obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.mpr (hgcd n)
    exact ⟨a, b, hab⟩
  choose a b hab using hcop
  let kc : ℤ → ℂ := fun n ↦
    if g.intVal n ≠ 0 then ((a n : ℂ) - u₁ (n : ℂ)) / g (n : ℂ)
    else (v₁ (n : ℂ) - (b n : ℂ)) / f (n : ℂ)
  obtain ⟨k₀, hk₀⟩ := exists_entire_apply_int_eq kc
  have hrel : ∀ n : ℤ, ((a n : ℂ) - u₁ (n : ℂ)) * f (n : ℂ) =
      (v₁ (n : ℂ) - (b n : ℂ)) * g (n : ℂ) := by
    intro n
    have h1 : u₁ (n : ℂ) * f (n : ℂ) + v₁ (n : ℂ) * g (n : ℂ) = 1 := by
      have := congrArg (fun h : Complex.EntireFunction ↦ h (n : ℂ)) huv₁
      simpa using this
    have h2 : (a n : ℂ) * f (n : ℂ) + (b n : ℂ) * g (n : ℂ) = 1 := by
      have := congrArg (Int.cast (R := ℂ)) (hab n)
      simpa [coe_intVal] using this
    linear_combination h2 - h1
  let u₀ := u₁ + k₀ * g.toEntire
  let v₀ := v₁ - k₀ * f.toEntire
  have hu_int : ∀ n : ℤ, ∃ m : ℤ, u₀ (n : ℂ) = m := fun n ↦ ⟨a n, by
    simp only [u₀, Complex.EntireFunction.add_apply, Complex.EntireFunction.mul_apply,
      coe_toEntire, hk₀ n, kc]
    split_ifs with hgn
    · have hgc : g (n : ℂ) ≠ 0 := by rwa [← coe_intVal, Int.cast_ne_zero]
      rw [div_mul_cancel₀ _ hgc]
      ring
    · have hfn : f (n : ℂ) ≠ 0 := fun hf0 ↦
        Set.disjoint_left.mp hdisj (mem_zeroSet_iff.mpr hf0)
          (mem_zeroSet_iff.mpr (intVal_eq_zero_iff.mp (not_not.mp hgn)))
      have hg0 : g (n : ℂ) = 0 := intVal_eq_zero_iff.mp (not_not.mp hgn)
      have hrel' := hrel n
      rw [hg0, mul_zero, mul_eq_zero, or_iff_left hfn, sub_eq_zero] at hrel'
      rw [hg0, mul_zero, add_zero, hrel']⟩
  have hv_int : ∀ n : ℤ, ∃ m : ℤ, v₀ (n : ℂ) = m := fun n ↦ ⟨b n, by
    simp only [v₀, Complex.EntireFunction.sub_apply, Complex.EntireFunction.mul_apply,
      coe_toEntire, hk₀ n, kc]
    split_ifs with hgn
    · have hgc : g (n : ℂ) ≠ 0 := by rwa [← coe_intVal, Int.cast_ne_zero]
      calc v₁ (n : ℂ) - ((a n : ℂ) - u₁ (n : ℂ)) / g (n : ℂ) * f (n : ℂ)
          = v₁ (n : ℂ) - (((a n : ℂ) - u₁ (n : ℂ)) * f (n : ℂ)) / g (n : ℂ) := by ring
        _ = v₁ (n : ℂ) - ((v₁ (n : ℂ) - (b n : ℂ)) * g (n : ℂ)) / g (n : ℂ) := by rw [hrel n]
        _ = v₁ (n : ℂ) - (v₁ (n : ℂ) - (b n : ℂ)) := by rw [mul_div_cancel_right₀ _ hgc]
        _ = (b n : ℂ) := by ring
    · have hfn : f (n : ℂ) ≠ 0 := fun hf0 ↦
        Set.disjoint_left.mp hdisj (mem_zeroSet_iff.mpr hf0)
          (mem_zeroSet_iff.mpr (intVal_eq_zero_iff.mp (not_not.mp hgn)))
      rw [div_mul_cancel₀ _ hfn]
      ring⟩
  refine ⟨⟨u₀, hu_int⟩, ⟨v₀, hv_int⟩, toEntire_injective ?_⟩
  rw [toEntire_add, toEntire_mul, toEntire_mul, toEntire_one]
  dsimp only [u₀, v₀]
  calc (u₁ + k₀ * g.toEntire) * f.toEntire + (v₁ - k₀ * f.toEntire) * g.toEntire
      = u₁ * f.toEntire + v₁ * g.toEntire := by ring
    _ = 1 := huv₁

/-- Coprimality in $\mathfrak{A}$ is equivalent to having disjoint zero sets in $\mathbb{C}$ and
coprime values at every $n \in \mathbb{Z}$. -/
theorem isCoprime_iff {f g : IntValuedEntire} :
    IsCoprime f g ↔
      Disjoint f.zeroSet g.zeroSet ∧ ∀ n : ℤ, Int.gcd (f.intVal n) (g.intVal n) = 1 := by
  refine ⟨fun ⟨u, v, huv⟩ ↦ ⟨Set.disjoint_left.mpr fun z hzf hzg ↦ ?_, fun n ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ exists_mul_add_mul_eq_one_of_disjoint_zeroSet h1 h2⟩
  · have h1 := congrArg (fun h : IntValuedEntire ↦ h z) huv
    rw [add_apply, mul_apply, mul_apply, mem_zeroSet_iff.mp hzf, mem_zeroSet_iff.mp hzg,
      mul_zero, mul_zero, add_zero, one_apply] at h1
    exact zero_ne_one h1
  · refine Int.isCoprime_iff_gcd_eq_one.mp ⟨u.intVal n, v.intVal n, ?_⟩
    have h1 := congrArg (fun h : IntValuedEntire ↦ h.intVal n) huv
    simpa using h1

/-- Explicit GCD generator extraction for pairs $f, g \in \mathfrak{A}$ having no common zero on
$\mathbb{Z}$ (sharpening Lemma 2.8 of `arXiv:2110.12872`). -/
theorem exists_gcd_of_disjoint_int {f g : IntValuedEntire}
    (hdisj : ∀ n : ℤ, f (n : ℂ) ≠ 0 ∨ g (n : ℂ) ≠ 0) :
    ∃ d : IntValuedEntire, Ideal.span ({f, g} : Set IntValuedEntire) = Ideal.span {d} ∧
      (∀ n : ℤ, d (n : ℂ) ≠ 0) ∧
      (∀ z : ℂ, d.orderAt z = min (f.orderAt z) (g.orderAt z)) ∧
      (∀ n : ℤ, d.intVal n = Int.gcd (f.intVal n) (g.intVal n)) := by
  obtain ⟨d₀, hd₀_span, hd₀_ord⟩ := Complex.EntireFunction.exists_gcd_eq f.toEntire g.toEntire
  have hne : f ≠ 0 ∨ g ≠ 0 := by
    rcases hdisj 0 with h0 | h0
    · left; exact fun h ↦ h0 (by simp [h])
    · right; exact fun h ↦ h0 (by simp [h])
  have hd₀_nz : d₀ ≠ 0 := by
    intro h0
    have hmem_f : f.toEntire ∈ Ideal.span {d₀} := hd₀_span ▸ Ideal.subset_span (by simp)
    have hmem_g : g.toEntire ∈ Ideal.span {d₀} := hd₀_span ▸ Ideal.subset_span (by simp)
    rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem_f hmem_g
    rcases hne with hf | hg
    · exact hf (toEntire_injective (hmem_f.trans toEntire_zero.symm))
    · exact hg (toEntire_injective (hmem_g.trans toEntire_zero.symm))
  have hd₀_int_nz : ∀ n : ℤ, d₀ (n : ℂ) ≠ 0 := by
    intro n hd0
    have hord_pos : 0 < d₀.orderAt (n : ℂ) :=
      Complex.EntireFunction.orderAt_pos_iff.mpr hd0
    rw [hd₀_ord (n : ℂ), lt_min_iff] at hord_pos
    rcases hdisj n with hfn | hgn
    · exact hfn (coe_toEntire f (n : ℂ) ▸
        Complex.EntireFunction.orderAt_pos_iff.mp hord_pos.1)
    · exact hgn (coe_toEntire g (n : ℂ) ▸
        Complex.EntireFunction.orderAt_pos_iff.mp hord_pos.2)
  have hgcd_nz : ∀ n : ℤ, (Int.gcd (f.intVal n) (g.intVal n) : ℂ) ≠ 0 := by
    intro n
    have hg_nat : Int.gcd (f.intVal n) (g.intVal n) ≠ 0 := by
      rw [ne_eq, Int.gcd_eq_zero_iff]
      rintro ⟨hf0, hg0⟩
      rcases hdisj n with hfn | hgn
      · exact hfn (intVal_eq_zero_iff.mp hf0)
      · exact hgn (intVal_eq_zero_iff.mp hg0)
    exact_mod_cast hg_nat
  obtain ⟨h₀, hh₀_nz, hh₀_eq⟩ := exists_isUnit_entire_apply_int_eq
    (a := fun n ↦ (d₀ (n : ℂ))⁻¹ * (Int.gcd (f.intVal n) (g.intVal n) : ℂ))
    (fun n ↦ mul_ne_zero (inv_ne_zero (hd₀_int_nz n)) (hgcd_nz n))
  let d_to := h₀ * d₀
  have hd_mem : ∀ n : ℤ, ∃ k : ℤ, d_to (n : ℂ) = k := fun n ↦
    ⟨(Int.gcd (f.intVal n) (g.intVal n) : ℤ), by
      simp only [d_to, Complex.EntireFunction.mul_apply, hh₀_eq n, Int.cast_natCast]
      rw [mul_assoc, mul_comm _ (d₀ (n : ℂ)), ← mul_assoc, inv_mul_cancel₀ (hd₀_int_nz n),
        one_mul]⟩
  let d : IntValuedEntire := ⟨d_to, hd_mem⟩
  have hd_int : ∀ n : ℤ, d.intVal n = Int.gcd (f.intVal n) (g.intVal n) := fun n ↦
    intVal_eq_iff.mpr (by
      rw [← coe_toEntire]
      dsimp only [d, d_to]
      rw [Complex.EntireFunction.mul_apply, hh₀_eq n, mul_assoc, mul_comm _ (d₀ (n : ℂ)),
        ← mul_assoc, inv_mul_cancel₀ (hd₀_int_nz n), one_mul, Int.cast_natCast])
  have hd_int_nz : ∀ n : ℤ, d.intVal n ≠ 0 := fun n h0 ↦
    hgcd_nz n (by
      have h0' : (Int.gcd (f.intVal n) (g.intVal n) : ℤ) = 0 := by rw [← hd_int n, h0]
      have h0'' : Int.gcd (f.intVal n) (g.intVal n) = 0 := by exact_mod_cast h0'
      rw [h0'', Nat.cast_zero])
  have hd_ord : ∀ z : ℂ, d.orderAt z = min (f.orderAt z) (g.orderAt z) := fun z ↦ by
    have hto : d.toEntire = h₀ * d₀ := rfl
    rw [orderAt_def, hto, Complex.EntireFunction.orderAt_mul,
      Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hh₀_nz z), zero_add, hd₀_ord z]
    simp only [orderAt_def]
  have hdf : d ∣ f := (dvd_iff_of_forall_intVal_ne_zero hd_int_nz).mpr
    ⟨fun z ↦ (hd_ord z).symm ▸ min_le_left _ _, fun n ↦ by
      rw [hd_int n]; exact Int.gcd_dvd_left _ _⟩
  have hdg : d ∣ g := (dvd_iff_of_forall_intVal_ne_zero hd_int_nz).mpr
    ⟨fun z ↦ (hd_ord z).symm ▸ min_le_right _ _, fun n ↦ by
      rw [hd_int n]; exact Int.gcd_dvd_right _ _⟩
  obtain ⟨f₁, hf₁⟩ := hdf
  obtain ⟨g₁, hg₁⟩ := hdg
  have hdisj₁ : Disjoint f₁.zeroSet g₁.zeroSet := by
    rw [Set.disjoint_left]
    intro z hzf hzg
    have hord_f₁ : 0 < f₁.orderAt z := orderAt_pos_iff.mpr (mem_zeroSet_iff.mp hzf)
    have hord_g₁ : 0 < g₁.orderAt z := orderAt_pos_iff.mpr (mem_zeroSet_iff.mp hzg)
    have hd0 : d ≠ 0 := fun h0 ↦ hd_int_nz 0 (by simp [h0])
    obtain ⟨nd, hnd⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hd0 z)
    rcases le_total (f₁.orderAt z) (g₁.orderAt z) with hle | hle
    · have hf_le : f.orderAt z ≤ g.orderAt z := by
        rw [hf₁, hg₁, orderAt_mul, orderAt_mul]; gcongr
      have hmin : d.orderAt z = f.orderAt z := by rw [hd_ord z, min_eq_left hf_le]
      rw [hf₁, orderAt_mul, ← hnd] at hmin
      have hf₁0 : f₁ ≠ 0 := by
        intro h0
        have hf0 : f = 0 := by rw [hf₁, h0, mul_zero]
        have hf1_eq : f.orderAt z = ⊤ := by rw [hf0, orderAt_zero]
        have : f.orderAt z ≤ g.orderAt z := hf_le
        rw [hf1_eq, top_le_iff] at this
        have hg0 : g = 0 := by
          by_contra hgne
          exact orderAt_ne_top hgne z this
        exact hdisj 0 |>.elim (fun h ↦ h (by simp [hf0])) (fun h ↦ h (by simp [hg0]))
      obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hf₁0 z)
      rw [← hn₁] at hmin hord_f₁
      have hadd : nd = nd + n₁ := WithTop.coe_injective (by exact_mod_cast hmin)
      have hpos₁ : 0 < n₁ := by exact_mod_cast hord_f₁
      omega
    · have hg_le : g.orderAt z ≤ f.orderAt z := by
        rw [hf₁, hg₁, orderAt_mul, orderAt_mul]; gcongr
      have hmin : d.orderAt z = g.orderAt z := by rw [hd_ord z, min_eq_right hg_le]
      rw [hg₁, orderAt_mul, ← hnd] at hmin
      have hg₁0 : g₁ ≠ 0 := by
        intro h0
        have hg0 : g = 0 := by rw [hg₁, h0, mul_zero]
        have hg1_eq : g.orderAt z = ⊤ := by rw [hg0, orderAt_zero]
        have : g.orderAt z ≤ f.orderAt z := hg_le
        rw [hg1_eq, top_le_iff] at this
        have hf0 : f = 0 := by
          by_contra hfne
          exact orderAt_ne_top hfne z this
        exact hdisj 0 |>.elim (fun h ↦ h (by simp [hf0])) (fun h ↦ h (by simp [hg0]))
      obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hg₁0 z)
      rw [← hn₁] at hmin hord_g₁
      have hadd : nd = nd + n₁ := WithTop.coe_injective (by exact_mod_cast hmin)
      have hpos₁ : 0 < n₁ := by exact_mod_cast hord_g₁
      omega
  have hgcd₁ : ∀ n : ℤ, Int.gcd (f₁.intVal n) (g₁.intVal n) = 1 := by
    intro n
    have hmul_f : d.intVal n * f₁.intVal n = f.intVal n := by rw [← intVal_mul, ← hf₁]
    have hmul_g : d.intVal n * g₁.intVal n = g.intVal n := by rw [← intVal_mul, ← hg₁]
    have hd_pos : 0 < (d.intVal n).natAbs := Int.natAbs_pos.mpr (hd_int_nz n)
    have hgcd_nat : Int.gcd (f.intVal n) (g.intVal n) =
        (d.intVal n).natAbs * Int.gcd (f₁.intVal n) (g₁.intVal n) := by
      rw [Int.gcd_def, Int.gcd_def, ← hmul_f, ← hmul_g, Int.natAbs_mul, Int.natAbs_mul,
        Nat.gcd_mul_left]
    have hdn : (d.intVal n).natAbs = Int.gcd (f.intVal n) (g.intVal n) := by
      rw [hd_int n, Int.natAbs_natCast]
    rw [← hdn] at hgcd_nat
    have hnat_eq : (d.intVal n).natAbs * 1 =
        (d.intVal n).natAbs * Int.gcd (f₁.intVal n) (g₁.intVal n) := by
      simpa using hgcd_nat
    exact (Nat.mul_left_cancel hd_pos hnat_eq).symm
  obtain ⟨u, v, huv⟩ := exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj₁ hgcd₁
  refine ⟨d, le_antisymm ?_ ?_, fun n hn ↦ hd_int_nz n (intVal_eq_zero_iff.mpr hn), hd_ord,
    hd_int⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_span_singleton.mpr ⟨f₁, hf₁⟩, Ideal.mem_span_singleton.mpr ⟨g₁, hg₁⟩⟩
  · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
    refine ⟨u, v, ?_⟩
    calc u * f + v * g = u * (d * f₁) + v * (d * g₁) := by rw [← hf₁, ← hg₁]
      _ = d * (u * f₁ + v * g₁) := by ring
      _ = d * 1 := by rw [huv]
      _ = d := mul_one d

/-- **Lemma 2.8** (`arXiv:2110.12872`, ``): if $f, g \in \mathfrak{A}$ have no common
integer zero ($Z(f) \cap Z(g) \cap \mathbb{Z} = \emptyset$), then the ideal $(f, g)$ is
principal. -/
theorem isPrincipal_span_pair_of_disjoint_int {f g : IntValuedEntire}
    (hdisj : ∀ n : ℤ, f (n : ℂ) ≠ 0 ∨ g (n : ℂ) ≠ 0) :
    (Ideal.span ({f, g} : Set IntValuedEntire)).IsPrincipal := by
  obtain ⟨d, hd, _⟩ := exists_gcd_of_disjoint_int hdisj
  rw [hd]
  exact ⟨⟨d, rfl⟩⟩

private lemma exists_common_divisor_of_list_and_base {f₀ : IntValuedEntire}
    (hf₀ : ∀ n : ℤ, f₀ (n : ℂ) ≠ 0) :
    ∀ L : List IntValuedEntire,
      ∃ d : IntValuedEntire, Ideal.span (insert f₀ {x | x ∈ L}) = Ideal.span {d} ∧
        ∀ n : ℤ, d (n : ℂ) ≠ 0
  | [] => by
    refine ⟨f₀, ?_, hf₀⟩
    have : (insert f₀ {x | x ∈ ([] : List IntValuedEntire)}) = {f₀} := by ext x; simp
    rw [this]
  | a :: L => by
    obtain ⟨d₁, hd₁_span, hd₁_nz⟩ := exists_common_divisor_of_list_and_base hf₀ L
    obtain ⟨d₂, hd₂_span, hd₂_nz, _, _⟩ :=
      exists_gcd_of_disjoint_int (f := d₁) (g := a) (fun n ↦ Or.inl (hd₁_nz n))
    refine ⟨d₂, ?_, hd₂_nz⟩
    have hset : insert f₀ {x | x ∈ a :: L} = insert a (insert f₀ {x | x ∈ L}) := by
      ext x; simp [or_left_comm]
    rw [hset, Ideal.span_insert, hd₁_span, sup_comm, ← Ideal.span_insert]
    exact hd₂_span

private lemma isPrincipal_span_range_of_iInter_zeroSet_empty {r : ℕ}
    {f : Fin r → IntValuedEntire} (hempty : (⋂ j : Fin r, (f j).zeroSet) = ∅) :
    (Ideal.span (Set.range f)).IsPrincipal := by
  have hex_nz : ∀ n : ℤ, ∃ j : Fin r, f j (n : ℂ) ≠ 0 := by
    intro n
    by_contra h0
    push Not at h0
    have hmem : (n : ℂ) ∈ ⋂ j : Fin r, (f j).zeroSet :=
      mem_iInter.mpr fun j ↦ mem_zeroSet_iff.mpr (h0 j)
    rw [hempty] at hmem
    exact hmem
  choose j₀ hj₀ using hex_nz
  have hh_ex : ∀ j : Fin r, ∃ h : IntValuedEntire,
      ∀ n : ℤ, h.intVal n = if j = j₀ n then 1 else 0 :=
    fun j ↦ exists_intVal_eq fun n ↦ if j = j₀ n then 1 else 0
  choose h hh using hh_ex
  let f₀ : IntValuedEntire := ∑ j : Fin r, h j * f j
  have hf₀_mem : f₀ ∈ Ideal.span (Set.range f) :=
    Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  have hf₀_nz : ∀ n : ℤ, f₀ (n : ℂ) ≠ 0 := by
    intro n
    have hval : f₀ (n : ℂ) = f (j₀ n) (n : ℂ) := by
      dsimp only [f₀]
      rw [sum_apply_finset, Finset.sum_eq_single (j₀ n)]
      · simp only [← coe_intVal, intVal_mul, hh (j₀ n) n, ↓reduceIte, one_mul]
      · intro j _ hj
        simp only [← coe_intVal, intVal_mul, hh j n, hj, ↓reduceIte, zero_mul, Int.cast_zero]
      · intro hj_mem
        exact False.elim (hj_mem (Finset.mem_univ _))
    rw [hval]
    exact hj₀ n
  let L : List IntValuedEntire := List.ofFn f
  obtain ⟨d, hd_span, _⟩ := exists_common_divisor_of_list_and_base hf₀_nz L
  have hset_eq : {x : IntValuedEntire | x ∈ L} = Set.range f := by
    ext x
    simp [L]
  have hins_eq : Ideal.span (insert f₀ (Set.range f)) = Ideal.span (Set.range f) := by
    rw [Ideal.span_insert, sup_eq_right.mpr]
    rw [Ideal.span_singleton_le_iff_mem]
    exact hf₀_mem
  rw [hset_eq, hins_eq] at hd_span
  rw [hd_span]
  exact ⟨⟨d, rfl⟩⟩

private lemma orderAt_le_of_tendsto_div {g₁ g₂ : Complex.EntireFunction} (hg₂ : g₂ ≠ 0)
    {a L : ℂ} (ht : Tendsto (fun z : ℂ ↦ g₁ z / g₂ z) (𝓝[≠] a) (𝓝 L)) :
    g₂.orderAt a ≤ g₁.orderAt a := by
  by_cases hg₁ : g₁ = 0
  · subst hg₁; simp
  have hmer : MeromorphicAt (fun z : ℂ ↦ g₁ z / g₂ z) a :=
    (g₁.analyticAt a).meromorphicAt.div (g₂.analyticAt a).meromorphicAt
  have hnonneg : 0 ≤ meromorphicOrderAt (fun z : ℂ ↦ g₁ z / g₂ z) a :=
    (tendsto_nhds_iff_meromorphicOrderAt_nonneg hmer).mp ⟨L, ht⟩
  rw [fun_meromorphicOrderAt_div (g₁.analyticAt a).meromorphicAt
      (g₂.analyticAt a).meromorphicAt,
    (g₁.analyticAt a).meromorphicOrderAt_eq, (g₂.analyticAt a).meromorphicOrderAt_eq,
    ← Complex.EntireFunction.orderAt_def, ← Complex.EntireFunction.orderAt_def] at hnonneg
  obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (Complex.EntireFunction.orderAt_ne_top hg₁ a)
  obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp (Complex.EntireFunction.orderAt_ne_top hg₂ a)
  rw [← hn₁, ← hn₂] at hnonneg ⊢
  have hle : (0 : WithTop ℤ) ≤ (n₁ : ℤ) - (n₂ : ℤ) := hnonneg
  have hle' : (0 : ℤ) ≤ (n₁ : ℤ) - (n₂ : ℤ) := WithTop.coe_le_coe.mp hle
  exact_mod_cast (by omega : n₂ ≤ n₁)

/-- **Theorem 2.9** (`arXiv:2110.12872`, ``): for a nonempty finite family
$f_1, \dots, f_r \in \mathfrak{A}$ (not all zero), the ideal $(f_1, \dots, f_r)$ is principal if
and only if for every $n \in \mathbb{Z}$ there exists $j_n \in \{1, \dots, r\}$ with
$f_{j_n} \neq 0$ such that for all $j$, the quotient $f_j / f_{j_n}$ has a rational limit as
$z \to n$ ($z \neq n$). -/
theorem isPrincipal_span_range_iff {r : ℕ} {f : Fin r → IntValuedEntire}
    (hne : ∃ j : Fin r, f j ≠ 0) :
    (Ideal.span (Set.range f)).IsPrincipal ↔
      ∀ n : ℤ, ∃ jn : Fin r, f jn ≠ 0 ∧
        ∀ j : Fin r, ∃ q : ℚ,
          Tendsto (fun z : ℂ ↦ f j z / f jn z) (𝓝[≠] (n : ℂ)) (𝓝 (q : ℂ)) := by
  classical
  constructor
  · rintro ⟨⟨d, hd⟩⟩ n
    have hd' : Ideal.span (Set.range f) = Ideal.span {d} := hd
    obtain ⟨j₀, hj₀⟩ := hne
    have hd0 : d ≠ 0 := by
      intro h0
      have hj_mem : f j₀ ∈ Ideal.span {d} := hd' ▸ Ideal.subset_span ⟨j₀, rfl⟩
      rw [h0, Ideal.span_singleton_zero, Ideal.mem_bot] at hj_mem
      exact hj₀ hj_mem
    have hg_ex : ∀ j : Fin r, ∃ g : IntValuedEntire, f j = d * g := fun j ↦ by
      have hmem : f j ∈ Ideal.span {d} := hd' ▸ Ideal.subset_span ⟨j, rfl⟩
      exact Ideal.mem_span_singleton.mp hmem
    choose g hg using hg_ex
    have hd_mem : d ∈ Ideal.span (Set.range f) := hd' ▸ Ideal.mem_span_singleton_self d
    rw [Submodule.mem_span_range_iff_exists_fun] at hd_mem
    obtain ⟨c, hc⟩ := hd_mem
    have hsum1 : ∑ j : Fin r, c j * g j = 1 := by
      apply mul_left_cancel₀ hd0
      calc d * ∑ j : Fin r, c j * g j
          = ∑ j : Fin r, c j * (d * g j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin r, c j • f j := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [← hg j, smul_eq_mul]
        _ = d * 1 := by rw [hc, mul_one]
    have hsum_int : ∑ j : Fin r, c j (n : ℂ) * g j (n : ℂ) = 1 := by
      have h1 := congrArg (fun h : IntValuedEntire ↦ h (n : ℂ)) hsum1
      rw [sum_apply_finset, one_apply] at h1
      simpa only [mul_apply] using h1
    have hex_gnz : ∃ jn : Fin r, g jn (n : ℂ) ≠ 0 := by
      by_contra h0
      push Not at h0
      have : ∑ j : Fin r, c j (n : ℂ) * g j (n : ℂ) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [h0 j, mul_zero]
      rw [this] at hsum_int
      exact zero_ne_one hsum_int
    obtain ⟨jn, hjn⟩ := hex_gnz
    have hg_jn0 : g jn ≠ 0 := fun h0 ↦ hjn (by simp [h0])
    refine ⟨jn, fun h0 ↦ mul_ne_zero hd0 hg_jn0 (by rw [← hg jn, h0]), fun j ↦ ?_⟩
    refine ⟨((g j).intVal n : ℚ) / ((g jn).intVal n : ℚ), ?_⟩
    have hd_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), d z ≠ 0 := by
      rcases (d.analyticAt (n : ℂ)).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
      · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz
        exact False.elim (hd0 (toEntire_injective (toEntire_zero ▸
          Complex.EntireFunction.eq_zero_of_eqOn_ball hρ fun z hz ↦
            (coe_toEntire d z).trans (hball z hz))))
      · exact hnz
    have hg_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), g jn z ≠ 0 :=
      mem_nhdsWithin_of_mem_nhds ((g jn).continuous.continuousAt.eventually_ne hjn)
    have ht_cont : Tendsto (fun z : ℂ ↦ g j z / g jn z) (𝓝[≠] (n : ℂ))
        (𝓝 (g j (n : ℂ) / g jn (n : ℂ))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (((g j).continuous.continuousAt.div (g jn).continuous.continuousAt hjn).tendsto)
    have heq_q : g j (n : ℂ) / g jn (n : ℂ) =
        ((((g j).intVal n : ℚ) / ((g jn).intVal n : ℚ) : ℚ) : ℂ) := by
      rw [← coe_intVal, ← coe_intVal]
      push_cast
      rfl
    rw [heq_q] at ht_cont
    refine ht_cont.congr' ?_
    filter_upwards [hd_nhds, hg_nhds] with z hdz hgz
    rw [hg j, hg jn, mul_apply, mul_apply]
    field_simp [hdz, hgz]
  · intro hrat
    choose jn hjn_ne hjn_rat using hrat
    choose qrat hqrat using hjn_rat
    obtain ⟨j₀, hj₀⟩ := hne
    let S := Finset.univ.filter fun j : Fin r ↦ f j ≠ 0
    have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    let m : ℂ → ℕ := fun z ↦ S.inf' ⟨j₀, hj₀_mem⟩ (fun j ↦ ((f j).orderAt z).toNat)
    have hm_supp : Function.support m ⊆ (f j₀).toEntire.zeroSet := by
      intro z hz
      rw [Function.mem_support, ne_eq] at hz
      rw [Complex.EntireFunction.mem_zeroSet_iff, coe_toEntire, ← orderAt_pos_iff]
      have hle : m z ≤ ((f j₀).orderAt z).toNat := Finset.inf'_le _ hj₀_mem
      have hpos : 0 < ((f j₀).orderAt z).toNat := lt_of_lt_of_le (Nat.pos_of_ne_zero hz) hle
      obtain ⟨nf, hnf⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hj₀ z)
      rw [← hnf, ENat.toNat_natCast] at hpos
      rw [← hnf]
      exact_mod_cast hpos
    have hclosed : IsClosed (Function.support m) := by
      obtain ⟨hc, _⟩ := Complex.EntireFunction.isClosed_and_isDiscrete_of_subset_zeroSet
        (fun h0 ↦ hj₀ (toEntire_injective (h0.trans toEntire_zero.symm))) hm_supp
      exact hc
    have hdisc : IsDiscrete (Function.support m) := by
      obtain ⟨_, hd⟩ := Complex.EntireFunction.isClosed_and_isDiscrete_of_subset_zeroSet
        (fun h0 ↦ hj₀ (toEntire_injective (h0.trans toEntire_zero.symm))) hm_supp
      exact hd
    obtain ⟨g, hg0, hg_ord⟩ := Complex.EntireFunction.exists_orderAt_eq hclosed hdisc
    have hg_le : ∀ (j : Fin r) (z : ℂ), g.orderAt z ≤ (f j).orderAt z := by
      intro j z
      by_cases hfj : f j = 0
      · simp [hfj]
      · have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfj⟩
        have hle : m z ≤ ((f j).orderAt z).toNat := Finset.inf'_le _ hj_mem
        obtain ⟨nj, hnj⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hfj z)
        rw [hg_ord z, ← hnj]
        rw [← hnj, ENat.toNat_natCast] at hle
        exact_mod_cast hle
    have hk_ex : ∀ j : Fin r, ∃ k : Complex.EntireFunction, (f j).toEntire = g * k := fun j ↦
      (Complex.EntireFunction.dvd_iff_forall_orderAt_le hg0).mpr fun z ↦
        by simpa only [orderAt_def] using hg_le j z
    choose k hk using hk_ex
    have hg_eq_jn : ∀ n : ℤ, g.orderAt (n : ℂ) = (f (jn n)).orderAt (n : ℂ) := by
      intro n
      refine le_antisymm (hg_le (jn n) (n : ℂ)) ?_
      rw [hg_ord (n : ℂ)]
      have hjn_le : ∀ j : Fin r, f j ≠ 0 →
          ((f (jn n)).orderAt (n : ℂ)).toNat ≤ ((f j).orderAt (n : ℂ)).toNat := by
        intro j hfj
        have hord := orderAt_le_of_tendsto_div (g₁ := (f j).toEntire)
          (fun h0 ↦ hjn_ne n (toEntire_injective (h0.trans toEntire_zero.symm)))
          (by simpa only [coe_toEntire] using hqrat n j)
        obtain ⟨n₁, hn₁⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hfj (n : ℂ))
        obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top (hjn_ne n) (n : ℂ))
        rw [← orderAt_def, ← orderAt_def, ← hn₁, ← hn₂] at hord
        rw [← hn₁, ← hn₂, ENat.toNat_natCast, ENat.toNat_natCast]
        exact WithTop.coe_le_coe.mp hord
      have hm_ge : ((f (jn n)).orderAt (n : ℂ)).toNat ≤ m (n : ℂ) :=
        Finset.le_inf' ⟨j₀, hj₀_mem⟩ _ fun j hj ↦ hjn_le j (Finset.mem_filter.mp hj).2
      obtain ⟨n₂, hn₂⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top (hjn_ne n) (n : ℂ))
      rw [← hn₂, ENat.toNat_natCast] at hm_ge
      rw [← hn₂]
      exact_mod_cast hm_ge
    have hk_jn_nz : ∀ n : ℤ, k (jn n) (n : ℂ) ≠ 0 := by
      intro n h0
      have hpos : 0 < (k (jn n)).orderAt (n : ℂ) :=
        Complex.EntireFunction.orderAt_pos_iff.mpr h0
      have hord_eq : (f (jn n)).orderAt (n : ℂ) =
          g.orderAt (n : ℂ) + (k (jn n)).orderAt (n : ℂ) := by
        rw [orderAt_def, hk (jn n), Complex.EntireFunction.orderAt_mul]
      rw [hg_eq_jn n] at hord_eq
      obtain ⟨nf, hnf⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top (hjn_ne n) (n : ℂ))
      have hk0 : k (jn n) ≠ 0 := fun h ↦ hjn_ne n (toEntire_injective (by
        rw [toEntire_zero, hk, h, mul_zero]))
      obtain ⟨nk, hnk⟩ :=
        ENat.ne_top_iff_exists.mp (Complex.EntireFunction.orderAt_ne_top hk0 (n : ℂ))
      rw [← hnf, ← hnk] at hord_eq
      have hpos_nk : 0 < nk := by
        rw [← hnk] at hpos
        exact_mod_cast hpos
      have : nf = nf + nk := WithTop.coe_injective (by exact_mod_cast hord_eq)
      omega
    have hk_ratio : ∀ (n : ℤ) (j : Fin r), k j (n : ℂ) / k (jn n) (n : ℂ) = (qrat n j : ℂ) := by
      intro n j
      have hg_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), g z ≠ 0 := by
        rcases (g.analyticAt (n : ℂ)).eventually_eq_zero_or_eventually_ne_zero with hz | hnz
        · obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hz
          exact False.elim (hg0 (Complex.EntireFunction.eq_zero_of_eqOn_ball hρ hball))
        · exact hnz
      have hk_nhds : ∀ᶠ z in 𝓝[≠] (n : ℂ), k (jn n) z ≠ 0 :=
        mem_nhdsWithin_of_mem_nhds ((k (jn n)).continuous.continuousAt.eventually_ne (hk_jn_nz n))
      have ht1 : Tendsto (fun z : ℂ ↦ k j z / k (jn n) z) (𝓝[≠] (n : ℂ))
          (𝓝 (k j (n : ℂ) / k (jn n) (n : ℂ))) :=
        tendsto_nhdsWithin_of_tendsto_nhds
          (((k j).continuous.continuousAt.div
            (k (jn n)).continuous.continuousAt (hk_jn_nz n)).tendsto)
      have ht2 : Tendsto (fun z : ℂ ↦ k j z / k (jn n) z) (𝓝[≠] (n : ℂ)) (𝓝 (qrat n j : ℂ)) := by
        refine (hqrat n j).congr' ?_
        filter_upwards [hg_nhds, hk_nhds] with z hgz hkz
        rw [← coe_toEntire, ← coe_toEntire, hk j, hk (jn n),
          Complex.EntireFunction.mul_apply, Complex.EntireFunction.mul_apply]
        field_simp [hgz, hkz]
      exact tendsto_nhds_unique ht1 ht2
    let qn : ℤ → ℕ := fun n ↦ Finset.univ.lcm fun j : Fin r ↦ (qrat n j).den
    have hqn_pos : ∀ n : ℤ, 0 < qn n := fun n ↦ by
      rw [Nat.pos_iff_ne_zero]
      exact Finset.lcm_ne_zero_iff.mpr fun j _ ↦ (qrat n j).pos.ne'
    have hqn_dvd_fjn : ∀ n : ℤ, g (n : ℂ) ≠ 0 → (qn n : ℤ) ∣ (f (jn n)).intVal n := by
      intro n hgn
      have hdvd_each : ∀ j : Fin r, ((qrat n j).den : ℤ) ∣ (f (jn n)).intVal n := by
        intro j
        have hq_eq : ((f j).intVal n : ℚ) / ((f (jn n)).intVal n : ℚ) = qrat n j := by
          apply Rat.cast_injective (α := ℂ)
          push_cast
          rw [coe_intVal, coe_intVal, ← hk_ratio n j, ← coe_toEntire, ← coe_toEntire,
            hk j, hk (jn n), Complex.EntireFunction.mul_apply, Complex.EntireFunction.mul_apply]
          field_simp [hgn, hk_jn_nz n]
        have hfjn_nz : ((f (jn n)).intVal n : ℚ) ≠ 0 := by
          have : f (jn n) (n : ℂ) ≠ 0 := by
            rw [← coe_toEntire, hk (jn n), Complex.EntireFunction.mul_apply]
            exact mul_ne_zero hgn (hk_jn_nz n)
          exact Int.cast_ne_zero.mpr (mt intVal_eq_zero_iff.mp this)
        have hden_nz : ((qrat n j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (qrat n j).pos.ne'
        rw [← Rat.num_div_den (qrat n j)] at hq_eq
        have hcross_q : ((f j).intVal n : ℚ) * ((qrat n j).den : ℚ) =
            ((qrat n j).num : ℚ) * ((f (jn n)).intVal n : ℚ) := by
          field_simp [hfjn_nz, hden_nz] at hq_eq
          linarith
        have hcross : (f j).intVal n * ((qrat n j).den : ℤ) =
            (qrat n j).num * (f (jn n)).intVal n := by
          exact_mod_cast hcross_q
        have hcop_nat : Nat.Coprime (qrat n j).den (qrat n j).num.natAbs :=
          (qrat n j).reduced.symm
        have hcop : IsCoprime ((qrat n j).den : ℤ) (qrat n j).num :=
          Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hcop_nat.gcd_eq_one)
        exact hcop.dvd_of_dvd_mul_left ⟨(f j).intVal n, by linarith⟩
      have hnat_dvd : qn n ∣ ((f (jn n)).intVal n).natAbs :=
        Finset.lcm_dvd fun j _ ↦ Int.natCast_dvd.mp (hdvd_each j)
      exact Int.natCast_dvd.mpr hnat_dvd
    obtain ⟨α, hα_nz, hα_eq⟩ := exists_isUnit_entire_apply_int_eq
      (a := fun n ↦ k (jn n) (n : ℂ) / (qn n : ℂ))
      (fun n ↦ div_ne_zero (hk_jn_nz n) (Nat.cast_ne_zero.mpr (hqn_pos n).ne'))
    let D₀ : Complex.EntireFunction := α * g
    have hD_mem : ∀ n : ℤ, ∃ m : ℤ, D₀ (n : ℂ) = m := by
      intro n
      by_cases hgn : g (n : ℂ) = 0
      · exact ⟨0, by simp [D₀, hgn]⟩
      · obtain ⟨m, hm⟩ := hqn_dvd_fjn n hgn
        refine ⟨m, ?_⟩
        have hval_D : D₀ (n : ℂ) = f (jn n) (n : ℂ) / (qn n : ℂ) := by
          simp only [D₀, Complex.EntireFunction.mul_apply, hα_eq n]
          rw [← coe_toEntire, hk (jn n), Complex.EntireFunction.mul_apply]
          ring
        rw [hval_D, ← coe_intVal, hm, Int.cast_mul, Int.cast_natCast,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (hqn_pos n).ne')]
    let D : IntValuedEntire := ⟨D₀, hD_mem⟩
    have hα_unit : IsUnit α := Complex.EntireFunction.isUnit_iff.mpr hα_nz
    obtain ⟨uα, huα⟩ := hα_unit
    have he_ex : ∀ j : Fin r, ∃ e : IntValuedEntire, f j = D * e := by
      intro j
      let e₀ : Complex.EntireFunction := (uα⁻¹ : Units Complex.EntireFunction) * k j
      have he_mem : ∀ n : ℤ, ∃ m : ℤ, e₀ (n : ℂ) = m := by
        intro n
        have hu_n : ((uα⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction) (n : ℂ) =
            (α (n : ℂ))⁻¹ := by
          have h1 : α (n : ℂ) *
              ((uα⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction) (n : ℂ) = 1 := by
            have := congrArg (fun h : Complex.EntireFunction ↦ h (n : ℂ)) (by
              rw [← huα, Units.mul_inv] : α * (uα⁻¹ : Units Complex.EntireFunction) = 1)
            simpa using this
          exact eq_inv_of_mul_eq_one_right h1
        have hdiv_dvd : (qrat n j).den ∣ qn n := Finset.dvd_lcm (Finset.mem_univ j)
        obtain ⟨t, ht⟩ := hdiv_dvd
        refine ⟨(qrat n j).num * (t : ℤ), ?_⟩
        simp only [e₀, Complex.EntireFunction.mul_apply, hu_n, hα_eq n]
        rw [inv_div]
        have hden_nz : ((qrat n j).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (qrat n j).pos.ne'
        calc (qn n : ℂ) / k (jn n) (n : ℂ) * k j (n : ℂ)
            = (qn n : ℂ) * (k j (n : ℂ) / k (jn n) (n : ℂ)) := by ring
          _ = (qn n : ℂ) * (qrat n j : ℂ) := by rw [hk_ratio n j]
          _ = (qn n : ℂ) * (((qrat n j).num : ℂ) / ((qrat n j).den : ℂ)) := by
              congr 1
              exact_mod_cast (Rat.num_div_den (qrat n j)).symm
          _ = (((qrat n j).num * (t : ℤ) : ℤ) : ℂ) := by
              rw [ht]
              push_cast
              field_simp [hden_nz]
      refine ⟨⟨e₀, he_mem⟩, toEntire_injective ?_⟩
      rw [toEntire_mul]
      dsimp only [D, D₀, e₀]
      calc (f j).toEntire = g * k j := hk j
        _ = (↑uα * ↑uα⁻¹) * (g * k j) := by rw [Units.mul_inv, one_mul]
        _ = (α * g) * (↑uα⁻¹ * k j) := by rw [huα]; ring
    choose e he using he_ex
    have hempty_e : (⋂ j : Fin r, (e j).zeroSet) = ∅ := by
      ext z
      simp only [mem_iInter, mem_zeroSet_iff, mem_empty_iff_false, iff_false, not_forall]
      have hD0 : D ≠ 0 := fun h0 ↦ hg0 (by
        have h0' : D₀ = 0 := (congrArg toEntire h0).trans toEntire_zero
        have := congrArg (fun h : Complex.EntireFunction ↦
          ((uα⁻¹ : Units Complex.EntireFunction) : Complex.EntireFunction) * h) h0'
        simpa [D₀, ← huα, ← mul_assoc] using this)
      have hSne : S.Nonempty := ⟨j₀, hj₀_mem⟩
      obtain ⟨j_min, hj_mem, hj_min⟩ :=
        S.exists_min_image (fun j ↦ ((f j).orderAt z).toNat) hSne
      have hfj_min : f j_min ≠ 0 := (Finset.mem_filter.mp hj_mem).2
      have hD_ord : D.orderAt z = (f j_min).orderAt z := by
        have hto : D.toEntire = α * g := rfl
        rw [orderAt_def, hto, Complex.EntireFunction.orderAt_mul,
          Complex.EntireFunction.orderAt_eq_zero_iff.mpr (hα_nz z), zero_add, hg_ord z]
        have hm_eq : m z = ((f j_min).orderAt z).toNat :=
          le_antisymm (Finset.inf'_le _ hj_mem) (Finset.le_inf' ⟨j₀, hj₀_mem⟩ _ hj_min)
        obtain ⟨n_min, hn_min⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hfj_min z)
        rw [hm_eq, ← hn_min, ENat.toNat_natCast]
      refine ⟨j_min, ?_⟩
      rw [← ne_eq, ← orderAt_eq_zero_iff]
      have hmul : (f j_min).orderAt z = D.orderAt z + (e j_min).orderAt z := by
        rw [he j_min, orderAt_mul]
      rw [← hD_ord] at hmul
      obtain ⟨nd, hnd⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top hD0 z)
      have he_nz : e j_min ≠ 0 := fun h0 ↦ hfj_min (by rw [he j_min, h0, mul_zero])
      obtain ⟨ne_val, hne_val⟩ := ENat.ne_top_iff_exists.mp (orderAt_ne_top he_nz z)
      rw [← hnd] at hmul
      rw [← hne_val] at hmul ⊢
      have : nd = nd + ne_val := WithTop.coe_injective (by exact_mod_cast hmul)
      have : ne_val = 0 := by omega
      simp [this]
    obtain ⟨e₀, he₀⟩ := isPrincipal_span_range_of_iInter_zeroSet_empty hempty_e
    have he₀' : Ideal.span (Set.range e) = Ideal.span {e₀} := he₀
    refine ⟨D * e₀, le_antisymm ?_ ?_⟩
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      have hj_mem : e j ∈ Ideal.span {e₀} := he₀' ▸ Ideal.subset_span ⟨j, rfl⟩
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hj_mem
      exact Ideal.mem_span_singleton.mpr ⟨q, by rw [he j, hq]; ring⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      have he₀_mem : e₀ ∈ Ideal.span (Set.range e) := he₀' ▸ Ideal.mem_span_singleton_self e₀
      rw [Submodule.mem_span_range_iff_exists_fun] at he₀_mem
      obtain ⟨c, hc⟩ := he₀_mem
      have hsum : D * e₀ = ∑ j : Fin r, c j • f j := by
        calc D * e₀ = D * ∑ j : Fin r, c j • e j := by rw [hc]
          _ = ∑ j : Fin r, c j • (D * e j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
                rw [smul_eq_mul, smul_eq_mul]; ring
          _ = ∑ j : Fin r, c j • f j := by
              refine Finset.sum_congr rfl fun j _ ↦ by rw [← he j]
      rw [hsum]
      exact Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Common divisor generation for any finite family $(f_i)_{i \in \iota}$ together with an
element $f_0 \in \mathfrak{A}$ nonvanishing on $\mathbb{Z}$: the ideal generated by
$\{f_0\} \cup \{f_i\}$ is principal, generated by a common divisor $d$ nonvanishing on $\mathbb{Z}$.
-/
theorem exists_common_divisor_of_forall_int_ne_zero {f₀ : IntValuedEntire}
    (hf₀ : ∀ n : ℤ, f₀ (n : ℂ) ≠ 0) {ι : Type*} [Finite ι] (f : ι → IntValuedEntire) :
    ∃ d : IntValuedEntire,
      Ideal.span (insert f₀ (Set.range f)) = Ideal.span {d} ∧
      (∀ n : ℤ, d (n : ℂ) ≠ 0) ∧ d ∣ f₀ ∧ ∀ i : ι, d ∣ f i := by
  classical
  have := Fintype.ofFinite ι
  let L : List IntValuedEntire := Finset.univ.toList.map f
  obtain ⟨d, hd_span, hd_nz⟩ := exists_common_divisor_of_list_and_base hf₀ L
  have hset : insert f₀ {x | x ∈ L} = insert f₀ (Set.range f) := by
    ext x
    simp [L]
  rw [hset] at hd_span
  refine ⟨d, hd_span, hd_nz, ?_, fun i ↦ ?_⟩
  · exact Ideal.mem_span_singleton.mp (hd_span ▸ Ideal.subset_span (Or.inl rfl))
  · exact Ideal.mem_span_singleton.mp (hd_span ▸ Ideal.subset_span (Or.inr ⟨i, rfl⟩))

end BezoutAndPrincipalIdeals

end IntValuedEntire

end Papers.arxiv_2110_12872
