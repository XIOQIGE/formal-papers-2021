module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Béchir Amri (Bechir Amri), "On the structure of the ring of integer-valued entire functions",
arXiv:2110.12872 (https://arxiv.org/abs/2110.12872). Original paper copyright (c) 2021
Béchir Amri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2110_12872.MaximalExtensions
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Valuation.ValuationRing

import Mathlib.Data.Nat.Prime.Int

/-!
# Valuation Quotients and Prime/Maximal Contraction from $\mathcal{O}(\mathbb{C})$

This module formalizes valuation-ring quotients and ideal contraction from
$\mathcal{O}(\mathbb{C})$ into $\mathfrak{A}$ (`Papers.arxiv_2110_12872.IntValuedEntire`),
corresponding to Theorems 3.9 and 3.10 (`main.tex:260-289`) of Béchir Amri, *On the structure of
the ring of integer-valued entire functions* (`arXiv:2110.12872`):

1. **Valuation quotient rings (Theorem 3.9)**: for any prime ideal $P$ containing a function
   nonvanishing on $\mathbb{Z}$, $\mathfrak{A}/P$ is a valuation ring (`valuationRing_quotient`)
   whose unique maximal ideal $M/P$ is principal (`isPrincipal_map_maximal_quotient`,
   `existsUnique_isMaximal_quotient_and_isPrincipal`).
2. **Contraction of prime and maximal ideals from $\mathcal{O}(\mathbb{C})$ (Theorem 3.10)**:
   injectivity and non-surjectivity of $P \mapsto P \cap \mathfrak{A}$
   (`comap_toEntireHom_injective`, `primeSpectrum_comap_injective`,
   `not_surjective_comap_toEntireHom`, `primeSpectrum_comap_not_surjective`), and the criterion for
   maximality of $M \cap \mathfrak{A}$ (`isMaximal_comap_toEntireHom_iff`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2110_12872`:

* `IntValuedEntire.valuationRing_quotient`
* `IntValuedEntire.isPrincipal_map_maximal_quotient`
* `IntValuedEntire.existsUnique_isMaximal_quotient_and_isPrincipal`
* `IntValuedEntire.comap_toEntireHom_le_of_le`
* `IntValuedEntire.comap_toEntireHom_injective`
* `IntValuedEntire.primeSpectrum_comap_injective`
* `IntValuedEntire.not_surjective_comap_toEntireHom`
* `IntValuedEntire.primeSpectrum_comap_not_surjective`
* `IntValuedEntire.isMaximal_comap_toEntireHom_iff`

## Source correspondence

Corresponds to Section 3 (`main.tex:260-289`) of `arXiv:2110.12872`:
* Theorem 3.9 (`main.tex:260-262`): `IntValuedEntire.valuationRing_quotient`,
  `IntValuedEntire.isPrincipal_map_maximal_quotient`,
  `IntValuedEntire.existsUnique_isMaximal_quotient_and_isPrincipal`.
* Theorem 3.10 (`main.tex:269-275`): `IntValuedEntire.comap_toEntireHom_injective`,
  `IntValuedEntire.not_surjective_comap_toEntireHom`,
  `IntValuedEntire.isMaximal_comap_toEntireHom_iff`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2110_12872

open Complex Filter Function Set Topology

namespace IntValuedEntire

section ValuationQuotientsAndContraction

/-- **Theorem 3.9** (valuation ring property, `arXiv:2110.12872`): if a prime ideal $P$ of
$\mathfrak{A}$ contains a function nonvanishing on $\mathbb{Z}$, then $\mathfrak{A}/P$ is a
valuation ring. -/
theorem valuationRing_quotient {P : Ideal IntValuedEntire} [hP : P.IsPrime]
    (hnz : ∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) :
    ValuationRing (IntValuedEntire ⧸ P) := by
  obtain ⟨M, ⟨hM, hPM⟩, hM_uniq⟩ :=
    existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero hP hnz
  have hunit_of_not_mem : ∀ u : IntValuedEntire, u ∉ M → IsUnit (Ideal.Quotient.mk P u) := by
    intro u huM
    have htop : P ⊔ Ideal.span {u} = ⊤ := by
      by_contra hne
      obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal (P ⊔ Ideal.span {u}) hne
      have hNM : N = M := hM_uniq N ⟨hN, le_sup_left.trans hle⟩
      exact huM (hNM ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self u)))
    have h1 : (1 : IntValuedEntire) ∈ P ⊔ Ideal.span {u} := htop ▸ Submodule.mem_top
    obtain ⟨p, hpP, y, hy, hpy⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk P a, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk P), Ideal.Quotient.eq]
    have hsub : u * a - 1 = -p := by
      rw [← hpy, ha]; ring
    rw [hsub]
    exact P.neg_mem hpP
  refine ValuationRing.iff_dvd_total.mpr ⟨fun x y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective y
  by_cases hfM : f ∉ M
  · exact Or.inl (hunit_of_not_mem f hfM).dvd
  · push Not at hfM
    by_cases hgM : g ∉ M
    · exact Or.inr (hunit_of_not_mem g hgM).dvd
    · push Not at hgM
      by_cases hfP : f ∈ P
      · right
        have h0 : Ideal.Quotient.mk P f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfP
        rw [h0]
        exact dvd_zero _
      · by_cases hgP : g ∈ P
        · left
          have h0 : Ideal.Quotient.mk P g = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hgP
          rw [h0]
          exact dvd_zero _
        · obtain ⟨h, hhP, hhnz⟩ := hnz
          obtain ⟨d, hd_span, hd_nz, hd_h, hd_fg⟩ :=
            exists_common_divisor_of_forall_int_ne_zero hhnz ![f, g]
          have hd_f : d ∣ f := hd_fg 0
          have hd_g : d ∣ g := hd_fg 1
          obtain ⟨fs, hfs⟩ := hd_f
          obtain ⟨gs, hgs⟩ := hd_g
          obtain ⟨hs, hhs⟩ := hd_h
          have hd_not_P : d ∉ P := fun hdP ↦ hfP (hfs ▸ P.mul_mem_right fs hdP)
          have hhs_P : hs ∈ P := (hP.mem_or_mem (hhs ▸ hhP)).resolve_left hd_not_P
          have hhs_M : hs ∈ M := hPM hhs_P
          have hd_mem : d ∈ Ideal.span (insert h (Set.range ![f, g])) :=
            hd_span ▸ Ideal.mem_span_singleton_self d
          have hrange_eq : insert h (Set.range ![f, g]) = {h, f, g} := by
            ext u
            simp only [Set.mem_insert_iff, Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Set.mem_singleton_iff]
            tauto
          rw [hrange_eq] at hd_mem
          have hsub_span : ∃ a b c : IntValuedEntire, a * h + b * f + c * g = d := by
            have hd_in : d ∈ Ideal.span ({h} : Set IntValuedEntire) ⊔
                Ideal.span ({f, g} : Set IntValuedEntire) := by
              rwa [← Ideal.span_union, Set.singleton_union]
            obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := Submodule.mem_sup.mp hd_in
            obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hx₁
            obtain ⟨b, c, hbc⟩ := Ideal.mem_span_pair.mp hx₂
            exact ⟨a, b, c, by rw [← hxsum, ha, mul_comm h a, ← hbc, add_assoc]⟩
          obtain ⟨a, b, c, habc⟩ := hsub_span
          have hd0 : d ≠ 0 := fun h0 ↦ hd_nz 0 (by simp [h0])
          have hsum1 : a * hs + b * fs + c * gs = 1 := by
            apply mul_left_cancel₀ hd0
            calc d * (a * hs + b * fs + c * gs)
                = a * (d * hs) + b * (d * fs) + c * (d * gs) := by ring
              _ = a * h + b * f + c * g := by rw [← hhs, ← hfs, ← hgs]
              _ = d * 1 := by rw [habc, mul_one]
          by_cases hfsM : fs ∉ M
          · left
            obtain ⟨u, hu⟩ := hunit_of_not_mem fs hfsM
            have hdiv_d : Ideal.Quotient.mk P f ∣ Ideal.Quotient.mk P d := by
              refine ⟨↑u⁻¹, (calc
                Ideal.Quotient.mk P f * ↑u⁻¹
                    = (Ideal.Quotient.mk P d * Ideal.Quotient.mk P fs) * ↑u⁻¹ := by
                      rw [← map_mul, ← hfs]
                  _ = Ideal.Quotient.mk P d * (↑u * ↑u⁻¹) := by rw [hu]; ring
                  _ = Ideal.Quotient.mk P d := by rw [Units.mul_inv, mul_one]).symm⟩
            exact hdiv_d.trans ⟨Ideal.Quotient.mk P gs, by rw [← map_mul, ← hgs]⟩
          · push Not at hfsM
            have hgsM : gs ∉ M := fun hgs_in ↦ by
              have h1M : (1 : IntValuedEntire) ∈ M := hsum1 ▸
                M.add_mem (M.add_mem (M.mul_mem_left a hhs_M) (M.mul_mem_left b hfsM))
                  (M.mul_mem_left c hgs_in)
              exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
            right
            obtain ⟨u, hu⟩ := hunit_of_not_mem gs hgsM
            have hdiv_d : Ideal.Quotient.mk P g ∣ Ideal.Quotient.mk P d := by
              refine ⟨↑u⁻¹, (calc
                Ideal.Quotient.mk P g * ↑u⁻¹
                    = (Ideal.Quotient.mk P d * Ideal.Quotient.mk P gs) * ↑u⁻¹ := by
                      rw [← map_mul, ← hgs]
                  _ = Ideal.Quotient.mk P d * (↑u * ↑u⁻¹) := by rw [hu]; ring
                  _ = Ideal.Quotient.mk P d := by rw [Units.mul_inv, mul_one]).symm⟩
            exact hdiv_d.trans ⟨Ideal.Quotient.mk P fs, by rw [← map_mul, ← hfs]⟩

/-- **Theorem 3.9** (principal maximal ideal, `arXiv:2110.12872`): if $P$ is a prime ideal
containing a function nonvanishing on $\mathbb{Z}$ and $M$ is the unique maximal ideal containing
$P$, then $M/P$ is maximal and principal in $\mathfrak{A}/P$. -/
theorem isPrincipal_map_maximal_quotient {P M : Ideal IntValuedEntire} (hP : P.IsPrime)
    (hM : M.IsMaximal) (hPM : P ≤ M) (hnz : ∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) :
    (Ideal.map (Ideal.Quotient.mk P) M).IsMaximal ∧
      (Ideal.map (Ideal.Quotient.mk P) M).IsPrincipal := by
  have hmax : (Ideal.map (Ideal.Quotient.mk P) M).IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J x hMJ hx_not hxJ ↦ ?_⟩
    · rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
      obtain ⟨m, hmM, hm1⟩ := h1
      have hsub : m - 1 ∈ P := Ideal.Quotient.eq.mp (hm1.trans (map_one _).symm)
      have h1M : (1 : IntValuedEntire) ∈ M := by
        have : (1 : IntValuedEntire) = m - (m - 1) := by ring
        rw [this]
        exact M.sub_mem hmM (hPM hsub)
      exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hf_not_M : f ∉ M := fun hfM ↦ hx_not (Ideal.mem_map_of_mem _ hfM)
      have htop : M ⊔ Ideal.span {f} = ⊤ := by
        by_contra hne
        exact hf_not_M ((hM.eq_of_le hne le_sup_left).symm ▸
          le_sup_right (a := M) (b := Ideal.span {f}) (Ideal.mem_span_singleton_self f))
      have h1M : (1 : IntValuedEntire) ∈ M ⊔ Ideal.span {f} := htop ▸ Submodule.mem_top
      obtain ⟨m, hmM, y, hy, hmy⟩ := Submodule.mem_sup.mp h1M
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
      have h1J : (1 : IntValuedEntire ⧸ P) ∈ J := by
        rw [← map_one (Ideal.Quotient.mk P), ← hmy, map_add, ha, map_mul]
        exact J.add_mem (hMJ (Ideal.mem_map_of_mem _ hmM)) (J.mul_mem_right _ hxJ)
      exact h1J
  refine ⟨hmax, ?_⟩
  by_cases hPM_eq : P = M
  · subst hPM_eq
    have hbot : Ideal.map (Ideal.Quotient.mk P) P = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨m, hmP, rfl⟩ := hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmP
    rw [hbot]
    exact ⟨⟨0, by simp⟩⟩
  · have hP_nmax : ¬ P.IsMaximal := fun hPm ↦ hPM_eq (hPm.eq_of_le hM.ne_top hPM)
    obtain ⟨f₀, hf₀M, hmf₀⟩ := exists_supOrderIrred_eq_one_of_isMaximal hM
    obtain ⟨_, hfnz, _, _⟩ := supOrderIrred_eq_one_iff.mp hmf₀
    have hf₀_not_P : f₀ ∉ P := fun hf₀P ↦
      hP_nmax ((isMaximal_iff_exists_supOrderIrred_eq_one hP).mpr ⟨f₀, hf₀P, hmf₀⟩)
    obtain ⟨M', _, hM_uniq⟩ :=
      existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero hP hnz
    have hM'eq : M = M' := hM_uniq M ⟨hM, hPM⟩
    refine ⟨⟨Ideal.Quotient.mk P f₀, le_antisymm ?_ ?_⟩⟩
    · intro x hx
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
      obtain ⟨g, hgM, rfl⟩ := hx
      obtain ⟨d, hd_span, _, _, _⟩ :=
        exists_gcd_of_disjoint_int (f := f₀) (g := g) (fun n ↦ Or.inl (hfnz n))
      obtain ⟨q₁, hq₁⟩ := Ideal.mem_span_singleton.mp
        (hd_span ▸ Ideal.subset_span (by simp : f₀ ∈ ({f₀, g} : Set IntValuedEntire)))
      obtain ⟨q₂, hq₂⟩ := Ideal.mem_span_singleton.mp
        (hd_span ▸ Ideal.subset_span (by simp : g ∈ ({f₀, g} : Set IntValuedEntire)))
      have hcop : IsCoprime d q₁ := by
        rw [isCoprime_iff, ← disjoint_irredDivisors_iff]
        refine Set.disjoint_left.mpr fun δ hδd hδq ↦ ?_
        rw [mem_irredDivisors_iff] at hδd hδq
        have h2 : δ ^ 2 ∣ f₀ := by rw [hq₁, pow_two]; exact mul_dvd_mul hδd.2 hδq.2
        have h2_le : (2 : ℕ∞) ≤ orderIrred δ f₀ := le_orderIrred_iff_pow_dvd.mpr h2
        have hle1 : orderIrred δ f₀ ≤ 1 := by
          rw [← hmf₀, supOrderIrred_def]
          exact le_sSup ⟨δ, mem_irredDivisors_iff.mpr ⟨hδd.1, dvd_trans hδd.2 ⟨q₁, hq₁⟩⟩, rfl⟩
        have h21 : (2 : ℕ∞) ≤ 1 := h2_le.trans hle1
        norm_num at h21
      have hd_M : d ∈ M := by
        have hd_mem : d ∈ Ideal.span ({f₀, g} : Set IntValuedEntire) :=
          hd_span ▸ Ideal.mem_span_singleton_self d
        obtain ⟨u, v, huv⟩ := Ideal.mem_span_pair.mp hd_mem
        exact huv ▸ M.add_mem (M.mul_mem_left u hf₀M) (M.mul_mem_left v hgM)
      have hq₁_not_M : q₁ ∉ M := fun hqM ↦ by
        obtain ⟨u, v, huv⟩ := hcop
        exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr
          (huv ▸ M.add_mem (M.mul_mem_left u hd_M) (M.mul_mem_left v hqM)))
      have htop : P ⊔ Ideal.span {q₁} = ⊤ := by
        by_contra hne
        obtain ⟨N, hN, hle⟩ := Ideal.exists_le_maximal (P ⊔ Ideal.span {q₁}) hne
        have hNM : N = M := (hM_uniq N ⟨hN, le_sup_left.trans hle⟩).trans hM'eq.symm
        exact hq₁_not_M (hNM ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self q₁)))
      have h1 : (1 : IntValuedEntire) ∈ P ⊔ Ideal.span {q₁} := htop ▸ Submodule.mem_top
      obtain ⟨p, hpP, y, hy, hpy⟩ := Submodule.mem_sup.mp h1
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp hy
      rw [Ideal.mem_span_singleton]
      refine ⟨Ideal.Quotient.mk P (a * q₂), ?_⟩
      rw [← map_mul, Ideal.Quotient.eq]
      have hsub : g - f₀ * (a * q₂) = p * g := by
        calc g - f₀ * (a * q₂)
            = (d * q₂) - (d * q₁) * (a * q₂) := by rw [← hq₂, ← hq₁]
          _ = (1 - a * q₁) * (d * q₂) := by ring
          _ = p * g := by
              rw [← hq₂]
              have : 1 - a * q₁ = p := by rw [← hpy, ha]; ring
              rw [this]
      rw [hsub]
      exact P.mul_mem_right g hpP
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ hf₀M

/-- **Theorem 3.9** (uniqueness of maximal ideal in $\mathfrak{A}/P$, `arXiv:2110.12872`):
for any prime ideal $P$ containing a function nonvanishing on $\mathbb{Z}$, $\mathfrak{A}/P$ has
a unique maximal ideal, and it is principal. -/
theorem existsUnique_isMaximal_quotient_and_isPrincipal {P : Ideal IntValuedEntire}
    (hP : P.IsPrime) (hnz : ∃ g ∈ P, ∀ n : ℤ, g (n : ℂ) ≠ 0) :
    ∃! m : Ideal (IntValuedEntire ⧸ P), m.IsMaximal ∧ m.IsPrincipal := by
  obtain ⟨M, ⟨hM, hPM⟩, hM_uniq⟩ :=
    existsUnique_isMaximal_of_isPrime_of_exists_forall_int_ne_zero hP hnz
  obtain ⟨hm_max, hm_prin⟩ := isPrincipal_map_maximal_quotient hP hM hPM hnz
  refine ⟨Ideal.map (Ideal.Quotient.mk P) M, ⟨hm_max, hm_prin⟩, fun m ⟨hm, _⟩ ↦ ?_⟩
  let N := Ideal.comap (Ideal.Quotient.mk P) m
  have hN : N.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  have hPN : P ≤ N := by
    intro x hxP
    change Ideal.Quotient.mk P x ∈ m
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hxP]
    exact m.zero_mem
  have hNM : N = M := hM_uniq N ⟨hN, hPN⟩
  have hmap_eq : Ideal.map (Ideal.Quotient.mk P) N = m :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective m
  rw [← hmap_eq, hNM]

/-- Helper for Theorem 3.10: contraction $P \mapsto P \cap \mathfrak{A}$ preserves and reflects
inclusion of prime ideals of $\mathcal{O}(\mathbb{C})$. -/
theorem comap_toEntireHom_le_of_le {P₁ P₂ : Ideal Complex.EntireFunction} (hP₂ : P₂.IsPrime)
    (hle : Ideal.comap toEntireHom P₁ ≤ Ideal.comap toEntireHom P₂) : P₁ ≤ P₂ := by
  intro g hgP₁
  obtain ⟨v, hv_u, h, hh⟩ := exists_isUnit_entire_mul_mem g
  have hhP₁ : h ∈ Ideal.comap toEntireHom P₁ := by
    rw [Ideal.mem_comap, toEntireHom_apply, hh]
    exact P₁.mul_mem_left v hgP₁
  have hhP₂ : v * g ∈ P₂ := by
    have := hle hhP₁
    rwa [Ideal.mem_comap, toEntireHom_apply, hh] at this
  have hv_not : v ∉ P₂ := fun hvP₂ ↦ hP₂.ne_top (Ideal.eq_top_of_isUnit_mem P₂ hvP₂ hv_u)
  exact (hP₂.mem_or_mem hhP₂).resolve_left hv_not

/-- **Theorem 3.10(i)** (injectivity, `arXiv:2110.12872`): the contraction mapping
$P \mapsto P \cap \mathfrak{A}$ on prime ideals of $\mathcal{O}(\mathbb{C})$ is injective. -/
theorem comap_toEntireHom_injective {P₁ P₂ : Ideal Complex.EntireFunction}
    (hP₁ : P₁.IsPrime) (hP₂ : P₂.IsPrime)
    (heq : Ideal.comap toEntireHom P₁ = Ideal.comap toEntireHom P₂) : P₁ = P₂ :=
  le_antisymm (comap_toEntireHom_le_of_le hP₂ heq.le) (comap_toEntireHom_le_of_le hP₁ heq.ge)

/-- `PrimeSpectrum.comap toEntireHom` is injective (`Theorem 3.10(i)`). -/
theorem primeSpectrum_comap_injective : Function.Injective (PrimeSpectrum.comap toEntireHom) :=
  fun P₁ P₂ h ↦ PrimeSpectrum.ext (comap_toEntireHom_injective P₁.isPrime P₂.isPrime
    (congrArg PrimeSpectrum.asIdeal h))

/-- **Theorem 3.10(i)** (non-surjectivity, `arXiv:2110.12872`): the contraction mapping
$P \mapsto P \cap \mathfrak{A}$ is not surjective onto the prime ideals of $\mathfrak{A}$, as
witnessed by $M_{0,2}$. -/
theorem not_surjective_comap_toEntireHom :
    ∃ Q : Ideal IntValuedEntire, Q.IsPrime ∧
      ∀ P : Ideal Complex.EntireFunction, P.IsPrime → Ideal.comap toEntireHom P ≠ Q := by
  refine ⟨fixedModIdeal 0 2, (isMaximal_fixedModIdeal 0 Int.prime_two).isPrime, fun P hP heq ↦ ?_⟩
  let I : Ideal Complex.EntireFunction := RingHom.ker (Complex.EntireFunction.evalRingHom 0)
  have hI_max : I.IsMaximal := by
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ ?_, fun J f hIJ hf_not hfJ ↦ ?_⟩
    · dsimp only [I] at h1
      rw [RingHom.mem_ker, Complex.EntireFunction.evalRingHom_apply,
        Complex.EntireFunction.one_apply] at h1
      exact one_ne_zero h1
    · have hf0 : f 0 ≠ 0 := by simpa [I] using hf_not
      have hcoord_mem : Complex.EntireFunction.coord ∈ J :=
        hIJ (by simp [I])
      have hdisj : Disjoint Complex.EntireFunction.coord.zeroSet f.zeroSet :=
        Set.disjoint_left.mpr fun z hzc hzf ↦ by
          have hz0 : z = 0 := by simpa using hzc
          exact hf0 (hz0 ▸ Complex.EntireFunction.mem_zeroSet_iff.mp hzf)
      obtain ⟨u, v, huv⟩ :=
        Complex.EntireFunction.exists_mul_add_mul_eq_one_of_disjoint_zeroSet hdisj
      rw [← huv]
      exact J.add_mem (J.mul_mem_left u hcoord_mem) (J.mul_mem_left v hfJ)
  have hI_le : Ideal.comap toEntireHom I ≤ Ideal.comap toEntireHom P := by
    rw [heq]
    intro f hf
    dsimp only [I] at hf
    rw [Ideal.mem_comap, toEntireHom_apply, RingHom.mem_ker,
      Complex.EntireFunction.evalRingHom_apply, coe_toEntire] at hf
    rw [mem_fixedModIdeal_iff, intVal_eq_zero_iff.mpr (by simpa using hf)]
    exact dvd_zero 2
  have hIP : I ≤ P := comap_toEntireHom_le_of_le hP hI_le
  have hIP_eq : I = P := hI_max.eq_of_le hP.ne_top hIP
  have h2_mem : ((2 : ℕ) : IntValuedEntire) ∈ fixedModIdeal 0 2 := by
    rw [mem_fixedModIdeal_iff, intVal_natCast]; exact dvd_refl _
  rw [← heq, Ideal.mem_comap, ← hIP_eq] at h2_mem
  dsimp only [I] at h2_mem
  rw [RingHom.mem_ker, toEntireHom_apply, toEntire_natCast,
    Complex.EntireFunction.evalRingHom_apply, Complex.EntireFunction.natCast_apply] at h2_mem
  norm_num at h2_mem

/-- `PrimeSpectrum.comap toEntireHom` is not surjective (`Theorem 3.10(i)`). -/
theorem primeSpectrum_comap_not_surjective :
    ¬ Function.Surjective (PrimeSpectrum.comap toEntireHom) := by
  intro hsurj
  obtain ⟨Q, hQ, hQ_not⟩ := not_surjective_comap_toEntireHom
  obtain ⟨P, hP⟩ := hsurj ⟨Q, hQ⟩
  exact hQ_not P.asIdeal P.isPrime (congrArg PrimeSpectrum.asIdeal hP)

/-- **Theorem 3.10(ii)** (`arXiv:2110.12872`): for a maximal ideal $M$ of $\mathcal{O}(\mathbb{C})$,
$M \cap \mathfrak{A}$ is maximal in $\mathfrak{A}$ if and only if $M$ contains an entire
function that does not vanish on $\mathbb{Z}$. -/
theorem isMaximal_comap_toEntireHom_iff {M : Ideal Complex.EntireFunction} (hM : M.IsMaximal) :
    (Ideal.comap toEntireHom M).IsMaximal ↔ ∃ h ∈ M, ∀ n : ℤ, h (n : ℂ) ≠ 0 := by
  constructor
  · intro hcomap
    have h2_not : ((2 : ℕ) : IntValuedEntire) ∉ Ideal.comap toEntireHom M := fun h2 ↦ by
      rw [Ideal.mem_comap, toEntireHom_apply, toEntire_natCast] at h2
      have h2_u : IsUnit ((2 : ℕ) : Complex.EntireFunction) :=
        Complex.EntireFunction.isUnit_iff.mpr fun z ↦ by
          rw [Complex.EntireFunction.natCast_apply]; norm_num
      exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h2 h2_u)
    obtain ⟨_, h, hhM, hd⟩ := exists_coprime_of_isMaximal_of_not_mem hcomap h2_not
    rw [Ideal.mem_comap, toEntireHom_apply] at hhM
    refine ⟨h.toEntire, hhM, fun n hn0 ↦ ?_⟩
    have h1 := congrArg (fun u : IntValuedEntire ↦ u.intVal n) hd
    rw [intVal_add, intVal_mul, intVal_natCast, intVal_eq_zero_iff.mpr hn0, add_zero, intVal_one]
      at h1
    omega
  · rintro ⟨h, hhM, hhnz⟩
    refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ hM.ne_top ((Ideal.eq_top_iff_one M).mpr (by
      rwa [Ideal.mem_comap, toEntireHom_apply, toEntire_one] at h1)), fun J f hIJ hf_not hfJ ↦ ?_⟩
    have hf_not_M : f.toEntire ∉ M := fun hfM ↦
      hf_not (by rwa [Ideal.mem_comap, toEntireHom_apply])
    have htop : M ⊔ Ideal.span {f.toEntire} = ⊤ := by
      by_contra hne
      exact hf_not_M ((hM.eq_of_le hne le_sup_left).symm ▸
        le_sup_right (a := M) (b := Ideal.span {f.toEntire})
          (Ideal.mem_span_singleton_self f.toEntire))
    have h1M : (1 : Complex.EntireFunction) ∈ M ⊔ Ideal.span {f.toEntire} :=
      htop ▸ Submodule.mem_top
    obtain ⟨m, hmM, y, hy, hmy⟩ := Submodule.mem_sup.mp h1M
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hy
    obtain ⟨κ, hκ⟩ := exists_entire_apply_int_eq (fun n ↦ g (n : ℂ) / h (n : ℂ))
    let H₀ := g - κ * h
    have hH_mem : ∀ n : ℤ, ∃ k : ℤ, H₀ (n : ℂ) = k := fun n ↦ ⟨0, by
      simp only [H₀, Complex.EntireFunction.sub_apply, Complex.EntireFunction.mul_apply,
        hκ n, div_mul_cancel₀ _ (hhnz n), sub_self, Int.cast_zero]⟩
    let H : IntValuedEntire := ⟨H₀, hH_mem⟩
    have hH_to : H.toEntire = H₀ := rfl
    have hprod_mem : H * f - 1 ∈ Ideal.comap toEntireHom M := by
      rw [Ideal.mem_comap, toEntireHom_apply, toEntire_sub, toEntire_mul, toEntire_one, hH_to]
      have heq : H₀ * f.toEntire - 1 = (-m) - κ * f.toEntire * h := by
        have hgf1 : g * f.toEntire - 1 = -m := by
          have : m + g * f.toEntire = 1 := by rw [mul_comm g f.toEntire, ← hg, hmy]
          calc g * f.toEntire - 1 = g * f.toEntire - (m + g * f.toEntire) := by rw [this]
            _ = -m := by ring
        calc (g - κ * h) * f.toEntire - 1 = (g * f.toEntire - 1) - κ * f.toEntire * h := by ring
          _ = (-m) - κ * f.toEntire * h := by rw [hgf1]
      rw [heq]
      exact M.sub_mem (M.neg_mem hmM) (M.mul_mem_left _ hhM)
    have h1_eq : (1 : IntValuedEntire) = H * f - (H * f - 1) := by ring
    rw [h1_eq]
    exact J.sub_mem (J.mul_mem_left H hfJ) (hIJ hprod_mem)

end ValuationQuotientsAndContraction

end IntValuedEntire

end Papers.arxiv_2110_12872
