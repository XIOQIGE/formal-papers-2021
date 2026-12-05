module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Xu, Melis Bolat, Elif Kaya, Serkan
   Onar, Bayram Ali Ersoy, Kostaq Hila, "$r$-Hyperideals and Generalizations of $r$-Hyperideals
   in Krasner Hyperrings", arXiv:2110.10264 (v1), https://arxiv.org/abs/2110.10264. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_10264.Defs
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Span
import all Papers.arxiv_2110_10264.Defs

/-!
# Properties and Characterizations of $r$-Hyperideals in Krasner Hyperrings

This module formalizes Section 3 (`$r$-Hyperideals`) of Xu, Bolat, Kaya, Onar, Ersoy, and Hila
(`arXiv:2110.10264v1`), together with counterexamples documenting subtle edge cases in the
source statements (Theorem 1(c), Corollary 1(j)/2(b), Corollary 3(d), Theorems 3–4, and
Theorems 7–8).

## Main declarations
- `Papers.arxiv_2110_10264.theorem_1`, `Papers.arxiv_2110_10264.theorem_1_c_counterexample`:
  four-way characterization of $r$-hyperideals via multiplication images, regular colon
  hyperideals, and contractions from the total quotient hyperring `Q(R)`.
- `Papers.arxiv_2110_10264.corollary_1_a`–`corollary_1_j_counterexample`:
  closure under intersections and colons, zero-divisor containment, minimal primes, minimal
  hyperideals in reduced hyperrings, pure and von Neumann regular hyperideals, strong
  annihilator condition characterization, and join non-closure in `ZMod 6`.
- `Papers.arxiv_2110_10264.remark_1_a`, `Papers.arxiv_2110_10264.remark_1_b`: contraction
  criteria for products and joins of $r$-hyperideals.
- `Papers.arxiv_2110_10264.lemma_2_a`, `Papers.arxiv_2110_10264.lemma_2_b`,
  `Papers.arxiv_2110_10264.proposition_1_a`, `Papers.arxiv_2110_10264.proposition_1_b`,
  `Papers.arxiv_2110_10264.theorem_2`: ideal-theoretic characterization and cancellation laws.
- `Papers.arxiv_2110_10264.theorem_3`, `Papers.arxiv_2110_10264.theorem_4`,
  `Papers.arxiv_2110_10264.theorem_5`: behavior under homomorphisms and characterization of
  Krasner domains.
- `Papers.arxiv_2110_10264.proposition_2`, `Papers.arxiv_2110_10264.proposition_3_a`,
  `Papers.arxiv_2110_10264.proposition_3_b`,
  `Papers.arxiv_2110_10264.corollary_2_a`–`corollary_2_c`:
  idempotent-generated hyperideals, annihilator sums, direct summands, and the socle.
- `Papers.arxiv_2110_10264.proposition_4`, `Papers.arxiv_2110_10264.proposition_5`,
  `Papers.arxiv_2110_10264.corollary_3_abc`, `Papers.arxiv_2110_10264.DualInt`,
  `Papers.arxiv_2110_10264.corollary_3_d_counterexample_zmod6`,
  `Papers.arxiv_2110_10264.corollary_3_d_counterexample_dual`: $pr$-hyperideals and the
  nilradical.
- `Papers.arxiv_2110_10264.theorem_6`, `Papers.arxiv_2110_10264.theorem_7`,
  `Papers.arxiv_2110_10264.theorem_8`, `Papers.arxiv_2110_10264.proposition_6`–`proposition_9`:
  $z^0$-hyperideals, prime and maximal $r$-hyperideals, and Property A.
-/

namespace Papers.arxiv_2110_10264

public section

section Helpers
variable {R : Type*} [CommKrasnerHyperring R]

private lemma mul_mem_hyperideal_mul {I J : Hyperideal R} {a b : R} (ha : a ∈ I) (hb : b ∈ J) :
    a * b ∈ I * J :=
  Hyperideal.mem_mul_iff.mpr ⟨[(a, b)], List.cons_ne_nil _ _, fun p hp ↦ by
    rw [List.mem_singleton] at hp; subst hp; exact ⟨ha, hb⟩, by simp⟩

private lemma hyperideal_mul_comm (I J : Hyperideal R) : I * J = J * I := by
  have hle : ∀ A B : Hyperideal R, A * B ≤ B * A := fun A B x hx ↦ by
    rcases Hyperideal.mem_mul_iff_exists_list.mp hx with ⟨l, hl, hxl⟩
    refine Hyperideal.mem_mul_iff_exists_list.mpr ⟨l.map Prod.swap, fun p hp ↦ ?_, ?_⟩
    · rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
      exact ⟨(hl q hq).2, (hl q hq).1⟩
    · have hmap : (l.map Prod.swap).map (fun p : R × R ↦ p.1 * p.2) =
          l.map (fun p : R × R ↦ p.1 * p.2) := by
        rw [List.map_map]; congr 1 with p; exact mul_comm p.2 p.1
      rwa [hmap]
  exact le_antisymm (hle I J) (hle J I)

private lemma exists_neg_idempotent_complement {e : R} (he : e * e = e) :
    ∃ t ∈ HyperAdd.hadd (1 : R) (-e), e * t = 0 := by
  have h0 : (0 : R) ∈ (e * ·) '' HyperAdd.hadd (1 : R) (-e) := by
    rw [NonUnitalKrasnerHyperring.mul_hadd, mul_one, NonUnitalKrasnerHyperring.mul_neg, he]
    exact Polygroup.zero_mem_hadd_neg e
  rcases h0 with ⟨t, ht, het⟩; exact ⟨t, ht, het⟩

private lemma nontrivial_of_ne_top {I : Hyperideal R} (hI : I ≠ ⊤) : Nontrivial R :=
  ⟨⟨1, 0, fun h10 ↦ hI (Hyperideal.eq_top_iff_one_mem.mpr (h10 ▸ I.zero_mem))⟩⟩

private lemma nontrivial_of_ne_zero {x : R} (hx : x ≠ 0) : Nontrivial R := ⟨⟨x, 0, hx⟩⟩

private lemma two_dvd_mul_int {a b : ℤ} (h : (2 : ℤ) ∣ a * b) : (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b := by
  rcases Int.emod_two_eq_zero_or_one a with ha | ha
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · rcases Int.emod_two_eq_zero_or_one b with hb | hb
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · exfalso; obtain ⟨k, hk⟩ := h
      have hmod := Int.mul_emod a b 2; rw [hk, ha, hb] at hmod; omega

private lemma exists_prime_le_disjoint {I P : Hyperideal R} (hP : P.IsPrime)
    {x : R} (hx_reg : ∀ n : ℕ, ∀ y : R, y * x ^ n ∈ I → y ∈ P) :
    ∃ Q : Hyperideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ x ∉ Q := by
  let T : Submonoid R :=
    { carrier := {z : R | ∃ (y : R) (n : ℕ), y ∉ P ∧ z = y * x ^ n}
      one_mem' := ⟨1, 0, fun h1 ↦ hP.1 (Hyperideal.eq_top_iff_one_mem.mpr h1), by simp⟩
      mul_mem' := by
        rintro _ _ ⟨y₁, n, hy₁, rfl⟩ ⟨y₂, m, hy₂, rfl⟩
        refine ⟨y₁ * y₂, n + m, fun hmul ↦ ?_, by rw [pow_add]; ac_rfl⟩
        exact ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 y₁ y₂ hmul).elim hy₁ hy₂ }
  have hdisj : Disjoint (I : Set R) (T : Set R) := by
    rw [Set.disjoint_left]; rintro _ hzI ⟨y, n, hyP, rfl⟩; exact hyP (hx_reg n y hzI)
  obtain ⟨M, hMmax, hIM⟩ := Hyperideal.exists_le_isMaximal
    (fun htop ↦ (KrasnerLocalization.mapIdeal_eq_top_iff T I).mp htop hdisj)
  let Q := Hyperideal.comap (KrasnerLocalization.locKrasnerHom T) M
  have hQprime : Q.IsPrime := (KrasnerLocalization.primeOrderIso T).symm ⟨M, hMmax.isPrime⟩ |>.2.1
  have hQdisj : Disjoint (Q : Set R) (T : Set R) :=
    (KrasnerLocalization.primeOrderIso T).symm ⟨M, hMmax.isPrime⟩ |>.2.2
  refine ⟨Q, hQprime, fun z hzI ↦ hIM (KrasnerLocalization.mk_mem_mapIdeal hzI 1), ?_, ?_⟩
  · intro y hyQ; by_contra hyP
    exact Set.disjoint_left.mp hQdisj hyQ ⟨y, 0, hyP, by simp⟩
  · intro hxQ
    exact Set.disjoint_left.mp hQdisj hxQ
      ⟨1, 1, fun h1 ↦ hP.1 (Hyperideal.eq_top_iff_one_mem.mpr h1), by simp⟩

private lemma discrete_int_span2_not_isRHyperideal :
    ¬ IsRHyperideal (DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ))) := by
  intro hNr
  have h2 : (⟨2⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∈
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ)) := by
    change (2 : ℤ) * 1 ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
    exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  have hann2 : ann (⟨2⟩ : DiscreteHyper ℤ) = ⊥ :=
    (discrete_ann_eq_bot_iff (2 : ℤ)).mpr fun r hr ↦ by omega
  have h1 : (⟨1⟩ : DiscreteHyper ℤ) ∈
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ)) :=
    hNr.mem_of_mul_mem h2 hann2
  change (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at h1
  rw [Ideal.mem_span_singleton] at h1; omega

private lemma discrete_zmod6_span2_isRHyperideal :
    IsRHyperideal
      (DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)))) := by
  rw [discrete_isRHyperideal_iff]; simp only [Ideal.mem_span_singleton]
  refine ⟨by rintro ⟨k, hk⟩; fin_cases k <;> revert hk <;> decide, fun a b ⟨k, hk⟩ hr ↦ ?_⟩
  have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  fin_cases a <;> dsimp only at hk ⊢
  · exfalso; exact absurd (h1 (by decide)) (by decide)
  · exact ⟨k, by rw [← one_mul b]; exact hk⟩
  · exfalso; exact absurd (h3 (by decide)) (by decide)
  · exfalso; exact absurd (h2 (by decide)) (by decide)
  · exfalso; exact absurd (h3 (by decide)) (by decide)
  · refine ⟨5 * k, ?_⟩
    calc b = (5 * 5) * b := by rw [show (5 : ZMod 6) * 5 = 1 by decide, one_mul]
      _ = 5 * (⟨5, by decide⟩ * b) := mul_assoc _ _ _
      _ = 5 * (2 * k) := by rw [hk]
      _ = 2 * (5 * k) := by ring

private lemma discrete_zmod6_span3_isRHyperideal :
    IsRHyperideal
      (DiscreteHyper.hyperidealOrderIso (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)))) := by
  rw [discrete_isRHyperideal_iff]; simp only [Ideal.mem_span_singleton]
  refine ⟨by rintro ⟨k, hk⟩; fin_cases k <;> revert hk <;> decide, fun a b ⟨k, hk⟩ hr ↦ ?_⟩
  have h1 := hr 1; have h2 := hr 2; have h3 := hr 3
  fin_cases a <;> dsimp only at hk ⊢
  · exfalso; exact absurd (h1 (by decide)) (by decide)
  · exact ⟨k, by rw [← one_mul b]; exact hk⟩
  · exfalso; exact absurd (h3 (by decide)) (by decide)
  · exfalso; exact absurd (h2 (by decide)) (by decide)
  · exfalso; exact absurd (h3 (by decide)) (by decide)
  · refine ⟨5 * k, ?_⟩
    calc b = (5 * 5) * b := by rw [show (5 : ZMod 6) * 5 = 1 by decide, one_mul]
      _ = 5 * (⟨5, by decide⟩ * b) := mul_assoc _ _ _
      _ = 5 * (3 * k) := by rw [hk]
      _ = 3 * (5 * k) := by ring

private lemma discrete_zmod6_span2_sup_span3_not_isRHyperideal :
    ¬ IsRHyperideal
      (DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))) ⊔
        DiscreteHyper.hyperidealOrderIso (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)))) := by
  intro hsup
  refine hsup.ne_top (Hyperideal.eq_top_iff_one_mem.mpr ?_)
  have h4 : (⟨4⟩ : DiscreteHyper (ZMod 6)) ∈
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))) := by
    change (4 : ZMod 6) ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))
    exact Ideal.mem_span_singleton.mpr ⟨2, by decide⟩
  have h3 : (⟨3⟩ : DiscreteHyper (ZMod 6)) ∈
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))) := by
    change (3 : ZMod 6) ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))
    exact Ideal.mem_span_singleton.mpr ⟨1, by decide⟩
  exact Hyperideal.mem_sup_iff.mpr ⟨⟨4⟩, h4, ⟨3⟩, h3,
    Set.mem_singleton_iff.mpr (DiscreteHyper.ext (by decide))⟩

end Helpers

/-! ### Theorem 1 & Erratum 2 -/

section Theorem1
variable {R : Type*} [CommKrasnerHyperring R]

/-- **Theorem 1** (`arXiv:2110.10264v1`, Section 3): Four-way characterization of
$r$-hyperideals in a commutative Krasner hyperring `R` for a proper hyperideal `N ≠ ⊤`. -/
theorem theorem_1 {N : Hyperideal R} (hN : N ≠ ⊤) :
    List.TFAE
      [ IsRHyperideal N,
        ∀ a ∈ regularSet R,
          ((a * ·) '' (Set.univ : Set R)) ∩ (N : Set R) = (a * ·) '' (N : Set R),
        ∀ a ∈ regularSet R, colonElem N a = N,
        ∃ M : Hyperideal (quotientHyperring R),
          N = Hyperideal.comap (quotientHyperringHom R) M ] := by
  tfae_have 1 → 2 := fun hNr a ha ↦ Set.ext fun y ↦ by
    simp only [Set.mem_inter_iff, Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨⟨x, _, hax⟩, hyN⟩ ↦ ⟨x, hNr.mem_of_mul_mem (hax ▸ hyN) ha, hax⟩,
      fun ⟨x, hxN, hax⟩ ↦ ⟨⟨x, Set.mem_univ x, hax⟩, hax ▸ N.mul_left_mem a hxN⟩⟩
  tfae_have 2 → 3 := fun hb a ha ↦ le_antisymm (fun x hx ↦ by
    have hax : a * x ∈ ((a * ·) '' (Set.univ : Set R)) ∩ (N : Set R) :=
      ⟨⟨x, Set.mem_univ x, rfl⟩, by rw [mul_comm]; exact hx⟩
    rw [hb a ha] at hax; rcases hax with ⟨y, hyN, hay⟩
    rwa [← eq_of_mul_eq_of_ann_eq_bot ha hay]) (le_colonElem N a)
  tfae_have 3 → 4 := fun hc ↦ ⟨KrasnerLocalization.mapIdeal (regularSubmonoid R) N,
    le_antisymm (fun _ hxN ↦ KrasnerLocalization.mk_mem_mapIdeal hxN 1) fun x hxM ↦ by
      change KrasnerLocalization.mk (regularSubmonoid R) x 1 ∈
        KrasnerLocalization.mapIdeal (regularSubmonoid R) N at hxM
      rcases KrasnerLocalization.mk_mem_mapIdeal_iff.mp hxM with ⟨u, hux⟩
      have hxu : x ∈ colonElem N (u : R) := by rw [mem_colonElem, mul_comm]; exact hux
      rwa [hc (u : R) u.2] at hxu⟩
  tfae_have 4 → 1 := by
    rintro ⟨M, rfl⟩
    refine ⟨hN, fun a b hab ha ↦ ?_⟩
    let s : regularSubmonoid R := ⟨a, ha⟩
    have hmul : KrasnerLocalization.mk (regularSubmonoid R) 1 s *
        KrasnerLocalization.mk (regularSubmonoid R) (a * b) 1 ∈ M := M.mul_left_mem _ hab
    have hsimp : KrasnerLocalization.mk (regularSubmonoid R) 1 s *
        KrasnerLocalization.mk (regularSubmonoid R) (a * b) 1 =
        KrasnerLocalization.mk (regularSubmonoid R) b 1 := by
      rw [KrasnerLocalization.mk_mul, one_mul, mul_comm a b, mul_one, ← one_mul s]
      exact KrasnerLocalization.mk_mul_cancel (regularSubmonoid R) b 1 s
    rwa [hsimp] at hmul
  tfae_finish

/-- **Erratum 2** (`arXiv:2110.10264v1`, Theorem 1(c)): Over `DiscreteHyper ℤ`, the even
hyperideal `N = 2ℤ` satisfies `(N : a) = N` for all `a ∈ r(ℤ) \ N` (the odd integers), yet
`N` is not an $r$-hyperideal since `2 * 1 ∈ 2ℤ` with `ann(2) = 0` and `1 ∉ 2ℤ`. -/
theorem theorem_1_c_counterexample :
    let N : Hyperideal (DiscreteHyper ℤ) :=
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ))
    (∀ a ∈ regularSet (DiscreteHyper ℤ) \ (N : Set (DiscreteHyper ℤ)), colonElem N a = N) ∧
      ¬ IsRHyperideal N := by
  intro N
  refine ⟨fun ⟨z⟩ ⟨_, hzN⟩ ↦ le_antisymm (fun ⟨w⟩ hw ↦ ?_) (le_colonElem N ⟨z⟩),
    discrete_int_span2_not_isRHyperideal⟩
  rw [mem_colonElem] at hw
  change w * z ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at hw
  change ¬ (z ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)) at hzN
  change w ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
  rw [Ideal.mem_span_singleton] at hw hzN ⊢
  exact (two_dvd_mul_int hw).resolve_right hzN

end Theorem1

/-! ### Corollary 1 -/

section Corollary1
variable {R : Type*} [CommKrasnerHyperring R]

/-- **Corollary 1(a)** (`arXiv:2110.10264v1`, Section 3): In a nontrivial commutative Krasner
hyperring `R`, the zero hyperideal `⊥` is an $r$-hyperideal. -/
theorem corollary_1_a [Nontrivial R] : IsRHyperideal (⊥ : Hyperideal R) := by
  refine ⟨fun hbot ↦ (one_ne_zero : (1 : R) ≠ 0) (Hyperideal.mem_bot.mp (hbot ▸ trivial)),
    fun a b hab ha ↦ ?_⟩
  rw [Hyperideal.mem_bot] at hab ⊢; rw [mul_comm] at hab
  exact (ann_eq_bot_iff.mp ha) b hab

/-- **Corollary 1(b)** (`arXiv:2110.10264v1`, Section 3): Any nonempty intersection of
$r$-hyperideals is an $r$-hyperideal. -/
theorem corollary_1_b {ι : Sort*} (N : ι → Hyperideal R) [Nonempty ι]
    (h : ∀ i, IsRHyperideal (N i)) : IsRHyperideal (⨅ i, N i) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun htop ↦ (h i₀).ne_top (top_unique (htop ▸ iInf_le N i₀)), fun a b hab ha ↦ ?_⟩
  rw [Hyperideal.mem_iInf] at hab ⊢; exact fun i ↦ (h i).mem_of_mul_mem (hab i) ha

/-- **Corollary 1(c)** (`arXiv:2110.10264v1`, Section 3): Every $r$-hyperideal consists
entirely of zero divisors (`N ⊆ zd(R)`). -/
theorem corollary_1_c {N : Hyperideal R} (hN : IsRHyperideal N) :
    (N : Set R) ⊆ zeroDivisorSet R := fun a haN hann ↦
  hN.ne_top (Hyperideal.eq_top_iff_one_mem.mpr (hN.mem_of_mul_mem (by simpa using haN) hann))

/-- **Corollary 1(d)** (`arXiv:2110.10264v1`, Section 3): Every $r$-hyperideal is a
$pr$-hyperideal. -/
theorem corollary_1_d {N : Hyperideal R} (hN : IsRHyperideal N) : IsPRHyperideal N :=
  ⟨hN.ne_top, fun _ _ hab ha ↦ Hyperideal.le_radical (hN.mem_of_mul_mem hab ha)⟩

/-- **Corollary 1(e), Part 1** (`arXiv:2110.10264v1`, Section 3): A prime hyperideal is an
$r$-hyperideal if and only if it consists entirely of zero divisors. -/
theorem corollary_1_e_iff {P : Hyperideal R} (hP : P.IsPrime) :
    IsRHyperideal P ↔ (P : Set R) ⊆ zeroDivisorSet R :=
  ⟨corollary_1_c, fun hsub ↦ ⟨hP.ne_top, fun a b hab ha ↦
    ((Hyperideal.isPrime_iff_mem_mul.mp hP).2 a b hab).resolve_left fun ha' ↦ hsub ha' ha⟩⟩

/-- **Corollary 1(e), Part 2** (`arXiv:2110.10264v1`, Section 3): Every minimal prime
hyperideal of `R` is an $r$-hyperideal. -/
theorem corollary_1_e_minimal {P : Hyperideal R} (hP : P ∈ MinPrimeOver (⊥ : Hyperideal R)) :
    IsRHyperideal P := by
  rw [mem_minPrimeOver_iff] at hP
  refine (corollary_1_e_iff hP.1.1).mpr fun x hxP hann ↦ ?_
  have hreg : ∀ n : ℕ, ∀ y : R, y * x ^ n ∈ (⊥ : Hyperideal R) → y ∈ P := by
    intro n y hy; rw [Hyperideal.mem_bot] at hy
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [pow_zero, mul_one] at hy; rw [hy]; exact P.zero_mem
    · rw [(ann_eq_bot_iff.mp (ann_pow_eq_bot hann hn)) y hy]; exact P.zero_mem
  obtain ⟨Q, hQprime, _, hQP, hxQ⟩ := exists_prime_le_disjoint hP.1.1 hreg
  exact hxQ ((hP.2 hQprime bot_le hQP) hxP)

/-- **Corollary 1(f), general case** (`arXiv:2110.10264v1`, Section 3): If `N` is an
$r$-hyperideal and `S ⊈ N`, then `(N : S)` is an $r$-hyperideal. -/
theorem corollary_1_f {N : Hyperideal R} (hN : IsRHyperideal N) {S : Set R}
    (hSN : ¬ (S ⊆ (N : Set R))) : IsRHyperideal (colonSet N S) := by
  refine ⟨fun htop ↦ hSN fun s hs ↦ ?_, fun a b hab ha ↦ ?_⟩
  · simpa using mem_colonSet.mp (htop ▸ trivial : (1 : R) ∈ colonSet N S) s hs
  · rw [mem_colonSet] at hab ⊢
    exact fun s hs ↦ hN.mem_of_mul_mem (by rw [← mul_assoc]; exact hab s hs) ha

/-- **Corollary 1(f), element annihilator** (`arXiv:2110.10264v1`, Section 3): For any
nonzero element `x`, `ann(x)` is an $r$-hyperideal. -/
theorem corollary_1_f_ann_elem {x : R} (hx : x ≠ 0) : IsRHyperideal (ann x) := by
  have : Nontrivial R := nontrivial_of_ne_zero hx
  rw [← annSet_singleton, ← colonSet_bot]
  exact corollary_1_f corollary_1_a fun hsub ↦
    hx (Hyperideal.mem_bot.mp (hsub (Set.mem_singleton x)))

/-- **Corollary 1(f), subset annihilator** (`arXiv:2110.10264v1`, Section 3): For any subset
`S` not contained in `{0}`, `ann(S)` is an $r$-hyperideal. -/
theorem corollary_1_f_ann_set {S : Set R} (hS : ¬ (S ⊆ ({0} : Set R))) :
    IsRHyperideal (annSet S) := by
  have hne : ∃ s ∈ S, s ≠ 0 := by
    by_contra! h; exact hS fun s hs ↦ Set.mem_singleton_iff.mpr (h s hs)
  rcases hne with ⟨s, _, hs0⟩
  have : Nontrivial R := nontrivial_of_ne_zero hs0
  rw [← colonSet_bot]
  exact corollary_1_f corollary_1_a fun hsub ↦ hS fun t ht ↦ Hyperideal.mem_bot.mp (hsub ht)

private lemma exists_idempotent_span_of_isAtom (hred : IsReducedHyperring R)
    {I : Hyperideal R} (hI : IsAtom I) :
    ∃ e : R, e * e = e ∧ I = Hyperideal.span ({e} : Set R) := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra! h; exact hI.1 (le_antisymm (fun z hz ↦ Hyperideal.mem_bot.mpr (h z hz)) bot_le)
  have hx2_ne : x ^ 2 ≠ 0 := fun h0 ↦ hx0 (hred x 2 h0)
  have hx2I : x ^ 2 ∈ I := by rw [pow_two]; exact I.mul_left_mem x hxI
  have hspan_x2 : Hyperideal.span ({x ^ 2} : Set R) = I := by
    refine (hI.le_iff.mp (Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr hx2I))).resolve_left
      fun hbot ↦ hx2_ne
        (Hyperideal.mem_bot.mp (hbot ▸ Hyperideal.subset_span (Set.mem_singleton _)))
  obtain ⟨r, hr⟩ := Hyperideal.mem_span_singleton.mp (hspan_x2 ▸ hxI : x ∈ Hyperideal.span {x ^ 2})
  let e := r * x
  have hee : e * e = e := by
    calc (r * x) * (r * x) = r * (r * x ^ 2) := by rw [pow_two]; ac_rfl
      _ = r * x := by rw [hr]
  have hex : e * x = x := by
    calc (r * x) * x = r * x ^ 2 := by rw [pow_two, mul_assoc]
      _ = x := hr
  refine ⟨e, hee, le_antisymm ?_ (Hyperideal.span_le.mpr
    (Set.singleton_subset_iff.mpr (I.mul_left_mem r hxI)))⟩
  rw [← hspan_x2, Hyperideal.span_le, Set.singleton_subset_iff, pow_two]
  exact (Hyperideal.span ({e} : Set R)).mul_left_mem x
    (Hyperideal.mem_span_singleton.mpr ⟨x, by rw [mul_comm, hex]⟩)

/-- **Corollary 1(g)** (`arXiv:2110.10264v1`, Section 3): Every minimal nonzero hyperideal of
a reduced commutative Krasner hyperring is an $r$-hyperideal. -/
theorem corollary_1_g (hred : IsReducedHyperring R)
    {I : Hyperideal R} (hI : IsAtom I) (hItop : I ≠ ⊤) : IsRHyperideal I := by
  obtain ⟨e, hee, rfl⟩ := exists_idempotent_span_of_isAtom hred hI
  refine ⟨hItop, fun a b hab ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := Hyperideal.mem_span_singleton.mp hab
  have hmul : a * (b * e) = a * b := by
    calc a * (b * e) = (a * b) * e := (mul_assoc a b e).symm
      _ = (c * e) * e := by rw [hc]
      _ = c * (e * e) := mul_assoc c e e
      _ = a * b := by rw [hee, hc]
  rw [← eq_of_mul_eq_of_ann_eq_bot ha hmul]
  exact Hyperideal.mem_span_singleton.mpr ⟨b, rfl⟩

/-- **Corollary 1(h), Part 1** (`arXiv:2110.10264v1`, Section 3): Every pure hyperideal is an
$r$-hyperideal. -/
theorem corollary_1_h_pure {N : Hyperideal R} (hN : IsPureHyperideal N) : IsRHyperideal N := by
  refine ⟨hN.1, fun a b hab ha ↦ ?_⟩
  obtain ⟨c, hcN, habc⟩ := hN.2 (a * b) hab
  rw [mul_assoc] at habc
  rw [eq_of_mul_eq_of_ann_eq_bot ha habc]
  exact N.mul_left_mem b hcN

/-- **Corollary 1(h), Part 2** (`arXiv:2110.10264v1`, Section 3): Every von Neumann regular
hyperideal is an $r$-hyperideal. -/
theorem corollary_1_h_vnr {N : Hyperideal R} (hN : IsVNRegularHyperideal N) :
    IsRHyperideal N := by
  refine corollary_1_h_pure ⟨hN.1, fun a haN ↦ ?_⟩
  obtain ⟨x, haxa⟩ := hN.2 a haN
  exact ⟨x * a, N.mul_left_mem x haN, by rw [← mul_assoc]; exact haxa⟩

/-- **Corollary 1(i)** (`arXiv:2110.10264v1`, Section 3): When `R` satisfies the strong
annihilator condition (`s.a.c.`), a proper hyperideal `N` is an $r$-hyperideal iff
`J * K ≤ N` and `ann(J) = ⊥` with `J` finitely generated imply `K ≤ N`. -/
theorem corollary_1_i (hsac : SatisfiesSAC R) {N : Hyperideal R} (hN : N ≠ ⊤) :
    IsRHyperideal N ↔
      ∀ J K : Hyperideal R, IsFGHyperideal J → J * K ≤ N → annSet (J : Set R) = ⊥ → K ≤ N := by
  refine ⟨fun hNr J K hJfg hJK hann ↦ ?_, fun hcond ↦ ⟨hN, fun a b hab ha ↦ ?_⟩⟩
  · obtain ⟨a, haJ, ha_ann⟩ := hsac J hJfg
    rw [hann] at ha_ann
    exact fun b hbK ↦ hNr.mem_of_mul_mem (hJK (mul_mem_hyperideal_mul haJ hbK)) ha_ann.symm
  · let J := Hyperideal.span ({a} : Set R); let K := Hyperideal.span ({b} : Set R)
    have hJK : J * K ≤ N := by
      rintro z ⟨l, _, hl, hzl⟩
      refine N.haddList_subset (fun w hw ↦ ?_) hzl
      rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
      obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
      obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
      have hprod : p.1 * p.2 = (r₁ * r₂) * (a * b) := by rw [← hr₁, ← hr₂]; ac_rfl
      rw [hprod]; exact N.mul_left_mem (r₁ * r₂) hab
    exact hcond J K ⟨{a}, by simp [J]⟩ hJK (by simp [J, ha])
      (Hyperideal.subset_span (Set.mem_singleton b))

/-- **Corollary 1(j)** (`arXiv:2110.10264v1`, Section 3): In `DiscreteHyper (ZMod 6)`, the
principal hyperideals generated by `2` and `3` are $r$-hyperideals whose join is `⊤`, hence
not an $r$-hyperideal. -/
theorem corollary_1_j_counterexample :
    ∃ N₁ N₂ : Hyperideal (DiscreteHyper (ZMod 6)),
      IsRHyperideal N₁ ∧ IsRHyperideal N₂ ∧ ¬ IsRHyperideal (N₁ ⊔ N₂) :=
  ⟨DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))),
   DiscreteHyper.hyperidealOrderIso (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))),
   discrete_zmod6_span2_isRHyperideal,
   discrete_zmod6_span3_isRHyperideal,
   discrete_zmod6_span2_sup_span3_not_isRHyperideal⟩

end Corollary1

/-! ### Remark 1, Lemma 2, Proposition 1, and Theorem 2 -/

section Remark1AndIdealOps
variable {R : Type*} [CommKrasnerHyperring R]

private lemma comap_mul_le_mul_comap (φ : KrasnerHom R (quotientHyperring R))
    (K L : Hyperideal (quotientHyperring R)) :
    Hyperideal.comap φ K * Hyperideal.comap φ L ≤ Hyperideal.comap φ (K * L) := by
  rintro x ⟨l, _, hl, hxl⟩
  rw [Hyperideal.mem_comap]
  have hφ : φ x ∈ (φ '' haddList (l.map fun p : R × R ↦ p.1 * p.2)) := ⟨x, hxl, rfl⟩
  rw [φ.image_haddList, List.map_map] at hφ
  refine (K * L).haddList_subset (fun w hw ↦ ?_) hφ
  rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
  dsimp only [Function.comp_apply]
  rw [φ.map_mul]
  exact mul_mem_hyperideal_mul (hl p hp).1 (hl p hp).2

/-- **Remark 1(a)** (`arXiv:2110.10264v1`, Section 3): For contracted hyperideals `N = K^c`
and `M = L^c` from `Q(R)` with `N * M ≠ ⊤`, `N * M` is an $r$-hyperideal iff
`(K * L)^c = N * M`. -/
theorem remark_1_a (K L : Hyperideal (quotientHyperring R))
    (hNM : Hyperideal.comap (quotientHyperringHom R) K *
      Hyperideal.comap (quotientHyperringHom R) L ≠ ⊤) :
    let N := Hyperideal.comap (quotientHyperringHom R) K
    let M := Hyperideal.comap (quotientHyperringHom R) L
    IsRHyperideal (N * M) ↔
      Hyperideal.comap (quotientHyperringHom R) (K * L) = N * M := by
  intro N M
  have h14 := (theorem_1 hNM).out 1 4
  refine ⟨fun hNr ↦ le_antisymm ?_ (comap_mul_le_mul_comap (quotientHyperringHom R) K L),
    fun heq ↦ h14.mpr ⟨K * L, heq.symm⟩⟩
  obtain ⟨Q, hQ⟩ := h14.mp hNr
  rw [hQ]
  intro x hxKL
  rw [Hyperideal.mem_comap] at hxKL ⊢
  have hKLQ : K * L ≤ Q := by
    rintro q ⟨l, _, hl, hql⟩
    refine Q.haddList_subset (fun w hw ↦ ?_) hql
    rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    rcases hl p hp with ⟨hp1, hp2⟩
    refine KrasnerLocalization.ind₂ (fun r₁ s₁ r₂ s₂ hp1 hp2 ↦ ?_) p.1 p.2 hp1 hp2
    have hr₁ : r₁ ∈ N := by
      change KrasnerLocalization.mk (regularSubmonoid R) r₁ 1 ∈ K
      have hmul : KrasnerLocalization.mk (regularSubmonoid R) r₁ s₁ *
          KrasnerLocalization.mk (regularSubmonoid R) (s₁ : R) 1 ∈ K := K.mul_right_mem _ hp1
      rwa [KrasnerLocalization.mk_mul_mk_self] at hmul
    have hr₂ : r₂ ∈ M := by
      change KrasnerLocalization.mk (regularSubmonoid R) r₂ 1 ∈ L
      have hmul : KrasnerLocalization.mk (regularSubmonoid R) r₂ s₂ *
          KrasnerLocalization.mk (regularSubmonoid R) (s₂ : R) 1 ∈ L := L.mul_right_mem _ hp2
      rwa [KrasnerLocalization.mk_mul_mk_self] at hmul
    have hr12 : r₁ * r₂ ∈ Hyperideal.comap (quotientHyperringHom R) Q :=
      hQ ▸ mul_mem_hyperideal_mul hr₁ hr₂
    change KrasnerLocalization.mk (regularSubmonoid R) (r₁ * r₂) 1 ∈ Q at hr12
    have hqeq : KrasnerLocalization.mk (regularSubmonoid R) r₁ s₁ *
        KrasnerLocalization.mk (regularSubmonoid R) r₂ s₂ =
        KrasnerLocalization.mk (regularSubmonoid R) (r₁ * r₂) 1 *
          KrasnerLocalization.mk (regularSubmonoid R) 1 (s₁ * s₂) := by
      rw [KrasnerLocalization.mk_mul, KrasnerLocalization.mk_mul, mul_one, one_mul]
    rw [hqeq]; exact Q.mul_right_mem _ hr12
  exact hKLQ hxKL

/-- **Remark 1(b)** (`arXiv:2110.10264v1`, Section 3): For contracted hyperideals `N = K^c`
and `M = L^c` from `Q(R)` with `N ⊔ M ≠ ⊤`, `N ⊔ M` is an $r$-hyperideal iff
`(K ⊔ L)^c = N ⊔ M`. -/
theorem remark_1_b (K L : Hyperideal (quotientHyperring R))
    (hNM : Hyperideal.comap (quotientHyperringHom R) K ⊔
      Hyperideal.comap (quotientHyperringHom R) L ≠ ⊤) :
    let N := Hyperideal.comap (quotientHyperringHom R) K
    let M := Hyperideal.comap (quotientHyperringHom R) L
    IsRHyperideal (N ⊔ M) ↔
      Hyperideal.comap (quotientHyperringHom R) (K ⊔ L) = N ⊔ M := by
  intro N M
  have h14 := (theorem_1 hNM).out 1 4
  have hle : N ⊔ M ≤ Hyperideal.comap (quotientHyperringHom R) (K ⊔ L) :=
    sup_le (fun _ hx ↦ (le_sup_left : K ≤ K ⊔ L) hx) (fun _ hx ↦ (le_sup_right : L ≤ K ⊔ L) hx)
  refine ⟨fun hNr ↦ le_antisymm ?_ hle, fun heq ↦ h14.mpr ⟨K ⊔ L, heq.symm⟩⟩
  obtain ⟨Q, hQ⟩ := h14.mp hNr
  rw [hQ]
  intro x hxKL
  rw [Hyperideal.mem_comap] at hxKL ⊢
  have hKLQ : K ⊔ L ≤ Q := by
    intro q hq
    rcases Hyperideal.mem_sup_iff.mp hq with ⟨q₁, hq₁, q₂, hq₂, hqq⟩
    refine KrasnerLocalization.ind₂ (fun r₁ s₁ r₂ s₂ hq₁ hq₂ hqq ↦ ?_) q₁ q₂ hq₁ hq₂ hqq
    have hr₁ : r₁ ∈ N := by
      change KrasnerLocalization.mk (regularSubmonoid R) r₁ 1 ∈ K
      have hmul : KrasnerLocalization.mk (regularSubmonoid R) r₁ s₁ *
          KrasnerLocalization.mk (regularSubmonoid R) (s₁ : R) 1 ∈ K := K.mul_right_mem _ hq₁
      rwa [KrasnerLocalization.mk_mul_mk_self] at hmul
    have hr₂ : r₂ ∈ M := by
      change KrasnerLocalization.mk (regularSubmonoid R) r₂ 1 ∈ L
      have hmul : KrasnerLocalization.mk (regularSubmonoid R) r₂ s₂ *
          KrasnerLocalization.mk (regularSubmonoid R) (s₂ : R) 1 ∈ L := L.mul_right_mem _ hq₂
      rwa [KrasnerLocalization.mk_mul_mk_self] at hmul
    rcases KrasnerLocalization.mem_hadd_mk_iff.mp hqq with ⟨z, hz, rfl⟩
    have hzNM : z ∈ N ⊔ M :=
      Hyperideal.mem_sup_iff.mpr ⟨r₁ * s₂, N.mul_right_mem _ hr₁,
        r₂ * s₁, M.mul_right_mem _ hr₂, hz⟩
    rw [hQ] at hzNM
    change KrasnerLocalization.mk (regularSubmonoid R) z 1 ∈ Q at hzNM
    have hzeq : KrasnerLocalization.mk (regularSubmonoid R) z (s₁ * s₂) =
        KrasnerLocalization.mk (regularSubmonoid R) z 1 *
          KrasnerLocalization.mk (regularSubmonoid R) 1 (s₁ * s₂) := by
      rw [KrasnerLocalization.mk_mul, mul_one, one_mul]
    rw [hzeq]; exact Q.mul_right_mem _ hzNM
  exact hKLQ hxKL

/-- **Lemma 2(a)** (`arXiv:2110.10264v1`, Section 3): A proper hyperideal `N` is an
$r$-hyperideal iff `J * K ≤ N` with `J ∩ r(R) ≠ ∅` implies `K ≤ N`. -/
theorem lemma_2_a {N : Hyperideal R} (hN : N ≠ ⊤) :
    IsRHyperideal N ↔
      ∀ J K : Hyperideal R, ((J : Set R) ∩ regularSet R).Nonempty → J * K ≤ N → K ≤ N := by
  refine ⟨fun hNr J K ⟨a, haJ, ha_reg⟩ hJK b hbK ↦
      hNr.mem_of_mul_mem (hJK (mul_mem_hyperideal_mul haJ hbK)) ha_reg,
    fun hcond ↦ ⟨hN, fun a b hab ha ↦ ?_⟩⟩
  let J := Hyperideal.span ({a} : Set R)
  let K := Hyperideal.span ({b} : Set R)
  have hJK : J * K ≤ N := by
    rintro z ⟨l, _, hl, hzl⟩
    refine N.haddList_subset (fun w hw ↦ ?_) hzl
    rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    obtain ⟨r₁, hr₁⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).1
    obtain ⟨r₂, hr₂⟩ := Hyperideal.mem_span_singleton.mp (hl p hp).2
    have hprod : p.1 * p.2 = (r₁ * r₂) * (a * b) := by rw [← hr₁, ← hr₂]; ac_rfl
    rw [hprod]; exact N.mul_left_mem (r₁ * r₂) hab
  exact hcond J K ⟨a, Hyperideal.subset_span (Set.mem_singleton a), ha⟩ hJK
    (Hyperideal.subset_span (Set.mem_singleton b))

/-- **Lemma 2(b)** (`arXiv:2110.10264v1`, Section 3): If `N ⊆ zd(R)` is not an
$r$-hyperideal, then there exist hyperideals `J` and `K` strictly containing `N` such that
`J ∩ r(R) ≠ ∅` and `J * K ≤ N`. -/
theorem lemma_2_b {N : Hyperideal R} (hzd : (N : Set R) ⊆ zeroDivisorSet R)
    (hnr : ¬ IsRHyperideal N) :
    ∃ J K : Hyperideal R,
      ((J : Set R) ∩ regularSet R).Nonempty ∧ N < J ∧ N < K ∧ J * K ≤ N := by
  have hNtop : N ≠ ⊤ := fun htop ↦ hzd (htop ▸ trivial : (1 : R) ∈ N) one_mem_regularSet
  have hex : ∃ r x : R, r * x ∈ N ∧ ann r = ⊥ ∧ x ∉ N := by
    by_contra! h; exact hnr ⟨hNtop, fun a b hab ha ↦ h a b hab ha⟩
  rcases hex with ⟨r, x, hrxN, hr_reg, hxN⟩
  let J := colonElem N x
  let K := colonSet N (J : Set R)
  have hrN : r ∉ N := fun hr_mem ↦ hzd hr_mem hr_reg
  have hxK : x ∈ K := fun j hj ↦ by rw [mul_comm]; exact hj
  refine ⟨J, K, ⟨r, hrxN, hr_reg⟩, lt_of_le_of_ne (le_colonElem N x) fun hEq ↦ hrN (hEq ▸ hrxN),
    lt_of_le_of_ne (le_colonSet N (J : Set R)) fun hEq ↦ hxN (hEq ▸ hxK), ?_⟩
  rintro z ⟨l, _, hl, hzl⟩
  refine N.haddList_subset (fun w hw ↦ ?_) hzl
  rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
  rw [mul_comm]; exact (hl p hp).2 p.1 (hl p hp).1

/-- **Proposition 1(a)** (`arXiv:2110.10264v1`, Section 3): Cancellation law for $r$-hyperideals
under multiplication or intersection with a hyperideal meeting `r(R)`. -/
theorem proposition_1_a {N J K : Hyperideal R}
    (hN : ((N : Set R) ∩ regularSet R).Nonempty)
    (hJ : IsRHyperideal J) (hK : IsRHyperideal K)
    (heq : N * J = N * K ∨ N ⊓ J = N ⊓ K) : J = K := by
  rcases heq with hmul | hinf
  · refine le_antisymm
      ((lemma_2_a hK.ne_top).mp hK N J hN (hmul ▸ Hyperideal.mul_le_right))
      ((lemma_2_a hJ.ne_top).mp hJ N K hN (hmul.symm ▸ Hyperideal.mul_le_right))
  · refine le_antisymm
      ((lemma_2_a hK.ne_top).mp hK N J hN (Hyperideal.mul_le_inf.trans (hinf ▸ inf_le_right)))
      ((lemma_2_a hJ.ne_top).mp hJ N K hN (Hyperideal.mul_le_inf.trans (hinf.symm ▸ inf_le_right)))

/-- **Proposition 1(b)** (`arXiv:2110.10264v1`, Section 3): If `M` meets `r(R)` and `N * M`
is an $r$-hyperideal, then `N = N * M` and `N` is an $r$-hyperideal. -/
theorem proposition_1_b {N M : Hyperideal R}
    (hM : ((M : Set R) ∩ regularSet R).Nonempty)
    (hNM : IsRHyperideal (N * M)) : N = N * M ∧ IsRHyperideal N := by
  have heq : N = N * M := le_antisymm
    ((lemma_2_a hNM.ne_top).mp hNM M N hM (by rw [hyperideal_mul_comm])) Hyperideal.mul_le_left
  exact ⟨heq, heq ▸ hNM⟩

/-- **Theorem 2** (`arXiv:2110.10264v1`, Section 3): If a finite intersection of mutually
incomparable prime hyperideals `I i` is an $r$-hyperideal, then each `I i` is an
$r$-hyperideal. -/
theorem theorem_2 {ι : Type*} [Finite ι] (I : ι → Hyperideal R)
    (hprime : ∀ i, (I i).IsPrime)
    (hincomp : ∀ i j, i ≠ j → ¬ (I i ≤ I j))
    (hinf : IsRHyperideal (⨅ i, I i)) (i : ι) : IsRHyperideal (I i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨(hprime i).ne_top, fun r x hrx hr ↦ ?_⟩
  have hex : ∀ j : ι, j ≠ i → ∃ y ∈ I j, y ∉ I i := by
    intro j hji
    by_contra! hsub
    exact hincomp j i hji fun z hz ↦ hsub z hz
  let y : ι → R := fun j ↦ if h : j = i then 1 else (hex j h).choose
  have hy_mem : ∀ j : ι, ∀ hji : j ≠ i, y j ∈ I j := fun j hji ↦ by
    dsimp only [y]; rw [dite_eq_right (fun h ↦ absurd h hji)]; exact (hex j hji).choose_spec.1
  have hy_not : ∀ j : ι, ∀ hji : j ≠ i, y j ∉ I i := fun j hji ↦ by
    dsimp only [y]; rw [dite_eq_right (fun h ↦ absurd h hji)]; exact (hex j hji).choose_spec.2
  let s : Finset ι := Finset.univ.erase i
  let prodY : R := ∏ j ∈ s, y j
  have hprod_not : prodY ∉ I i := by
    have hgen : ∀ t : Finset ι, (∀ j ∈ t, j ≠ i) → (∏ j ∈ t, y j) ∉ I i := by
      intro t
      induction t using Finset.induction_on with
      | empty => intro _ h1
                 exact (hprime i).ne_top (Hyperideal.eq_top_iff_one_mem.mpr (by simpa using h1))
      | @insert a t ha ih =>
        intro ht hmul; rw [Finset.prod_insert ha] at hmul
        have hai : a ≠ i := ht a (Finset.mem_insert_self a t)
        rcases ((Hyperideal.isPrime_iff_mem_mul.mp (hprime i)).2 _ _ hmul) with haI | htI
        · exact hy_not a hai haI
        · exact ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)) htI
    exact hgen s fun j hj ↦ (Finset.mem_erase.mp hj).1
  have hprod_mem : ∀ k : ι, k ≠ i → prodY ∈ I k := by
    intro k hki
    have hks : k ∈ s := Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩
    dsimp only [prodY]; rw [← Finset.mul_prod_erase s y hks]
    exact (I k).mul_right_mem _ (hy_mem k hki)
  have hrxy : r * (x * prodY) ∈ ⨅ k, I k := by
    rw [Hyperideal.mem_iInf]; intro k; rw [← mul_assoc]
    rcases eq_or_ne k i with rfl | hki
    · exact (I k).mul_right_mem prodY hrx
    · exact (I k).mul_left_mem (r * x) (hprod_mem k hki)
  have hxy : x * prodY ∈ I i := (Hyperideal.mem_iInf.mp (hinf.mem_of_mul_mem hrxy hr)) i
  exact ((Hyperideal.isPrime_iff_mem_mul.mp (hprime i)).2 x prodY hxy).resolve_right hprod_not

end Remark1AndIdealOps

/-! ### Theorems 3, 4, and 5 -/

section HomAndDomain
variable {R S : Type*} [CommKrasnerHyperring R] [CommKrasnerHyperring S]

/-- **Theorem 3** (`arXiv:2110.10264v1`, Section 3, repaired with regularity reflection):
Under a surjective Krasner homomorphism `φ : R → S` reflecting regular elements (`ann(φ(a)) = ⊥`
implies `ann(a) = ⊥`) with `ker(φ) ≤ N`, the image `φ(N)` of an $r$-hyperideal `N` is an
$r$-hyperideal. -/
theorem theorem_3 (φ : KrasnerHom R S) (hφ : Function.Surjective φ)
    (hreg : ∀ a : R, ann (φ a) = ⊥ → ann a = ⊥)
    {N : Hyperideal R} (hker : Hyperideal.ker φ ≤ N) (hN : IsRHyperideal N) :
    IsRHyperideal (Hyperideal.map φ N) := by
  refine ⟨fun htop ↦ hN.ne_top ?_, fun b₁ b₂ hb12 hb1 ↦ ?_⟩
  · have hcomap := Hyperideal.comap_map_of_ker_le hφ hker; rw [htop] at hcomap; exact hcomap.symm
  · obtain ⟨x, hxN, hφx⟩ := (Hyperideal.mem_map_of_surjective hφ).mp hb12
    obtain ⟨a₁, rfl⟩ := hφ b₁; obtain ⟨a₂, rfl⟩ := hφ b₂
    have h0 : (0 : S) ∈ φ '' HyperAdd.hadd (a₁ * a₂) (-x) := by
      rw [φ.image_hadd, φ.map_neg, φ.map_mul, hφx]
      exact Polygroup.zero_mem_hadd_neg (φ a₁ * φ a₂)
    rcases h0 with ⟨t, ht, hφt⟩
    have hrev : a₁ * a₂ ∈ HyperAdd.hadd t x := by
      have h := (Polygroup.mem_hadd_rev ht).1; rwa [neg_neg] at h
    have ha12 : a₁ * a₂ ∈ N := N.hadd_subset (hker (Hyperideal.mem_ker.mpr hφt)) hxN hrev
    exact (Hyperideal.mem_map_of_surjective hφ).mpr
      ⟨a₂, hN.mem_of_mul_mem ha12 (hreg a₁ hb1), rfl⟩

/-- Trivial square-zero extension `ℤ ⋉ (ℤ/2ℤ)` with `(a, b) * (c, d) = (a*c, a*d + b*c)`. -/
@[ext] structure NagataIntZMod2 where
  /-- Integer component. -/
  fst : ℤ
  /-- Nilpotent `ZMod 2` component. -/
  snd : ZMod 2
  deriving DecidableEq

instance : CommRing NagataIntZMod2 :=
  @CommRing.ofMinimalAxioms NagataIntZMod2
    ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
    ⟨fun x y ↦ ⟨x.fst * y.fst, (x.fst : ZMod 2) * y.snd + x.snd * (y.fst : ZMod 2)⟩⟩
    ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩ ⟨⟨0, 0⟩⟩ ⟨⟨1, 0⟩⟩
    (fun a b c ↦ by ext <;> exact add_assoc _ _ _)
    (fun a ↦ by ext <;> exact zero_add _)
    (fun a ↦ by ext <;> exact neg_add_cancel _)
    (fun a b c ↦ by
      ext; · exact mul_assoc _ _ _
      · change ((a.fst * b.fst : ℤ) : ZMod 2) * c.snd +
            ((a.fst : ZMod 2) * b.snd + a.snd * (b.fst : ZMod 2)) * (c.fst : ZMod 2) =
          (a.fst : ZMod 2) * ((b.fst : ZMod 2) * c.snd + b.snd * (c.fst : ZMod 2)) +
            a.snd * ((b.fst * c.fst : ℤ) : ZMod 2)
        push_cast; ring)
    (fun a b ↦ by
      ext; · exact mul_comm _ _
      · change (a.fst : ZMod 2) * b.snd + a.snd * (b.fst : ZMod 2) =
          (b.fst : ZMod 2) * a.snd + b.snd * (a.fst : ZMod 2); ring)
    (fun a ↦ by
      ext; · exact one_mul _
      · change ((1 : ℤ) : ZMod 2) * a.snd + 0 * (a.fst : ZMod 2) = a.snd; simp)
    (fun a b c ↦ by
      ext; · exact left_distrib _ _ _
      · change (a.fst : ZMod 2) * (b.snd + c.snd) + a.snd * ((b.fst + c.fst : ℤ) : ZMod 2) =
          ((a.fst : ZMod 2) * b.snd + a.snd * (b.fst : ZMod 2)) +
            ((a.fst : ZMod 2) * c.snd + a.snd * (c.fst : ZMod 2))
        push_cast; ring)

/-- Counterexample showing `theorem_3` requires regularity reflection (`ker φ ≤ N` alone is
insufficient): under `fst : ℤ ⋉ (ℤ/2ℤ) → ℤ`, `N = {(n, c) | 2 ∣ n}` is an $r$-hyperideal
containing `ker(fst)`, yet `fst(N) = 2ℤ` is not an $r$-hyperideal of `ℤ`. -/
theorem theorem_3_counterexample :
    ∃ (φ : KrasnerHom (DiscreteHyper NagataIntZMod2) (DiscreteHyper ℤ))
      (N : Hyperideal (DiscreteHyper NagataIntZMod2)),
      Function.Surjective φ ∧ Hyperideal.ker φ ≤ N ∧ IsRHyperideal N ∧
        ¬ IsRHyperideal (Hyperideal.map φ N) := by
  let fstHom : NagataIntZMod2 →+* ℤ :=
    { toFun := NagataIntZMod2.fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let N : Hyperideal (DiscreteHyper NagataIntZMod2) :=
    Hyperideal.comap fstHom.toKrasnerHom
      (DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ)))
  have hsurj : Function.Surjective fstHom.toKrasnerHom := fun ⟨z⟩ ↦ ⟨⟨⟨z, 0⟩⟩, rfl⟩
  have hker : Hyperideal.ker fstHom.toKrasnerHom ≤ N := by
    rintro ⟨x⟩ hx; rw [Hyperideal.mem_ker] at hx
    have hx0 : x.fst = 0 := DiscreteHyper.mk.inj hx
    change x.fst ∈ Ideal.span ({(2 : ℤ)} : Set ℤ); rw [hx0]; exact Ideal.zero_mem _
  have hN : IsRHyperideal N := by
    refine ⟨fun htop ↦ ?_, fun ⟨u⟩ ⟨v⟩ huv hu ↦ ?_⟩
    · have h1 : (1 : DiscreteHyper NagataIntZMod2) ∈ N := htop ▸ trivial
      change (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at h1
      rw [Ideal.mem_span_singleton] at h1; omega
    · have hu_odd : ¬ ((2 : ℤ) ∣ u.fst) := by
        rintro ⟨k, hk⟩
        have hzero : (⟨⟨0, 1⟩⟩ : DiscreteHyper NagataIntZMod2) * ⟨u⟩ = 0 := by
          apply DiscreteHyper.ext; ext
          · change (0 : ℤ) * u.fst = 0; ring
          · change (0 : ZMod 2) * u.snd + (1 : ZMod 2) * (u.fst : ZMod 2) = 0
            rw [hk, Int.cast_mul, Int.cast_ofNat]
            have h20 : (2 : ZMod 2) = 0 := rfl; rw [h20]; ring
        have h01 := (ann_eq_bot_iff.mp hu) _ hzero
        exact absurd (congrArg (fun z : DiscreteHyper NagataIntZMod2 ↦ z.val.snd) h01) (by decide)
      change u.fst * v.fst ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at huv
      change v.fst ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
      rw [Ideal.mem_span_singleton] at huv ⊢
      exact (two_dvd_mul_int huv).resolve_left hu_odd
  refine ⟨fstHom.toKrasnerHom, N, hsurj, hker, hN, fun hmap ↦ ?_⟩
  have h2mem : (⟨2⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∈ Hyperideal.map fstHom.toKrasnerHom N := by
    refine (Hyperideal.mem_map_of_surjective hsurj).mpr ⟨⟨⟨2, 0⟩⟩, ?_, rfl⟩
    change (2 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
    exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩
  have hann2 : ann (⟨2⟩ : DiscreteHyper ℤ) = ⊥ :=
    (discrete_ann_eq_bot_iff (2 : ℤ)).mpr fun r hr ↦ by omega
  obtain ⟨⟨x⟩, hxN, hx1⟩ :=
    (Hyperideal.mem_map_of_surjective hsurj).mp (hmap.mem_of_mul_mem h2mem hann2)
  have hxfst : x.fst = 1 := DiscreteHyper.mk.inj hx1
  change x.fst ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at hxN
  rw [hxfst, Ideal.mem_span_singleton] at hxN; omega

/-- **Theorem 4** (`arXiv:2110.10264v1`, Section 3, repaired with regularity preservation):
Under a unital Krasner homomorphism `φ : R → S` preserving regular elements (`ann(r) = ⊥`
implies `ann(φ(r)) = ⊥`), the contraction `φ⁻¹(M)` of an $r$-hyperideal `M` is an
$r$-hyperideal. -/
theorem theorem_4 (φ : UnitalKrasnerHom R S)
    (hreg : ∀ r : R, ann r = ⊥ → ann (φ r) = ⊥)
    {M : Hyperideal S} (hM : IsRHyperideal M) :
    IsRHyperideal (Hyperideal.comap φ.toKrasnerHom M) := by
  refine ⟨fun htop ↦ hM.ne_top (Hyperideal.eq_top_iff_one_mem.mpr ?_), fun r x hrx hr ↦ ?_⟩
  · have h1 : (1 : R) ∈ Hyperideal.comap φ.toKrasnerHom M := htop ▸ trivial
    rwa [Hyperideal.mem_comap, UnitalKrasnerHom.coe_toKrasnerHom, φ.map_one] at h1
  · rw [Hyperideal.mem_comap, UnitalKrasnerHom.coe_toKrasnerHom, φ.map_mul] at hrx
    rw [Hyperideal.mem_comap, UnitalKrasnerHom.coe_toKrasnerHom]
    exact hM.mem_of_mul_mem hrx (hreg r hr)

/-- Counterexample showing `theorem_4` requires regularity preservation (`Function.Injective φ`
alone is insufficient): under `n ↦ (n, n mod 2) : ℤ → ℤ × ZMod 2`, `M = ℤ × {0}` is an
$r$-hyperideal whose contraction `2ℤ` is not an $r$-hyperideal. -/
theorem theorem_4_counterexample :
    ∃ (φ : UnitalKrasnerHom (DiscreteHyper ℤ) (DiscreteHyper (ℤ × ZMod 2)))
      (M : Hyperideal (DiscreteHyper (ℤ × ZMod 2))),
      Function.Injective φ ∧ IsRHyperideal M ∧
        ¬ IsRHyperideal (Hyperideal.comap φ.toKrasnerHom M) := by
  let diagHom : ℤ →+* ℤ × ZMod 2 :=
    { toFun := fun n ↦ (n, (n : ZMod 2)), map_one' := rfl,
      map_mul' := fun _ _ ↦ by ext <;> simp, map_zero' := rfl,
      map_add' := fun _ _ ↦ by ext <;> simp }
  let M : Hyperideal (DiscreteHyper (ℤ × ZMod 2)) :=
    Hyperideal.comap (RingHom.snd ℤ (ZMod 2)).toKrasnerHom (⊥ : Hyperideal (DiscreteHyper (ZMod 2)))
  have hinj : Function.Injective diagHom.toUnitalKrasnerHom := fun ⟨a⟩ ⟨b⟩ h ↦
    DiscreteHyper.ext (congrArg (fun x : DiscreteHyper (ℤ × ZMod 2) ↦ x.val.1) h)
  have hM : IsRHyperideal M := by
    refine ⟨fun htop ↦ ?_, fun ⟨⟨u, v⟩⟩ ⟨⟨x, y⟩⟩ huv hu ↦ ?_⟩
    · have h1 : (1 : DiscreteHyper (ℤ × ZMod 2)) ∈ M := htop ▸ trivial
      exact absurd (DiscreteHyper.mk.inj h1) (by decide)
    · have hv1 : v = 1 := by
        fin_cases v
        · exfalso
          have h01 : (⟨(0, 1)⟩ : DiscreteHyper (ℤ × ZMod 2)) * ⟨(u, 0)⟩ = 0 := by
            apply DiscreteHyper.ext; ext <;> simp
          have heq := (ann_eq_bot_iff.mp hu) _ h01
          exact absurd (congrArg (fun z : DiscreteHyper (ℤ × ZMod 2) ↦ z.val.2) heq) (by decide)
        · rfl
      have hvy : v * y = 0 := DiscreteHyper.mk.inj huv
      rw [hv1, one_mul] at hvy; exact DiscreteHyper.ext hvy
  refine ⟨diagHom.toUnitalKrasnerHom, M, hinj, hM, fun hcomap ↦ ?_⟩
  have h2mem : (⟨2⟩ : DiscreteHyper ℤ) * ⟨1⟩ ∈
      Hyperideal.comap diagHom.toUnitalKrasnerHom.toKrasnerHom M := by
    apply DiscreteHyper.ext; change ((2 * 1 : ℤ) : ZMod 2) = 0; decide
  have hann2 : ann (⟨2⟩ : DiscreteHyper ℤ) = ⊥ :=
    (discrete_ann_eq_bot_iff (2 : ℤ)).mpr fun r hr ↦ by omega
  exact absurd (DiscreteHyper.mk.inj (hcomap.mem_of_mul_mem h2mem hann2)) (by decide)

/-- **Theorem 5** (`arXiv:2110.10264v1`, Section 3): For a nontrivial commutative Krasner
hyperring `R`, equivalence of: (a) `R` is a Krasner domain, (b) `⊥` is the unique
$r$-hyperideal of `R`, and (c) `ann(x * y) = ann(x) ∪ ann(y)` for all `x, y : R`. -/
theorem theorem_5 [Nontrivial R] :
    List.TFAE
      [ IsKrasnerDomain R,
        ∀ N : Hyperideal R, IsRHyperideal N ↔ N = ⊥,
        ∀ x y : R, (ann (x * y) : Set R) = (ann x : Set R) ∪ (ann y : Set R) ] := by
  tfae_have 1 → 2 := by
    intro hdom N
    refine ⟨fun hNr ↦ le_antisymm (fun x hxN ↦ ?_) bot_le, fun hbot ↦ hbot ▸ corollary_1_a⟩
    rw [Hyperideal.mem_bot]; by_contra hx0
    have hann : ann x = ⊥ := ann_eq_bot_iff.mpr fun r hr ↦ (mul_eq_zero.mp hr).resolve_right hx0
    exact hNr.ne_top (Hyperideal.eq_top_iff_one_mem.mpr
      (hNr.mem_of_mul_mem (by simpa using hxN) hann))
  tfae_have 2 → 3 := by
    intro honly x y
    have hann_zero : ∀ a : R, a ≠ 0 → ann a = ⊥ := fun a ha ↦
      (honly (ann a)).mp (corollary_1_f_ann_elem ha)
    ext z; simp only [SetLike.mem_coe, mem_ann, Set.mem_union]
    refine ⟨fun hxyz ↦ ?_, fun hor ↦ hor.elim
      (fun hzx ↦ by rw [← mul_assoc, hzx, zero_mul])
      (fun hzy ↦ by rw [mul_left_comm, hzy, mul_zero])⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact Or.inl (zero_mul x)
    · have hxy0 : x * y = 0 := by
        rw [mul_comm] at hxyz; exact (ann_eq_bot_iff.mp (hann_zero z hz0)) (x * y) hxyz
      rcases eq_or_ne x 0 with rfl | hx0
      · exact Or.inl (mul_zero z)
      · have hy0 : y = 0 := by
          rw [mul_comm] at hxy0; exact (ann_eq_bot_iff.mp (hann_zero x hx0)) y hxy0
        exact Or.inr (hy0 ▸ mul_zero z)
  tfae_have 3 → 1 := by
    intro hunion
    refine { toNoZeroDivisors := ⟨fun {x y} hxy ↦ ?_⟩ }
    have h1 : (1 : R) ∈ (ann (x * y) : Set R) := by rw [SetLike.mem_coe, mem_ann, one_mul, hxy]
    rw [hunion x y, Set.mem_union, SetLike.mem_coe, mem_ann, SetLike.mem_coe, mem_ann,
      one_mul, one_mul] at h1
    exact h1
  tfae_finish

end HomAndDomain

/-! ### Propositions 2–3 and Corollary 2 -/

section IdempotentsAndSocle
variable {R : Type*} [CommKrasnerHyperring R]

private lemma mem_iSup_span_of_mul_mem_haddList {ι : Sort*} {e : ι → R}
    (he : ∀ i, e i * e i = e i) {r : R} (hr : ann r = ⊥) :
    ∀ (l : List R), (∀ y ∈ l, ∃ i, y ∈ Hyperideal.span ({e i} : Set R)) →
      ∀ {x : R}, r * x ∈ haddList l → x ∈ ⨆ i, Hyperideal.span ({e i} : Set R) := by
  suffices hlen : ∀ (n : ℕ) (l : List R), l.length = n →
      (∀ y ∈ l, ∃ i, y ∈ Hyperideal.span ({e i} : Set R)) →
      ∀ {x : R}, r * x ∈ haddList l → x ∈ ⨆ i, Hyperideal.span ({e i} : Set R) from
    fun l ↦ hlen l.length l rfl
  intro n
  induction n with
  | zero =>
    intro l hl_len _ x hx
    cases l with
    | nil =>
      change r * x ∈ ({0} : Set R) at hx
      rw [Set.mem_singleton_iff, mul_comm] at hx
      rw [(ann_eq_bot_iff.mp hr) x hx]
      exact (⨆ i, Hyperideal.span ({e i} : Set R)).zero_mem
    | cons _ _ => simp at hl_len
  | succ n ih =>
    intro l hl_len hl x hx
    cases l with
    | nil => simp at hl_len
    | cons y ys =>
      let N := ⨆ i, Hyperideal.span ({e i} : Set R)
      obtain ⟨i, hy⟩ := hl y List.mem_cons_self
      obtain ⟨c, hc⟩ := Hyperideal.mem_span_singleton.mp hy
      obtain ⟨t, ht1e, het0⟩ := exists_neg_idempotent_complement (he i)
      have hyt : y * t = 0 := by rw [← hc, mul_assoc, het0, mul_zero]
      rw [Polygroup.haddList_cons] at hx
      rcases mem_haddLeft_iff.mp hx with ⟨w, hw, hxyw⟩
      have hrxt : r * (x * t) ∈ (· * t) '' HyperAdd.hadd y w := ⟨r * x, hxyw, mul_assoc r x t⟩
      rw [NonUnitalKrasnerHyperring.hadd_mul, hyt, Polygroup.zero_hadd,
        Set.mem_singleton_iff] at hrxt
      have hwt_mem : w * t ∈ haddList (ys.map (· * t)) := by
        have himg : w * t ∈ (· * t) '' haddList ys := ⟨w, hw, rfl⟩
        rwa [NonUnitalKrasnerHyperring.image_mul_right_haddList] at himg
      have hxtN : x * t ∈ N :=
        ih (ys.map (· * t)) (by rw [List.length_map]; exact Nat.succ.inj hl_len)
          (fun z hz ↦ by
            rcases List.mem_map.mp hz with ⟨u, hu, rfl⟩
            obtain ⟨j, huj⟩ := hl u (List.mem_cons_of_mem y hu)
            exact ⟨j, (Hyperideal.span ({e j} : Set R)).mul_right_mem t huj⟩)
          (hrxt ▸ hwt_mem)
      have h1te : (1 : R) ∈ HyperAdd.hadd t (e i) := by
        have hrev := (Polygroup.mem_hadd_rev ht1e).1; rwa [neg_neg] at hrev
      have hxte : x ∈ (x * ·) '' HyperAdd.hadd t (e i) := ⟨1, h1te, mul_one x⟩
      rw [NonUnitalKrasnerHyperring.mul_hadd] at hxte
      have hxeN : x * e i ∈ N :=
        (le_iSup (fun j ↦ Hyperideal.span ({e j} : Set R)) i)
          (Hyperideal.mem_span_singleton.mpr ⟨x, rfl⟩)
      exact N.hadd_subset hxtN hxeN hxte

/-- **Proposition 2** (`arXiv:2110.10264v1`, Section 3): Any proper sum of principal
hyperideals generated by idempotents is an $r$-hyperideal. -/
theorem proposition_2 {ι : Sort*} (e : ι → R) (he : ∀ i, e i * e i = e i)
    (hN : (⨆ i, Hyperideal.span ({e i} : Set R)) ≠ ⊤) :
    IsRHyperideal (⨆ i, Hyperideal.span ({e i} : Set R)) := by
  refine ⟨hN, fun r x hrx hr ↦ ?_⟩
  rcases Hyperideal.mem_iSup_iff.mp hrx with ⟨l, hl, hrl⟩
  exact mem_iSup_span_of_mul_mem_haddList he hr l hl hrl

/-- **Proposition 3(a)** (`arXiv:2110.10264v1`, Section 3): If `1 ∈ x + y` and
`ann(x) ⊔ ann(y) ≠ ⊤`, then `ann(x) ⊔ ann(y)` is an $r$-hyperideal. -/
theorem proposition_3_a {x y : R} (h1 : (1 : R) ∈ HyperAdd.hadd x y)
    (hN : ann x ⊔ ann y ≠ ⊤) : IsRHyperideal (ann x ⊔ ann y) := by
  refine ⟨hN, fun a b hab ha ↦ ?_⟩
  rcases Hyperideal.mem_sup_iff.mp hab with ⟨r, hr, s, hs, habrs⟩
  have hmul : a * (b * x * y) ∈ (· * (x * y)) '' HyperAdd.hadd r s := ⟨a * b, habrs, by ac_rfl⟩
  rw [NonUnitalKrasnerHyperring.hadd_mul] at hmul
  have hrxy : r * (x * y) = 0 := by rw [← mul_assoc, mem_ann.mp hr, zero_mul]
  have hsxy : s * (x * y) = 0 := by rw [mul_left_comm, mem_ann.mp hs, mul_zero]
  rw [hrxy, hsxy, Polygroup.zero_hadd, Set.mem_singleton_iff, mul_comm] at hmul
  have hbxy : b * x * y = 0 := (ann_eq_bot_iff.mp ha) (b * x * y) hmul
  have hbx : b * x ∈ ann y := mem_ann.mpr hbxy
  have hby : b * y ∈ ann x := mem_ann.mpr (by rw [mul_right_comm]; exact hbxy)
  have hb1 : b ∈ (b * ·) '' HyperAdd.hadd x y := ⟨1, h1, mul_one b⟩
  rw [NonUnitalKrasnerHyperring.mul_hadd] at hb1
  rw [sup_comm]
  exact (ann y ⊔ ann x).hadd_subset
    ((le_sup_left : ann y ≤ ann y ⊔ ann x) hbx)
    ((le_sup_right : ann x ≤ ann y ⊔ ann x) hby) hb1

private lemma exists_not_mem_ann_of_mem_minPrime_reduced (hred : IsReducedHyperring R)
    {I : Hyperideal R} (hI : I ∈ MinPrimeOver (⊥ : Hyperideal R)) {a : R} (ha : a ∈ I) :
    ∃ y : R, y ∉ I ∧ a * y = 0 := by
  rw [mem_minPrimeOver_iff] at hI
  by_contra! hno
  have hreg : ∀ n : ℕ, ∀ u : R, u * a ^ n ∈ (⊥ : Hyperideal R) → u ∈ I := by
    intro n u hu
    rw [Hyperideal.mem_bot] at hu
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [pow_zero, mul_one] at hu; rw [hu]; exact I.zero_mem
    · by_contra huI
      have hpow0 : (u * a) ^ n = 0 := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
        calc (u * a) ^ (1 + k) = u ^ (1 + k) * a ^ (1 + k) := mul_pow u a (1 + k)
          _ = (u ^ k * u) * a ^ (1 + k) := by rw [pow_add, pow_one, mul_comm u (u ^ k)]
          _ = u ^ k * (u * a ^ (1 + k)) := mul_assoc _ _ _
          _ = 0 := by rw [hu, mul_zero]
      exact hno u huI (by rw [mul_comm]; exact hred (u * a) n hpow0)
  obtain ⟨Q, hQprime, _, hQI, haQ⟩ := exists_prime_le_disjoint hI.1.1 hreg
  exact haQ ((hI.2 hQprime bot_le hQI) ha)

/-- **Proposition 3(b)** (`arXiv:2110.10264v1`, Section 3): If `R` is reduced, `I ∈ Min(R)`,
and `e` is idempotent with `I ⊔ ann(e) ≠ ⊤`, then `I ⊔ ann(e)` is an $r$-hyperideal. -/
theorem proposition_3_b (hred : IsReducedHyperring R)
    {I : Hyperideal R} (hI : I ∈ MinPrimeOver (⊥ : Hyperideal R))
    {e : R} (he : e * e = e) (hN : I ⊔ ann e ≠ ⊤) :
    IsRHyperideal (I ⊔ ann e) := by
  have hIprime : I.IsPrime := (mem_minPrimeOver_iff.mp hI).1.1
  refine ⟨hN, fun r x hrx hr ↦ ?_⟩
  rcases Hyperideal.mem_sup_iff.mp hrx with ⟨a, haI, b, hbe, hrxab⟩
  obtain ⟨y, hyI, hay0⟩ := exists_not_mem_ann_of_mem_minPrime_reduced hred hI haI
  have hmul : r * (e * y * x) ∈ ((e * y) * ·) '' HyperAdd.hadd a b :=
    ⟨r * x, hrxab, by dsimp only; ac_rfl⟩
  rw [NonUnitalKrasnerHyperring.mul_hadd] at hmul
  have heya : (e * y) * a = 0 := by rw [mul_assoc, mul_comm y a, hay0, mul_zero]
  have heyb : (e * y) * b = 0 := by calc (e * y) * b = y * (b * e) := by ac_rfl
    _ = 0 := by rw [mem_ann.mp hbe, mul_zero]
  rw [heya, heyb, Polygroup.zero_hadd, Set.mem_singleton_iff, mul_comm] at hmul
  have heyx : e * y * x = 0 := (ann_eq_bot_iff.mp hr) (e * y * x) hmul
  have hex_mem : (e * x) * y ∈ I := by
    rw [show (e * x) * y = e * y * x by ac_rfl, heyx]; exact I.zero_mem
  have hexI : e * x ∈ I :=
    ((Hyperideal.isPrime_iff_mem_mul.mp hIprime).2 (e * x) y hex_mem).resolve_right hyI
  obtain ⟨t, ht1e, het0⟩ := exists_neg_idempotent_complement he
  have hxt_ann : x * t ∈ ann e := mem_ann.mpr (by rw [mul_assoc, mul_comm t e, het0, mul_zero])
  have h1te : (1 : R) ∈ HyperAdd.hadd t e := by
    have hrev := (Polygroup.mem_hadd_rev ht1e).1; rwa [neg_neg] at hrev
  have hxte : x ∈ (x * ·) '' HyperAdd.hadd t e := ⟨1, h1te, mul_one x⟩
  rw [NonUnitalKrasnerHyperring.mul_hadd, mul_comm x e] at hxte
  rw [sup_comm]
  exact (ann e ⊔ I).hadd_subset
    ((le_sup_left : ann e ≤ ann e ⊔ I) hxt_ann)
    ((le_sup_right : I ≤ ann e ⊔ I) hexI) hxte

/-- **Corollary 2(a)** (`arXiv:2110.10264v1`, Section 3): If `ann(N) ⊔ ann(M) = ann(K)` for
some nonzero hyperideal `K`, then `ann(N) ⊔ ann(M)` is an $r$-hyperideal. -/
theorem corollary_2_a {N M : Hyperideal R}
    (hex : ∃ K : Hyperideal R,
      K ≠ ⊥ ∧ annSet (N : Set R) ⊔ annSet (M : Set R) = annSet (K : Set R)) :
    IsRHyperideal (annSet (N : Set R) ⊔ annSet (M : Set R)) := by
  rcases hex with ⟨K, hKbot, heq⟩
  rw [heq]
  refine corollary_1_f_ann_set fun hsub ↦ hKbot (le_antisymm (fun z hz ↦ ?_) bot_le)
  exact Hyperideal.mem_bot.mpr (Set.mem_singleton_iff.mp (hsub hz))

/-- **Corollary 2(b), counterexample** (`arXiv:2110.10264v1`, Section 3): In
`DiscreteHyper (ZMod 6)`, the principal hyperideals `(2)` and `(3)` are $r$-hyperideals with
`M ⊓ K = ⊥`, yet `M ⊔ K = ⊤` is not an $r$-hyperideal. -/
theorem corollary_2_b_counterexample :
    ∃ M K : Hyperideal (DiscreteHyper (ZMod 6)),
      IsRHyperideal M ∧ IsRHyperideal K ∧ M ⊓ K = ⊥ ∧ ¬ IsRHyperideal (M ⊔ K) := by
  let M : Hyperideal (DiscreteHyper (ZMod 6)) :=
    DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)))
  let K : Hyperideal (DiscreteHyper (ZMod 6)) :=
    DiscreteHyper.hyperidealOrderIso (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)))
  have hinf : M ⊓ K = ⊥ := by
    refine le_antisymm (fun ⟨x⟩ hx ↦ ?_) bot_le
    rcases Hyperideal.mem_inf.mp hx with ⟨hxM, hxK⟩
    change x ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) at hxM
    change x ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) at hxK
    rw [Ideal.mem_span_singleton] at hxM hxK
    rcases hxM with ⟨a, ha⟩; rcases hxK with ⟨b, hb⟩
    rw [Hyperideal.mem_bot]; apply DiscreteHyper.ext; clear hx; revert x a b ha hb; decide
  exact ⟨M, K, discrete_zmod6_span2_isRHyperideal, discrete_zmod6_span3_isRHyperideal,
    hinf, discrete_zmod6_span2_sup_span3_not_isRHyperideal⟩

/-- **Corollary 2(b), direct summands** (`arXiv:2110.10264v1`, Section 3): If `M ⊓ K = ⊥` and
`M ⊔ K` is an $r$-hyperideal, then both `M` and `K` are $r$-hyperideals. -/
theorem corollary_2_b_summands {M K : Hyperideal R} (hinf : M ⊓ K = ⊥)
    (hsup : IsRHyperideal (M ⊔ K)) : IsRHyperideal M ∧ IsRHyperideal K := by
  have hone : ∀ A B : Hyperideal R, A ⊓ B = ⊥ → IsRHyperideal (A ⊔ B) → IsRHyperideal A := by
    intro A B hAB hABr
    refine ⟨fun htop ↦ hABr.ne_top (top_unique (htop ▸ le_sup_left)), fun a b hab ha ↦ ?_⟩
    have hbAB : b ∈ A ⊔ B := hABr.mem_of_mul_mem ((le_sup_left : A ≤ A ⊔ B) hab) ha
    rcases Hyperideal.mem_sup_iff.mp hbAB with ⟨u, huA, v, hvB, hbuv⟩
    have hav : a * v ∈ (a * ·) '' HyperAdd.hadd (-u) b := ⟨v, (Polygroup.mem_hadd_rev hbuv).2, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd] at hav
    have havA : a * v ∈ A := A.hadd_subset (A.mul_left_mem a (A.neg_mem huA)) hab hav
    have hav0 : a * v = 0 :=
      Hyperideal.mem_bot.mp (hAB ▸ Hyperideal.mem_inf.mpr ⟨havA, B.mul_left_mem a hvB⟩)
    rw [mul_comm] at hav0
    have hv0 : v = 0 := (ann_eq_bot_iff.mp ha) v hav0
    rw [hv0, Polygroup.hadd_zero, Set.mem_singleton_iff] at hbuv; rwa [hbuv]
  exact ⟨hone M K hinf hsup,
    hone K M (by rw [inf_comm]; exact hinf) (by rw [sup_comm]; exact hsup)⟩

/-- **Corollary 2(c)** (`arXiv:2110.10264v1`, Section 3): For a reduced commutative
Krasner hyperring `R` with `soc(R) ≠ ⊤`, `soc(R)` is an $r$-hyperideal and equals the
contraction of some hyperideal of `Q(R)`. -/
theorem corollary_2_c (hred : IsReducedHyperring R) (hsoc : socle R ≠ ⊤) :
    IsRHyperideal (socle R) ∧
      ∃ M : Hyperideal (quotientHyperring R),
        socle R = Hyperideal.comap (quotientHyperringHom R) M := by
  let Atom := {I : Hyperideal R // IsAtom I}
  choose e hee hespan using fun a : Atom ↦ exists_idempotent_span_of_isAtom hred a.2
  have hsoc_eq : socle R = ⨆ a : Atom, Hyperideal.span ({e a} : Set R) := by
    change sSup {I : Hyperideal R | IsAtom I} = ⨆ a : Atom, Hyperideal.span ({e a} : Set R)
    rw [sSup_eq_iSup]
    refine le_antisymm (iSup_le fun I ↦ iSup_le fun hI ↦ ?_) (iSup_le fun a ↦ ?_)
    · calc I = Hyperideal.span ({e ⟨I, hI⟩} : Set R) := hespan ⟨I, hI⟩
        _ ≤ ⨆ a : Atom, Hyperideal.span ({e a} : Set R) :=
          le_iSup (fun a : Atom ↦ Hyperideal.span ({e a} : Set R)) ⟨I, hI⟩
    · calc Hyperideal.span ({e a} : Set R) = a.1 := (hespan a).symm
        _ ≤ ⨆ I, ⨆ (_ : I ∈ {I : Hyperideal R | IsAtom I}), I :=
          le_iSup₂ (f := fun I (_ : I ∈ {I : Hyperideal R | IsAtom I}) ↦ I) a.1 a.2
  have hsoc_r : IsRHyperideal (socle R) := by
    rw [hsoc_eq]; exact proposition_2 e hee (hsoc_eq ▸ hsoc)
  exact ⟨hsoc_r, ((theorem_1 hsoc).out 1 4).mp hsoc_r⟩

end IdempotentsAndSocle

/-! ### Propositions 4–5, Corollary 3, and Erratum 4 -/

section PRHyperideals
variable {R : Type*} [CommKrasnerHyperring R]

/-- **Proposition 4** (`arXiv:2110.10264v1`, Section 3): A hyperideal `N` is a
$pr$-hyperideal if and only if its radical `√N` is an $r$-hyperideal. -/
theorem proposition_4 {N : Hyperideal R} : IsPRHyperideal N ↔ IsRHyperideal N.radical := by
  refine ⟨fun hN ↦ ⟨fun htop ↦ hN.ne_top (Hyperideal.radical_eq_top_iff.mp htop),
      fun x y hxy hx ↦ ?_⟩,
    fun hrad ↦ ⟨fun htop ↦ hrad.ne_top (Hyperideal.radical_eq_top_iff.mpr htop),
      fun x y hxy hx ↦ hrad.mem_of_mul_mem (Hyperideal.le_radical hxy) hx⟩⟩
  obtain ⟨n, hn⟩ := Hyperideal.mem_radical_iff.mp hxy
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero] at hn; exact absurd (Hyperideal.eq_top_iff_one_mem.mpr hn) hN.ne_top
  · rw [mul_pow] at hn
    obtain ⟨m, hm⟩ := Hyperideal.mem_radical_iff.mp
      (hN.mem_radical_of_mul_mem hn (ann_pow_eq_bot hx hn0))
    rw [← pow_mul] at hm; exact Hyperideal.mem_radical_iff.mpr ⟨n * m, hm⟩

/-- **Proposition 5** (`arXiv:2110.10264v1`, Section 3): In a nontrivial commutative Krasner
hyperring `R`, the nilradical `nil(R)` is an $r$-hyperideal. -/
theorem proposition_5 [Nontrivial R] : IsRHyperideal (Hyperideal.nilradical R) := by
  rw [Hyperideal.nilradical_def]; exact proposition_4.mp (corollary_1_d corollary_1_a)

/-- **Corollary 3(a)–(c)** (`arXiv:2110.10264v1`, Section 3, repaired): For `N ≠ ⊤`,
equivalence of (a) `N` is a $pr$-hyperideal, (b) `(r · R) ∩ √N = r · √N` for all
`r ∈ r(R)`, and (c) `√N = √(N : r)` for all `r ∈ r(R)`. -/
theorem corollary_3_abc {N : Hyperideal R} (hN : N ≠ ⊤) :
    List.TFAE
      [ IsPRHyperideal N,
        ∀ r ∈ regularSet R,
          ((r * ·) '' (Set.univ : Set R)) ∩ (N.radical : Set R) = (r * ·) '' (N.radical : Set R),
        ∀ r ∈ regularSet R, N.radical = (colonElem N r).radical ] := by
  have hNrad : N.radical ≠ ⊤ := fun htop ↦ hN (Hyperideal.radical_eq_top_iff.mp htop)
  have h12 := (theorem_1 hNrad).out 1 2
  have h23 := (theorem_1 hNrad).out 2 3
  have h13 := (theorem_1 hNrad).out 1 3
  tfae_have 1 → 2 := fun hpr ↦ h12.mp (proposition_4.mp hpr)
  tfae_have 2 → 3 := by
    intro hb r hr
    have hcol_rad : colonElem N.radical r = N.radical := h23.mp hb r hr
    refine le_antisymm (Hyperideal.radical_mono (le_colonElem N r)) fun x hx ↦ ?_
    rw [← hcol_rad, mem_colonElem]
    obtain ⟨n, hn⟩ := Hyperideal.mem_radical_iff.mp hx
    rw [mem_colonElem] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero, one_mul] at hn; exact Hyperideal.le_radical (N.mul_left_mem x hn)
    · refine Hyperideal.mem_radical_iff.mpr ⟨n, ?_⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0))
      have hmul : (x * r) ^ (1 + k) = (x ^ (1 + k) * r) * r ^ k := by
        rw [mul_pow, pow_add r 1 k, pow_one, ← mul_assoc, mul_right_comm (x ^ (1 + k)) r]
      rw [hmul]; exact N.mul_right_mem (r ^ k) hn
  tfae_have 3 → 1 := by
    intro hc
    refine proposition_4.mpr
      (h13.mpr fun r hr ↦ le_antisymm (fun x hx ↦ ?_) (le_colonElem N.radical r))
    rw [mem_colonElem] at hx
    obtain ⟨n, hn⟩ := Hyperideal.mem_radical_iff.mp hx
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [pow_zero] at hn; exact absurd (Hyperideal.eq_top_iff_one_mem.mpr hn) hN
    · rw [mul_pow] at hn
      have hxn : x ^ n ∈ (colonElem N (r ^ n)).radical := Hyperideal.le_radical hn
      rw [← hc (r ^ n) (ann_pow_eq_bot hr hn0)] at hxn
      exact @Hyperideal.radical_idem R _ N ▸ Hyperideal.mem_radical_iff.mpr ⟨n, hxn⟩
  tfae_finish

/-- **Corollary 3(d), counterexample 1** (`arXiv:2110.10264v1`, Section 3): In
`DiscreteHyper (ZMod 6)`, `⊥` is a $pr$-hyperideal, yet `⊥` is not the contraction of any
primary hyperideal of `Q(DiscreteHyper (ZMod 6))`. -/
theorem corollary_3_d_counterexample_zmod6 :
    IsPRHyperideal (⊥ : Hyperideal (DiscreteHyper (ZMod 6))) ∧
      ¬ ∃ M : Hyperideal (quotientHyperring (DiscreteHyper (ZMod 6))),
        IsPrimaryHyperideal M ∧
          (⊥ : Hyperideal (DiscreteHyper (ZMod 6))) =
            Hyperideal.comap (quotientHyperringHom (DiscreteHyper (ZMod 6))) M := by
  have : Nontrivial (DiscreteHyper (ZMod 6)) :=
    ⟨⟨1, 0, fun h ↦ absurd (DiscreteHyper.mk.inj h) (by decide)⟩⟩
  refine ⟨corollary_1_d corollary_1_a, ?_⟩
  rintro ⟨M, hMprim, hbot⟩
  let φ := quotientHyperringHom (DiscreteHyper (ZMod 6))
  have h23 : φ ⟨2⟩ * φ ⟨3⟩ ∈ M := by
    rw [← φ.map_mul, show (⟨2⟩ : DiscreteHyper (ZMod 6)) * ⟨3⟩ = 0 from
      DiscreteHyper.ext (by decide), φ.map_zero]; exact M.zero_mem
  rcases hMprim.2 (φ ⟨2⟩) (φ ⟨3⟩) h23 with h2M | h3rad
  · have h2bot : (⟨2⟩ : DiscreteHyper (ZMod 6)) ∈ (⊥ : Hyperideal (DiscreteHyper (ZMod 6))) := by
      rw [hbot]; exact h2M
    exact absurd (DiscreteHyper.mk.inj (Hyperideal.mem_bot.mp h2bot)) (by decide)
  · obtain ⟨n, hn⟩ := Hyperideal.mem_radical_iff.mp h3rad
    have hpow : ∀ k : ℕ, φ ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ k) = φ ⟨3⟩ ^ k := fun k ↦ by
      induction k with | zero => rfl | succ k ih => rw [pow_succ, φ.map_mul, ih, pow_succ]
    have h3nbot : (⟨3⟩ : DiscreteHyper (ZMod 6)) ^ n ∈
        (⊥ : Hyperideal (DiscreteHyper (ZMod 6))) := by
      rw [hbot]; change φ ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ n) ∈ M; rw [hpow n]; exact hn
    have hpow3 : ∀ k : ℕ, ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ k).val = 1 ∨
        ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ k).val = 3 := fun k ↦ by
      induction k with
      | zero => exact Or.inl rfl
      | succ k ih =>
        rw [pow_succ]
        change ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ k).val * (3 : ZMod 6) = 1 ∨
          ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ k).val * (3 : ZMod 6) = 3
        rcases ih with h | h <;> rw [h] <;> exact Or.inr (by decide)
    have hn0 : ((⟨3⟩ : DiscreteHyper (ZMod 6)) ^ n).val = 0 :=
      DiscreteHyper.mk.inj (Hyperideal.mem_bot.mp h3nbot)
    rcases hpow3 n with h | h <;> (rw [hn0] at h; exact absurd h (by decide))

/-- The ring of dual numbers `ℤ[ε]/(ε^2)` with elements `re + im * ε`. -/
@[ext] structure DualInt where
  /-- Scalar part. -/
  re : ℤ
  /-- Nilpotent coefficient of `ε`. -/
  im : ℤ
  deriving DecidableEq

instance : CommRing DualInt :=
  @CommRing.ofMinimalAxioms DualInt
    ⟨fun x y ↦ ⟨x.re + y.re, x.im + y.im⟩⟩
    ⟨fun x y ↦ ⟨x.re * y.re, x.re * y.im + x.im * y.re⟩⟩
    ⟨fun x ↦ ⟨-x.re, -x.im⟩⟩ ⟨⟨0, 0⟩⟩ ⟨⟨1, 0⟩⟩
    (fun a b c ↦ by ext <;> exact add_assoc _ _ _)
    (fun a ↦ by ext <;> exact zero_add _)
    (fun a ↦ by ext <;> exact neg_add_cancel _)
    (fun a b c ↦ by
      ext; · exact mul_assoc _ _ _
      · change (a.re * b.re) * c.im + (a.re * b.im + a.im * b.re) * c.re =
          a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re); ring)
    (fun a b ↦ by
      ext; · exact mul_comm _ _
      · change a.re * b.im + a.im * b.re = b.re * a.im + b.im * a.re; ring)
    (fun a ↦ by
      ext; · exact one_mul _
      · change (1 : ℤ) * a.im + 0 * a.re = a.im; ring)
    (fun a b c ↦ by
      ext; · exact left_distrib _ _ _
      · change a.re * (b.im + c.im) + a.im * (b.re + c.re) =
          (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); ring)

/-- **Corollary 3(d), counterexample 2** (`arXiv:2110.10264v1`, Section 3): Over
`DiscreteHyper DualInt`, `N = span {⟨0, 2⟩}` is a $pr$-hyperideal (`√N = span {⟨0, 1⟩}` is
prime and consists of zero divisors), yet `N ≠ comap (quotientHyperringHom _) M` for every
hyperideal `M` of `Q(DiscreteHyper DualInt)`. -/
theorem corollary_3_d_counterexample_dual :
    let N : Hyperideal (DiscreteHyper DualInt) :=
      Hyperideal.span ({(⟨⟨0, 2⟩⟩ : DiscreteHyper DualInt)} : Set (DiscreteHyper DualInt))
    IsPRHyperideal N ∧
      ∀ M : Hyperideal (quotientHyperring (DiscreteHyper DualInt)),
        N ≠ Hyperideal.comap (quotientHyperringHom (DiscreteHyper DualInt)) M := by
  intro N
  let P : Hyperideal (DiscreteHyper DualInt) :=
    Hyperideal.span ({(⟨⟨0, 1⟩⟩ : DiscreteHyper DualInt)} : Set (DiscreteHyper DualInt))
  have hN_iff : ∀ x : DiscreteHyper DualInt, x ∈ N ↔ x.val.re = 0 ∧ (2 : ℤ) ∣ x.val.im := by
    intro x; rw [Hyperideal.mem_span_singleton]
    refine ⟨?_, fun ⟨hre, k, hk⟩ ↦ ⟨⟨⟨k, 0⟩⟩, ?_⟩⟩
    · rintro ⟨⟨r⟩, hr⟩
      have hval := DiscreteHyper.mk.inj hr
      have hre' : r.re * 0 = x.val.re := congrArg DualInt.re hval
      have him' : r.re * 2 + r.im * 0 = x.val.im := congrArg DualInt.im hval
      exact ⟨by omega, ⟨r.re, by omega⟩⟩
    · apply DiscreteHyper.ext; ext
      · change k * 0 = x.val.re; omega
      · change k * 2 + 0 * 0 = x.val.im; omega
  have hP_iff : ∀ x : DiscreteHyper DualInt, x ∈ P ↔ x.val.re = 0 := by
    intro x; rw [Hyperideal.mem_span_singleton]
    refine ⟨?_, fun hre ↦ ⟨⟨⟨x.val.im, 0⟩⟩, ?_⟩⟩
    · rintro ⟨⟨r⟩, hr⟩
      have hre' : r.re * 0 = x.val.re := congrArg DualInt.re (DiscreteHyper.mk.inj hr)
      omega
    · apply DiscreteHyper.ext; ext
      · change x.val.im * 0 = x.val.re; omega
      · change x.val.im * 1 + 0 * 0 = x.val.im; ring
  have int_pow_eq_zero : ∀ {m : ℕ} {z : ℤ}, z ^ m = 0 → z = 0 := by
    intro m; induction m with
    | zero => intro z hz; simp at hz
    | succ k ih => intro z hz; rw [pow_succ] at hz
                   rcases mul_eq_zero.mp hz with hk | h0
                   · exact ih hk
                   · exact h0
  have hrad_eq : N.radical = P := by
    refine le_antisymm ?_ ?_
    · intro x hx
      obtain ⟨n, hn⟩ := Hyperideal.mem_radical_iff.mp hx
      have hre0 : (x ^ n).val.re = 0 := (hN_iff _).mp hn |>.1
      have hpow : ∀ k : ℕ, (x ^ k).val.re = x.val.re ^ k := fun k ↦ by
        induction k with
        | zero => simp [pow_zero]; rfl
        | succ k ih =>
          rw [pow_succ]; change (x ^ k).val.re * x.val.re = x.val.re ^ (k + 1); rw [ih, pow_succ]
      rw [hpow n] at hre0; exact (hP_iff x).mpr (int_pow_eq_zero hre0)
    · intro x hx
      have hxre : x.val.re = 0 := (hP_iff x).mp hx
      refine Hyperideal.mem_radical_iff.mpr ⟨2, (hN_iff _).mpr ⟨?_, ⟨0, ?_⟩⟩⟩
      · rw [pow_two]; change x.val.re * x.val.re = 0; rw [hxre]; ring
      · rw [pow_two]; change x.val.re * x.val.im + x.val.im * x.val.re = 2 * 0; rw [hxre]; ring
  have hPprime : P.IsPrime := by
    refine Hyperideal.isPrime_iff_mem_mul.mpr ⟨fun htop ↦ ?_, fun x y hxy ↦ ?_⟩
    · have h1 := (hP_iff 1).mp (htop ▸ trivial); change (1 : ℤ) = 0 at h1; omega
    · rcases mul_eq_zero.mp ((hP_iff _).mp hxy : x.val.re * y.val.re = 0) with hx0 | hy0
      · exact Or.inl ((hP_iff x).mpr hx0)
      · exact Or.inr ((hP_iff y).mpr hy0)
  have hPzd : (P : Set (DiscreteHyper DualInt)) ⊆ zeroDivisorSet (DiscreteHyper DualInt) := by
    intro x hxP hann
    have hxre : x.val.re = 0 := (hP_iff x).mp hxP
    have hmul0 : (⟨⟨0, 1⟩⟩ : DiscreteHyper DualInt) * x = 0 := by
      apply DiscreteHyper.ext; ext
      · change (0 : ℤ) * x.val.re = 0; ring
      · change (0 : ℤ) * x.val.im + 1 * x.val.re = 0; rw [hxre]; ring
    have h01 : (⟨⟨0, 1⟩⟩ : DiscreteHyper DualInt) = 0 := (ann_eq_bot_iff.mp hann) _ hmul0
    have := congrArg (fun z : DiscreteHyper DualInt ↦ z.val.im) h01
    change (1 : ℤ) = 0 at this; omega
  have hNpr : IsPRHyperideal N :=
    proposition_4.mpr (hrad_eq ▸ (corollary_1_e_iff hPprime).mpr hPzd)
  refine ⟨hNpr, fun M hNM ↦ ?_⟩
  have hNr : IsRHyperideal N := ((theorem_1 hNpr.ne_top).out 1 4).mpr (Exists.intro M hNM)
  have hann2 : ann (⟨⟨2, 0⟩⟩ : DiscreteHyper DualInt) = ⊥ := by
    rw [ann_eq_bot_iff]; rintro ⟨⟨a, b⟩⟩ hab
    have hval := DiscreteHyper.mk.inj hab
    have ha : a * 2 = 0 := congrArg DualInt.re hval
    have hb : a * 0 + b * 2 = 0 := congrArg DualInt.im hval
    apply DiscreteHyper.ext; ext <;> [change a = 0; change b = 0] <;> omega
  have h21N : (⟨⟨2, 0⟩⟩ : DiscreteHyper DualInt) * ⟨⟨0, 1⟩⟩ ∈ N := by
    refine (hN_iff _).mpr ⟨by change (2 : ℤ) * 0 = 0; ring, ⟨1, ?_⟩⟩
    change (2 : ℤ) * 1 + 0 * 0 = 2 * 1; ring
  rcases ((hN_iff _).mp (hNr.mem_of_mul_mem h21N hann2)).2 with ⟨k, hk⟩
  change (1 : ℤ) = 2 * k at hk; omega

end PRHyperideals

/-! ### Theorems 6–8, Erratum 5, and Propositions 6–9 -/

section PrimeMaximalZZero
variable {R : Type*} [CommKrasnerHyperring R]

/-- **Theorem 6** (`arXiv:2110.10264v1`, Section 3): Every $z^0$-hyperideal is an
$r$-hyperideal. -/
theorem theorem_6 {N : Hyperideal R} (hN : IsZZeroHyperideal N) : IsRHyperideal N := by
  refine ⟨hN.1, fun x y hxy hx ↦ hN.2 (x * y) y hxy ?_⟩
  ext r; change r * (x * y) = 0 ↔ r * y = 0
  refine ⟨fun hrxy ↦ (ann_eq_bot_iff.mp hx) (r * y) (by rw [mul_assoc, mul_comm y x, hrxy]),
    fun hry ↦ by rw [← mul_assoc, mul_comm r x, mul_assoc, hry, mul_zero]⟩

/-- **Theorem 7** (`arXiv:2110.10264v1`, Section 3, repaired): Every hyperideal `N`
consisting entirely of zero divisors (`N ⊆ zd(R)`) is contained in a prime $r$-hyperideal `P`. -/
theorem theorem_7 {N : Hyperideal R} (hzd : (N : Set R) ⊆ zeroDivisorSet R) :
    ∃ P : Hyperideal R, P.IsPrime ∧ IsRHyperideal P ∧ N ≤ P := by
  let S := regularSubmonoid R
  have hdisj : Disjoint (N : Set R) (S : Set R) := by
    rw [Set.disjoint_left]; exact fun x hxN hxS ↦ hzd hxN hxS
  obtain ⟨M, hMmax, hNM⟩ := Hyperideal.exists_le_isMaximal
    (fun htop ↦ (KrasnerLocalization.mapIdeal_eq_top_iff S N).mp htop hdisj)
  let P := Hyperideal.comap (KrasnerLocalization.locKrasnerHom S) M
  have hPprime : P.IsPrime := (KrasnerLocalization.primeOrderIso S).symm ⟨M, hMmax.isPrime⟩ |>.2.1
  have hPdisj : Disjoint (P : Set R) (S : Set R) :=
    (KrasnerLocalization.primeOrderIso S).symm ⟨M, hMmax.isPrime⟩ |>.2.2
  refine ⟨P, hPprime, (corollary_1_e_iff hPprime).mpr fun x hxP hann ↦
    Set.disjoint_left.mp hPdisj hxP hann, fun x hxN ↦
    hNM (KrasnerLocalization.mk_mem_mapIdeal hxN 1)⟩

/-- **Theorem 7 counterexample** (`arXiv:2110.10264v1`, Section 3): Over `DiscreteHyper ℤ`,
`N = 2ℤ` meets `zd(ℤ)` (at `0`), yet `N` is not contained in any prime $r$-hyperideal
(every prime $r$-hyperideal of `ℤ` is `⊥`). -/
theorem theorem_7_counterexample :
    let N : Hyperideal (DiscreteHyper ℤ) :=
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ))
    ((N : Set (DiscreteHyper ℤ)) ∩ zeroDivisorSet (DiscreteHyper ℤ)).Nonempty ∧
      ¬ ∃ P : Hyperideal (DiscreteHyper ℤ), P.IsPrime ∧ IsRHyperideal P ∧ N ≤ P := by
  intro N
  refine ⟨⟨0, N.zero_mem, zero_mem_zeroDivisorSet⟩, ?_⟩
  rintro ⟨P, _, hPr, hNP⟩
  have h2P : (⟨2⟩ : DiscreteHyper ℤ) ∈ P := hNP (by
    change (2 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
    exact Ideal.mem_span_singleton.mpr ⟨1, by ring⟩)
  exact corollary_1_c hPr h2P ((discrete_ann_eq_bot_iff (2 : ℤ)).mpr fun r hr ↦ by omega)

/-- **Theorem 8** (`arXiv:2110.10264v1`, Section 3, repaired): If `N` is an $r$-hyperideal
and `I ∈ Min(N)`, then `I` is an $r$-hyperideal. -/
theorem theorem_8 {N I : Hyperideal R} (hN : IsRHyperideal N) (hI : I ∈ MinPrimeOver N) :
    IsRHyperideal I := by
  rw [mem_minPrimeOver_iff] at hI
  refine ⟨hI.1.1.ne_top, fun x y hxy hx ↦ ?_⟩
  have hex : ∃ (a : R) (n : ℕ), a ∉ I ∧ a * (x * y) ^ n ∈ N := by
    by_contra! hno
    obtain ⟨Q, hQprime, hNQ, hQI, hxyQ⟩ := exists_prime_le_disjoint hI.1.1
      fun n u hu ↦ by by_contra huI; exact hno u n huI hu
    exact hxyQ ((hI.2 hQprime hNQ hQI) hxy)
  rcases hex with ⟨a, n, haI, hmemN⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [pow_zero, mul_one] at hmemN; exact absurd (hI.1.2 hmemN) haI
  · have hmemN' : x ^ n * (a * y ^ n) ∈ N := by
      rw [mul_pow] at hmemN; have heq : x ^ n * (a * y ^ n) = a * (x ^ n * y ^ n) := by ac_rfl
      rwa [heq]
    have hynI : y ^ n ∈ I := ((Hyperideal.isPrime_iff_mem_mul.mp hI.1.1).2 a (y ^ n)
      (hI.1.2 (hN.mem_of_mul_mem hmemN' (ann_pow_eq_bot hx hn0)))).resolve_left haI
    clear hmemN hmemN'
    induction n with
    | zero => exact absurd rfl hn0
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa using hynI
      · rw [pow_succ] at hynI
        exact ((Hyperideal.isPrime_iff_mem_mul.mp hI.1.1).2 (y ^ k) y hynI).elim (ih hk0) id

/-- **Erratum 5** (`arXiv:2110.10264v1`, Theorem 8): Over `DiscreteHyper ℤ`, `N = 2ℤ` is
prime so `N ∈ Min(N)`, yet `N` is not an $r$-hyperideal. -/
theorem theorem_8_counterexample :
    let N : Hyperideal (DiscreteHyper ℤ) :=
      DiscreteHyper.hyperidealOrderIso (Ideal.span ({(2 : ℤ)} : Set ℤ))
    N ∈ MinPrimeOver N ∧ ¬ IsRHyperideal N := by
  intro N
  have hNprime : N.IsPrime := by
    refine Hyperideal.isPrime_iff_mem_mul.mpr ⟨fun htop ↦ ?_, fun ⟨a⟩ ⟨b⟩ hab ↦ ?_⟩
    · have h1 : (1 : DiscreteHyper ℤ) ∈ N := htop ▸ trivial
      change (1 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at h1
      rw [Ideal.mem_span_singleton] at h1; omega
    · change a * b ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) at hab
      change a ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) ∨ b ∈ Ideal.span ({(2 : ℤ)} : Set ℤ)
      simp only [Ideal.mem_span_singleton] at hab ⊢; exact two_dvd_mul_int hab
  exact ⟨mem_minPrimeOver_iff.mpr ⟨⟨hNprime, le_rfl⟩, fun _ _ hNP _ ↦ hNP⟩,
    discrete_int_span2_not_isRHyperideal⟩

/-- **Proposition 6** (`arXiv:2110.10264v1`, Section 3): If `N` is an $r$-hyperideal of `R`,
`N ≤ M`, and `M / N` is an $r$-hyperideal of `R ⧸ N`, then `M` is an $r$-hyperideal of `R`. -/
theorem proposition_6 {N M : Hyperideal R} (hN : IsRHyperideal N) (hNM : N ≤ M)
    (hMN : IsRHyperideal (Hyperideal.map (Hyperideal.mkQ N) M)) : IsRHyperideal M := by
  have hcomap : Hyperideal.comap (Hyperideal.mkQ N) (Hyperideal.map (Hyperideal.mkQ N) M) = M :=
    Hyperideal.comap_map_of_ker_le (Hyperideal.mkQ_surjective N)
      (by rw [Hyperideal.ker_mkQ]; exact hNM)
  refine ⟨fun htop ↦ hMN.ne_top (Hyperideal.eq_top_iff_one_mem.mpr
      ((Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective N)).mpr
        ⟨1, htop ▸ trivial, rfl⟩)), fun a b hab ha ↦ ?_⟩
  have hq_ab : Hyperideal.mkQ N a * Hyperideal.mkQ N b ∈
      Hyperideal.map (Hyperideal.mkQ N) M := by
    rw [← (Hyperideal.mkQ N).map_mul]
    exact (Hyperideal.mem_map_of_surjective (Hyperideal.mkQ_surjective N)).mpr ⟨a * b, hab, rfl⟩
  have hann_qa : ann (Hyperideal.mkQ N a) = ⊥ := by
    rw [ann_eq_bot_iff]; intro y hy
    obtain ⟨c, rfl⟩ := Hyperideal.mkQ_surjective N y
    rw [← (Hyperideal.mkQ N).map_mul, Hyperideal.mkQ_eq_zero_iff, mul_comm] at hy
    rw [Hyperideal.mkQ_eq_zero_iff]; exact hN.mem_of_mul_mem hy ha
  have hqb := hMN.mem_of_mul_mem hq_ab hann_qa; rwa [← hcomap]

/-- **Proposition 7** (`arXiv:2110.10264v1`, Section 3): Every maximal $r$-hyperideal of `R`
is a prime hyperideal. -/
theorem proposition_7 {M : Hyperideal R} (hM : Maximal IsRHyperideal M) : M.IsPrime := by
  refine Hyperideal.isPrime_iff_mem_mul.mpr ⟨hM.1.ne_top, fun a b hab ↦ ?_⟩
  by_contra! hnot
  have hcol_r : IsRHyperideal (colonElem M a) := by
    rw [← colonSet_singleton]
    exact corollary_1_f hM.1 fun hsub ↦ hnot.1 (hsub (Set.mem_singleton a))
  exact hnot.2 ((hM.2 hcol_r (le_colonElem M a)) (by rw [mem_colonElem, mul_comm]; exact hab))

/-- **Proposition 8** (`arXiv:2110.10264v1`, Section 3): If every prime hyperideal of `R` is
an $r$-hyperideal, then every maximal hyperideal of `R` is an $r$-hyperideal. -/
theorem proposition_8 (hprime : ∀ P : Hyperideal R, P.IsPrime → IsRHyperideal P)
    (M : Hyperideal R) (hM : M.IsMaximal) : IsRHyperideal M :=
  hprime M hM.isPrime

/-- **Proposition 9** (`arXiv:2110.10264v1`, Section 3, generalized without reducedness): If `R`
is a commutative Krasner hyperring satisfying Property A, then every maximal $r$-hyperideal of
`R` is a $z^0$-hyperideal. -/
theorem proposition_9 (hA : SatisfiesPropertyA R)
    {I : Hyperideal R} (hI : Maximal IsRHyperideal I) : IsZZeroHyperideal I := by
  classical
  have : Nontrivial R := nontrivial_of_ne_top hI.1.ne_top
  refine ⟨hI.1.ne_top, fun a b haI hann_ab ↦ ?_⟩
  by_contra hbI
  let J := I ⊔ Hyperideal.span ({b} : Set R)
  have hJzd : (J : Set R) ⊆ zeroDivisorSet R := by
    intro z hzJ
    rcases Hyperideal.mem_sup_iff.mp hzJ with ⟨u, huI, v, hvB, hzuv⟩
    obtain ⟨r, rfl⟩ := Hyperideal.mem_span_singleton.mp hvB
    let F := Hyperideal.span ({u, a} : Set R)
    have hFfg : IsFGHyperideal F := ⟨Finset.univ.image fun t : Bool ↦ cond t u a,
      congrArg Hyperideal.span (Set.ext fun w ↦ by simp [or_comm])⟩
    have hFI : F ≤ I := Hyperideal.span_le.mpr fun w hw ↦ by
      rcases hw with rfl | hwa
      · exact huI
      · rw [Set.mem_singleton_iff] at hwa; rwa [hwa]
    have hannF_ne : annSet (F : Set R) ≠ ⊥ :=
      hA F hFfg fun w hwF ↦ corollary_1_c hI.1 (hFI hwF)
    obtain ⟨c, hcF, hc0⟩ : ∃ c ∈ annSet (F : Set R), c ≠ 0 := by
      by_contra! h; exact hannF_ne (le_antisymm (fun w hw ↦ Hyperideal.mem_bot.mpr (h w hw)) bot_le)
    rw [mem_annSet] at hcF
    have hcu : c * u = 0 := hcF u (Hyperideal.subset_span (Set.mem_insert u {a}))
    have hcb : c * b = 0 := by
      have hc_ann : c ∈ ann a :=
        mem_ann.mpr (hcF a (Hyperideal.subset_span (Set.mem_insert_of_mem u rfl)))
      rw [hann_ab] at hc_ann; exact mem_ann.mp hc_ann
    have hcz : c * z ∈ (c * ·) '' HyperAdd.hadd u (r * b) := ⟨z, hzuv, rfl⟩
    rw [NonUnitalKrasnerHyperring.mul_hadd, hcu, mul_left_comm, hcb, mul_zero,
      Polygroup.zero_hadd, Set.mem_singleton_iff] at hcz
    exact fun hannz ↦ hc0 ((ann_eq_bot_iff.mp hannz) c hcz)
  obtain ⟨P, _, hPr, hJP⟩ := theorem_7 hJzd
  exact hbI ((hI.2 hPr (le_sup_left.trans hJP))
    (hJP ((le_sup_right : Hyperideal.span ({b} : Set R) ≤ J) (Hyperideal.subset_span rfl))))

end PrimeMaximalZZero
end
end Papers.arxiv_2110_10264
