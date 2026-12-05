module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas F. Bloom (with an appendix co-written
   by Bhavik Mehta), "On a density conjecture about unit fractions", arXiv:2112.03726 (v2),
   https://arxiv.org/abs/2112.03726. Original paper copyright (c) 2021 Thomas F. Bloom, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_03726.TechnicalLemmas

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev

/-!
# Large Coprime Multiplier Extraction

This module establishes the coprime-multiplier extraction lemma under
standard Lean axioms for `arXiv:2112.03726v2`, providing both the $1 < k$ formulation guarding
against totalized division by $\log 1 = 0$ and the cleared-denominator $1 \le k$ formulation,
alongside a formal sharpness proof for the $1 < k$ guard.

## Main declarations

- `Papers.arxiv_2112_03726.exists_coprime_multiplier_of_recSumAt_ge`: given
  $R(A; q) \ge (\log N)^{-1/2}$ and $\omega(n) \le (\log N)^{1/k}$ with $1 < k \le c \log\log N$,
  extracts $d \ge 1$ with $qd > M \exp(-(\log N)^{1 - 1/k})$,
  $\omega(d) \le \frac{5}{\log k} \log\log N$, and weighted sum $\gg R(A; q) (\log N)^{-2/k}$.
- `Papers.arxiv_2112_03726.exists_coprime_multiplier_of_recSumAt_ge_one_le`: cleared-denominator
  formulation valid for all $1 \le k \le c \log\log N$ with
  $(\log k) \omega(d) \le 5 \log\log N$.
- `Papers.arxiv_2112_03726.not_exists_coprime_multiplier_at_k_eq_one`: sharpness of the $1 < k$
  nonzero-denominator guard under totalized $5 / \log 1 = 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.03726v2`):
- Lines 424–461: `exists_coprime_multiplier_of_recSumAt_ge`,
  `exists_coprime_multiplier_of_recSumAt_ge_one_le`, and
  `not_exists_coprime_multiplier_at_k_eq_one`.

## Formalization Notes

None.
-/

public section

open Filter Finset
open scoped ArithmeticFunction

namespace Papers.arxiv_2112_03726

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Finset β) (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s.biUnion f, g x ≤ ∑ i ∈ s, ∑ x ∈ f i, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hsd := Finset.sum_sdiff_eq_sub (f := g)
      (Finset.subset_union_left (s₁ := f a) (s₂ := s.biUnion f))
    have hle : ∑ x ∈ (f a ∪ s.biUnion f) \ f a, g x ≤ ∑ x ∈ s.biUnion f, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦
        (Finset.mem_union.mp (Finset.mem_sdiff.mp hx).1).resolve_left
          (Finset.mem_sdiff.mp hx).2) fun x _ _ ↦ hg x
    linarith

private lemma sum_Icc_inv_mul_sub_one_le_one (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  have hsub : Nat.primesLE N ⊆ Finset.Icc 2 N := fun p hp ↦
    Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.two_le, (Nat.mem_primesLE.mp hp).1⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ ?_).trans ?_
  · have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    exact div_nonneg zero_le_one (by nlinarith)
  · clear hsub
    rcases lt_or_ge N 2 with hN | hN
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact zero_le_one
    · have htele : ∑ m ∈ Finset.Icc 2 N, 1 / ((m : ℝ) * ((m : ℝ) - 1)) = 1 - 1 / (N : ℝ) := by
        induction N, hN using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast
          field_simp [show (k : ℝ) ≠ 0 by positivity, show (k : ℝ) + 1 ≠ 0 by positivity]; ring
      linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_Icc_inv_pow_eq {p r₀ m : ℕ} (hp : 2 ≤ p) (hr₀ : 1 ≤ r₀) (hm : r₀ ≤ m) :
    (∑ k ∈ Finset.Icc r₀ m, (1 / ((p ^ k : ℕ) : ℝ))) =
      1 / ((p : ℝ) ^ (r₀ - 1) * ((p : ℝ) - 1)) - 1 / ((p : ℝ) ^ m * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hp1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  induction m, hm using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.cast_pow, eq_sub_iff_add_eq]
    have hpow : (p : ℝ) ^ r₀ = (p : ℝ) ^ (r₀ - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hr₀]
    have h1 : (p : ℝ) ^ (r₀ - 1) ≠ 0 := pow_ne_zero _ hp_ne
    have h2 : (p : ℝ) ^ r₀ ≠ 0 := pow_ne_zero _ hp_ne
    field_simp; rw [hpow]; ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.cast_pow, pow_succ]
    have hk_ne : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ hp_ne
    have hk1_ne : (p : ℝ) ^ k * (p : ℝ) ≠ 0 := mul_ne_zero hk_ne hp_ne
    field_simp; ring

private lemma sum_Icc_inv_pow_le {p r₀ m : ℕ} (hp : 2 ≤ p) (hr₀ : 1 ≤ r₀) :
    (∑ k ∈ Finset.Icc r₀ m, (1 / ((p ^ k : ℕ) : ℝ))) ≤
      1 / ((p : ℝ) ^ (r₀ - 1) * ((p : ℝ) - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  rcases lt_or_ge m r₀ with hlt | hle
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact div_nonneg zero_le_one (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
  · rw [sum_Icc_inv_pow_eq hp hr₀ hle]
    have hden : 0 ≤ (p : ℝ) ^ m * ((p : ℝ) - 1) :=
      mul_nonneg (pow_nonneg (by linarith) _) (by linarith)
    linarith [div_nonneg zero_le_one hden]


/-! ### Part 4: Large Coprime Multiplier Extraction -/

section CoprimeMultiplier

private lemma div_primePow_facts {p r d : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (hd : 0 < d)
    (hfac : d.factorization p = r) :
    0 < d / p ^ r ∧
    (d / p ^ r).primeFactors = d.primeFactors.erase p ∧
    ArithmeticFunction.cardDistinctFactors d =
      ArithmeticFunction.cardDistinctFactors (d / p ^ r) + 1 ∧
    ∀ q ∈ (d / p ^ r).primeFactors, (d / p ^ r).factorization q = d.factorization q := by
  have hmul : p ^ r * (d / p ^ r) = d := Nat.mul_div_cancel' (hfac ▸ Nat.ordProj_dvd d p)
  have hm0 : 0 < d / p ^ r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; omega
  have hnot_p : ¬ p ∣ d / p ^ r := fun hpm ↦ by
    have hfm := DFunLike.congr_fun
      (Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hm0.ne') p
    have h1 : (p ^ r).factorization p = r := by simp [hp.factorization_pow]
    have h2 : 0 < (d / p ^ r).factorization p := hp.factorization_pos_of_dvd hm0.ne' hpm
    rw [hmul, Finsupp.coe_add, Pi.add_apply, h1] at hfm; omega
  have hp_not_m : p ∉ (d / p ^ r).primeFactors := fun h ↦
    hnot_p (Nat.dvd_of_mem_primeFactors h)
  have hpf_eq : d.primeFactors = insert p (d / p ^ r).primeFactors := by
    have h1 := Nat.primeFactors_mul (pow_ne_zero r hp.ne_zero) hm0.ne'
    rw [hmul, Nat.primeFactors_pow p (by omega), hp.primeFactors] at h1
    rw [h1]; ext q; simp
  have hpf_erase : (d / p ^ r).primeFactors = d.primeFactors.erase p := by
    rw [hpf_eq, Finset.erase_insert hp_not_m]
  have hω : ArithmeticFunction.cardDistinctFactors d =
      ArithmeticFunction.cardDistinctFactors (d / p ^ r) + 1 := by
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
      hpf_eq, Finset.card_insert_of_notMem hp_not_m]
  refine ⟨hm0, hpf_erase, hω, fun q hq ↦ ?_⟩
  have hqp : q ≠ p := fun heq ↦ hp_not_m (heq ▸ hq)
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hnot_q : ¬ q ∣ p ^ r := fun hqpr ↦
    hqp ((hp.dvd_iff_eq hq_pr.ne_one).mp (hq_pr.dvd_of_dvd_pow hqpr)).symm
  have hfm := DFunLike.congr_fun (Nat.factorization_mul (pow_ne_zero r hp.ne_zero) hm0.ne') q
  rw [hmul, Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_q,
    zero_add] at hfm
  exact hfm.symm

private lemma sum_rpow_omega_div_le_prod (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (R : ℕ → Finset ℕ) (hR : ∀ p ∈ P, ∀ r ∈ R p, 1 ≤ r) (b : ℝ) (hb : 0 ≤ b)
    (Q : Finset ℕ) (hQ : ∀ d ∈ Q, 0 < d ∧ d.primeFactors ⊆ P ∧
      ∀ p ∈ d.primeFactors, d.factorization p ∈ R p) :
    ∑ d ∈ Q, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
      ∏ p ∈ P, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) := by
  classical
  induction P using Finset.induction_on generalizing Q with
  | empty =>
    have hsub : Q ⊆ ({1} : Finset ℕ) := fun d hd ↦ by
      rcases hQ d hd with ⟨hd0, hpf, _⟩
      have hprod := Nat.prod_primeFactors_pow_factorization hd0.ne'
      rw [Finset.subset_empty.mp hpf, Finset.prod_empty] at hprod
      exact Finset.mem_singleton.mpr hprod
    have hle : ∑ d ∈ Q, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
        ∑ d ∈ ({1} : Finset ℕ), b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
        div_nonneg (pow_nonneg hb _) (Nat.cast_nonneg d)
    simpa [ArithmeticFunction.cardDistinctFactors_one] using hle
  | @insert p P' hp_notMem ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p P')
    have hP' : ∀ q ∈ P', q.Prime := fun q hq ↦ hP q (Finset.mem_insert_of_mem hq)
    have hR' : ∀ q ∈ P', ∀ r ∈ R q, 1 ≤ r := fun q hq ↦ hR q (Finset.mem_insert_of_mem hq)
    let Q₁ := Q.filter (fun d ↦ p ∣ d)
    let Q₀ := Q.filter (fun d ↦ ¬ p ∣ d)
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun d ↦ p ∣ d)]
    have hQ₀ : ∑ d ∈ Q₀, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
        ∏ q ∈ P', (1 + b * ∑ r ∈ R q, (1 / ((q ^ r : ℕ) : ℝ))) :=
      ih hP' hR' Q₀ fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdQ, hndvd⟩
        rcases hQ d hdQ with ⟨hd0, hpf, hfac⟩
        exact ⟨hd0, fun q hq ↦ (Finset.mem_insert.mp (hpf hq)).resolve_left
          fun heq ↦ hndvd (heq ▸ Nat.dvd_of_mem_primeFactors hq), hfac⟩
    have hmaps : ∀ d ∈ Q₁, d.factorization p ∈ R p := fun d hd ↦
      (hQ d (Finset.mem_filter.mp hd).1).2.2 p (Nat.mem_primeFactors.mpr
        ⟨hp, (Finset.mem_filter.mp hd).2, (hQ d (Finset.mem_filter.mp hd).1).1.ne'⟩)
    have hQ₁ : ∑ d ∈ Q₁, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
        (b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) *
          ∏ q ∈ P', (1 + b * ∑ r ∈ R q, (1 / ((q ^ r : ℕ) : ℝ))) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hterm : ∀ r ∈ R p,
          (∑ d ∈ Q₁.filter (fun d ↦ d.factorization p = r),
              b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
            (b / ((p ^ r : ℕ) : ℝ)) *
              ∏ q ∈ P', (1 + b * ∑ s ∈ R q, (1 / ((q ^ s : ℕ) : ℝ))) := fun r hr ↦ by
        have hr1 : 1 ≤ r := hR p (Finset.mem_insert_self p P') r hr
        let Qr := Q₁.filter (fun d ↦ d.factorization p = r)
        let Mr := Qr.image (fun d ↦ d / p ^ r)
        have hinj : Set.InjOn (fun d ↦ d / p ^ r) (Qr : Set ℕ) := fun d₁ h₁ d₂ h₂ heq ↦ by
          dsimp only at heq
          have hd1 : p ^ r ∣ d₁ := (Finset.mem_filter.mp h₁).2 ▸ Nat.ordProj_dvd d₁ p
          have hd2 : p ^ r ∣ d₂ := (Finset.mem_filter.mp h₂).2 ▸ Nat.ordProj_dvd d₂ p
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
        have hMr_spec : ∀ m ∈ Mr, 0 < m ∧ m.primeFactors ⊆ P' ∧
            ∀ q ∈ m.primeFactors, m.factorization q ∈ R q := fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨d, hdQr, rfl⟩
          rcases hQ d (Finset.mem_filter.mp (Finset.mem_filter.mp hdQr).1).1 with ⟨hd0, hpf, hfac⟩
          obtain ⟨hm0, hm_pf, _, hm_fac⟩ :=
            div_primePow_facts hp hr1 hd0 (Finset.mem_filter.mp hdQr).2
          refine ⟨hm0, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
          · rw [hm_pf, Finset.mem_erase] at hq
            exact (Finset.mem_insert.mp (hpf hq.2)).resolve_left hq.1
          · rw [hm_fac q hq]; rw [hm_pf] at hq; exact hfac q (Finset.erase_subset p _ hq)
        have hsum_eq : (∑ d ∈ Qr, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) =
            (b / ((p ^ r : ℕ) : ℝ)) *
              ∑ m ∈ Mr, b ^ (ArithmeticFunction.cardDistinctFactors m) / (m : ℝ) := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun d hdQr ↦ ?_
          have hfac_p := (Finset.mem_filter.mp hdQr).2
          obtain ⟨_, _, hω, _⟩ := div_primePow_facts hp hr1
            (hQ d (Finset.mem_filter.mp (Finset.mem_filter.mp hdQr).1).1).1 hfac_p
          have hd_cast : (d : ℝ) = ((p ^ r : ℕ) : ℝ) * ((d / p ^ r : ℕ) : ℝ) := by
            exact_mod_cast (Nat.mul_div_cancel' (hfac_p ▸ Nat.ordProj_dvd d p)).symm
          rw [hω, pow_succ', hd_cast, div_mul_div_comm]
        rw [hsum_eq]
        exact mul_le_mul_of_nonneg_left (ih hP' hR' Mr hMr_spec) (by positivity)
      calc (∑ r ∈ R p, ∑ d ∈ Q₁.filter (fun d ↦ d.factorization p = r),
              b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ))
          ≤ ∑ r ∈ R p, (b / ((p ^ r : ℕ) : ℝ)) *
              ∏ q ∈ P', (1 + b * ∑ s ∈ R q, (1 / ((q ^ s : ℕ) : ℝ))) := Finset.sum_le_sum hterm
        _ = (b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) *
              ∏ q ∈ P', (1 + b * ∑ s ∈ R q, (1 / ((q ^ s : ℕ) : ℝ))) := by
            rw [← Finset.sum_mul, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    calc (∑ d ∈ Q₁, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) +
            ∑ d ∈ Q₀, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)
        ≤ (b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) *
              (∏ q ∈ P', (1 + b * ∑ s ∈ R q, (1 / ((q ^ s : ℕ) : ℝ)))) +
            ∏ q ∈ P', (1 + b * ∑ r ∈ R q, (1 / ((q ^ r : ℕ) : ℝ))) := add_le_add hQ₁ hQ₀
      _ = (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) *
            ∏ q ∈ P', (1 + b * ∑ s ∈ R q, (1 / ((q ^ s : ℕ) : ℝ))) := by ring
      _ = ∏ q ∈ insert p P', (1 + b * ∑ r ∈ R q, (1 / ((q ^ r : ℕ) : ℝ))) :=
          (Finset.prod_insert
            (f := fun q ↦ 1 + b * ∑ r ∈ R q, (1 / ((q ^ r : ℕ) : ℝ))) hp_notMem).symm

private lemma card_primesLE_filter_le_mul (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (((Nat.primesLE N).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)).card : ℝ) ≤ 6 * y := by
  let Ps : Finset ℕ := (Nat.primesLE N).filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  rcases lt_or_ge y 2 with hy2 | hy2
  · have hemp : Ps = ∅ := by
      ext p; simp only [Ps, Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hp⟩, hpy⟩; linarith [show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le]
    dsimp only [Ps] at hemp; rw [hemp, Finset.card_empty, Nat.cast_zero]; linarith
  · rcases lt_or_ge y 4 with hy4 | hy4
    · have hsub : Ps ⊆ Finset.Icc 1 3 := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpN, hpy⟩
        have hp_lt4 : p < 4 := by exact_mod_cast (hpy.trans_lt hy4 : (p : ℝ) < 4)
        exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hpN).2.one_le, by omega⟩
      have hcard : (Ps.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by decide)
      linarith
    · let Pl := Ps.filter (fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y)
      let Ph := Ps.filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ Real.sqrt y)
      have hcard_split : (Ps.card : ℝ) = (Pl.card : ℝ) + (Ph.card : ℝ) := by
        dsimp only [Pl, Ph]
        rw [← Nat.cast_add, ← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr
            fun _ _ h1 h2 ↦ h2 h1),
          Finset.filter_union_filter_not_eq (p := fun p : ℕ ↦ (p : ℝ) ≤ Real.sqrt y)]
      have hlog_y : 0 < Real.log y := Real.log_pos (by linarith)
      have hPl : (Pl.card : ℝ) ≤ 2 * y / Real.log y := by
        have hsub : Pl ⊆ Finset.Icc 1 ⌊Real.sqrt y⌋₊ := fun p hp ↦ Finset.mem_Icc.mpr
          ⟨(Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2.one_le,
            Nat.le_floor (Finset.mem_filter.mp hp).2⟩
        have hcle : (Pl.card : ℝ) ≤ Real.sqrt y := (Nat.cast_le.mpr
          ((Finset.card_le_card hsub).trans (by simp))).trans (Nat.floor_le (Real.sqrt_nonneg y))
        have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
        have hlog_eq : Real.log y = 2 * Real.log (Real.sqrt y) := by
          conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
        have hlog_sq := (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))).trans
          (by linarith : Real.sqrt y - 1 ≤ Real.sqrt y)
        exact hcle.trans ((le_div_iff₀ hlog_y).mpr (by nlinarith [hsq]))
      have hPh : (Ph.card : ℝ) ≤ 4 * y / Real.log y := by
        have hterm : ∀ p ∈ Ph, (1 / 2 : ℝ) * Real.log y ≤ Real.log (p : ℝ) := fun p hp ↦ by
          have hlog_le := Real.log_le_log (Real.sqrt_pos.mpr (by linarith))
            (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
          rw [Real.log_sqrt (by linarith)] at hlog_le; linarith
        have hsub_th : Ph ⊆ (Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime := fun p hp ↦ by
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hp).1 with ⟨hpN, hpy⟩
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, Nat.le_floor hpy⟩, (Nat.mem_primesLE.mp hpN).2⟩
        have hsum_le : (Ph.card : ℝ) * ((1 / 2 : ℝ) * Real.log y) ≤ Real.log 4 * y := by
          calc (Ph.card : ℝ) * ((1 / 2 : ℝ) * Real.log y)
              = ∑ _p ∈ Ph, ((1 / 2 : ℝ) * Real.log y) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ Ph, Real.log (p : ℝ) := Finset.sum_le_sum hterm
            _ ≤ ∑ p ∈ (Finset.Icc 0 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_th fun p _ _ ↦ Real.log_natCast_nonneg p
            _ = Chebyshev.theta y := (Chebyshev.theta_eq_sum_Icc y).symm
            _ ≤ Real.log 4 * y := Chebyshev.theta_le_log4_mul_x (by linarith)
        have hlog4_le : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_two_lt_d9]
        exact (le_div_iff₀ hlog_y).mpr (by nlinarith)
      have hlog4_ge : 1 < Real.log y := by
        have h1_lt : 1 < Real.log 4 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_two_gt_d9]
        exact h1_lt.trans_le (Real.log_le_log (by norm_num) hy4)
      have hdiv_le : 6 * y / Real.log y ≤ 6 * y := div_le_self (by linarith) hlog4_ge.le
      have hsum_div : 2 * y / Real.log y + 4 * y / Real.log y = 6 * y / Real.log y := by ring
      linarith

private lemma sum_Q_y_euler {N : ℕ} (_hN : 2 ≤ N) {y b : ℝ} (hy : 1 ≤ y) (hb : 0 ≤ b) :
    let Q_y : Finset ℕ := (Finset.Icc 1 N).filter
      (fun d ↦ ∀ p ∈ d.primeFactors, y < ((p ^ d.factorization p : ℕ) : ℝ))
    let P_large : Finset ℕ := (Nat.primesLE N).filter (fun p : ℕ ↦ y < (p : ℝ))
    ∑ d ∈ Q_y, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
      Real.exp (12 * b) * Real.exp (b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))) := by
  intro Q_y P_large
  let P := Nat.primesLE N
  let R : ℕ → Finset ℕ := fun p ↦ (Finset.Icc 1 (p.log N)).filter (fun r ↦ y < ((p ^ r : ℕ) : ℝ))
  have heul : ∑ d ∈ Q_y, b ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) ≤
      ∏ p ∈ P, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) := by
    refine sum_rpow_omega_div_le_prod P (fun _ hp ↦ (Nat.mem_primesLE.mp hp).2)
      R (fun _ _ _ hr ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1) b hb Q_y
      fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdy⟩
    rcases Finset.mem_Icc.mp hdI with ⟨hd1, hdN⟩
    refine ⟨hd1, fun p hp ↦ Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd hd1
      (Nat.dvd_of_mem_primeFactors hp)).trans hdN, Nat.prime_of_mem_primeFactors hp⟩, fun p hp ↦ ?_⟩
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨hp_pr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp),
        Nat.le_log_of_pow_le hp_pr.one_lt ((Nat.le_of_dvd hd1 (Nat.ordProj_dvd d p)).trans hdN)⟩,
      hdy p hp⟩
  let P_small : Finset ℕ := P.filter (fun p : ℕ ↦ (p : ℝ) ≤ y)
  have hdisj : Disjoint P_small P_large := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
    not_lt_of_ge h1 h2
  have hunion : P_small ∪ P_large = P := by
    ext p; simp only [P_small, P_large, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim (·.1) (·.1),
      fun hp ↦ if h : (p : ℝ) ≤ y then Or.inl ⟨hp, h⟩ else Or.inr ⟨hp, lt_of_not_ge h⟩⟩
  rw [← hunion, Finset.prod_union hdisj] at heul
  have hsmall_term : ∀ p ∈ P_small,
      1 + b * (∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) ≤ Real.exp (2 * b / y) := fun p hp ↦ by
    have hp_pr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hsum_le : ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ)) ≤ 2 / y := by
      by_cases hne : (R p).Nonempty
      · let r₀ := (R p).min' hne
        have hr₀_mem := Finset.min'_mem _ hne
        have hr₀_ge1 : 1 ≤ r₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₀_mem).1).1
        have hsub : R p ⊆ Finset.Icc r₀ (p.log N) := fun r hr ↦ Finset.mem_Icc.mpr
          ⟨Finset.min'_le _ r hr, (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2⟩
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
          (sum_Icc_inv_pow_le hp_pr.two_le hr₀_ge1)
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
        have h2 : 1 / ((p : ℝ) ^ (r₀ - 1) * ((p : ℝ) - 1)) ≤ 2 / ((p ^ r₀ : ℕ) : ℝ) := by
          have hpow : ((p ^ r₀ : ℕ) : ℝ) = (p : ℝ) ^ (r₀ - 1) * (p : ℝ) := by
            rw [Nat.cast_pow, ← pow_succ, Nat.sub_add_cancel hr₀_ge1]
          rw [hpow, div_le_div_iff₀ (mul_pos (pow_pos (by linarith) _) (by linarith))
            (mul_pos (pow_pos (by linarith) _) (by linarith))]
          have hpn : 0 ≤ (p : ℝ) ^ (r₀ - 1) := pow_nonneg (by linarith) _
          nlinarith
        exact h1.trans (h2.trans (div_le_div_of_nonneg_left zero_le_two (by linarith)
          (Finset.mem_filter.mp hr₀_mem).2.le))
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; positivity
    have h1 : 1 + b * (∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) ≤ 1 + b * (2 / y) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hb)
    rw [show b * (2 / y) = 2 * b / y by ring] at h1
    exact h1.trans (by linarith [Real.add_one_le_exp (2 * b / y)])
  have hsmall_prod : (∏ p ∈ P_small, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ)))) ≤
      Real.exp (12 * b) := by
    calc (∏ p ∈ P_small, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))))
        ≤ ∏ _p ∈ P_small, Real.exp (2 * b / y) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hsmall_term
      _ = Real.exp ((P_small.card : ℝ) * (2 * b / y)) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
      _ ≤ Real.exp (12 * b) := Real.exp_le_exp.mpr (by
          have hmul := mul_le_mul_of_nonneg_right
            (card_primesLE_filter_le_mul N (by linarith : 0 ≤ y)) (by positivity : 0 ≤ 2 * b / y)
          have heq : 6 * y * (2 * b / y) = 12 * b := by field_simp [(by linarith : y ≠ 0)]; ring
          linarith)
  have hlarge_term : ∀ p ∈ P_large,
      1 + b * (∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))) ≤
        Real.exp (b * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := fun p hp ↦ by
    have hp_pr := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_pr.two_le
    have hsum1 : ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ)) ≤ 1 / ((p : ℝ) - 1) := by
      refine ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans (sum_Icc_inv_pow_le hp_pr.two_le (by omega))).trans_eq ?_
      simp
    have hsplit : 1 / ((p : ℝ) - 1) = 1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    have hle : 1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ)) ≤
        1 + b * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [← hsplit]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum1 hb)
    linarith [Real.add_one_le_exp (b * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))))]
  have hlarge_prod : (∏ p ∈ P_large, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ)))) ≤
      Real.exp (b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))) := by
    calc (∏ p ∈ P_large, (1 + b * ∑ r ∈ R p, (1 / ((p ^ r : ℕ) : ℝ))))
        ≤ ∏ p ∈ P_large, Real.exp (b * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hlarge_term
      _ = Real.exp (∑ p ∈ P_large, b * (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by
          rw [Real.exp_sum]
      _ ≤ Real.exp (b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))) := by
          refine Real.exp_le_exp.mpr ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          have h2 : ∑ p ∈ P_large, 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 :=
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦ by
              have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
              exact div_nonneg zero_le_one (by nlinarith)).trans (sum_Icc_inv_mul_sub_one_le_one N)
          nlinarith [mul_le_mul_of_nonneg_left h2 hb]
  exact heul.trans (mul_le_mul hsmall_prod hlarge_prod (by positivity) (by positivity))

private lemma sum_Q_y_bounds {C₀ : ℝ} (_hC₀ : 0 < C₀)
    (hmert : ∀ M : ℕ, 2 ≤ M →
      (∑ q ∈ Nat.primePowersLE M, (1 / (q : ℝ))) ≤ Real.log (Real.log (M : ℝ)) + C₀)
    {N : ℕ} (hN : 16 ≤ N) {k : ℝ} (hk : 1 < k) :
    let L : ℝ := Real.log (N : ℝ)
    let y : ℝ := Real.exp (L ^ (1 - 2 / k))
    let Q_y : Finset ℕ := (Finset.Icc 1 N).filter
      (fun d ↦ ∀ p ∈ d.primeFactors, y < ((p ^ d.factorization p : ℕ) : ℝ))
    let C₁ : ℝ := Real.exp (12 + max (C₀ + 1) 67)
    (∑ d ∈ Q_y, (1 : ℝ) / (d : ℝ)) ≤ C₁ * L ^ ((2 : ℝ) / k) ∧
      (∑ d ∈ Q_y, k ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤
        C₁ ^ k * L ^ (2 : ℝ) := by
  intro L y Q_y C₁
  have hL_gt1 : 1 < L :=
    lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)
  have hL_pos : 0 < L := by linarith
  have hy_ge1 : 1 ≤ y := Real.one_le_exp (Real.rpow_nonneg hL_pos.le _)
  let P_large : Finset ℕ := (Nat.primesLE N).filter (fun p : ℕ ↦ y < (p : ℝ))
  have heul1 : ∑ d ∈ Q_y, (1 : ℝ) / (d : ℝ) ≤
      Real.exp 12 * Real.exp (1 + ∑ p ∈ P_large, (1 / (p : ℝ))) := by
    simpa only [one_pow, one_mul, mul_one] using sum_Q_y_euler (by omega : 2 ≤ N) hy_ge1 zero_le_one
  have heulk := sum_Q_y_euler (by omega : 2 ≤ N) hy_ge1 (by linarith : 0 ≤ k)
  let M₀ : ℝ := max (C₀ + 1) 67
  have hC₁_eq : C₁ = Real.exp 12 * Real.exp M₀ := by dsimp only [C₁, M₀]; rw [← Real.exp_add]
  have hK₁_eq : C₁ ^ k = Real.exp (12 * k) * Real.exp (k * M₀) := by
    dsimp only [C₁, M₀]; rw [← Real.exp_mul, ← Real.exp_add]; congr 1; ring
  have hlift : ∀ {A₁ A₂ : ℝ},
      Real.exp (1 + ∑ p ∈ P_large, (1 / (p : ℝ))) ≤ Real.exp M₀ * A₁ →
      Real.exp (k * (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))) ≤ Real.exp M₀ ^ k * A₂ →
      (∑ d ∈ Q_y, (1 : ℝ) / (d : ℝ)) ≤ C₁ * A₁ ∧
        (∑ d ∈ Q_y, k ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) ≤ C₁ ^ k * A₂ := by
    intro A₁ A₂ h1 hk2
    refine ⟨heul1.trans ?_, heulk.trans ?_⟩
    · rw [hC₁_eq, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    · rw [hK₁_eq, mul_assoc]
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm M₀ k] at hk2
      exact mul_le_mul_of_nonneg_left hk2 (Real.exp_pos _).le
  by_cases hy_e : y < Real.exp 1
  · have hk2 : k < 2 := by
      have hexp_lt : L ^ (1 - 2 / k) < 1 := Real.exp_lt_exp.mp hy_e
      by_contra hge
      have h0 : 0 ≤ 1 - 2 / k := by
        have : 2 / k ≤ 1 := (div_le_one (by linarith)).mpr (not_lt.mp hge); linarith
      linarith [Real.one_le_rpow hL_gt1.le h0]
    have hP_le : ∑ p ∈ P_large, (1 / (p : ℝ)) ≤ Real.log L + C₀ :=
      (Finset.sum_le_sum_of_subset_of_nonneg
        ((Finset.filter_subset _ _).trans (Nat.primesLE_subset_primePowersLE N))
        fun _ _ _ ↦ by positivity).trans (hmert N (by omega))
    have hexp_b : ∀ {b : ℝ}, 0 ≤ b →
        Real.exp (b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))) ≤ Real.exp M₀ ^ b * L ^ b :=
      fun {b} hb ↦ by
        have := le_max_left (C₀ + 1) 67
        have hle : b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ))) ≤ b * (M₀ + Real.log L) := by nlinarith
        calc Real.exp (b * (1 + ∑ p ∈ P_large, (1 / (p : ℝ))))
            ≤ Real.exp (b * (M₀ + Real.log L)) := Real.exp_le_exp.mpr hle
          _ = Real.exp (b * M₀) * Real.exp (b * Real.log L) := by rw [mul_add, Real.exp_add]
          _ = Real.exp M₀ ^ b * L ^ b := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm M₀ b,
                Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) b]
    have h1 : Real.exp (1 + ∑ p ∈ P_large, (1 / (p : ℝ))) ≤ Real.exp M₀ * L ^ ((2 : ℝ) / k) := by
      have hb1 := hexp_b zero_le_one
      rw [one_mul, Real.rpow_one, Real.rpow_one] at hb1
      have hL_pow : L ≤ L ^ ((2 : ℝ) / k) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL_gt1.le
          ((one_le_div (by linarith)).mpr hk2.le)
      exact hb1.trans (mul_le_mul_of_nonneg_left hL_pow (Real.exp_pos _).le)
    exact hlift h1 ((hexp_b (by linarith : 0 ≤ k)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL_gt1.le hk2.le) (Real.rpow_nonneg (Real.exp_pos _).le _)))
  · have hy_ge_e : Real.exp 1 ≤ y := not_lt.mp hy_e
    have hy_ge2 : 2 ≤ y := (by linarith [Real.exp_one_gt_d9] : (2 : ℝ) ≤ Real.exp 1).trans hy_ge_e
    by_cases hyN : (N : ℝ) < y
    · have hP0 : ∑ p ∈ P_large, (1 / (p : ℝ)) = 0 := by
        have hemp : P_large = ∅ := by
          ext p; simp only [P_large, Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty,
            iff_false]
          rintro ⟨⟨hpN, _⟩, hpy⟩; linarith [show (p : ℝ) ≤ N by exact_mod_cast hpN]
        rw [hemp, Finset.sum_empty]
      have hmax67 : (1 : ℝ) ≤ M₀ := le_trans (by norm_num) (le_max_right _ _)
      refine hlift ?_ ?_
      · rw [hP0, add_zero]
        exact (Real.exp_le_exp.mpr hmax67).trans (le_mul_of_one_le_right (Real.exp_pos _).le
          (Real.one_le_rpow hL_gt1.le (by positivity)))
      · rw [hP0, add_zero, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm M₀ k]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmax67 (by linarith))).trans
          (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_rpow hL_gt1.le (by norm_num)))
    · have hy_le_N : y ≤ (N : ℝ) := not_lt.mp hyN
      have hP_sub : P_large ⊆ (Finset.Ioc ⌊y⌋₊ ⌊(N : ℝ)⌋₊).filter IsPrimePow := fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpN, hpy⟩
        rcases Nat.mem_primesLE.mp hpN with ⟨hp_le, hp_prime⟩
        have hfl_lt : ⌊y⌋₊ < p := Nat.lt_of_not_ge fun hle ↦ by
          linarith [(Nat.cast_le.mpr hle).trans (Nat.floor_le (by linarith))]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨hfl_lt, by simpa [Nat.floor_natCast] using hp_le⟩,
            hp_prime.isPrimePow⟩
      have hIoc := sum_primePow_inv_Ioc_le hy_ge2 hy_le_N
      have hlog_y_ge1 : 1 ≤ Real.log y := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hy_ge_e
      have hdiv_eq : L / Real.log y = L ^ ((2 : ℝ) / k) := by
        rw [show Real.log y = L ^ (1 - 2 / k) from Real.log_exp _]
        conv_lhs => lhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_sub hL_pos]; congr 1; ring
      have hP_le : ∑ p ∈ P_large, (1 / (p : ℝ)) ≤ (2 / k) * Real.log L + 66 := by
        have h1 := (Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ ↦ by positivity).trans
          hIoc
        rw [hdiv_eq, Real.log_rpow hL_pos] at h1
        linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 66) hlog_y_ge1]
      refine hlift ?_ ?_
      · calc Real.exp (1 + ∑ p ∈ P_large, (1 / (p : ℝ)))
            ≤ Real.exp (67 + (2 / k) * Real.log L) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp 67 * L ^ ((2 : ℝ) / k) := by
              rw [Real.exp_add, Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) (2 / k)]
          _ ≤ Real.exp M₀ * L ^ ((2 : ℝ) / k) := mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (le_max_right _ _)) (Real.rpow_nonneg hL_pos.le _)
      · have hk0 : k ≠ 0 := by linarith
        have heq : k * ((2 / k) * Real.log L + 67) = k * 67 + 2 * Real.log L := by field_simp; ring
        have hmul := (mul_le_mul_of_nonneg_left (by linarith : 1 + ∑ p ∈ P_large, (1 / (p : ℝ)) ≤
          (2 / k) * Real.log L + 67) (by linarith : 0 ≤ k)).trans_eq heq
        calc Real.exp (k * (1 + ∑ p ∈ P_large, (1 / (p : ℝ))))
            ≤ Real.exp (k * 67 + 2 * Real.log L) := Real.exp_le_exp.mpr hmul
          _ = Real.exp (k * 67) * L ^ (2 : ℝ) := by
              rw [Real.exp_add, Real.rpow_def_of_pos hL_pos, mul_comm (Real.log L) 2]
          _ ≤ Real.exp M₀ ^ k * L ^ (2 : ℝ) := by
              rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_comm M₀ k]
              exact mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_right _ _)
                  (by linarith : 0 ≤ k))) (Real.rpow_nonneg hL_pos.le _)

private lemma exists_coprime_split_of_mem_exactDivSub {N : ℕ} (hN : 16 ≤ N) {M k : ℝ}
    (hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M) (hk : 1 < k) {A : Finset ℕ}
    (hA : ∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ))
    (hω : ∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
      (Real.log (N : ℝ)) ^ ((1 : ℝ) / k))
    {q n : ℕ} (hq : 0 < q) (hn : n ∈ exactDivSub A q) :
    let L : ℝ := Real.log (N : ℝ)
    let y : ℝ := Real.exp (L ^ (1 - 2 / k))
    ∃ d : ℕ, d ∈ Finset.Icc 1 N ∧ q * d ≤ N ∧
      M * Real.exp (-(L ^ (1 - 1 / k))) < (q : ℝ) * (d : ℝ) ∧
      (∀ p ∈ d.primeFactors, y < ((p ^ d.factorization p : ℕ) : ℝ)) ∧
      q * d ∣ n ∧ (q * d).Coprime (n / (q * d)) := by
  intro L y
  have hL_gt1 : 1 < L :=
    lt_trans (by linarith [Real.exp_one_gt_d9]) (exp_one_lt_log_of_sixteen_le hN)
  have hL_pos : 0 < L := by linarith
  rcases mem_exactDivSub.mp hn with ⟨hnA, hqn, hq_cop⟩
  obtain ⟨hMn, hnN⟩ := hA n hnA
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact hsq ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)
  have hM4 : (4 : ℝ) ≤ M := h4.trans hM_lo
  have hn_nat_le : n ≤ N := by exact_mod_cast hnN
  have hn_pos : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  let m : ℕ := n / q
  have hqm : q * m = n := Nat.mul_div_cancel' hqn
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hqm; omega
  let P_hi := m.primeFactors.filter (fun p ↦ y < ((p ^ m.factorization p : ℕ) : ℝ))
  let P_lo := m.primeFactors.filter (fun p ↦ ¬ y < ((p ^ m.factorization p : ℕ) : ℝ))
  let d : ℕ := ∏ p ∈ P_hi, p ^ m.factorization p
  let b : ℕ := ∏ p ∈ P_lo, p ^ m.factorization p
  have hdisj : Disjoint P_hi P_lo := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hdb : d * b = m := by
    dsimp only [d, b]
    rw [← Finset.prod_union hdisj, Finset.filter_union_filter_not_eq]
    exact (Nat.prod_primeFactors_pow_factorization hm_pos.ne').symm
  have hd_pos : 0 < d := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hb_pos : 0 < b := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have hcop_db : d.Coprime b := Nat.Coprime.prod_left fun p hp ↦ Nat.Coprime.prod_right fun r hr ↦
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hr).1)).mpr
      fun heq ↦ Finset.disjoint_left.mp hdisj hp (heq ▸ hr)).pow _ _
  have hqd_dvd : q * d ∣ n := ⟨b, by rw [← hqm, ← hdb]; ring⟩
  have hqd_cop : (q * d).Coprime (n / (q * d)) := by
    rw [show n / (q * d) = b from by
      rw [show n = (q * d) * b by rw [← hqm, ← hdb]; ring]
      exact Nat.mul_div_cancel_left _ (Nat.mul_pos hq hd_pos)]
    exact (hq_cop.coprime_dvd_right ⟨d, by rw [mul_comm, hdb]⟩).mul_left hcop_db
  have hdpow : ∀ p ∈ d.primeFactors, y < ((p ^ d.factorization p : ℕ) : ℝ) := fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_m : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp_pr, (Nat.dvd_of_mem_primeFactors hp).trans ⟨b, hdb.symm⟩, hm_pos.ne'⟩
    have hnot_b : ¬ p ∣ b := fun hpb ↦
      Finset.disjoint_left.mp hcop_db.disjoint_primeFactors hp
        (Nat.mem_primeFactors.mpr ⟨hp_pr, hpb, hb_pos.ne'⟩)
    have hp_Phi : p ∈ P_hi := by
      rw [← Finset.filter_union_filter_not_eq (p := fun p ↦ y < ((p ^ m.factorization p : ℕ) : ℝ))
        m.primeFactors, Finset.mem_union] at hp_m
      exact hp_m.resolve_right fun hp_Plo ↦ hnot_b
        ((dvd_pow_self p (hp_pr.factorization_pos_of_dvd hm_pos.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp_Plo).1)).ne').trans
          (Finset.dvd_prod_of_mem _ hp_Plo))
    have hfm := DFunLike.congr_fun (Nat.factorization_mul hd_pos.ne' hb_pos.ne') p
    rw [hdb, Finsupp.coe_add, Pi.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot_b,
      add_zero] at hfm
    rw [← hfm]; exact (Finset.mem_filter.mp hp_Phi).2
  have hb_lt : (b : ℝ) < Real.exp (L ^ (1 - 1 / k)) := by
    by_cases hcard0 : P_lo.card = 0
    · rw [show b = 1 by dsimp only [b]; rw [Finset.card_eq_zero.mp hcard0, Finset.prod_empty],
        Nat.cast_one]
      exact Real.one_lt_exp_iff.mpr (Real.rpow_pos_of_pos hL_pos _)
    · by_cases hcard1 : P_lo.card = 1
      · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ P_lo := hp_eq ▸ Finset.mem_singleton_self p
        have hle_y : (b : ℝ) ≤ y :=
          (show (b : ℝ) = ((p ^ m.factorization p : ℕ) : ℝ) by
            dsimp only [b]; rw [hp_eq, Finset.prod_singleton]) ▸
            not_lt.mp (Finset.mem_filter.mp hp_mem).2
        have h1k_pos : 0 < 1 / k := one_div_pos.mpr (by linarith)
        have h2k : (2 : ℝ) / k = 2 * (1 / k) := by ring
        exact hle_y.trans_lt (Real.exp_lt_exp.mpr
          (Real.rpow_lt_rpow_of_exponent_lt hL_gt1 (by linarith)))
      · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < P_lo.card)
        have hpr₁ := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1
        have hpr₂ := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂).1
        have hpow₁ := hpr₁.factorization_pos_of_dvd hm_pos.ne'
          (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp₁).1)
        have hne_pow : p₁ ^ m.factorization p₁ ≠ p₂ ^ m.factorization p₂ := fun heq ↦ hne
          ((hpr₂.dvd_iff_eq hpr₁.ne_one).mp
            (hpr₁.dvd_of_dvd_pow (heq ▸ dvd_pow_self p₁ (by omega)))).symm
        obtain ⟨p₀, hp₀, hp₀_lt⟩ : ∃ p ∈ P_lo, ((p ^ m.factorization p : ℕ) : ℝ) < y := by
          rcases lt_or_eq_of_le (not_lt.mp (Finset.mem_filter.mp hp₁).2) with hlt1 | heq1
          · exact ⟨p₁, hp₁, hlt1⟩
          · rcases lt_or_eq_of_le (not_lt.mp (Finset.mem_filter.mp hp₂).2) with hlt2 | heq2
            · exact ⟨p₂, hp₂, hlt2⟩
            · exact False.elim (hne_pow (by exact_mod_cast heq1.trans heq2.symm))
        let R_b : ℝ := ∏ p ∈ P_lo.erase p₀, ((p ^ m.factorization p : ℕ) : ℝ)
        have hy_ge1 : 1 ≤ y := Real.one_le_exp (Real.rpow_nonneg hL_pos.le _)
        have hb_split : (b : ℝ) = ((p₀ ^ m.factorization p₀ : ℕ) : ℝ) * R_b := by
          dsimp only [b, R_b]
          rw [← Nat.cast_prod, ← Nat.cast_mul,
            Finset.mul_prod_erase P_lo (fun p ↦ p ^ m.factorization p) hp₀]
        have hR_pos : 0 < R_b := Finset.prod_pos fun p hp ↦ by
          exact_mod_cast pow_pos (Nat.prime_of_mem_primeFactors
            (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).1).pos (m.factorization p)
        have hR_le : R_b ≤ y ^ (P_lo.card - 1) := by
          calc R_b ≤ ∏ _p ∈ P_lo.erase p₀, y := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                fun p hp ↦ not_lt.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
            _ = y ^ (P_lo.card - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hp₀]
        have hb_lt_y : (b : ℝ) < y ^ P_lo.card := by
          calc (b : ℝ) = ((p₀ ^ m.factorization p₀ : ℕ) : ℝ) * R_b := hb_split
            _ < y * R_b := mul_lt_mul_of_pos_right hp₀_lt hR_pos
            _ ≤ y * y ^ (P_lo.card - 1) := mul_le_mul_of_nonneg_left hR_le (by positivity)
            _ = y ^ P_lo.card := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ P_lo.card)]
        have hcard_le : (P_lo.card : ℝ) ≤ L ^ ((1 : ℝ) / k) := by
          have h1 := Finset.card_le_card (Finset.filter_subset
            (fun p ↦ ¬ y < ((p ^ m.factorization p : ℕ) : ℝ)) m.primeFactors)
          have h2 : m.primeFactors.card ≤ ArithmeticFunction.cardDistinctFactors n := by
            rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
            exact Finset.card_le_card (Nat.primeFactors_mono ⟨q, by rw [mul_comm, hqm]⟩ hn_pos.ne')
          exact (Nat.cast_le.mpr (h1.trans h2)).trans (hω n hnA)
        have hy_pow_le : y ^ P_lo.card ≤ Real.exp (L ^ (1 - 1 / k)) := by
          rw [← Real.rpow_natCast y P_lo.card]
          calc y ^ (P_lo.card : ℝ) ≤ y ^ (L ^ ((1 : ℝ) / k)) :=
                Real.rpow_le_rpow_of_exponent_le hy_ge1 hcard_le
            _ = Real.exp (L ^ (1 - 2 / k) * L ^ ((1 : ℝ) / k)) := by
                dsimp only [y]; rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
            _ = Real.exp (L ^ (1 - 1 / k)) := by
                congr 1; rw [← Real.rpow_add hL_pos]; congr 1; ring
        exact hb_lt_y.trans_le hy_pow_le
  have hqd_gt : M * Real.exp (-(L ^ (1 - 1 / k))) < (q : ℝ) * (d : ℝ) := by
    have hn_eq : (n : ℝ) = (q : ℝ) * (d : ℝ) * (b : ℝ) := by
      exact_mod_cast (show n = q * d * b by rw [← hqm, ← hdb]; ring)
    have hmul := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hb_lt
      (mul_pos (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hd_pos))) (Real.exp_pos (-(L ^ (1 - 1 / k))))
    have heq_r : (q : ℝ) * (d : ℝ) * Real.exp (L ^ (1 - 1 / k)) *
        Real.exp (-(L ^ (1 - 1 / k))) = (q : ℝ) * (d : ℝ) := by
      rw [mul_assoc ((q : ℝ) * (d : ℝ)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hmul2 := mul_le_mul_of_nonneg_right (hn_eq ▸ hMn) (Real.exp_pos (-(L ^ (1 - 1 / k)))).le
    linarith
  exact ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, (Nat.le_of_dvd hm_pos ⟨b, hdb.symm⟩).trans
    ((Nat.div_le_self n q).trans hn_nat_le)⟩,
    (Nat.le_of_dvd hn_pos hqd_dvd).trans hn_nat_le, hqd_gt, hdpow, hqd_dvd, hqd_cop⟩

/-- Large coprime multiplier extraction: for sufficiently large $N$, $M \in [N^{1/2}, N]$,
$1 < k \le c \log\log N$, $A \subseteq [M, N]$ with $\omega(n) \le (\log N)^{1/k}$, and
$R(A; q) \ge (\log N)^{-1/2}$, there exists $d \ge 1$ with
$q d > M \exp(-(\log N)^{1 - 1/k})$, $\omega(d) \le \frac{5}{\log k} \log\log N$, and
$\sum_{n \in A_q,\, qd \mid n,\, (qd, n/(qd)) = 1} \frac{qd}{n} \ge C R(A; q) (\log N)^{-2/k}$. -/
theorem exists_coprime_multiplier_of_recSumAt_ge :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (M : ℝ) (k : ℝ) (A : Finset ℕ) (q : ℕ),
        (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
        1 < k → k ≤ c * Real.log (Real.log (N : ℝ)) →
        (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
        (∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          (Real.log (N : ℝ)) ^ ((1 : ℝ) / k)) →
        (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (recSumAt A q : ℝ) →
        ∃ d : ℕ, 0 < d ∧
          M * Real.exp (-((Real.log (N : ℝ)) ^ (1 - (1 : ℝ) / k))) < (q : ℝ) * (d : ℝ) ∧
          (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
            5 / Real.log k * Real.log (Real.log (N : ℝ)) ∧
          C * (recSumAt A q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
            ∑ n ∈ (exactDivSub A q).filter
                (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
              ((q * d : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀, hmert⟩ := exists_sum_primePow_inv_le
  let C₁ : ℝ := Real.exp (12 + max (C₀ + 1) 67)
  have hC₁_gt : 1 < C₁ := Real.one_lt_exp_iff.mpr (by positivity)
  have hlogC₁_pos : 0 < Real.log C₁ := Real.log_pos hC₁_gt
  let c : ℝ := 1 / (2 * Real.log C₁)
  let C : ℝ := 1 / (2 * C₁)
  refine ⟨c, C, by positivity, by positivity, ?_⟩
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop 4] with N hN hL4
  intro M k A q hM_lo hM_hi hk_gt hk_le hA_mem hA_ω hrecAt
  set L : ℝ := Real.log (N : ℝ)
  set LL : ℝ := Real.log L
  have hL_pos : 0 < L := by linarith
  have hrecAt_pos : 0 < (recSumAt A q : ℝ) := (Real.rpow_pos_of_pos hL_pos _).trans_le hrecAt
  have hq_pos : 0 < q := by
    by_contra hq0
    rw [show q = 0 by omega, recSumAt_zero, Rat.cast_zero] at hrecAt_pos; exact hrecAt_pos.false
  have h4 : (4 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact hsq ▸ Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hN) (by norm_num)
  have hM4 : (4 : ℝ) ≤ M := h4.trans hM_lo
  let y : ℝ := Real.exp (L ^ (1 - 2 / k))
  let Q_y : Finset ℕ := (Finset.Icc 1 N).filter
    (fun d ↦ ∀ p ∈ d.primeFactors, y < ((p ^ d.factorization p : ℕ) : ℝ))
  let D : Finset ℕ := Q_y.filter
    (fun d ↦ q * d ≤ N ∧ M * Real.exp (-(L ^ (1 - 1 / k))) < (q : ℝ) * (d : ℝ))
  let innerSum : ℕ → ℝ := fun d ↦
    ∑ n ∈ (exactDivSub A q).filter (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
      ((q * d : ℝ) / (n : ℝ))
  have hcover : exactDivSub A q ⊆ D.biUnion
      (fun d ↦ (exactDivSub A q).filter (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d)))) := by
    intro n hn
    obtain ⟨d, hdI, hqd_le, hqd_gt, hdpow, hqd_dvd, hqd_cop⟩ :=
      exists_coprime_split_of_mem_exactDivSub hN hM_lo hk_gt hA_mem hA_ω hq_pos hn
    exact Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨hdI, hdpow⟩, hqd_le, hqd_gt⟩,
      Finset.mem_filter.mpr ⟨hn, hqd_dvd, hqd_cop⟩⟩
  have hdecomp : (recSumAt A q : ℝ) ≤ ∑ d ∈ D, (1 / (d : ℝ)) * innerSum d := by
    rw [cast_recSumAt]
    have hle1 : (∑ n ∈ exactDivSub A q, (q : ℝ) / (n : ℝ)) ≤
        ∑ d ∈ D, ∑ n ∈ (exactDivSub A q).filter
          (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))), (q : ℝ) / (n : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans
        (sum_biUnion_le_of_nonneg D _ _ fun _ ↦ by positivity)
    refine hle1.trans_eq (Finset.sum_congr rfl fun d hd ↦ ?_)
    have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [innerSum]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by field_simp
  have htriv : ∀ d ∈ D, innerSum d ≤ 2 * L := fun d hd ↦ by
    have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
    let S_d := (exactDivSub A q).filter (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d)))
    have hinj : Set.InjOn (fun n ↦ n / (q * d)) (S_d : Set ℕ) := fun n₁ h₁ n₂ h₂ heq ↦ by
      dsimp only at heq
      rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp h₁).2.1,
        ← Nat.mul_div_cancel' (Finset.mem_filter.mp h₂).2.1, heq]
    have hsub_Icc : S_d.image (fun n ↦ n / (q * d)) ⊆ Finset.Icc 1 N := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨n, hnS, rfl⟩
      rcases Finset.mem_filter.mp hnS with ⟨hn_eq, hdvd, _⟩
      have hnA := exactDivSub_subset A q hn_eq
      have hn_pos : 0 < n := by exact_mod_cast (by linarith [(hA_mem n hnA).1, hM4] : (0 : ℝ) < n)
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) (Nat.mul_pos hq_pos hd_pos),
        (Nat.div_le_self n (q * d)).trans (by exact_mod_cast (hA_mem n hnA).2)⟩
    have hsum_eq : innerSum d = ∑ m ∈ S_d.image (fun n ↦ n / (q * d)), (1 / (m : ℝ)) := by
      rw [Finset.sum_image hinj]; refine Finset.sum_congr rfl fun n hnS ↦ ?_
      have hm_pos := (Finset.mem_Icc.mp (hsub_Icc (Finset.mem_image_of_mem _ hnS))).1
      have hn_cast : (n : ℝ) = (q : ℝ) * (d : ℝ) * ((n / (q * d) : ℕ) : ℝ) := by
        exact_mod_cast (show q * d * (n / (q * d)) = n from
          Nat.mul_div_cancel' (Finset.mem_filter.mp hnS).2.1).symm
      rw [hn_cast]; field_simp
    calc innerSum d = ∑ m ∈ S_d.image (fun n ↦ n / (q * d)), (1 / (m : ℝ)) := hsum_eq
      _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun _ _ _ ↦ by positivity
      _ = (recSum (Finset.Icc 1 N) : ℝ) := (cast_recSum _).symm
      _ ≤ L + 1 := cast_recSum_Icc_one_le N
      _ ≤ 2 * L := by linarith
  obtain ⟨hQy_one, hQy_pow⟩ := sum_Q_y_bounds hC₀ hmert hN hk_gt
  let ω₀ : ℝ := 5 / Real.log k * LL
  let D₀ := D.filter (fun d ↦ (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ ω₀)
  let D₁ := D.filter (fun d ↦ ¬ (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ ω₀)
  have hD₁_sum : ∑ d ∈ D₁, (1 / (d : ℝ)) * innerSum d ≤ (1 / 2 : ℝ) * (recSumAt A q : ℝ) := by
    have hlogk_pos : 0 < Real.log k := Real.log_pos hk_gt
    have hk_ω₀ : L ^ (5 : ℝ) ≤ k ^ ω₀ := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < k) ω₀, Real.rpow_def_of_pos hL_pos 5]
      dsimp only [ω₀, LL]
      rw [show Real.log k * (5 / Real.log k * Real.log L) = Real.log L * 5 by
        field_simp [hlogk_pos.ne']]
    have hinv_D₁ : ∑ d ∈ D₁, (1 / (d : ℝ)) ≤ L ^ (-(5 : ℝ)) * (C₁ ^ k * L ^ (2 : ℝ)) := by
      have h1 : L ^ (5 : ℝ) * ∑ d ∈ D₁, (1 / (d : ℝ)) ≤
          ∑ d ∈ Q_y, k ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun d hd ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) fun _ _ _ ↦ by positivity)
        have hpow_le : k ^ ω₀ ≤ k ^ (ArithmeticFunction.cardDistinctFactors d : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hk_gt.le (lt_of_not_ge (Finset.mem_filter.mp hd).2).le
        rw [Real.rpow_natCast] at hpow_le
        calc L ^ (5 : ℝ) * (1 / (d : ℝ))
            ≤ k ^ (ArithmeticFunction.cardDistinctFactors d) * (1 / (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (hk_ω₀.trans hpow_le) (by positivity)
          _ = k ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ) := by ring
      have hL5_pos : 0 < L ^ (5 : ℝ) := Real.rpow_pos_of_pos hL_pos _
      calc ∑ d ∈ D₁, (1 / (d : ℝ))
          ≤ (∑ d ∈ Q_y, k ^ (ArithmeticFunction.cardDistinctFactors d) / (d : ℝ)) / L ^ (5 : ℝ) :=
            (le_div_iff₀' hL5_pos).mpr h1
        _ ≤ (C₁ ^ k * L ^ (2 : ℝ)) / L ^ (5 : ℝ) := div_le_div_of_nonneg_right hQy_pow hL5_pos.le
        _ = L ^ (-(5 : ℝ)) * (C₁ ^ k * L ^ (2 : ℝ)) := by rw [Real.rpow_neg hL_pos.le]; ring
    have hC₁_k : C₁ ^ k ≤ L ^ ((1 : ℝ) / 2) := by
      rw [Real.rpow_def_of_pos (by linarith : 0 < C₁), Real.rpow_def_of_pos hL_pos]
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_right hk_le hlogC₁_pos.le
      have heq1 : c * LL * Real.log C₁ = (1 / 2 : ℝ) * LL := by
        dsimp only [c]; field_simp [hlogC₁_pos.ne']
      linarith
    have hD₁_le : ∑ d ∈ D₁, (1 / (d : ℝ)) * innerSum d ≤ (∑ d ∈ D₁, (1 / (d : ℝ))) * (2 * L) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun d hd ↦
        mul_le_mul_of_nonneg_left (htriv d ((Finset.filter_subset _ _) hd)) (by positivity)
    have hpow_comb : L ^ (-(5 : ℝ)) * (L ^ ((1 : ℝ) / 2) * L ^ (2 : ℝ)) * (2 * L) =
        (2 / L) * L ^ (-(1 : ℝ) / 2) := by
      calc L ^ (-(5 : ℝ)) * (L ^ ((1 : ℝ) / 2) * L ^ (2 : ℝ)) * (2 * L)
          = 2 * (L ^ (-(5 : ℝ)) * L ^ ((1 : ℝ) / 2) * L ^ (2 : ℝ) * L ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 2 * L ^ (-(3 : ℝ) / 2) := by
            rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
            congr 2; norm_num
        _ = 2 * (L ^ (-(1 : ℝ)) * L ^ (-(1 : ℝ) / 2)) := by
            rw [← Real.rpow_add hL_pos]; congr 2; norm_num
        _ = (2 / L) * L ^ (-(1 : ℝ) / 2) := by rw [Real.rpow_neg_one, div_eq_mul_inv]; ring
    have h2L : 2 / L ≤ 1 / 2 := (div_le_iff₀ hL_pos).mpr (by linarith)
    calc ∑ d ∈ D₁, (1 / (d : ℝ)) * innerSum d
        ≤ (L ^ (-(5 : ℝ)) * (C₁ ^ k * L ^ (2 : ℝ))) * (2 * L) :=
          hD₁_le.trans (mul_le_mul_of_nonneg_right hinv_D₁ (by linarith))
      _ ≤ (L ^ (-(5 : ℝ)) * (L ^ ((1 : ℝ) / 2) * L ^ (2 : ℝ))) * (2 * L) := by gcongr
      _ = (2 / L) * L ^ (-(1 : ℝ) / 2) := hpow_comb
      _ ≤ (1 / 2 : ℝ) * L ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hL_pos.le _)
      _ ≤ (1 / 2 : ℝ) * (recSumAt A q : ℝ) := mul_le_mul_of_nonneg_left hrecAt (by norm_num)
  have hD₀_ge : (1 / 2 : ℝ) * (recSumAt A q : ℝ) ≤ ∑ d ∈ D₀, (1 / (d : ℝ)) * innerSum d := by
    rw [← Finset.filter_union_filter_not_eq (p := fun d ↦
      (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤ ω₀) D,
      Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1)] at hdecomp
    linarith
  by_contra hnone; push Not at hnone
  have hD₀_ne : D₀.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hD₀_ge; linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hD₀_ne fun d hd ↦ by
    have hdD := Finset.filter_subset _ _ hd
    have hd_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdD).1).1).1
    exact mul_lt_mul_of_pos_left
      (hnone d hd_pos (Finset.mem_filter.mp hdD).2.2 (Finset.mem_filter.mp hd).2)
      (one_div_pos.mpr (Nat.cast_pos.mpr hd_pos))
  have hsum_D₀_le : ∑ d ∈ D₀, (1 / (d : ℝ)) ≤ C₁ * L ^ ((2 : ℝ) / k) :=
    (Finset.sum_le_sum_of_subset_of_nonneg
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      fun _ _ _ ↦ by positivity).trans hQy_one
  have hrhs_le : ∑ d ∈ D₀, (1 / (d : ℝ)) * (C * (recSumAt A q : ℝ) / L ^ ((2 : ℝ) / k)) ≤
      (1 / 2 : ℝ) * (recSumAt A q : ℝ) := by
    rw [← Finset.sum_mul]
    have hL2k_pos : 0 < L ^ ((2 : ℝ) / k) := Real.rpow_pos_of_pos hL_pos _
    calc (∑ d ∈ D₀, (1 / (d : ℝ))) * (C * (recSumAt A q : ℝ) / L ^ ((2 : ℝ) / k))
        ≤ (C₁ * L ^ ((2 : ℝ) / k)) * (C * (recSumAt A q : ℝ) / L ^ ((2 : ℝ) / k)) :=
          mul_le_mul_of_nonneg_right hsum_D₀_le (by positivity)
      _ = (1 / 2 : ℝ) * (recSumAt A q : ℝ) := by
          dsimp only [C]; field_simp [hC₁_gt.ne', hL2k_pos.ne']
  linarith

/-- Cleared-denominator large coprime multiplier extraction for all $1 \le k \le c \log\log N$:
replacing $\omega(d) \le \frac{5}{\log k}\log\log N$ by $(\log k) \omega(d) \le 5 \log\log N$ avoids
totalized division by $\log 1 = 0$ at $k = 1$ and holds across the full closed range $1 \le k$. -/
theorem exists_coprime_multiplier_of_recSumAt_ge_one_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (M : ℝ) (k : ℝ) (A : Finset ℕ) (q : ℕ),
        (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
        1 ≤ k → k ≤ c * Real.log (Real.log (N : ℝ)) →
        (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
        (∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          (Real.log (N : ℝ)) ^ ((1 : ℝ) / k)) →
        (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (recSumAt A q : ℝ) →
        ∃ d : ℕ, 0 < d ∧
          M * Real.exp (-((Real.log (N : ℝ)) ^ (1 - (1 : ℝ) / k))) < (q : ℝ) * (d : ℝ) ∧
          Real.log k * (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
            5 * Real.log (Real.log (N : ℝ)) ∧
          C * (recSumAt A q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
            ∑ n ∈ (exactDivSub A q).filter
                (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
              ((q * d : ℝ) / (n : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hev⟩ := exists_coprime_multiplier_of_recSumAt_ge
  let C : ℝ := min C₀ (1 / 2)
  have hC_pos : 0 < C := lt_min hC₀ (by norm_num)
  refine ⟨c₀, C, hc₀, hC_pos, ?_⟩
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, eventually_ge_atTop 16, hlog_tend.eventually_ge_atTop 4] with N hspec hN hL4
  intro M k A q hM_lo hM_hi hk_ge1 hk_le hA_mem hA_ω hrecAt
  rcases eq_or_lt_of_le hk_ge1 with rfl | hk_gt
  · set L : ℝ := Real.log (N : ℝ)
    have hL_pos : 0 < L := by linarith
    have hrecAt_pos : 0 < (recSumAt A q : ℝ) := (Real.rpow_pos_of_pos hL_pos _).trans_le hrecAt
    have hAq_ne : (exactDivSub A q).Nonempty := by
      by_contra hemp
      rw [cast_recSumAt, Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hrecAt_pos
      exact hrecAt_pos.false
    have hq_pos : 0 < q := by
      by_contra hq0
      rw [show q = 0 by omega, recSumAt_zero, Rat.cast_zero] at hrecAt_pos; exact hrecAt_pos.false
    obtain ⟨n₀, hn₀⟩ := hAq_ne
    rcases mem_exactDivSub.mp hn₀ with ⟨hn₀A, hq_dvd, _⟩
    have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hM_lo
    have hn₀_ge : M ≤ (n₀ : ℝ) := (hA_mem n₀ hn₀A).1
    have hn₀_pos : 0 < n₀ := by exact_mod_cast hM_pos.trans_le hn₀_ge
    set d : ℕ := n₀ / q
    have hqd_eq : q * d = n₀ := Nat.mul_div_cancel' hq_dvd
    have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hn₀_pos hq_dvd) hq_pos
    have hqd_gt : M * Real.exp (-(L ^ (1 - (1 : ℝ) / 1))) < (q : ℝ) * (d : ℝ) := by
      rw [div_one, sub_self, Real.rpow_zero, show (q : ℝ) * (d : ℝ) = (n₀ : ℝ) by
        exact_mod_cast hqd_eq]
      have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith
    have hω_le : Real.log 1 * (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
        5 * Real.log L := by
      rw [Real.log_one, zero_mul]
      exact mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    have hrecAt_le : (recSumAt A q : ℝ) ≤ 2 * L := by
      have hinj : Set.InjOn (· / q) (exactDivSub A q : Set ℕ) := fun n₁ h₁ n₂ h₂ heq ↦ by
        dsimp only at heq
        rw [← Nat.mul_div_cancel' (mem_exactDivSub.mp h₁).2.1,
          ← Nat.mul_div_cancel' (mem_exactDivSub.mp h₂).2.1, heq]
      have himg_sub : (exactDivSub A q).image (· / q) ⊆ Finset.Icc 1 N := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
        rcases mem_exactDivSub.mp hn with ⟨hnA, hdvd, _⟩
        have hn_pos : 0 < n := by exact_mod_cast hM_pos.trans_le (hA_mem n hnA).1
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hq_pos,
          (Nat.div_le_self n q).trans (by exact_mod_cast (hA_mem n hnA).2)⟩
      have hsum_eq : (recSumAt A q : ℝ) =
          ∑ m ∈ (exactDivSub A q).image (· / q), (1 / (m : ℝ)) := by
        rw [cast_recSumAt, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hmul : (q : ℝ) * ((n / q : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' (mem_exactDivSub.mp hn).2.1
        rw [← hmul]; field_simp [show (q : ℝ) ≠ 0 by positivity]
      calc (recSumAt A q : ℝ)
          = ∑ m ∈ (exactDivSub A q).image (· / q), (1 / (m : ℝ)) := hsum_eq
        _ ≤ ∑ m ∈ Finset.Icc 1 N, (1 / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ ↦ by positivity
        _ = (recSum (Finset.Icc 1 N) : ℝ) := (cast_recSum _).symm
        _ ≤ L + 1 := cast_recSum_Icc_one_le N
        _ ≤ 2 * L := by linarith
    have hlhs_le : C * (recSumAt A q : ℝ) / L ^ ((2 : ℝ) / 1) ≤ 1 := by
      have hC_half : C ≤ 1 / 2 := min_le_right _ _
      rw [div_one, Real.rpow_ofNat]
      calc C * (recSumAt A q : ℝ) / L ^ 2
          ≤ ((1 / 2 : ℝ) * (2 * L)) / L ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul hC_half hrecAt_le hrecAt_pos.le (by norm_num))
              (sq_nonneg L)
        _ = 1 / L := by field_simp [hL_pos.ne']
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) hL_pos.le
    have hrhs_ge : (1 : ℝ) ≤ ∑ n ∈ (exactDivSub A q).filter
        (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))), ((q * d : ℝ) / (n : ℝ)) := by
      have hn₀_mem : n₀ ∈ (exactDivSub A q).filter
          (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))) := by
        rw [Finset.mem_filter, hqd_eq, Nat.div_self hn₀_pos]
        exact ⟨hn₀, dvd_rfl, Nat.coprime_one_right n₀⟩
      have h1 : (1 : ℝ) = (q * d : ℝ) / (n₀ : ℝ) := by
        have hcast : ((q * d : ℕ) : ℝ) = (n₀ : ℝ) := by exact_mod_cast hqd_eq
        push_cast at hcast; rw [hcast, div_self (Nat.cast_ne_zero.mpr hn₀_pos.ne')]
      have hsingle := Finset.single_le_sum (f := fun n : ℕ ↦ ((q * d : ℝ) / (n : ℝ)))
        (fun _ _ ↦ by positivity) hn₀_mem
      exact h1.trans_le hsingle
    exact ⟨d, hd_pos, hqd_gt, hω_le, hlhs_le.trans hrhs_ge⟩
  · obtain ⟨d, hd_pos, hqd_gt, hω, hsum⟩ :=
      hspec M k A q hM_lo hM_hi hk_gt hk_le hA_mem hA_ω hrecAt
    have hlogk_pos : 0 < Real.log k := Real.log_pos hk_gt
    have hω_mul : Real.log k * (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
        5 * Real.log (Real.log (N : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hω hlogk_pos.le
      have h2 : Real.log k * (5 / Real.log k * Real.log (Real.log (N : ℝ))) =
          5 * Real.log (Real.log (N : ℝ)) := by field_simp [hlogk_pos.ne']
      linarith
    have hC_le : C ≤ C₀ := min_le_left _ _
    have hsum' : C * (recSumAt A q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
        C₀ * (recSumAt A q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_le (by exact_mod_cast recSumAt_nonneg A q)) (by positivity)
    exact ⟨d, hd_pos, hqd_gt, hω_mul, hsum'.trans hsum⟩

/-- Sharpness of $1 < k$ in the coprime multiplier lemma: permitting $k = 1$ makes the statement
false under all paper assumptions (including $q \in \mathcal{Q}_A$), because $\log 1 = 0$ forces
$\frac{5}{\log k}\log\log N = 0$ and hence $d = 1$. -/
theorem not_exists_coprime_multiplier_at_k_eq_one :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      ∀ (M : ℝ) (k : ℝ) (A : Finset ℕ) (q : ℕ),
        (N : ℝ) ^ ((1 : ℝ) / 2) ≤ M → M ≤ (N : ℝ) →
        1 ≤ k → k ≤ c * Real.log (Real.log (N : ℝ)) →
        (∀ n ∈ A, M ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ)) →
        (∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          (Real.log (N : ℝ)) ^ ((1 : ℝ) / k)) →
        q ∈ primePowersIn A →
        (Real.log (N : ℝ)) ^ (-(1 : ℝ) / 2) ≤ (recSumAt A q : ℝ) →
        ∃ d : ℕ, 0 < d ∧
          M * Real.exp (-((Real.log (N : ℝ)) ^ (1 - (1 : ℝ) / k))) < (q : ℝ) * (d : ℝ) ∧
          (ArithmeticFunction.cardDistinctFactors d : ℝ) ≤
            5 / Real.log k * Real.log (Real.log (N : ℝ)) ∧
          C * (recSumAt A q : ℝ) / (Real.log (N : ℝ)) ^ ((2 : ℝ) / k) ≤
            ∑ n ∈ (exactDivSub A q).filter
                (fun n ↦ q * d ∣ n ∧ (q * d).Coprime (n / (q * d))),
              ((q * d : ℝ) / (n : ℝ)) := by
  classical
  rintro ⟨c, _, hc, _, hev⟩
  obtain ⟨C₀, _, hmert⟩ := exists_sum_primePow_inv_le
  let K : ℝ := max 100 ((40 + 20 * C₀ + 2) ^ 2)
  have hlog_tend : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll_tend : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_tend
  obtain ⟨N, ⟨⟨hspec, hN100⟩, hNK, hNc⟩⟩ := ((hev.and (eventually_ge_atTop 100)).and
    ((hlog_tend.eventually_ge_atTop K).and
      ((hll_tend.const_mul_atTop hc).eventually_ge_atTop 1))).exists
  let L : ℝ := Real.log (N : ℝ)
  let A : Finset ℕ := (Finset.Icc ((N + 1) / 2) N).filter
    (fun n ↦ n % 4 = 2 ∧ (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ L)
  have hM_lo : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / 2 := by
    have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 4 ≤ N)
    have hpow := Real.sqrt_le_iff.mpr ⟨by positivity, (by nlinarith : (N : ℝ) ≤ ((N : ℝ) / 2) ^ 2)⟩
    rwa [Real.sqrt_eq_rpow] at hpow
  have hA_mem : ∀ n ∈ A, (N : ℝ) / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ (N : ℝ) := fun n hn ↦ by
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1 with ⟨_, h2⟩
    exact ⟨by linarith [show (N : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast (by omega : N ≤ 2 * n)],
      by exact_mod_cast h2⟩
  have hA_ω : ∀ n ∈ A, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤ L ^ ((1 : ℝ) / 1) :=
    fun n hn ↦ by rw [div_one, Real.rpow_one]; exact (Finset.mem_filter.mp hn).2.2
  have hA_card : (N : ℝ) / 20 ≤ (A.card : ℝ) := by
    let S_even := (Finset.Icc ((N + 1) / 2) N).filter (fun n ↦ n % 4 = 2)
    let S_bad := (Finset.Icc 1 N).filter
      (fun n ↦ L < (ArithmeticFunction.cardDistinctFactors n : ℝ))
    have hS_even_card : N ≤ 10 * S_even.card := by
      let J := Finset.Icc (N / 8 + 1) (N / 4 - 1)
      have hinj : Set.InjOn (fun j ↦ 4 * j + 2) (J : Set ℕ) := fun j₁ _ j₂ _ heq ↦ by
        dsimp only at heq; omega
      have hsub : J.image (fun j ↦ 4 * j + 2) ⊆ S_even := fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩; rcases Finset.mem_Icc.mp hj with ⟨_, _⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hJ : N ≤ 10 * J.card := by rw [Nat.card_Icc]; omega
      have hle := Finset.card_image_of_injOn hinj ▸ Finset.card_le_card hsub; omega
    have hsum_ω : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
        (N : ℝ) * (Real.log L + C₀) := by
      have hswap : ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) =
          ∑ p ∈ Nat.primesLE N, (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) := by
        calc ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ)
            = ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ Nat.primesLE N, if p ∣ n then (1 : ℝ) else 0 :=
              Finset.sum_congr rfl fun n hn ↦ by
                rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
                rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
                  ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
                congr 2; ext p
                simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
                exact ⟨fun ⟨hp, hd, _⟩ ↦ ⟨⟨(Nat.le_of_dvd hn1 hd).trans hnN, hp⟩, hd⟩,
                  fun ⟨⟨_, hp⟩, hd⟩ ↦ ⟨hp, hd, by omega⟩⟩
          _ = ∑ p ∈ Nat.primesLE N, ∑ n ∈ Finset.Icc 1 N, if p ∣ n then (1 : ℝ) else 0 :=
              Finset.sum_comm
          _ = ∑ p ∈ Nat.primesLE N, (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) :=
              Finset.sum_congr rfl fun p _ ↦ by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hswap]
      have hcard_p : ∀ p ∈ Nat.primesLE N,
          (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ) ≤ (N : ℝ) / (p : ℝ) := fun p hp ↦ by
        have hsub : (Finset.Icc 1 N).filter (p ∣ ·) ⊆ (Finset.Icc 1 (N / p)).image (p * ·) :=
          fun n hn ↦ by
            rcases Finset.mem_filter.mp hn with ⟨hnI, k, rfl⟩
            rcases Finset.mem_Icc.mp hnI with ⟨hk1, hkN⟩
            have hk_pos : 1 ≤ k := by rcases eq_or_ne k 0 with rfl | _ <;> [simp at hk1; omega]
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos,
              (Nat.le_div_iff_mul_le (Nat.mem_primesLE.mp hp).2.pos).mpr
                (mul_comm k p ▸ hkN)⟩, rfl⟩
        exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans
          (Finset.card_image_le.trans (by simp)))).trans Nat.cast_div_le
      calc ∑ p ∈ Nat.primesLE N, (((Finset.Icc 1 N).filter (p ∣ ·)).card : ℝ)
          ≤ ∑ p ∈ Nat.primesLE N, (N : ℝ) / (p : ℝ) := Finset.sum_le_sum hcard_p
        _ = (N : ℝ) * ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
        _ ≤ (N : ℝ) * (Real.log L + C₀) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_subset_primePowersLE N)
              fun _ _ _ ↦ by positivity).trans (hmert N (by omega))) (Nat.cast_nonneg N)
    have hL_ge_sq : (40 + 20 * C₀ + 2) ^ 2 ≤ L := (le_max_right _ _).trans hNK
    have hS_bad_le : (S_bad.card : ℝ) ≤ (N : ℝ) / 20 := by
      have h1 : (S_bad.card : ℝ) * L ≤
          ∑ n ∈ S_bad, (ArithmeticFunction.cardDistinctFactors n : ℝ) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun n hn ↦ (Finset.mem_filter.mp hn).2.le
      have h2 : ∑ n ∈ S_bad, (ArithmeticFunction.cardDistinctFactors n : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardDistinctFactors n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
      have hll_le : Real.log L + C₀ ≤ L / 20 := by
        let u := Real.sqrt L
        have hC₀_pos : 0 < C₀ := by
          have := hmert 2 le_rfl
          have h2p : ∑ q ∈ Nat.primePowersLE 2, (1 / (q : ℝ)) = 1 / 2 := by
            rw [show Nat.primePowersLE 2 = {2} by
              ext q; simp only [Nat.mem_primePowersLE, Finset.mem_singleton]
              exact ⟨fun ⟨h1, h2⟩ ↦ by have := h2.two_le; omega,
                fun h ↦ by subst h; exact ⟨le_rfl, Nat.prime_two.isPrimePow⟩⟩,
              Finset.sum_singleton]; norm_num
          linarith [Real.log_neg (Real.log_pos one_lt_two) (by linarith [Real.log_two_lt_d9])]
        have hu := Real.le_sqrt_of_sq_le (by simpa [sq] using hL_ge_sq)
        have hsq : u ^ 2 = L := Real.sq_sqrt (by linarith [(le_max_left _ _).trans hNK])
        have hlog_eq : Real.log L = 2 * Real.log u := by
          conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
        have hlog_u := (Real.log_le_sub_one_of_pos (by linarith : 0 < u)).trans
          (by linarith : u - 1 ≤ u)
        nlinarith
      exact le_of_mul_le_mul_right ((h1.trans (h2.trans hsum_ω)).trans
        ((mul_le_mul_of_nonneg_left hll_le (Nat.cast_nonneg N)).trans_eq (by ring)))
        (by linarith [(le_max_left _ _).trans hNK])
    have hsub_A : S_even \ S_bad ⊆ A := fun n hn ↦ by
      rcases Finset.mem_sdiff.mp hn with ⟨hne, hnb⟩
      rcases Finset.mem_filter.mp hne with ⟨hnI, hmod⟩; rcases Finset.mem_Icc.mp hnI with ⟨_, h2⟩
      exact Finset.mem_filter.mpr ⟨hnI, hmod, by
        by_contra hgt
        exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, not_le.mp hgt⟩)⟩
    have hcard_le_nat : S_even.card ≤ A.card + S_bad.card := by
      have h1 := Finset.card_sdiff_add_card_inter S_even S_bad
      have h2 := Finset.card_le_card hsub_A
      have h3 := Finset.card_le_card (Finset.inter_subset_right : S_even ∩ S_bad ⊆ S_bad)
      omega
    linarith [show (N : ℝ) / 10 ≤ (S_even.card : ℝ) by
        linarith [show (N : ℝ) ≤ 10 * (S_even.card : ℝ) by exact_mod_cast hS_even_card],
      show (S_even.card : ℝ) ≤ (A.card : ℝ) + (S_bad.card : ℝ) by exact_mod_cast hcard_le_nat]
  have hex_A : exactDivSub A 2 = A := by
    ext n; rw [mem_exactDivSub]
    refine ⟨fun ⟨hn, _, _⟩ ↦ hn, fun hn ↦ ?_⟩
    have hmod : n % 4 = 2 := (Finset.mem_filter.mp hn).2.1
    exact ⟨hn, ⟨n / 2, by omega⟩, Nat.prime_two.coprime_iff_not_dvd.mpr fun _ ↦ by omega⟩
  have h2_pp : 2 ∈ primePowersIn A := by
    rw [mem_primePowersIn]; refine ⟨Nat.prime_two.isPrimePow, ?_⟩; rw [hex_A]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero] at hA_card
    linarith [show (100 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN100]
  have hrecAt_2 : L ^ (-(1 : ℝ) / 2) ≤ (recSumAt A 2 : ℝ) := by
    have hL_ge100 : 100 ≤ L := (le_max_left _ _).trans hNK
    have hL_sqrt : 10 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith : (10 : ℝ) ^ 2 ≤ L)
    have hpow_le : L ^ (-(1 : ℝ) / 2) ≤ 1 / 10 := by
      rw [neg_div, Real.rpow_neg (by linarith), ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (by norm_num) hL_sqrt
    have hsum_ge : 1 / 10 ≤ (recSumAt A 2 : ℝ) := by
      rw [cast_recSumAt, hex_A]
      calc (1 / 10 : ℝ) = ((N : ℝ) / 20) * ((2 : ℝ) / (N : ℝ)) := by
            field_simp [show (N : ℝ) ≠ 0 by positivity]; norm_num
        _ ≤ (A.card : ℝ) * ((2 : ℝ) / (N : ℝ)) := mul_le_mul_of_nonneg_right hA_card (by positivity)
        _ = ∑ _n ∈ A, ((2 : ℝ) / (N : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ n ∈ A, ((2 : ℕ) : ℝ) / (n : ℝ) := by
            simpa using Finset.sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left zero_le_two
              (by linarith [(hA_mem n hn).1, (show (0 : ℝ) < (N : ℝ) / 2 by positivity)])
              (hA_mem n hn).2
    exact hpow_le.trans hsum_ge
  obtain ⟨d, hd_pos, hqd_gt, hω_d, _⟩ :=
    hspec ((N : ℝ) / 2) 1 A 2 hM_lo (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
      le_rfl hNc hA_mem hA_ω h2_pp hrecAt_2
  have hd_one : d = 1 := by
    rw [Real.log_one, div_zero, zero_mul] at hω_d
    have hω0 : ArithmeticFunction.cardDistinctFactors d = 0 := by
      by_contra hne
      linarith [show (1 : ℝ) ≤ (ArithmeticFunction.cardDistinctFactors d : ℝ) by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne]
    rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, Finset.card_eq_zero] at hω0
    have hprod := Nat.prod_primeFactors_pow_factorization hd_pos.ne'
    rw [hω0, Finset.prod_empty] at hprod; exact hprod
  subst hd_one
  rw [show L ^ (1 - (1 : ℝ) / 1) = 1 by norm_num, Nat.cast_one, mul_one] at hqd_gt
  have hmul_gt : 2 * Real.exp 1 < (N : ℝ) / 2 := by
    have : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN100
    linarith [Real.exp_one_lt_d9]
  have hfinal := mul_lt_mul_of_pos_right hmul_gt (Real.exp_pos (-1))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hfinal
  linarith

end CoprimeMultiplier

end Papers.arxiv_2112_03726
