module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John J. F. Fournier, Dean Vrecko, "Minimal
   Fourier majorants in $L^p$", arXiv:2112.13799, https://arxiv.org/abs/2112.13799. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13799.DualNormInequality

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Uniqueness

/-!
# Fourier Support Growth, Non-Minimal Trigonometric Polynomials, and Exact Minorant Supports

Formalizes the support-growth analysis and non-minimality examples in Section 5 of John J. F.
Fournier and Dean Vrecko, *"Minimal Fourier majorants in $L^p$"* (`arXiv:2112.13799`, 2021-12-24):

* `card_support_conjPowFactor_le_one`: $1$-term and zero trigonometric polynomials do not expand
  their Fourier support under `conjPowFactor j`.
* `card_support_conjPowFactor_strict_growth`: for a trigonometric polynomial $G$ with
  $\hat G \ge 0$ and $\#(\mathrm{supp}\hat G) \ge 2$, the supports $S_k$ of
  $(\overline G)^{k-1} G^k$ satisfy $S_k \subseteq S_{k+1}$, $\#S_{k+1} \ge \#S_k + 2$, and
  $\#S_j \ge 4$ for $j > 1$ (L3378–3421).
* `not_exists_minimalMajorant_of_card_support_eq_two_or_three`,
  `exists_twoTermTrigPoly_not_minimalMajorant`, `exists_threeTermTrigPoly_not_minimalMajorant`:
  any trigonometric polynomial with $\hat F \ge 0$ and exactly $2$ or $3$ nonzero Fourier
  coefficients fails to be a minimal $L^p$ majorant of any $f \in L^p$ (L3422–3425).
* `strict_ssubset_support_of_isExactMajorant`: exact minorants $f$ of $(\overline G)^{j-1}G^j$
  with $\#(\mathrm{supp}\hat G) \ge 2$ satisfy
  $\mathrm{supp}\hat G \subsetneq \mathrm{supp}\hat f$, so $G$ cannot be a multiple
  of the exact majorant $E_f$ (L3440–3460).

## Source correspondence

* Section 5 (L3330–3460)

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped ENNReal Topology ComplexConjugate

namespace Papers.arxiv_2112_13799

section SupportGrowthAndNonMinimal

variable {T : ℝ} [Fact (0 < T)]

private lemma trigPoly_single_coeff_eq {g : AddCircle T → ℂ} (hg : IsTrigPoly g) (n₀ : ℤ)
    (hsub : ∀ n : ℤ, fourierCoeff g n ≠ 0 → n = n₀) :
    g = fun x ↦ fourierCoeff g n₀ * fourier n₀ x := by
  have hg_sum : g = AddCircle.trigExpSum {n₀} (fourierCoeff g) := by
    rcases hg with ⟨S, c, rfl⟩
    have hcoeff : ∀ n : ℤ,
        fourierCoeff (AddCircle.trigExpSum (T := T) S c) n =
          fourierCoeff (AddCircle.trigExpSum (T := T) {n₀}
            (fourierCoeff (AddCircle.trigExpSum (T := T) S c))) n := fun n ↦ by
      nth_rw 2 [AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hn
      · rfl
      · by_contra hne
        exact hn (Finset.mem_singleton.mpr (hsub n hne))
    have hae := (AddCircle.integrable_trigExpSum (T := T) S c).ae_eq_of_forall_fourierCoeff_eq
      (AddCircle.integrable_trigExpSum {n₀} _) hcoeff
    exact Measure.eq_of_ae_eq hae (AddCircle.continuous_trigExpSum S c)
      (AddCircle.continuous_trigExpSum {n₀} _)
  rw [hg_sum]
  ext x
  simp [AddCircle.trigExpSum_apply]

/-- If a trigonometric polynomial `g` has at most `1` nonzero Fourier coefficient, then
`conjPowFactor j g` also has at most `1` nonzero Fourier coefficient (L3369–3377). -/
theorem card_support_conjPowFactor_le_one (j : ℕ) {g : AddCircle T → ℂ}
    (hg : IsTrigPoly g) (h1 : hg.finite_support_fourierCoeff.toFinset.card ≤ 1) :
    (isTrigPoly_conjPowFactor j hg).finite_support_fourierCoeff.toFinset.card ≤ 1 := by
  rcases eq_or_ne j 0 with rfl | hj
  · have h1_eq : conjPowFactor 0 g = AddCircle.trigExpSum (T := T) {0} (fun _ ↦ 1) := by
      ext x; simp [conjPowFactor_apply, AddCircle.trigExpSum_apply]
    have hsub0 : (isTrigPoly_conjPowFactor 0 hg).finite_support_fourierCoeff.toFinset ⊆ {0} := by
      intro n hn
      have hne : fourierCoeff (conjPowFactor 0 g) n ≠ 0 := (Set.Finite.mem_toFinset _).mp hn
      rw [Finset.mem_singleton]
      by_contra hnn
      rw [h1_eq, AddCircle.fourierCoeff_trigExpSum] at hne
      simp [hnn] at hne
    exact (Finset.card_le_card hsub0).trans (by rw [Finset.card_singleton])
  let S := hg.finite_support_fourierCoeff.toFinset
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h0 | h1'
  · have hzero : g = 0 := by
      have hae := hg.integrable.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
        by_contra hne
        have hn : n ∈ S := (Set.Finite.mem_toFinset _).mpr hne
        have hS0 : S = ∅ := Finset.card_eq_zero.mp h0
        rw [hS0] at hn
        simp at hn
      exact Measure.eq_of_ae_eq hae hg.continuous continuous_zero
    have hF0 : conjPowFactor j g = 0 := by
      ext x
      simp [hzero, conjPowFactor_apply, hj]
    have hfin : (isTrigPoly_conjPowFactor j hg).finite_support_fourierCoeff.toFinset = ∅ := by
      ext n
      simp [hF0, fourierCoeff]
    rw [hfin]; simp
  · obtain ⟨n₀, hS⟩ := Finset.card_eq_one.mp h1'
    have hsub : ∀ n : ℤ, fourierCoeff g n ≠ 0 → n = n₀ := fun n hn ↦ by
      have hm : n ∈ hg.finite_support_fourierCoeff.toFinset := (Set.Finite.mem_toFinset _).mpr hn
      rw [hS] at hm
      exact Finset.mem_singleton.mp hm
    have hg_eq := trigPoly_single_coeff_eq hg n₀ hsub
    let a : ℂ := fourierCoeff g n₀
    have hF_eq : conjPowFactor j g =
        fun x ↦ ((starRingEnd ℂ a) ^ (j - 1) * a ^ j) * fourier n₀ x := by
      ext x
      rw [conjPowFactor_apply, hg_eq]
      dsimp only
      rw [map_mul, mul_pow, mul_pow, ← fourier_neg]
      have hpow_mul : (fourier (-n₀) x) ^ (j - 1) * (fourier n₀ x) ^ j = fourier n₀ x := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, ← mul_pow,
          show fourier (-n₀) x * fourier n₀ x = 1 by
            rw [← fourier_add, neg_add_cancel, fourier_zero],
          one_pow, one_mul]
      calc (starRingEnd ℂ a) ^ (j - 1) * (fourier (-n₀) x : ℂ) ^ (j - 1) *
              (a ^ j * (fourier n₀ x : ℂ) ^ j)
          = ((starRingEnd ℂ a) ^ (j - 1) * a ^ j) *
              ((fourier (-n₀) x) ^ (j - 1) * (fourier n₀ x) ^ j) := by ring
        _ = ((starRingEnd ℂ a) ^ (j - 1) * a ^ j) * fourier n₀ x := by rw [hpow_mul]
    have hsub_F : (isTrigPoly_conjPowFactor j hg).finite_support_fourierCoeff.toFinset ⊆ {n₀} := by
      intro n hn
      have hne : fourierCoeff (conjPowFactor j g) n ≠ 0 :=
        (Set.Finite.mem_toFinset _).mp hn
      rw [Finset.mem_singleton]
      by_contra hnn
      have hF_trig : conjPowFactor j g =
          AddCircle.trigExpSum {n₀} (fun _ ↦ (starRingEnd ℂ a) ^ (j - 1) * a ^ j) := by
        rw [hF_eq]; ext x; simp [AddCircle.trigExpSum_apply]
      rw [hF_trig, AddCircle.fourierCoeff_trigExpSum] at hne
      simp [hnn] at hne
    exact (Finset.card_le_card hsub_F).trans (by rw [Finset.card_singleton])

omit [Fact (0 < T)] in
private lemma prod_fourier_eq {m : ℕ} (a : Fin m → ℤ) (x : AddCircle T) :
    (∏ i, (fourier (a i) x : ℂ)) = fourier (∑ i, a i) x := by
  induction m with
  | zero => simp
  | succ r ih => rw [Fin.prod_univ_succ, Fin.sum_univ_succ, fourier_add, ih]

private lemma fourierCoeff_conjPowFactor_trigExpSum_eq (k : ℕ) (S : Finset ℤ) (d : ℤ → ℂ)
    (n : ℤ) :
    fourierCoeff (conjPowFactor k (AddCircle.trigExpSum (T := T) S d)) n =
      ∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ (Fintype.piFinset fun _ : Fin (k - 1) ↦ S)
        with (∑ i, p.1 i) - (∑ l, p.2 l) = n,
        (∏ i, d (p.1 i)) * ∏ l, starRingEnd ℂ (d (p.2 l)) := by
  classical
  let f : AddCircle T → ℂ := AddCircle.trigExpSum S d
  have hprod : conjPowFactor k f =
      ∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
          (Fintype.piFinset fun _ : Fin (k - 1) ↦ S),
        fun x : AddCircle T ↦ ((∏ i, d (p.1 i)) * ∏ l, starRingEnd ℂ (d (p.2 l))) *
          fourier ((∑ i, p.1 i) - (∑ l, p.2 l)) x := by
    ext x
    rw [Finset.sum_apply]
    dsimp only [f]
    rw [conjPowFactor_apply, mul_comm, AddCircle.trigExpSum_apply]
    simp only [map_sum]
    rw [Finset.sum_pow' S (fun m ↦ d m * fourier m x) k,
      Finset.sum_pow' S (fun m ↦ starRingEnd ℂ (d m * fourier m x)) (k - 1),
      Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Finset.prod_mul_distrib, map_mul, ← fourier_neg]
    have hfa : (∏ i : Fin k, (fourier (p.1 i) x : ℂ)) = fourier (∑ i, p.1 i) x :=
      prod_fourier_eq p.1 x
    have hfb : (∏ l : Fin (k - 1), (fourier (-(p.2 l)) x : ℂ)) = fourier (-(∑ l, p.2 l)) x := by
      rw [prod_fourier_eq (fun l ↦ -(p.2 l)) x, Finset.sum_neg_distrib]
    rw [hfa, hfb, sub_eq_add_neg, fourier_add]
    ring
  rw [hprod, fourierCoeff.sum]
  · rw [Finset.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [fourierCoeff.const_mul (fun x : AddCircle T ↦ fourier ((∑ i, p.1 i) - (∑ l, p.2 l)) x),
      fourierCoeff_fourier, Pi.single_apply]
    split_ifs with h₁ h₂ h₂
    · rw [mul_one]
    · exact absurd h₁.symm h₂
    · exact absurd h₂.symm h₁
    · rw [mul_zero]
  · intro p _
    exact (continuous_const.mul ((fourier _).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

/-- Exact Fourier-support characterization of `conjPowFactor k G` for trigonometric polynomials
with nonnegative Fourier coefficients, and strict cardinality growth `#S_{k+1} ≥ #S_k + 2` when
`2 ≤ #(supp Ĝ)` (Section 5, L3378–3421). -/
theorem card_support_conjPowFactor_strict_growth {G : AddCircle T → ℂ}
    (hG : IsTrigPoly G) (hG_nn : HasNonnegFourierCoeff G)
    (h2 : 2 ≤ hG.finite_support_fourierCoeff.toFinset.card) :
    (∀ k : ℕ, 1 ≤ k →
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset =
        sumCopiesDiffFinset k hG.finite_support_fourierCoeff.toFinset) ∧
    (∀ k : ℕ, 1 ≤ k →
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset ⊆
        (isTrigPoly_conjPowFactor (k + 1) hG).finite_support_fourierCoeff.toFinset ∧
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset.card + 2 ≤
        (isTrigPoly_conjPowFactor (k + 1) hG).finite_support_fourierCoeff.toFinset.card) ∧
    (∀ j : ℕ, 1 < j →
      4 ≤ (isTrigPoly_conjPowFactor j hG).finite_support_fourierCoeff.toFinset.card) := by
  classical
  let S := hG.finite_support_fourierCoeff.toFinset
  have hG_eq : G = AddCircle.trigExpSum S (fourierCoeff G) := by
    rcases hG with ⟨A, c, rfl⟩
    have hcoeff : ∀ n : ℤ,
        fourierCoeff (AddCircle.trigExpSum (T := T) A c) n =
          fourierCoeff (AddCircle.trigExpSum (T := T) S
            (fourierCoeff (AddCircle.trigExpSum (T := T) A c))) n := fun n ↦ by
      nth_rw 2 [AddCircle.fourierCoeff_trigExpSum]
      split_ifs with hn
      · rfl
      · by_contra hne; exact hn ((Set.Finite.mem_toFinset _).mpr hne)
    exact Measure.eq_of_ae_eq
      ((AddCircle.integrable_trigExpSum A c).ae_eq_of_forall_fourierCoeff_eq
        (AddCircle.integrable_trigExpSum S _) hcoeff)
      (AddCircle.continuous_trigExpSum A c) (AddCircle.continuous_trigExpSum S _)
  have hS_pos : ∀ m ∈ S, 0 < (fourierCoeff G m).re := fun m hm ↦ by
    have hne : fourierCoeff G m ≠ 0 := (Set.Finite.mem_toFinset _).mp hm
    exact lt_of_le_of_ne (hG_nn m).2 fun h0 ↦ hne (Complex.ext h0.symm (hG_nn m).1)
  have hsupp_eq : ∀ k : ℕ, 1 ≤ k →
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset =
        sumCopiesDiffFinset k S := fun k _ ↦ by
    ext n
    rw [Set.Finite.mem_toFinset, Function.mem_support, hG_eq,
      fourierCoeff_conjPowFactor_trigExpSum_eq]
    have hterm : ∀ p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
          (Fintype.piFinset fun _ : Fin (k - 1) ↦ S),
        (∏ i, fourierCoeff G (p.1 i)) * ∏ l, starRingEnd ℂ (fourierCoeff G (p.2 l)) =
          (((∏ i, (fourierCoeff G (p.1 i)).re) *
            ∏ l, (fourierCoeff G (p.2 l)).re : ℝ) : ℂ) := fun p _ ↦ by
      have h1 : (∏ i, fourierCoeff G (p.1 i)) = ((∏ i, (fourierCoeff G (p.1 i)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun i _ ↦ Complex.ext rfl (hG_nn _).1
      have h2' : (∏ l, starRingEnd ℂ (fourierCoeff G (p.2 l))) =
          ((∏ l, (fourierCoeff G (p.2 l)).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_prod]
        refine Finset.prod_congr rfl fun l _ ↦ ?_
        have hgl : fourierCoeff G (p.2 l) = (((fourierCoeff G (p.2 l)).re : ℝ) : ℂ) :=
          Complex.ext rfl (hG_nn _).1
        conv_lhs => rw [hgl, Complex.conj_ofReal]
      rw [h1, h2', Complex.ofReal_mul]
    have hsum_real : (∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
            (Fintype.piFinset fun _ : Fin (k - 1) ↦ S) with (∑ i, p.1 i) - (∑ l, p.2 l) = n,
          (∏ i, fourierCoeff G (p.1 i)) * ∏ l, starRingEnd ℂ (fourierCoeff G (p.2 l))) =
        (((∑ p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
              (Fintype.piFinset fun _ : Fin (k - 1) ↦ S) with (∑ i, p.1 i) - (∑ l, p.2 l) = n,
            (∏ i, (fourierCoeff G (p.1 i)).re) * ∏ l, (fourierCoeff G (p.2 l)).re : ℝ) : ℂ)) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      exact hterm p (Finset.mem_filter.mp hp).1
    rw [hsum_real, ne_eq, Complex.ofReal_eq_zero, mem_sumCopiesDiffFinset_iff,
      mem_sumCopiesDiff_iff]
    constructor
    · intro hne
      have hne_set : ((Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
            (Fintype.piFinset fun _ : Fin (k - 1) ↦ S) |>.filter
            fun p ↦ (∑ i, p.1 i) - (∑ l, p.2 l) = n).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem
        simp [hem] at hne
      obtain ⟨p, hp⟩ := hne_set
      rw [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      exact ⟨p.1, p.2, fun i ↦ Finset.mem_coe.mpr (hp.1.1 i),
        fun l ↦ Finset.mem_coe.mpr (hp.1.2 l), hp.2⟩
    · rintro ⟨a, b, ha, hb, hsum⟩
      let p : (Fin k → ℤ) × (Fin (k - 1) → ℤ) := (a, b)
      have hp : p ∈ (Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
          (Fintype.piFinset fun _ : Fin (k - 1) ↦ S) :=
        Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_coe.mp (ha i),
          Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_coe.mp (hb l)⟩
      have hpos_p : 0 < (∏ i, (fourierCoeff G (p.1 i)).re) *
          ∏ l, (fourierCoeff G (p.2 l)).re :=
        mul_pos (Finset.prod_pos fun i _ ↦ hS_pos _ (Finset.mem_coe.mp (ha i)))
          (Finset.prod_pos fun l _ ↦ hS_pos _ (Finset.mem_coe.mp (hb l)))
      have hnonneg : ∀ q ∈ ((Fintype.piFinset fun _ : Fin k ↦ S) ×ˢ
            (Fintype.piFinset fun _ : Fin (k - 1) ↦ S) |>.filter
            fun q ↦ (∑ i, q.1 i) - (∑ l, q.2 l) = n),
          0 ≤ (∏ i, (fourierCoeff G (q.1 i)).re) * ∏ l, (fourierCoeff G (q.2 l)).re :=
        fun q _ ↦ mul_nonneg (Finset.prod_nonneg fun _ _ ↦ (hG_nn _).2)
          (Finset.prod_nonneg fun _ _ ↦ (hG_nn _).2)
      have hge := Finset.single_le_sum hnonneg (Finset.mem_filter.mpr ⟨hp, hsum⟩)
      exact (lt_of_lt_of_le hpos_p hge).ne'
  have h2S : 2 ≤ S.card := h2
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  let m : ℤ := S.min' hS_ne
  let M : ℤ := S.max' hS_ne
  have hm_mem : m ∈ S := Finset.min'_mem S hS_ne
  have hM_mem : M ∈ S := Finset.max'_mem S hS_ne
  have hm_lt_M : m < M := by
    have hm_le : m ≤ M := Finset.min'_le S M hM_mem
    refine lt_of_le_of_ne hm_le fun heq ↦ ?_
    have hsub1 : S ⊆ {m} := fun x hx ↦ Finset.mem_singleton.mpr (by
      have h1 := Finset.min'_le S x hx
      have h2 := Finset.le_max' S x hx
      linarith)
    have hc1 : S.card ≤ 1 := (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
    omega
  have hbounds : ∀ k : ℕ, ∀ n ∈ sumCopiesDiffFinset k S,
      (k : ℤ) * m - ((k - 1 : ℕ) : ℤ) * M ≤ n ∧ n ≤ (k : ℤ) * M - ((k - 1 : ℕ) : ℤ) * m := by
    intro k n hn
    rw [mem_sumCopiesDiffFinset_iff] at hn
    rcases hn with ⟨a, b, ha, hb, rfl⟩
    have ha_lo : (k : ℤ) * m ≤ ∑ i : Fin k, a i := by
      calc (k : ℤ) * m = ∑ _ : Fin k, m := by simp
        _ ≤ ∑ i : Fin k, a i := Finset.sum_le_sum fun i _ ↦ Finset.min'_le S (a i) (ha i)
    have ha_hi : ∑ i : Fin k, a i ≤ (k : ℤ) * M := by
      calc ∑ i : Fin k, a i ≤ ∑ _ : Fin k, M :=
            Finset.sum_le_sum fun i _ ↦ Finset.le_max' S (a i) (ha i)
        _ = (k : ℤ) * M := by simp
    have hb_lo : ((k - 1 : ℕ) : ℤ) * m ≤ ∑ l : Fin (k - 1), b l := by
      calc ((k - 1 : ℕ) : ℤ) * m = ∑ _ : Fin (k - 1), m := by simp
        _ ≤ ∑ l : Fin (k - 1), b l :=
            Finset.sum_le_sum fun l _ ↦ Finset.min'_le S (b l) (hb l)
    have hb_hi : ∑ l : Fin (k - 1), b l ≤ ((k - 1 : ℕ) : ℤ) * M := by
      calc ∑ l : Fin (k - 1), b l ≤ ∑ _ : Fin (k - 1), M :=
            Finset.sum_le_sum fun l _ ↦ Finset.le_max' S (b l) (hb l)
        _ = ((k - 1 : ℕ) : ℤ) * M := by simp
    exact ⟨by linarith, by linarith⟩
  have hmin_mem : ∀ k : ℕ, (k : ℤ) * m - ((k - 1 : ℕ) : ℤ) * M ∈ sumCopiesDiffFinset k S := by
    intro k
    rw [mem_sumCopiesDiffFinset_iff]
    refine ⟨fun _ ↦ m, fun _ ↦ M, fun _ ↦ hm_mem, fun _ ↦ hM_mem, ?_⟩
    simp
  have hmax_mem : ∀ k : ℕ, (k : ℤ) * M - ((k - 1 : ℕ) : ℤ) * m ∈ sumCopiesDiffFinset k S := by
    intro k
    rw [mem_sumCopiesDiffFinset_iff]
    refine ⟨fun _ ↦ M, fun _ ↦ m, fun _ ↦ hM_mem, fun _ ↦ hm_mem, ?_⟩
    simp
  have hgrowth : ∀ k : ℕ, 1 ≤ k →
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset ⊆
        (isTrigPoly_conjPowFactor (k + 1) hG).finite_support_fourierCoeff.toFinset ∧
      (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset.card + 2 ≤
        (isTrigPoly_conjPowFactor (k + 1) hG).finite_support_fourierCoeff.toFinset.card := by
    intro k hk
    rw [hsupp_eq k hk, hsupp_eq (k + 1) (by omega)]
    have hsub : sumCopiesDiffFinset k S ⊆ sumCopiesDiffFinset (k + 1) S := fun n hn ↦ by
      rw [mem_sumCopiesDiffFinset_iff] at hn ⊢
      exact sumCopiesDiff_succ_subset hk _ hn
    let lo : ℤ := ((k + 1 : ℕ) : ℤ) * m - (k : ℤ) * M
    let hi : ℤ := ((k + 1 : ℕ) : ℤ) * M - (k : ℤ) * m
    have hlo_mem : lo ∈ sumCopiesDiffFinset (k + 1) S := by simpa [lo] using hmin_mem (k + 1)
    have hhi_mem : hi ∈ sumCopiesDiffFinset (k + 1) S := by simpa [hi] using hmax_mem (k + 1)
    have hlo_notin : lo ∉ sumCopiesDiffFinset k S := fun h ↦ by
      have h1 := (hbounds k lo h).1
      have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      dsimp only [lo] at h1
      rw [h2] at h1
      push_cast at h1
      linarith
    have hhi_notin : hi ∉ sumCopiesDiffFinset k S := fun h ↦ by
      have h1 := (hbounds k hi h).2
      have h2 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      dsimp only [hi] at h1
      rw [h2] at h1
      push_cast at h1
      linarith
    have hlo_ne_hi : lo ≠ hi := by
      dsimp only [lo, hi]
      push_cast
      have hk1 : (1 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
      nlinarith
    have hsub2 : insert lo (insert hi (sumCopiesDiffFinset k S)) ⊆ sumCopiesDiffFinset (k + 1) S :=
      Finset.insert_subset hlo_mem (Finset.insert_subset hhi_mem hsub)
    refine ⟨hsub, ?_⟩
    calc (sumCopiesDiffFinset k S).card + 2
        = (insert lo (insert hi (sumCopiesDiffFinset k S))).card := by
          rw [Finset.card_insert_of_notMem (by simp [hlo_ne_hi, hlo_notin]),
            Finset.card_insert_of_notMem hhi_notin]
      _ ≤ (sumCopiesDiffFinset (k + 1) S).card := Finset.card_le_card hsub2
  refine ⟨hsupp_eq, hgrowth, fun j hj ↦ ?_⟩
  have h1 : 2 ≤ (isTrigPoly_conjPowFactor 1 hG).finite_support_fourierCoeff.toFinset.card := by
    rw [hsupp_eq 1 le_rfl]
    have hsub1 : S ⊆ sumCopiesDiffFinset 1 S := fun n hn ↦ by
      rw [mem_sumCopiesDiffFinset_iff]
      refine ⟨fun _ ↦ n, Fin.elim0, fun _ ↦ hn, fun k ↦ Fin.elim0 k, by simp⟩
    exact h2.trans (Finset.card_le_card hsub1)
  have hind : ∀ k : ℕ, 1 ≤ k →
      2 * k ≤ (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset.card := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simpa using h1
    | succ m hm ih =>
      have hg := (hgrowth m hm).2
      omega
  exact (show 4 ≤ 2 * j by omega).trans (hind j hj.le)

/-- A trigonometric polynomial `F` with nonnegative Fourier coefficients and exactly `2` or `3`
nonzero Fourier coefficients is never a minimal $L^p$ majorant of any `f ∈ L^p`
(`p = specialExponent j`, `1 < j`; Section 5, L3422–3425). -/
theorem not_exists_minimalMajorant_of_card_support_eq_two_or_three {j : ℕ} (hj : 1 < j)
    {F : AddCircle T → ℂ} (hF : IsTrigPoly F) (hF_nn : HasNonnegFourierCoeff F)
    (hcard : hF.finite_support_fourierCoeff.toFinset.card = 2 ∨
      hF.finite_support_fourierCoeff.toFinset.card = 3) :
    ¬ ∃ f : AddCircle T → ℂ,
      MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
      IsMinimalMajorant (specialExponent j) f F := by
  rintro ⟨f, hf, hF_min⟩
  let p := specialExponent j
  have hpq := holderConjugate_specialExponent hj
  have h2j1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * (j : ℝ)) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hpq.symm.lt])
  have hth := (theorem_trig_th hj hf).2 F hF_min
  let G := LpPowDual p F
  have hG_mem : MemLp G (ENNReal.ofReal (2 * (j : ℝ))) AddCircle.haarAddCircle := hth.2.1.1
  have hG_nn : HasNonnegFourierCoeff G := hth.2.1.2.1
  have hF_ae : F =ᵐ[AddCircle.haarAddCircle] conjPowFactor j G := hth.2.2.1
  have hF_own : IsMinimalMajorant p F F := by
    refine ⟨(isFourierMajorant_self_iff_hasNonnegFourierCoeff F).mpr ⟨hF.integrable, hF_nn⟩,
      hF.memLp _, fun E hE hmE ↦ ?_⟩
    have hown := corollary_ownmajorant hj hG_mem hG_nn
    have hE_maj : AddCircle.IsFourierMajorant (conjPowFactor j G) E := by
      refine ⟨(memLp_conjPowFactor hj hG_mem).integrable (by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpq.lt.le),
        hE.integrable_right, fun n ↦ ?_⟩
      rw [← fourierCoeff_congr_ae hF_ae]
      exact ⟨hE.im_fourierCoeff_eq_zero n, hE.norm_fourierCoeff_le_re n⟩
    rw [eLpNorm_congr_ae hF_ae]
    exact hown.2.2 E hE_maj hmE
  have hth_F := (theorem_trig_th hj (hF.memLp (ENNReal.ofReal p))).2 F hF_own
  have hG_supp : ∀ m : ℤ, fourierCoeff F m = 0 → fourierCoeff G m = 0 := hth_F.2.1.2.2.2.2
  let S := hF.finite_support_fourierCoeff.toFinset
  let G₀ : AddCircle T → ℂ := AddCircle.trigExpSum S (fourierCoeff G)
  have hG₀_trig : IsTrigPoly G₀ := isTrigPoly_trigExpSum S _
  have hG₀_coeff : ∀ m : ℤ, fourierCoeff G₀ m = fourierCoeff G m := fun m ↦ by
    dsimp only [G₀]
    rw [AddCircle.fourierCoeff_trigExpSum]
    split_ifs with hm
    · rfl
    · have hFm : fourierCoeff F m = 0 := by
        by_contra hne; exact hm ((Set.Finite.mem_toFinset _).mpr hne)
      exact (hG_supp m hFm).symm
  have hG₀_ae : G₀ =ᵐ[AddCircle.haarAddCircle] G :=
    (AddCircle.integrable_trigExpSum S _).ae_eq_of_forall_fourierCoeff_eq
      (hG_mem.integrable h2j1) hG₀_coeff
  have hG₀_nn : HasNonnegFourierCoeff G₀ :=
    (hasNonnegFourierCoeff_congr_ae hG₀_ae).mpr hG_nn
  have hF_eq_G₀ : F =ᵐ[AddCircle.haarAddCircle] conjPowFactor j G₀ :=
    hF_ae.trans (conjPowFactor_congr_ae hG₀_ae.symm)
  have hsupp_eq : hF.finite_support_fourierCoeff.toFinset =
      (isTrigPoly_conjPowFactor j hG₀_trig).finite_support_fourierCoeff.toFinset := by
    ext n
    simp only [Set.Finite.mem_toFinset, Function.mem_support, fourierCoeff_congr_ae hF_eq_G₀]
  rw [hsupp_eq] at hcard
  by_cases hG2 : 2 ≤ hG₀_trig.finite_support_fourierCoeff.toFinset.card
  · have h4 := (card_support_conjPowFactor_strict_growth hG₀_trig hG₀_nn hG2).2.2 j hj
    omega
  · have hle1 : hG₀_trig.finite_support_fourierCoeff.toFinset.card ≤ 1 := by omega
    have hc1 := card_support_conjPowFactor_le_one j hG₀_trig hle1
    omega

/-- Concrete `2`-term non-minimal majorant witness `1 + fourier 1` (L3422–3425). -/
theorem exists_twoTermTrigPoly_not_minimalMajorant {j : ℕ} (hj : 1 < j) :
    ∃ F : AddCircle T → ℂ, IsTrigPoly F ∧ HasNonnegFourierCoeff F ∧
      (∀ n : ℤ, fourierCoeff F n ≠ 0 ↔ n = 0 ∨ n = 1) ∧
      ¬ ∃ f : AddCircle T → ℂ,
        MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
        IsMinimalMajorant (specialExponent j) f F := by
  let F : AddCircle T → ℂ := AddCircle.trigExpSum {0, 1} (fun _ ↦ 1)
  have hF : IsTrigPoly F := isTrigPoly_trigExpSum _ _
  have hF_coeff : ∀ n : ℤ, fourierCoeff F n = if n = 0 ∨ n = 1 then 1 else 0 := fun n ↦ by
    simp [F, AddCircle.fourierCoeff_trigExpSum, Finset.mem_insert, Finset.mem_singleton]
  have hF_nn : HasNonnegFourierCoeff F := fun n ↦ by
    rw [hF_coeff n]; split_ifs <;> simp
  have hsupp : ∀ n : ℤ, fourierCoeff F n ≠ 0 ↔ n = 0 ∨ n = 1 := fun n ↦ by
    rw [hF_coeff n]; split_ifs with h <;> simp [h]
  have hcard : hF.finite_support_fourierCoeff.toFinset = {0, 1} := by
    ext n; rw [Set.Finite.mem_toFinset, Function.mem_support, hsupp n]
    simp [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨F, hF, hF_nn, hsupp,
    not_exists_minimalMajorant_of_card_support_eq_two_or_three hj hF hF_nn ?_⟩
  left
  rw [hcard]
  decide

/-- Concrete `3`-term non-minimal majorant witness `1 + fourier 1 + fourier 2` (L3422–3425). -/
theorem exists_threeTermTrigPoly_not_minimalMajorant {j : ℕ} (hj : 1 < j) :
    ∃ F : AddCircle T → ℂ, IsTrigPoly F ∧ HasNonnegFourierCoeff F ∧
      (∀ n : ℤ, fourierCoeff F n ≠ 0 ↔ n = 0 ∨ n = 1 ∨ n = 2) ∧
      ¬ ∃ f : AddCircle T → ℂ,
        MemLp f (ENNReal.ofReal (specialExponent j)) AddCircle.haarAddCircle ∧
        IsMinimalMajorant (specialExponent j) f F := by
  let F : AddCircle T → ℂ := AddCircle.trigExpSum {0, 1, 2} (fun _ ↦ 1)
  have hF : IsTrigPoly F := isTrigPoly_trigExpSum _ _
  have hF_coeff : ∀ n : ℤ, fourierCoeff F n = if n = 0 ∨ n = 1 ∨ n = 2 then 1 else 0 := fun n ↦ by
    simp [F, AddCircle.fourierCoeff_trigExpSum, Finset.mem_insert, Finset.mem_singleton]
  have hF_nn : HasNonnegFourierCoeff F := fun n ↦ by
    rw [hF_coeff n]; split_ifs <;> simp
  have hsupp : ∀ n : ℤ, fourierCoeff F n ≠ 0 ↔ n = 0 ∨ n = 1 ∨ n = 2 := fun n ↦ by
    rw [hF_coeff n]; split_ifs with h <;> simp [h]
  have hcard : hF.finite_support_fourierCoeff.toFinset = {0, 1, 2} := by
    ext n; rw [Set.Finite.mem_toFinset, Function.mem_support, hsupp n]
    simp [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨F, hF, hF_nn, hsupp,
    not_exists_minimalMajorant_of_card_support_eq_two_or_three hj hF hF_nn ?_⟩
  right
  rw [hcard]
  decide

/-- Exact minorants of `conjPowFactor j G` (`2 ≤ #(supp Ĝ)`) satisfy `supp Ĝ ⊂neq supp f̂`, so
`G` is not a scalar multiple of the exact majorant `E_f` of `f` (Section 5, L3440–3460). -/
theorem strict_ssubset_support_of_isExactMajorant {j : ℕ} (hj : 1 < j) {G f : AddCircle T → ℂ}
    (hG : IsTrigPoly G) (hG_nn : HasNonnegFourierCoeff G)
    (h2 : 2 ≤ hG.finite_support_fourierCoeff.toFinset.card)
    (hex : IsExactMajorant f (conjPowFactor j G)) :
    Function.support (fourierCoeff G) ⊂ Function.support (fourierCoeff f) ∧
      ∀ E_f : AddCircle T → ℂ, IsExactMajorant f E_f →
        ¬ ∃ c : ℂ, G =ᵐ[AddCircle.haarAddCircle] fun x ↦ c * E_f x := by
  have hgrowth := card_support_conjPowFactor_strict_growth hG hG_nn h2
  have hsupp_f : Function.support (fourierCoeff f) =
      Function.support (fourierCoeff (conjPowFactor j G)) := by
    ext n
    simp only [Function.mem_support, hex.2.2 n, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
  have h1_id : conjPowFactor 1 G = G := by
    ext x; simp [conjPowFactor_apply]
  have h1_eq : (isTrigPoly_conjPowFactor 1 hG).finite_support_fourierCoeff.toFinset =
      hG.finite_support_fourierCoeff.toFinset := by
    ext n
    simp [h1_id]
  have hsubset_fin : hG.finite_support_fourierCoeff.toFinset ⊆
      (isTrigPoly_conjPowFactor j hG).finite_support_fourierCoeff.toFinset := by
    have hsub1 : hG.finite_support_fourierCoeff.toFinset ⊆
        sumCopiesDiffFinset 1 hG.finite_support_fourierCoeff.toFinset := fun n hn ↦ by
      rw [mem_sumCopiesDiffFinset_iff]
      refine ⟨fun _ ↦ n, Fin.elim0, fun _ ↦ hn, fun k ↦ Fin.elim0 k, by simp⟩
    rw [hgrowth.1 j hj.le]
    intro n hn
    rw [mem_sumCopiesDiffFinset_iff]
    exact sumCopiesDiff_mono_order le_rfl hj.le _ ((mem_sumCopiesDiffFinset_iff).mp (hsub1 hn))
  have hcard_lt : hG.finite_support_fourierCoeff.toFinset.card <
      (isTrigPoly_conjPowFactor j hG).finite_support_fourierCoeff.toFinset.card := by
    have h4 := hgrowth.2.2 j hj
    by_cases hlt : hG.finite_support_fourierCoeff.toFinset.card < 4
    · omega
    · have hind : ∀ k : ℕ, 1 ≤ k →
          hG.finite_support_fourierCoeff.toFinset.card + 2 * (k - 1) ≤
            (isTrigPoly_conjPowFactor k hG).finite_support_fourierCoeff.toFinset.card := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => simp [h1_eq]
        | succ m hm ih =>
          have hg := (hgrowth.2.1 m hm).2
          omega
      have hk := hind j hj.le
      omega
  have hssub : hG.finite_support_fourierCoeff.toFinset ⊂
      (isTrigPoly_conjPowFactor j hG).finite_support_fourierCoeff.toFinset :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨hsubset_fin, fun h ↦ by rw [h] at hcard_lt; exact lt_irrefl _ hcard_lt⟩
  have hssub_set : Function.support (fourierCoeff G) ⊂ Function.support (fourierCoeff f) := by
    rw [hsupp_f]
    simpa [Set.Finite.coe_toFinset] using Finset.coe_ssubset.mpr hssub
  refine ⟨hssub_set, fun E_f hEf ⟨c, hae⟩ ↦ ?_⟩
  obtain ⟨n₀, hn₀_f, hn₀_G⟩ := Set.exists_of_ssubset hssub_set
  have hEf_n₀ : fourierCoeff E_f n₀ ≠ 0 := by
    rw [hEf.2.2 n₀, ne_eq, Complex.ofReal_eq_zero, norm_eq_zero]
    exact hn₀_f
  have hc0 : c = 0 := by
    have h0 : fourierCoeff G n₀ = c * fourierCoeff E_f n₀ := by
      rw [fourierCoeff_congr_ae hae]
      change fourierCoeff (c • E_f) n₀ = _
      exact fourierCoeff.const_mul E_f c n₀
    rw [show fourierCoeff G n₀ = 0 by simpa [Function.mem_support] using hn₀_G] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_right hEf_n₀
  have hG0 : G =ᵐ[AddCircle.haarAddCircle] 0 := by
    filter_upwards [hae] with x hx; simp [hx, hc0]
  have hS0 : hG.finite_support_fourierCoeff.toFinset = ∅ := by
    ext n; simp [fourierCoeff_congr_ae hG0, fourierCoeff]
  rw [hS0, Finset.card_empty] at h2
  omega

end SupportGrowthAndNonMinimal

end Papers.arxiv_2112_13799
